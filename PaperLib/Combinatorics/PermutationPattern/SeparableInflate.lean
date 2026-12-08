module

public import PaperLib.Combinatorics.PermutationPattern.Basic
public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import PaperLib.Combinatorics.PermutationPattern.SeparableRecord
public import PaperLib.Combinatorics.PermutationPattern.SkewSum

/-!
# Position Deletion, Point Inflation, and Block-Sum Helpers on Separable Permutations

Local editing operations and block-sum corollaries for separable (`2413`- and `3142`-avoiding)
permutations built on `PatternPerm.skewSum` (`PaperLib.Combinatorics.PermutationPattern.SkewSum`)
and `PaperLib.PatternPerm.des_skewSum`
(`PaperLib.Combinatorics.PermutationPattern.SeparableRecord`):

1. **Block-sum corollaries (`PatternPerm.ides_skewSum`, `PatternPerm.isSeparablePerm_directSum`,
   `PatternPerm.isSeparablePerm_skewSum`)**: inverse-descent formula for skew sums and direct
   separability preservation on `directSum` and `skewSum`.
2. **Position deletion (`PatternPerm.deletePos`) and point inflation (`PatternPerm.pointInflate`)**:
   single-position deletion matching `subperm (Finset.univ.erase k)`, increasing/decreasing point
   inflation with descent formulas and separability preservation, the exact characterization
   `eq_inflate_iff`, the delete-inflate commutation law `deletePos_inflate_of_ne`, and block-sum
   commutation (`inflate_directSum_*`, `inflate_skewSum_*`, `complement_pointInflate`).

## Main declarations

- `PatternPerm.ides_skewSum`, `PatternPerm.isSeparablePerm_directSum`,
  `PatternPerm.isSeparablePerm_skewSum`.
- `PatternPerm.deletePos`, `PatternPerm.deletePos_eq_subperm`, `PatternPerm.pointInflate`,
  `PatternPerm.des_inflate`, `PatternPerm.isSeparablePerm_inflate`, `PatternPerm.eq_inflate_iff`,
  `PatternPerm.deletePos_inflate_of_ne`, `PatternPerm.inflate_directSum_left`,
  `PatternPerm.inflate_directSum_right`, `PatternPerm.complement_pointInflate`,
  `PatternPerm.inflate_skewSum_left`, `PatternPerm.inflate_skewSum_right`.
-/

@[expose] public section

namespace PatternPerm

/-! ### 1. Block-sum corollaries for separable permutations -/

section SkewSumCorollaries

/-- Skew sum adds one to the sum of inverse descent counts:
`ides(σ ⊖ τ) = ides(σ) + ides(τ) + 1`. -/
@[simp, grind =] theorem ides_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).ides = σ.ides + τ.ides + 1 := by
  rw [ides_eq_des_inv, inv_skewSum, PaperLib.PatternPerm.des_skewSum,
    ides_eq_des_inv, ides_eq_des_inv]
  omega

/-- The direct sum of two separable permutations is separable. -/
theorem isSeparablePerm_directSum {σ τ : PatternPerm} (hσ : σ.IsSeparablePerm)
    (hτ : τ.IsSeparablePerm) : (σ.directSum τ).IsSeparablePerm :=
  (isSeparablePerm_directSum_iff σ τ).mpr ⟨hσ, hτ⟩

/-- The skew sum of two separable permutations is separable. -/
theorem isSeparablePerm_skewSum {σ τ : PatternPerm} (hσ : σ.IsSeparablePerm)
    (hτ : τ.IsSeparablePerm) : (σ.skewSum τ).IsSeparablePerm :=
  (isSeparablePerm_skewSum_iff σ τ).mpr ⟨hσ, hτ⟩

end SkewSumCorollaries

/-! ### 2. Position deletion and point inflation -/

section DeleteAndInflate

private def skipPos {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  ⟨if i.val < k.val then i.val else i.val + 1,
    by have := i.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- Delete position `k` from `σ` (with `1 < σ.size`) and order-standardize the remaining
positions to obtain a permutation of size `σ.size - 1`. -/
def deletePos (σ : PatternPerm) (hsz : 1 < σ.size) (k : Fin σ.size) : PatternPerm :=
  let valFun (p : Equiv.Perm (Fin σ.size)) (c : Fin σ.size) (i : Fin (σ.size - 1)) : ℕ :=
    let pos : Fin σ.size :=
      ⟨if i.val < c.val then i.val else i.val + 1,
        by have := i.isLt; have := c.isLt; split_ifs <;> omega⟩
    let w := (p pos).val
    if w < (p c).val then w else w - 1
  have hlt : ∀ p c i, valFun p c i < σ.size - 1 := fun p c i ↦ by
    dsimp only [valFun]
    set pos : Fin σ.size :=
      ⟨if i.val < c.val then i.val else i.val + 1,
        by have := i.isLt; have := c.isLt; split_ifs <;> omega⟩
    have hne : (p pos).val ≠ (p c).val := fun h ↦ by
      have hv := congrArg Fin.val (p.injective (Fin.ext h))
      dsimp [pos] at hv; split_ifs at hv <;> omega
    have hw := (p pos).isLt; have hc := (p c).isLt
    split_ifs <;> omega
  let step (p : Equiv.Perm (Fin σ.size)) (c : Fin σ.size) (i : Fin (σ.size - 1)) :
      Fin (σ.size - 1) := ⟨valFun p c i, hlt p c i⟩
  have hinv : ∀ (p : Equiv.Perm (Fin σ.size)) (c : Fin σ.size) (i : Fin (σ.size - 1)),
      step p.symm (p c) (step p c i) = i := fun p c i ↦ by
    let pos : Fin σ.size :=
      ⟨if i.val < c.val then i.val else i.val + 1,
        by have := i.isLt; have := c.isLt; split_ifs <;> omega⟩
    let y := step p c i
    have hne : (p pos).val ≠ (p c).val := fun h ↦ by
      have hv := congrArg Fin.val (p.injective (Fin.ext h))
      dsimp [pos] at hv; split_ifs at hv <;> omega
    have hy : y.val = if (p pos).val < (p c).val then (p pos).val else (p pos).val - 1 := rfl
    have hpos' : (⟨if y.val < (p c).val then y.val else y.val + 1,
        by have := y.isLt; have := (p c).isLt; split_ifs <;> omega⟩ : Fin σ.size) = p pos :=
      Fin.ext <| by dsimp only; rw [hy]; split_ifs <;> omega
    have hsym : (p.symm ⟨if y.val < (p c).val then y.val else y.val + 1,
        by have := y.isLt; have := (p c).isLt; split_ifs <;> omega⟩).val = pos.val :=
      congrArg Fin.val ((congrArg p.symm hpos').trans (p.symm_apply_apply pos))
    have hsym_c : (p.symm (p c)).val = c.val := congrArg Fin.val (p.symm_apply_apply c)
    refine Fin.ext ?_
    change valFun p.symm (p c) y = i.val
    dsimp only [valFun]; rw [hsym, hsym_c]; dsimp only [pos]; split_ifs <;> omega
  ofPerm (by omega)
    { toFun := step σ.perm k
      invFun := step σ.perm.symm (σ.perm k)
      left_inv := hinv σ.perm k
      right_inv := fun j ↦ by
        simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using hinv σ.perm.symm (σ.perm k) j }

@[simp, grind =] theorem size_deletePos (σ : PatternPerm) (hsz : 1 < σ.size)
    (k : Fin σ.size) : (σ.deletePos hsz k).size = σ.size - 1 := rfl

/-- Pointwise value formula for `σ.deletePos hsz k`. -/
@[grind =] theorem val_perm_deletePos (σ : PatternPerm) (hsz : 1 < σ.size) (k : Fin σ.size)
    (i : Fin (σ.deletePos hsz k).size) :
    ((σ.deletePos hsz k).perm i).val =
      let pos : Fin σ.size := ⟨if i.val < k.val then i.val else i.val + 1,
        by have := Nat.lt_of_lt_of_eq i.isLt (size_deletePos σ hsz k)
           have := k.isLt; split_ifs <;> omega⟩
      let w := (σ.perm pos).val
      if w < (σ.perm k).val then w else w - 1 := rfl

/-- Deleting position `k` preserves the strict relative order of remaining entries. -/
theorem perm_deletePos_lt_iff (σ : PatternPerm) (hsz : 1 < σ.size) (k : Fin σ.size)
    (i j : Fin (σ.deletePos hsz k).size) :
    (σ.deletePos hsz k).perm i < (σ.deletePos hsz k).perm j ↔
      σ.perm ⟨if i.val < k.val then i.val else i.val + 1,
        by have := Nat.lt_of_lt_of_eq i.isLt (size_deletePos σ hsz k)
           have := k.isLt; split_ifs <;> omega⟩ <
      σ.perm ⟨if j.val < k.val then j.val else j.val + 1,
        by have := Nat.lt_of_lt_of_eq j.isLt (size_deletePos σ hsz k)
           have := k.isLt; split_ifs <;> omega⟩ := by
  simp only [Fin.lt_def, val_perm_deletePos]
  set pi : Fin σ.size :=
    ⟨if i.val < k.val then i.val else i.val + 1,
      by have := Nat.lt_of_lt_of_eq i.isLt (size_deletePos σ hsz k)
         have := k.isLt; split_ifs <;> omega⟩
  set pj : Fin σ.size :=
    ⟨if j.val < k.val then j.val else j.val + 1,
      by have := Nat.lt_of_lt_of_eq j.isLt (size_deletePos σ hsz k)
         have := k.isLt; split_ifs <;> omega⟩
  have hpi : (σ.perm pi).val ≠ (σ.perm k).val := fun h ↦ by
    have hv := congrArg Fin.val (σ.perm.injective (Fin.ext h))
    dsimp [pi] at hv; split_ifs at hv <;> omega
  have hpj : (σ.perm pj).val ≠ (σ.perm k).val := fun h ↦ by
    have hv := congrArg Fin.val (σ.perm.injective (Fin.ext h))
    dsimp [pj] at hv; split_ifs at hv <;> omega
  split_ifs <;> omega

private lemma eq_of_isOrderIsomorphic_cast {σ τ : PatternPerm} (hsz : σ.size = τ.size)
    (hiso : ∀ a b : Fin σ.size, σ.perm a < σ.perm b ↔ τ.perm (a.cast hsz) < τ.perm (b.cast hsz)) :
    σ = τ := by
  refine eq_of_size_eq hsz fun i ↦ ?_
  let q : Equiv.Perm (Fin σ.size) :=
    (Fin.castOrderIso hsz).toEquiv.trans (τ.perm.trans (Fin.castOrderIso hsz.symm).toEquiv)
  have hp := IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm (p := σ.perm) (q := q)
    fun a b ↦ hiso a b
  exact congrArg Fin.val (congrFun (congrArg DFunLike.coe hp) i)

/-- Position deletion coincides with the induced subpermutation on `Finset.univ.erase k`. -/
theorem deletePos_eq_subperm (σ : PatternPerm) (hsz : 1 < σ.size) (k : Fin σ.size)
    (hne : (Finset.univ.erase k).Nonempty := Finset.card_pos.mp (by simp; omega)) :
    σ.deletePos hsz k = σ.subperm (Finset.univ.erase k) hne := by
  have hcard : (Finset.univ.erase k).card = σ.size - 1 := by simp
  let pos : Fin (σ.size - 1) → Fin σ.size := skipPos k
  have hpos_sm : StrictMono pos := fun a b hab ↦ by
    simp only [Fin.lt_def, pos, skipPos] at hab ⊢; split_ifs <;> omega
  have himg : Finset.univ.map (OrderEmbedding.ofStrictMono pos hpos_sm).toEmbedding =
      Finset.univ.erase k := by
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hv := congrArg Fin.val heq; dsimp [pos, skipPos] at hv; split_ifs at hv <;> omega
  have henum : ∀ j : Fin (Finset.univ.erase k).card,
      enumFinset (Finset.univ.erase k) j = pos (j.cast hcard) := fun j ↦ by
    let iso := (Finset.univ.erase k).orderIsoOfFin hcard
    have hg : StrictMono (fun a : Fin (σ.size - 1) ↦
        iso.symm ⟨enumFinset _ (a.cast hcard.symm), enumFinset_mem _ _⟩) := fun _ _ hab ↦
      iso.symm.strictMono (show (⟨enumFinset _ _, _⟩ : Finset.univ.erase k) < ⟨enumFinset _ _, _⟩
        from (enumFinset _).strictMono hab)
    have hh : StrictMono (fun a : Fin (σ.size - 1) ↦
        iso.symm ⟨pos a, himg ▸ Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := fun _ _ hab ↦
      iso.symm.strictMono (show (⟨pos _, _⟩ : Finset.univ.erase k) < ⟨pos _, _⟩ from hpos_sm hab)
    simpa using congrArg Subtype.val (iso.symm.injective
      ((congrFun hg.eq_id (j.cast hcard)).trans (congrFun hh.eq_id (j.cast hcard)).symm))
  have hsub_sz : (σ.subperm (Finset.univ.erase k) hne).size = (σ.deletePos hsz k).size := by
    rw [size_subperm, size_deletePos, hcard]
  symm; refine eq_of_isOrderIsomorphic_cast hsub_sz fun i j ↦ ?_
  have he : ∀ x : Fin (σ.subperm (Finset.univ.erase k) hne).size,
      enumFinset (Finset.univ.erase k) x = skipPos k (x.cast hsub_sz) := fun x ↦
    (henum (x.cast (size_subperm _ _ _))).trans (Fin.ext rfl)
  have hsi := isOrderIsomorphic_subperm σ (Finset.univ.erase k) hne i j
  dsimp only at hsi
  rw [he i, he j] at hsi
  exact hsi.trans (perm_deletePos_lt_iff σ hsz k (i.cast hsub_sz) (j.cast hsub_sz)).symm

/-- Deleting a position yields a pattern contained in `σ`. -/
theorem deletePos_le (σ : PatternPerm) (hsz : 1 < σ.size) (k : Fin σ.size) :
    σ.deletePos hsz k ≤ σ := by
  have hne : (Finset.univ.erase k).Nonempty := Finset.card_pos.mp (by simp; omega)
  rw [deletePos_eq_subperm σ hsz k hne]; exact subperm_le σ _ hne

/-- Inflate position `k` of `τ` by an increasing (`s = true`, `⊕`) or decreasing (`s = false`,
`⊖`) adjacent pair of consecutive values `v, v + 1` (with `v = (τ.perm k).val`), shifting all
values `> v` up by `1`. -/
def pointInflate (τ : PatternPerm) (s : Bool) (k : Fin τ.size) : PatternPerm :=
  let valFun (p : Equiv.Perm (Fin τ.size)) (c : Fin τ.size) (i : Fin (τ.size + 1)) : ℕ :=
    if _ : i.val < c.val then
      let w := (p ⟨i.val, by omega⟩).val
      if w < (p c).val then w else w + 1
    else if _ : i.val = c.val then
      if s then (p c).val else (p c).val + 1
    else if _ : i.val = c.val + 1 then
      if s then (p c).val + 1 else (p c).val
    else
      let w := (p ⟨i.val - 1, by have := i.isLt; have := c.isLt; omega⟩).val
      if w < (p c).val then w else w + 1
  have hlt : ∀ p c i, valFun p c i < τ.size + 1 := fun p c i ↦ by
    dsimp only [valFun]
    split_ifs <;> first | exact Nat.lt_succ_of_lt (p _).isLt | exact Nat.succ_lt_succ (p _).isLt
  let step (p : Equiv.Perm (Fin τ.size)) (c : Fin τ.size) (i : Fin (τ.size + 1)) :
      Fin (τ.size + 1) := ⟨valFun p c i, hlt p c i⟩
  have hinv : ∀ (p : Equiv.Perm (Fin τ.size)) (c : Fin τ.size) (i : Fin (τ.size + 1)),
      step p.symm (p c) (step p c i) = i := fun p c i ↦ by
    let y := step p c i
    have hsym_c : (p.symm (p c)).val = c.val := congrArg Fin.val (p.symm_apply_apply c)
    have hshift : ∀ (j : Fin τ.size), j ≠ c →
        y.val = (if (p j).val < (p c).val then (p j).val else (p j).val + 1) →
        valFun p.symm (p c) y = if j.val < c.val then j.val else j.val + 1 := by
      intro j hj hy
      have hne : (p j).val ≠ (p c).val := fun h ↦ hj (p.injective (Fin.ext h))
      dsimp only [valFun]
      by_cases hw : (p j).val < (p c).val
      · rw [ite_eq_left hw] at hy
        have hy_lt : y.val < (p c).val := hy.symm ▸ hw
        have hsym : (p.symm ⟨y.val, hy_lt.trans (p c).isLt⟩).val = j.val :=
          congrArg Fin.val (p.symm_apply_eq.mpr (Fin.ext hy))
        rw [dite_eq_left hy_lt, hsym, hsym_c]
      · rw [ite_eq_right hw] at hy
        have hy_gt : (p c).val + 1 < y.val := by omega
        have hy1_lt : y.val - 1 < τ.size := by have := (p j).isLt; omega
        have hy1_eq : y.val - 1 = (p j).val := by omega
        have hsym : (p.symm ⟨y.val - 1, hy1_lt⟩).val = j.val :=
          congrArg Fin.val (p.symm_apply_eq.mpr (Fin.ext hy1_eq))
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          hsym, hsym_c]
    refine Fin.ext ?_; change valFun p.symm (p c) y = i.val
    by_cases hi1 : i.val < c.val
    · have hy : y.val = if (p ⟨i.val, by omega⟩).val < (p c).val then
          (p ⟨i.val, by omega⟩).val else (p ⟨i.val, by omega⟩).val + 1 := by
        change valFun p c i = _; dsimp only [valFun]; rw [dite_eq_left hi1]
      have hs := hshift ⟨i.val, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) hy
      rw [ite_eq_left (by dsimp; exact hi1)] at hs; exact hs
    · by_cases hi2 : i.val = c.val
      · have hy : y.val = if s then (p c).val else (p c).val + 1 := by
          change valFun p c i = _; dsimp only [valFun]; rw [dite_eq_right hi1, dite_eq_left hi2]
        dsimp only [valFun]
        by_cases hs : s = true
        · rw [ite_eq_left hs] at hy
          rw [dite_eq_right (by omega), dite_eq_left hy, ite_eq_left hs, hsym_c, hi2]
        · rw [ite_eq_right hs] at hy
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hy,
            ite_eq_right hs, hsym_c, hi2]
      · by_cases hi3 : i.val = c.val + 1
        · have hy : y.val = if s then (p c).val + 1 else (p c).val := by
            change valFun p c i = _
            dsimp only [valFun]; rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hi3]
          dsimp only [valFun]
          by_cases hs : s = true
          · rw [ite_eq_left hs] at hy
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hy,
              ite_eq_left hs, hsym_c, hi3]
          · rw [ite_eq_right hs] at hy
            rw [dite_eq_right (by omega), dite_eq_left hy, ite_eq_right hs, hsym_c, hi3]
        · have hy : y.val = if (p ⟨i.val - 1, by have := i.isLt; have := c.isLt; omega⟩).val <
              (p c).val then (p ⟨i.val - 1, by have := i.isLt; have := c.isLt; omega⟩).val
            else (p ⟨i.val - 1, by have := i.isLt; have := c.isLt; omega⟩).val + 1 := by
            change valFun p c i = _
            dsimp only [valFun]; rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hi3]
          have hs := hshift ⟨i.val - 1, by have := i.isLt; have := c.isLt; omega⟩
            (Fin.ne_of_val_ne (by dsimp; omega)) hy
          rw [ite_eq_right (by dsimp; omega)] at hs; dsimp only at hs; omega
  ofPerm (Nat.succ_pos τ.size)
    { toFun := step τ.perm k
      invFun := step τ.perm.symm (τ.perm k)
      left_inv := hinv τ.perm k
      right_inv := fun j ↦ by
        simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using hinv τ.perm.symm (τ.perm k) j }

@[simp, grind =] theorem size_pointInflate (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    (τ.pointInflate s k).size = τ.size + 1 := rfl

/-- Pointwise value formula for `τ.pointInflate s k`. -/
@[grind =] theorem val_perm_inflate (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    (i : Fin (τ.pointInflate s k).size) :
    ((τ.pointInflate s k).perm i).val =
      if _ : i.val < k.val then
        let w := (τ.perm ⟨i.val, by omega⟩).val
        if w < (τ.perm k).val then w else w + 1
      else if _ : i.val = k.val then
        if s then (τ.perm k).val else (τ.perm k).val + 1
      else if _ : i.val = k.val + 1 then
        if s then (τ.perm k).val + 1 else (τ.perm k).val
      else
        let w := (τ.perm ⟨i.val - 1,
          by have := Nat.lt_of_lt_of_eq i.isLt (size_pointInflate τ s k)
             have := k.isLt; omega⟩).val
        if w < (τ.perm k).val then w else w + 1 := rfl

/-- Value of `τ.pointInflate s k` at the left inflated index `k`. -/
@[grind =] theorem val_perm_inflate_eq (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    ((τ.pointInflate s k).perm ⟨k.val, by rw [size_pointInflate]; omega⟩).val =
      if s then (τ.perm k).val else (τ.perm k).val + 1 := by
  rw [val_perm_inflate, dite_eq_right (lt_irrefl _), dite_eq_left rfl]

/-- Value of `τ.pointInflate s k` at the right inflated index `k + 1`. -/
@[grind =] theorem val_perm_inflate_succ (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    ((τ.pointInflate s k).perm ⟨k.val + 1, by rw [size_pointInflate]; omega⟩).val =
      if s then (τ.perm k).val + 1 else (τ.perm k).val := by
  have hk_lt : k.val + 1 < (τ.pointInflate s k).size := by rw [size_pointInflate]; omega
  change ((τ.pointInflate s k).perm ⟨k.val + 1, hk_lt⟩).val = _
  rw [val_perm_inflate, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
    dite_eq_left rfl]

/-- Value of `τ.pointInflate s k` strictly to the left of `k`. -/
theorem val_perm_inflate_lt (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    {i : Fin (τ.pointInflate s k).size} (hi : i.val < k.val) :
    ((τ.pointInflate s k).perm i).val =
      let w := (τ.perm ⟨i.val, by omega⟩).val
      if w < (τ.perm k).val then w else w + 1 := by
  rw [val_perm_inflate, dite_eq_left hi]

/-- Value of `τ.pointInflate s k` strictly to the right of `k + 1`. -/
theorem val_perm_inflate_gt (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    {i : Fin (τ.pointInflate s k).size} (hi : k.val + 1 < i.val) :
    ((τ.pointInflate s k).perm i).val =
      let w := (τ.perm ⟨i.val - 1,
        by have := Nat.lt_of_lt_of_eq i.isLt (size_pointInflate τ s k)
           have := k.isLt; omega⟩).val
      if w < (τ.perm k).val then w else w + 1 := by
  rw [val_perm_inflate, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- Congruence for `pointInflate` across equal target permutations and index values. -/
theorem inflate_congr {τ₁ τ₂ : PatternPerm} (hτ : τ₁ = τ₂) (s : Bool)
    {k₁ : Fin τ₁.size} {k₂ : Fin τ₂.size} (hk : k₁.val = k₂.val) :
    τ₁.pointInflate s k₁ = τ₂.pointInflate s k₂ := by
  subst hτ; congr 1; exact Fin.ext hk

private def collapsePos {n : ℕ} (k : Fin n) (p : Fin (n + 1)) : Fin n :=
  ⟨if p.val ≤ k.val then p.val else p.val - 1,
    by have := k.isLt; have := p.isLt; split_ifs <;> omega⟩

private lemma collapsePos_eq_iff {n : ℕ} (k : Fin n) {p₁ p₂ : Fin (n + 1)} :
    collapsePos k p₁ = collapsePos k p₂ ↔
      p₁ = p₂ ∨ (p₁.val = k.val ∧ p₂.val = k.val + 1) ∨
        (p₁.val = k.val + 1 ∧ p₂.val = k.val) := by
  simp only [Fin.ext_iff, collapsePos]
  split_ifs <;> omega

private lemma val_perm_inflate_case (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    (p : Fin (τ.pointInflate s k).size) :
    let c := collapsePos k (p.cast (size_pointInflate τ s k))
    let y := ((τ.pointInflate s k).perm p).val
    let v := (τ.perm k).val
    let w := (τ.perm c).val
    (w < v → y = w) ∧ (v < w → y = w + 1) ∧ (w = v → v ≤ y ∧ y ≤ v + 1) := by
  have hp_lt : p.val < τ.size + 1 := Nat.lt_of_lt_of_eq p.isLt (size_pointInflate τ s k)
  by_cases h1 : p.val < k.val
  · have hc : collapsePos k (p.cast (size_pointInflate τ s k)) = ⟨p.val, by omega⟩ :=
      Fin.ext (by simp only [collapsePos, Fin.val_cast]; exact ite_eq_left (by omega))
    have hne : (τ.perm (collapsePos k (p.cast (size_pointInflate τ s k)))).val ≠ (τ.perm k).val :=
      fun h ↦ by
        have := congrArg Fin.val (τ.perm.injective (Fin.ext h))
        rw [hc] at this; dsimp at this; omega
    have hy := val_perm_inflate_lt τ s k h1
    dsimp only at hy
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_, fun h ↦ absurd h hne⟩ <;>
      rw [hc] at hw ⊢ <;> rw [hy] <;> split_ifs <;> omega
  · by_cases h2 : p.val = k.val
    · have hval :=
        (show p = (⟨k.val, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
          from Fin.ext h2) ▸ val_perm_inflate_eq τ s k
      have hc : collapsePos k (p.cast (size_pointInflate τ s k)) = k :=
        Fin.ext (by simp only [collapsePos, Fin.val_cast, h2]; exact ite_eq_left le_rfl)
      refine ⟨fun hw ↦ by rw [hc] at hw; omega, fun hw ↦ by rw [hc] at hw; omega,
        fun _ ↦ by rw [hval]; split_ifs <;> omega⟩
    · by_cases h3 : p.val = k.val + 1
      · have hval :=
          (show p = (⟨k.val + 1, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
            from Fin.ext h3) ▸ val_perm_inflate_succ τ s k
        have hc : collapsePos k (p.cast (size_pointInflate τ s k)) = k :=
          Fin.ext (by
            simp only [collapsePos, Fin.val_cast, h3]; rw [ite_eq_right (by omega)]; omega)
        refine ⟨fun hw ↦ by rw [hc] at hw; omega, fun hw ↦ by rw [hc] at hw; omega,
          fun _ ↦ by rw [hval]; split_ifs <;> omega⟩
      · have hc : collapsePos k (p.cast (size_pointInflate τ s k)) =
            ⟨p.val - 1, by have := k.isLt; omega⟩ :=
          Fin.ext (by simp only [collapsePos, Fin.val_cast]; exact ite_eq_right (by omega))
        have hne :
            (τ.perm (collapsePos k (p.cast (size_pointInflate τ s k)))).val ≠ (τ.perm k).val :=
          fun h ↦ by
            have := congrArg Fin.val (τ.perm.injective (Fin.ext h))
            rw [hc] at this; dsimp at this; omega
        have hy := val_perm_inflate_gt τ s k (by omega : k.val + 1 < p.val)
        dsimp only at hy
        refine ⟨fun hw ↦ ?_, fun hw ↦ ?_, fun h ↦ absurd h hne⟩ <;>
          rw [hc] at hw ⊢ <;> rw [hy] <;> split_ifs <;> omega

private lemma inflate_val_lt_iff_of_ne {v w₁ w₂ y₁ y₂ : ℕ} (hne : w₁ ≠ w₂)
    (h₁ : (w₁ < v → y₁ = w₁) ∧ (v < w₁ → y₁ = w₁ + 1) ∧ (w₁ = v → v ≤ y₁ ∧ y₁ ≤ v + 1))
    (h₂ : (w₂ < v → y₂ = w₂) ∧ (v < w₂ → y₂ = w₂ + 1) ∧ (w₂ = v → v ≤ y₂ ∧ y₂ ≤ v + 1)) :
    y₁ < y₂ ↔ w₁ < w₂ := by
  rcases lt_trichotomy w₁ v with a | a | a <;> rcases lt_trichotomy w₂ v with b | b | b
  · rw [h₁.1 a, h₂.1 b]
  · have := h₁.1 a; have := h₂.2.2 b; omega
  · have := h₁.1 a; have := h₂.2.1 b; omega
  · have := h₁.2.2 a; have := h₂.1 b; omega
  · exact absurd (a.trans b.symm) hne
  · have := h₁.2.2 a; have := h₂.2.1 b; omega
  · have := h₁.2.1 a; have := h₂.1 b; omega
  · have := h₁.2.1 a; have := h₂.2.2 b; omega
  · rw [h₁.2.1 a, h₂.2.1 b]; omega

private lemma lt_perm_inflate_iff (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    (p₁ p₂ : Fin (τ.pointInflate s k).size) :
    (τ.pointInflate s k).perm p₁ < (τ.pointInflate s k).perm p₂ ↔
      if collapsePos k (p₁.cast (size_pointInflate τ s k)) =
          collapsePos k (p₂.cast (size_pointInflate τ s k)) then
        s = true ∧ p₁.val = k.val ∧ p₂.val = k.val + 1 ∨
          s = false ∧ p₁.val = k.val + 1 ∧ p₂.val = k.val
      else
        τ.perm (collapsePos k (p₁.cast (size_pointInflate τ s k))) <
          τ.perm (collapsePos k (p₂.cast (size_pointInflate τ s k))) := by
  set c₁ := collapsePos k (p₁.cast (size_pointInflate τ s k))
  set c₂ := collapsePos k (p₂.cast (size_pointInflate τ s k))
  by_cases heq : c₁ = c₂
  · rw [ite_eq_left heq]
    rcases (collapsePos_eq_iff k).mp heq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show p₁ = p₂ from Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h)]
      exact ⟨fun h ↦ (lt_irrefl _ h).elim, by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega⟩
    · simp only [Fin.val_cast] at h1 h2
      have h1v :=
        (show p₁ = (⟨k.val, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
          from Fin.ext h1) ▸ val_perm_inflate_eq τ s k
      have h2v :=
        (show p₂ = (⟨k.val + 1, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
          from Fin.ext h2) ▸ val_perm_inflate_succ τ s k
      rw [Fin.lt_def, h1v, h2v]
      by_cases hs : s = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact ⟨fun _ ↦ Or.inl ⟨hs, h1, h2⟩, fun _ ↦ by omega⟩
      · rw [ite_eq_right hs, ite_eq_right hs]
        refine ⟨fun _ ↦ by omega, ?_⟩
        rintro (⟨h', _⟩ | ⟨_, h1', _⟩)
        · exact absurd h' hs
        · omega
    · simp only [Fin.val_cast] at h1 h2
      have h1v :=
        (show p₁ = (⟨k.val + 1, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
          from Fin.ext h1) ▸ val_perm_inflate_succ τ s k
      have h2v :=
        (show p₂ = (⟨k.val, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size)
          from Fin.ext h2) ▸ val_perm_inflate_eq τ s k
      rw [Fin.lt_def, h1v, h2v]
      by_cases hs : s = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        refine ⟨fun _ ↦ by omega, ?_⟩
        rintro (⟨_, h1', _⟩ | ⟨h', _⟩)
        · omega
        · exact False.elim (Bool.false_ne_true (h'.symm.trans hs))
      · have hsf : s = false := Bool.eq_false_iff.mpr hs
        rw [ite_eq_right hs, ite_eq_right hs]
        exact ⟨fun _ ↦ Or.inr ⟨hsf, h1, h2⟩, fun _ ↦ by omega⟩
  · rw [ite_eq_right heq, Fin.lt_def, Fin.lt_def]
    exact inflate_val_lt_iff_of_ne (fun h ↦ heq (τ.perm.injective (Fin.ext h)))
      (val_perm_inflate_case τ s k p₁) (val_perm_inflate_case τ s k p₂)

private lemma deletePos_inflate_eq (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    (j : Fin (τ.pointInflate s k).size) (hj : j.val = k.val ∨ j.val = k.val + 1) :
    (τ.pointInflate s k).deletePos
      (by rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos) j = τ := by
  have h1_inf : 1 < (τ.pointInflate s k).size := by
    rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos
  have hsz : ((τ.pointInflate s k).deletePos h1_inf j).size = τ.size := by
    rw [size_deletePos, size_pointInflate]; omega
  refine eq_of_isOrderIsomorphic_cast hsz fun a b ↦ ?_
  by_cases hab : a = b
  · rw [hab]; exact ⟨fun h ↦ (lt_irrefl _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩
  · rw [perm_deletePos_lt_iff, lt_perm_inflate_iff]
    have hsz_inf : (τ.pointInflate s k).size = τ.size + 1 := size_pointInflate τ s k
    have hc : ∀ x : Fin ((τ.pointInflate s k).deletePos h1_inf j).size,
        collapsePos k ((⟨if x.val < j.val then x.val else x.val + 1,
          by have := Nat.lt_of_lt_of_eq x.isLt (size_deletePos _ _ _)
             have := j.isLt; split_ifs <;> omega⟩ :
            Fin (τ.pointInflate s k).size).cast hsz_inf) = x.cast hsz := fun x ↦
      Fin.ext (by
        simp only [collapsePos, Fin.val_cast]; rcases hj with hjk | hjk <;> split_ifs <;> omega)
    rw [hc a, hc b,
      ite_eq_right fun h ↦ hab (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))]

/-- Deleting the left inflated position `k` from `τ.pointInflate s k` recovers `τ`. -/
@[simp, grind =] theorem deletePos_inflate_left (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    (τ.pointInflate s k).deletePos
      (by rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos)
      ⟨k.val, by rw [size_pointInflate]; omega⟩ = τ :=
  deletePos_inflate_eq τ s k ⟨k.val, by rw [size_pointInflate]; omega⟩ (Or.inl rfl)

/-- Deleting the right inflated position `k + 1` from `τ.pointInflate s k` recovers `τ`. -/
@[simp, grind =] theorem deletePos_inflate_right (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    (τ.pointInflate s k).deletePos
      (by rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos)
      ⟨k.val + 1, by rw [size_pointInflate]; omega⟩ = τ :=
  deletePos_inflate_eq τ s k ⟨k.val + 1, by rw [size_pointInflate]; omega⟩ (Or.inr rfl)

private lemma des_eq_card_filter_of_size_eq {π : PatternPerm} {m : ℕ} (hm : π.size = m + 1) :
    π.des =
      (Finset.univ.filter fun i : Fin m ↦
        π.perm ⟨i.val + 1, by omega⟩ < π.perm ⟨i.val, by omega⟩).card := by
  rw [des_eq_card_filter]
  refine Finset.card_nbij' (fun i ↦ i.cast (by omega)) (fun j ↦ j.cast (by omega))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)

/-- Descent count of an inflated permutation: increasing inflation preserves descents while
decreasing inflation adds one descent. -/
@[simp, grind =] theorem des_inflate (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    (τ.pointInflate s k).des = τ.des + if s then 0 else 1 := by
  have hsz_inf : (τ.pointInflate s k).size = τ.size + 1 := size_pointInflate τ s k
  rw [des_eq_card_filter_of_size_eq hsz_inf, des_eq_card_filter]
  let liftPos (j : Fin (τ.size - 1)) : Fin τ.size :=
    ⟨if j.val < k.val then j.val else j.val + 1, by have := j.isLt; split_ifs <;> omega⟩
  have hmem_succ : ∀ j : Fin (τ.size - 1),
      (τ.pointInflate s k).perm ⟨(liftPos j).val + 1, by have := (liftPos j).isLt; omega⟩ <
        (τ.pointInflate s k).perm ⟨(liftPos j).val, by have := (liftPos j).isLt; omega⟩ ↔
      τ.perm ⟨j.val + 1, by have := τ.size_pos; omega⟩ <
        τ.perm ⟨j.val, by have := τ.size_pos; omega⟩ := fun j ↦ by
    rw [lt_perm_inflate_iff]
    have hca : collapsePos k ((⟨(liftPos j).val + 1,
        by have := (liftPos j).isLt; omega⟩ : Fin (τ.pointInflate s k).size).cast hsz_inf) =
        ⟨j.val + 1, by have := τ.size_pos; omega⟩ :=
      Fin.ext (by simp only [collapsePos, liftPos, Fin.val_cast]; split_ifs <;> omega)
    have hcb : collapsePos k ((⟨(liftPos j).val,
        by have := (liftPos j).isLt; omega⟩ : Fin (τ.pointInflate s k).size).cast hsz_inf) =
        ⟨j.val, by have := τ.size_pos; omega⟩ :=
      Fin.ext (by simp only [collapsePos, liftPos, Fin.val_cast]; split_ifs <;> omega)
    rw [hca, hcb, ite_eq_right (by simp [Fin.ext_iff])]
  have hk_mem : (τ.pointInflate s k).perm ⟨k.val + 1, by omega⟩ <
      (τ.pointInflate s k).perm ⟨k.val, by omega⟩ ↔ s = false := by
    rw [lt_perm_inflate_iff]
    have hc1 : collapsePos k ((⟨k.val + 1, by omega⟩ :
        Fin (τ.pointInflate s k).size).cast hsz_inf) = k :=
      Fin.ext (by simp only [collapsePos, Fin.val_cast]; have := k.isLt; split_ifs <;> omega)
    have hc0 : collapsePos k ((⟨k.val, by omega⟩ :
        Fin (τ.pointInflate s k).size).cast hsz_inf) = k :=
      Fin.ext (by simp only [collapsePos, Fin.val_cast]; have := k.isLt; split_ifs <;> omega)
    rw [hc1, hc0, ite_eq_left rfl]; cases s <;> simp
  let S : Finset (Fin τ.size) := Finset.univ.filter fun i ↦
    (τ.pointInflate s k).perm ⟨i.val + 1, by omega⟩ < (τ.pointInflate s k).perm ⟨i.val, by omega⟩
  let D : Finset (Fin (τ.size - 1)) := Finset.univ.filter fun j ↦
    τ.perm ⟨j.val + 1, by have := τ.size_pos; omega⟩ <
      τ.perm ⟨j.val, by have := τ.size_pos; omega⟩
  have hcard_erase : (S.erase k).card = D.card := by
    symm
    refine Finset.card_bij (fun j _ ↦ liftPos j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [liftPos]; split_ifs <;> omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_succ j).mpr (Finset.mem_filter.mp hj).2⟩⟩)
      (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp [liftPos] at this; split_ifs at this <;> omega))
      (fun i hi ↦ ?_)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    have hne_val : i.val ≠ k.val := fun h ↦ hne (Fin.ext h)
    let j : Fin (τ.size - 1) :=
      ⟨if i.val < k.val then i.val else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
    have hj_lift : liftPos j = i := Fin.ext (by dsimp [liftPos, j]; split_ifs <;> omega)
    have hj_mem : j ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_succ j).mp ?_⟩
      have hi_mem := (Finset.mem_filter.mp hmem).2
      have hv : (liftPos j).val = i.val := congrArg (fun x : Fin τ.size ↦ x.val) hj_lift
      have h1 : (⟨(liftPos j).val + 1, by have := (liftPos j).isLt; omega⟩ :
          Fin (τ.pointInflate s k).size) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨(liftPos j).val, by have := (liftPos j).isLt; omega⟩ :
          Fin (τ.pointInflate s k).size) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; exact hv)
      exact h1 ▸ h2 ▸ hi_mem
    exact ⟨j, hj_mem, hj_lift⟩
  change S.card = D.card + if s then 0 else 1
  by_cases hs : s = true
  · have hks : k ∉ S := fun hm ↦
      Bool.false_ne_true ((hk_mem.mp (Finset.mem_filter.mp hm).2).symm.trans hs)
    rw [ite_eq_left hs, ← Finset.erase_eq_of_notMem hks, hcard_erase]; omega
  · have hsf : s = false := Bool.eq_false_iff.mpr hs
    have hks : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mem.mpr hsf⟩
    rw [ite_eq_right hs, ← Finset.card_erase_add_one hks, hcard_erase]

/-- Increasing inflation preserves descent count. -/
theorem des_inflate_true (τ : PatternPerm) (k : Fin τ.size) :
    (τ.pointInflate true k).des = τ.des := by simp [des_inflate]

/-- Decreasing inflation increases descent count by `1`. -/
theorem des_inflate_false (τ : PatternPerm) (k : Fin τ.size) :
    (τ.pointInflate false k).des = τ.des + 1 := by simp [des_inflate]

private lemma not_both_inflated_in_quad {τ : PatternPerm} {s : Bool} {k : Fin τ.size}
    {i₁ i₂ i₃ i₄ : Fin (τ.pointInflate s k).size} (h12 : i₁ < i₂) (h23 : i₃ < i₄)
    (h13 : i₂ < i₃) (hval :
      ((τ.pointInflate s k).perm i₃ < (τ.pointInflate s k).perm i₁ ∧
        (τ.pointInflate s k).perm i₁ < (τ.pointInflate s k).perm i₄ ∧
        (τ.pointInflate s k).perm i₄ < (τ.pointInflate s k).perm i₂) ∨
      ((τ.pointInflate s k).perm i₂ < (τ.pointInflate s k).perm i₄ ∧
        (τ.pointInflate s k).perm i₄ < (τ.pointInflate s k).perm i₁ ∧
        (τ.pointInflate s k).perm i₁ < (τ.pointInflate s k).perm i₃)) :
    ¬ (∃ a ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin (τ.pointInflate s k).size)), a.val = k.val) ∨
    ¬ (∃ b ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin (τ.pointInflate s k).size)), b.val = k.val + 1) := by
  by_contra! hboth
  rcases hboth with ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩
  have hdiff : ∀ x y : Fin (τ.pointInflate s k).size, x.val = k.val → y.val = k.val + 1 →
      ¬ ∃ z : Fin (τ.pointInflate s k).size,
        ((τ.pointInflate s k).perm x < (τ.pointInflate s k).perm z ∧
          (τ.pointInflate s k).perm z < (τ.pointInflate s k).perm y) ∨
        ((τ.pointInflate s k).perm y < (τ.pointInflate s k).perm z ∧
          (τ.pointInflate s k).perm z < (τ.pointInflate s k).perm x) := by
    rintro x y hx hy ⟨z, hz⟩
    have hzx : z.val ≠ k.val := fun he ↦ by
      have : z = x := Fin.ext (he.trans hx.symm); subst this
      rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩ <;> exact lt_irrefl _ ‹_›
    have hzy : z.val ≠ k.val + 1 := fun he ↦ by
      have : z = y := Fin.ext (he.trans hy.symm); subst this
      rcases hz with ⟨_, h2⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ ‹_›
    have hcx : collapsePos k (x.cast (size_pointInflate τ s k)) = k :=
      Fin.ext (by simp only [collapsePos, Fin.val_cast, hx]; exact ite_eq_left le_rfl)
    have hcy : collapsePos k (y.cast (size_pointInflate τ s k)) = k :=
      Fin.ext (by simp only [collapsePos, Fin.val_cast, hy]; rw [ite_eq_right (by omega)]; omega)
    have hcz : collapsePos k (z.cast (size_pointInflate τ s k)) ≠ k := fun h ↦ by
      rcases (collapsePos_eq_iff k).mp (h.trans hcx.symm) with h' | ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h'; simp only [Fin.val_cast] at this; exact hzx (this.trans hx)
      · simp only [Fin.val_cast] at h1; exact hzx h1
      · simp only [Fin.val_cast] at h1; exact hzy h1
    rw [lt_perm_inflate_iff, lt_perm_inflate_iff, lt_perm_inflate_iff, lt_perm_inflate_iff] at hz
    simp only [hcx, hcy, ite_eq_right hcz.symm, ite_eq_right hcz] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact lt_irrefl _ (h1.trans h2)
  have hi12 : i₁.val < i₂.val := h12
  have hi23 : i₂.val < i₃.val := h13
  have hi34 : i₃.val < i₄.val := h23
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha1 | ha1 | ha1 | ha1 <;> rw [ha1] at ha_eq <;>
    rcases hb with hb1 | hb1 | hb1 | hb1 <;> rw [hb1] at hb_eq <;> try omega
  · exact hdiff i₁ i₂ ha_eq hb_eq ⟨i₄, hval.imp (fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩)
      (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)⟩
  · exact hdiff i₂ i₃ ha_eq hb_eq ⟨i₁, hval.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, h2.trans h3⟩)
      (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h1.trans h2, h3⟩)⟩
  · exact hdiff i₃ i₄ ha_eq hb_eq ⟨i₁, hval.imp (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩)⟩

private lemma le_of_embedding_quad_not_both {σ τ : PatternPerm} {s : Bool} {k : Fin τ.size}
    (hσ : σ.size = 4) (f : PatternEmbedding σ (τ.pointInflate s k))
    (hno : ¬ (∃ a ∈ ({f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩} :
        Finset (Fin (τ.pointInflate s k).size)), a.val = k.val) ∨
      ¬ (∃ b ∈ ({f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩} :
        Finset (Fin (τ.pointInflate s k).size)), b.val = k.val + 1)) : σ ≤ τ := by
  have h1_inf : 1 < (τ.pointInflate s k).size := by
    rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos
  have hdel : ∀ (j : Fin (τ.pointInflate s k).size), j ∉ f.img →
      (j.val = k.val ∨ j.val = k.val + 1) → σ ≤ τ := fun j hj hjk ↦ by
    have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, size_pointInflate]; omega)
    have hle := le_subperm_of_img_subset hne f (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hj⟩)
    rw [← deletePos_eq_subperm (τ.pointInflate s k) h1_inf j hne] at hle
    rcases hjk with hjk | hjk
    · rwa [show j = (⟨k.val, by rw [size_pointInflate]; omega⟩ : Fin (τ.pointInflate s k).size) from
        Fin.ext hjk, deletePos_inflate_left] at hle
    · rwa [show j = (⟨k.val + 1, by rw [size_pointInflate]; omega⟩ :
          Fin (τ.pointInflate s k).size) from Fin.ext hjk, deletePos_inflate_right] at hle
  have himg_mem : ∀ j : Fin (τ.pointInflate s k).size, j ∈ f.img →
      j ∈ ({f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩} :
        Finset (Fin (τ.pointInflate s k).size)) := fun j hj ↦ by
    rcases PatternEmbedding.mem_img.mp hj with ⟨t, ht⟩
    have ht_cases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by have := t.isLt; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ht_cases with h | h | h | h
    · exact Or.inl (ht.symm.trans (congrArg f (Fin.ext h)))
    · exact Or.inr (Or.inl (ht.symm.trans (congrArg f (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inl (ht.symm.trans (congrArg f (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (ht.symm.trans (congrArg f (Fin.ext h)))))
  rcases hno with hno | hno
  · exact hdel ⟨k.val, by rw [size_pointInflate]; omega⟩ (fun hm ↦ hno ⟨_, himg_mem _ hm, rfl⟩)
      (Or.inl rfl)
  · exact hdel ⟨k.val + 1, by rw [size_pointInflate]; omega⟩ (fun hm ↦ hno ⟨_, himg_mem _ hm, rfl⟩)
      (Or.inr rfl)

/-- Point inflation preserves separability (`2413`- and `3142`-avoidance). -/
theorem isSeparablePerm_inflate {τ : PatternPerm} (hτ : τ.IsSeparablePerm) (s : Bool)
    (k : Fin τ.size) : (τ.pointInflate s k).IsSeparablePerm := by
  rw [isSeparablePerm_iff, avoids_iff, avoids_iff] at hτ ⊢
  refine ⟨fun h2413 ↦ hτ.1 ?_, fun h3142 ↦ hτ.2 ?_⟩
  · obtain ⟨f⟩ := h2413
    have h0 : (perm2413.perm ⟨0, by simp⟩).val = 1 := val_perm_perm2413 0
    have h1 : (perm2413.perm ⟨1, by simp⟩).val = 3 := val_perm_perm2413 1
    have h2 : (perm2413.perm ⟨2, by simp⟩).val = 0 := val_perm_perm2413 2
    have h3 : (perm2413.perm ⟨3, by simp⟩).val = 2 := val_perm_perm2413 3
    exact le_of_embedding_quad_not_both size_perm2413 f
      (not_both_inflated_in_quad (f.strictMono (Fin.lt_def.mpr (by decide)))
        (f.strictMono (Fin.lt_def.mpr (by decide))) (f.strictMono (Fin.lt_def.mpr (by decide)))
        (Or.inl ⟨(f.perm_apply_lt_iff ⟨2, by simp⟩ ⟨0, by simp⟩).mpr (Fin.lt_def.mpr (by omega)),
          (f.perm_apply_lt_iff ⟨0, by simp⟩ ⟨3, by simp⟩).mpr (Fin.lt_def.mpr (by omega)),
          (f.perm_apply_lt_iff ⟨3, by simp⟩ ⟨1, by simp⟩).mpr (Fin.lt_def.mpr (by omega))⟩))
  · obtain ⟨f⟩ := h3142
    have h0 : (perm3142.perm ⟨0, by simp⟩).val = 2 := val_perm_perm3142 0
    have h1 : (perm3142.perm ⟨1, by simp⟩).val = 0 := val_perm_perm3142 1
    have h2 : (perm3142.perm ⟨2, by simp⟩).val = 3 := val_perm_perm3142 2
    have h3 : (perm3142.perm ⟨3, by simp⟩).val = 1 := val_perm_perm3142 3
    exact le_of_embedding_quad_not_both size_perm3142 f
      (not_both_inflated_in_quad (f.strictMono (Fin.lt_def.mpr (by decide)))
        (f.strictMono (Fin.lt_def.mpr (by decide))) (f.strictMono (Fin.lt_def.mpr (by decide)))
        (Or.inr ⟨(f.perm_apply_lt_iff ⟨1, by simp⟩ ⟨3, by simp⟩).mpr (Fin.lt_def.mpr (by omega)),
          (f.perm_apply_lt_iff ⟨3, by simp⟩ ⟨0, by simp⟩).mpr (Fin.lt_def.mpr (by omega)),
          (f.perm_apply_lt_iff ⟨0, by simp⟩ ⟨2, by simp⟩).mpr (Fin.lt_def.mpr (by omega))⟩))

/-- **Exact characterization of point inflation**: a permutation `σ` of size `τ.size + 1` equals
`τ.pointInflate s k` if and only if deleting positions `k` and `k + 1` both yield `τ` and the
values at `k, k + 1` are ordered according to `s`. -/
theorem eq_inflate_iff (τ : PatternPerm) (s : Bool) (k : Fin τ.size) {σ : PatternPerm}
    (hsz : σ.size = τ.size + 1) :
    σ = τ.pointInflate s k ↔
      σ.deletePos (by have := τ.size_pos; omega) ⟨k.val, by omega⟩ = τ ∧
      σ.deletePos (by have := τ.size_pos; omega) ⟨k.val + 1, by omega⟩ = τ ∧
      (if s then
        σ.perm ⟨k.val, by omega⟩ < σ.perm ⟨k.val + 1, by omega⟩
      else
        σ.perm ⟨k.val + 1, by omega⟩ < σ.perm ⟨k.val, by omega⟩) := by
  constructor
  · rintro rfl
    refine ⟨deletePos_inflate_left τ s k, deletePos_inflate_right τ s k, ?_⟩
    by_cases hs : s = true
    · rw [ite_eq_left hs, Fin.lt_def, val_perm_inflate_eq, val_perm_inflate_succ, ite_eq_left hs,
        ite_eq_left hs]; omega
    · rw [ite_eq_right hs, Fin.lt_def, val_perm_inflate_succ, val_perm_inflate_eq, ite_eq_right hs,
        ite_eq_right hs]; omega
  · rintro ⟨hd0, hd1, hord⟩
    have h1σ : 1 < σ.size := by have := τ.size_pos; omega
    have hlt_of_del : ∀ {c : Fin σ.size}, σ.deletePos h1σ c = τ → ∀ a b : Fin τ.size,
        σ.perm ⟨if a.val < c.val then a.val else a.val + 1,
            by have := a.isLt; split_ifs <;> omega⟩ <
          σ.perm ⟨if b.val < c.val then b.val else b.val + 1,
            by have := b.isLt; split_ifs <;> omega⟩ ↔
        τ.perm a < τ.perm b := fun {c} hd a b ↦ by
      have hszd : (σ.deletePos h1σ c).size = τ.size := by rw [size_deletePos]; omega
      have hperm := (ext_iff.mp hd).2
      have hpa := hperm (a.cast hszd.symm); have hpb := hperm (b.cast hszd.symm)
      rw [show (a.cast hszd.symm).cast hszd = a from Fin.ext rfl] at hpa
      rw [show (b.cast hszd.symm).cast hszd = b from Fin.ext rfl] at hpb
      have hlt_del := perm_deletePos_lt_iff σ h1σ c (a.cast hszd.symm) (b.cast hszd.symm)
      have ha_isLt : (a.cast hszd.symm).val < σ.size - 1 :=
        Nat.lt_of_lt_of_eq (a.cast hszd.symm).isLt (size_deletePos _ _ _)
      have hb_isLt : (b.cast hszd.symm).val < σ.size - 1 :=
        Nat.lt_of_lt_of_eq (b.cast hszd.symm).isLt (size_deletePos _ _ _)
      have ha_eq : (⟨if (a.cast hszd.symm).val < c.val then (a.cast hszd.symm).val
            else (a.cast hszd.symm).val + 1,
          by have := c.isLt; split_ifs <;> omega⟩ : Fin σ.size) =
          ⟨if a.val < c.val then a.val else a.val + 1,
          by have := a.isLt; split_ifs <;> omega⟩ := Fin.ext rfl
      have hb_eq : (⟨if (b.cast hszd.symm).val < c.val then (b.cast hszd.symm).val
            else (b.cast hszd.symm).val + 1,
          by have := c.isLt; split_ifs <;> omega⟩ : Fin σ.size) =
          ⟨if b.val < c.val then b.val else b.val + 1,
          by have := b.isLt; split_ifs <;> omega⟩ := Fin.ext rfl
      rw [ha_eq, hb_eq] at hlt_del; rw [← hlt_del, Fin.lt_def, Fin.lt_def, hpa, hpb]
    have hlt0 := hlt_of_del hd0; have hlt1 := hlt_of_del hd1
    have hsz_inf : σ.size = (τ.pointInflate s k).size := by rw [size_pointInflate, hsz]
    refine eq_of_isOrderIsomorphic_cast hsz_inf fun i j ↦ ?_
    rw [lt_perm_inflate_iff]
    split_ifs with heq
    · rcases (collapsePos_eq_iff k).mp heq with h | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [show i = j from Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h)]
        exact ⟨fun h ↦ (lt_irrefl _ h).elim, by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega⟩
      · simp only [Fin.val_cast] at hi hj
        have hlt_ord : σ.perm i < σ.perm j ↔
            σ.perm ⟨k.val, by omega⟩ < σ.perm ⟨k.val + 1, by omega⟩ :=
          (congrArg₂ (· < ·) (congrArg σ.perm (Fin.ext hi))
            (congrArg σ.perm (Fin.ext hj))).to_iff
        rw [hlt_ord]
        by_cases hs : s = true
        · rw [ite_eq_left hs] at hord; exact iff_of_true hord (Or.inl ⟨hs, hi, hj⟩)
        · rw [ite_eq_right hs] at hord
          refine iff_of_false (lt_asymm hord) ?_
          rintro (⟨h', _⟩ | ⟨_, h1, _⟩)
          · exact absurd h' hs
          · simp only [Fin.val_cast] at h1; omega
      · simp only [Fin.val_cast] at hi hj
        have hlt_ord : σ.perm i < σ.perm j ↔
            σ.perm ⟨k.val + 1, by omega⟩ < σ.perm ⟨k.val, by omega⟩ :=
          (congrArg₂ (· < ·) (congrArg σ.perm (Fin.ext hi))
            (congrArg σ.perm (Fin.ext hj))).to_iff
        rw [hlt_ord]
        by_cases hs : s = true
        · rw [ite_eq_left hs] at hord
          refine iff_of_false (lt_asymm hord) ?_
          rintro (⟨_, h1, _⟩ | ⟨h', _⟩)
          · simp only [Fin.val_cast] at h1; omega
          · exact Bool.false_ne_true (h'.symm.trans hs)
        · have hsf : s = false := Bool.eq_false_iff.mpr hs
          rw [ite_eq_right hs] at hord; exact iff_of_true hord (Or.inr ⟨hsf, hi, hj⟩)
    · set ci := collapsePos k ((i.cast hsz_inf).cast (size_pointInflate τ s k))
      set cj := collapsePos k ((j.cast hsz_inf).cast (size_pointInflate τ s k))
      by_cases hik : i.val = k.val ∨ j.val = k.val
      · have hi_ne1 : i.val ≠ k.val + 1 := by
          rintro hi1; rcases hik with h | h
          · omega
          · exact heq (Fin.ext (by
              simp only [ci, cj, collapsePos, Fin.val_cast, hi1, h]; split_ifs <;> omega))
        have hj_ne1 : j.val ≠ k.val + 1 := by
          rintro hj1; rcases hik with h | h
          · exact heq (Fin.ext (by
              simp only [ci, cj, collapsePos, Fin.val_cast, h, hj1]; split_ifs <;> omega))
          · omega
        have h1 := hlt1 ci cj
        have hci : (⟨if ci.val < k.val + 1 then ci.val else ci.val + 1,
            by split_ifs <;> omega⟩ : Fin σ.size) = i :=
          Fin.ext (by simp only [ci, collapsePos, Fin.val_cast]; split_ifs <;> omega)
        have hcj : (⟨if cj.val < k.val + 1 then cj.val else cj.val + 1,
            by split_ifs <;> omega⟩ : Fin σ.size) = j :=
          Fin.ext (by simp only [cj, collapsePos, Fin.val_cast]; split_ifs <;> omega)
        rwa [hci, hcj] at h1
      · rw [not_or] at hik
        have h0 := hlt0 ci cj
        have hci : (⟨if ci.val < k.val then ci.val else ci.val + 1,
            by split_ifs <;> omega⟩ : Fin σ.size) = i :=
          Fin.ext (by simp only [ci, collapsePos, Fin.val_cast]; split_ifs <;> omega)
        have hcj : (⟨if cj.val < k.val then cj.val else cj.val + 1,
            by split_ifs <;> omega⟩ : Fin σ.size) = j :=
          Fin.ext (by simp only [cj, collapsePos, Fin.val_cast]; split_ifs <;> omega)
        rwa [hci, hcj] at h0

/-- **Delete-inflate commutation relation**: deleting a position `j ∉ {k, k + 1}` from
`τ.pointInflate s k` equals inflating the corresponding position of `τ.deletePos _ X`. -/
theorem deletePos_inflate_of_ne (τ : PatternPerm) (s : Bool) (k : Fin τ.size)
    {j : Fin (τ.pointInflate s k).size} (hj : j.val < k.val ∨ k.val + 1 < j.val) :
    (τ.pointInflate s k).deletePos
      (by rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos) j =
      (τ.deletePos (by have := Nat.lt_of_lt_of_eq j.isLt (size_pointInflate τ s k);
                         have := k.isLt; omega)
          ⟨if j.val > k.val then j.val - 1 else j.val,
            by have := Nat.lt_of_lt_of_eq j.isLt (size_pointInflate τ s k)
               split_ifs <;> omega⟩).pointInflate s
        ⟨if k.val > j.val then k.val - 1 else k.val,
          by rw [size_deletePos]
             have := hj; have := Nat.lt_of_lt_of_eq j.isLt (size_pointInflate τ s k)
             have := k.isLt; split_ifs <;> omega⟩ := by
  have hj_lt : j.val < τ.size + 1 := Nat.lt_of_lt_of_eq j.isLt (size_pointInflate τ s k)
  let X : Fin τ.size := ⟨if j.val > k.val then j.val - 1 else j.val, by split_ifs <;> omega⟩
  have h1τ : 1 < τ.size := by omega
  have h1_inf : 1 < (τ.pointInflate s k).size := by
    rw [size_pointInflate]; exact Nat.lt_add_of_pos_left τ.size_pos
  let Y : Fin (τ.deletePos h1τ X).size :=
    ⟨if k.val > j.val then k.val - 1 else k.val,
      by rw [size_deletePos]; have := k.isLt; split_ifs <;> omega⟩
  have hszL : ((τ.pointInflate s k).deletePos h1_inf j).size = τ.size := by
    rw [size_deletePos, size_pointInflate]; omega
  have hszR : ((τ.deletePos h1τ X).pointInflate s Y).size = τ.size := by
    rw [size_pointInflate, size_deletePos]; omega
  refine eq_of_isOrderIsomorphic_cast (hszL.trans hszR.symm) fun a b ↦ ?_
  rw [perm_deletePos_lt_iff, lt_perm_inflate_iff, lt_perm_inflate_iff]
  have hsz_inf : (τ.pointInflate s k).size = τ.size + 1 := size_pointInflate τ s k
  let mkC (x : Fin ((τ.pointInflate s k).deletePos h1_inf j).size) : Fin τ.size := collapsePos k
    ((⟨if x.val < j.val then x.val else x.val + 1,
      by have := Nat.lt_of_lt_of_eq x.isLt (size_deletePos _ _ _)
         exact Nat.lt_of_lt_of_eq (by split_ifs <;> omega) hsz_inf.symm⟩ :
        Fin (τ.pointInflate s k).size).cast hsz_inf)
  let mkY (x : Fin ((τ.pointInflate s k).deletePos h1_inf j).size) : Fin (τ.deletePos h1τ X).size :=
    collapsePos Y ((x.cast (hszL.trans hszR.symm)).cast (size_pointInflate (τ.deletePos h1τ X) s Y))
  have hcomm : ∀ x, (mkC x).val =
      if (mkY x).val < X.val then (mkY x).val else (mkY x).val + 1 := fun x ↦ by
    have := Nat.lt_of_lt_of_eq x.isLt (size_deletePos _ _ _)
    simp only [mkC, mkY, collapsePos, X, Y, Fin.val_cast]
    rcases hj with hjk | hkj <;> split_ifs <;> omega
  have hca : mkC a = ⟨if (mkY a).val < X.val then (mkY a).val else (mkY a).val + 1,
      by have := Nat.lt_of_lt_of_eq (mkY a).isLt (size_deletePos _ _ _)
         have := X.isLt; split_ifs <;> omega⟩ := Fin.ext (hcomm a)
  have hcb : mkC b = ⟨if (mkY b).val < X.val then (mkY b).val else (mkY b).val + 1,
      by have := Nat.lt_of_lt_of_eq (mkY b).isLt (size_deletePos _ _ _)
         have := X.isLt; split_ifs <;> omega⟩ := Fin.ext (hcomm b)
  have hc_eq : mkC a = mkC b ↔ mkY a = mkY b := by
    rw [hca, hcb, Fin.ext_iff, Fin.ext_iff]; dsimp; split_ifs <;> omega
  by_cases hceq : mkY a = mkY b
  · rw [ite_eq_left (hc_eq.mpr hceq), ite_eq_left hceq]
    rcases (collapsePos_eq_iff Y).mp hceq with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [show a = b from Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h)]
      exact ⟨by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega,
             by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega⟩
    · simp only [Fin.val_cast] at ha hb ⊢
      have ha' : (if a.val < j.val then a.val else a.val + 1) = k.val := by
        dsimp [Y] at ha; rcases hj with hjk | hkj <;> split_ifs at ha ⊢ <;> omega
      have hb' : (if b.val < j.val then b.val else b.val + 1) = k.val + 1 := by
        dsimp [Y] at hb; rcases hj with hjk | hkj <;> split_ifs at hb ⊢ <;> omega
      rw [ha', hb', ha, hb]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with ⟨hs, h1, _⟩ | ⟨hs, h1, _⟩ <;>
        [exact Or.inl ⟨hs, rfl, rfl⟩; omega; exact Or.inl ⟨hs, rfl, rfl⟩; omega]
    · simp only [Fin.val_cast] at ha hb ⊢
      have ha' : (if a.val < j.val then a.val else a.val + 1) = k.val + 1 := by
        dsimp [Y] at ha; rcases hj with hjk | hkj <;> split_ifs at ha ⊢ <;> omega
      have hb' : (if b.val < j.val then b.val else b.val + 1) = k.val := by
        dsimp [Y] at hb; rcases hj with hjk | hkj <;> split_ifs at hb ⊢ <;> omega
      rw [ha', hb', ha, hb]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with ⟨hs, h1, _⟩ | ⟨hs, h1, _⟩ <;>
        [omega; exact Or.inr ⟨hs, rfl, rfl⟩; omega; exact Or.inr ⟨hs, rfl, rfl⟩]
  · rw [ite_eq_right (hc_eq.not.mpr hceq), ite_eq_right hceq]
    change τ.perm (mkC a) < τ.perm (mkC b) ↔
      (τ.deletePos h1τ X).perm (mkY a) < (τ.deletePos h1τ X).perm (mkY b)
    rw [perm_deletePos_lt_iff]
    exact (congrArg₂ (· < ·) (congrArg τ.perm hca) (congrArg τ.perm hcb)).to_iff

private lemma lt_perm_directSum_iff (σ τ : PatternPerm) (x y : Fin (σ.directSum τ).size) :
    (σ.directSum τ).perm x < (σ.directSum τ).perm y ↔
      if hx : x.val < σ.size then
        if hy : y.val < σ.size then σ.perm ⟨x.val, hx⟩ < σ.perm ⟨y.val, hy⟩ else True
      else
        if hy : y.val < σ.size then False
        else τ.perm ⟨x.val - σ.size,
            by have := Nat.lt_of_lt_of_eq x.isLt (size_directSum σ τ); omega⟩ <
          τ.perm ⟨y.val - σ.size,
            by have := Nat.lt_of_lt_of_eq y.isLt (size_directSum σ τ); omega⟩ := by
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum]
  split_ifs with hx hy hy
  · exact Fin.lt_def.symm
  · have := (σ.perm ⟨x.val, hx⟩).isLt; exact iff_of_true (by omega) trivial
  · have := (σ.perm ⟨y.val, hy⟩).isLt; exact iff_of_false (by omega) id
  · exact (Nat.add_lt_add_iff_left (k := σ.size)).trans Fin.lt_def.symm

/-- Inflating a position in the left direct summand commutes with `directSum`. -/
theorem inflate_directSum_left (σ τ : PatternPerm) (s : Bool) {k : ℕ} (hk : k < σ.size) :
    (σ.pointInflate s ⟨k, hk⟩).directSum τ =
      (σ.directSum τ).pointInflate s ⟨k, by rw [size_directSum]; omega⟩ := by
  have hk' : k < (σ.directSum τ).size := by rw [size_directSum]; omega
  let k' : Fin (σ.directSum τ).size := ⟨k, hk'⟩
  have hsz : ((σ.pointInflate s ⟨k, hk⟩).directSum τ).size =
      ((σ.directSum τ).pointInflate s k').size := by
    rw [size_directSum, size_pointInflate, size_pointInflate, size_directSum]; omega
  refine eq_of_isOrderIsomorphic_cast hsz fun a b ↦ ?_
  have hal := Nat.lt_of_lt_of_eq a.isLt (size_directSum _ _)
  have hbl := Nat.lt_of_lt_of_eq b.isLt (size_directSum _ _)
  have hsz_inf : (σ.pointInflate s ⟨k, hk⟩).size = σ.size + 1 := size_pointInflate _ _ _
  set ca := collapsePos k' ((a.cast hsz).cast (size_pointInflate _ _ _))
  set cb := collapsePos k' ((b.cast hsz).cast (size_pointInflate _ _ _))
  have hca_lt : ca.val < σ.size ↔ a.val < (σ.pointInflate s ⟨k, hk⟩).size := by
    rw [hsz_inf]; simp only [ca, collapsePos, Fin.val_cast, k']; split_ifs <;> omega
  have hcb_lt : cb.val < σ.size ↔ b.val < (σ.pointInflate s ⟨k, hk⟩).size := by
    rw [hsz_inf]; simp only [cb, collapsePos, Fin.val_cast, k']; split_ifs <;> omega
  rw [lt_perm_directSum_iff, lt_perm_inflate_iff]
  by_cases ha : a.val < (σ.pointInflate s ⟨k, hk⟩).size <;>
    by_cases hb : b.val < (σ.pointInflate s ⟨k, hk⟩).size
  · rw [dite_eq_left ha, dite_eq_left hb, lt_perm_inflate_iff]
    let a' : Fin (σ.pointInflate s ⟨k, hk⟩).size := ⟨a.val, ha⟩
    let b' : Fin (σ.pointInflate s ⟨k, hk⟩).size := ⟨b.val, hb⟩
    have hc1 : (collapsePos ⟨k, hk⟩ (a'.cast hsz_inf)).val = ca.val := by
      simp only [ca, collapsePos, Fin.val_cast, a', k']
    have hc2 : (collapsePos ⟨k, hk⟩ (b'.cast hsz_inf)).val = cb.val := by
      simp only [cb, collapsePos, Fin.val_cast, b', k']
    have hceq : collapsePos ⟨k, hk⟩ (a'.cast hsz_inf) =
        collapsePos ⟨k, hk⟩ (b'.cast hsz_inf) ↔ ca = cb := by
      rw [Fin.ext_iff, Fin.ext_iff, hc1, hc2]
    by_cases heq : ca = cb
    · rw [ite_eq_left (hceq.mpr heq), ite_eq_left heq]; rfl
    · rw [ite_eq_right (hceq.not.mpr heq), ite_eq_right heq, lt_perm_directSum_iff,
        dite_eq_left (hca_lt.mpr ha), dite_eq_left (hcb_lt.mpr hb)]
      rw [show (⟨ca.val, hca_lt.mpr ha⟩ : Fin σ.size) = collapsePos ⟨k, hk⟩ (a'.cast hsz_inf)
          from Fin.ext hc1.symm,
        show (⟨cb.val, hcb_lt.mpr hb⟩ : Fin σ.size) = collapsePos ⟨k, hk⟩ (b'.cast hsz_inf)
          from Fin.ext hc2.symm]
  · have hne : ca ≠ cb := fun h ↦ by
      have h1 := hca_lt.mpr ha; have h2 := hcb_lt.not.mpr hb; rw [h] at h1; exact h2 h1
    rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne, lt_perm_directSum_iff,
      dite_eq_left (hca_lt.mpr ha), dite_eq_right (hcb_lt.not.mpr hb)]
  · have hne : ca ≠ cb := fun h ↦ by
      have h1 := hca_lt.not.mpr ha; have h2 := hcb_lt.mpr hb; rw [← h] at h2; exact h1 h2
    rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, lt_perm_directSum_iff,
      dite_eq_right (hca_lt.not.mpr ha), dite_eq_left (hcb_lt.mpr hb)]
  · have hca_ge := hca_lt.not.mpr ha; have hcb_ge := hcb_lt.not.mpr hb
    have hca_eq : ca.val = a.val - 1 := by
      simp only [ca, collapsePos, Fin.val_cast, k']
      rw [ite_eq_right (by rw [hsz_inf] at ha; omega)]
    have hcb_eq : cb.val = b.val - 1 := by
      simp only [cb, collapsePos, Fin.val_cast, k']
      rw [ite_eq_right (by rw [hsz_inf] at hb; omega)]
    rw [dite_eq_right ha, dite_eq_right hb]
    by_cases heq : ca = cb
    · have hab : a = b := Fin.ext (by
        have := congrArg Fin.val heq; rw [hca_eq, hcb_eq] at this; omega)
      rcases hab with rfl
      rw [ite_eq_left rfl]
      exact ⟨fun h ↦ (lt_irrefl _ h).elim, by
        rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩) <;> simp only [Fin.val_cast, k'] at h1 <;>
          rw [hsz_inf] at ha <;> omega⟩
    · rw [ite_eq_right heq, lt_perm_directSum_iff, dite_eq_right hca_ge, dite_eq_right hcb_ge]
      have hca_lt' := Nat.lt_of_lt_of_eq ca.isLt (size_directSum σ τ)
      have hcb_lt' := Nat.lt_of_lt_of_eq cb.isLt (size_directSum σ τ)
      have ha_eq : (⟨a.val - (σ.pointInflate s ⟨k, hk⟩).size,
          by have := hsz_inf; omega⟩ : Fin τ.size) = ⟨ca.val - σ.size, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hca_eq, hsz_inf]; omega)
      have hb_eq : (⟨b.val - (σ.pointInflate s ⟨k, hk⟩).size,
          by have := hsz_inf; omega⟩ : Fin τ.size) = ⟨cb.val - σ.size, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hcb_eq, hsz_inf]; omega)
      rw [ha_eq, hb_eq]

/-- Inflating a position in the right direct summand commutes with `directSum`. -/
theorem inflate_directSum_right (σ τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    σ.directSum (τ.pointInflate s k) =
      (σ.directSum τ).pointInflate s ⟨σ.size + k.val, by rw [size_directSum]; omega⟩ := by
  have hk' : σ.size + k.val < (σ.directSum τ).size := by rw [size_directSum]; omega
  let k' : Fin (σ.directSum τ).size := ⟨σ.size + k.val, hk'⟩
  have hsz : (σ.directSum (τ.pointInflate s k)).size =
      ((σ.directSum τ).pointInflate s k').size := by
    rw [size_directSum, size_pointInflate, size_pointInflate, size_directSum]; omega
  refine eq_of_isOrderIsomorphic_cast hsz fun a b ↦ ?_
  have hal := Nat.lt_of_lt_of_eq a.isLt (size_directSum _ _)
  have hbl := Nat.lt_of_lt_of_eq b.isLt (size_directSum _ _)
  have hsz_inf : (τ.pointInflate s k).size = τ.size + 1 := size_pointInflate _ _ _
  set ca := collapsePos k' ((a.cast hsz).cast (size_pointInflate _ _ _))
  set cb := collapsePos k' ((b.cast hsz).cast (size_pointInflate _ _ _))
  have hca_lt : ca.val < σ.size ↔ a.val < σ.size := by
    simp only [ca, collapsePos, Fin.val_cast, k']; split_ifs <;> omega
  have hcb_lt : cb.val < σ.size ↔ b.val < σ.size := by
    simp only [cb, collapsePos, Fin.val_cast, k']; split_ifs <;> omega
  rw [lt_perm_directSum_iff, lt_perm_inflate_iff]
  by_cases ha : a.val < σ.size <;> by_cases hb : b.val < σ.size
  · have hca_eq : ca.val = a.val := by
      simp only [ca, collapsePos, Fin.val_cast, k']; exact ite_eq_left (by omega)
    have hcb_eq : cb.val = b.val := by
      simp only [cb, collapsePos, Fin.val_cast, k']; exact ite_eq_left (by omega)
    rw [dite_eq_left ha, dite_eq_left hb]
    by_cases heq : ca = cb
    · have hab : a = b := Fin.ext (by have := congrArg Fin.val heq; omega)
      rcases hab with rfl
      rw [ite_eq_left rfl]
      exact ⟨fun h ↦ (lt_irrefl _ h).elim, by
        rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩) <;> simp only [Fin.val_cast, k'] at h1 <;> omega⟩
    · rw [ite_eq_right heq, lt_perm_directSum_iff, dite_eq_left (hca_lt.mpr ha),
        dite_eq_left (hcb_lt.mpr hb)]
      rw [show (⟨ca.val, hca_lt.mpr ha⟩ : Fin σ.size) = ⟨a.val, ha⟩ from Fin.ext hca_eq,
        show (⟨cb.val, hcb_lt.mpr hb⟩ : Fin σ.size) = ⟨b.val, hb⟩ from Fin.ext hcb_eq]
  · have hne : ca ≠ cb := fun h ↦ by
      have h1 := hca_lt.mpr ha; have h2 := hcb_lt.not.mpr hb; rw [h] at h1; exact h2 h1
    rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne, lt_perm_directSum_iff,
      dite_eq_left (hca_lt.mpr ha), dite_eq_right (hcb_lt.not.mpr hb)]
  · have hne : ca ≠ cb := fun h ↦ by
      have h1 := hca_lt.not.mpr ha; have h2 := hcb_lt.mpr hb; rw [← h] at h2; exact h1 h2
    rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, lt_perm_directSum_iff,
      dite_eq_right (hca_lt.not.mpr ha), dite_eq_left (hcb_lt.mpr hb)]
  · rw [dite_eq_right ha, dite_eq_right hb, lt_perm_inflate_iff]
    let a' : Fin (τ.pointInflate s k).size := ⟨a.val - σ.size, by have := hsz_inf; omega⟩
    let b' : Fin (τ.pointInflate s k).size := ⟨b.val - σ.size, by have := hsz_inf; omega⟩
    have hca_ge := hca_lt.not.mpr ha; have hcb_ge := hcb_lt.not.mpr hb
    have hca_lt' := Nat.lt_of_lt_of_eq ca.isLt (size_directSum σ τ)
    have hcb_lt' := Nat.lt_of_lt_of_eq cb.isLt (size_directSum σ τ)
    have hc1 : (collapsePos k (a'.cast hsz_inf)).val = ca.val - σ.size := by
      simp only [ca, collapsePos, Fin.val_cast, a', k']; split_ifs <;> omega
    have hc2 : (collapsePos k (b'.cast hsz_inf)).val = cb.val - σ.size := by
      simp only [cb, collapsePos, Fin.val_cast, b', k']; split_ifs <;> omega
    have hceq : collapsePos k (a'.cast hsz_inf) = collapsePos k (b'.cast hsz_inf) ↔ ca = cb := by
      rw [Fin.ext_iff, Fin.ext_iff, hc1, hc2]; omega
    by_cases heq : ca = cb
    · rw [ite_eq_left (hceq.mpr heq), ite_eq_left heq]
      simp only [Fin.val_cast, k']
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ <;>
        [exact Or.inl ⟨hs, by omega, by omega⟩; exact Or.inr ⟨hs, by omega, by omega⟩;
         exact Or.inl ⟨hs, by omega, by omega⟩; exact Or.inr ⟨hs, by omega, by omega⟩]
    · rw [ite_eq_right (hceq.not.mpr heq), ite_eq_right heq, lt_perm_directSum_iff,
        dite_eq_right hca_ge, dite_eq_right hcb_ge]
      rw [show (⟨ca.val - σ.size, by omega⟩ : Fin τ.size) = collapsePos k (a'.cast hsz_inf)
          from Fin.ext hc1.symm,
        show (⟨cb.val - σ.size, by omega⟩ : Fin τ.size) = collapsePos k (b'.cast hsz_inf)
          from Fin.ext hc2.symm]

/-- Complementing an inflated permutation flips the inflation sign:
`(τ.pointInflate s k).complement = τ.complement.pointInflate (!s) k`. -/
@[simp, grind =] theorem complement_pointInflate (τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    (τ.pointInflate s k).complement =
      τ.complement.pointInflate (!s) (k.cast (size_complement τ).symm) := by
  let k' := k.cast (size_complement τ).symm
  have hsz : (τ.pointInflate s k).complement.size = (τ.complement.pointInflate (!s) k').size := rfl
  refine eq_of_isOrderIsomorphic_cast hsz fun a b ↦ ?_
  let a' : Fin (τ.pointInflate s k).size := a.cast (size_complement _)
  let b' : Fin (τ.pointInflate s k).size := b.cast (size_complement _)
  change ((τ.pointInflate s k).perm a').rev < ((τ.pointInflate s k).perm b').rev ↔
    (τ.complement.pointInflate (!s) k').perm (a.cast hsz) <
    (τ.complement.pointInflate (!s) k').perm (b.cast hsz)
  rw [Fin.rev_lt_rev, lt_perm_inflate_iff, lt_perm_inflate_iff]
  have hc : ∀ x : Fin (τ.pointInflate s k).complement.size,
      (collapsePos k' ((x.cast hsz).cast (size_pointInflate _ _ _))).val =
        (collapsePos k ((x.cast (size_complement _)).cast (size_pointInflate _ _ _))).val :=
    fun x ↦ by simp only [collapsePos, Fin.val_cast, k']
  have hceq : collapsePos k (b'.cast (size_pointInflate τ s k)) =
        collapsePos k (a'.cast (size_pointInflate τ s k)) ↔
      collapsePos k' ((a.cast hsz).cast (size_pointInflate _ _ _)) =
        collapsePos k' ((b.cast hsz).cast (size_pointInflate _ _ _)) := by
    rw [Fin.ext_iff, Fin.ext_iff, hc a, hc b, eq_comm]
  by_cases heq : collapsePos k' ((a.cast hsz).cast (size_pointInflate _ _ _)) =
      collapsePos k' ((b.cast hsz).cast (size_pointInflate _ _ _))
  · rw [ite_eq_left (hceq.mpr heq), ite_eq_left heq]
    rcases (collapsePos_eq_iff k').mp heq with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hab : a = b := Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h)
      rcases hab with rfl
      exact ⟨by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;>
                simp only [a', b', Fin.val_cast] at h1 h2 <;> omega,
             by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;>
                simp only [Fin.val_cast] at h1 h2 <;> omega⟩
    · simp only [Fin.val_cast, k', a', b'] at ha hb ⊢
      cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and, false_or, or_false] <;>
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
    · simp only [Fin.val_cast, k', a', b'] at ha hb ⊢
      cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and, false_or, or_false] <;>
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  · rw [ite_eq_right (hceq.not.mpr heq), ite_eq_right heq]
    have ha_eq : (collapsePos k' ((a.cast hsz).cast (size_pointInflate _ _ _))).cast
        (size_complement τ) = collapsePos k (a'.cast (size_pointInflate τ s k)) := Fin.ext (hc a)
    have hb_eq : (collapsePos k' ((b.cast hsz).cast (size_pointInflate _ _ _))).cast
        (size_complement τ) = collapsePos k (b'.cast (size_pointInflate τ s k)) := Fin.ext (hc b)
    change τ.perm (collapsePos k (b'.cast _)) < τ.perm (collapsePos k (a'.cast _)) ↔
      (τ.perm ((collapsePos k' ((a.cast hsz).cast _)).cast (size_complement τ))).rev <
      (τ.perm ((collapsePos k' ((b.cast hsz).cast _)).cast (size_complement τ))).rev
    rw [ha_eq, hb_eq, Fin.rev_lt_rev]

/-- Inflating a position in the left skew summand commutes with `skewSum`. -/
theorem inflate_skewSum_left (σ τ : PatternPerm) (s : Bool) {k : ℕ} (hk : k < σ.size) :
    (σ.pointInflate s ⟨k, hk⟩).skewSum τ =
      (σ.skewSum τ).pointInflate s ⟨k, by rw [size_skewSum]; omega⟩ := by
  have hk' : k < (σ.complement.directSum τ.complement).size := by
    rw [size_directSum, size_complement]; omega
  have h1 : (σ.pointInflate s ⟨k, hk⟩).skewSum τ =
      ((σ.complement.directSum τ.complement).pointInflate (!s) ⟨k, hk'⟩).complement := by
    rw [skewSum_eq_complement_directSum, complement_pointInflate]
    exact congrArg complement (inflate_directSum_left σ.complement τ.complement (!s)
      (by rw [size_complement]; exact hk))
  rw [h1, complement_pointInflate, Bool.not_not]
  exact inflate_congr (skewSum_eq_complement_directSum σ τ).symm s rfl

/-- Inflating a position in the right skew summand commutes with `skewSum`. -/
theorem inflate_skewSum_right (σ τ : PatternPerm) (s : Bool) (k : Fin τ.size) :
    σ.skewSum (τ.pointInflate s k) =
      (σ.skewSum τ).pointInflate s ⟨σ.size + k.val, by rw [size_skewSum]; omega⟩ := by
  have hk' : σ.complement.size + k.val < (σ.complement.directSum τ.complement).size := by
    simp only [size_directSum, size_complement]; omega
  have h1 : σ.skewSum (τ.pointInflate s k) =
      ((σ.complement.directSum τ.complement).pointInflate (!s)
        ⟨σ.complement.size + k.val, hk'⟩).complement := by
    rw [skewSum_eq_complement_directSum, complement_pointInflate]
    exact congrArg complement (inflate_directSum_right σ.complement τ.complement (!s)
      (k.cast (size_complement τ).symm))
  rw [h1, complement_pointInflate, Bool.not_not]
  exact inflate_congr (skewSum_eq_complement_directSum σ τ).symm s (by simp)

end DeleteAndInflate

end PatternPerm
