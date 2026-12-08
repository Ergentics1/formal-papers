module

public import PaperLib.Topology.Digital.BoxerHomotopy
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Digital Cycle Winding Degree, Homotopy Lifting, and Contractibility Separation

This module establishes the discrete winding-degree and covering-lift obstruction on cycle graphs
`SimpleGraph.cycleGraph l` for Boxer digital homotopy: pointed Boxer contractibility of `C_4`,
discrete winding sums and homotopy lifting to `intLineGraph` proving non-contractibility of `C_l`
for all `l ≥ 5`, the `C_4` diagonal-evasion witness, and separation / thinning witnesses.
-/

@[expose] public section

namespace SimpleGraph

variable {V W U : Type*}

/-! ### 4. Cycle Contractibility (`C_4` vs `C_l` for `5 ≤ l`) and Winding Lifting -/

private def cycleGraphShiftIso : (l : ℕ) → Fin l → cycleGraph l ≃g cycleGraph l
  | 0, k => k.elim0
  | 1, _ => Iso.refl
  | _ + 2, k =>
    { toEquiv := Equiv.addRight k
      map_rel_iff' := by simp [cycleGraph_adj] }

private def c4ContractStep (x : Fin 4) : Fin 4 :=
  if x = 0 ∨ x = 3 then 0 else 1

private def c4ContractHom (x : Fin 4) (t : ℤ) : Fin 4 :=
  if t = 0 then x else if t = 1 then c4ContractStep x else 0

private lemma digitalContinuous_c4ContractStep :
    (cycleGraph 4).DigitalContinuous (cycleGraph 4) c4ContractStep := by
  rw [digitalContinuous_iff]
  intro x y
  fin_cases x <;> fin_cases y <;> decide

private lemma isPointedDigitalContractible_cycleGraph_four_zero :
    (cycleGraph 4).IsPointedBoxerContractible 0 := by
  let H : Fin 4 → Set.Icc (0 : ℤ) 2 → Fin 4 := fun x t ↦ c4ContractHom x t.1
  have hicc : ∀ z : Set.Icc (0 : ℤ) 2, z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 := fun z ↦ by
    have hz0 := z.2.1
    have hz2 : z.1 ≤ 2 := by simpa using z.2.2
    omega
  refine ⟨2, by decide, H, fun x ↦ rfl, fun x ↦ rfl, fun t ↦ ?_,
    fun x s t hst ↦ ?_, fun t x hx ↦ ?_⟩
  · rcases hicc t with ht' | ht' | ht'
    · simpa [H, c4ContractHom, ht'] using digitalContinuous_id (cycleGraph 4)
    · simpa [H, c4ContractHom, ht'] using digitalContinuous_c4ContractStep
    · simp only [H, c4ContractHom, ht']
      exact digitalContinuous_const (cycleGraph 4) (cycleGraph 4) (0 : Fin 4)
  · rw [digitalIntervalGraph_adj, abs_eq zero_le_one] at hst
    rcases hicc s with hs' | hs' | hs' <;> rcases hicc t with ht' | ht' | ht' <;>
      first | omega | (simp only [H, hs', ht']; fin_cases x <;> decide)
  · rcases hx with rfl
    refine ⟨?_, rfl⟩
    rcases hicc t with ht' | ht' | ht' <;> simp [H, c4ContractHom, ht', c4ContractStep]

/-- The `4`-cycle `SimpleGraph.cycleGraph 4` is pointed digitally contractible at every vertex. -/
theorem isPointedDigitalContractible_cycleGraph_four (x₀ : Fin 4) :
    (cycleGraph 4).IsPointedBoxerContractible x₀ := by
  have h0 := isPointedDigitalContractible_cycleGraph_four_zero
  have hshift := ((cycleGraphShiftIso 4 x₀).isPointedDigitalContractible_iff 0).mp h0
  simpa [cycleGraphShiftIso] using hshift

/-- Unique signed step `cycleStepDelta a b ∈ {-1, 0, 1}` along the `l`-cycle from `a` to `b`
(equal to `1` if `b = a + 1`, `-1` if `a = b + 1` and `b ≠ a + 1`, and `0` otherwise). -/
def cycleStepDelta {l : ℕ} [NeZero l] (a b : Fin l) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

/-- Definitional expansion of `SimpleGraph.cycleStepDelta`. -/
lemma cycleStepDelta_def {l : ℕ} [NeZero l] (a b : Fin l) :
    cycleStepDelta a b = if b = a + 1 then 1 else if a = b + 1 then -1 else 0 :=
  rfl

/-- Every cycle step difference has absolute value at most `1`. -/
lemma abs_cycleStepDelta_le_one {l : ℕ} [NeZero l] (a b : Fin l) :
    |cycleStepDelta a b| ≤ 1 := by
  rw [cycleStepDelta_def]
  split_ifs <;> norm_num

private lemma fin_val_one_of_lt {l : ℕ} [NeZero l] (hl : 2 ≤ l) :
    ((1 : Fin l) : ℕ) = 1 := by
  have h : ((1 : Fin l) : ℕ) = 1 % l := rfl
  rw [h, Nat.mod_eq_of_lt (by omega)]

private lemma fin_ne_add_one {l : ℕ} [NeZero l] (hl : 2 ≤ l) (a : Fin l) : a ≠ a + 1 := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [Fin.val_add, fin_val_one_of_lt hl] at hval
  rcases Nat.lt_or_ge (a.val + 1) l with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have ha : a.val + 1 = l := by have := a.isLt; omega
    rw [ha, Nat.mod_self] at hval; omega

private lemma fin_add_one_ne_of_add_one {l : ℕ} [NeZero l] (hl : 3 ≤ l) {a b : Fin l}
    (hab : a = b + 1) : b ≠ a + 1 := fun hba ↦ by
  have h2 : a = a + ((1 : Fin l) + 1) := by rw [← add_assoc, ← hba, ← hab]
  have h11 : (1 : Fin l) + 1 = 0 := by rw [← add_right_inj a, add_zero]; exact h2.symm
  have hval := congrArg Fin.val h11
  rw [Fin.val_add, fin_val_one_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  simp at hval

/-- On `cycleGraph l` with `3 ≤ l`, any equal or adjacent pair `a, b` satisfies
`b.val - a.val ≡ cycleStepDelta a b [ZMOD l]`. -/
theorem cycleStepDelta_dvd {l : ℕ} [NeZero l] (hl : 3 ≤ l) {a b : Fin l}
    (h : a = b ∨ (cycleGraph l).Adj a b) :
    (l : ℤ) ∣ ((b.val : ℤ) - (a.val : ℤ) - cycleStepDelta a b) := by
  have hsucc_dvd : ∀ u v : Fin l, v = u + 1 →
      (l : ℤ) ∣ ((v.val : ℤ) - (u.val : ℤ) - 1) := by
    intro u v huv; subst huv
    have hva : (u + 1).val = (u.val + 1) % l := by rw [Fin.val_add, fin_val_one_of_lt (by omega)]
    rcases Nat.lt_or_ge (u.val + 1) l with hlt | hge
    · rw [hva, Nat.mod_eq_of_lt hlt]; push_cast; ring_nf; exact dvd_zero _
    · have hu_eq : u.val + 1 = l := by have := u.isLt; omega
      rw [hva, hu_eq, Nat.mod_self, Nat.cast_zero]; refine ⟨-1, ?_⟩; omega
  rcases h with rfl | hadj
  · have hne1 := fin_ne_add_one (by omega) a
    have hdelta : cycleStepDelta a a = 0 := by
      dsimp only [cycleStepDelta]; split_ifs with h1 <;> [exact absurd h1 hne1; rfl]
    rw [hdelta]; simp
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hba | hab
    · have hdelta : cycleStepDelta a b = 1 := by dsimp only [cycleStepDelta]; split_ifs; rfl
      rw [hdelta]; exact hsucc_dvd a b hba
    · have hne := fin_add_one_ne_of_add_one hl hab
      have hdelta : cycleStepDelta a b = -1 := by
        dsimp only [cycleStepDelta]; split_ifs <;> [contradiction; rfl]
      rw [hdelta, show (b.val : ℤ) - a.val - (-1) = -((a.val : ℤ) - b.val - 1) by ring]
      exact dvd_neg.mpr (hsucc_dvd b a hab)

/-- Total signed winding sum `∑ i : Fin l, cycleStepDelta (f i) (f (i + 1))` of
`f : Fin l → Fin l`. -/
def cycleMapWindingSum {l : ℕ} [NeZero l] (f : Fin l → Fin l) : ℤ :=
  ∑ i : Fin l, cycleStepDelta (f i) (f (i + 1))

/-- Discrete winding degree `(cycleMapWindingSum f) / l` of a self-map `f : Fin l → Fin l`. -/
def cycleMapDeg {l : ℕ} [NeZero l] (f : Fin l → Fin l) : ℤ :=
  cycleMapWindingSum f / l

/-- Definitional expansion of `SimpleGraph.cycleMapWindingSum`. -/
lemma cycleMapWindingSum_def {l : ℕ} [NeZero l] (f : Fin l → Fin l) :
    cycleMapWindingSum f = ∑ i : Fin l, cycleStepDelta (f i) (f (i + 1)) :=
  rfl

/-- Definitional expansion of `SimpleGraph.cycleMapDeg`. -/
lemma cycleMapDeg_def {l : ℕ} [NeZero l] (f : Fin l → Fin l) :
    cycleMapDeg f = cycleMapWindingSum f / l :=
  rfl

/-- For `3 ≤ l`, the winding sum of any digitally continuous map `cycleGraph l → cycleGraph l` is
divisible by `l`. -/
theorem cycleMapWindingSum_dvd {l : ℕ} [NeZero l] (hl : 3 ≤ l) {f : Fin l → Fin l}
    (hf : (cycleGraph l).DigitalContinuous (cycleGraph l) f) :
    (l : ℤ) ∣ cycleMapWindingSum f := by
  have hterm : ∀ i : Fin l, (l : ℤ) ∣
      (((f (i + 1)).val : ℤ) - (f i).val - cycleStepDelta (f i) (f (i + 1))) := fun i ↦
    cycleStepDelta_dvd hl (hf (TauCeti.cycleGraph_adj_add_one hl i))
  have hsum_dvd : (l : ℤ) ∣
      ∑ i : Fin l, (((f (i + 1)).val : ℤ) - (f i).val - cycleStepDelta (f i) (f (i + 1))) :=
    Finset.dvd_sum fun i _ ↦ hterm i
  have htele : ∑ i : Fin l, (((f (i + 1)).val : ℤ) - (f i).val) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin l, ((f (i + 1)).val : ℤ) = ∑ i : Fin l, ((f i).val : ℤ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin l)) (fun i : Fin l ↦ ((f i).val : ℤ))
    omega
  rw [Finset.sum_sub_distrib, htele, zero_sub, ← cycleMapWindingSum_def] at hsum_dvd
  exact dvd_neg.mp hsum_dvd

/-- Multiplication identity `l * cycleMapDeg f = cycleMapWindingSum f` for digitally continuous
maps on `cycleGraph l` (`3 ≤ l`). -/
theorem mul_cycleMapDeg {l : ℕ} [NeZero l] (hl : 3 ≤ l) {f : Fin l → Fin l}
    (hf : (cycleGraph l).DigitalContinuous (cycleGraph l) f) :
    (l : ℤ) * cycleMapDeg f = cycleMapWindingSum f :=
  Int.mul_ediv_cancel' (cycleMapWindingSum_dvd hl hf)

/-- The identity map on `cycleGraph l` (`3 ≤ l`) has winding degree `1`. -/
@[simp]
theorem cycleMapDeg_id {l : ℕ} [NeZero l] (hl : 3 ≤ l) :
    cycleMapDeg (id : Fin l → Fin l) = 1 := by
  rw [cycleMapDeg_def, cycleMapWindingSum_def]
  dsimp only [id_eq]
  have hsum : ∑ i : Fin l, cycleStepDelta i (i + 1) = (l : ℤ) := by
    simp [cycleStepDelta_def]
  rw [hsum, Int.ediv_self (by omega)]

/-- Every constant map on `cycleGraph l` (`3 ≤ l`) has winding degree `0`. -/
@[simp]
theorem cycleMapDeg_const {l : ℕ} [NeZero l] (hl : 3 ≤ l) (c : Fin l) :
    cycleMapDeg (fun _ : Fin l ↦ c) = 0 := by
  rw [cycleMapDeg_def, cycleMapWindingSum_def]
  have hne := fin_ne_add_one (by omega) c
  have hstep : cycleStepDelta c c = 0 := by
    dsimp only [cycleStepDelta]
    split_ifs with h1
    · exact absurd h1 hne
    · rfl
  have hsum : ∑ _i : Fin l, cycleStepDelta c c = 0 := by simp [hstep]
  rw [hsum, Int.zero_ediv]

private lemma fin_ofNat_add_one {l : ℕ} [NeZero l] (hl : 2 ≤ l) (k : ℕ) :
    Fin.ofNat l (k + 1) = Fin.ofNat l k + 1 := by
  ext
  change (k + 1) % l = ((k % l) + ((1 : Fin l) : ℕ)) % l
  rw [fin_val_one_of_lt hl, Nat.mod_add_mod]

private lemma fin_ofNat_val_self {l : ℕ} [NeZero l] (i : Fin l) :
    Fin.ofNat l i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma fin_ofNat_last {l : ℕ} [NeZero l] :
    Fin.ofNat l (Fin.last l).val = 0 := by
  ext
  change l % l = 0 % l
  simp

/-- Canonical discrete lift `Fin (l + 1) → ℤ` of a map `f : Fin l → Fin l` starting at `a₀`. -/
def cycleMapLift {l : ℕ} [NeZero l] (f : Fin l → Fin l) (a₀ : ℤ) (i : Fin (l + 1)) : ℤ :=
  a₀ + ∑ j ∈ Finset.range i.val,
    cycleStepDelta (f (Fin.ofNat l j)) (f (Fin.ofNat l (j + 1)))

/-- Definitional expansion of `SimpleGraph.cycleMapLift`. -/
lemma cycleMapLift_def {l : ℕ} [NeZero l] (f : Fin l → Fin l) (a₀ : ℤ) (i : Fin (l + 1)) :
    cycleMapLift f a₀ i =
      a₀ + ∑ j ∈ Finset.range i.val,
        cycleStepDelta (f (Fin.ofNat l j)) (f (Fin.ofNat l (j + 1))) :=
  rfl

/-- At `i = 0`, `SimpleGraph.cycleMapLift` evaluates to the initial base value `a₀`. -/
@[simp]
lemma cycleMapLift_zero {l : ℕ} [NeZero l] (f : Fin l → Fin l) (a₀ : ℤ) :
    cycleMapLift f a₀ 0 = a₀ := by
  simp [cycleMapLift_def]

/-- Total shift of `SimpleGraph.cycleMapLift` over `[0, l]` equals `cycleMapWindingSum f`. -/
theorem cycleMapLift_last_sub_zero {l : ℕ} [NeZero l] (hl : 2 ≤ l) (f : Fin l → Fin l) (a₀ : ℤ) :
    cycleMapLift f a₀ (Fin.last l) - cycleMapLift f a₀ 0 = cycleMapWindingSum f := by
  rw [cycleMapLift_def, cycleMapLift_zero, add_sub_cancel_left, cycleMapWindingSum_def,
    Fin.val_last, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fin_ofNat_add_one hl, fin_ofNat_val_self]

private lemma sum_fin_succ_sub_castSucc {l : ℕ} (F : Fin (l + 1) → ℤ) :
    ∑ i : Fin l, (F i.succ - F i.castSucc) = F (Fin.last l) - F 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i ↦ F i.castSucc)
    have h1 : ∀ i : Fin l, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    have h2 : (Fin.last l).succ = Fin.last (l + 1) := Fin.succ_last l
    simp only [h1] at hih ⊢
    rw [hih, h2, Fin.castSucc_zero]
    ring

/-- Recursive `ℕ`-indexed slice used to construct `SimpleGraph.cycleHomotopyLift`. -/
def cycleHomotopyLiftAt {l m : ℕ} [NeZero l] (H : Fin l → Set.Icc (0 : ℤ) m → Fin l)
    (a₀ : ℤ) : ℕ → Fin (l + 1) → ℤ
  | 0 => cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) a₀
  | k + 1 => fun i ↦
    if hk : (k + 1 : ℤ) ≤ m then
      cycleHomotopyLiftAt H a₀ k i +
        cycleStepDelta (H (Fin.ofNat l i.val) ⟨k, Int.natCast_nonneg k, by omega⟩)
          (H (Fin.ofNat l i.val) ⟨k + 1, by omega, hk⟩)
    else cycleHomotopyLiftAt H a₀ k i

/-- Lifted integer homotopy `Fin (l + 1) → [0, m]_ℤ → ℤ` associated with a homotopy
`H : Fin l → [0, m]_ℤ → Fin l` and initial lift `a₀ : ℤ`. -/
def cycleHomotopyLift {l m : ℕ} [NeZero l] (H : Fin l → Set.Icc (0 : ℤ) m → Fin l)
    (a₀ : ℤ) (i : Fin (l + 1)) (t : Set.Icc (0 : ℤ) m) : ℤ :=
  cycleHomotopyLiftAt H a₀ t.1.natAbs i

/-- Definitional expansion of `SimpleGraph.cycleHomotopyLift`. -/
lemma cycleHomotopyLift_def {l m : ℕ} [NeZero l] (H : Fin l → Set.Icc (0 : ℤ) m → Fin l)
    (a₀ : ℤ) (i : Fin (l + 1)) (t : Set.Icc (0 : ℤ) m) :
    cycleHomotopyLift H a₀ i t = cycleHomotopyLiftAt H a₀ t.1.natAbs i :=
  rfl

private lemma cycleHomotopyLiftAt_mod_and_step {l m : ℕ} [NeZero l] (hl : 5 ≤ l)
    {H : Fin l → Set.Icc (0 : ℤ) m → Fin l}
    (hsp : ∀ t, (cycleGraph l).DigitalContinuous (cycleGraph l) (fun x ↦ H x t))
    (htm : ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous (cycleGraph l) (H x))
    (a₀ : ℤ) :
    ∀ k : ℕ, (hk : (k : ℤ) ≤ m) →
      (∀ i : Fin (l + 1),
        (l : ℤ) ∣ (cycleHomotopyLiftAt H a₀ k i - a₀ +
          (H 0 ⟨0, by simp⟩).val - (H (Fin.ofNat l i.val) ⟨k, Int.natCast_nonneg k, hk⟩).val)) ∧
      ∀ i : Fin l,
        cycleHomotopyLiftAt H a₀ k i.succ - cycleHomotopyLiftAt H a₀ k i.castSucc =
          cycleStepDelta (H (Fin.ofNat l i.val) ⟨k, Int.natCast_nonneg k, hk⟩)
            (H (Fin.ofNat l (i.val + 1)) ⟨k, Int.natCast_nonneg k, hk⟩)
  | 0, hk => by
    have h0_cont := hsp ⟨0, by simp⟩
    have hpt0 : (⟨((0 : ℕ) : ℤ), Int.natCast_nonneg 0, hk⟩ : Set.Icc (0 : ℤ) m) = ⟨0, by simp⟩ :=
      rfl
    have hmod_k : ∀ n : ℕ, (hn : n ≤ l) →
        (l : ℤ) ∣ (cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) a₀ ⟨n, Nat.lt_succ_of_le hn⟩ - a₀ +
          (H 0 ⟨0, by simp⟩).val - (H (Fin.ofNat l n) ⟨0, by simp⟩).val) := by
      intro n
      induction n with
      | zero => intro _; rw [cycleMapLift_def]; simp
      | succ n ihn =>
        intro hn
        have hlift : cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) a₀ ⟨n + 1, Nat.lt_succ_of_le hn⟩ =
            cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) a₀
              ⟨n, Nat.lt_succ_of_le (Nat.le_of_lt hn)⟩ +
              cycleStepDelta (H (Fin.ofNat l n) ⟨0, by simp⟩)
                (H (Fin.ofNat l (n + 1)) ⟨0, by simp⟩) := by
          simp [cycleMapLift_def, Finset.sum_range_succ, add_assoc]
        have hadj : (cycleGraph l).Adj (Fin.ofNat l n) (Fin.ofNat l (n + 1)) := by
          rw [fin_ofNat_add_one (by omega)]
          exact TauCeti.cycleGraph_adj_add_one (by omega) (Fin.ofNat l n)
        have hsub := dvd_sub (ihn (Nat.le_of_lt hn)) (cycleStepDelta_dvd (by omega) (h0_cont hadj))
        rw [hlift]; convert hsub using 1; ring
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [cycleHomotopyLiftAt, hpt0] using hmod_k i.val (Nat.le_of_lt_succ i.isLt)
    · rw [hpt0]
      simp only [cycleHomotopyLiftAt, cycleMapLift_def, Fin.val_succ, Fin.val_castSucc,
        Finset.sum_range_succ]
      ring
  | k + 1, hk => by
    have hk' : (k : ℤ) ≤ m := by omega
    have ih := cycleHomotopyLiftAt_mod_and_step hl hsp htm a₀ k hk'
    let τ : Set.Icc (0 : ℤ) m := ⟨k, Int.natCast_nonneg k, hk'⟩
    let τ' : Set.Icc (0 : ℤ) m := ⟨(k : ℤ) + 1, by omega, by exact_mod_cast hk⟩
    have hpt' : (⟨((k + 1 : ℕ) : ℤ), Int.natCast_nonneg _, hk⟩ : Set.Icc (0 : ℤ) m) = τ' := by
      ext; push_cast; rfl
    rw [hpt']
    have hadj_t : (digitalIntervalGraph 0 m).Adj τ τ' := by
      rw [digitalIntervalGraph_adj]; norm_num [τ, τ']
    have hk_succ : (k + 1 : ℤ) ≤ m := by exact_mod_cast hk
    have hsucc_eq : ∀ j : Fin (l + 1), cycleHomotopyLiftAt H a₀ (k + 1) j =
        cycleHomotopyLiftAt H a₀ k j +
          cycleStepDelta (H (Fin.ofNat l j.val) τ) (H (Fin.ofNat l j.val) τ') := fun j ↦ by
      simp [cycleHomotopyLiftAt, hk_succ, τ, τ']
    have hmod' : ∀ i : Fin (l + 1),
        (l : ℤ) ∣ (cycleHomotopyLiftAt H a₀ (k + 1) i - a₀ +
          (H 0 ⟨0, by simp⟩).val - (H (Fin.ofNat l i.val) τ').val) := fun i ↦ by
      rw [hsucc_eq i]
      have hsub := dvd_sub (ih.1 i)
        (cycleStepDelta_dvd (by omega) (htm (Fin.ofNat l i.val) hadj_t))
      convert hsub using 1; ring
    refine ⟨hmod', fun i ↦ ?_⟩
    have hi_succ : Fin.ofNat l i.succ.val = Fin.ofNat l (i.val + 1) := rfl
    have hi_cast : Fin.ofNat l i.castSucc.val = Fin.ofNat l i.val := rfl
    have hD_eq : cycleHomotopyLiftAt H a₀ (k + 1) i.succ -
          cycleHomotopyLiftAt H a₀ (k + 1) i.castSucc =
        cycleStepDelta (H (Fin.ofNat l i.val) τ) (H (Fin.ofNat l (i.val + 1)) τ) +
          cycleStepDelta (H (Fin.ofNat l (i.val + 1)) τ) (H (Fin.ofNat l (i.val + 1)) τ') -
          cycleStepDelta (H (Fin.ofNat l i.val) τ) (H (Fin.ofNat l i.val) τ') := by
      rw [hsucc_eq i.succ, hsucc_eq i.castSucc, hi_succ, hi_cast]
      have hstep := ih.2 i; dsimp only [τ] at hstep ⊢; linarith
    let Δ' := cycleStepDelta (H (Fin.ofNat l i.val) τ') (H (Fin.ofNat l (i.val + 1)) τ')
    have hD_mod : (l : ℤ) ∣
        ((cycleHomotopyLiftAt H a₀ (k + 1) i.succ -
          cycleHomotopyLiftAt H a₀ (k + 1) i.castSucc) -
          ((H (Fin.ofNat l (i.val + 1)) τ').val - (H (Fin.ofNat l i.val) τ').val)) := by
      have hsub := dvd_sub (hmod' i.succ) (hmod' i.castSucc)
      rw [hi_succ, hi_cast] at hsub; convert hsub using 1; ring
    have hadj_x : (cycleGraph l).Adj (Fin.ofNat l i.val) (Fin.ofNat l (i.val + 1)) := by
      rw [fin_ofNat_add_one (by omega)]
      exact TauCeti.cycleGraph_adj_add_one (by omega) (Fin.ofNat l i.val)
    have hdvd_diff : (l : ℤ) ∣
        ((cycleHomotopyLiftAt H a₀ (k + 1) i.succ -
          cycleHomotopyLiftAt H a₀ (k + 1) i.castSucc) - Δ') := by
      have hadd := dvd_add hD_mod (cycleStepDelta_dvd (by omega) (hsp τ' hadj_x))
      convert hadd using 1; ring
    have habs : |(cycleHomotopyLiftAt H a₀ (k + 1) i.succ -
          cycleHomotopyLiftAt H a₀ (k + 1) i.castSucc) - Δ'| < (l : ℤ) := by
      rw [hD_eq]
      have h1 := abs_cycleStepDelta_le_one (H (Fin.ofNat l i.val) τ)
        (H (Fin.ofNat l (i.val + 1)) τ)
      have h2 := abs_cycleStepDelta_le_one (H (Fin.ofNat l (i.val + 1)) τ)
        (H (Fin.ofNat l (i.val + 1)) τ')
      have h3 := abs_cycleStepDelta_le_one (H (Fin.ofNat l i.val) τ) (H (Fin.ofNat l i.val) τ')
      have h4 := abs_cycleStepDelta_le_one (H (Fin.ofNat l i.val) τ')
        (H (Fin.ofNat l (i.val + 1)) τ')
      rw [abs_le] at h1 h2 h3 h4; rw [abs_lt]; omega
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd_diff habs)

/-- Endpoint shift invariance of `SimpleGraph.cycleHomotopyLift`:
`Htilde (Fin.last l) t - Htilde 0 t = Htilde (Fin.last l) 0 - Htilde 0 0`. -/
theorem cycleHomotopyLift_endpoint_invariant {l m : ℕ} [NeZero l]
    (H : Fin l → Set.Icc (0 : ℤ) m → Fin l) (a₀ : ℤ) (t : Set.Icc (0 : ℤ) m) :
    cycleHomotopyLift H a₀ (Fin.last l) t - cycleHomotopyLift H a₀ 0 t =
      cycleHomotopyLift H a₀ (Fin.last l) ⟨0, by simp⟩ - cycleHomotopyLift H a₀ 0 ⟨0, by simp⟩ := by
  have hlast_val : Fin.ofNat l (Fin.last l).val = 0 := fin_ofNat_last
  have hzero_val : Fin.ofNat l (0 : Fin (l + 1)).val = 0 := Fin.ext rfl
  have hnat : ∀ k : ℕ,
      cycleHomotopyLiftAt H a₀ k (Fin.last l) - cycleHomotopyLiftAt H a₀ k 0 =
        cycleHomotopyLiftAt H a₀ 0 (Fin.last l) - cycleHomotopyLiftAt H a₀ 0 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : ∀ j : Fin (l + 1), cycleHomotopyLiftAt H a₀ (k + 1) j =
          if hk : (k + 1 : ℤ) ≤ m then
            cycleHomotopyLiftAt H a₀ k j +
              cycleStepDelta (H (Fin.ofNat l j.val) ⟨k, Int.natCast_nonneg k, by omega⟩)
                (H (Fin.ofNat l j.val) ⟨k + 1, by omega, hk⟩)
          else cycleHomotopyLiftAt H a₀ k j := fun _ ↦ rfl
      rw [hstep (Fin.last l), hstep 0]
      by_cases hk : (k + 1 : ℤ) ≤ m
      · simp only [hk, ↓reduceDIte, hlast_val, hzero_val]
        linarith
      · simp only [hk, ↓reduceDIte]
        exact ih
  simpa [cycleHomotopyLift, cycleHomotopyLiftAt] using hnat t.1.natAbs

/-- Spatial step bound `|Htilde i.succ t - Htilde i.castSucc t| ≤ 1` for the lifted homotopy
when `5 ≤ l`. -/
theorem cycleHomotopyLift_abs_spatial_step_le_one {l m : ℕ} [NeZero l] (hl : 5 ≤ l)
    {H : Fin l → Set.Icc (0 : ℤ) m → Fin l}
    (hsp : ∀ t, (cycleGraph l).DigitalContinuous (cycleGraph l) (fun x ↦ H x t))
    (htm : ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous (cycleGraph l) (H x))
    (a₀ : ℤ) (i : Fin l) (t : Set.Icc (0 : ℤ) m) :
    |cycleHomotopyLift H a₀ i.succ t - cycleHomotopyLift H a₀ i.castSucc t| ≤ 1 := by
  have ht_le : t.1.natAbs ≤ m := by have h0 := t.2.1; have hm := t.2.2; omega
  have hstep := (cycleHomotopyLiftAt_mod_and_step hl hsp htm a₀ t.1.natAbs
    (by exact_mod_cast ht_le)).2 i
  change |cycleHomotopyLiftAt H a₀ t.1.natAbs i.succ -
      cycleHomotopyLiftAt H a₀ t.1.natAbs i.castSucc| ≤ 1
  rw [hstep]
  exact abs_cycleStepDelta_le_one _ _

/-- Congruence lifting property of `SimpleGraph.cycleHomotopyLift`: when `5 ≤ l` and `a₀` lifts
`H 0 0` modulo `l`, `cycleHomotopyLift H a₀ i t ≡ (H (Fin.ofNat l i.val) t).val [ZMOD l]`. -/
theorem cycleHomotopyLift_dvd {l m : ℕ} [NeZero l] (hl : 5 ≤ l)
    {H : Fin l → Set.Icc (0 : ℤ) m → Fin l}
    (hsp : ∀ t, (cycleGraph l).DigitalContinuous (cycleGraph l) (fun x ↦ H x t))
    (htm : ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous (cycleGraph l) (H x))
    {a₀ : ℤ} (ha₀ : (l : ℤ) ∣ a₀ - (H 0 ⟨0, by simp⟩).val)
    (i : Fin (l + 1)) (t : Set.Icc (0 : ℤ) m) :
    (l : ℤ) ∣ (cycleHomotopyLift H a₀ i t - (H (Fin.ofNat l i.val) t).val) := by
  have ht_le : t.1.natAbs ≤ m := by have h0 := t.2.1; have hm := t.2.2; omega
  have hpt : (⟨(t.1.natAbs : ℤ), Int.natCast_nonneg _, by exact_mod_cast ht_le⟩ :
      Set.Icc (0 : ℤ) m) = t := Subtype.ext (Int.natAbs_of_nonneg t.2.1)
  have hmod := (cycleHomotopyLiftAt_mod_and_step hl hsp htm a₀ t.1.natAbs
    (by exact_mod_cast ht_le)).1 i
  have hadd := dvd_add hmod ha₀
  rw [hpt] at hadd
  rw [cycleHomotopyLift_def]
  convert hadd using 1
  ring

private lemma intLineGraph_adj_or_eq_of_abs_le_one {a b : ℤ} (h : |a - b| ≤ 1) :
    a = b ∨ intLineGraph.Adj a b := by
  rw [abs_le] at h
  have hcases : a = b ∨ a - b = 1 ∨ a - b = -1 := by omega
  rcases hcases with h0 | h1 | h1
  · exact Or.inl h0
  · exact Or.inr (intLineGraph_adj.mpr (by rw [h1]; norm_num))
  · exact Or.inr (intLineGraph_adj.mpr (by rw [h1]; norm_num))

/-- Every spatial slice `fun i ↦ cycleHomotopyLift H a₀ i t` of the lifted homotopy (`5 ≤ l`) is
digitally continuous from `pathGraph (l + 1)` to `intLineGraph`. -/
theorem cycleHomotopyLift_spatial_digitalContinuous {l m : ℕ} [NeZero l] (hl : 5 ≤ l)
    {H : Fin l → Set.Icc (0 : ℤ) m → Fin l}
    (hsp : ∀ t, (cycleGraph l).DigitalContinuous (cycleGraph l) (fun x ↦ H x t))
    (htm : ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous (cycleGraph l) (H x))
    (a₀ : ℤ) (t : Set.Icc (0 : ℤ) m) :
    (pathGraph (l + 1)).DigitalContinuous intLineGraph (fun i ↦ cycleHomotopyLift H a₀ i t) := by
  rw [digitalContinuous_iff]
  intro i j hij
  rw [pathGraph_adj] at hij
  have hadj_abs : ∀ k : Fin l,
      cycleHomotopyLift H a₀ k.castSucc t = cycleHomotopyLift H a₀ k.succ t ∨
        intLineGraph.Adj (cycleHomotopyLift H a₀ k.castSucc t)
          (cycleHomotopyLift H a₀ k.succ t) := fun k ↦
    intLineGraph_adj_or_eq_of_abs_le_one (by
      rw [abs_sub_comm]
      exact cycleHomotopyLift_abs_spatial_step_le_one hl hsp htm a₀ k t)
  rcases hij with hlt | hgt
  · let k : Fin l := ⟨i.val, by have := j.isLt; omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext hlt
    rw [← hi, ← hj]; exact hadj_abs k
  · let k : Fin l := ⟨j.val, by have := i.isLt; omega⟩
    have hj : k.castSucc = j := Fin.ext rfl
    have hi : k.succ = i := Fin.ext hgt
    rw [← hi, ← hj]; exact (hadj_abs k).imp Eq.symm SimpleGraph.Adj.symm

/-- Every temporal path `cycleHomotopyLift H a₀ i` of the lifted homotopy is digitally
continuous from `digitalIntervalGraph 0 m` to `intLineGraph`. -/
theorem cycleHomotopyLift_temporal_digitalContinuous {l m : ℕ} [NeZero l]
    (H : Fin l → Set.Icc (0 : ℤ) m → Fin l) (a₀ : ℤ) (i : Fin (l + 1)) :
    (digitalIntervalGraph 0 m).DigitalContinuous intLineGraph (cycleHomotopyLift H a₀ i) := by
  rw [digitalContinuous_iff]
  intro s t hst
  rw [digitalIntervalGraph_adj] at hst
  have hs0 := s.2.1; have hsm := s.2.2; have ht0 := t.2.1; have htm := t.2.2
  have hstep : ∀ u v : Set.Icc (0 : ℤ) m, v.1 = u.1 + 1 →
      cycleHomotopyLift H a₀ i u = cycleHomotopyLift H a₀ i v ∨
        intLineGraph.Adj (cycleHomotopyLift H a₀ i u) (cycleHomotopyLift H a₀ i v) := by
    intro u v huv
    have hu0 := u.2.1; have hv0 := v.2.1; have hvm := v.2.2
    have hnat : v.1.natAbs = u.1.natAbs + 1 := by omega
    have hk_le : (u.1.natAbs + 1 : ℤ) ≤ m := by omega
    have hdiff : cycleHomotopyLift H a₀ i v - cycleHomotopyLift H a₀ i u =
        cycleStepDelta
          (H (Fin.ofNat l i.val) ⟨u.1.natAbs, Int.natCast_nonneg _, by omega⟩)
          (H (Fin.ofNat l i.val) ⟨u.1.natAbs + 1, by omega, hk_le⟩) := by
      simp only [cycleHomotopyLift_def, hnat, cycleHomotopyLiftAt, hk_le, ↓reduceDIte]; ring
    exact intLineGraph_adj_or_eq_of_abs_le_one (by
      rw [abs_sub_comm, hdiff]; exact abs_cycleStepDelta_le_one _ _)
  rcases (abs_eq zero_le_one).mp hst with h1 | h1
  · exact (hstep t s (by omega)).imp Eq.symm SimpleGraph.Adj.symm
  · exact hstep s t (by omega)

/-- For `5 ≤ l`, Boxer homotopy preserves discrete winding degree `cycleMapDeg`. -/
theorem cycleMapDeg_eq_of_isBoxerHomotopic {l : ℕ} [NeZero l] (hl : 5 ≤ l)
    {f g : Fin l → Fin l} (h : (cycleGraph l).IsBoxerHomotopic (cycleGraph l) f g) :
    cycleMapDeg f = cycleMapDeg g := by
  rcases h with ⟨m, _, H, h0, hm', hsp, htm⟩
  have hf : (cycleGraph l).DigitalContinuous (cycleGraph l) f := by
    simpa [funext h0] using hsp ⟨0, by simp⟩
  have hg : (cycleGraph l).DigitalContinuous (cycleGraph l) g := by
    simpa [funext hm'] using hsp ⟨m, by simp⟩
  have hsum_0 : cycleHomotopyLift H 0 (Fin.last l) ⟨0, by simp⟩ -
      cycleHomotopyLift H 0 0 ⟨0, by simp⟩ = cycleMapWindingSum f := by
    change cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) 0 (Fin.last l) -
        cycleMapLift (fun x ↦ H x ⟨0, by simp⟩) 0 0 = cycleMapWindingSum f
    rw [cycleMapLift_last_sub_zero (by omega)]
    simp [cycleMapWindingSum_def, h0]
  have hsum_m : cycleHomotopyLift H 0 (Fin.last l) ⟨m, by simp⟩ -
      cycleHomotopyLift H 0 0 ⟨m, by simp⟩ = cycleMapWindingSum g := by
    have hm_nat : ((⟨m, by simp⟩ : Set.Icc (0 : ℤ) m).1).natAbs = m := Int.natAbs_natCast m
    have hstep := (cycleHomotopyLiftAt_mod_and_step hl hsp htm 0 m le_rfl).2
    rw [← sum_fin_succ_sub_castSucc (fun i ↦ cycleHomotopyLift H 0 i ⟨m, by simp⟩),
      cycleMapWindingSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change cycleHomotopyLiftAt H 0 ((⟨m, by simp⟩ : Set.Icc (0 : ℤ) m).1).natAbs i.succ -
        cycleHomotopyLiftAt H 0 ((⟨m, by simp⟩ : Set.Icc (0 : ℤ) m).1).natAbs i.castSucc = _
    rw [hm_nat, hstep i, fin_ofNat_add_one (by omega), fin_ofNat_val_self, hm', hm']
  have hinv := cycleHomotopyLift_endpoint_invariant H 0 ⟨m, by simp⟩
  have hws : cycleMapWindingSum f = cycleMapWindingSum g := by linarith
  have hmul : (l : ℤ) * cycleMapDeg f = (l : ℤ) * cycleMapDeg g := by
    rw [mul_cycleMapDeg (by omega) hf, mul_cycleMapDeg (by omega) hg, hws]
  exact mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) hmul

/-- For all `5 ≤ l`, `id` is not Boxer homotopic to any constant map on `cycleGraph l`. -/
theorem not_isBoxerHomotopic_cycleGraph_id_const {l : ℕ} (hl : 5 ≤ l) (c : Fin l) :
    ¬ (cycleGraph l).IsBoxerHomotopic (cycleGraph l) id (fun _ ↦ c) := by
  intro h
  have : NeZero l := ⟨by omega⟩
  have hdeg := cycleMapDeg_eq_of_isBoxerHomotopic hl h
  rw [cycleMapDeg_id (by omega), cycleMapDeg_const (by omega)] at hdeg
  omega

/-- For all `5 ≤ l`, `SimpleGraph.cycleGraph l` is not pointed digitally contractible at any
vertex. -/
theorem not_isPointedDigitalContractible_cycleGraph {l : ℕ} (hl : 5 ≤ l) (x₀ : Fin l) :
    ¬ (cycleGraph l).IsPointedBoxerContractible x₀ := fun h ↦
  not_isBoxerHomotopic_cycleGraph_id_const hl x₀ h.isBoxerHomotopic

/-- For all `5 ≤ l`, `SimpleGraph.cycleGraph l` is not digitally homotopy equivalent to a
single-vertex graph `⊥ : SimpleGraph PUnit`. -/
theorem not_isDigitalHomotopyEquiv_cycleGraph_punit {l : ℕ} (hl : 5 ≤ l) :
    ¬ (cycleGraph l).IsBoxerHomotopyEquiv (⊥ : SimpleGraph PUnit) := by
  rintro ⟨f, g, _, _, hgf, _⟩
  have hconst : g ∘ f = fun _ ↦ g PUnit.unit := by
    ext x; rfl
  rw [hconst] at hgf
  exact not_isBoxerHomotopic_cycleGraph_id_const hl (g PUnit.unit) hgf.symm

/-- Explicit obstruction witness on `cycleGraph 4` showing why the `4 < l` winding bound fails
at `l = 4`: the first step of the `C_4` contraction wraps by `4 = l` at index `i = 2`. -/
theorem c4_winding_obstruction_witness :
    let H₀ : Fin 4 → Fin 4 := id
    let H₁ : Fin 4 → Fin 4 := fun x ↦ if x = 0 ∨ x = 3 then 0 else 1
    let Δ₀ := cycleStepDelta (H₀ 2) (H₀ 3)
    let Δ₁ := cycleStepDelta (H₁ 2) (H₁ 3)
    let δ₂ := cycleStepDelta (H₀ 2) (H₁ 2)
    let δ₃ := cycleStepDelta (H₀ 3) (H₁ 3)
    Δ₀ = 1 ∧ Δ₁ = -1 ∧ δ₂ = -1 ∧ δ₃ = 1 ∧ (Δ₀ + δ₃ - δ₂) - Δ₁ = 4 := by
  decide


/-! ### 5. Separation and Thinning Witnesses -/

private lemma eq_of_reachable_bot {α : Type*} {x y : α} (h : (⊥ : SimpleGraph α).Reachable x y) :
    x = y := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

/-- Strictness witness separating Khalimsky and Boxer homotopy: the two constant maps on the
edgeless `2`-vertex graph are Khalimsky homotopic (`m = 1`), yet not Boxer homotopic. -/
theorem exists_isKhalimskyHomotopic_not_isBoxerHomotopic :
    ∃ f g : Fin 2 → Fin 2,
      (⊥ : SimpleGraph (Fin 2)).IsKhalimskyHomotopic (⊥ : SimpleGraph (Fin 2)) f g ∧
        ¬ (⊥ : SimpleGraph (Fin 2)).IsBoxerHomotopic (⊥ : SimpleGraph (Fin 2)) f g := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_, ?_⟩
  · exact isKhalimskyHomotopic_iff.mpr
      ⟨digitalContinuous_const _ _ 0, digitalContinuous_const _ _ 1⟩
  · rintro ⟨m, _, H, h0, hm', _, htm⟩
    have hreach_path : (pathGraph (m + 1)).Reachable 0 (Fin.last m) :=
      preconnected_pathGraph (m + 1) 0 (Fin.last m)
    have hreach_int : (digitalIntervalGraph 0 m).Reachable ⟨0, by simp⟩ ⟨m, by simp⟩ := by
      let hiso := pathGraphIsoDigitalInterval m
      have hmap := hreach_path.map hiso.toHom
      have h0_pt : hiso 0 = ⟨0, by simp⟩ := by ext; simp [hiso]
      have hm_pt : hiso (Fin.last m) = ⟨m, by simp⟩ := by ext; simp [hiso]
      change (digitalIntervalGraph 0 m).Reachable (hiso 0) (hiso (Fin.last m)) at hmap
      rwa [h0_pt, hm_pt] at hmap
    have hne_top : (digitalIntervalGraph 0 m).edist ⟨0, by simp⟩ ⟨m, by simp⟩ ≠ ⊤ :=
      edist_ne_top_iff_reachable.mpr hreach_int
    have hle := (htm 0).edist_le ⟨0, by simp⟩ ⟨m, by simp⟩
    rw [h0 0, hm' 0] at hle
    have hbot_ne : (⊥ : SimpleGraph (Fin 2)).edist 0 1 ≠ ⊤ := ne_top_of_le_ne_top hne_top hle
    have h01 : (0 : Fin 2) = 1 := eq_of_reachable_bot (edist_ne_top_iff_reachable.mp hbot_ne)
    exact absurd h01 (by decide)

/-- Strictness witness separating Boxer homotopy and pointed Boxer homotopy: constant maps `0`
and `1` on `K₂` (`⊤ : SimpleGraph (Fin 2)`) are Boxer homotopic without fixing `(0, 0)`. -/
theorem exists_isBoxerHomotopic_not_isPointedBoxerHomotopic :
    ∃ (x₀ y₀ : Fin 2) (f g : Fin 2 → Fin 2),
      (⊤ : SimpleGraph (Fin 2)).IsBoxerHomotopic (⊤ : SimpleGraph (Fin 2)) f g ∧
        ¬ (⊤ : SimpleGraph (Fin 2)).IsPointedBoxerHomotopic
          (⊤ : SimpleGraph (Fin 2)) x₀ y₀ f g := by
  refine ⟨0, 0, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_⟩
  · refine ⟨1, Nat.one_pos, fun _ t ↦ if t.1 = 0 then 0 else 1,
      fun _ ↦ by simp, fun _ ↦ by simp, fun t ↦ ?_, fun _ s t hst ↦ ?_⟩
    · by_cases ht : t.1 = 0 <;> simp [ht]
    · by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
      · simp [hs, ht]
      · right; simp [hs, ht]
      · right; simp [hs, ht]
      · simp [hs, ht]
  · rintro ⟨m, _, H, _, hm', _, _, hpt⟩
    have h10 : (1 : Fin 2) = 0 := (hm' 0).symm.trans (hpt ⟨m, by simp⟩)
    exact absurd h10 (by decide)

/-- Strictness witness separating pointed Boxer homotopy and Han relative homotopy: `id` and `c₀`
on `K₂` (`⊤ : SimpleGraph (Fin 2)`) are pointed Boxer homotopic at `(0, 0)` without being
digitally homotopic relative to `{0, 1}`. -/
theorem exists_isPointedBoxerHomotopic_not_isDigitalHomotopicRel :
    ∃ (x₀ y₀ : Fin 2) (A : Set (Fin 2)) (f g : Fin 2 → Fin 2),
      (⊤ : SimpleGraph (Fin 2)).IsPointedBoxerHomotopic (⊤ : SimpleGraph (Fin 2)) x₀ y₀ f g ∧
        ¬ (⊤ : SimpleGraph (Fin 2)).IsDigitalHomotopicRel (⊤ : SimpleGraph (Fin 2)) A f g := by
  refine ⟨0, 0, {0, 1}, id, fun _ ↦ 0, ?_, ?_⟩
  · refine ⟨1, Nat.one_pos, fun x t ↦ if t.1 = 0 then x else 0,
      fun _ ↦ by simp, fun _ ↦ by simp, fun t ↦ ?_, fun x s t _ ↦ ?_, fun t ↦ by simp⟩
    · by_cases ht : t.1 = 0 <;> simp [ht]
    · fin_cases x <;> by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0 <;> simp [hs, ht]
  · rintro ⟨m, _, H, _, _, _, _, hrel⟩
    have h10 : (1 : Fin 2) = 0 := (hrel ⟨0, by simp⟩ 1 (by simp)).2
    exact absurd h10 (by decide)

/-- Thinning endpoint witness: in `SimpleGraph.pathGraph (n + 2)`, the endpoint `Fin.last (n + 1)`
is strongly digitally deformation retractable. -/
theorem isStrongDigitalDeformationRetractablePoint_pathGraph_last (n : ℕ) :
    (pathGraph (n + 2)).IsStrongDigitalDeformationRetractablePoint (Fin.last (n + 1)) := by
  rw [isStrongDigitalDeformationRetractablePoint_iff]
  let p_last : Fin (n + 2) := Fin.last (n + 1)
  let p_prev : Fin (n + 2) := (Fin.last n).castSucc
  have hp_ne : p_prev ≠ p_last := (Fin.castSucc_lt_last (Fin.last n)).ne
  let r : Fin (n + 2) → ({p_last}ᶜ : Set (Fin (n + 2))) := fun i ↦
    if h : i = p_last then ⟨p_prev, hp_ne⟩ else ⟨i, h⟩
  have hr_cont :
      (pathGraph (n + 2)).DigitalContinuous ((pathGraph (n + 2)).induce {p_last}ᶜ) r := by
    rw [digitalContinuous_iff]
    intro a b hab
    rw [pathGraph_adj] at hab
    by_cases ha : a = p_last <;> by_cases hb : b = p_last
    · subst ha hb; exact Or.inl rfl
    · have hbv : b.val = n := by
        have ha_val : a.val = n + 1 := by simp [ha, p_last]
        have hb_lt : b.val < n + 2 := b.isLt; omega
      have hbp : b = p_prev := Fin.ext (by simpa [p_prev] using hbv)
      left; ext; simp [r, ha, hbp, hp_ne]
    · have hav : a.val = n := by
        have hb_val : b.val = n + 1 := by simp [hb, p_last]
        have ha_lt : a.val < n + 2 := a.isLt; omega
      have hap : a = p_prev := Fin.ext (by simpa [p_prev] using hav)
      left; ext; simp [r, hb, hap, hp_ne]
    · right; change (pathGraph (n + 2)).Adj (r a).1 (r b).1
      simp only [r, ha, hb, ↓reduceDIte]; exact pathGraph_adj.mpr hab
  have hr_ret : ∀ a : ({p_last}ᶜ : Set (Fin (n + 2))), r a.1 = a := fun a ↦ by
    have ha : a.1 ≠ p_last := a.2; simp [r, ha]
  refine ⟨r, hr_cont, hr_ret, 1, Nat.one_pos, fun i t ↦ if t.1 = 0 then (r i).1 else i,
    fun _ ↦ by simp, fun _ ↦ by simp, fun t ↦ ?_, fun i s t _ ↦ ?_, fun t a ha ↦ ?_⟩
  · by_cases ht : t.1 = 0
    · simpa [ht] using ((Embedding.induce {p_last}ᶜ).toHom.digitalContinuous).comp hr_cont
    · simpa [ht] using digitalContinuous_id (pathGraph (n + 2))
  · by_cases hi : i = p_last
    · have hadj : (pathGraph (n + 2)).Adj p_prev p_last := by
        rw [pathGraph_adj]; left; simp [p_prev, p_last]
      by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0 <;> simp [r, hi, hs, ht, hadj, hadj.symm]
    · simp [r, hi]
  · have hne : a ≠ p_last := ha
    refine ⟨?_, by simp [r, hne]⟩
    by_cases ht : t.1 = 0 <;> simp [r, hne, ht]

end SimpleGraph
