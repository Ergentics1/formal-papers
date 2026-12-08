module

public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Order Statistics on Finite Types

Order statistics of functions `f : ι → α` from an arbitrary finite type `ι` into a linear order
`α`, defined canonically via `TauCeti.orderStatistic` and shown to be independent of the choice of
enumeration `ι ≃ Fin (Fintype.card ι)`.

In addition to the counting characterizations, invariance under reindexing by equivalences,
monotonicity, preservation under monotone maps and order-preserving translations, and
identification of the minimum and maximum, this module establishes pigeonhole bounds comparing the
minimum (resp. maximum) of any sufficiently large subset `s : Finset ι` with the `k`-th order
statistic.

## Main declarations

- `PaperLib.Fintype.orderStatistic`, `PaperLib.Fintype.orderStatistic_def`
- `PaperLib.Fintype.orderStatistic_eq_of_equiv`, `PaperLib.Fintype.orderStatistic_comp_equiv`,
  `PaperLib.Fintype.orderStatistic_fin`
- `PaperLib.Fintype.orderStatistic_le_iff`, `PaperLib.Fintype.orderStatistic_lt_iff`,
  `PaperLib.Fintype.orderStatistic_eq_iff`
- `PaperLib.Fintype.card_filter_le_orderStatistic`, `PaperLib.Fintype.card_filter_orderStatistic_le`
- `PaperLib.Fintype.exists_eq_orderStatistic`, `PaperLib.Fintype.orderStatistic_mono`
- `PaperLib.Fintype.orderStatistic_le_of_forall_le`,
  `PaperLib.Fintype.le_orderStatistic_of_forall_le`, `PaperLib.Fintype.orderStatistic_const`
- `PaperLib.Fintype.orderStatistic_comp_of_monotoneOn`,
  `PaperLib.Fintype.orderStatistic_comp_of_monotone`
- `PaperLib.Fintype.orderStatistic_add_const`, `PaperLib.Fintype.orderStatistic_const_add`
- `PaperLib.Fintype.orderStatistic_zero`, `PaperLib.Fintype.orderStatistic_last`
- `PaperLib.Fintype.exists_mem_le_orderStatistic_of_card_ge`,
  `PaperLib.Fintype.inf'_le_orderStatistic_of_card_ge`
- `PaperLib.Fintype.exists_mem_orderStatistic_le_of_card_ge`,
  `PaperLib.Fintype.orderStatistic_le_sup'_of_card_ge`
- `PaperLib.Fintype.orderStatistic_fin3_witness`
-/

@[expose] public section

namespace PaperLib.Fintype

section OrderStatistic

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- The `k`-th **order statistic** of a function `f : ι → α` on a finite type `ι` with values in a
linear order `α`: the entry in position `k` (counting from `0`) once the values of `f` are sorted
increasingly with multiplicity. By `PaperLib.Fintype.orderStatistic_eq_of_equiv`, it is canonically
independent of the choice of enumeration `ι ≃ Fin (Fintype.card ι)`. -/
noncomputable def orderStatistic (k : Fin (Fintype.card ι)) (f : ι → α) : α :=
  TauCeti.orderStatistic k (f ∘ (Fintype.equivFin ι).symm)

/-- Definitional unfolding of `PaperLib.Fintype.orderStatistic` in terms of `TauCeti.orderStatistic`
and `Fintype.equivFin`. -/
theorem orderStatistic_def (k : Fin (Fintype.card ι)) (f : ι → α) :
    orderStatistic k f = TauCeti.orderStatistic k (f ∘ (Fintype.equivFin ι).symm) :=
  rfl

/-- `PaperLib.Fintype.orderStatistic` is independent of the choice of enumeration
`e : ι ≃ Fin (Fintype.card ι)`. -/
theorem orderStatistic_eq_of_equiv (e : ι ≃ Fin (Fintype.card ι))
    (k : Fin (Fintype.card ι)) (f : ι → α) :
    orderStatistic k f = TauCeti.orderStatistic k (f ∘ e.symm) := by
  rw [orderStatistic_def]
  have hcomp :
      f ∘ (Fintype.equivFin ι).symm = (f ∘ e.symm) ∘ ((Fintype.equivFin ι).symm.trans e) := by
    ext j
    simp
  rw [hcomp, TauCeti.orderStatistic_comp_perm]

/-- **Counting characterization of order statistics on finite types.** The `k`-th order statistic
of `f : ι → α` is at most `t` if and only if strictly more than `k` elements `i : ι` satisfy
`f i ≤ t`. -/
@[simp]
theorem orderStatistic_le_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    orderStatistic k f ≤ t ↔ (k : ℕ) < (Finset.univ.filter fun i ↦ f i ≤ t).card := by
  rw [orderStatistic_def, TauCeti.orderStatistic_le_iff]
  have hcard :
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ f ((Fintype.equivFin ι).symm j) ≤ t).card
        = (Finset.univ.filter fun i : ι ↦ f i ≤ t).card :=
    Finset.card_equiv (Fintype.equivFin ι).symm (by simp)
  simp only [Function.comp_apply, hcard]

/-- **Strict counting characterization of order statistics on finite types.** The `k`-th order
statistic of `f : ι → α` is strictly less than `t` if and only if strictly more than `k` elements
`i : ι` satisfy `f i < t`. -/
@[simp]
theorem orderStatistic_lt_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    orderStatistic k f < t ↔ (k : ℕ) < (Finset.univ.filter fun i ↦ f i < t).card := by
  rw [orderStatistic_def, TauCeti.orderStatistic_lt_iff]
  have hcard :
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ f ((Fintype.equivFin ι).symm j) < t).card
        = (Finset.univ.filter fun i : ι ↦ f i < t).card :=
    Finset.card_equiv (Fintype.equivFin ι).symm (by simp)
  simp only [Function.comp_apply, hcard]

/-- **Equality characterization of order statistics on finite types.** An element `t : α` equals
`PaperLib.Fintype.orderStatistic k f` if and only if strictly more than `k` elements satisfy
`f i ≤ t` and at most `k` elements satisfy `f i < t`. -/
theorem orderStatistic_eq_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    orderStatistic k f = t ↔
      (k : ℕ) < (Finset.univ.filter fun i ↦ f i ≤ t).card ∧
        (Finset.univ.filter fun i ↦ f i < t).card ≤ (k : ℕ) := by
  rw [le_antisymm_iff, orderStatistic_le_iff, ← not_lt, orderStatistic_lt_iff, not_lt]

/-- Order statistics are invariant under reindexing the domain by any equivalence `e : ι' ≃ ι`,
up to casting the index along `Fintype.card_congr e`. -/
theorem orderStatistic_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (k : Fin (Fintype.card ι')) (f : ι → α) :
    orderStatistic k (f ∘ e) = orderStatistic (k.cast (Fintype.card_congr e)) f := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [orderStatistic_le_iff, orderStatistic_le_iff, Fin.val_cast]
  have hcard :
      (Finset.univ.filter fun i : ι' ↦ (f ∘ e) i ≤ t).card =
        (Finset.univ.filter fun j : ι ↦ f j ≤ t).card :=
    Finset.card_equiv e (by simp)
  rw [hcard]

/-- On `Fin n`, `PaperLib.Fintype.orderStatistic` agrees with `TauCeti.orderStatistic`. -/
theorem orderStatistic_fin {n : ℕ} (k : Fin n) (f : Fin n → α) :
    orderStatistic (k.cast (Fintype.card_fin n).symm) f = TauCeti.orderStatistic k f := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [orderStatistic_le_iff, TauCeti.orderStatistic_le_iff, Fin.val_cast]

/-- At least `k + 1` elements of `ι` take a value at most `PaperLib.Fintype.orderStatistic k f`. -/
theorem card_filter_le_orderStatistic (k : Fin (Fintype.card ι)) (f : ι → α) :
    (k : ℕ) + 1 ≤ (Finset.univ.filter fun i ↦ f i ≤ orderStatistic k f).card :=
  Nat.succ_le_of_lt ((orderStatistic_le_iff k f (orderStatistic k f)).mp le_rfl)

/-- At least `Fintype.card ι - k` elements of `ι` take a value at least
`PaperLib.Fintype.orderStatistic k f`. -/
theorem card_filter_orderStatistic_le (k : Fin (Fintype.card ι)) (f : ι → α) :
    Fintype.card ι - (k : ℕ) ≤ (Finset.univ.filter fun i ↦ orderStatistic k f ≤ f i).card := by
  have hlt : (Finset.univ.filter fun i ↦ f i < orderStatistic k f).card ≤ (k : ℕ) := by
    by_contra h
    exact (lt_irrefl (orderStatistic k f))
      ((orderStatistic_lt_iff k f (orderStatistic k f)).mpr (Nat.lt_of_not_ge h))
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ orderStatistic k f ≤ f i)
  simp only [not_le, Finset.card_univ] at hsum
  omega

/-- Every order statistic `PaperLib.Fintype.orderStatistic k f` is attained as `f i` for some
`i : ι`. -/
theorem exists_eq_orderStatistic (k : Fin (Fintype.card ι)) (f : ι → α) :
    ∃ i : ι, f i = orderStatistic k f := by
  by_contra h
  push Not at h
  have hle := card_filter_le_orderStatistic k f
  have heq :
      (Finset.univ.filter fun i ↦ f i ≤ orderStatistic k f) =
        (Finset.univ.filter fun i ↦ f i < orderStatistic k f) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ lt_of_le_of_ne hi (h i), le_of_lt⟩
  rw [heq] at hle
  exact (lt_irrefl (orderStatistic k f))
    ((orderStatistic_lt_iff k f (orderStatistic k f)).mpr (Nat.lt_of_succ_le hle))

/-- Order statistics are monotone in the rank index `k`. -/
theorem orderStatistic_mono (f : ι → α) : Monotone (fun k ↦ orderStatistic k f) := by
  intro k₁ k₂ hle
  rw [orderStatistic_le_iff]
  exact lt_of_le_of_lt hle (Nat.lt_of_succ_le (card_filter_le_orderStatistic k₂ f))

/-- If every value of `f` is at most `t`, then every order statistic of `f` is at most `t`. -/
theorem orderStatistic_le_of_forall_le {t : α} (k : Fin (Fintype.card ι)) {f : ι → α}
    (h : ∀ i : ι, f i ≤ t) : orderStatistic k f ≤ t := by
  obtain ⟨i, hi⟩ := exists_eq_orderStatistic k f
  exact hi ▸ h i

/-- If every value of `f` is at least `t`, then every order statistic of `f` is at least `t`. -/
theorem le_orderStatistic_of_forall_le {t : α} (k : Fin (Fintype.card ι)) {f : ι → α}
    (h : ∀ i : ι, t ≤ f i) : t ≤ orderStatistic k f := by
  obtain ⟨i, hi⟩ := exists_eq_orderStatistic k f
  exact hi ▸ h i

/-- Every order statistic of a constant function equals that constant. -/
@[simp]
theorem orderStatistic_const (k : Fin (Fintype.card ι)) (a : α) :
    orderStatistic k (fun _ : ι ↦ a) = a := by
  obtain ⟨_, hi⟩ := exists_eq_orderStatistic k (fun _ : ι ↦ a)
  exact hi.symm

/-- Applying a map that is monotone on a set containing the range of `f` commutes with taking an
order statistic. -/
theorem orderStatistic_comp_of_monotoneOn {β : Type*} [LinearOrder β] {s : Set α}
    {f : ι → α} {g : α → β} (hg : MonotoneOn g s) (hf : ∀ i, f i ∈ s)
    (k : Fin (Fintype.card ι)) :
    orderStatistic k (g ∘ f) = g (orderStatistic k f) := by
  rw [orderStatistic_def, orderStatistic_def]
  exact TauCeti.orderStatistic_comp_of_monotoneOn g hg (fun _ ↦ hf _) k

/-- Applying a monotone map commutes with taking an order statistic. -/
theorem orderStatistic_comp_of_monotone {β : Type*} [LinearOrder β] {g : α → β} (hg : Monotone g)
    (k : Fin (Fintype.card ι)) (f : ι → α) :
    orderStatistic k (g ∘ f) = g (orderStatistic k f) :=
  orderStatistic_comp_of_monotoneOn (hg.monotoneOn (s := Set.univ)) (fun _ ↦ Set.mem_univ _) k

/-- Adding a constant on the right commutes with taking an order statistic whenever right addition
is monotone (`AddRightMono`). -/
theorem orderStatistic_add_const [Add α] [AddRightMono α]
    (k : Fin (Fintype.card ι)) (f : ι → α) (c : α) :
    orderStatistic k (fun i ↦ f i + c) = orderStatistic k f + c :=
  orderStatistic_comp_of_monotone (g := (· + c)) (fun _ _ h ↦ add_le_add_left h c) k f

/-- Adding a constant on the left commutes with taking an order statistic whenever left addition is
monotone (`AddLeftMono`). -/
theorem orderStatistic_const_add [Add α] [AddLeftMono α]
    (k : Fin (Fintype.card ι)) (c : α) (f : ι → α) :
    orderStatistic k (fun i ↦ c + f i) = c + orderStatistic k f :=
  orderStatistic_comp_of_monotone (g := (c + ·)) (fun _ _ h ↦ add_le_add_right h c) k f

/-- On a nonempty finite type, the `0`-th order statistic is the minimum value of `f`. -/
@[simp]
theorem orderStatistic_zero [Nonempty ι] (f : ι → α) :
    orderStatistic 0 f = Finset.univ.inf' Finset.univ_nonempty f := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  simp [Finset.card_pos, Finset.filter_nonempty_iff]

/-- On a nonempty finite type, the `(Fintype.card ι - 1)`-th order statistic is the maximum value
of `f`. -/
@[simp]
theorem orderStatistic_last [Nonempty ι] (f : ι → α) :
    orderStatistic ⟨Fintype.card ι - 1, Nat.pred_lt Fintype.card_ne_zero⟩ f =
      Finset.univ.sup' Finset.univ_nonempty f := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  have hcard :
      Fintype.card ι - 1 < (Finset.univ.filter fun i ↦ f i ≤ t).card ↔
        (Finset.univ.filter fun i ↦ f i ≤ t) = Finset.univ := by
    have hle := Finset.card_le_univ (Finset.univ.filter fun i ↦ f i ≤ t)
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    rw [← Finset.card_eq_iff_eq_univ]
    omega
  simp [hcard, Finset.filter_eq_self]

/-- **Pigeonhole subset-minimum existence.** Any subset `s : Finset ι` of cardinality at least
`Fintype.card ι - k` contains an element `i ∈ s` with
`f i ≤ PaperLib.Fintype.orderStatistic k f`. -/
theorem exists_mem_le_orderStatistic_of_card_ge (k : Fin (Fintype.card ι)) (f : ι → α)
    {s : Finset ι} (hs : Fintype.card ι - (k : ℕ) ≤ s.card) :
    ∃ i ∈ s, f i ≤ orderStatistic k f := by
  classical
  by_contra h
  push Not at h
  have hdisj : Disjoint s (Finset.univ.filter fun i ↦ f i ≤ orderStatistic k f) := by
    rw [Finset.disjoint_left]
    intro i his hit
    exact (not_le_of_gt (h i his)) (Finset.mem_filter.mp hit).2
  have hunion :
      s.card + (Finset.univ.filter fun i ↦ f i ≤ orderStatistic k f).card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hle := card_filter_le_orderStatistic k f
  have hk : (k : ℕ) < Fintype.card ι := k.isLt
  omega

/-- **Pigeonhole subset-minimum bound.** Any nonempty subset `s : Finset ι` of cardinality at least
`Fintype.card ι - k` satisfies `s.inf' hs f ≤ PaperLib.Fintype.orderStatistic k f`. -/
theorem inf'_le_orderStatistic_of_card_ge (k : Fin (Fintype.card ι)) (f : ι → α)
    {s : Finset ι} (hs : s.Nonempty) (hcard : Fintype.card ι - (k : ℕ) ≤ s.card) :
    s.inf' hs f ≤ orderStatistic k f := by
  obtain ⟨i, his, hi⟩ := exists_mem_le_orderStatistic_of_card_ge k f hcard
  exact le_trans (Finset.inf'_le f his) hi

/-- **Pigeonhole subset-maximum existence.** Any subset `s : Finset ι` of cardinality at least
`k + 1` contains an element `i ∈ s` with `PaperLib.Fintype.orderStatistic k f ≤ f i`. -/
theorem exists_mem_orderStatistic_le_of_card_ge (k : Fin (Fintype.card ι)) (f : ι → α)
    {s : Finset ι} (hs : (k : ℕ) + 1 ≤ s.card) :
    ∃ i ∈ s, orderStatistic k f ≤ f i := by
  by_contra h
  push Not at h
  have hsub : s ⊆ Finset.univ.filter fun i ↦ f i < orderStatistic k f := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩
  have hlt : (k : ℕ) < (Finset.univ.filter fun i ↦ f i < orderStatistic k f).card :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hs (Finset.card_le_card hsub))
  exact (lt_irrefl (orderStatistic k f)) ((orderStatistic_lt_iff k f (orderStatistic k f)).mpr hlt)

/-- **Pigeonhole subset-maximum bound.** Any nonempty subset `s : Finset ι` of cardinality at least
`k + 1` satisfies `PaperLib.Fintype.orderStatistic k f ≤ s.sup' hs f`. -/
theorem orderStatistic_le_sup'_of_card_ge (k : Fin (Fintype.card ι)) (f : ι → α)
    {s : Finset ι} (hs : s.Nonempty) (hcard : (k : ℕ) + 1 ≤ s.card) :
    orderStatistic k f ≤ s.sup' hs f := by
  obtain ⟨i, his, hi⟩ := exists_mem_orderStatistic_le_of_card_ge k f hcard
  exact le_trans hi (Finset.le_sup' f his)

end OrderStatistic

section Witness

/-- Concrete witness on `Fin 3` computing all three order statistics of an unsorted function
`![30, 10, 20] : Fin 3 → ℤ`, witnessing equality attainment in both pigeonhole bounds, and
demonstrating strict sharpness when either cardinality threshold drops by `1`. -/
theorem orderStatistic_fin3_witness :
    let f : Fin 3 → ℤ := ![30, 10, 20]
    let k₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by decide⟩
    let k₁ : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
    let k₂ : Fin (Fintype.card (Fin 3)) := ⟨2, by decide⟩
    orderStatistic k₀ f = 10 ∧
      orderStatistic k₁ f = 20 ∧
      orderStatistic k₂ f = 30 ∧
      ({0, 2} : Finset (Fin 3)).inf' (by decide) f = orderStatistic k₁ f ∧
      ({1, 2} : Finset (Fin 3)).sup' (by decide) f = orderStatistic k₁ f ∧
      (∀ i ∈ ({0} : Finset (Fin 3)), orderStatistic k₁ f < f i) ∧
      (∀ i ∈ ({1} : Finset (Fin 3)), f i < orderStatistic k₁ f) := by
  intro f k₀ k₁ k₂
  have h₀ : orderStatistic k₀ f = 10 := (orderStatistic_eq_iff k₀ f 10).mpr (by decide)
  have h₁ : orderStatistic k₁ f = 20 := (orderStatistic_eq_iff k₁ f 20).mpr (by decide)
  have h₂ : orderStatistic k₂ f = 30 := (orderStatistic_eq_iff k₂ f 30).mpr (by decide)
  refine ⟨h₀, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · rw [h₁]; decide
  · rw [h₁]; decide
  · rw [h₁]; decide
  · rw [h₁]; decide

end Witness

end PaperLib.Fintype
