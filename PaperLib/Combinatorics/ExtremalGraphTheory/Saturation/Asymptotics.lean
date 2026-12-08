module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Asymptotics and Canonical Conjectures in Graph Saturation

Linear saturation asymptotic predicates (`SimpleGraph.HasLinearSaturationWith`,
`SimpleGraph.HasLinearSaturation`), canonical `Prop` formulations of open conjectures in extremal
graph saturation, isomorphism invariance, and unconditional small-clique witnesses (`K₂`, `K₃`)
under standard Lean axioms:

1. **`SimpleGraph.HasLinearSaturationWith`, `SimpleGraph.HasLinearSaturation`, and
   `SimpleGraph.TuzaLinearSaturationConjecture`** (Tuza, 1992): for every finite simple graph `F`,
   the limit `lim_{n → ∞} sat(n, F) / n` exists (equivalently, there exists a slope `c_F : ℝ` such
   that `sat(n, F) = c_F * n + o(n)` as `n → ∞`).
2. **`SimpleGraph.FurediKimCycleSaturationConjecture`** (Füredi–Kim, 2013): there exist `k₀ : ℕ`
   and `C : ℝ` such that for all `k ≥ k₀` and `n : ℕ`,
   `|sat(n, C_k) - ((k - 3) / (k - 4)) * n| ≤ C * k ^ 2`.
3. **Unconditional witnesses**: `SimpleGraph.hasLinearSaturation_completeGraph_two` (`c = 0`) and
   `SimpleGraph.hasLinearSaturation_completeGraph_three` (`c = 1` via `sat(n, K₃) = n - 1` for
   `1 ≤ n`).

## Main declarations

* `SimpleGraph.HasLinearSaturationWith`, `SimpleGraph.HasLinearSaturation`,
  `SimpleGraph.hasLinearSaturationWith_iff_isLittleO`,
  `SimpleGraph.HasLinearSaturationWith.isLittleO`,
  `SimpleGraph.HasLinearSaturationWith.isBigO`, `SimpleGraph.hasLinearSaturationWith_of_isBigO_one`,
  `SimpleGraph.hasLinearSaturationWith_of_abs_sub_le`, `SimpleGraph.HasLinearSaturationWith.unique`,
  `SimpleGraph.HasLinearSaturationWith.nonneg`, `SimpleGraph.Iso.hasLinearSaturationWith_iff`,
  `SimpleGraph.Iso.hasLinearSaturation_iff`, `SimpleGraph.hasLinearSaturationWith_of_eventually_eq`.
* `SimpleGraph.TuzaLinearSaturationConjecture`, `SimpleGraph.TuzaLinearSaturationConjecture.apply`,
  `SimpleGraph.FurediKimCycleSaturationConjecture`.
* `SimpleGraph.saturationNumber_completeGraph_two`,
  `SimpleGraph.hasLinearSaturation_completeGraph_two`,
  `SimpleGraph.saturationNumber_completeGraph_three`,
  `SimpleGraph.hasLinearSaturation_completeGraph_three`.
-/

@[expose] public section

open Asymptotics Filter

namespace SimpleGraph

section Conjectures

/-- A simple graph `F` satisfies **linear saturation asymptotics** with slope `c : ℝ` if
`lim_{n → ∞} sat(n, F) / n = c`, equivalently `sat(n, F) = c * n + o(n)` as `n → ∞`. -/
def HasLinearSaturationWith {W : Type*} (F : SimpleGraph W) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (saturationNumber n F : ℝ) / (n : ℝ)) atTop (nhds c)

lemma hasLinearSaturationWith_def {W : Type*} (F : SimpleGraph W) (c : ℝ) :
    HasLinearSaturationWith F c =
      Tendsto (fun n : ℕ ↦ (saturationNumber n F : ℝ) / (n : ℝ)) atTop (nhds c) :=
  rfl

@[simp, grind =]
lemma hasLinearSaturationWith_iff {W : Type*} (F : SimpleGraph W) (c : ℝ) :
    HasLinearSaturationWith F c ↔
      Tendsto (fun n : ℕ ↦ (saturationNumber n F : ℝ) / (n : ℝ)) atTop (nhds c) :=
  Iff.rfl

/-- `HasLinearSaturationWith F c` is equivalent to `sat(n, F) - c * n = o(n)` on
`Filter.atTop`. -/
theorem hasLinearSaturationWith_iff_isLittleO {W : Type*} {F : SimpleGraph W} {c : ℝ} :
    HasLinearSaturationWith F c ↔
      (fun n : ℕ ↦ (saturationNumber n F : ℝ) - c * (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hgf : ∀ᶠ n : ℕ in atTop, (n : ℝ) = 0 → (saturationNumber n F : ℝ) - c * (n : ℝ) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (by positivity)
  rw [isLittleO_iff_tendsto' hgf, HasLinearSaturationWith, ← tendsto_sub_nhds_zero_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

/-- `HasLinearSaturationWith F c` implies `sat(n, F) - c * n = o(n)` on `Filter.atTop`. -/
theorem HasLinearSaturationWith.isLittleO {W : Type*} {F : SimpleGraph W} {c : ℝ}
    (h : HasLinearSaturationWith F c) :
    (fun n : ℕ ↦ (saturationNumber n F : ℝ) - c * (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  hasLinearSaturationWith_iff_isLittleO.mp h

/-- `HasLinearSaturationWith F c` implies `sat(n, F) = O(n)` on `Filter.atTop`. -/
theorem HasLinearSaturationWith.isBigO {W : Type*} {F : SimpleGraph W} {c : ℝ}
    (h : HasLinearSaturationWith F c) :
    (fun n : ℕ ↦ (saturationNumber n F : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ (saturationNumber n F : ℝ) - c * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := h.isLittleO.isBigO
  have h2 : (fun n : ℕ ↦ c * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left c
  simpa using h1.add h2

/-- Any graph `F` with `sat(n, F) - c * n = O(1)` satisfies `HasLinearSaturationWith F c`. -/
theorem hasLinearSaturationWith_of_isBigO_one {W : Type*} {F : SimpleGraph W} {c : ℝ}
    (h : (fun n : ℕ ↦ (saturationNumber n F : ℝ) - c * (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    HasLinearSaturationWith F c := by
  rw [hasLinearSaturationWith_iff_isLittleO]
  refine h.trans_isLittleO ?_
  rw [isLittleO_const_left]
  exact Or.inr (by simpa [Function.comp_def] using tendsto_natCast_atTop_atTop (R := ℝ))

/-- Any graph `F` with uniformly bounded remainder `|sat(n, F) - c * n| ≤ C` satisfies
`HasLinearSaturationWith F c`. -/
theorem hasLinearSaturationWith_of_abs_sub_le {W : Type*} {F : SimpleGraph W} {c C : ℝ}
    (h : ∀ n : ℕ, |(saturationNumber n F : ℝ) - c * (n : ℝ)| ≤ C) :
    HasLinearSaturationWith F c := by
  refine hasLinearSaturationWith_of_isBigO_one ?_
  refine IsBigO.of_bound (max C 0) (Filter.Eventually.of_forall fun n ↦ ?_)
  simpa using (h n).trans (le_max_left C 0)

/-- The limiting linear saturation slope is unique. -/
theorem HasLinearSaturationWith.unique {W : Type*} {F : SimpleGraph W} {c₁ c₂ : ℝ}
    (h₁ : HasLinearSaturationWith F c₁) (h₂ : HasLinearSaturationWith F c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Any limiting linear saturation slope is nonnegative. -/
theorem HasLinearSaturationWith.nonneg {W : Type*} {F : SimpleGraph W} {c : ℝ}
    (h : HasLinearSaturationWith F c) : 0 ≤ c :=
  ge_of_tendsto' h fun n ↦ by positivity

/-- `HasLinearSaturation F` holds when the limit `lim_{n → ∞} sat(n, F) / n` exists
(equivalently, there exists a real slope `c` such that `sat(n, F) = c * n + o(n)`). -/
def HasLinearSaturation {W : Type*} (F : SimpleGraph W) : Prop :=
  ∃ c : ℝ, HasLinearSaturationWith F c

lemma hasLinearSaturation_def {W : Type*} (F : SimpleGraph W) :
    HasLinearSaturation F =
      (∃ c : ℝ, Tendsto (fun n : ℕ ↦ (saturationNumber n F : ℝ) / (n : ℝ)) atTop (nhds c)) :=
  rfl

@[simp, grind =]
lemma hasLinearSaturation_iff {W : Type*} (F : SimpleGraph W) :
    HasLinearSaturation F ↔
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (saturationNumber n F : ℝ) / (n : ℝ)) atTop (nhds c) :=
  Iff.rfl

/-- Isomorphism invariance of `HasLinearSaturationWith`. -/
theorem Iso.hasLinearSaturationWith_iff {W W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (c : ℝ) :
    HasLinearSaturationWith F c ↔ HasLinearSaturationWith F' c := by
  simp only [HasLinearSaturationWith, saturationNumber_congr_right _ e]

/-- Isomorphism invariance of `HasLinearSaturation`. -/
theorem Iso.hasLinearSaturation_iff {W W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') : HasLinearSaturation F ↔ HasLinearSaturation F' := by
  simp only [HasLinearSaturation, Iso.hasLinearSaturationWith_iff e]

/-- **Tuza's Linear Saturation Conjecture (1992)** ([Tuza 1992, *Asymptotic growth of sparse
saturated structures is locally determined*]): for every finite simple graph `F`, the limit
`lim_{n → ∞} sat(n, F) / n` exists (equivalently, there exists `c_F : ℝ` such that
`sat(n, F) = c_F * n + o(n)`). -/
def TuzaLinearSaturationConjecture : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasLinearSaturation F

lemma tuzaLinearSaturationConjecture_def :
    TuzaLinearSaturationConjecture =
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasLinearSaturation F :=
  rfl

@[simp, grind =]
lemma tuzaLinearSaturationConjecture_iff :
    TuzaLinearSaturationConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasLinearSaturation F :=
  Iff.rfl

/-- Tuza's linear saturation conjecture implies `HasLinearSaturation F` for every finite simple
graph `F` in any universe. -/
theorem TuzaLinearSaturationConjecture.apply {W : Type*} [Finite W]
    (h : TuzaLinearSaturationConjecture) (F : SimpleGraph W) : HasLinearSaturation F := by
  have := Fintype.ofFinite W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  exact (Iso.hasLinearSaturation_iff (Iso.map e F)).mpr (h (Fintype.card W) (F.map e))

/-- **Füredi–Kim Cycle Saturation Conjecture (2013)** ([Füredi–Kim 2013, *Cycle-saturated graphs
with minimum number of edges*]): there exist `k₀ : ℕ` and `C : ℝ` such that for all `k ≥ k₀` and
`n : ℕ`, `|sat(n, C_k) - ((k - 3) / (k - 4)) * n| ≤ C * k ^ 2`. -/
def FurediKimCycleSaturationConjecture : Prop :=
  ∃ (k₀ : ℕ) (C : ℝ), 5 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ,
      |(saturationNumber n (cycleGraph k) : ℝ) - ((k - 3 : ℝ) / (k - 4 : ℝ)) * (n : ℝ)| ≤
        C * (k : ℝ) ^ 2

lemma furediKimCycleSaturationConjecture_def :
    FurediKimCycleSaturationConjecture =
      (∃ (k₀ : ℕ) (C : ℝ), 5 ≤ k₀ ∧
        ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ,
          |(saturationNumber n (cycleGraph k) : ℝ) - ((k - 3 : ℝ) / (k - 4 : ℝ)) * (n : ℝ)| ≤
            C * (k : ℝ) ^ 2) :=
  rfl

@[simp, grind =]
lemma furediKimCycleSaturationConjecture_iff :
    FurediKimCycleSaturationConjecture ↔
      ∃ (k₀ : ℕ) (C : ℝ), 5 ≤ k₀ ∧
        ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ,
          |(saturationNumber n (cycleGraph k) : ℝ) - ((k - 3 : ℝ) / (k - 4 : ℝ)) * (n : ℝ)| ≤
            C * (k : ℝ) ^ 2 :=
  Iff.rfl

end Conjectures

section Witnesses

/-- Unconditional Tuza linearity for `K₂ = (⊤ : SimpleGraph (Fin 2))`:
every `K₂`-free graph is empty, so `sat(n, K₂) = 0` for all `n`. -/
theorem saturationNumber_completeGraph_two (n : ℕ) :
    saturationNumber n (⊤ : SimpleGraph (Fin 2)) = 0 := by
  classical
  have hfree : (⊤ : SimpleGraph (Fin 2)).Free (⊥ : SimpleGraph (Fin n)) :=
    free_bot (by
      intro hbot
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      rw [hbot] at hadj
      exact hadj)
  have hsat : IsSaturated (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin n)) := by
    rw [isSaturated_iff_forall_isContained]
    refine ⟨hfree, fun u v hne _ ↦ ?_⟩
    let φ : Fin 2 → Fin n := fun i ↦ if i = 0 then u else v
    refine ⟨⟨⟨φ, fun {a b} hadj ↦ ?_⟩, fun a b heq ↦ ?_⟩⟩
    · fin_cases a <;> fin_cases b
      · exact False.elim ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 0 hadj)
      · exact Or.inr ⟨rfl, hne⟩
      · exact Or.inr ⟨Sym2.eq_swap, hne.symm⟩
      · exact False.elim ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 1 hadj)
    · fin_cases a <;> fin_cases b
      · rfl
      · change u = v at heq
        exact False.elim (hne heq)
      · change v = u at heq
        exact False.elim (hne heq.symm)
      · rfl
  have hle := saturationNumber_le_card_edgeFinset (Fintype.card_fin n) hsat
  have hempty : (⊥ : SimpleGraph (Fin n)).edgeFinset = ∅ := by ext e; simp
  have hle0 : saturationNumber n (⊤ : SimpleGraph (Fin 2)) ≤ 0 := by
    refine hle.trans_eq ?_
    rw [Finset.card_eq_zero]
    ext e
    simp
  exact Nat.eq_zero_of_le_zero hle0

/-- Unconditional verification of Tuza linearity at `F = K₂` with slope `0`. -/
theorem hasLinearSaturation_completeGraph_two :
    HasLinearSaturationWith (⊤ : SimpleGraph (Fin 2)) 0 :=
  hasLinearSaturationWith_of_abs_sub_le (C := 0) fun n ↦ by
    simp [saturationNumber_completeGraph_two n]

/-- For every `n ≥ 1`, `sat(n, K₃) = n - 1` (witnessed by star graphs `K_{1, n-1}`). -/
theorem saturationNumber_completeGraph_three {n : ℕ} (hn : 1 ≤ n) :
    saturationNumber n (⊤ : SimpleGraph (Fin 3)) = n - 1 := by
  classical
  have htop_iso : (⊤ : SimpleGraph (Fin 3)) ≃g cycleGraph 3 := by
    refine ⟨Equiv.refl (Fin 3), fun {a b} ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> decide
  rw [saturationNumber_congr_right n htop_iso]
  let S : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  have hS_free : (cycleGraph 3).Free S := by
    rw [Free, cycleGraph_isContained_iff (by omega : 2 < 3)]
    rintro ⟨r, c, _, hlen⟩
    have hc3 : c.length = 3 := hlen
    obtain ⟨u, v, w, h1, h2, h3⟩ :
        ∃ u v w : Fin n, S.Adj u v ∧ S.Adj v w ∧ S.Adj w u := by
      cases c with
      | nil => simp at hc3
      | @cons _ v1 _ hadj1 c₁ =>
        cases c₁ with
        | nil => simp at hc3
        | @cons _ v2 _ hadj2 c₂ =>
          cases c₂ with
          | nil => simp at hc3
          | @cons _ v3 _ hadj3 c₃ =>
            cases c₃ with
            | nil => exact ⟨r, v1, v2, hadj1, hadj2, hadj3⟩
            | cons _ _ => simp at hc3
    rcases h1 with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩ <;>
      rcases h2 with ⟨hv0', hw0⟩ | ⟨hw0, hv0'⟩ <;>
      rcases h3 with ⟨hw0', hu0'⟩ | ⟨hu0', hw0'⟩ <;>
      omega
  have hS_sat : IsSaturated (cycleGraph 3) S := by
    rw [isSaturated_cycleGraph_iff (by omega : 3 ≤ 3)]
    refine ⟨hS_free, fun u v hne hadj ↦ ?_⟩
    have hu0 : u.val ≠ 0 := by
      intro h0
      apply hadj
      exact Or.inl ⟨h0, fun hv0 ↦ hne (Fin.ext (h0.trans hv0.symm))⟩
    have hv0 : v.val ≠ 0 := by
      intro h0
      apply hadj
      exact Or.inr ⟨h0, fun hu0' ↦ hne (Fin.ext (hu0'.trans h0.symm))⟩
    let z : Fin n := ⟨0, by omega⟩
    have huz : S.Adj u z := Or.inr ⟨rfl, hu0⟩
    have hzv : S.Adj z v := Or.inl ⟨rfl, hv0⟩
    let p : S.Walk u v := Walk.cons huz (Walk.cons hzv Walk.nil)
    refine ⟨p, ?_, rfl⟩
    refine Walk.IsPath.cons (Walk.IsPath.cons .nil ?_) ?_
    · simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      exact hv0 (congrArg Fin.val h.symm)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨fun h ↦ hu0 (congrArg Fin.val h), hne⟩
  have hS_edges : S.edgeFinset.card = n - 1 := by
    have hsum := S.sum_degrees_eq_twice_card_edges
    have hdeg0 : S.degree ⟨0, by omega⟩ = n - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : S.neighborFinset ⟨0, by omega⟩ = Finset.univ.erase ⟨0, by omega⟩ := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          Fin.ext_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, h0⟩)
          · exact h
          · exact absurd rfl h0
        · intro hx
          exact Or.inl ⟨rfl, hx⟩
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        Finset.card_univ, Fintype.card_fin]
    have hdeg_pos : ∀ x : Fin n, x ≠ ⟨0, by omega⟩ → S.degree x = 1 := by
      intro x hx
      rw [← card_neighborFinset_eq_degree]
      have hsub : S.neighborFinset x = {⟨0, by omega⟩} := by
        ext y
        simp only [mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
        have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
        constructor
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact absurd h1 hx0
          · exact h2
        · intro hy
          exact Or.inr ⟨hy, hx0⟩
      rw [hsub, Finset.card_singleton]
    have hsplit : ∑ v : Fin n, S.degree v =
        S.degree ⟨0, by omega⟩ + ∑ v ∈ Finset.univ.erase ⟨0, by omega⟩, S.degree v := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hrest : ∑ v ∈ Finset.univ.erase ⟨0, by omega⟩, S.degree v = n - 1 := by
      calc ∑ v ∈ Finset.univ.erase ⟨0, by omega⟩, S.degree v
          = ∑ _v ∈ Finset.univ.erase ⟨0, by omega⟩, 1 :=
            Finset.sum_congr rfl fun v hv ↦ hdeg_pos v (Finset.mem_erase.mp hv).1
        _ = (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card := by simp
        _ = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
            Finset.card_univ, Fintype.card_fin]
    omega
  have hupper : saturationNumber n (cycleGraph 3) ≤ n - 1 :=
    (saturationNumber_le_card_edgeFinset (Fintype.card_fin n) hS_sat).trans_eq hS_edges
  have hlower : n - 1 ≤ saturationNumber n (cycleGraph 3) := by
    have hne_c : (cycleGraph 3) ≠ ⊥ := by
      intro hbot
      have hadj : (cycleGraph 3).Adj 0 1 := by decide
      rw [hbot] at hadj
      exact hadj
    obtain ⟨G, _, hGsat, hGcard⟩ := exists_isSaturated_card_edgeFinset_eq_saturationNumber n hne_c
    rw [← hGcard]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hconn : G.Connected := hGsat.connected_of_cycleGraph (by omega : 3 ≤ 3)
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, ← edgeFinset_card]
      at hle
    omega
  omega

/-- Unconditional verification of Tuza linearity at `F = K₃` with slope `1`. -/
theorem hasLinearSaturation_completeGraph_three :
    HasLinearSaturationWith (⊤ : SimpleGraph (Fin 3)) 1 := by
  refine hasLinearSaturationWith_of_abs_sub_le (C := 1) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hle : saturationNumber 0 (⊤ : SimpleGraph (Fin 3)) = 0 := by
      have hsat : IsSaturated (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 0)) :=
        (isSaturated_iff_forall_isContained _ _).mpr
          ⟨fun ⟨f⟩ ↦ Fin.elim0 (f.toEmbedding 0), fun u ↦ Fin.elim0 u⟩
      have h0 := saturationNumber_le_card_edgeFinset (Fintype.card_fin 0) hsat
      have h0' : saturationNumber 0 (⊤ : SimpleGraph (Fin 3)) ≤ 0 := by
        refine h0.trans_eq ?_
        rw [Finset.card_eq_zero]
        ext e
        simp
      exact Nat.eq_zero_of_le_zero h0'
    simp [hle]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [saturationNumber_completeGraph_three hn1, Nat.cast_sub hn1]
    norm_num

/-- Conditional sufficiency helper: any graph `F` whose saturation number agrees with `c * n + d`
for all `n ≥ n₀` satisfies `HasLinearSaturationWith F c`. -/
theorem hasLinearSaturationWith_of_eventually_eq {W : Type*} {F : SimpleGraph W}
    {c d : ℝ} {n₀ : ℕ} (h : ∀ n ≥ n₀, (saturationNumber n F : ℝ) = c * n + d) :
    HasLinearSaturationWith F c := by
  classical
  refine hasLinearSaturationWith_of_abs_sub_le
    (C := max |d| (∑ n ∈ Finset.range n₀, |(saturationNumber n F : ℝ) - c * n|)) fun n ↦ ?_
  by_cases hn : n₀ ≤ n
  · rw [h n hn]
    have : c * n + d - c * n = d := by ring
    rw [this]
    exact le_max_left _ _
  · have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : |(saturationNumber n F : ℝ) - c * n| ≤
        ∑ m ∈ Finset.range n₀, |(saturationNumber m F : ℝ) - c * m| :=
      Finset.single_le_sum (f := fun m ↦ |(saturationNumber m F : ℝ) - c * m|)
        (fun m _ ↦ abs_nonneg _) hmem
    exact hle.trans (le_max_right _ _)

end Witnesses

end SimpleGraph
