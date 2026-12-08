module

public import PaperLib.Combinatorics.Hypergraph.CliqueIndep
public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraic
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Algebraic Ramsey Numbers, Perturbation, Order-Independence, and Step-Down

This module develops foundational Ramsey theory, perturbation machinery, order-independence, and
multicolor step-down for semi-algebraic uniform hypergraphs on `TauCeti.UniformHypergraph`:
1. **Base-2 tower function** (`Real.towerTwo`) with positivity, strict monotonicity, and growth.
2. **Two-color, multicolor, and fixed-description semi-algebraic Ramsey numbers**
   (`IsSemiAlgRamsey`, `semiAlgRamsey`, `IsCoveringColoring`, `IsSemiAlgCoveringColoring`,
   `IsSemiAlgCoveringColoringOrder`, `HasMonoClique`, `IsMulticolorSemiAlgRamsey`,
   `multicolorSemiAlgRamsey`, `HasSemiAlgDescOrder`, `HasSemiAlgDesc`, `IsSemiAlgDescRamsey`,
   `semiAlgDescRamsey`).
3. **Perturbation and order-independence** (`IsRobustSemiAlgWitnessAt`, `IsRobustSemiAlgOrderAt`,
   `IsSemiAlgOrder.isRobustSemiAlgOrderAt`, `IsSemiAlgOrder.isSemiAlg`,
   `IsSemiAlg.isSemiAlgOrder_two`, `IsSemiAlg.isSemiAlgOrder`).
4. **Erdős–Rado multicolor semi-algebraic step-down** (`exists_monochromatic_clique_stepDown`).
5. **Open conjectures** (`AsymmetricSemiAlgRamseyConjecture`, `SemiAlgRamseyTowerDepthConjecture`)
   and their unmarked base cases (`semiAlgRamsey_lt_two_rpow_log_sq_of_le_three`,
   `semiAlgRamsey_le_of_min_eq_zero`).
6. **Concrete nontrivial witnesses** for `Real.towerTwo`, `semiAlgRamsey`, and `IsCoveringColoring`.

Higher-uniformity Erdős–Hajnal stepping-up (`r ≥ 3`, `stepUpHigh`) and its algebraic
preservation theorem live in `PaperLib.Combinatorics.Hypergraph.HigherStepUp`. Multicolor
polynomial and logarithmic Ramsey bounds (`r = 2`, `r = 3`) live in
`PaperLib.Combinatorics.Hypergraph.SemiAlgebraicMulticolor`.

## Main declarations

- `Real.towerTwo`, `Real.towerTwo_succ_of_pos`, `Real.towerTwo_pos`, `Real.towerTwo_strictMono`,
  `Real.towerTwo_mono`, `Real.le_towerTwo`
- `TauCeti.UniformHypergraph.IsSemiAlgRamsey`, `semiAlgRamsey`, `semiAlgRamsey_le_iff`,
  `lt_semiAlgRamsey_iff`, `semiAlgRamsey_le_hypergraphRamsey₂`, `semiAlgRamsey_mono`,
  `semiAlgRamsey_comm`
- `TauCeti.UniformHypergraph.IsCoveringColoring`, `IsSemiAlgCoveringColoring`,
  `IsSemiAlgCoveringColoringOrder`, `HasMonoClique`, `IsMulticolorSemiAlgRamsey`,
  `multicolorSemiAlgRamsey`
- `TauCeti.UniformHypergraph.HasSemiAlgDescOrder`, `HasSemiAlgDesc`, `IsSemiAlgDescRamsey`,
  `semiAlgDescRamsey`
- `TauCeti.UniformHypergraph.IsRobustSemiAlgWitnessAt`, `IsRobustSemiAlgOrderAt`,
  `IsSemiAlgOrder.isRobustSemiAlgOrderAt`, `IsSemiAlg.isSemiAlgOrder_two`,
  `IsSemiAlg.isSemiAlgOrder`
- `TauCeti.UniformHypergraph.exists_monochromatic_clique_stepDown`
- `TauCeti.UniformHypergraph.AsymmetricSemiAlgRamseyConjecture`,
  `TauCeti.UniformHypergraph.SemiAlgRamseyTowerDepthConjecture`,
  `TauCeti.UniformHypergraph.semiAlgRamsey_lt_two_rpow_log_sq_of_le_three`,
  `TauCeti.UniformHypergraph.semiAlgRamsey_le_of_min_eq_zero`
-/

@[expose] public section

open Finset MvPolynomial SignType

namespace Real

/-- The **base-2 tower function** `towerTwo k x` (`0, 1 ↦ x`, `k + 2 ↦ 2 ^ towerTwo (k + 1) x`). -/
noncomputable def towerTwo : ℕ → ℝ → ℝ
  | 0, x => x | 1, x => x | k + 2, x => (2 : ℝ) ^ towerTwo (k + 1) x

@[simp, grind =] lemma towerTwo_zero (x : ℝ) : towerTwo 0 x = x := rfl

@[simp, grind =] lemma towerTwo_one (x : ℝ) : towerTwo 1 x = x := rfl

@[simp, grind =] lemma towerTwo_two (x : ℝ) : towerTwo 2 x = (2 : ℝ) ^ x := rfl

/-- Step recurrence `towerTwo (k + 1) x = 2 ^ towerTwo k x` for `0 < k`. -/
lemma towerTwo_succ_of_pos {k : ℕ} (hk : 0 < k) (x : ℝ) :
    towerTwo (k + 1) x = (2 : ℝ) ^ towerTwo k x := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

/-- Positivity of `towerTwo k x` for `2 ≤ k` and every `x : ℝ`. -/
theorem towerTwo_pos {k : ℕ} (hk : 2 ≤ k) (x : ℝ) : 0 < towerTwo k x := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show k' + 2 = (k' + 1) + 1 by omega, towerTwo_succ_of_pos (by omega)]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Strict monotonicity of `x ↦ towerTwo k x` for every `k : ℕ`. -/
theorem towerTwo_strictMono (k : ℕ) : StrictMono (towerTwo k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => cases k with
    | zero => exact strictMono_id
    | succ _ => exact fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (ih hab)

/-- Monotonicity of `x ↦ towerTwo k x` for every `k : ℕ`. -/
theorem towerTwo_mono (k : ℕ) : Monotone (towerTwo k) := (towerTwo_strictMono k).monotone

private lemma le_two_rpow (x : ℝ) : x ≤ (2 : ℝ) ^ x := by
  rcases lt_or_ge x 0 with hx | hx
  · exact hx.le.trans (Real.rpow_pos_of_pos (by norm_num) x).le
  · have hlog : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : 1 + x / 2 * Real.log 2 ≤ Real.exp (x / 2 * Real.log 2) := by
      linarith [Real.add_one_le_exp (x / 2 * Real.log 2)]
    have hsq : (1 + x / 2 * Real.log 2) ^ 2 ≤ (2 : ℝ) ^ x :=
      (pow_le_pow_left₀ (by nlinarith) hexp 2).trans_eq (by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring)
    nlinarith [sq_nonneg (x * Real.log 2 / 2 - 1), sq_nonneg (x / 3 - 1 / 2)]

/-- Growth lower bound `x ≤ towerTwo k x` for every `k : ℕ` and `x : ℝ`. -/
theorem le_towerTwo (k : ℕ) (x : ℝ) : x ≤ towerTwo k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => cases k with | zero => exact le_rfl | succ _ => exact ih.trans (le_two_rpow _)

/-- Monotonicity of `towerTwo k x` in the tower height `k`. -/
theorem towerTwo_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ) : towerTwo k₁ x ≤ towerTwo k₂ x := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact ih.trans (le_two_rpow _)

end Real

namespace TauCeti.UniformHypergraph

section RamseyAndDescriptions

variable {r d d' D D' m m' p s s' n n' N N' : ℕ} {V W : Type*}

lemma isSemiAlgOrder_empty [Fintype V] [LinearOrder V] (r d D m : ℕ) :
    (empty r V).IsSemiAlgOrder d D m :=
  ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ false, fun _ ↦ by simp, by
    ext e; by_cases he : #e = r <;> simp [mem_semiAlgHypergraph_edges_iff, he]⟩

/-- Every finite linear order lifts `IsSemiAlgOrder` to `IsSemiAlg`. -/
theorem IsSemiAlgOrder.isSemiAlg [Fintype V] [LinearOrder V] {H : UniformHypergraph r V}
    (h : H.IsSemiAlgOrder d D m) : H.IsSemiAlg d D m :=
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  ⟨e.symm.toEquiv, IsSemiAlgOrder.of_strictMono e.strictMono
    (fun _ _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) h⟩

lemma isSemiAlg_empty [Fintype W] (r d D m : ℕ) : (empty r W).IsSemiAlg d D m := by
  let σ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have heq : (empty r W).mapEquiv σ = empty r (Fin (Fintype.card W)) := by
    ext e; simp [mem_mapEquiv_edges_iff]
  exact ⟨σ, heq ▸ isSemiAlgOrder_empty r d D m⟩

private noncomputable def restrictFin (hNN' : N ≤ N') (H : UniformHypergraph r (Fin N')) :
    UniformHypergraph r (Fin N) :=
  (H.subtypeInduce (fun x : Fin N' ↦ x.1 < N)).mapEquiv
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hNN'⟩, i.2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩

private lemma restrictFin_isSemiAlg (hNN' : N ≤ N') {H : UniformHypergraph r (Fin N')}
    (hH : H.IsSemiAlg d D m) : (restrictFin hNN' H).IsSemiAlg d D m :=
  ((H.subtypeInduce _).isoMapEquiv _).symm.isSemiAlg_iff.mpr (hH.induceSubtype _)

private lemma restrictFin_bounds (hNN' : N ≤ N') (H : UniformHypergraph r (Fin N')) :
    (restrictFin hNN' H).cliqueNum ≤ H.cliqueNum ∧ (restrictFin hNN' H).indepNum ≤ H.indepNum := by
  rw [restrictFin, cliqueNum_mapEquiv, indepNum_mapEquiv]
  exact ⟨(H.isInducedEmbed_induceSubtype_val _).cliqueNum_le,
    (H.isInducedEmbed_induceSubtype_val _).indepNum_le⟩

private lemma mem_restrictFin_edges_iff (hNN' : N ≤ N') (H : UniformHypergraph r (Fin N'))
    (e : Finset (Fin N)) :
    e ∈ (restrictFin hNN' H).edges ↔ e.map (Fin.castLEEmb hNN') ∈ H.edges := by
  rw [restrictFin, mem_mapEquiv_edges_iff, mem_induceSubtype_edges_iff]
  refine iff_of_eq (congrArg (· ∈ H.edges) ?_)
  ext x; simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    Equiv.coe_toEmbedding, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.castLEEmb_apply]
  exact ⟨fun ⟨_, _, ⟨a, ha, hax⟩, rfl⟩ ↦ ⟨a, ha, congrArg Subtype.val hax⟩,
    fun ⟨a, ha, hax⟩ ↦ ⟨x, hax ▸ a.2, ⟨a, ha, Subtype.ext hax⟩, rfl⟩⟩

/-- Two-color **semi-algebraic Ramsey predicate** on `Fin N`. -/
def IsSemiAlgRamsey (r d D m s n N : ℕ) : Prop :=
  ∀ H : UniformHypergraph r (Fin N), H.IsSemiAlg d D m → s ≤ H.cliqueNum ∨ n ≤ H.indepNum

lemma isSemiAlgRamsey_def (r d D m s n N : ℕ) : IsSemiAlgRamsey r d D m s n N =
    (∀ H : UniformHypergraph r (Fin N), H.IsSemiAlg d D m → s ≤ H.cliqueNum ∨ n ≤ H.indepNum) :=
  rfl

@[simp, grind =] lemma isSemiAlgRamsey_iff : IsSemiAlgRamsey r d D m s n N ↔
    ∀ H : UniformHypergraph r (Fin N), H.IsSemiAlg d D m → s ≤ H.cliqueNum ∨ n ≤ H.indepNum :=
  Iff.rfl

/-- The **semi-algebraic Ramsey number** `R_r^{d,D,m}(s, n)`. -/
noncomputable def semiAlgRamsey (r d D m s n : ℕ) : ℕ :=
  sInf {N : ℕ | IsSemiAlgRamsey r d D m s n N}

lemma semiAlgRamsey_def (r d D m s n : ℕ) :
    semiAlgRamsey r d D m s n = sInf {N : ℕ | IsSemiAlgRamsey r d D m s n N} := rfl

/-- Upward monotonicity of `IsSemiAlgRamsey` in `N`. -/
theorem IsSemiAlgRamsey.of_le (hNN' : N ≤ N') (h : IsSemiAlgRamsey r d D m s n N) :
    IsSemiAlgRamsey r d D m s n N' := fun H hH ↦
  (h (restrictFin hNN' H) (restrictFin_isSemiAlg hNN' hH)).imp
    (·.trans (restrictFin_bounds hNN' H).1) (·.trans (restrictFin_bounds hNN' H).2)

/-- Every classical two-color hypergraph Ramsey host satisfies `IsSemiAlgRamsey`. -/
theorem isSemiAlgRamsey_of_isHypergraphRamsey₂ (h : Finset.IsHypergraphRamsey₂ r (Fin N) s n) :
    IsSemiAlgRamsey r d D m s n N := fun H _ ↦ by
  classical
  let col : {e : Finset (Fin N) // e.card = r} → Fin 2 := fun e ↦ if e.1 ∈ H.edges then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp h col with ⟨S, hSc, hSm⟩ | ⟨T, hTc, hTm⟩
  · refine Or.inl (hSc ▸ (isClique_iff.mpr fun e he heS ↦ ?_).card_le_cliqueNum)
    have h0 := Finset.isUniformMono_iff.mp hSm e he heS; by_contra hnot; simp [col, hnot] at h0
  · refine Or.inr (hTc ▸ (isWeakIndep_iff.mpr fun e he heT ↦ ?_).card_le_indepNum)
    have h1 := Finset.isUniformMono_iff.mp hTm e (H.edge_card e he) heT; simp [col, he] at h1

theorem exists_isSemiAlgRamsey (r d D m s n : ℕ) : ∃ N : ℕ, IsSemiAlgRamsey r d D m s n N :=
  let ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey₂ r s n
  ⟨N, isSemiAlgRamsey_of_isHypergraphRamsey₂ hN⟩

theorem isSemiAlgRamsey_semiAlgRamsey (r d D m s n : ℕ) :
    IsSemiAlgRamsey r d D m s n (semiAlgRamsey r d D m s n) :=
  Nat.sInf_mem (s := {N : ℕ | IsSemiAlgRamsey r d D m s n N}) (exists_isSemiAlgRamsey r d D m s n)

@[simp, grind =] theorem semiAlgRamsey_le_iff :
    semiAlgRamsey r d D m s n ≤ N ↔ IsSemiAlgRamsey r d D m s n N :=
  ⟨fun h ↦ (isSemiAlgRamsey_semiAlgRamsey r d D m s n).of_le h, fun h ↦ Nat.sInf_le h⟩

theorem lt_semiAlgRamsey_iff : N < semiAlgRamsey r d D m s n ↔
    ∃ H : UniformHypergraph r (Fin N), H.IsSemiAlg d D m ∧ H.cliqueNum < s ∧ H.indepNum < n := by
  rw [← not_le, semiAlgRamsey_le_iff, isSemiAlgRamsey_iff]; push Not; rfl

theorem semiAlgRamsey_le_hypergraphRamsey₂ (r d D m s n : ℕ) :
    semiAlgRamsey r d D m s n ≤ Finset.hypergraphRamsey₂ r s n :=
  semiAlgRamsey_le_iff.mpr
    (isSemiAlgRamsey_of_isHypergraphRamsey₂ (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ r s n))

theorem semiAlgRamsey_mono (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (hs : s ≤ s') (hn : n ≤ n') :
    semiAlgRamsey r d D m s n ≤ semiAlgRamsey r d' D' m' s' n' :=
  semiAlgRamsey_le_iff.mpr fun H hH ↦
    (isSemiAlgRamsey_semiAlgRamsey r d' D' m' s' n' H (hH.mono hd hD hm)).imp hs.trans hn.trans

theorem semiAlgRamsey_comm (r d D m s n : ℕ) :
    semiAlgRamsey r d D m s n = semiAlgRamsey r d D m n s := by
  have h : ∀ a b, semiAlgRamsey r d D m a b ≤ semiAlgRamsey r d D m b a := fun a b ↦
    semiAlgRamsey_le_iff.mpr fun H hH ↦ by
      simpa [or_comm] using isSemiAlgRamsey_semiAlgRamsey r d D m b a H.edgeCompl
        (isSemiAlg_compl_iff.mpr hH)
  exact le_antisymm (h s n) (h n s)

@[simp] theorem semiAlgRamsey_zero_left (r d D m n : ℕ) : semiAlgRamsey r d D m 0 n = 0 :=
  Nat.eq_zero_of_le_zero (semiAlgRamsey_le_iff.mpr fun _ _ ↦ Or.inl (Nat.zero_le _))

@[simp] theorem semiAlgRamsey_zero_right (r d D m s : ℕ) : semiAlgRamsey r d D m s 0 = 0 := by
  rw [semiAlgRamsey_comm, semiAlgRamsey_zero_left]

theorem semiAlgRamsey_eq_min_of_lt (h : s < r ∨ n < r) : semiAlgRamsey r d D m s n = min s n := by
  refine le_antisymm ((semiAlgRamsey_le_hypergraphRamsey₂ r d D m s n).trans
    (Finset.hypergraphRamsey₂_eq_min_of_lt h).le) ?_
  by_contra! hlt
  have hR := isSemiAlgRamsey_semiAlgRamsey r d D m s n
    (empty r (Fin (semiAlgRamsey r d D m s n))) (isSemiAlg_empty r d D m)
  have hcl := (empty r (Fin (semiAlgRamsey r d D m s n))).cliqueNum_le_card
  have hin := (empty r (Fin (semiAlgRamsey r d D m s n))).indepNum_le_card
  simp only [Fintype.card_fin] at hcl hin; omega

theorem semiAlgRamsey_self_left (hr : 1 ≤ r) (hrn : r ≤ n) : semiAlgRamsey r d D m r n = n := by
  refine le_antisymm (semiAlgRamsey_le_iff.mpr fun H _ ↦ ?_) ?_
  · by_cases hne : H.edges.Nonempty
    · obtain ⟨e, he⟩ := hne
      have hcl : H.IsClique e := fun f hf hfe ↦
        (eq_of_subset_of_card_le hfe (by rw [hf, H.edge_card e he])) ▸ he
      exact Or.inl ((H.edge_card e he) ▸ hcl.card_le_cliqueNum)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Or.inr (by simpa using (isWeakIndep_iff.mpr fun e he _ ↦
        absurd (hne ▸ he) (notMem_empty e) : H.IsWeakIndep univ).card_le_indepNum)
  · by_contra! hlt
    have hR := isSemiAlgRamsey_semiAlgRamsey r d D m r n
      (empty r (Fin (semiAlgRamsey r d D m r n))) (isSemiAlg_empty r d D m)
    simp only [cliqueNum_empty hr, indepNum_empty, Fintype.card_fin] at hR; omega

theorem semiAlgRamsey_self_right (hr : 1 ≤ r) (hrs : r ≤ s) : semiAlgRamsey r d D m s r = s := by
  rw [semiAlgRamsey_comm, semiAlgRamsey_self_left hr hrs]

/-- A family `F : Fin p → UniformHypergraph r V` is a **covering `p`-coloring** of `V`. -/
def IsCoveringColoring (F : Fin p → UniformHypergraph r V) : Prop :=
  ∀ e : Finset V, #e = r → ∃ c : Fin p, e ∈ (F c).edges

lemma isCoveringColoring_def (F : Fin p → UniformHypergraph r V) :
    IsCoveringColoring F = (∀ e : Finset V, #e = r → ∃ c : Fin p, e ∈ (F c).edges) := rfl

@[simp, grind =] lemma isCoveringColoring_iff {F : Fin p → UniformHypergraph r V} :
    IsCoveringColoring F ↔ ∀ e : Finset V, #e = r → ∃ c : Fin p, e ∈ (F c).edges := Iff.rfl

/-- A covering `p`-coloring whose color classes all satisfy `IsSemiAlg d D m`. -/
def IsSemiAlgCoveringColoring [Fintype V] (d D m : ℕ) (F : Fin p → UniformHypergraph r V) : Prop :=
  IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlg d D m

lemma isSemiAlgCoveringColoring_def [Fintype V] (d D m : ℕ) (F : Fin p → UniformHypergraph r V) :
    IsSemiAlgCoveringColoring d D m F =
      (IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlg d D m) := rfl

@[simp, grind =] lemma isSemiAlgCoveringColoring_iff [Fintype V] {d D m : ℕ}
    {F : Fin p → UniformHypergraph r V} : IsSemiAlgCoveringColoring d D m F ↔
      IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlg d D m := Iff.rfl

/-- An order-fixed semi-algebraic covering `p`-coloring of complexity `(d, D, m)`. -/
def IsSemiAlgCoveringColoringOrder [Fintype V] [LinearOrder V] (d D m : ℕ)
    (F : Fin p → UniformHypergraph r V) : Prop :=
  IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlgOrder d D m

lemma isSemiAlgCoveringColoringOrder_def [Fintype V] [LinearOrder V] (d D m : ℕ)
    (F : Fin p → UniformHypergraph r V) : IsSemiAlgCoveringColoringOrder d D m F =
      (IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlgOrder d D m) := rfl

@[simp, grind =] lemma isSemiAlgCoveringColoringOrder_iff [Fintype V] [LinearOrder V] {d D m : ℕ}
    {F : Fin p → UniformHypergraph r V} : IsSemiAlgCoveringColoringOrder d D m F ↔
      IsCoveringColoring F ∧ ∀ c : Fin p, (F c).IsSemiAlgOrder d D m := Iff.rfl

/-- `F` has a **monochromatic `n`-clique** if some color class satisfies `n ≤ (F c).cliqueNum`. -/
def HasMonoClique (F : Fin p → UniformHypergraph r V) (n : ℕ) : Prop :=
  ∃ c : Fin p, n ≤ (F c).cliqueNum

lemma hasMonoClique_def (F : Fin p → UniformHypergraph r V) (n : ℕ) :
    HasMonoClique F n = (∃ c : Fin p, n ≤ (F c).cliqueNum) := rfl

@[simp, grind =] lemma hasMonoClique_iff {F : Fin p → UniformHypergraph r V} {n : ℕ} :
    HasMonoClique F n ↔ ∃ c : Fin p, n ≤ (F c).cliqueNum := Iff.rfl

/-- Multicolor **semi-algebraic Ramsey predicate** for covering `p`-colorings on `Fin N`. -/
def IsMulticolorSemiAlgRamsey (r d D m p n N : ℕ) : Prop :=
  ∀ F : Fin p → UniformHypergraph r (Fin N), IsSemiAlgCoveringColoring d D m F → HasMonoClique F n

lemma isMulticolorSemiAlgRamsey_def (r d D m p n N : ℕ) :
    IsMulticolorSemiAlgRamsey r d D m p n N = (∀ F : Fin p → UniformHypergraph r (Fin N),
      IsSemiAlgCoveringColoring d D m F → HasMonoClique F n) := rfl

@[simp, grind =] lemma isMulticolorSemiAlgRamsey_iff : IsMulticolorSemiAlgRamsey r d D m p n N ↔
    ∀ F : Fin p → UniformHypergraph r (Fin N), IsSemiAlgCoveringColoring d D m F →
      HasMonoClique F n := Iff.rfl

/-- The **multicolor semi-algebraic Ramsey number** for `p` covering color classes. -/
noncomputable def multicolorSemiAlgRamsey (r d D m p n : ℕ) : ℕ :=
  sInf {N : ℕ | IsMulticolorSemiAlgRamsey r d D m p n N}

lemma multicolorSemiAlgRamsey_def (r d D m p n : ℕ) :
    multicolorSemiAlgRamsey r d D m p n = sInf {N : ℕ | IsMulticolorSemiAlgRamsey r d D m p n N} :=
  rfl

theorem IsMulticolorSemiAlgRamsey.of_le (hNN' : N ≤ N')
    (h : IsMulticolorSemiAlgRamsey r d D m p n N) :
    IsMulticolorSemiAlgRamsey r d D m p n N' := fun F ⟨hcov, hsa⟩ ↦
  let ⟨c, hc⟩ := h (fun c ↦ restrictFin hNN' (F c))
    ⟨fun e he ↦ let ⟨c, hc⟩ := hcov (e.map (Fin.castLEEmb hNN')) (by simpa using he)
      ⟨c, (mem_restrictFin_edges_iff hNN' (F c) e).mpr hc⟩,
      fun c ↦ restrictFin_isSemiAlg hNN' (hsa c)⟩
  ⟨c, hc.trans (restrictFin_bounds hNN' (F c)).1⟩

theorem isMulticolorSemiAlgRamsey_of_isHypergraphRamsey
    (h : Finset.IsHypergraphRamsey r (Fin N) (fun _ : Fin p ↦ n)) :
    IsMulticolorSemiAlgRamsey r d D m p n N := fun F ⟨hcov, _⟩ ↦ by
  classical
  obtain ⟨c, S, hSc, hSm⟩ := Finset.isHypergraphRamsey_iff.mp h fun e ↦ (hcov e.1 e.2).choose
  exact ⟨c, hSc ▸ (isClique_iff.mpr fun e he heS ↦
    (Finset.isUniformMono_iff.mp hSm e he heS) ▸ (hcov e he).choose_spec).card_le_cliqueNum⟩

theorem exists_isMulticolorSemiAlgRamsey (r d D m p n : ℕ) :
    ∃ N : ℕ, IsMulticolorSemiAlgRamsey r d D m p n N :=
  let ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey r (fun _ : Fin p ↦ n)
  ⟨N, isMulticolorSemiAlgRamsey_of_isHypergraphRamsey hN⟩

theorem isMulticolorSemiAlgRamsey_multicolorSemiAlgRamsey (r d D m p n : ℕ) :
    IsMulticolorSemiAlgRamsey r d D m p n (multicolorSemiAlgRamsey r d D m p n) :=
  Nat.sInf_mem (s := {N : ℕ | IsMulticolorSemiAlgRamsey r d D m p n N})
    (exists_isMulticolorSemiAlgRamsey r d D m p n)

@[simp, grind =] theorem multicolorSemiAlgRamsey_le_iff :
    multicolorSemiAlgRamsey r d D m p n ≤ N ↔ IsMulticolorSemiAlgRamsey r d D m p n N :=
  ⟨fun h ↦ (isMulticolorSemiAlgRamsey_multicolorSemiAlgRamsey r d D m p n).of_le h,
   fun h ↦ Nat.sInf_le h⟩

theorem lt_multicolorSemiAlgRamsey_iff : N < multicolorSemiAlgRamsey r d D m p n ↔
    ∃ F : Fin p → UniformHypergraph r (Fin N),
      IsSemiAlgCoveringColoring d D m F ∧ ∀ c : Fin p, (F c).cliqueNum < n := by
  rw [← not_le, multicolorSemiAlgRamsey_le_iff, isMulticolorSemiAlgRamsey_iff]
  push Not; simp only [hasMonoClique_iff, not_exists, not_le]

theorem multicolorSemiAlgRamsey_le_hypergraphRamsey (r d D m p n : ℕ) :
    multicolorSemiAlgRamsey r d D m p n ≤ Finset.hypergraphRamsey r (fun _ : Fin p ↦ n) :=
  multicolorSemiAlgRamsey_le_iff.mpr (isMulticolorSemiAlgRamsey_of_isHypergraphRamsey
    (Finset.isHypergraphRamsey_hypergraphRamsey r (fun _ : Fin p ↦ n)))

theorem multicolorSemiAlgRamsey_mono (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (hn : n ≤ n') :
    multicolorSemiAlgRamsey r d D m p n ≤ multicolorSemiAlgRamsey r d' D' m' p n' :=
  multicolorSemiAlgRamsey_le_iff.mpr fun F ⟨hcov, hsa⟩ ↦
    let ⟨c, hc⟩ := isMulticolorSemiAlgRamsey_multicolorSemiAlgRamsey r d' D' m' p n' F
      ⟨hcov, fun c ↦ (hsa c).mono hd hD hm⟩
    ⟨c, hn.trans hc⟩

/-- Order-fixed **semi-algebraic description** `(f, Φ)` on a finite linear order `V`. -/
def HasSemiAlgDescOrder [Fintype V] [LinearOrder V]
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool)
    (H : UniformHypergraph r V) : Prop := ∃ P : V → Fin d → ℝ, H = semiAlgHypergraph P f Φ

lemma hasSemiAlgDescOrder_def [Fintype V] [LinearOrder V]
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool)
    (H : UniformHypergraph r V) :
    H.HasSemiAlgDescOrder f Φ = (∃ P : V → Fin d → ℝ, H = semiAlgHypergraph P f Φ) := rfl

@[simp, grind =] lemma hasSemiAlgDescOrder_iff [Fintype V] [LinearOrder V]
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    {H : UniformHypergraph r V} :
    H.HasSemiAlgDescOrder f Φ ↔ ∃ P : V → Fin d → ℝ, H = semiAlgHypergraph P f Φ := Iff.rfl

/-- Fixed **semi-algebraic description** `(f, Φ)` up to vertex enumeration on `W`. -/
def HasSemiAlgDesc [Fintype W] (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (H : UniformHypergraph r W) : Prop :=
  ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).HasSemiAlgDescOrder f Φ

lemma hasSemiAlgDesc_def [Fintype W] (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (H : UniformHypergraph r W) : H.HasSemiAlgDesc f Φ =
    (∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).HasSemiAlgDescOrder f Φ) := rfl

@[simp, grind =] lemma hasSemiAlgDesc_iff [Fintype W] {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {H : UniformHypergraph r W} : H.HasSemiAlgDesc f Φ ↔
    ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).HasSemiAlgDescOrder f Φ := Iff.rfl

theorem HasSemiAlgDescOrder.of_strictMono {U : Type*} [Fintype U] [LinearOrder U]
    [Fintype V] [LinearOrder V] {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {ι : U → V} (hι : StrictMono ι)
    (hmem : ∀ e : Finset U, #e = r → (e ∈ F.edges ↔ e.map ⟨ι, hι.injective⟩ ∈ H.edges))
    (hH : H.HasSemiAlgDescOrder f Φ) : F.HasSemiAlgDescOrder f Φ := by
  rcases hH with ⟨P, rfl⟩; refine ⟨P ∘ ι, ?_⟩; ext e; by_cases her : #e = r
  · rw [hmem e her, mem_semiAlgHypergraph_edges_of_strictMono hι]
  · exact ⟨fun h ↦ absurd (F.edge_card e h) her,
      fun h ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp h).1 her⟩

theorem HasSemiAlgDesc.induceSubtype [Fintype W] {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {H : UniformHypergraph r W} (q : W → Prop) [DecidablePred q]
    (hH : H.HasSemiAlgDesc f Φ) : (H.subtypeInduce q).HasSemiAlgDesc f Φ := by
  rcases hH with ⟨σ, hσ⟩; rcases exists_fin_strictMono_of_subtype q σ with ⟨σ', ι, hι, hcomm⟩
  exact ⟨σ', HasSemiAlgDescOrder.of_strictMono hι (fun e _ ↦ by
    rw [mem_mapEquiv_edges_iff, mem_induceSubtype_edges_iff, mem_mapEquiv_edges_iff,
      map_subtype_edge_eq hι hcomm]) hσ⟩

theorem Iso.hasSemiAlgDesc_iff {U : Type*} [Fintype U] [Fintype V]
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (ψ : F.Iso H) :
    F.HasSemiAlgDesc f Φ ↔ H.HasSemiAlgDesc f Φ := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · rcases exists_fin_pushforward_of_iso ψ σ with ⟨τ, hcard, heq⟩
    exact ⟨τ, heq ▸ HasSemiAlgDescOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun _ _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hσ⟩
  · rcases exists_fin_pushforward_of_iso ψ.symm τ with ⟨σ, hcard, heq⟩
    exact ⟨σ, heq ▸ HasSemiAlgDescOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun _ _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hτ⟩

theorem HasSemiAlgDesc.isSemiAlg [Fintype W] {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {H : UniformHypergraph r W}
    (hdeg : ∀ j, (f j).totalDegree ≤ D) (h : H.HasSemiAlgDesc f Φ) : H.IsSemiAlg d D m :=
  let ⟨σ, P, hP⟩ := h; ⟨σ, P, f, Φ, hdeg, hP⟩

/-- Fixed-description **semi-algebraic Ramsey predicate** on `Fin N`. -/
def IsSemiAlgDescRamsey (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (s n N : ℕ) : Prop :=
  ∀ H : UniformHypergraph r (Fin N), H.HasSemiAlgDesc f Φ → s ≤ H.cliqueNum ∨ n ≤ H.indepNum

lemma isSemiAlgDescRamsey_def (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (s n N : ℕ) : IsSemiAlgDescRamsey f Φ s n N =
    (∀ H : UniformHypergraph r (Fin N), H.HasSemiAlgDesc f Φ → s ≤ H.cliqueNum ∨ n ≤ H.indepNum) :=
  rfl

@[simp, grind =] lemma isSemiAlgDescRamsey_iff {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} : IsSemiAlgDescRamsey f Φ s n N ↔
    ∀ H : UniformHypergraph r (Fin N), H.HasSemiAlgDesc f Φ → s ≤ H.cliqueNum ∨ n ≤ H.indepNum :=
  Iff.rfl

/-- The **fixed-description semi-algebraic Ramsey number** `R_r^{f, Φ}(s, n)`. -/
noncomputable def semiAlgDescRamsey (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (s n : ℕ) : ℕ :=
  sInf {N : ℕ | IsSemiAlgDescRamsey f Φ s n N}

lemma semiAlgDescRamsey_def (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (s n : ℕ) :
    semiAlgDescRamsey f Φ s n = sInf {N : ℕ | IsSemiAlgDescRamsey f Φ s n N} := rfl

theorem IsSemiAlgDescRamsey.of_le {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} (hNN' : N ≤ N') (h : IsSemiAlgDescRamsey f Φ s n N) :
    IsSemiAlgDescRamsey f Φ s n N' := fun H hH ↦
  (h (restrictFin hNN' H)
    (((H.subtypeInduce _).isoMapEquiv _).symm.hasSemiAlgDesc_iff.mpr (hH.induceSubtype _))).imp
    (·.trans (restrictFin_bounds hNN' H).1) (·.trans (restrictFin_bounds hNN' H).2)

theorem isSemiAlgDescRamsey_semiAlgDescRamsey (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) (s n : ℕ) :
    IsSemiAlgDescRamsey f Φ s n (semiAlgDescRamsey f Φ s n) :=
  let ⟨N, hN⟩ := exists_isSemiAlgRamsey r d (univ.sup fun j ↦ (f j).totalDegree) m s n
  Nat.sInf_mem (s := {N : ℕ | IsSemiAlgDescRamsey f Φ s n N})
    ⟨N, fun H hH ↦ hN H (hH.isSemiAlg fun j ↦
      Finset.le_sup (f := fun i ↦ (f i).totalDegree) (mem_univ j))⟩

@[simp, grind =] theorem semiAlgDescRamsey_le_iff {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} :
    semiAlgDescRamsey f Φ s n ≤ N ↔ IsSemiAlgDescRamsey f Φ s n N :=
  ⟨fun h ↦ (isSemiAlgDescRamsey_semiAlgDescRamsey f Φ s n).of_le h, fun h ↦ Nat.sInf_le h⟩

theorem lt_semiAlgDescRamsey_iff {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} : N < semiAlgDescRamsey f Φ s n ↔
    ∃ H : UniformHypergraph r (Fin N), H.HasSemiAlgDesc f Φ ∧ H.cliqueNum < s ∧ H.indepNum < n := by
  rw [← not_le, semiAlgDescRamsey_le_iff, isSemiAlgDescRamsey_iff]; push Not; rfl

theorem semiAlgDescRamsey_le_semiAlgRamsey {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} (hdeg : ∀ j, (f j).totalDegree ≤ D) (s n : ℕ) :
    semiAlgDescRamsey f Φ s n ≤ semiAlgRamsey r d D m s n :=
  semiAlgDescRamsey_le_iff.mpr fun H hH ↦
    isSemiAlgRamsey_semiAlgRamsey r d D m s n H (hH.isSemiAlg hdeg)

end RamseyAndDescriptions

section PerturbationAndOrderIndep

variable {r d D m k N : ℕ} {V : Type*}

/-- A general-arity witness `(P, f)` is **robust** if every `f j` is nonzero on `V^r`. -/
def IsRobustSemiAlgWitnessAt (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) : Prop :=
  ∀ (j : Fin m) (v : Fin r → V), semiAlgEval P (f j) v ≠ 0

lemma isRobustSemiAlgWitnessAt_def (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) :
    IsRobustSemiAlgWitnessAt P f = (∀ (j : Fin m) (v : Fin r → V), semiAlgEval P (f j) v ≠ 0) := rfl

@[simp, grind =] lemma isRobustSemiAlgWitnessAt_iff {P : V → Fin d → ℝ}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} :
    IsRobustSemiAlgWitnessAt P f ↔ ∀ (j : Fin m) (v : Fin r → V), semiAlgEval P (f j) v ≠ 0 :=
  Iff.rfl

/-- Order-fixed **robustly semi-algebraic** `r`-uniform hypergraph of complexity `(d, D, m)`. -/
def IsRobustSemiAlgOrderAt [Fintype V] [LinearOrder V] (d D m : ℕ)
    (H : UniformHypergraph r V) : Prop :=
  ∃ (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool),
    (∀ j, (f j).totalDegree ≤ D) ∧ IsRobustSemiAlgWitnessAt P f ∧ H = semiAlgHypergraph P f Φ

lemma isRobustSemiAlgOrderAt_def [Fintype V] [LinearOrder V] (d D m : ℕ)
    (H : UniformHypergraph r V) : H.IsRobustSemiAlgOrderAt d D m = (∃ (P : V → Fin d → ℝ)
      (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool),
      (∀ j, (f j).totalDegree ≤ D) ∧ IsRobustSemiAlgWitnessAt P f ∧
        H = semiAlgHypergraph P f Φ) := rfl

theorem IsRobustSemiAlgOrderAt.isSemiAlgOrder [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} (h : H.IsRobustSemiAlgOrderAt d D m) : H.IsSemiAlgOrder d D m :=
  let ⟨P, f, Φ, hdeg, _, hEq⟩ := h; ⟨P, f, Φ, hdeg, hEq⟩

lemma totalDegree_sub_le {σ : Type*} (a b : MvPolynomial σ ℝ) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    rw [show (-b : MvPolynomial σ ℝ) = (-1 : ℝ) • b by simp]
    exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) b
  rw [sub_eq_add_neg]; exact (MvPolynomial.totalDegree_add a (-b)).trans (max_le_max_left _ hneg)

private lemma exists_pos_lt_finset {S : Finset ℝ} (hpos : ∀ x ∈ S, 0 < x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ S, μ < x := by
  by_cases hne : S.Nonempty
  · exact ⟨S.min' hne / 2, half_pos (hpos _ (S.min'_mem hne)), fun x hx ↦ by
      linarith [S.min'_le x hx, hpos _ (S.min'_mem hne)]⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

private lemma sign_from_eps_shift {t ε : ℝ} (hε : 0 < ε) (hsep : t ≠ 0 → ε < |t|) :
    (if SignType.sign (t + ε) = 1 ∧ SignType.sign (t - ε) = 1 then (1 : SignType)
      else if SignType.sign (t + ε) = -1 ∧ SignType.sign (t - ε) = -1 then -1 else 0) =
      SignType.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hlt : ε < -t := by simpa [abs_of_neg ht] using hsep ht.ne
    simp [_root_.sign_neg ht, _root_.sign_neg (by linarith : t + ε < 0),
      _root_.sign_neg (by linarith : t - ε < 0)]
  · simp [_root_.sign_pos hε, _root_.sign_neg (neg_lt_zero.mpr hε)]
  · have hlt : ε < t := by simpa [abs_of_pos ht] using hsep ht.ne'
    simp [_root_.sign_pos ht, _root_.sign_pos (by linarith : 0 < t + ε),
      _root_.sign_pos (by linarith : 0 < t - ε)]

/-- **General-arity epsilon perturbation**: `IsSemiAlgOrder d D m` implies
`IsRobustSemiAlgOrderAt d D (2 * m)`. -/
theorem IsSemiAlgOrder.isRobustSemiAlgOrderAt [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} (h : H.IsSemiAlgOrder d D m) :
    H.IsRobustSemiAlgOrderAt d D (2 * m) := by
  classical
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨P, Fin.elim0, fun _ ↦ Φ Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_⟩
    ext e; by_cases he : #e = r
    · rw [mem_semiAlgHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he,
        show semiAlgSignVec P f (e.orderEmbOfFin he) = Fin.elim0 from funext fun j ↦ Fin.elim0 j]
    · simp [he]
  · obtain ⟨ε, hε_pos, hε_vals⟩ := exists_pos_lt_finset
      (S := ((univ : Finset (Fin m × (Fin r → V))).image
        (fun x ↦ |semiAlgEval P (f x.1) x.2|)).filter (· ≠ 0)) fun x hx ↦ by
        rcases mem_filter.mp hx with ⟨himg, hne⟩; rcases mem_image.mp himg with ⟨_, _, rfl⟩
        exact lt_of_le_of_ne (abs_nonneg _) hne.symm
    have hε_lt : ∀ (j : Fin m) (v : Fin r → V),
        semiAlgEval P (f j) v ≠ 0 → ε < |semiAlgEval P (f j) v| := fun j v hnz ↦
      hε_vals _ (mem_filter.mpr ⟨mem_image.mpr ⟨(j, v), mem_univ _, rfl⟩, abs_ne_zero.mpr hnz⟩)
    let g : Fin (2 * m) → MvPolynomial (Fin r × Fin d) ℝ := fun ℓ ↦
      if ℓ.1 % 2 = 0 then f ⟨ℓ.1 / 2, by omega⟩ + MvPolynomial.C ε
      else f ⟨ℓ.1 / 2, by omega⟩ - MvPolynomial.C ε
    let Φ' : (Fin (2 * m) → SignType) → Bool := fun s ↦ Φ (fun j ↦
      if s ⟨2 * j.1, by omega⟩ = 1 ∧ s ⟨2 * j.1 + 1, by omega⟩ = 1 then 1
      else if s ⟨2 * j.1, by omega⟩ = -1 ∧ s ⟨2 * j.1 + 1, by omega⟩ = -1 then -1 else 0)
    refine ⟨P, g, Φ', fun ℓ ↦ ?_, fun ℓ v ↦ ?_, ?_⟩
    · dsimp only [g]; split_ifs
      · exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_C, hdeg])
      · exact (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_C, hdeg])
    · dsimp only [g]; split_ifs <;> intro h0
      · simp only [semiAlgEval_add, semiAlgEval_C] at h0
        have := hε_lt ⟨ℓ.1 / 2, by omega⟩ v (by linarith); rw [abs_of_neg (by linarith)] at this
        linarith
      · simp only [semiAlgEval_sub, semiAlgEval_C] at h0
        have := hε_lt ⟨ℓ.1 / 2, by omega⟩ v (by linarith); rw [abs_of_pos (by linarith)] at this
        linarith
    · ext e; by_cases he : #e = r
      · rw [mem_semiAlgHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
        refine iff_of_eq (congrArg (fun x ↦ Φ x = true) (funext fun j ↦ ?_).symm)
        have hg0 : g ⟨2 * j.1, by omega⟩ = f j + MvPolynomial.C ε := by
          simp only [g, show (2 * j.1) % 2 = 0 by omega, ↓reduceIte]
          exact congrArg (fun p ↦ f p + MvPolynomial.C ε)
            (Fin.ext (Nat.mul_div_cancel_left j.1 (by decide)))
        have hg1 : g ⟨2 * j.1 + 1, by omega⟩ = f j - MvPolynomial.C ε := by
          simp only [g, show ¬ ((2 * j.1 + 1) % 2 = 0) by omega, ↓reduceIte]
          exact congrArg (fun p ↦ f p - MvPolynomial.C ε) (Fin.ext (by dsimp only; omega))
        simp only [semiAlgSignVec_apply, hg0, hg1, semiAlgEval_add, semiAlgEval_sub, semiAlgEval_C]
        exact sign_from_eps_shift hε_pos (hε_lt j (e.orderEmbOfFin he))
      · simp [he]

/-- **Order-independence for `2`-uniform semi-algebraic hypergraphs**: `H.IsSemiAlg d D m` on
`Fin N` implies `H.IsSemiAlgOrder (d + 1) (max D 1) (2 * m + 1)` in the standard order. -/
theorem IsSemiAlg.isSemiAlgOrder_two {H : UniformHypergraph 2 (Fin N)}
    (h : H.IsSemiAlg d D m) : H.IsSemiAlgOrder (d + 1) (max D 1) (2 * m + 1) := by
  rcases h with ⟨σ, P, f, Φ, hdeg, hEq⟩
  let P' : Fin N → Fin (d + 1) → ℝ := fun u c ↦
    if hc : c.1 < d then P (σ u) ⟨c.1, hc⟩ else ((σ u).1 : ℝ)
  let ιFwd : Fin 2 × Fin d → Fin 2 × Fin (d + 1) := fun p ↦ (p.1, Fin.castSucc p.2)
  let ιRev : Fin 2 × Fin d → Fin 2 × Fin (d + 1) := fun p ↦ (Fin.rev p.1, Fin.castSucc p.2)
  let g : Fin (2 * m + 1) → MvPolynomial (Fin 2 × Fin (d + 1)) ℝ := fun ℓ ↦
    if h1 : ℓ.1 < m then MvPolynomial.rename ιFwd (f ⟨ℓ.1, h1⟩)
    else if h2 : ℓ.1 < 2 * m then MvPolynomial.rename ιRev (f ⟨ℓ.1 - m, by omega⟩)
    else MvPolynomial.X (1, Fin.last d) - MvPolynomial.X (0, Fin.last d)
  let Φ' : (Fin (2 * m + 1) → SignType) → Bool := fun s ↦
    if s ⟨2 * m, by omega⟩ = 1 then Φ (fun j ↦ s ⟨j.1, by omega⟩)
    else Φ (fun j ↦ s ⟨m + j.1, by omega⟩)
  refine ⟨P', g, Φ', fun ℓ ↦ ?_, ?_⟩
  · dsimp only [g]; split_ifs with h1 h2
    · exact (MvPolynomial.totalDegree_rename_le ιFwd _).trans ((hdeg _).trans (le_max_left D 1))
    · exact (MvPolynomial.totalDegree_rename_le ιRev _).trans ((hdeg _).trans (le_max_left D 1))
    · exact (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · ext e; by_cases he : #e = 2
    · have he_map : e ∈ H.edges ↔ e.map σ.toEmbedding ∈ (H.mapEquiv σ).edges := by
        rw [mem_mapEquiv_edges_iff]; refine iff_of_eq (congrArg (· ∈ H.edges) ?_); ext x; simp
      rw [he_map, hEq, mem_semiAlgHypergraph_edges_of_card (by simpa using he : #(e.map _) = 2),
        mem_semiAlgHypergraph_edges_of_card he]
      let emb := e.orderEmbOfFin he; let u := emb 0; let v := emb 1
      have huv : u < v := emb.strictMono (by decide : (0 : Fin 2) < 1)
      have he_map_eq : e.map σ.toEmbedding = {σ u, σ v} := by
        have he_eq : e = {u, v} := by
          ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · have hx' : x ∈ Set.range emb := by rw [range_orderEmbOfFin e he]; exact hx
            obtain ⟨i, rfl⟩ := hx'; fin_cases i <;> simp [u, v]
          · rcases mem_insert.mp hx with rfl | hx
            · exact orderEmbOfFin_mem e he 0
            · rw [mem_singleton.mp hx]; exact orderEmbOfFin_mem e he 1
        rw [he_eq]; simp
      have hg_last : semiAlgEval P' (g ⟨2 * m, by omega⟩) emb = ((σ v).1 : ℝ) - ((σ u).1 : ℝ) := by
        have hgl : g ⟨2 * m, by omega⟩ =
            MvPolynomial.X (1, Fin.last d) - MvPolynomial.X (0, Fin.last d) := by
          simp only [g, show ¬ (2 * m < m) by omega, show ¬ (2 * m < 2 * m) by omega, ↓reduceDIte]
        rw [hgl, semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X]; simp [P', u, v]
      have heval_fwd : ∀ j : Fin m,
          semiAlgEval P' (g ⟨j.1, by omega⟩) emb = semiAlgEval P (f j) ![σ u, σ v] := fun j ↦ by
        rw [show g ⟨j.1, by omega⟩ = MvPolynomial.rename ιFwd (f j) by simp [g, j.2],
          semiAlgEval_def, semiAlgEval_def, MvPolynomial.eval_rename]
        exact congrArg (fun x ↦ MvPolynomial.eval x (f j))
          (funext fun ⟨a, c⟩ ↦ by fin_cases a <;> simp [ιFwd, P', c.2, u, v])
      have heval_rev : ∀ j : Fin m,
          semiAlgEval P' (g ⟨m + j.1, by omega⟩) emb = semiAlgEval P (f j) ![σ v, σ u] := fun j ↦ by
        have hgj : g ⟨m + j.1, by omega⟩ = MvPolynomial.rename ιRev (f j) := by
          simp only [g, show ¬ (m + j.1 < m) by omega, show m + j.1 < 2 * m by omega, ↓reduceDIte]
          exact congrArg (fun idx ↦ MvPolynomial.rename ιRev (f idx))
            (Fin.ext (Nat.add_sub_cancel_left m j.1))
        rw [hgj, semiAlgEval_def, semiAlgEval_def, MvPolynomial.eval_rename]
        exact congrArg (fun x ↦ MvPolynomial.eval x (f j))
          (funext fun ⟨a, c⟩ ↦ by fin_cases a <;> simp [ιRev, P', c.2, u, v])
      have hord_pair : ∀ {a b : Fin (Fintype.card (Fin N))}, a < b →
          e.map σ.toEmbedding = {a, b} →
          ((e.map σ.toEmbedding).orderEmbOfFin (by simpa using he) : Fin 2 → _) = ![a, b] :=
        fun hab hmeq ↦ (orderEmbOfFin_unique (by simpa using he)
          (fun i ↦ by rw [hmeq]; fin_cases i <;> simp)
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)).symm
      rcases lt_or_gt_of_ne (fun h ↦ huv.ne (σ.injective h)) with hlt | hgt
      · have hsgn : semiAlgSignVec P' g emb ⟨2 * m, by omega⟩ = 1 := by
          rw [semiAlgSignVec_apply, hg_last, _root_.sign_pos]
          exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
        dsimp only [Φ']; rw [ite_eq_left hsgn, hord_pair hlt he_map_eq]
        refine iff_of_eq (congrArg (fun x ↦ Φ x = true) (funext fun j ↦ ?_).symm)
        change SignType.sign (semiAlgEval P' (g ⟨j.1, by omega⟩) emb) = _; rw [heval_fwd j]; rfl
      · have hsgn : semiAlgSignVec P' g emb ⟨2 * m, by omega⟩ = -1 := by
          rw [semiAlgSignVec_apply, hg_last, _root_.sign_neg]
          exact sub_neg.mpr (Nat.cast_lt.mpr hgt)
        dsimp only [Φ']
        rw [ite_eq_right (by rw [hsgn]; decide), hord_pair hgt (he_map_eq.trans (pair_comm _ _))]
        refine iff_of_eq (congrArg (fun x ↦ Φ x = true) (funext fun j ↦ ?_).symm)
        change SignType.sign (semiAlgEval P' (g ⟨m + j.1, by omega⟩) emb) = _
        rw [heval_rev j]; rfl
    · exact ⟨fun hm ↦ absurd (H.edge_card e hm) he,
        fun hm ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp hm).1 he⟩

private lemma strictMono_comp_perm_unique {r : ℕ} {α : Type*} [LinearOrder α]
    {u : Fin r → α} (hu : Function.Injective u) {π₁ π₂ : Equiv.Perm (Fin r)}
    (h1 : StrictMono (fun a ↦ u (π₁ a))) (h2 : StrictMono (fun a ↦ u (π₂ a))) : π₁ = π₂ := by
  have himg1 : (univ.image fun a ↦ u (π₁ a)) = univ.image u := by
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨π₁ a, ha⟩, fun ⟨i, hi⟩ ↦ ⟨π₁.symm i, by simpa using hi⟩⟩
  have himg2 : (univ.image fun a ↦ u (π₂ a)) = univ.image u := by
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨π₂ a, ha⟩, fun ⟨i, hi⟩ ↦ ⟨π₂.symm i, by simpa using hi⟩⟩
  have hcard : #(univ.image u) = r := by rw [card_image_of_injective univ hu, card_fin]
  have he1 : ((univ.image u).orderEmbOfFin hcard : Fin r → α) = fun a ↦ u (π₁ a) :=
    (orderEmbOfFin_unique hcard (fun a ↦ himg1 ▸ mem_image_of_mem _ (mem_univ a)) h1).symm
  have he2 : ((univ.image u).orderEmbOfFin hcard : Fin r → α) = fun a ↦ u (π₂ a) :=
    (orderEmbOfFin_unique hcard (fun a ↦ himg2 ▸ mem_image_of_mem _ (mem_univ a)) h2).symm
  exact Equiv.ext fun a ↦ hu (congrFun (he1.symm.trans he2) a)

/-- **General-arity order-independence**: every `r`-uniform hypergraph on `Fin N` satisfying
`H.IsSemiAlg d D m` satisfies `H.IsSemiAlgOrder (d + 1) (max D 1) (r! * m + r * r)` in the
standard linear order on `Fin N`. -/
theorem IsSemiAlg.isSemiAlgOrder {r d D m N : ℕ} {H : UniformHypergraph r (Fin N)}
    (h : H.IsSemiAlg d D m) :
    H.IsSemiAlgOrder (d + 1) (max D 1) (Nat.factorial r * m + r * r) := by
  classical
  rcases h with ⟨σ, P, f, Φ, hdeg, hEq⟩
  let ιPerm := Equiv.Perm (Fin r) × Fin m ⊕ Fin r × Fin r
  have hcardι : Fintype.card ιPerm = Nat.factorial r * m + r * r := by
    simp [ιPerm, Fintype.card_perm]
  let κ : Fin (Nat.factorial r * m + r * r) ≃ ιPerm :=
    (finCongr hcardι.symm).trans (Fintype.equivFin ιPerm).symm
  let P' : Fin N → Fin (d + 1) → ℝ := fun u c ↦
    if hc : c.1 < d then P (σ u) ⟨c.1, hc⟩ else ((σ u).1 : ℝ)
  let g : Fin (Nat.factorial r * m + r * r) → MvPolynomial (Fin r × Fin (d + 1)) ℝ := fun ℓ ↦
    match κ ℓ with
    | Sum.inl (π, j) => MvPolynomial.rename (fun p : Fin r × Fin d ↦ (π p.1, Fin.castSucc p.2))
        (f j)
    | Sum.inr (a, b) => MvPolynomial.X (b, Fin.last d) - MvPolynomial.X (a, Fin.last d)
  let Φ' : (Fin (Nat.factorial r * m + r * r) → SignType) → Bool := fun s ↦
    if hπ : ∃ π : Equiv.Perm (Fin r), ∀ a b : Fin r, a < b →
        s (κ.symm (Sum.inr (π a, π b))) = 1 then
      Φ (fun j ↦ s (κ.symm (Sum.inl (Classical.choose hπ, j))))
    else false
  refine ⟨P', g, Φ', fun ℓ ↦ ?_, ?_⟩
  · dsimp only [g]; cases hκ : κ ℓ with
    | inl x =>
      exact (MvPolynomial.totalDegree_rename_le _ _).trans ((hdeg x.2).trans (le_max_left D 1))
    | inr p =>
      exact (totalDegree_sub_le _ _).trans
        (by simp [MvPolynomial.totalDegree_X, le_max_right D 1])
  · ext e; by_cases he : #e = r
    · have he_map : e ∈ H.edges ↔ e.map σ.toEmbedding ∈ (H.mapEquiv σ).edges := by
        rw [mem_mapEquiv_edges_iff]; refine iff_of_eq (congrArg (· ∈ H.edges) ?_); ext x; simp
      have he' : #(e.map σ.toEmbedding) = r := by simpa using he
      rw [he_map, hEq, mem_semiAlgHypergraph_edges_of_card he',
        mem_semiAlgHypergraph_edges_of_card he]
      let emb := e.orderEmbOfFin he
      let S := e.map σ.toEmbedding
      let emb' := S.orderEmbOfFin he'
      have he1 : Function.Bijective (fun i : Fin r ↦ (⟨σ (emb i),
          mem_map.mpr ⟨emb i, orderEmbOfFin_mem e he i, rfl⟩⟩ : {y // y ∈ S})) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ hxy ↦ emb.injective (σ.injective (congrArg Subtype.val hxy)),
           by rw [Fintype.card_coe, Fintype.card_fin]; exact he'.symm⟩
      have he2 : Function.Bijective (fun a : Fin r ↦ (⟨emb' a,
          orderEmbOfFin_mem S he' a⟩ : {y // y ∈ S})) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ hxy ↦ emb'.injective (congrArg Subtype.val hxy),
           by rw [Fintype.card_coe, Fintype.card_fin]; exact he'.symm⟩
      let π : Equiv.Perm (Fin r) :=
        (Equiv.ofBijective _ he2).trans (Equiv.ofBijective _ he1).symm
      have hπ_eq : ∀ a : Fin r, σ (emb (π a)) = emb' a := fun a ↦
        congrArg Subtype.val ((Equiv.ofBijective _ he1).apply_symm_apply
          ((Equiv.ofBijective _ he2) a))
      have hcmp : ∀ a b : Fin r, semiAlgSignVec P' g emb (κ.symm (Sum.inr (a, b))) = 1 ↔
          σ (emb a) < σ (emb b) := fun a b ↦ by
        have hg : g (κ.symm (Sum.inr (a, b))) =
            MvPolynomial.X (b, Fin.last d) - MvPolynomial.X (a, Fin.last d) := by
          simp [g]
        rw [semiAlgSignVec_apply, hg, semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X,
          _root_.sign_eq_one_iff]
        simp only [P', Fin.val_last, lt_self_iff_false, ↓reduceDIte, sub_pos, Nat.cast_lt]
        rfl
      have hπ_sat : ∀ a b : Fin r, a < b →
          semiAlgSignVec P' g emb (κ.symm (Sum.inr (π a, π b))) = 1 := fun a b hab ↦
        (hcmp _ _).mpr (by rw [hπ_eq a, hπ_eq b]; exact emb'.strictMono hab)
      have hex : ∃ π₀ : Equiv.Perm (Fin r), ∀ a b : Fin r, a < b →
          semiAlgSignVec P' g emb (κ.symm (Sum.inr (π₀ a, π₀ b))) = 1 := ⟨π, hπ_sat⟩
      have hu : Function.Injective (fun i : Fin r ↦ σ (emb i)) := fun _ _ h ↦
        emb.injective (σ.injective h)
      have hu_inj : StrictMono (fun a : Fin r ↦ σ (emb (π a))) := fun a b hab ↦ by
        dsimp only; rw [hπ_eq a, hπ_eq b]; exact emb'.strictMono hab
      have hπ_uniq : Classical.choose hex = π :=
        strictMono_comp_perm_unique hu
          (fun a b hab ↦ (hcmp _ _).mp (Classical.choose_spec hex a b hab)) hu_inj
      have heval_inl : ∀ j : Fin m,
          semiAlgEval P' (g (κ.symm (Sum.inl (π, j)))) emb = semiAlgEval P (f j) emb' := fun j ↦ by
        have hg : g (κ.symm (Sum.inl (π, j))) = MvPolynomial.rename
            (fun p : Fin r × Fin d ↦ (π p.1, Fin.castSucc p.2)) (f j) := by simp [g]
        rw [hg, semiAlgEval_def, semiAlgEval_def, MvPolynomial.eval_rename]
        exact congrArg (fun x ↦ MvPolynomial.eval x (f j))
          (funext fun ⟨a, c⟩ ↦ by simp [P', c.2, hπ_eq a])
      dsimp only [Φ']; rw [dite_eq_left hex, hπ_uniq]
      refine iff_of_eq (congrArg (fun x ↦ Φ x = true) (funext fun j ↦ ?_).symm)
      rw [semiAlgSignVec_apply, semiAlgSignVec_apply, heval_inl j]
    · exact ⟨fun hm ↦ absurd (H.edge_card e hm) he,
        fun hm ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp hm).1 he⟩

end PerturbationAndOrderIndep

section StepDown

variable {r d D m p M N : ℕ}

private noncomputable def evalLastPoly {r d : ℕ} (q : Fin d → ℝ) :
    MvPolynomial (Fin (r + 1) × Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin r × Fin d) ℝ :=
  MvPolynomial.aeval fun p : Fin (r + 1) × Fin d ↦
    if h : p.1.1 < r then MvPolynomial.X (⟨p.1.1, h⟩, p.2) else MvPolynomial.C (q p.2)

private lemma totalDegree_evalLastPoly_le {r d : ℕ} (q : Fin d → ℝ)
    (f : MvPolynomial (Fin (r + 1) × Fin d) ℝ) :
    (evalLastPoly q f).totalDegree ≤ f.totalDegree := by
  have haeval_eq : evalLastPoly q f = ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) *
      ∏ p : Fin (r + 1) × Fin d, (if h : p.1.1 < r then MvPolynomial.X (⟨p.1.1, h⟩, p.2)
        else MvPolynomial.C (q p.2)) ^ e p := by
    rw [evalLastPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ ↦ ?_; simp only [MvPolynomial.algebraMap_eq]
  rw [haeval_eq]; refine MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact ((Finset.sum_le_sum fun p _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
    (by split_ifs <;> simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])).trans_eq
    (Finsupp.sum_fintype e (fun _ n ↦ n) (fun _ ↦ rfl)).symm).trans (MvPolynomial.le_totalDegree he)

private lemma eval_evalLastPoly {r d : ℕ} (q : Fin d → ℝ)
    (f : MvPolynomial (Fin (r + 1) × Fin d) ℝ) (y : Fin r → Fin d → ℝ) :
    MvPolynomial.eval (fun p : Fin r × Fin d ↦ y p.1 p.2) (evalLastPoly q f) =
      MvPolynomial.eval
        (fun p : Fin (r + 1) × Fin d ↦ if h : p.1.1 < r then y ⟨p.1.1, h⟩ p.2 else q p.2) f := by
  change (MvPolynomial.aeval (R := ℝ) (fun p : Fin r × Fin d ↦ y p.1 p.2)) (evalLastPoly q f) =
    (MvPolynomial.aeval (R := ℝ)
      (fun p : Fin (r + 1) × Fin d ↦ if h : p.1.1 < r then y ⟨p.1.1, h⟩ p.2 else q p.2)) f
  have hcomp : (MvPolynomial.aeval (R := ℝ) (fun p : Fin r × Fin d ↦ y p.1 p.2)).comp
      (evalLastPoly q) = MvPolynomial.aeval (R := ℝ)
        (fun p : Fin (r + 1) × Fin d ↦ if h : p.1.1 < r then y ⟨p.1.1, h⟩ p.2 else q p.2) := by
    ext ⟨a, c⟩
    simp only [AlgHom.comp_apply, evalLastPoly, MvPolynomial.aeval_X]; split_ifs <;> simp
  exact congrArg (fun φ ↦ φ f) hcomp

private def prefixEmb {M N : ℕ} (hM : 1 ≤ M) (ι : Fin M ↪o Fin N) : Fin (M - 1) ↪ Fin N :=
  ⟨fun i ↦ ι ⟨i.1, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val (ι.injective h); simpa using this)⟩

private noncomputable def vertexLinkLast {r M N : ℕ} (hM : 1 ≤ M) (ι : Fin M ↪o Fin N)
    (H : UniformHypergraph (r + 1) (Fin N)) : UniformHypergraph r (Fin (M - 1)) := by
  classical
  exact { edges := (univ.powersetCard r).filter fun e ↦
            insert (ι ⟨M - 1, by omega⟩) (e.map (prefixEmb hM ι)) ∈ H.edges
          edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }

private lemma mem_vertexLinkLast_edges_iff {r M N : ℕ} (hM : 1 ≤ M) (ι : Fin M ↪o Fin N)
    (H : UniformHypergraph (r + 1) (Fin N)) (e : Finset (Fin (M - 1))) :
    e ∈ (vertexLinkLast hM ι H).edges ↔
      #e = r ∧ insert (ι ⟨M - 1, by omega⟩) (e.map (prefixEmb hM ι)) ∈ H.edges := by
  classical
  simp [vertexLinkLast, mem_filter, mem_powersetCard]

private lemma isSemiAlgOrder_vertexLinkLast {r d D m M N : ℕ} (hM : 1 ≤ M) (ι : Fin M ↪o Fin N)
    {H : UniformHypergraph (r + 1) (Fin N)} (hH : H.IsSemiAlgOrder d D m) :
    (vertexLinkLast hM ι H).IsSemiAlgOrder d D m := by
  rcases hH with ⟨P, f, Φ, hdeg, rfl⟩
  let vLast : Fin N := ι ⟨M - 1, by omega⟩
  let P' : Fin (M - 1) → Fin d → ℝ := fun i ↦ P (prefixEmb hM ι i)
  let g : Fin m → MvPolynomial (Fin r × Fin d) ℝ := fun j ↦ evalLastPoly (P vLast) (f j)
  refine ⟨P', g, Φ, fun j ↦ (totalDegree_evalLastPoly_le _ _).trans (hdeg j), ?_⟩
  ext e; rw [mem_vertexLinkLast_edges_iff]
  by_cases he : #e = r
  · have hv_notMem : vLast ∉ e.map (prefixEmb hM ι) := fun hm ↦ by
      rcases mem_map.mp hm with ⟨i, -, hi⟩
      have := congrArg Fin.val (ι.injective hi); dsimp at this; omega
    have hcard : #(insert vLast (e.map (prefixEmb hM ι))) = r + 1 := by
      rw [card_insert_of_notMem hv_notMem, card_map, he]
    rw [mem_semiAlgHypergraph_edges_of_card hcard, mem_semiAlgHypergraph_edges_of_card he]
    simp only [he, true_and]
    have hord : ((insert vLast (e.map (prefixEmb hM ι))).orderEmbOfFin hcard :
        Fin (r + 1) → Fin N) =
        fun a ↦ if ha : a.1 < r then prefixEmb hM ι (e.orderEmbOfFin he ⟨a.1, ha⟩) else vLast :=
      (orderEmbOfFin_unique hcard (fun a ↦ by
        split_ifs with ha
        · exact mem_insert_of_mem (mem_map.mpr ⟨_, orderEmbOfFin_mem e he _, rfl⟩)
        · exact mem_insert_self _ _)
        (fun a b hab ↦ by
          split_ifs with ha hb hb
          · exact ι.strictMono (Fin.mk_lt_mk.mpr ((e.orderEmbOfFin he).strictMono hab))
          · have hlt := (e.orderEmbOfFin he ⟨a.1, ha⟩).2
            exact ι.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · omega
          · omega)).symm
    have hvec : semiAlgSignVec P f ((insert vLast (e.map (prefixEmb hM ι))).orderEmbOfFin hcard) =
        semiAlgSignVec P' g (e.orderEmbOfFin he) := funext fun j ↦ by
      rw [semiAlgSignVec_apply, semiAlgSignVec_apply, hord]; congr 1
      dsimp only [g, P', semiAlgEval_def]
      rw [eval_evalLastPoly (P vLast) (f j) (fun a ↦ P (prefixEmb hM ι (e.orderEmbOfFin he a)))]
      exact congrArg (fun x ↦ MvPolynomial.eval x (f j)) (funext fun ⟨_, _⟩ ↦ by split_ifs <;> rfl)
    rw [hvec]
  · simp [he]

private lemma prod_two_pow_choose_le (hr : 1 ≤ r) (p M : ℕ) :
    ∏ k ∈ Finset.range (M - 1), 2 ^ (p * k.choose (r - 1)) ≤ 2 ^ (p * M ^ r) := by
  rw [Finset.prod_pow_eq_pow_sum]; refine Nat.pow_le_pow_right (by omega) ?_
  rw [← Finset.mul_sum]; refine Nat.mul_le_mul_left p ?_
  calc ∑ k ∈ Finset.range (M - 1), k.choose (r - 1)
      ≤ ∑ _k ∈ Finset.range (M - 1), M ^ (r - 1) := Finset.sum_le_sum fun k hk ↦ by
        have h1 := Nat.descFactorial_le_pow k (r - 1)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
        exact ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h1).trans
          (Nat.pow_le_pow_left (by have := mem_range.mp hk; omega) _)
    _ = (M - 1) * M ^ (r - 1) := by simp
    _ ≤ M * M ^ (r - 1) := Nat.mul_le_mul_right _ (Nat.sub_le M 1)
    _ = M ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]

private lemma exists_homog_chain {r p M N : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hN : M * 2 ^ (p * M ^ r) ≤ N) (F : Fin p → UniformHypergraph (r + 1) (Fin N)) :
    ∃ ι : Fin M ↪o Fin N, ∀ (S : Finset (Fin M)) (j : Fin M) (c : Fin p),
      #S = r → (∀ i ∈ S, i < j) →
      (insert (ι j) (S.image ι) ∈ (F c).edges ↔
        insert (ι ⟨M - 1, by omega⟩) (S.image ι) ∈ (F c).edges) := by
  classical
  let C : ℕ → ℕ := fun k ↦ 2 ^ (p * k.choose (r - 1))
  let T : ℕ → ℕ := fun k ↦ (M - k) * ∏ j ∈ Ico k (M - 1), C j
  have hbuild : ∀ k : ℕ, k ≤ M - 1 →
      ∃ (v : Fin k → Fin N) (R : Finset (Fin N)),
        StrictMono v ∧ (∀ i : Fin k, ∀ x ∈ R, v i < x) ∧ T k ≤ #R ∧
        (∀ (S : Finset (Fin k)) (x y : Fin N) (c : Fin p), #S = r → x ∈ R → y ∈ R →
          (insert x (S.image v) ∈ (F c).edges ↔ insert y (S.image v) ∈ (F c).edges)) ∧
        (∀ (S : Finset (Fin k)) (j : Fin k) (x : Fin N) (c : Fin p),
          #S = r → (∀ i ∈ S, i < j) → x ∈ R →
          (insert (v j) (S.image v) ∈ (F c).edges ↔ insert x (S.image v) ∈ (F c).edges)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, univ, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, ?_,
        fun S _ _ _ hS _ _ ↦ by
          have : #S = 0 := Nat.eq_zero_of_le_zero (by simpa using card_le_univ S); omega,
        fun _ j ↦ Fin.elim0 j⟩
      rw [card_univ, Fintype.card_fin]; dsimp only [T, C]
      rw [Nat.sub_zero, Nat.Ico_zero_eq_range]
      exact (Nat.mul_le_mul_left M (prod_two_pow_choose_le hr p M)).trans hN
    | succ k ih =>
      intro hk
      obtain ⟨v, R, hv_mono, hv_lt, hR_card, hhomog, hhomog_prev⟩ := ih (by omega)
      have hTk : 1 ≤ T k := Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ ↦ Nat.two_pow_pos _)
      have hR_ne : R.Nonempty := card_pos.mp (by omega)
      let vk : Fin N := R.min' hR_ne
      have hvk_mem : vk ∈ R := R.min'_mem hR_ne
      let R' : Finset (Fin N) := R.erase vk
      have hR'_lt : ∀ x ∈ R', vk < x := fun x hx ↦
        lt_of_le_of_ne (R.min'_le x (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
      let v' : Fin (k + 1) → Fin N := Fin.snoc v vk
      have hv'_mono : StrictMono v' := fun a b hab ↦
        Fin.lastCases (motive := fun b ↦ a < b → v' a < v' b)
          (fun hab' ↦ by
            rw [show a = Fin.castSucc ⟨a.1, hab'⟩ from Fin.ext rfl]
            simp only [v', Fin.snoc_last, Fin.snoc_castSucc]; exact hv_lt ⟨a.1, hab'⟩ vk hvk_mem)
          (fun b' hab' ↦ by
            rw [show a = Fin.castSucc ⟨a.1, lt_trans hab' b'.2⟩ from Fin.ext rfl]
            simp only [v', Fin.snoc_castSucc]; exact hv_mono hab') b hab
      let α := {S : Finset (Fin k) // #S = r - 1} → Fin p → Bool
      let sig : Fin N → α := fun x S c ↦ decide (insert x (insert vk (S.1.image v)) ∈ (F c).edges)
      have hcard_α : #(univ : Finset α) = C k := by
        have heq : {S : Finset (Fin k) // #S = r - 1} ≃
            ((univ : Finset (Fin k)).powersetCard (r - 1)) :=
          ⟨fun S ↦ ⟨S.1, mem_powersetCard.mpr ⟨subset_univ _, S.2⟩⟩,
           fun S ↦ ⟨S.1, (mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_congr heq, Fintype.card_coe, card_powersetCard, card_fin, ← pow_mul]
      have hT_step : C k * T (k + 1) ≤ #R' := by
        have hprod_split : ∏ j ∈ Ico k (M - 1), C j = C k * ∏ j ∈ Ico (k + 1) (M - 1), C j := by
          rw [← Finset.mul_prod_erase _ _ (mem_Ico.mpr ⟨le_rfl, by omega⟩)]
          congr 1; exact Finset.prod_congr (by ext j; simp only [mem_erase, mem_Ico]; omega)
            fun _ _ ↦ rfl
        have hQ_pos : 1 ≤ ∏ j ∈ Ico (k + 1) (M - 1), C j :=
          Finset.prod_pos fun _ _ ↦ Nat.two_pow_pos _
        have hCk_pos : 1 ≤ C k := Nat.two_pow_pos _
        have hmul_pos : 1 ≤ C k * ∏ j ∈ Ico (k + 1) (M - 1), C j := Nat.mul_pos hCk_pos hQ_pos
        have hT_eq : T k = (M - (k + 1)) * (C k * ∏ j ∈ Ico (k + 1) (M - 1), C j) +
            C k * ∏ j ∈ Ico (k + 1) (M - 1), C j := by
          dsimp only [T]; rw [hprod_split, show M - k = (M - (k + 1)) + 1 by omega, Nat.add_mul,
            one_mul]
        have hR'_eq : #R' = #R - 1 := card_erase_of_mem hvk_mem
        have hCT : C k * T (k + 1) = (M - (k + 1)) * (C k * ∏ j ∈ Ico (k + 1) (M - 1), C j) := by
          dsimp only [T]; ring
        omega
      obtain ⟨y₀, -, hy₀⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (f := sig) (s := R') (t := (univ : Finset α)) (fun _ _ ↦ mem_univ _) univ_nonempty
        (by rw [hcard_α]; exact hT_step)
      let R_next : Finset (Fin N) := R'.filter fun x ↦ sig x = y₀
      have hRn_sub_R' : R_next ⊆ R' := filter_subset _ R'
      have hRn_sub_R : R_next ⊆ R := hRn_sub_R'.trans (erase_subset vk R)
      let preS : Finset (Fin (k + 1)) → Finset (Fin k) := fun S ↦
        univ.filter fun i ↦ i.castSucc ∈ S
      have hpre_eq : ∀ S : Finset (Fin (k + 1)),
          S.erase (Fin.last k) = (preS S).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := fun S ↦ by
        ext a; simp only [preS, mem_erase, mem_map, mem_filter, mem_univ, true_and]
        exact Fin.lastCases ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne,
          fun ⟨i, _, hi⟩ ↦ absurd hi (Fin.castSucc_ne_last i)⟩
          (fun i ↦ ⟨fun ⟨_, hi⟩ ↦ ⟨i, hi, rfl⟩,
            fun ⟨_, hj, hji⟩ ↦ ⟨Fin.castSucc_ne_last i, (Fin.castSucc_inj.mp hji) ▸ hj⟩⟩) a
      have hpre_no_last : ∀ {S : Finset (Fin (k + 1))}, Fin.last k ∉ S → #S = r →
          #(preS S) = r ∧ (preS S).image v = S.image v' := fun {S} hlast hSc ↦ by
        have hbij : S = (preS S).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ :=
          (erase_eq_of_notMem hlast).symm.trans (hpre_eq S)
        refine ⟨by rw [← card_map ⟨Fin.castSucc, Fin.castSucc_injective k⟩, ← hbij, hSc], ?_⟩
        conv_rhs => rw [hbij, map_eq_image, image_image]
        exact Finset.image_congr fun i _ ↦ (Fin.snoc_castSucc (α := fun _ ↦ Fin N) vk v i).symm
      refine ⟨v', R_next, hv'_mono, fun i x hx ↦ Fin.lastCases
        (by simp only [v', Fin.snoc_last]; exact hR'_lt x (hRn_sub_R' hx))
        (fun i' ↦ by simp only [v', Fin.snoc_castSucc]; exact hv_lt i' x (hRn_sub_R hx)) i,
        hy₀, fun S x y c hSc hx hy ↦ ?_, fun S j x c hSc hSj hx ↦ ?_⟩
      · by_cases hlast : Fin.last k ∈ S
        · have hS0_img : insert vk ((preS S).image v) = S.image v' := by
            conv_rhs => rw [← insert_erase hlast, image_insert, hpre_eq, map_eq_image, image_image]
            simp only [v', Fin.snoc_last]
            exact congrArg (insert vk) (Finset.image_congr fun i _ ↦
              (Fin.snoc_castSucc (α := fun _ ↦ Fin N) vk v i).symm)
          have hS0_card : #(preS S) = r - 1 := by
            have h1 := card_erase_of_mem hlast; rw [hpre_eq, card_map, hSc] at h1; exact h1
          have hdec := congrFun (congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
            ⟨preS S, hS0_card⟩) c
          dsimp only [sig] at hdec; rw [hS0_img] at hdec; exact decide_eq_decide.mp hdec
        · obtain ⟨hS0_card, hS0_img⟩ := hpre_no_last hlast hSc
          rw [← hS0_img]; exact hhomog (preS S) x y c hS0_card (hRn_sub_R hx) (hRn_sub_R hy)
      · have hlast : Fin.last k ∉ S := fun hm ↦ not_le_of_gt (hSj _ hm) (Fin.le_last j)
        obtain ⟨hS0_card, hS0_img⟩ := hpre_no_last hlast hSc
        rw [← hS0_img]
        refine Fin.lastCases (motive := fun j ↦ (∀ i ∈ S, i < j) →
          (insert (v' j) ((preS S).image v) ∈ (F c).edges ↔
            insert x ((preS S).image v) ∈ (F c).edges)) ?_ ?_ j hSj
        · intro _; simp only [v', Fin.snoc_last]
          exact hhomog (preS S) vk x c hS0_card hvk_mem (hRn_sub_R hx)
        · intro j' hSj'; simp only [v', Fin.snoc_castSucc]
          exact hhomog_prev (preS S) j' x c hS0_card
            (fun i hi ↦ hSj' _ (mem_filter.mp hi).2) (hRn_sub_R hx)
  obtain ⟨v, R, hv_mono, hv_lt, hR_card, _, hhomog_prev⟩ := hbuild (M - 1) le_rfl
  have hR_ne : R.Nonempty := card_pos.mp (by
    have : T (M - 1) = 1 := by dsimp only [T]; simp [show M - (M - 1) = 1 by omega]
    omega)
  let vLast : Fin N := R.min' hR_ne
  have hvLast_mem : vLast ∈ R := R.min'_mem hR_ne
  let ιFun : Fin M → Fin N := fun i ↦ if hi : i.1 < M - 1 then v ⟨i.1, hi⟩ else vLast
  have hι_mono : StrictMono ιFun := fun a b hab ↦ by
    dsimp only [ιFun]; split_ifs with ha hb hb
    · exact hv_mono hab
    · exact hv_lt ⟨a.1, ha⟩ vLast hvLast_mem
    · omega
    · omega
  refine ⟨OrderEmbedding.ofStrictMono ιFun hι_mono, fun S j c hSc hSj ↦ ?_⟩
  by_cases hj : j.1 = M - 1
  · rw [show j = ⟨M - 1, by omega⟩ from Fin.ext hj]
  · have hjlt : j.1 < M - 1 := by omega
    let emb : Fin (M - 1) ↪ Fin M :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
    let S0 : Finset (Fin (M - 1)) := univ.filter fun i ↦ emb i ∈ S
    have hbij : S = S0.map emb := by
      ext a; simp only [S0, mem_map, mem_filter, mem_univ, true_and, emb]
      exact ⟨fun haS ↦ ⟨⟨a.1, lt_trans (show a.1 < j.1 from hSj a haS) hjlt⟩, haS, Fin.ext rfl⟩,
        fun ⟨_, hiS, hia⟩ ↦ hia ▸ hiS⟩
    have hS0_img : S0.image v = S.image ιFun := by
      conv_rhs => rw [hbij, map_eq_image, image_image]
      exact Finset.image_congr fun i _ ↦ by
        change v i = if hi : i.1 < M - 1 then v ⟨i.1, hi⟩ else vLast
        simp only [i.2, ↓reduceDIte]
    change insert (ιFun j) (S.image ιFun) ∈ (F c).edges ↔
      insert (ιFun ⟨M - 1, by omega⟩) (S.image ιFun) ∈ (F c).edges
    rw [show ιFun j = v ⟨j.1, hjlt⟩ by simp [ιFun, hjlt],
      show ιFun ⟨M - 1, by omega⟩ = vLast by simp [ιFun], ← hS0_img]
    exact hhomog_prev S0 ⟨j.1, hjlt⟩ vLast c (by rw [← card_map emb, ← hbij, hSc])
      (fun i hi ↦ hSj _ (mem_filter.mp hi).2) hvLast_mem

/-- **Erdős–Rado multicolor semi-algebraic step-down**: for `1 ≤ r`, `1 ≤ M`, and
`M * 2 ^ (p * M ^ r) ≤ N`, any order-fixed semi-algebraic covering `p`-coloring `F` of
`(r + 1)`-subsets of `Fin N` of complexity `(d, D, m)` admits an order embedding
`ι : Fin M ↪o Fin N` and a vertex-link covering `p`-coloring `G` of `r`-subsets of `Fin (M - 1)`
of the exact same complexity `(d, D, m)` lifting cliques from `G c` to `F c`. -/
theorem exists_monochromatic_clique_stepDown (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hN : M * 2 ^ (p * M ^ r) ≤ N) {F : Fin p → UniformHypergraph (r + 1) (Fin N)}
    (hF : IsSemiAlgCoveringColoringOrder d D m F) :
    ∃ (ι : Fin M ↪o Fin N) (G : Fin p → UniformHypergraph r (Fin (M - 1))),
      IsSemiAlgCoveringColoringOrder d D m G ∧
      ∀ (c : Fin p) (C : Finset (Fin (M - 1))), (G c).IsClique C →
        (F c).IsClique (C.map ⟨fun i ↦ ι ⟨i.1, by omega⟩, fun _ _ hab ↦
          Fin.ext (by have := congrArg Fin.val (ι.injective hab); simpa using this)⟩) := by
  classical
  obtain ⟨ι, hhomog⟩ := exists_homog_chain hr hM hN F
  let G : Fin p → UniformHypergraph r (Fin (M - 1)) := fun c ↦ vertexLinkLast hM ι (F c)
  refine ⟨ι, G, ⟨fun e he ↦ ?_, fun c ↦ isSemiAlgOrder_vertexLinkLast hM ι (hF.2 c)⟩,
    fun c C hC ↦ isClique_iff.mpr fun e' he' he'C ↦ ?_⟩
  · have hv_notMem : ι ⟨M - 1, by omega⟩ ∉ e.map (prefixEmb hM ι) := fun hm ↦ by
      rcases mem_map.mp hm with ⟨i, -, hi⟩
      have := congrArg Fin.val (ι.injective hi); dsimp at this; omega
    obtain ⟨c, hc⟩ := hF.1 _ (by rw [card_insert_of_notMem hv_notMem, card_map, he])
    exact ⟨c, (mem_vertexLinkLast_edges_iff hM ι (F c) e).mpr ⟨he, hc⟩⟩
  · let e₀ : Finset (Fin (M - 1)) := C.filter fun i ↦ prefixEmb hM ι i ∈ e'
    have he₀_map : e₀.map (prefixEmb hM ι) = e' := by
      ext y; simp only [e₀, mem_map, mem_filter]
      refine ⟨fun ⟨i, ⟨_, hy⟩, hiy⟩ ↦ hiy ▸ hy, fun hy ↦ ?_⟩
      obtain ⟨i, hiC, rfl⟩ := mem_map.mp (he'C hy); exact ⟨i, ⟨hiC, hy⟩, rfl⟩
    have he₀_card : #e₀ = r + 1 := by rw [← card_map (prefixEmb hM ι), he₀_map, he']
    have he₀_ne : e₀.Nonempty := card_pos.mp (by omega)
    let jMax : Fin (M - 1) := e₀.max' he₀_ne
    have hjMax_mem : jMax ∈ e₀ := e₀.max'_mem he₀_ne
    let eInit : Finset (Fin (M - 1)) := e₀.erase jMax
    have heInit_card : #eInit = r := by rw [card_erase_of_mem hjMax_mem, he₀_card]; omega
    have hGmem : insert (ι ⟨M - 1, by omega⟩) (eInit.map (prefixEmb hM ι)) ∈ (F c).edges :=
      ((mem_vertexLinkLast_edges_iff hM ι (F c) eInit).mp
        (hC heInit_card ((erase_subset _ _).trans (filter_subset _ C)))).2
    let liftEmb : Fin (M - 1) ↪ Fin M :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
    let S : Finset (Fin M) := eInit.map liftEmb
    have hS_img : S.image ι = eInit.map (prefixEmb hM ι) := by
      ext y; simp only [S, mem_image, mem_map, liftEmb, prefixEmb]
      exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨⟨i.1, by omega⟩, ⟨i, hi, rfl⟩, h⟩⟩
    have hS_lt : ∀ i ∈ S, i < (⟨jMax.1, by omega⟩ : Fin M) := fun i hi ↦ by
      rcases mem_map.mp hi with ⟨a, ha, rfl⟩
      exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne (e₀.le_max' a (mem_erase.mp ha).2)
        (fun h ↦ (mem_erase.mp ha).1 (Fin.ext h)))
    have he'_eq : insert (ι ⟨jMax.1, by omega⟩) (S.image ι) = e' := by
      rw [hS_img]; change insert (prefixEmb hM ι jMax) (eInit.map (prefixEmb hM ι)) = e'
      rw [← map_insert (f := prefixEmb hM ι), insert_erase hjMax_mem, he₀_map]
    rw [← he'_eq, hhomog S ⟨jMax.1, by omega⟩ c (by rw [card_map, heInit_card]) hS_lt, hS_img]
    exact hGmem

end StepDown

section Witnesses

/-- `[Nontrivial]` concrete value, growth, and sharpness witnesses for `Real.towerTwo`. -/
theorem exists_nontrivial_towerTwo_witnesses :
    Real.towerTwo 1 3 = 3 ∧ Real.towerTwo 2 3 = 8 ∧ Real.towerTwo 3 3 = 256 ∧
      Real.towerTwo 2 2 < Real.towerTwo 3 2 ∧ Real.towerTwo 1 (-1) < 0 := by
  refine ⟨rfl, by simp [Real.towerTwo_two]; norm_num, ?_, ?_, by norm_num⟩
  · rw [show (3 : ℕ) = 2 + 1 by rfl, Real.towerTwo_succ_of_pos (by omega), Real.towerTwo_two]
    norm_num
  · rw [Real.towerTwo_two, show (3 : ℕ) = 2 + 1 by rfl, Real.towerTwo_succ_of_pos (by omega),
      Real.towerTwo_two]
    norm_num

private lemma singlePairFin3_bounds :
    singlePairFin3.cliqueNum ≤ 2 ∧ singlePairFin3.indepNum ≤ 2 := by
  refine ⟨cliqueNum_le_iff.mpr fun C hC ↦ ?_, indepNum_le_iff.mpr fun I hI ↦ ?_⟩
  · by_contra! hgt
    have hCeq : C = univ := eq_univ_of_card C
      (by have := card_le_univ C; rw [Fintype.card_fin] at this ⊢; omega)
    have h02 := hC (by decide : #({0, 2} : Finset (Fin 3)) = 2) (by rw [hCeq]; exact subset_univ _)
    rw [mem_singlePairFin3_edges_iff] at h02; exact absurd h02 (by decide)
  · by_contra! hgt
    have hIeq : I = univ := eq_univ_of_card I
      (by have := card_le_univ I; rw [Fintype.card_fin] at this ⊢; omega)
    exact isWeakIndep_iff.mp hI {0, 1} (mem_singlePairFin3_edges_iff.mpr rfl)
      (by rw [hIeq]; exact subset_univ _)

/-- `[Nontrivial]` positive and negative witnesses for `IsSemiAlgRamsey` and `semiAlgRamsey`. -/
theorem exists_nontrivial_semiAlgRamsey_witnesses :
    ¬ IsSemiAlgRamsey 2 1 1 1 3 3 3 ∧ IsSemiAlgRamsey 2 1 1 1 3 3 6 ∧
      3 < semiAlgRamsey 2 1 1 1 3 3 ∧ semiAlgRamsey 2 1 1 1 3 3 ≤ 6 := by
  have hsa : singlePairFin3.IsSemiAlg 1 1 1 :=
    singlePairFin3_isRobustSemiAlgOrder.isSemiAlgOrder.isSemiAlg
  have hlt : 3 < semiAlgRamsey 2 1 1 1 3 3 := lt_semiAlgRamsey_iff.mpr ⟨singlePairFin3, hsa,
    Nat.lt_succ_of_le singlePairFin3_bounds.1, Nat.lt_succ_of_le singlePairFin3_bounds.2⟩
  have hle : semiAlgRamsey 2 1 1 1 3 3 ≤ 6 := by
    refine (semiAlgRamsey_le_hypergraphRamsey₂ 2 1 1 1 3 3).trans ?_
    rw [Finset.hypergraphRamsey₂_two_eq_edgeRamseyNumber₂]
    exact (SimpleGraph.edgeRamseyNumber₂_completeGraph_le_choose (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 3)).trans (by decide)
  exact ⟨fun h ↦ not_lt_of_ge (semiAlgRamsey_le_iff.mpr h) hlt,
    semiAlgRamsey_le_iff.mp hle, hlt, hle⟩

/-- `[Nontrivial]` positive and negative witnesses for `IsCoveringColoring` and `HasMonoClique`. -/
theorem exists_nontrivial_isCoveringColoring_witnesses :
    ∃ F_good F_bad : Fin 2 → UniformHypergraph 2 (Fin 3),
      IsSemiAlgCoveringColoring 1 1 1 F_good ∧ HasMonoClique F_good 2 ∧
        ¬ HasMonoClique F_good 3 ∧ ¬ IsCoveringColoring F_bad := by
  let F_good : Fin 2 → UniformHypergraph 2 (Fin 3) := ![singlePairFin3, singlePairFin3.edgeCompl]
  let F_bad : Fin 2 → UniformHypergraph 2 (Fin 3) := ![singlePairFin3, singlePairFin3]
  have hsa : singlePairFin3.IsSemiAlg 1 1 1 :=
    singlePairFin3_isRobustSemiAlgOrder.isSemiAlgOrder.isSemiAlg
  refine ⟨F_good, F_bad, ⟨fun e he ↦ ?_, fun c ↦ ?_⟩, ⟨0, ?_⟩, ?_, ?_⟩
  · by_cases hm : e ∈ singlePairFin3.edges
    · exact ⟨0, hm⟩
    · exact ⟨1, mem_edgeCompl_edges_iff.mpr ⟨he, hm⟩⟩
  · fin_cases c
    · exact hsa
    · exact isSemiAlg_compl_iff.mpr hsa
  · have hcl : singlePairFin3.IsClique {0, 1} := fun e he heS ↦ by
      rw [eq_of_subset_of_card_le heS (by rw [he]; decide), mem_singlePairFin3_edges_iff]
    simpa [F_good] using hcl.card_le_cliqueNum
  · rintro ⟨c, hc⟩; fin_cases c
    · have := singlePairFin3_bounds.1; dsimp [F_good] at hc; omega
    · have := singlePairFin3_bounds.2; dsimp [F_good] at hc; rw [cliqueNum_compl] at hc; omega
  · intro hcov; obtain ⟨c, hc⟩ := hcov {0, 2} (by decide)
    fin_cases c
    · have h0 : ({0, 2} : Finset (Fin 3)) ∈ singlePairFin3.edges := hc
      rw [mem_singlePairFin3_edges_iff] at h0; exact absurd h0 (by decide)
    · have h1 : ({0, 2} : Finset (Fin 3)) ∈ singlePairFin3.edges := hc
      rw [mem_singlePairFin3_edges_iff] at h1; exact absurd h1 (by decide)

end Witnesses

section OpenConjectures

/-- **Jin–Tomon asymmetric `3`-uniform semi-algebraic Ramsey conjecture**: for all positive
integers `s, d, D, m`, there exists `c > 0` such that `R_3^{d,D,m}(s, n) < 2 ^ (log n) ^ c` for
all sufficiently large `n`. -/
def AsymmetricSemiAlgRamseyConjecture : Prop :=
  ∀ s d D m : ℕ, 1 ≤ s → 1 ≤ d → 1 ≤ D → 1 ≤ m →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (semiAlgRamsey 3 d D m s n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c)

lemma asymmetricSemiAlgRamseyConjecture_def :
    AsymmetricSemiAlgRamseyConjecture =
      (∀ s d D m : ℕ, 1 ≤ s → 1 ≤ d → 1 ≤ D → 1 ≤ m →
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          (semiAlgRamsey 3 d D m s n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c)) :=
  rfl

@[simp, grind =] lemma asymmetricSemiAlgRamseyConjecture_iff :
    AsymmetricSemiAlgRamseyConjecture ↔
      ∀ s d D m : ℕ, 1 ≤ s → 1 ≤ d → 1 ≤ D → 1 ≤ m →
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          (semiAlgRamsey 3 d D m s n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c) :=
  Iff.rfl

/-- Unconditional base cases `s ≤ 3` for `AsymmetricSemiAlgRamseyConjecture`: for any `s ≤ 3`
and sufficiently large `n`, `semiAlgRamsey 3 d D m s n < 2 ^ (log n) ^ 2`. -/
theorem semiAlgRamsey_lt_two_rpow_log_sq_of_le_three {s d D m : ℕ} (hs : s ≤ 3) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (semiAlgRamsey 3 d D m s n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ (2 : ℝ)) := by
  refine ⟨100, fun n hn ↦ ?_⟩
  have hle : semiAlgRamsey 3 d D m s n ≤ n := by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · rw [semiAlgRamsey_eq_min_of_lt (Or.inl hlt)]; exact min_le_right s n
    · rw [semiAlgRamsey_self_left (by decide) (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt : 2 < Real.log (n : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp : Real.exp 2 < (n : ℝ) := by
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 3 * 3 := by nlinarith [Real.exp_pos 1]
        _ < 100 := by norm_num
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr hexp
  have hpow2 : (Real.log (n : ℝ)) ^ (2 : ℝ) = Real.log (n : ℝ) * Real.log (n : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hlog_mul : Real.log (n : ℝ) < (Real.log (n : ℝ)) ^ (2 : ℝ) * Real.log 2 := by
    rw [hpow2]
    have h2 : (4 / 3 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hcalc : (n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ (2 : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hn_pos]
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact hlog_mul)
  exact lt_of_le_of_lt (by exact_mod_cast hle) hcalc

/-- **Semi-algebraic Ramsey tower-depth conjecture**: there exists a function `k : ℕ → ℕ` such that
for all `r, d, D, m`, `semiAlgRamsey r d D m n n < towerTwo (k (min d D)) (n ^ c)`. -/
def SemiAlgRamseyTowerDepthConjecture : Prop :=
  ∃ k : ℕ → ℕ, ∀ r d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo (k (min d D)) ((n : ℝ) ^ c)

lemma semiAlgRamseyTowerDepthConjecture_def :
    SemiAlgRamseyTowerDepthConjecture =
      (∃ k : ℕ → ℕ, ∀ r d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo (k (min d D)) ((n : ℝ) ^ c)) :=
  rfl

@[simp, grind =] lemma semiAlgRamseyTowerDepthConjecture_iff :
    SemiAlgRamseyTowerDepthConjecture ↔
      ∃ k : ℕ → ℕ, ∀ r d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo (k (min d D)) ((n : ℝ) ^ c) :=
  Iff.rfl

private lemma semiAlgEval_const_of_totalDegree_zero {r d : ℕ} {V : Type*} (P : V → Fin d → ℝ)
    {f : MvPolynomial (Fin r × Fin d) ℝ} (hf : f.totalDegree = 0) (v₁ v₂ : Fin r → V) :
    semiAlgEval P f v₁ = semiAlgEval P f v₂ := by
  simp only [semiAlgEval_def]
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : (e.sum fun _ k ↦ k) = 0 :=
    Nat.eq_zero_of_le_zero (hf ▸ MvPolynomial.le_totalDegree he)
  have he0 : e = 0 := by
    ext p; by_contra hp
    have hmem : p ∈ e.support := Finsupp.mem_support_iff.mpr hp
    have hpos : 0 < e p := Nat.pos_of_ne_zero hp
    have hle : e p ≤ (e.support).sum (fun q ↦ e q) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    change e p ≤ e.sum (fun _ k ↦ k) at hle; omega
  subst he0; simp

/-- Unconditional degenerate base case `min d D = 0` for `SemiAlgRamseyTowerDepthConjecture`:
when `d = 0` or `D = 0`, every semi-algebraic hypergraph on `Fin n` is empty or complete, so
`semiAlgRamsey r d D m n n ≤ n < Real.towerTwo 2 ((n : ℝ) ^ (1 : ℝ))` for every `n : ℕ`. -/
theorem semiAlgRamsey_le_of_min_eq_zero {r d D m : ℕ} (hmin : min d D = 0) (n : ℕ) :
    semiAlgRamsey r d D m n n ≤ n ∧
      (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo 2 ((n : ℝ) ^ (1 : ℝ)) := by
  have hle : semiAlgRamsey r d D m n n ≤ n := by
    refine semiAlgRamsey_le_iff.mpr fun H ⟨σ, P, f, Φ, hdeg, hEq⟩ ↦ ?_
    have hconst : ∀ v₁ v₂ : Fin r → Fin (Fintype.card (Fin n)),
        semiAlgSignVec P f v₁ = semiAlgSignVec P f v₂ := fun v₁ v₂ ↦ funext fun j ↦ by
      rw [semiAlgSignVec_apply, semiAlgSignVec_apply]; congr 1
      rcases (by omega : d = 0 ∨ D = 0) with rfl | rfl
      · simp only [semiAlgEval_def]
        exact congrArg (fun x ↦ MvPolynomial.eval x (f j)) (funext fun p ↦ Fin.elim0 p.2)
      · exact semiAlgEval_const_of_totalDegree_zero P (Nat.eq_zero_of_le_zero (hdeg j)) v₁ v₂
    have he_const : (∀ e : Finset (Fin n), #e = r → e ∈ H.edges) ∨
        (∀ e : Finset (Fin n), #e = r → e ∉ H.edges) := by
      by_cases hex : ∃ e₀ : Finset (Fin n), #e₀ = r ∧ e₀ ∈ H.edges
      · left; obtain ⟨e₀, he₀, he₀H⟩ := hex
        intro e he
        have hmap0 : (e₀.map σ.toEmbedding).map σ.symm.toEmbedding = e₀ := by ext x; simp
        have hm0 : e₀.map σ.toEmbedding ∈ (H.mapEquiv σ).edges := by
          rw [mem_mapEquiv_edges_iff, hmap0]; exact he₀H
        rw [hEq, mem_semiAlgHypergraph_edges_of_card (by simpa using he₀)] at hm0
        have hm : e.map σ.toEmbedding ∈ (H.mapEquiv σ).edges := by
          rw [hEq, mem_semiAlgHypergraph_edges_of_card (by simpa using he), hconst _
            ((e₀.map σ.toEmbedding).orderEmbOfFin (by simpa using he₀))]
          exact hm0
        have hmap : (e.map σ.toEmbedding).map σ.symm.toEmbedding = e := by ext x; simp
        rw [mem_mapEquiv_edges_iff, hmap] at hm; exact hm
      · right; push Not at hex; exact hex
    rcases he_const with hcomp | hemp
    · exact Or.inl (by
        have hcl : H.IsClique (univ : Finset (Fin n)) :=
          isClique_iff.mpr fun e he _ ↦ hcomp e he
        have hle := hcl.card_le_cliqueNum
        simpa only [Finset.card_univ, Fintype.card_fin] using hle)
    · exact Or.inr (by
        have hind : H.IsWeakIndep (univ : Finset (Fin n)) :=
          isWeakIndep_iff.mpr fun e he _ ↦ hemp e (H.edge_card e he) he
        have hle := hind.card_le_indepNum
        simpa only [Finset.card_univ, Fintype.card_fin] using hle)
  refine ⟨hle, ?_⟩
  rw [Real.towerTwo_two, Real.rpow_one]
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hltR : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n] at hltR
  exact lt_of_le_of_lt (by exact_mod_cast hle) hltR

end OpenConjectures

end TauCeti.UniformHypergraph
