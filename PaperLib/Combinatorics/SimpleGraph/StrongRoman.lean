module

public import PaperLib.Combinatorics.Domination.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Roman $k$-Domination and Strong Roman $k$-Domination

Reusable foundations for Roman $k$-dominating functions ($k$-RDF), strong Roman
$k$-dominating functions ($k$-SRDF), the Roman and strong Roman $k$-domination numbers
$\gamma_k(G)$ and $\gamma_k^s(G)$, normalization of optimal $k$-SRDFs, comparison bounds with
the domination number $\gamma(G)$, and scaling bounds for $\gamma_{ck}(G)$ and $\gamma_{ck+1}(G)$
on canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

- **Predicates and invariants**: `SimpleGraph.IsRomanDomFunc`,
  `SimpleGraph.IsStrongRomanDomFunc`, `SimpleGraph.romanKDominationNumber`,
  `SimpleGraph.strongRomanDominationNumber`, isomorphism invariance, monotonicity under spanning
  supergraphs, small-`k` and empty/unique specializations, and concrete witnesses separating
  `IsStrongRomanDomFunc` from `IsRomanDomFunc`.
- **Strong normalization and comparison**:
  `SimpleGraph.exists_isStrongRomanDomFunc_zero_or_two_mul_ge`,
  `SimpleGraph.mul_dominationNumber_le_strongRomanDominationNumber`,
  `SimpleGraph.strongRomanDominationNumber_le_mul_dominationNumber`.
- **Scaling bounds**: `SimpleGraph.romanKDominationNumber_mul_le`,
  `SimpleGraph.strongRomanDominationNumber_mul_le`,
  `SimpleGraph.romanKDominationNumber_mul_add_one_le`,
  `SimpleGraph.strongRomanDominationNumber_mul_add_one_le`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Roman and Strong Roman $k$-Dominating Functions -/

section RomanDefinitions

variable {V W : Type*}

/-- A weight assignment `f : V → ℕ` on a finite graph `G` is a **Roman $k$-dominating function**
($k$-RDF) if `f v ≤ k` everywhere and every vertex `u` with `2 * f u < k` satisfies
`k ≤ f u + ∑ v ∈ N_G(u), f v`. -/
def IsRomanDomFunc [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  by
    classical
    exact (∀ v : V, f v ≤ k) ∧
      ∀ u : V, 2 * f u < k → k ≤ f u + ∑ v ∈ G.neighborFinset u, f v

/-- A weight assignment `f : V → ℕ` on a finite graph `G` is a **strong Roman $k$-dominating
function** ($k$-SRDF) if `f v ≤ k` everywhere and every vertex `u` with `2 * f u < k` satisfies
`k ≤ f u + ∑ v ∈ N_G(u), (if k < 2 * f v then f v else 0)`. -/
def IsStrongRomanDomFunc [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  by
    classical
    exact (∀ v : V, f v ≤ k) ∧
      ∀ u : V, 2 * f u < k →
        k ≤ f u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0)

theorem isRomanDomFunc_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) :
    G.IsRomanDomFunc k f ↔
      (∀ v : V, f v ≤ k) ∧ ∀ u : V, 2 * f u < k → k ≤ f u + ∑ v ∈ G.neighborFinset u, f v := by
  simp only [IsRomanDomFunc]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ iff_of_eq ?_
  congr 1
  congr 1
  exact Finset.sum_congr (Finset.ext fun v ↦ by simp only [mem_neighborFinset]) fun _ _ ↦ rfl

@[simp, grind =]
theorem isRomanDomFunc_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : V → ℕ} :
    G.IsRomanDomFunc k f ↔
      (∀ v : V, f v ≤ k) ∧ ∀ u : V, 2 * f u < k → k ≤ f u + ∑ v ∈ G.neighborFinset u, f v :=
  G.isRomanDomFunc_def k f

theorem isStrongRomanDomFunc_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) :
    G.IsStrongRomanDomFunc k f ↔
      (∀ v : V, f v ≤ k) ∧
        ∀ u : V, 2 * f u < k →
          k ≤ f u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) := by
  simp only [IsStrongRomanDomFunc]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ iff_of_eq ?_
  congr 1
  congr 1
  exact Finset.sum_congr (Finset.ext fun v ↦ by simp only [mem_neighborFinset]) fun _ _ ↦ rfl

@[simp, grind =]
theorem isStrongRomanDomFunc_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : V → ℕ} :
    G.IsStrongRomanDomFunc k f ↔
      (∀ v : V, f v ≤ k) ∧
        ∀ u : V, 2 * f u < k →
          k ≤ f u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) :=
  G.isStrongRomanDomFunc_def k f

theorem IsRomanDomFunc.le [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsRomanDomFunc k f) (v : V) : f v ≤ k := by
  classical exact (isRomanDomFunc_iff.mp hf).1 v

theorem IsStrongRomanDomFunc.le [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsStrongRomanDomFunc k f) (v : V) : f v ≤ k := by
  classical exact (isStrongRomanDomFunc_iff.mp hf).1 v

/-- Every strong Roman $k$-dominating function is a Roman $k$-dominating function. -/
theorem IsStrongRomanDomFunc.isRomanDomFunc [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsStrongRomanDomFunc k f) : G.IsRomanDomFunc k f := by
  classical
  rw [isStrongRomanDomFunc_iff] at hf
  rw [isRomanDomFunc_iff]
  refine ⟨hf.1, fun u hu ↦ (hf.2 u hu).trans ?_⟩
  refine Nat.add_le_add_left (Finset.sum_le_sum fun v _ ↦ ?_) _
  split_ifs <;> omega

/-- Adding edges preserves Roman $k$-dominating functions. -/
theorem IsRomanDomFunc.of_le [Fintype V] {G H : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hGH : G ≤ H) (hf : G.IsRomanDomFunc k f) : H.IsRomanDomFunc k f := by
  classical
  rw [isRomanDomFunc_iff] at hf ⊢
  refine ⟨hf.1, fun u hu ↦ (hf.2 u hu).trans ?_⟩
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun v hv ↦
    (mem_neighborFinset _ _ _).mpr (hGH ((mem_neighborFinset _ _ _).mp hv))) _

/-- Adding edges preserves strong Roman $k$-dominating functions. -/
theorem IsStrongRomanDomFunc.of_le [Fintype V] {G H : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hGH : G ≤ H) (hf : G.IsStrongRomanDomFunc k f) : H.IsStrongRomanDomFunc k f := by
  classical
  rw [isStrongRomanDomFunc_iff] at hf ⊢
  refine ⟨hf.1, fun u hu ↦ (hf.2 u hu).trans ?_⟩
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun v hv ↦
    (mem_neighborFinset _ _ _).mpr (hGH ((mem_neighborFinset _ _ _).mp hv))) _

/-- Constant `k` is always a strong Roman $k$-dominating function. -/
theorem isStrongRomanDomFunc_const [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsStrongRomanDomFunc k (fun _ ↦ k) := by
  classical
  rw [isStrongRomanDomFunc_iff]
  exact ⟨fun _ ↦ le_rfl, fun _ hu ↦ by omega⟩

/-- Constant `k` is always a Roman $k$-dominating function. -/
theorem isRomanDomFunc_const [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsRomanDomFunc k (fun _ ↦ k) :=
  (G.isStrongRomanDomFunc_const k).isRomanDomFunc

/-- Transfer of `IsRomanDomFunc` along a graph isomorphism. -/
theorem Iso.isRomanDomFunc_comp_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {g : W → ℕ} :
    G.IsRomanDomFunc k (g ∘ e) ↔ H.IsRomanDomFunc k g := by
  classical
  rw [isRomanDomFunc_iff, isRomanDomFunc_iff]
  refine and_congr ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩
    ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hsum : ∑ v ∈ G.neighborFinset (e.symm u), g (e v) =
        ∑ w ∈ H.neighborFinset u, g w :=
      Finset.sum_bij (fun v _ ↦ e v)
        (fun v hv ↦ (mem_neighborFinset _ _ _).mpr
          (by simpa using e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)))
        (fun _ _ _ _ heq ↦ e.injective heq)
        (fun w hw ↦ ⟨e.symm w, (mem_neighborFinset _ _ _).mpr
          (e.symm.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hw)), e.apply_symm_apply w⟩)
        (fun _ _ ↦ rfl)
    have hd := h (e.symm u) (by simpa using hu)
    simpa [Function.comp_def, hsum] using hd
  · have hsum : ∑ w ∈ H.neighborFinset (e u), g w =
        ∑ v ∈ G.neighborFinset u, g (e v) :=
      Finset.sum_bij (fun w _ ↦ e.symm w)
        (fun w hw ↦ (mem_neighborFinset _ _ _).mpr
          (by simpa using e.symm.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hw)))
        (fun _ _ _ _ heq ↦ e.symm.injective heq)
        (fun v hv ↦ ⟨e v, (mem_neighborFinset _ _ _).mpr
          (e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)), e.symm_apply_apply v⟩)
        (fun w _ ↦ by simp)
    have hd := h (e u) hu
    simpa [Function.comp_def, hsum] using hd

/-- Transfer of `IsStrongRomanDomFunc` along a graph isomorphism. -/
theorem Iso.isStrongRomanDomFunc_comp_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {g : W → ℕ} :
    G.IsStrongRomanDomFunc k (g ∘ e) ↔ H.IsStrongRomanDomFunc k g := by
  classical
  rw [isStrongRomanDomFunc_iff, isStrongRomanDomFunc_iff]
  refine and_congr ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩
    ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hsum : ∑ v ∈ G.neighborFinset (e.symm u),
        (if k < 2 * g (e v) then g (e v) else 0) =
        ∑ w ∈ H.neighborFinset u, (if k < 2 * g w then g w else 0) :=
      Finset.sum_bij (fun v _ ↦ e v)
        (fun v hv ↦ (mem_neighborFinset _ _ _).mpr
          (by simpa using e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)))
        (fun _ _ _ _ heq ↦ e.injective heq)
        (fun w hw ↦ ⟨e.symm w, (mem_neighborFinset _ _ _).mpr
          (e.symm.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hw)), e.apply_symm_apply w⟩)
        (fun _ _ ↦ rfl)
    have hd := h (e.symm u) (by simpa using hu)
    simpa [Function.comp_def, hsum] using hd
  · have hsum : ∑ w ∈ H.neighborFinset (e u), (if k < 2 * g w then g w else 0) =
        ∑ v ∈ G.neighborFinset u, (if k < 2 * g (e v) then g (e v) else 0) :=
      Finset.sum_bij (fun w _ ↦ e.symm w)
        (fun w hw ↦ (mem_neighborFinset _ _ _).mpr
          (by simpa using e.symm.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hw)))
        (fun _ _ _ _ heq ↦ e.symm.injective heq)
        (fun v hv ↦ ⟨e v, (mem_neighborFinset _ _ _).mpr
          (e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)), e.symm_apply_apply v⟩)
        (fun w _ ↦ by simp)
    have hd := h (e u) hu
    simpa [Function.comp_def, hsum] using hd

end RomanDefinitions

/-! ### 2. Roman and Strong Roman $k$-Domination Numbers -/

section RomanNumbers

variable {V W : Type*}

/-- The **Roman $k$-domination number** $\gamma_k(G)$: the minimum weight $\sum_{v} f(v)$ over all
$k$-RDFs `f` of `G`. -/
noncomputable def romanKDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w | ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ v : V, f v = w}

/-- The **strong Roman $k$-domination number** $\gamma_k^s(G)$: the minimum weight $\sum_{v} f(v)$
over all $k$-SRDFs `f` of `G`. -/
noncomputable def strongRomanDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w | ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ v : V, f v = w}

theorem romanKDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.romanKDominationNumber k =
      sInf {w | ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ v : V, f v = w} := rfl

theorem strongRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.strongRomanDominationNumber k =
      sInf {w | ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ v : V, f v = w} := rfl

/-- Every finite graph admits a $k$-RDF realizing `G.romanKDominationNumber k`. -/
theorem exists_isRomanDomFunc_sum_eq [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ v : V, f v = G.romanKDominationNumber k :=
  Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ v : V, f v = w})
    ⟨∑ _v : V, k, fun _ ↦ k, G.isRomanDomFunc_const k, rfl⟩

/-- Every finite graph admits a $k$-SRDF realizing `G.strongRomanDominationNumber k`. -/
theorem exists_isStrongRomanDomFunc_sum_eq [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ v : V, f v = G.strongRomanDominationNumber k :=
  Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ v : V, f v = w})
    ⟨∑ _v : V, k, fun _ ↦ k, G.isStrongRomanDomFunc_const k, rfl⟩

theorem romanKDominationNumber_le_of_isRomanDomFunc [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsRomanDomFunc k f) :
    G.romanKDominationNumber k ≤ ∑ v : V, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem strongRomanDominationNumber_le_of_isStrongRomanDomFunc [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hf : G.IsStrongRomanDomFunc k f) :
    G.strongRomanDominationNumber k ≤ ∑ v : V, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem le_romanKDominationNumber_of_forall [Fintype V] {G : SimpleGraph V} {k c : ℕ}
    (hc : ∀ f : V → ℕ, G.IsRomanDomFunc k f → c ≤ ∑ v : V, f v) :
    c ≤ G.romanKDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
  rw [← hsum]
  exact hc f hf

theorem le_strongRomanDominationNumber_of_forall [Fintype V] {G : SimpleGraph V} {k c : ℕ}
    (hc : ∀ f : V → ℕ, G.IsStrongRomanDomFunc k f → c ≤ ∑ v : V, f v) :
    c ≤ G.strongRomanDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
  rw [← hsum]
  exact hc f hf

theorem romanKDominationNumber_le_strongRomanDominationNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : G.romanKDominationNumber k ≤ G.strongRomanDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
  rw [← hsum]
  exact romanKDominationNumber_le_of_isRomanDomFunc hf.isRomanDomFunc

theorem romanKDominationNumber_anti [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.romanKDominationNumber k ≤ G.romanKDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
  rw [← hsum]
  exact romanKDominationNumber_le_of_isRomanDomFunc (hf.of_le hGH)

theorem strongRomanDominationNumber_anti [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (k : ℕ) : H.strongRomanDominationNumber k ≤ G.strongRomanDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
  rw [← hsum]
  exact strongRomanDominationNumber_le_of_isStrongRomanDomFunc (hf.of_le hGH)

theorem Iso.romanKDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.romanKDominationNumber k = H.romanKDominationNumber k := by
  apply le_antisymm
  · obtain ⟨g, hg, hsum⟩ := H.exists_isRomanDomFunc_sum_eq k
    refine (romanKDominationNumber_le_of_isRomanDomFunc
      ((e.isRomanDomFunc_comp_iff).mpr hg)).trans_eq ?_
    exact (Fintype.sum_equiv e.toEquiv (g ∘ e) g fun _ ↦ rfl).trans hsum
  · obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
    refine (romanKDominationNumber_le_of_isRomanDomFunc
      ((e.symm.isRomanDomFunc_comp_iff).mpr hf)).trans_eq ?_
    exact (Fintype.sum_equiv e.symm.toEquiv (f ∘ e.symm) f fun _ ↦ rfl).trans hsum

theorem Iso.strongRomanDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.strongRomanDominationNumber k = H.strongRomanDominationNumber k := by
  apply le_antisymm
  · obtain ⟨g, hg, hsum⟩ := H.exists_isStrongRomanDomFunc_sum_eq k
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      ((e.isStrongRomanDomFunc_comp_iff).mpr hg)).trans_eq ?_
    exact (Fintype.sum_equiv e.toEquiv (g ∘ e) g fun _ ↦ rfl).trans hsum
  · obtain ⟨f, hf, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      ((e.symm.isStrongRomanDomFunc_comp_iff).mpr hf)).trans_eq ?_
    exact (Fintype.sum_equiv e.symm.toEquiv (f ∘ e.symm) f fun _ ↦ rfl).trans hsum

@[simp]
theorem romanKDominationNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.romanKDominationNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using G.romanKDominationNumber_le_of_isRomanDomFunc (G.isRomanDomFunc_const 0)

@[simp]
theorem strongRomanDominationNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.strongRomanDominationNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using G.strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (G.isStrongRomanDomFunc_const 0)

@[simp]
theorem romanKDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.romanKDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using G.romanKDominationNumber_le_of_isRomanDomFunc (G.isRomanDomFunc_const k)

@[simp]
theorem strongRomanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (k : ℕ) : G.strongRomanDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using G.strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (G.isStrongRomanDomFunc_const k)

theorem romanKDominationNumber_of_unique [Unique V] (G : SimpleGraph V) (k : ℕ) :
    G.romanKDominationNumber k = (k + 1) / 2 := by
  classical
  apply le_antisymm
  · refine (romanKDominationNumber_le_of_isRomanDomFunc (f := fun _ ↦ (k + 1) / 2) ?_).trans_eq ?_
    · rw [isRomanDomFunc_iff]
      exact ⟨fun _ ↦ by omega, fun u hu ↦ by omega⟩
    · simp
  · refine le_romanKDominationNumber_of_forall fun f hf ↦ ?_
    rw [isRomanDomFunc_iff] at hf
    have hnb : G.neighborFinset default = ∅ := by
      ext v
      simp [Subsingleton.elim v default]
    have hle := hf.2 default
    simp only [hnb, Finset.sum_empty, add_zero, Finset.univ_unique, Finset.sum_singleton] at hle ⊢
    by_cases hlt : 2 * f default < k
    · have := hf.1 default
      have := hle hlt
      omega
    · omega

theorem strongRomanDominationNumber_of_unique [Unique V] (G : SimpleGraph V) (k : ℕ) :
    G.strongRomanDominationNumber k = (k + 1) / 2 := by
  apply le_antisymm
  · refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (f := fun _ ↦ (k + 1) / 2) ?_).trans_eq ?_
    · classical
      rw [isStrongRomanDomFunc_iff]
      exact ⟨fun _ ↦ by omega, fun u hu ↦ by omega⟩
    · simp
  · exact (G.romanKDominationNumber_of_unique k).symm.trans_le
      (G.romanKDominationNumber_le_strongRomanDominationNumber k)

/-- Positive witness for `IsStrongRomanDomFunc`: `![0, 2, 0, 1]` on `pathGraph 4` at `k = 2`. -/
theorem isStrongRomanDomFunc_pathGraph_four_witness :
    ∃ f : Fin 4 → ℕ, (pathGraph 4).IsStrongRomanDomFunc 2 f ∧ ∑ v, f v = 3 := by
  refine ⟨![0, 2, 0, 1], ?_, by decide⟩
  rw [isStrongRomanDomFunc_iff]
  refine ⟨fun v ↦ by fin_cases v <;> decide, fun u hu ↦ ?_⟩
  revert hu; fin_cases u <;> decide

/-- Negative witness separating `IsStrongRomanDomFunc` from `IsRomanDomFunc`: `![1, 1, 0, 1]` is a
`2`-RDF on `pathGraph 4` that fails to be a `2`-SRDF. -/
theorem exists_isRomanDomFunc_not_isStrongRomanDomFunc_witness :
    ∃ f : Fin 4 → ℕ, (pathGraph 4).IsRomanDomFunc 2 f ∧
      ¬ (pathGraph 4).IsStrongRomanDomFunc 2 f := by
  refine ⟨![1, 1, 0, 1], ?_, fun h ↦ ?_⟩
  · rw [isRomanDomFunc_iff]
    refine ⟨fun v ↦ by fin_cases v <;> decide, fun u hu ↦ ?_⟩
    revert hu; fin_cases u <;> decide
  · rw [isStrongRomanDomFunc_iff] at h
    exact absurd (h.2 2 (by decide)) (by decide)

end RomanNumbers

/-! ### 3. Strong Normalization and Comparison with Domination Number -/

section StrongNormalization

variable {V : Type*} [Fintype V]

/-- **Optimal $k$-SRDF Normalization**: every finite graph admits a $k$-SRDF realizing
`G.strongRomanDominationNumber k` that assigns no positive weight strictly less than `k / 2`
(every vertex has weight `0` or `≥ k / 2`). -/
theorem exists_isStrongRomanDomFunc_zero_or_two_mul_ge (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ v : V, f v = G.strongRomanDominationNumber k ∧
      ∀ v : V, f v = 0 ∨ k ≤ 2 * f v := by
  classical
  let M : ℕ := Fintype.card V * k + 1
  let score : (V → ℕ) → ℕ := fun f ↦
    (∑ v : V, f v) * M + ∑ v : V, if 2 * f v < k then f v else 0
  let S : Set ℕ := {s | ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ score f = s}
  have hS : S.Nonempty := ⟨_, fun _ ↦ k, G.isStrongRomanDomFunc_const k, rfl⟩
  obtain ⟨f, hf, hscore⟩ := Nat.sInf_mem hS
  have hsum_le_of : ∀ g : V → ℕ, G.IsStrongRomanDomFunc k g →
      ∑ v : V, f v ≤ ∑ v : V, g v := fun g hg ↦ by
    by_contra hlt_sum
    push Not at hlt_sum
    have hle : score f ≤ score g := hscore.symm ▸ Nat.sInf_le ⟨g, hg, rfl⟩
    have hlt : (∑ v : V, if 2 * g v < k then g v else 0) < M := by
      have h1 : (∑ v : V, if 2 * g v < k then g v else 0) ≤ ∑ _v : V, k :=
        Finset.sum_le_sum fun v _ ↦ by split_ifs <;> [exact hg.le v; exact Nat.zero_le k]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
      omega
    have hmul : (∑ v : V, g v + 1) * M ≤ (∑ v : V, f v) * M :=
      Nat.mul_le_mul_right M hlt_sum
    rw [Nat.add_mul, one_mul] at hmul
    dsimp [score] at hle
    omega
  have hsum : ∑ v : V, f v = G.strongRomanDominationNumber k := by
    obtain ⟨g, hg, hgs⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
    exact le_antisymm ((hsum_le_of g hg).trans_eq hgs)
      (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf)
  refine ⟨f, hf, hsum, fun x ↦ ?_⟩
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hx_pos, hx_lt⟩
  rw [isStrongRomanDomFunc_iff] at hf
  have hx_dom := hf.2 x hx_lt
  by_cases hex : ∃ y ∈ G.neighborFinset x, k < 2 * f y ∧ f y < k
  · obtain ⟨y, hy_mem, hy_gt, hy_lt⟩ := hex
    have hy_adj : G.Adj x y := (mem_neighborFinset _ _ _).mp hy_mem
    have hxy : x ≠ y := G.ne_of_adj hy_adj
    let f' : V → ℕ := Function.update (Function.update f y (f y + 1)) x (f x - 1)
    have hf'_le : ∀ v : V, f' v ≤ k := fun v ↦ by
      by_cases hvx : v = x
      · subst hvx
        simp only [f', Function.update_self]
        have := hf.1 v
        omega
      · by_cases hvy : v = y
        · subst hvy
          simp only [f', Function.update_of_ne hvx, Function.update_self]
          omega
        · simp only [f', Function.update_of_ne hvx, Function.update_of_ne hvy]
          exact hf.1 v
    have hf'_dom : G.IsStrongRomanDomFunc k f' := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨hf'_le, fun u hu ↦ ?_⟩
      have huy : u ≠ y := fun h ↦ by
        subst h
        simp only [f', Function.update_of_ne hxy.symm, Function.update_self] at hu
        omega
      by_cases hux : u = x
      · subst hux
        have hfx' : f' u = f u - 1 := by simp [f']
        have hsum_eq : ∑ v ∈ G.neighborFinset u, (if k < 2 * f' v then f' v else 0) =
            (∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0)) + 1 := by
          have hterm : ∀ v ∈ G.neighborFinset u,
              (if k < 2 * f' v then f' v else 0) =
                (if k < 2 * f v then f v else 0) + (if v = y then 1 else 0) := fun v hv ↦ by
            have hvu : v ≠ u := fun h ↦ by subst h; simp at hv
            by_cases hvy : v = y
            · subst hvy
              simp only [f', Function.update_of_ne hxy.symm, Function.update_self, ↓reduceIte,
                show k < 2 * (f v + 1) by omega, hy_gt]
            · simp [f', hvu, hvy]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hy_mem]
        rw [hfx', hsum_eq]
        omega
      · have hfu' : f' u = f u := by simp [f', hux, huy]
        rw [hfu'] at hu ⊢
        refine (hf.2 u hu).trans (Nat.add_le_add_left (Finset.sum_le_sum fun v _ ↦ ?_) _)
        by_cases hvx : v = x
        · subst hvx
          simp [f', show ¬ k < 2 * f v by omega]
        · by_cases hvy : v = y
          · subst hvy
            simp [f', hvx, hy_gt, show k < 2 * (f v + 1) by omega]
          · simp [f', hvx, hvy]
    have hsum_f' : ∑ v : V, f' v = ∑ v : V, f v := by
      have hx_pos' : 0 < f x := Nat.pos_of_ne_zero hx_pos
      have h1 : ∀ v : V, (Function.update f y (f y + 1)) v = f v + if v = y then 1 else 0 :=
        fun v ↦ by by_cases hvy : v = y <;> simp [hvy]
      have h2 : ∀ v : V, f' v + (if v = x then 1 else 0) =
          (Function.update f y (f y + 1)) v := fun v ↦ by
        by_cases hvx : v = x
        · subst hvx
          simp only [f', Function.update_self, ↓reduceIte, Function.update_of_ne hxy]
          omega
        · simp [f', hvx]
      have hs2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ h2 v
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs2
      have hs1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ h1 v
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs1
      simp only [Finset.mem_univ, ↓reduceIte] at hs1 hs2
      omega
    have hbad_lt : (∑ v : V, if 2 * f' v < k then f' v else 0) <
        ∑ v : V, if 2 * f v < k then f v else 0 := by
      have hx_not_le : ∀ v : V, v ≠ x →
          (if 2 * f' v < k then f' v else 0) = if 2 * f v < k then f v else 0 := fun v hvx ↦ by
        by_cases hvy : v = y
        · subst hvy
          simp [f', hvx, show ¬ 2 * (f v + 1) < k by omega, show ¬ 2 * f v < k by omega]
        · simp [f', hvx, hvy]
      have hx_term : (if 2 * f' x < k then f' x else 0) = f x - 1 := by
        simp [f', show 2 * (f x - 1) < k by omega]
      have hx_orig : (if 2 * f x < k then f x else 0) = f x := by simp [hx_lt]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ if 2 * f v < k then f v else 0)
          (Finset.mem_univ x)]
      have hrest : ∑ v ∈ Finset.univ.erase x, (if 2 * f' v < k then f' v else 0) =
          ∑ v ∈ Finset.univ.erase x, (if 2 * f v < k then f v else 0) :=
        Finset.sum_congr rfl fun v hv ↦ hx_not_le v (Finset.mem_erase.mp hv).1
      rw [hx_term, hx_orig, hrest]
      omega
    have hscore_lt : score f' < score f := by
      dsimp [score]
      rw [hsum_f']
      omega
    have hle : score f ≤ score f' := hscore.symm ▸ Nat.sInf_le ⟨f', hf'_dom, rfl⟩
    omega
  · push Not at hex
    have hhas : ∃ y ∈ G.neighborFinset x, k < 2 * f y := by
      by_contra hno
      push Not at hno
      have h0 : ∑ y ∈ G.neighborFinset x, (if k < 2 * f y then f y else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hle : ¬ k < 2 * f y := Nat.not_lt.mpr (hno y hy)
          simp [hle]
      omega
    obtain ⟨y, hy_mem, hy_gt⟩ := hhas
    have hy_k : f y = k := le_antisymm (hf.1 y) (hex y hy_mem hy_gt)
    let f' : V → ℕ := Function.update f x 0
    have hf'_dom : G.IsStrongRomanDomFunc k f' := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun v ↦ by by_cases hvx : v = x <;> simp [f', hvx, hf.1 v], fun u hu ↦ ?_⟩
      by_cases hux : u = x
      · subst hux
        have hyu : y ≠ u := fun h ↦ by subst h; simp at hy_mem
        have hfk : f' y = k := by simp [f', hyu, hy_k]
        have hkpos : 0 < k := by omega
        have hle_sum : k ≤ ∑ v ∈ G.neighborFinset u, (if k < 2 * f' v then f' v else 0) := by
          calc k = if k < 2 * f' y then f' y else 0 := by simp [hfk, show k < 2 * k by omega]
            _ ≤ ∑ v ∈ G.neighborFinset u, (if k < 2 * f' v then f' v else 0) :=
                Finset.single_le_sum (f := fun v ↦ if k < 2 * f' v then f' v else 0)
                  (fun _ _ ↦ Nat.zero_le _) hy_mem
        omega
      · have hfu' : f' u = f u := by simp [f', hux]
        rw [hfu'] at hu ⊢
        refine (hf.2 u hu).trans (Nat.add_le_add_left (Finset.sum_le_sum fun v _ ↦ ?_) _)
        by_cases hvx : v = x
        · subst hvx
          simp [f', show ¬ k < 2 * f v by omega]
        · simp [f', hvx]
    have hsum_lt : ∑ v : V, f' v < ∑ v : V, f v := by
      rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)]
      have hrest : ∑ v ∈ Finset.univ.erase x, f' v = ∑ v ∈ Finset.univ.erase x, f v :=
        Finset.sum_congr rfl fun v hv ↦ by simp [f', (Finset.mem_erase.mp hv).1]
      have hx0 : f' x = 0 := by simp [f']
      rw [hx0, hrest]
      omega
    exact absurd (hsum_le_of f' hf'_dom) (Nat.not_le_of_lt hsum_lt)

/-- **Comparison with Domination Number (lower bound)**:
`((k + 1) / 2) * G.dominationNumber ≤ G.strongRomanDominationNumber k`. -/
theorem mul_dominationNumber_le_strongRomanDominationNumber (G : SimpleGraph V) (k : ℕ) :
    (k + 1) / 2 * G.dominationNumber ≤ G.strongRomanDominationNumber k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨f, hf, hsum, hnorm⟩ := G.exists_isStrongRomanDomFunc_zero_or_two_mul_ge k
    let S : Finset V := Finset.univ.filter fun v : V ↦ 0 < f v
    have hdom : G.IsDominatingSet (S : Set V) := by
      rw [isDominatingSet_iff]
      intro u
      refine or_iff_not_imp_left.mpr fun hu ↦ ?_
      have hfu0 : f u = 0 := by simpa [S] using hu
      have hu_lt : 2 * f u < k := by omega
      rw [isStrongRomanDomFunc_iff] at hf
      have hd := hf.2 u hu_lt
      rw [hfu0, zero_add] at hd
      by_contra hno
      push Not at hno
      have hzero : ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hvS : v ∉ S := fun hm ↦ hno v hm ((mem_neighborFinset G u v).mp hv)
          have hfv0 : f v = 0 := by simpa [S] using hvS
          simp [hfv0]
      omega
    have hS_ge : G.dominationNumber ≤ S.card := dominationNumber_le_of_isDominatingSet hdom
    have hterm : ∀ v ∈ S, (k + 1) / 2 ≤ f v := fun v hv ↦ by
      have hvpos : 0 < f v := (Finset.mem_filter.mp hv).2
      rcases hnorm v with h0 | h2
      · omega
      · omega
    calc (k + 1) / 2 * G.dominationNumber
        ≤ (k + 1) / 2 * S.card := Nat.mul_le_mul_left _ hS_ge
      _ = ∑ _v ∈ S, (k + 1) / 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum hterm
      _ ≤ ∑ v : V, f v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = G.strongRomanDominationNumber k := hsum

/-- **Comparison with Domination Number (upper bound)**:
`G.strongRomanDominationNumber k ≤ k * G.dominationNumber`. -/
theorem strongRomanDominationNumber_le_mul_dominationNumber (G : SimpleGraph V) (k : ℕ) :
    G.strongRomanDominationNumber k ≤ k * G.dominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let f : V → ℕ := fun v ↦ if v ∈ S then k else 0
  have hf : G.IsStrongRomanDomFunc k f := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun v ↦ by dsimp [f]; split_ifs <;> omega, fun u hu ↦ ?_⟩
    have huS : u ∉ S := fun hm ↦ by simp [f, hm] at hu; omega
    obtain ⟨v, hvS, huv⟩ := (isDominatingSet_iff.mp hS u).resolve_left huS
    rw [Finset.mem_coe] at hvS
    have hk0 : 0 < k := by
      have hfu0 : f u = 0 := by simp [f, huS]
      omega
    have hfv : f v = k := by simp [f, hvS]
    calc k = if k < 2 * f v then f v else 0 := by simp [hfv, show k < 2 * k by omega]
      _ ≤ ∑ w ∈ G.neighborFinset u, (if k < 2 * f w then f w else 0) :=
          Finset.single_le_sum (f := fun w ↦ if k < 2 * f w then f w else 0)
            (fun _ _ ↦ Nat.zero_le _) ((mem_neighborFinset G u v).mpr huv)
      _ ≤ f u + ∑ w ∈ G.neighborFinset u, (if k < 2 * f w then f w else 0) := Nat.le_add_left _ _
  calc G.strongRomanDominationNumber k
      ≤ ∑ v : V, f v := strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf
    _ = k * S.card := by simp [f, mul_comm]
    _ = k * G.dominationNumber := by rw [hcard]

end StrongNormalization

/-! ### 4. Scaling Bounds for `γ_{ck}` and `γ_{ck+1}` -/

section ScalingBounds

variable {V : Type*} [Fintype V]

/-- Scaling any $k$-RDF by `c` yields a `(c * k)`-RDF. -/
theorem IsRomanDomFunc.smul {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsRomanDomFunc k f) (c : ℕ) :
    G.IsRomanDomFunc (c * k) (fun v ↦ c * f v) := by
  classical
  rw [isRomanDomFunc_iff] at hf ⊢
  refine ⟨fun v ↦ Nat.mul_le_mul_left c (hf.1 v), fun u hu ↦ ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at hu
  · have hu' : 2 * f u < k := by nlinarith
    calc c * k ≤ c * (f u + ∑ v ∈ G.neighborFinset u, f v) := Nat.mul_le_mul_left c (hf.2 u hu')
      _ = c * f u + ∑ v ∈ G.neighborFinset u, c * f v := by
          rw [mul_add, Finset.mul_sum]

/-- Scaling any $k$-SRDF by `c` yields a `(c * k)`-SRDF. -/
theorem IsStrongRomanDomFunc.smul {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsStrongRomanDomFunc k f) (c : ℕ) :
    G.IsStrongRomanDomFunc (c * k) (fun v ↦ c * f v) := by
  classical
  rw [isStrongRomanDomFunc_iff] at hf ⊢
  refine ⟨fun v ↦ Nat.mul_le_mul_left c (hf.1 v), fun u hu ↦ ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at hu
  · have hu' : 2 * f u < k := by nlinarith
    have hsum : c * ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) =
        ∑ v ∈ G.neighborFinset u, (if c * k < 2 * (c * f v) then c * f v else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcond : c * k < 2 * (c * f v) ↔ k < 2 * f v := by
        rw [show 2 * (c * f v) = c * (2 * f v) by ring]
        exact Nat.mul_lt_mul_left hc
      simp [hcond]
    calc c * k ≤ c * (f u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0)) :=
          Nat.mul_le_mul_left c (hf.2 u hu')
      _ = c * f u + ∑ v ∈ G.neighborFinset u, (if c * k < 2 * (c * f v) then c * f v else 0) := by
          rw [mul_add, hsum]

/-- Multiplicative upper bound:
`G.romanKDominationNumber (c * k) ≤ c * G.romanKDominationNumber k`. -/
theorem romanKDominationNumber_mul_le (G : SimpleGraph V) (c k : ℕ) :
    G.romanKDominationNumber (c * k) ≤ c * G.romanKDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
  calc G.romanKDominationNumber (c * k)
      ≤ ∑ v : V, c * f v := romanKDominationNumber_le_of_isRomanDomFunc (hf.smul c)
    _ = c * ∑ v : V, f v := by rw [← Finset.mul_sum]
    _ = c * G.romanKDominationNumber k := by rw [hsum]

/-- Multiplicative upper bound:
`G.strongRomanDominationNumber (c * k) ≤ c * G.strongRomanDominationNumber k`. -/
theorem strongRomanDominationNumber_mul_le (G : SimpleGraph V) (c k : ℕ) :
    G.strongRomanDominationNumber (c * k) ≤ c * G.strongRomanDominationNumber k := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
  calc G.strongRomanDominationNumber (c * k)
      ≤ ∑ v : V, c * f v := strongRomanDominationNumber_le_of_isStrongRomanDomFunc (hf.smul c)
    _ = c * ∑ v : V, f v := by rw [← Finset.mul_sum]
    _ = c * G.strongRomanDominationNumber k := by rw [hsum]

/-- `(c * k + 1)`-RDF bound from an optimal $k$-RDF `f` for positive `c, k`. -/
theorem romanKDominationNumber_mul_add_one_le (G : SimpleGraph V) {c k : ℕ} (hc : 1 ≤ c)
    (hk : 1 ≤ k) {f : V → ℕ} (hf : G.IsRomanDomFunc k f)
    (hsum : ∑ v : V, f v = G.romanKDominationNumber k) :
    G.romanKDominationNumber (c * k + 1) ≤
        c * G.romanKDominationNumber k + (Finset.univ.filter fun v : V ↦ 2 * f v ≤ k).card ∧
      c * G.romanKDominationNumber k + (Finset.univ.filter fun v : V ↦ 2 * f v ≤ k).card ≤
        c * G.romanKDominationNumber k + Fintype.card V := by
  classical
  let f' : V → ℕ := fun v ↦ if 2 * f v ≤ k then c * f v + 1 else c * f v
  have hf' : G.IsRomanDomFunc (c * k + 1) f' := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun v ↦ ?_, fun u hu ↦ ?_⟩
    · dsimp [f']
      split_ifs with hv
      · nlinarith
      · exact Nat.le_succ_of_le (Nat.mul_le_mul_left c (hf.le v))
    · have hu_lt : 2 * f u < k := by
        by_contra hge
        by_cases hv : 2 * f u ≤ k
        · have hfu : f' u = c * f u + 1 := by simp [f', hv]
          have h2 : 2 * f u = k := by omega
          rw [hfu] at hu
          nlinarith
        · have hfu : f' u = c * f u := by simp [f', hv]
          rw [hfu] at hu
          nlinarith
      have hfu' : f' u = c * f u + 1 := by simp [f', show 2 * f u ≤ k by omega]
      have hdom := (isRomanDomFunc_iff.mp hf).2 u hu_lt
      have hsub : ∑ v ∈ G.neighborFinset u, c * f v ≤ ∑ v ∈ G.neighborFinset u, f' v :=
        Finset.sum_le_sum fun v _ ↦ by dsimp [f']; split_ifs <;> omega
      calc c * k + 1 ≤ c * (f u + ∑ v ∈ G.neighborFinset u, f v) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left c hdom) 1
        _ = (c * f u + 1) + ∑ v ∈ G.neighborFinset u, c * f v := by
            rw [mul_add, Finset.mul_sum]; ring
        _ ≤ f' u + ∑ v ∈ G.neighborFinset u, f' v := by
            rw [← hfu']; exact Nat.add_le_add_left hsub _
  have hw : ∑ v : V, f' v =
      c * G.romanKDominationNumber k + (Finset.univ.filter fun v : V ↦ 2 * f v ≤ k).card := by
    have hsplit : ∀ v : V, f' v = c * f v + if 2 * f v ≤ k then 1 else 0 := fun v ↦ by
      dsimp [f']; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    rw [Finset.card_filter]
  refine ⟨(romanKDominationNumber_le_of_isRomanDomFunc hf').trans_eq hw, ?_⟩
  exact Nat.add_le_add_left (Finset.card_filter_le _ _) _

/-- `(c * k + 1)`-SRDF bound from an optimal $k$-SRDF `f` for positive `c, k`. -/
theorem strongRomanDominationNumber_mul_add_one_le (G : SimpleGraph V) {c k : ℕ} (hc : 1 ≤ c)
    (hk : 1 ≤ k) {f : V → ℕ} (hf : G.IsStrongRomanDomFunc k f)
    (hsum : ∑ v : V, f v = G.strongRomanDominationNumber k) :
    G.strongRomanDominationNumber (c * k + 1) ≤
        c * G.strongRomanDominationNumber k +
          (Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card) ∧
      c * G.strongRomanDominationNumber k +
          (Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card) ≤
        (c + 1) * G.strongRomanDominationNumber k := by
  classical
  let f' : V → ℕ := fun v ↦ if f v = 0 then 0 else c * f v + 1
  have hf' : G.IsStrongRomanDomFunc (c * k + 1) f' := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun v ↦ ?_, fun u hu ↦ ?_⟩
    · dsimp [f']
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left c (hf.le v)) 1
    · have hu_lt : 2 * f u < k := by
        by_cases h0 : f u = 0
        · omega
        · have : f' u = c * f u + 1 := by simp [f', h0]
          rw [this] at hu
          nlinarith
      have hdom := (isStrongRomanDomFunc_iff.mp hf).2 u hu_lt
      have hsub : ∀ v ∈ G.neighborFinset u,
          (if k < 2 * f v then c * f v + 1 else 0) ≤
            (if c * k + 1 < 2 * f' v then f' v else 0) := fun v _ ↦ by
        by_cases hv : k < 2 * f v
        · have hv0 : f v ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hv; exact Nat.not_lt_zero k hv
          have hfv' : f' v = c * f v + 1 := by simp [f', hv0]
          have hv' : c * k + 1 < 2 * (c * f v + 1) := by nlinarith
          simp [hv, hfv', hv']
        · simp [hv]
      have hterm_plus : (if f u = 0 then 0 else 1) +
          ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then 1 else 0) ≥ 1 := by
        by_cases h0 : f u = 0
        · have hne : ∃ v ∈ G.neighborFinset u, k < 2 * f v := by
            by_contra hno
            push Not at hno
            have hz : ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) = 0 :=
              Finset.sum_eq_zero fun v hv ↦ by simp [Nat.not_lt.mpr (hno v hv)]
            rw [h0, zero_add, hz] at hdom
            omega
          obtain ⟨v, hv, hlt⟩ := hne
          calc 1 = if k < 2 * f v then 1 else 0 := by simp [hlt]
            _ ≤ ∑ w ∈ G.neighborFinset u, (if k < 2 * f w then 1 else 0) :=
                Finset.single_le_sum (f := fun w ↦ if k < 2 * f w then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) hv
            _ ≤ _ := Nat.le_add_left _ _
        · simp [h0]
      have hsum_split : ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then c * f v + 1 else 0) =
          c * ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) +
            ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      have hfu_eq : f' u = c * f u + if f u = 0 then 0 else 1 := by
        dsimp [f']; split_ifs with h0 <;> simp [h0]
      calc c * k + 1
          ≤ c * (f u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left c hdom) 1
        _ ≤ (c * f u + if f u = 0 then 0 else 1) +
              (c * ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then f v else 0) +
                ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then 1 else 0)) := by
              rw [mul_add]; linarith
        _ = f' u + ∑ v ∈ G.neighborFinset u, (if k < 2 * f v then c * f v + 1 else 0) := by
              rw [hfu_eq, hsum_split]
        _ ≤ f' u + ∑ v ∈ G.neighborFinset u, (if c * k + 1 < 2 * f' v then f' v else 0) :=
              Nat.add_le_add_left (Finset.sum_le_sum hsub) _
  have hcomp : Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card =
      (Finset.univ.filter fun v : V ↦ f v ≠ 0).card := by
    have hcf := Finset.card_filter_add_card_filter_not (p := fun v : V ↦ f v = 0)
      (s := (Finset.univ : Finset V))
    rw [Finset.card_univ] at hcf
    change (Finset.univ.filter fun v : V ↦ f v = 0).card +
      (Finset.univ.filter fun v : V ↦ f v ≠ 0).card = Fintype.card V at hcf
    omega
  have hw : ∑ v : V, f' v = c * G.strongRomanDominationNumber k +
      (Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card) := by
    have hsplit : ∀ v : V, f' v = c * f v + if f v ≠ 0 then 1 else 0 := fun v ↦ by
      dsimp [f']; split_ifs with h1 <;> simp [h1]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcomp]
    rw [Finset.card_filter]
  have hle_sum : (Finset.univ.filter fun v : V ↦ f v ≠ 0).card ≤ ∑ v : V, f v := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun v _ ↦ by by_cases hv : f v = 0 <;> simp [hv]; omega
  refine ⟨(strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf').trans_eq hw, ?_⟩
  rw [hcomp, ← hsum]
  calc c * ∑ v : V, f v + (Finset.univ.filter fun v : V ↦ f v ≠ 0).card
      ≤ c * ∑ v : V, f v + ∑ v : V, f v := Nat.add_le_add_left hle_sum _
    _ = (c + 1) * ∑ v : V, f v := by ring

end ScalingBounds

end SimpleGraph
