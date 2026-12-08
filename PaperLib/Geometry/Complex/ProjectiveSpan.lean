/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import TauCeti.Geometry.Manifold.Projectivization.Map

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Projective Span Dimension, Coordinate Hyperplanes, and Holomorphic Span Invariance

This module provides foundations under standard Lean axioms for linear spans of subsets of
projective space,
coordinate hyperplanes, openness of span-rank lower bounds along hyperplane sections, and
connected-open invariance of the projective linear span under holomorphic maps:

1. **Projective span dimension and coordinate hyperplanes (`Projectivization`)**:
   - `Projectivization.spanFinrank`: the linear dimension (`Module.finrank`) of
     `(Subspace.span S).submodule`.
   - `Projectivization.Subspace.projDim`, `Projectivization.spanProjDim`: projective dimension
     `finrank - 1` with `@[simp, grind =]` API, monotonicity, and guarded
     `N ≤ Subspace.projDim L ↔ N + 1 ≤ Module.finrank K L.submodule` and
     `N ≤ spanProjDim S ↔ N + 1 ≤ spanFinrank S`.
   - `Projectivization.le_spanFinrank_image_iff`: finite linear-independence characterization of
     `k ≤ spanFinrank (f '' S)` via pointwise lifts.
   - `Projectivization.hyperplane`: coordinate hyperplane `{[v] | ∑ i, a i * v i = 0}` with
     `submodule_hyperplane`, `mem_hyperplane_iff`, `hyperplane_smul`, `hyperplane_eq_top_iff`,
     `finrank_submodule_hyperplane`, and `projDim_hyperplane`.
2. **Openness and connected-open span invariance**:
   - `Projectivization.Subspace.isClosed_coe`: closedness of projective subspaces in finite
     dimensions.
   - `Projectivization.isOpen_hyperplane_spanFinrank_ge`: openness of the hyperplane locus where
     `((hyperplane p.rep : Set _) ∩ U).Nonempty` and
     `k ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))` for continuous `f` on open `U`.
   - `Projectivization.span_image_eq_of_isOpen_of_isPreconnected` and
     `Projectivization.spanFinrank_image_eq_of_isOpen_of_isPreconnected`: invariance of the
     projective linear span on arbitrary nonempty open subsets of a connected open domain for
     holomorphic maps, together with `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

* `Projectivization.spanFinrank`, `Projectivization.Subspace.projDim`,
  `Projectivization.spanProjDim`, `Projectivization.Subspace.le_projDim_iff`,
  `Projectivization.le_spanProjDim_iff`, `Projectivization.le_spanFinrank_image_iff`,
  `Projectivization.hyperplane`, `Projectivization.finrank_submodule_hyperplane`,
  `Projectivization.projDim_hyperplane`, `Projectivization.Subspace.isClosed_coe`.
* `Projectivization.isOpen_hyperplane_spanFinrank_ge`,
  `Projectivization.image_subset_of_isOpen_of_isPreconnected`,
  `Projectivization.span_image_eq_of_isOpen_of_isPreconnected`,
  `Projectivization.spanFinrank_image_eq_of_isOpen_of_isPreconnected`.
* Non-vacuity and sharpness witnesses: `Projectivization.exists_spanFinrank_witnesses`,
  `Projectivization.exists_hyperplane_witness`,
  `Projectivization.exists_isOpen_hyperplane_spanFinrank_ge_witness`,
  `Projectivization.exists_span_image_eq_witness`,
  `Projectivization.exists_span_image_ne_of_not_isPreconnected`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace Projectivization

/-! ### 1. Projective span dimension and coordinate hyperplanes -/

section SpanDim

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The linear dimension (`Module.finrank`) of the underlying submodule of `Subspace.span S`. -/
noncomputable def spanFinrank (S : Set (ℙ K V)) : ℕ :=
  Module.finrank K (Subspace.span S).submodule

/-- Definitional unfolding of `Projectivization.spanFinrank`. -/
theorem spanFinrank_def (S : Set (ℙ K V)) :
    spanFinrank S = Module.finrank K (Subspace.span S).submodule := rfl

/-- The projective dimension of a projective subspace `L`, defined as `finrank K L.submodule - 1`
(returning `0` on `⊥` and singletons). -/
noncomputable def Subspace.projDim (L : Subspace K V) : ℕ :=
  Module.finrank K L.submodule - 1

/-- Definitional unfolding of `Projectivization.Subspace.projDim`. -/
theorem Subspace.projDim_def (L : Subspace K V) :
    Subspace.projDim L = Module.finrank K L.submodule - 1 := rfl

/-- The projective dimension of the projective span of `S`. -/
noncomputable def spanProjDim (S : Set (ℙ K V)) : ℕ :=
  Subspace.projDim (Subspace.span S)

/-- Definitional unfolding of `Projectivization.spanProjDim`. -/
theorem spanProjDim_def (S : Set (ℙ K V)) :
    spanProjDim S = Subspace.projDim (Subspace.span S) := rfl

/-- `spanFinrank` of the empty set is `0`. -/
@[simp, grind =] theorem spanFinrank_empty :
    spanFinrank (∅ : Set (ℙ K V)) = 0 := by
  rw [spanFinrank_def, Subspace.span_empty, Subspace.submodule.map_bot, finrank_bot]

/-- `spanFinrank` of a singleton `{p}` is `1`. -/
@[simp, grind =] theorem spanFinrank_singleton (p : ℙ K V) :
    spanFinrank ({p} : Set (ℙ K V)) = 1 := by
  rw [spanFinrank_def, Subspace.submodule_span_singleton, Projectivization.finrank_submodule]

/-- `Subspace.projDim ⊥ = 0`. -/
@[simp, grind =] theorem Subspace.projDim_bot :
    Subspace.projDim (⊥ : Subspace K V) = 0 := by
  rw [Subspace.projDim_def, Subspace.submodule.map_bot, finrank_bot]

/-- `Subspace.projDim ⊤ = Module.finrank K V - 1`. -/
@[simp, grind =] theorem Subspace.projDim_top :
    Subspace.projDim (⊤ : Subspace K V) = Module.finrank K V - 1 := by
  rw [Subspace.projDim_def, Subspace.submodule.map_top, finrank_top]

/-- `spanProjDim` of the empty set is `0`. -/
@[simp, grind =] theorem spanProjDim_empty :
    spanProjDim (∅ : Set (ℙ K V)) = 0 := by
  rw [spanProjDim_def, Subspace.span_empty, Subspace.projDim_bot]

/-- `spanProjDim` of a singleton is `0`. -/
@[simp, grind =] theorem spanProjDim_singleton (p : ℙ K V) :
    spanProjDim ({p} : Set (ℙ K V)) = 0 := by
  rw [spanProjDim_def, Subspace.projDim_def, ← spanFinrank_def, spanFinrank_singleton]

/-- `spanFinrank` of `Set.univ` is `Module.finrank K V`. -/
@[simp, grind =] theorem spanFinrank_univ :
    spanFinrank (Set.univ : Set (ℙ K V)) = Module.finrank K V := by
  rw [spanFinrank_def, Subspace.span_univ, Subspace.submodule.map_top, finrank_top]

/-- `spanProjDim` of `Set.univ` is `Module.finrank K V - 1`. -/
@[simp, grind =] theorem spanProjDim_univ :
    spanProjDim (Set.univ : Set (ℙ K V)) = Module.finrank K V - 1 := by
  rw [spanProjDim_def, Subspace.span_univ, Subspace.projDim_top]

/-- `Subspace.projDim` is monotone under subspace inclusion when `V` is finite-dimensional. -/
theorem Subspace.projDim_mono [FiniteDimensional K V]
    {L₁ L₂ : Subspace K V} (h : L₁ ≤ L₂) :
    Subspace.projDim L₁ ≤ Subspace.projDim L₂ := by
  rw [Subspace.projDim_def, Subspace.projDim_def]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (Subspace.submodule.monotone h)) 1

/-- Equivalence `N ≤ Subspace.projDim L ↔ N + 1 ≤ Module.finrank K L.submodule` for
`L ≠ ⊥`. -/
theorem Subspace.le_projDim_iff [FiniteDimensional K V]
    {L : Subspace K V} (hL : L ≠ ⊥) (N : ℕ) :
    N ≤ Subspace.projDim L ↔ N + 1 ≤ Module.finrank K L.submodule := by
  have hsub : L.submodule ≠ ⊥ := fun h ↦
    hL (Subspace.submodule.injective (h.trans Subspace.submodule.map_bot.symm))
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
  have h1 : 1 ≤ Module.finrank K L.submodule := (finrank_span_singleton hv0).symm.trans_le
    (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)))
  rw [Subspace.projDim_def]; omega

/-- `spanFinrank` is monotone under set inclusion when `V` is finite-dimensional. -/
theorem spanFinrank_mono [FiniteDimensional K V] {S T : Set (ℙ K V)} (hST : S ⊆ T) :
    spanFinrank S ≤ spanFinrank T := by
  rw [spanFinrank_def, spanFinrank_def]
  exact Submodule.finrank_mono (Subspace.submodule.monotone (Subspace.span_le_span hST))

/-- `spanFinrank S` is bounded above by `Module.finrank K V` when `V` is finite-dimensional. -/
theorem spanFinrank_le_finrank [FiniteDimensional K V] (S : Set (ℙ K V)) :
    spanFinrank S ≤ Module.finrank K V := by
  simpa [spanFinrank_univ] using spanFinrank_mono (Set.subset_univ S)

/-- `spanProjDim` is monotone under set inclusion when `V` is finite-dimensional. -/
theorem spanProjDim_mono [FiniteDimensional K V] {S T : Set (ℙ K V)} (hST : S ⊆ T) :
    spanProjDim S ≤ spanProjDim T :=
  Nat.sub_le_sub_right (spanFinrank_mono hST) 1

/-- If `S` is nonempty and `V` is finite-dimensional, then `1 ≤ spanFinrank S`. -/
theorem one_le_spanFinrank_of_nonempty [FiniteDimensional K V] {S : Set (ℙ K V)}
    (hS : S.Nonempty) : 1 ≤ spanFinrank S := by
  obtain ⟨p, hp⟩ := hS
  simpa [spanFinrank_singleton] using spanFinrank_mono (Set.singleton_subset_iff.mpr hp)

/-- When `V` is finite-dimensional, `spanFinrank S = 0` iff `S = ∅`. -/
@[simp, grind =] theorem spanFinrank_eq_zero_iff [FiniteDimensional K V] {S : Set (ℙ K V)} :
    spanFinrank S = 0 ↔ S = ∅ :=
  ⟨fun h ↦ by_contra fun hne ↦ by
    have := one_le_spanFinrank_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne); omega,
   fun h ↦ by simp [h]⟩

/-- Guarded relation `N ≤ spanProjDim S ↔ N + 1 ≤ spanFinrank S` for nonempty `S`. -/
theorem le_spanProjDim_iff [FiniteDimensional K V] {S : Set (ℙ K V)} (hS : S.Nonempty) (N : ℕ) :
    N ≤ spanProjDim S ↔ N + 1 ≤ spanFinrank S := by
  have h1 := one_le_spanFinrank_of_nonempty hS
  rw [spanProjDim_def, Subspace.projDim_def, ← spanFinrank_def]; omega

/-- Extract `k` indices from a family `g : α → V` whose span has `Module.finrank K ≥ k` so that
`fun i ↦ g (s i)` is linearly independent. -/
theorem exists_linearIndependent_comp_of_le_finrank_span
    {α : Type*} {g : α → V} {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range g))) :
    ∃ s : Fin k → α, LinearIndependent K (fun i ↦ g (s i)) := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  choose c hc using fun i : Fin k ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (v i).2
  let T : Finset α := Finset.univ.biUnion fun i ↦ (c i).support
  have hle_T : Submodule.span K (Set.range fun i : Fin k ↦ (v i : V)) ≤
      Submodule.span K (g '' (T : Set α)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
    change (v i : V) ∈ Submodule.span K (g '' (T : Set α))
    rw [← hc i]
    exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩, rfl⟩
  have hv_amb : LinearIndependent K (fun i : Fin k ↦ (v i : V)) :=
    hv.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have _ : Module.Finite K (Submodule.span K (g '' (T : Set α))) :=
    Module.Finite.span_of_finite K (T.finite_toSet.image g)
  have hk_T : k ≤ Module.finrank K (Submodule.span K (g '' (T : Set α))) := by
    have h1 : k = Module.finrank K (Submodule.span K (Set.range fun i : Fin k ↦ (v i : V))) := by
      rw [finrank_span_eq_card hv_amb, Fintype.card_fin]
    exact h1 ▸ Submodule.finrank_mono hle_T
  obtain ⟨B, hBT, hBsp, hBli⟩ := exists_linearIndependent K (g '' (T : Set α))
  have hB_fin : B.Finite := (T.finite_toSet.image g).subset hBT
  let Bf : Finset V := hB_fin.toFinset
  have hBf_li : LinearIndependent K (fun x : Bf ↦ (x : V)) :=
    hBli.comp (fun x : Bf ↦ (⟨x.1, hB_fin.mem_toFinset.mp x.2⟩ : B))
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h)
  have hk_Bf : k ≤ Bf.card := by
    have h1 : Module.finrank K (Submodule.span K (Bf : Set V)) = Bf.card := by
      have hr : (Bf : Set V) = Set.range (fun x : Bf ↦ (x : V)) := by ext y; simp
      rw [hr, finrank_span_eq_card hBf_li, Fintype.card_coe]
    have h2 : Submodule.span K (Bf : Set V) = Submodule.span K (g '' (T : Set α)) := by
      simpa [Bf, hB_fin.coe_toFinset] using hBsp
    rwa [← h1, h2]
  obtain ⟨tf, htf_sub, htf_card⟩ := Bf.exists_subset_card_eq hk_Bf
  have htf_li : LinearIndependent K (fun x : tf ↦ (x : V)) :=
    hBf_li.comp (fun x : tf ↦ (⟨x.1, htf_sub x.2⟩ : Bf))
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h)
  let e : Fin k ≃ tf := (Finset.equivFinOfCardEq htf_card).symm
  have hmem (i : Fin k) : (e i : V) ∈ g '' (T : Set α) :=
    hBT (hB_fin.mem_toFinset.mp (htf_sub (e i).2))
  choose s _ hs_eq using hmem
  exact ⟨s, by convert htf_li.comp e e.injective using 1; ext i; exact hs_eq i⟩

/-- For any map `f : α → ℙ K V`, set `S : Set α`, and lifts `lift : S → V` spanning
`(f x).submodule` on `x ∈ S`, `k ≤ spanFinrank (f '' S)` holds iff there exist `k` points
`s : Fin k → S` whose lifts are `K`-linearly independent. -/
theorem le_spanFinrank_image_iff [FiniteDimensional K V] {α : Type*}
    (f : α → ℙ K V) (S : Set α) (lift : S → V)
    (hlift : ∀ x : S, (K ∙ lift x) = (f x.1).submodule) (k : ℕ) :
    k ≤ spanFinrank (f '' S) ↔
      ∃ s : Fin k → S, LinearIndependent K (fun i ↦ lift (s i)) := by
  have hsub : (Subspace.span (f '' S)).submodule =
      Submodule.span K (Set.range fun x : S ↦ lift x) := by
    rw [Subspace.submodule_span, Submodule.span_eq_iSup_of_singleton_spans,
      iSup_image, iSup_range, iSup_subtype]
    exact iSup_congr fun a ↦ iSup_congr fun ha ↦ (hlift ⟨a, ha⟩).symm
  rw [spanFinrank_def, hsub]
  refine ⟨exists_linearIndependent_comp_of_le_finrank_span, fun ⟨s, hs⟩ ↦ ?_⟩
  calc
    k = Module.finrank K (Submodule.span K (Set.range fun i ↦ lift (s i))) := by
      rw [finrank_span_eq_card hs, Fintype.card_fin]
    _ ≤ Module.finrank K (Submodule.span K (Set.range fun x : S ↦ lift x)) :=
      Submodule.finrank_mono
        (Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨s i, rfl⟩))

end SpanDim

section Hyperplane

variable {K : Type*} [Field K] {n : ℕ}

/-- The projective hyperplane `{[v] | ∑ i, a i * v i = 0}` in `ℙ K (Fin (n + 1) → K)`
determined by homogeneous coefficients `a : Fin (n + 1) → K`. -/
noncomputable def hyperplane (a : Fin (n + 1) → K) : Subspace K (Fin (n + 1) → K) :=
  (LinearMap.ker (Fintype.linearCombination K (fun i : Fin (n + 1) ↦
    (LinearMap.proj i : (Fin (n + 1) → K) →ₗ[K] K)) a)).projectivization

/-- Definitional unfolding of `Projectivization.hyperplane`. -/
theorem hyperplane_def (a : Fin (n + 1) → K) :
    hyperplane a = (LinearMap.ker (Fintype.linearCombination K (fun i : Fin (n + 1) ↦
      (LinearMap.proj i : (Fin (n + 1) → K) →ₗ[K] K)) a)).projectivization := rfl

private lemma fintype_linearCombination_proj_apply (a v : Fin (n + 1) → K) :
    Fintype.linearCombination K (fun i : Fin (n + 1) ↦
      (LinearMap.proj i : (Fin (n + 1) → K) →ₗ[K] K)) a v = ∑ i, a i * v i := by
  simp [Fintype.linearCombination_apply, smul_eq_mul]

/-- The underlying `K`-submodule of `hyperplane a` is the kernel of `v ↦ ∑ i, a i * v i`. -/
@[simp, grind =] theorem submodule_hyperplane (a : Fin (n + 1) → K) :
    (hyperplane a).submodule = LinearMap.ker (Fintype.linearCombination K (fun i : Fin (n + 1) ↦
      (LinearMap.proj i : (Fin (n + 1) → K) →ₗ[K] K)) a) := by
  rw [hyperplane_def, Subspace.submodule.apply_symm_apply]

/-- Homogeneous-coordinate characterization of membership in `hyperplane a`. -/
@[simp, grind =] theorem mem_hyperplane_iff {a v : Fin (n + 1) → K} (hv : v ≠ 0) :
    mk K v hv ∈ hyperplane a ↔ ∑ i, a i * v i = 0 := by
  rw [hyperplane_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    fintype_linearCombination_proj_apply]

/-- A point `p` lies in `hyperplane a` iff `∑ i, a i * p.rep i = 0`. -/
theorem rep_mem_hyperplane_iff {a : Fin (n + 1) → K} (p : ℙ K (Fin (n + 1) → K)) :
    p ∈ hyperplane a ↔ ∑ i, a i * p.rep i = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_hyperplane_iff p.rep_ne_zero

/-- Scaling the coefficient vector `a` by a nonzero scalar preserves `hyperplane a`. -/
theorem hyperplane_smul {a : Fin (n + 1) → K} {c : K} (hc : c ≠ 0) :
    hyperplane (c • a) = hyperplane a := by
  apply SetLike.ext
  intro p
  induction p using ind with | h v hv =>
  rw [mem_hyperplane_iff, mem_hyperplane_iff]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_eq_zero,
    or_iff_right hc]

/-- When `a ≠ 0`, `hyperplane a` has linear dimension `n` (`projDim = n - 1`). -/
theorem finrank_submodule_hyperplane {a : Fin (n + 1) → K} (ha : a ≠ 0) :
    Module.finrank K (hyperplane a).submodule = n := by
  let φ : (Fin (n + 1) → K) →ₗ[K] K := Fintype.linearCombination K (fun i : Fin (n + 1) ↦
    (LinearMap.proj i : (Fin (n + 1) → K) →ₗ[K] K)) a
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  have hsurj : Function.Surjective φ := fun y ↦ ⟨Pi.single j (y / a j), by
    simp only [φ, fintype_linearCombination_proj_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp [mul_div_cancel₀ _ haj]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrk
  rw [submodule_hyperplane]
  change Module.finrank K (LinearMap.ker φ) = n
  omega

/-- The zero coefficient vector defines the whole projective space `⊤`. -/
@[simp, grind =] theorem hyperplane_zero :
    hyperplane (0 : Fin (n + 1) → K) = ⊤ := by
  apply Subspace.submodule.injective
  rw [submodule_hyperplane, Subspace.submodule.map_top]; ext; simp

/-- When `a ≠ 0`, `hyperplane a` is a proper subspace (`hyperplane a ≠ ⊤`). -/
theorem hyperplane_ne_top {a : Fin (n + 1) → K} (ha : a ≠ 0) : hyperplane a ≠ ⊤ := by
  intro htop; have h1 := finrank_submodule_hyperplane ha
  rw [htop, Subspace.submodule.map_top, finrank_top, Module.finrank_fin_fun] at h1; omega

/-- `hyperplane a = ⊤` iff `a = 0`. -/
@[simp, grind =] theorem hyperplane_eq_top_iff (a : Fin (n + 1) → K) :
    hyperplane a = ⊤ ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ hyperplane_ne_top ha h, fun h ↦ by simp [h]⟩

/-- When `a ≠ 0`, `hyperplane a` has projective dimension `n - 1`. -/
theorem projDim_hyperplane {a : Fin (n + 1) → K} (ha : a ≠ 0) :
    Subspace.projDim (hyperplane a) = n - 1 := by
  rw [Subspace.projDim_def, finrank_submodule_hyperplane ha]

end Hyperplane

section Topology

/-- Every projective subspace `L : Subspace ℂ V` of a finite-dimensional normed complex vector
space `V` is closed in `ℙ ℂ V`. -/
theorem Subspace.isClosed_coe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (L : Subspace ℂ V) :
    IsClosed (L : Set (ℙ ℂ V)) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have hpre : mk' ℂ ⁻¹' (L : Set (ℙ ℂ V)) = Subtype.val ⁻¹' (L.submodule : Set V) := by
    ext v; simp [(Subspace.mem_submodule_iff L v.2).symm]
  rw [hpre]
  exact L.submodule.isClosed_of_finiteDimensional.preimage continuous_subtype_val

private noncomputable def ins1 {M : ℕ} (j : Fin (M + 1)) (z : Fin M → ℂ) :
    Fin (M + 1) → ℂ :=
  Fin.insertNth (α := fun _ ↦ ℂ) j 1 z

private lemma ins1_ne_zero {M : ℕ} (j : Fin (M + 1)) (z : Fin M → ℂ) : ins1 j z ≠ 0 :=
  Fin.insertNth_one_ne_zero j z

private noncomputable def stdLift {M : ℕ} (y : ℙ ℂ (Fin (M + 1) → ℂ)) :
    Fin (M + 1) → ℂ :=
  let j := (exists_mem_affineOpen y).choose
  ins1 j (affineChart j y)

private lemma mk_ins1_affineChart {M : ℕ} {y : ℙ ℂ (Fin (M + 1) → ℂ)}
    {j : Fin (M + 1)} (hj : y ∈ affineOpen j) :
    mk ℂ (ins1 j (affineChart j y)) (ins1_ne_zero j _) = y := by
  dsimp only [ins1]; rw [← affineChart_symm_apply]
  exact (affineChart j).left_inv (by simpa using hj)

private lemma span_stdLift {M : ℕ} (y : ℙ ℂ (Fin (M + 1) → ℂ)) :
    (ℂ ∙ stdLift y) = y.submodule := by
  dsimp only [stdLift]
  conv_rhs => rw [← mk_ins1_affineChart (exists_mem_affineOpen y).choose_spec, submodule_mk]

private lemma stdLift_eq_unit_smul_ins1 {M : ℕ} (y : ℙ ℂ (Fin (M + 1) → ℂ))
    {j : Fin (M + 1)} (hj : y ∈ affineOpen j) :
    ∃ c : ℂˣ, stdLift y = c • ins1 j (affineChart j y) := by
  have h1 := mk_ins1_affineChart hj
  have h2 : mk ℂ (stdLift y) (ins1_ne_zero _ _) = y :=
    mk_ins1_affineChart (exists_mem_affineOpen y).choose_spec
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp (h2.trans h1.symm)
  exact ⟨c, hc.symm⟩

private lemma isOpen_lift_preimage {n : ℕ} {W : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hW : IsOpen W) :
    IsOpen {v : Fin (n + 1) → ℂ | ∃ hv : v ≠ 0, mk ℂ v hv ∈ W} := by
  have h1 :
      IsOpen (Subtype.val '' ((mk' ℂ : {v : Fin (n + 1) → ℂ // v ≠ 0} → _) ⁻¹' W)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
      (hW.preimage (continuous_mk' (K := ℂ)))
  convert h1 using 1; ext v; simp [mk'_eq_mk]

private noncomputable def perturbPoint {n : ℕ} (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (w : Fin (n + 1) → ℂ) (b : {b : Fin (n + 1) → ℂ // b ≠ 0}) : Fin (n + 1) → ℂ :=
  (∑ l, b.1 l * w l) • q.rep - (∑ l, b.1 l * q.rep l) • w

private lemma continuous_perturbPoint {n : ℕ} (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (w : Fin (n + 1) → ℂ) : Continuous (perturbPoint q w) := by
  have hlin (v : Fin (n + 1) → ℂ) :
      Continuous fun b : {b : Fin (n + 1) → ℂ // b ≠ 0} ↦ ∑ l, b.1 l * v l :=
    continuous_finsetSum Finset.univ fun l _ ↦
      ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
  exact ((hlin w).smul continuous_const).sub ((hlin q.rep).smul continuous_const)

private lemma perturbPoint_orth {n : ℕ} (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (w : Fin (n + 1) → ℂ) (b : {b : Fin (n + 1) → ℂ // b ≠ 0}) :
    ∑ l, b.1 l * perturbPoint q w b l = 0 := by
  simp only [perturbPoint, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  have h1 (c : ℂ) (v : Fin (n + 1) → ℂ) :
      ∑ x, b.1 x * (c * v x) = c * ∑ x, b.1 x * v x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h1, mul_comm, sub_self]

private lemma perturbPoint_mk_at {n : ℕ} {a : {a : Fin (n + 1) → ℂ // a ≠ 0}}
    {q : ℙ ℂ (Fin (n + 1) → ℂ)} (hq : q ∈ hyperplane a.1) {w : Fin (n + 1) → ℂ}
    (hwa : ∑ l, a.1 l * w l ≠ 0) :
    ∃ hne : perturbPoint q w a ≠ 0, mk ℂ (perturbPoint q w a) hne = q := by
  have hat : perturbPoint q w a = (∑ l, a.1 l * w l) • q.rep := by
    simp [perturbPoint, (rep_mem_hyperplane_iff q).mp hq]
  have hne : perturbPoint q w a ≠ 0 := by rw [hat]; exact smul_ne_zero hwa q.rep_ne_zero
  refine ⟨hne, ?_⟩; conv_rhs => rw [← q.mk_rep]
  exact (mk_eq_mk_iff' ℂ _ _ hne q.rep_ne_zero).mpr ⟨_, hat.symm⟩

private lemma eventually_perturbPoint_mem {n : ℕ} {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hU : IsOpen U) {a : {a : Fin (n + 1) → ℂ // a ≠ 0}} {q : ℙ ℂ (Fin (n + 1) → ℂ)}
    (hqH : q ∈ hyperplane a.1) (hqU : q ∈ U) {w : Fin (n + 1) → ℂ}
    (hwa : ∑ l, a.1 l * w l ≠ 0) :
    ∀ᶠ b in 𝓝 a,
      ∃ hne : perturbPoint q w b ≠ 0, mk ℂ (perturbPoint q w b) hne ∈ U := by
  obtain ⟨hne, hmk⟩ := perturbPoint_mk_at hqH hwa
  exact ((isOpen_lift_preimage hU).preimage (continuous_perturbPoint q w)).mem_nhds
    ⟨hne, by rwa [hmk]⟩

private lemma continuousAt_perturbPoint_lift {n M : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)} (hf : ContinuousOn f U)
    {a : {a : Fin (n + 1) → ℂ // a ≠ 0}} (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (hqH : q ∈ hyperplane a.1) (hqU : q ∈ U) (w : Fin (n + 1) → ℂ)
    (hwa : ∑ l, a.1 l * w l ≠ 0) (j : Fin (M + 1)) (hsj : f q ∈ affineOpen j) :
    ContinuousAt (fun b : {b : Fin (n + 1) → ℂ // b ≠ 0} ↦
      if h : perturbPoint q w b ≠ 0 then
        ins1 j (affineChart j (f (mk ℂ (perturbPoint q w b) h)))
      else 0) a := by
  classical
  obtain ⟨hne_a, hmk_a⟩ := perturbPoint_mk_at hqH hwa
  have hne_ev : ∀ᶠ b in 𝓝 a, perturbPoint q w b ≠ 0 :=
    (isOpen_ne.preimage (continuous_perturbPoint q w)).mem_nhds hne_a
  let liftPhi :
      {b : Fin (n + 1) → ℂ // b ≠ 0} → {v : Fin (n + 1) → ℂ // v ≠ 0} := fun b ↦
    if h : perturbPoint q w b ≠ 0 then ⟨perturbPoint q w b, h⟩
    else ⟨perturbPoint q w a, hne_a⟩
  have hliftPhi_at : liftPhi a = ⟨perturbPoint q w a, hne_a⟩ := by simp [liftPhi, hne_a]
  have hliftPhi_cont : ContinuousAt liftPhi a := by
    rw [ContinuousAt, tendsto_subtype_rng, hliftPhi_at]
    exact (continuous_perturbPoint q w).continuousAt.congr'
      (by filter_upwards [hne_ev] with b hb; simp [liftPhi, hb])
  have hcont_vec : ContinuousAt (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} ↦
      ins1 j (affineChart j (f (mk' ℂ v)))) ⟨perturbPoint q w a, hne_a⟩ := by
    have hfc : ContinuousAt f (mk' ℂ ⟨perturbPoint q w a, hne_a⟩) :=
      (hf _ (by simpa [mk'_eq_mk, hmk_a] using hqU)).continuousAt
        (hU.mem_nhds (by simpa [mk'_eq_mk, hmk_a] using hqU))
    have hc : ContinuousAt (affineChart j) (f (mk' ℂ ⟨perturbPoint q w a, hne_a⟩)) :=
      ((continuousOn_affineChart j) _ (by simpa [mk'_eq_mk, hmk_a] using hsj)).continuousAt
        ((isOpen_affineOpen j).mem_nhds (by simpa [mk'_eq_mk, hmk_a] using hsj))
    have h1 : ContinuousAt (ins1 j) (affineChart j (f (mk' ℂ ⟨perturbPoint q w a, hne_a⟩))) :=
      ((continuous_const (y := (1 : ℂ))).finInsertNth
        (A := fun _ ↦ ℂ) j continuous_id).continuousAt
    exact ((h1.comp hc).comp hfc).comp (continuous_mk' (K := ℂ)).continuousAt
  rw [hliftPhi_at.symm] at hcont_vec
  exact (hcont_vec.comp hliftPhi_cont).congr (by
    filter_upwards [hne_ev] with b hb; simp [liftPhi, hb, mk'_eq_mk])

private lemma spanFinrank_ge_of_perturbPoint {n M k : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    {b : {b : Fin (n + 1) → ℂ // b ≠ 0}}
    {q : Fin k → ℙ ℂ (Fin (n + 1) → ℂ)} {w : Fin k → Fin (n + 1) → ℂ}
    {jdx : Fin k → Fin (M + 1)}
    (hb_ne : ∀ r : Fin k, perturbPoint (q r) (w r) b ≠ 0)
    (hq_mem : ∀ r : Fin k, mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r) ∈ U)
    (hj_mem : ∀ r : Fin k,
      f (mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r)) ∈ affineOpen (jdx r))
    (hli : LinearIndependent ℂ (fun r : Fin k ↦ ins1 (jdx r)
      (affineChart (jdx r) (f (mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r)))))) :
    k ≤ spanFinrank (f '' ((hyperplane b.1 : Set _) ∩ U)) := by
  let S' : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (hyperplane b.1 : Set _) ∩ U
  have hle_sub : Submodule.span ℂ (Set.range fun r : Fin k ↦ ins1 (jdx r)
      (affineChart (jdx r) (f (mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r))))) ≤
      (Subspace.span (f '' S')).submodule := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨r, rfl⟩
    have hs'_mem : mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r) ∈ S' :=
      ⟨(mem_hyperplane_iff (hb_ne r)).mpr (perturbPoint_orth (q r) (w r) b), hq_mem r⟩
    have hmem_span :
        f (mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r)) ∈ Subspace.span (f '' S') :=
      Subspace.subset_span _ ⟨_, hs'_mem, rfl⟩
    rw [← mk_ins1_affineChart (hj_mem r)] at hmem_span
    exact (Subspace.mem_submodule_iff (Subspace.span (f '' S'))
      (ins1_ne_zero (jdx r) _)).mpr hmem_span
  calc
    k = Module.finrank ℂ (Submodule.span ℂ (Set.range fun r : Fin k ↦ ins1 (jdx r)
          (affineChart (jdx r) (f (mk ℂ (perturbPoint (q r) (w r) b) (hb_ne r)))))) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ spanFinrank (f '' S') := by
      rw [spanFinrank_def]; exact Submodule.finrank_mono hle_sub

private lemma eventually_li_perturb {n M k : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)} (hf : ContinuousOn f U)
    {a : {a : Fin (n + 1) → ℂ // a ≠ 0}} (q : Fin k → ℙ ℂ (Fin (n + 1) → ℂ))
    (hqH : ∀ r, q r ∈ hyperplane a.1) (hqU : ∀ r, q r ∈ U)
    (w₀ : Fin (n + 1) → ℂ) (hw₀a : ∑ l, a.1 l * w₀ l ≠ 0)
    (jdx : Fin k → Fin (M + 1)) (hsj : ∀ r, f (q r) ∈ affineOpen (jdx r))
    (hli_orig : LinearIndependent ℂ (fun r : Fin k ↦
      ins1 (jdx r) (affineChart (jdx r) (f (q r))))) :
    ∀ᶠ b in 𝓝 a, ∀ (hb : ∀ r : Fin k, perturbPoint (q r) w₀ b ≠ 0),
      LinearIndependent ℂ (fun r : Fin k ↦ ins1 (jdx r)
        (affineChart (jdx r) (f (mk ℂ (perturbPoint (q r) w₀ b) (hb r))))) := by
  classical
  let ψ : {b : Fin (n + 1) → ℂ // b ≠ 0} → Fin k → Fin (M + 1) → ℂ := fun b r ↦
    if h : perturbPoint (q r) w₀ b ≠ 0 then
      ins1 (jdx r) (affineChart (jdx r) (f (mk ℂ (perturbPoint (q r) w₀ b) h)))
    else 0
  have hψ_cont : ContinuousAt ψ a := continuousAt_pi.mpr fun r ↦
    continuousAt_perturbPoint_lift hU hf (q r) (hqH r) (hqU r) w₀ hw₀a (jdx r) (hsj r)
  have hψ_a : ψ a = fun r ↦ ins1 (jdx r) (affineChart (jdx r) (f (q r))) := by
    ext r l; obtain ⟨hne_a, hmk_a⟩ := perturbPoint_mk_at (hqH r) hw₀a; simp [ψ, hne_a, hmk_a]
  have hli_ev : ∀ᶠ b in 𝓝 a, LinearIndependent ℂ (ψ b) :=
    hψ_cont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds (hψ_a ▸ hli_orig))
  filter_upwards [hli_ev] with b hb_li hb
  convert hb_li using 1; ext r l; simp [ψ, hb r]

private lemma eventually_perturb_mem_open {n M : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)} (hf : ContinuousOn f U)
    {a : {a : Fin (n + 1) → ℂ // a ≠ 0}} (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (hqH : q ∈ hyperplane a.1) (hqU : q ∈ U) (w₀ : Fin (n + 1) → ℂ)
    (hw₀a : ∑ l, a.1 l * w₀ l ≠ 0) (j : Fin (M + 1)) (hj : f q ∈ affineOpen j) :
    ∀ᶠ b in 𝓝 a, ∃ hne : perturbPoint q w₀ b ≠ 0,
      mk ℂ (perturbPoint q w₀ b) hne ∈ U ∧
      f (mk ℂ (perturbPoint q w₀ b) hne) ∈ affineOpen j :=
  eventually_perturbPoint_mem (hf.isOpen_inter_preimage hU (isOpen_affineOpen j))
    hqH ⟨hqU, hj⟩ hw₀a

private lemma isOpen_spanFinrank_ge_nhds_aux {n M k : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)} (hf : ContinuousOn f U)
    (a : {a : Fin (n + 1) → ℂ // a ≠ 0}) (q₀ : ℙ ℂ (Fin (n + 1) → ℂ))
    (hq₀H : q₀ ∈ hyperplane a.1) (hq₀U : q₀ ∈ U)
    (w₀ : Fin (n + 1) → ℂ) (hw₀a : ∑ l, a.1 l * w₀ l ≠ 0)
    (s : Fin k → ↑((hyperplane a.1 : Set _) ∩ U)) (jdx : Fin k → Fin (M + 1))
    (hsj : ∀ r, f (s r).1 ∈ affineOpen (jdx r))
    (hli_orig : LinearIndependent ℂ (fun r : Fin k ↦
      ins1 (jdx r) (affineChart (jdx r) (f (s r).1)))) :
    ∀ᶠ b in 𝓝 a, ((hyperplane b.1 : Set _) ∩ U).Nonempty ∧
      k ≤ spanFinrank (f '' ((hyperplane b.1 : Set _) ∩ U)) := by
  have hnhds_q₀ := eventually_perturbPoint_mem hU hq₀H hq₀U hw₀a
  have hnhds_all : ∀ᶠ b in 𝓝 a, ∀ r : Fin k, ∃ hne : perturbPoint (s r).1 w₀ b ≠ 0,
      mk ℂ (perturbPoint (s r).1 w₀ b) hne ∈ U ∧
      f (mk ℂ (perturbPoint (s r).1 w₀ b) hne) ∈ affineOpen (jdx r) :=
    eventually_all.mpr fun r ↦ eventually_perturb_mem_open hU hf (s r).1
      (s r).2.1 (s r).2.2 w₀ hw₀a (jdx r) (hsj r)
  have hnhds_li := eventually_li_perturb hU hf (fun r ↦ (s r).1)
    (fun r ↦ (s r).2.1) (fun r ↦ (s r).2.2) w₀ hw₀a jdx hsj hli_orig
  filter_upwards [hnhds_q₀, hnhds_all, hnhds_li] with b hb₀ hr_all hli_b
  refine ⟨⟨mk ℂ (perturbPoint q₀ w₀ b) hb₀.1,
    (mem_hyperplane_iff hb₀.1).mpr (perturbPoint_orth q₀ w₀ b), hb₀.2⟩,
    spanFinrank_ge_of_perturbPoint (fun r ↦ (hr_all r).1) (fun r ↦ (hr_all r).2.1)
      (fun r ↦ (hr_all r).2.2) (hli_b (fun r ↦ (hr_all r).1))⟩

private lemma exists_stdLift_linearIndependent {n M k : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    {a : {a : Fin (n + 1) → ℂ // a ≠ 0}}
    (hk : k ≤ spanFinrank (f '' ((hyperplane a.1 : Set _) ∩ U))) :
    ∃ (s : Fin k → ↑((hyperplane a.1 : Set _) ∩ U)) (jdx : Fin k → Fin (M + 1)),
      (∀ r, f (s r).1 ∈ affineOpen (jdx r)) ∧
      LinearIndependent ℂ (fun r : Fin k ↦ ins1 (jdx r) (affineChart (jdx r) (f (s r).1))) := by
  classical
  let S : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (hyperplane a.1 : Set _) ∩ U
  have hk' : k ≤ spanFinrank (f '' S) := hk
  obtain ⟨s, hs⟩ := (le_spanFinrank_image_iff f S (fun x ↦ stdLift (f x.1))
    (fun x ↦ span_stdLift (f x.1)) k).mp hk'
  choose jdx hsj using fun r : Fin k ↦ exists_mem_affineOpen (f (s r).1)
  choose cr hcr using fun r : Fin k ↦ stdLift_eq_unit_smul_ins1 (f (s r).1) (hsj r)
  refine ⟨s, jdx, hsj, ?_⟩
  have heq : (fun r : Fin k ↦ ins1 (jdx r) (affineChart (jdx r) (f (s r).1))) =
      fun r ↦ (cr r)⁻¹ • stdLift (f (s r).1) := funext fun r ↦ by rw [hcr r, inv_smul_smul]
  rw [heq]; exact hs.units_smul (fun r ↦ (cr r)⁻¹)

private lemma isOpen_spanFinrank_ge_nhds {n M : ℕ} {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hU : IsOpen U) {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : ContinuousOn f U) (k : ℕ) (a : {a : Fin (n + 1) → ℂ // a ≠ 0})
    (hq₀ : ((hyperplane a.1 : Set _) ∩ U).Nonempty)
    (hk : k ≤ spanFinrank (f '' ((hyperplane a.1 : Set _) ∩ U))) :
    ∀ᶠ b in 𝓝 a, ((hyperplane b.1 : Set _) ∩ U).Nonempty ∧
      k ≤ spanFinrank (f '' ((hyperplane b.1 : Set _) ∩ U)) := by
  rcases hq₀ with ⟨q₀, hq₀H, hq₀U⟩
  obtain ⟨s, jdx, hsj, hli_orig⟩ := exists_stdLift_linearIndependent hk
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp a.2
  let w₀ : Fin (n + 1) → ℂ := Pi.single l₀ 1
  have hw₀a : ∑ l, a.1 l * w₀ l ≠ 0 := by
    rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ by simp [w₀, Pi.single_eq_of_ne hl]) (by simp)]
    simpa [w₀] using hl₀
  exact isOpen_spanFinrank_ge_nhds_aux hU hf a q₀ hq₀H hq₀U w₀ hw₀a s jdx hsj hli_orig

/-- For any open set `U ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` and continuous map `f` on `U`, the set of
hyperplane directions `p` meeting `U` with
`k ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))` is open in
`ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem isOpen_hyperplane_spanFinrank_ge {n M : ℕ} {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hU : IsOpen U) {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : ContinuousOn f U) (k : ℕ) :
    IsOpen {p : ℙ ℂ (Fin (n + 1) → ℂ) |
      ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
      k ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))} := by
  have hpre : mk' ℂ ⁻¹' {p : ℙ ℂ (Fin (n + 1) → ℂ) |
      ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
      k ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))} =
      {a : {a : Fin (n + 1) → ℂ // a ≠ 0} |
        ((hyperplane a.1 : Set _) ∩ U).Nonempty ∧
        k ≤ spanFinrank (f '' ((hyperplane a.1 : Set _) ∩ U))} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mk'_eq_mk]
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ a.1 a.2
    rw [show hyperplane (mk ℂ a.1 a.2).rep = hyperplane a.1 by
      rw [← hc, Units.smul_def, hyperplane_smul (Units.ne_zero c)]]
  rw [← isQuotientMap_mk'.isOpen_preimage, hpre, isOpen_iff_mem_nhds]
  rintro a ⟨hq₀, hk⟩
  exact isOpen_spanFinrank_ge_nhds hU hf k a hq₀ hk

end Topology

/-! ### 2. Connected-open span invariance for holomorphic projective maps -/

section SpanInvariance

/-- If `U` is open and preconnected, `f` is holomorphic on `U`, and `f '' B ⊆ L` for a nonempty
open `B ⊆ U` and projective subspace `L`, then `f '' U ⊆ L`. -/
theorem image_subset_of_isOpen_of_isPreconnected {n M : ℕ}
    {U B : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hB : IsOpen B) (hBne : B.Nonempty) (hBU : B ⊆ U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    {L : Subspace ℂ (Fin (M + 1) → ℂ)} (hBL : f '' B ⊆ L) :
    f '' U ⊆ L := by
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf_omega : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) ω f U :=
    hf.contMDiffOn hU
  let S : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := interior (f ⁻¹' (L : Set _) ∩ U)
  have hS_open : IsOpen S := isOpen_interior
  have hB_sub_S : B ⊆ S :=
    interior_maximal (Set.subset_inter (fun x hx ↦ hBL ⟨x, hx, rfl⟩) hBU) hB
  obtain ⟨x₀, hx₀B⟩ := hBne
  have hcl : closure S ∩ U ⊆ S := by
    rintro y ⟨hyS, hyU⟩
    obtain ⟨j, hj⟩ := exists_mem_affineOpen (f y)
    obtain ⟨i, hi⟩ := exists_mem_affineOpen y
    have hdom_open : IsOpen ((U ∩ f ⁻¹' affineOpen j) ∩ affineOpen i) :=
      (hf_cont.isOpen_inter_preimage hU (isOpen_affineOpen j)).inter (isOpen_affineOpen i)
    let W₀ : Set (Fin n → ℂ) :=
      (affineChart i) '' ((U ∩ f ⁻¹' affineOpen j) ∩ affineOpen i)
    have hW₀_open : IsOpen W₀ := by
      have h1 :
          W₀ = (affineChart i).symm ⁻¹' ((U ∩ f ⁻¹' affineOpen j) ∩ affineOpen i) := by
        ext z; simp only [W₀, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ by
            rwa [← hxz, (affineChart i).left_inv (by simpa using hx.2)],
          fun hz ↦ ⟨(affineChart i).symm z, hz, (affineChart i).right_inv (by simp)⟩⟩
      exact h1 ▸ hdom_open.preimage (continuous_affineChart_symm i)
    obtain ⟨W, ⟨hW_open, hyW, hW_conn⟩, hWW₀⟩ :=
      (LocallyConnectedSpace.open_connected_basis (affineChart i y)).mem_iff.1
        (hW₀_open.mem_nhds ⟨y, ⟨⟨hyU, hj⟩, hi⟩, rfl⟩)
    let V : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (affineChart i).symm '' W
    have hV_sub : V ⊆ (U ∩ f ⁻¹' affineOpen j) ∩ affineOpen i := by
      rintro _ ⟨z, hzW, rfl⟩; obtain ⟨x, hx, hxz⟩ := hWW₀ hzW
      rwa [← hxz, (affineChart i).left_inv (by simpa using hx.2)]
    have hV_eq_pre : V = affineOpen i ∩ affineChart i ⁻¹' W := by
      ext x; simp only [V, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨z, hzW, hzx⟩ ↦ ⟨hzx ▸ by simp, hzx ▸ by simpa using hzW⟩,
        fun ⟨hi', hxW⟩ ↦
          ⟨affineChart i x, hxW, (affineChart i).left_inv (by simpa using hi')⟩⟩
    have hV_isOpen : IsOpen V := hV_eq_pre ▸
      (continuousOn_affineChart i).isOpen_inter_preimage (isOpen_affineOpen i) hW_open
    obtain ⟨z₀, hz₀V, hz₀S⟩ :=
      mem_closure_iff.mp hyS V hV_isOpen (hV_eq_pre ▸ ⟨hi, hyW⟩)
    let F : (Fin n → ℂ) → (Fin (M + 1) → ℂ) := fun z ↦
      ins1 j (affineChart j (f ((affineChart i).symm z)))
    have hF_omega : AnalyticOnNhd ℂ F W := by
      have h1 : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) ω
          (affineChart j ∘ f ∘ (affineChart i).symm) W := fun z hzW ↦ by
        have hz_sub := hV_sub ⟨z, hzW, rfl⟩
        exact (((contMDiffOn_affineChart j ω).contMDiffAt
            ((isOpen_affineOpen j).mem_nhds hz_sub.1.2)).comp z
          ((hf_omega.contMDiffAt (hU.mem_nhds hz_sub.1.1)).comp z
            (contMDiff_affineChart_symm i ω).contMDiffAt)).contMDiffWithinAt
      have h1_an : AnalyticOnNhd ℂ (affineChart j ∘ f ∘ (affineChart i).symm) W :=
        DifferentiableOn.analyticOnNhd_of_finiteDimensional
          (fun z hzW ↦ ((h1 z hzW).mdifferentiableWithinAt (by simp)).differentiableWithinAt)
          hW_open
      let Lins : (Fin M → ℂ) →L[ℂ] (Fin (M + 1) → ℂ) :=
        { toFun := fun u ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (0 : ℂ) u
          map_add' := fun u v ↦ by ext k; refine Fin.succAboveCases j ?_ ?_ k <;> simp
          map_smul' := fun c u ↦ by ext k; refine Fin.succAboveCases j ?_ ?_ k <;> simp
          cont := continuous_pi fun k ↦ Fin.succAboveCases j (by simpa using continuous_const)
            (fun l ↦ by simpa using continuous_apply l) k }
      have hlin_eq : (fun u : Fin M → ℂ ↦ ins1 j u) =
          fun u ↦ Lins u + Pi.single j (1 : ℂ) := by
        ext u k; refine Fin.succAboveCases j ?_ (fun l ↦ ?_) k <;> simp [ins1, Lins]
      intro z hzW
      change AnalyticAt ℂ (fun w ↦ ins1 j ((affineChart j ∘ f ∘ (affineChart i).symm) w)) z
      simp_rw [hlin_eq]
      exact ((Lins.analyticAt _).add analyticAt_const).comp (h1_an z hzW)
    have hV_sub_L : V ⊆ f ⁻¹' (L : Set _) ∩ U := by
      rintro _ ⟨z, hzW, rfl⟩
      have hx_sub := hV_sub ⟨z, hzW, rfl⟩
      refine ⟨?_, hx_sub.1.1⟩
      have hmk_F : mk ℂ (F z) (ins1_ne_zero j _) = f ((affineChart i).symm z) :=
        mk_ins1_affineChart hx_sub.1.2
      change f ((affineChart i).symm z) ∈ L
      rw [← hmk_F, ← Subspace.mem_submodule_iff L (ins1_ne_zero j _),
        ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := L.submodule),
        Submodule.mem_dualCoannihilator]
      intro φ hφ
      have hvan : ∀ᶠ w in 𝓝 (affineChart i z₀), φ (F w) = 0 := by
        have hz₀_pre : (affineChart i).symm (affineChart i z₀) = z₀ :=
          (affineChart i).left_inv (by simpa using (hV_sub hz₀V).2)
        have hev : ∀ᶠ w in 𝓝 (affineChart i z₀), (affineChart i).symm w ∈ S ∩ V :=
          (continuous_affineChart_symm i).continuousAt.preimage_mem_nhds
            (by simpa [hz₀_pre] using (hS_open.inter hV_isOpen).mem_nhds ⟨hz₀S, hz₀V⟩)
        filter_upwards [hev] with w ⟨hwS, hwV⟩
        have hmk_Fw : mk ℂ (F w) (ins1_ne_zero j _) = f ((affineChart i).symm w) :=
          mk_ins1_affineChart (hV_sub hwV).1.2
        exact (Submodule.mem_dualAnnihilator φ).mp hφ (F w)
          ((Subspace.mem_submodule_iff L (ins1_ne_zero j _)).mpr
            (hmk_Fw.symm ▸ (interior_subset hwS).1))
      have hφF : AnalyticOnNhd ℂ (fun w ↦ φ (F w)) W := fun w hw ↦
        (ContinuousLinearMap.analyticAt ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
          (F w)).comp (hF_omega w hw)
      exact hφF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hW_conn.isPreconnected
        (hV_eq_pre ▸ hz₀V).2 hvan hzW
    exact (interior_maximal hV_sub_L hV_isOpen) (hV_eq_pre ▸ ⟨hi, hyW⟩)
  have hU_sub_S : U ⊆ S :=
    hUc.subset_of_closure_inter_subset hS_open ⟨x₀, hBU hx₀B, hB_sub_S hx₀B⟩ hcl
  rintro _ ⟨x, hxU, rfl⟩; exact (interior_subset (hU_sub_S hxU)).1

/-- **Connected-open span invariance**: if `U ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is open and
preconnected, `f` is holomorphic on `U`, and `B ⊆ U` is nonempty open, then
`Subspace.span (f '' B) = Subspace.span (f '' U)`. -/
theorem span_image_eq_of_isOpen_of_isPreconnected {n M : ℕ}
    {U B : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hB : IsOpen B) (hBne : B.Nonempty) (hBU : B ⊆ U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U) :
    Subspace.span (f '' B) = Subspace.span (f '' U) := by
  refine le_antisymm (Subspace.span_le_span (Set.image_mono hBU)) ?_
  rw [Subspace.span_le_subspace_iff]
  exact image_subset_of_isOpen_of_isPreconnected hU hUc hB hBne hBU hf (Subspace.subset_span _)

/-- Connected-open invariance of `spanFinrank (f '' B) = spanFinrank (f '' U)` for holomorphic
maps. -/
theorem spanFinrank_image_eq_of_isOpen_of_isPreconnected {n M : ℕ}
    {U B : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hB : IsOpen B) (hBne : B.Nonempty) (hBU : B ⊆ U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U) :
    spanFinrank (f '' B) = spanFinrank (f '' U) := by
  rw [spanFinrank_def, spanFinrank_def,
    span_image_eq_of_isOpen_of_isPreconnected hU hUc hB hBne hBU hf]

end SpanInvariance

/-! ### 3. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma e20 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by simpa using congr_fun h 0

private lemma e21 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by simpa using congr_fun h 1

private lemma e30 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ by simpa using congr_fun h 0

private lemma e31 : (![0, 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ by simpa using congr_fun h 1

private lemma e32 : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ by simpa using congr_fun h 2

private lemma two_le_spanFinrank_of_li {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Set (ℙ ℂ V)) {v : Fin 2 → V}
    (hv : LinearIndependent ℂ v) (hmem : ∀ i, ∃ hne : v i ≠ 0, mk ℂ (v i) hne ∈ S) :
    2 ≤ spanFinrank S := by
  have hsub : Submodule.span ℂ (Set.range v) ≤ (Subspace.span S).submodule := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
    obtain ⟨hne, hi⟩ := hmem i
    exact (Subspace.mem_submodule_iff _ hne).mpr (Subspace.subset_span _ hi)
  rw [spanFinrank_def, ← Fintype.card_fin 2, ← finrank_span_eq_card hv]
  exact Submodule.finrank_mono hsub

private lemma fin2_li_of_coords {n : ℕ} {v : Fin 2 → Fin n → ℂ} (i₀ i₁ : Fin n)
    (h00 : v 0 i₀ = 1) (h01 : v 0 i₁ = 0) (h11 : v 1 i₁ = 1) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have ha := congr_fun hc i₀; have hb := congr_fun hc i₁
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, h00, h01, h11, mul_one, mul_zero, zero_add] at ha hb
  have hc0 : c 0 = 0 := by simpa [hb] using ha
  fin_cases i <;> assumption

private lemma fin2_pair_spanFinrank :
    spanFinrank ({mk ℂ ![1, 0] e20, mk ℂ ![0, 1] e21} : Set (ℙ ℂ (Fin 2 → ℂ))) = 2 := by
  have hv_li := fin2_li_of_coords (v := ![ ![1, 0], ![0, 1] ]) 0 1 (by simp) (by simp) (by simp)
  have hge := two_le_spanFinrank_of_li ({mk ℂ ![1, 0] e20, mk ℂ ![0, 1] e21}) hv_li
    (fun | 0 => ⟨e20, by simp⟩ | 1 => ⟨e21, by simp⟩)
  have hle := spanFinrank_le_finrank
    ({mk ℂ ![1, 0] e20, mk ℂ ![0, 1] e21} : Set (ℙ ℂ (Fin 2 → ℂ)))
  rw [Module.finrank_fin_fun] at hle; omega

/-- Positive and negative `[Nontrivial]` witnesses for `spanFinrank` and `spanProjDim`, plus
sharpness of `S.Nonempty` in `le_spanProjDim_iff`. -/
theorem exists_spanFinrank_witnesses :
    (∃ S : Set (ℙ ℂ (Fin 2 → ℂ)),
      S.Nonempty ∧ spanFinrank S = 2 ∧ spanProjDim S = 1) ∧
    (∃ S : Set (ℙ ℂ (Fin 2 → ℂ)), S.Nonempty ∧ ¬ 2 ≤ spanFinrank S) ∧
    (0 ≤ spanProjDim (∅ : Set (ℙ ℂ (Fin 2 → ℂ))) ∧
      ¬ 1 ≤ spanFinrank (∅ : Set (ℙ ℂ (Fin 2 → ℂ)))) := by
  refine ⟨⟨{mk ℂ ![1, 0] e20, mk ℂ ![0, 1] e21},
    ⟨mk ℂ ![1, 0] e20, by simp⟩, fin2_pair_spanFinrank, ?_⟩,
    ⟨{mk ℂ ![1, 0] e20}, Set.singleton_nonempty _, by simp⟩, by simp⟩
  rw [spanProjDim_def, Subspace.projDim_def, ← spanFinrank_def, fin2_pair_spanFinrank]

/-- Positive, negative, and sharpness witnesses for `hyperplane` in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem exists_hyperplane_witness :
    let a : Fin 3 → ℂ := ![1, 0, 0]
    (∃ p : ℙ ℂ (Fin 3 → ℂ), p ∈ hyperplane a) ∧
    (∃ p : ℙ ℂ (Fin 3 → ℂ), p ∉ hyperplane a) ∧
    Module.finrank ℂ (hyperplane a).submodule = 2 ∧ Subspace.projDim (hyperplane a) = 1 ∧
    Module.finrank ℂ (hyperplane (0 : Fin 3 → ℂ)).submodule = 3 := by
  intro a
  refine ⟨⟨mk ℂ ![0, 1, 0] e31, by rw [mem_hyperplane_iff]; simp [a, Fin.sum_univ_three]⟩,
    ⟨mk ℂ ![1, 0, 0] e30, by rw [mem_hyperplane_iff]; simp [a, Fin.sum_univ_three]⟩,
    finrank_submodule_hyperplane e30, projDim_hyperplane e30, ?_⟩
  rw [hyperplane_zero, Subspace.submodule.map_top, finrank_top, Module.finrank_fin_fun]

/-- Non-vacuity and threshold witness for `isOpen_hyperplane_spanFinrank_ge` on
`ℙ ℂ (Fin 3 → ℂ)`. -/
theorem exists_isOpen_hyperplane_spanFinrank_ge_witness :
    let S₂ := {p : ℙ ℂ (Fin 3 → ℂ) |
      ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ).Nonempty ∧
      2 ≤ spanFinrank (id '' ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ))}
    let S₃ := {p : ℙ ℂ (Fin 3 → ℂ) |
      ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ).Nonempty ∧
      3 ≤ spanFinrank (id '' ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ))}
    IsOpen S₂ ∧ S₂.Nonempty ∧ S₃ = ∅ := by
  refine ⟨isOpen_hyperplane_spanFinrank_ge isOpen_univ continuousOn_id 2, ?_, ?_⟩
  · let p₀ : ℙ ℂ (Fin 3 → ℂ) := mk ℂ ![1, 0, 0] e30
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ ![1, 0, 0] e30
    have hhyp : hyperplane p₀.rep = hyperplane ![1, 0, 0] := by
      rw [← hc, Units.smul_def, hyperplane_smul (Units.ne_zero c)]
    have hq₁ : mk ℂ ![0, 1, 0] e31 ∈ hyperplane p₀.rep := by
      rw [hhyp, mem_hyperplane_iff]; simp [Fin.sum_univ_three]
    have hq₂ : mk ℂ ![0, 0, 1] e32 ∈ hyperplane p₀.rep := by
      rw [hhyp, mem_hyperplane_iff]; simp [Fin.sum_univ_three]
    have hv_li := fin2_li_of_coords (v := ![ ![0, 1, 0], ![0, 0, 1] ]) 1 2
      (by simp) (by simp) (by simp)
    refine ⟨p₀, ⟨mk ℂ ![0, 1, 0] e31, hq₁, trivial⟩,
      two_le_spanFinrank_of_li _ hv_li (fun
        | 0 => ⟨e31, ⟨_, ⟨hq₁, trivial⟩, rfl⟩⟩
        | 1 => ⟨e32, ⟨_, ⟨hq₂, trivial⟩, rfl⟩⟩)⟩
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]; intro _ h3
    have hle :
        spanFinrank (id '' ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ)) ≤
        Module.finrank ℂ (hyperplane p.rep).submodule := by
      rw [spanFinrank_def]; refine Submodule.finrank_mono (Subspace.submodule.monotone ?_)
      rw [Subspace.span_le_subspace_iff]; rintro x ⟨y, ⟨hy, _⟩, rfl⟩; exact hy
    rw [finrank_submodule_hyperplane p.rep_ne_zero] at hle; omega

/-- Active positive `[Nontrivial]` witness for `span_image_eq_of_isOpen_of_isPreconnected` on
`ℙ ℂ (Fin 2 → ℂ)` (`id` on `affineOpen 0 ⊂ Set.univ` already has `spanFinrank = 2`). -/
theorem exists_span_image_eq_witness :
    ∃ (U B : Set (ℙ ℂ (Fin 2 → ℂ)))
      (f : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)),
      IsOpen U ∧ IsPreconnected U ∧ IsOpen B ∧ B.Nonempty ∧ B ⊆ U ∧
      MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) f U ∧
      Subspace.span (f '' B) = Subspace.span (f '' U) ∧ spanFinrank (f '' B) = 2 := by
  let B : Set (ℙ ℂ (Fin 2 → ℂ)) := affineOpen (0 : Fin 2)
  have hBne : B.Nonempty := ⟨(affineChart (0 : Fin 2)).symm 0, by simp [B]⟩
  refine ⟨Set.univ, B, id, isOpen_univ, isPreconnected_univ, isOpen_affineOpen 0, hBne,
    Set.subset_univ _, mdifferentiableOn_id,
    span_image_eq_of_isOpen_of_isPreconnected isOpen_univ isPreconnected_univ
      (isOpen_affineOpen 0) hBne (Set.subset_univ _) mdifferentiableOn_id, ?_⟩
  have hle := spanFinrank_le_finrank (id '' B); rw [Module.finrank_fin_fun] at hle
  let z₁ : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
  let v : Fin 2 → Fin 2 → ℂ := ![ins1 (0 : Fin 2) 0, ins1 (0 : Fin 2) z₁]
  have hv_li := fin2_li_of_coords (v := v) 0 1
    (by simp [v, ins1]) (by simp [v, ins1]) (by simp [v, ins1, z₁])
  have hge := two_le_spanFinrank_of_li (id '' B) hv_li (fun
    | 0 => ⟨ins1_ne_zero 0 _, ⟨(affineChart (0 : Fin 2)).symm 0, by simp [B],
        by simp [v, ins1, affineChart_symm_apply]⟩⟩
    | 1 => ⟨ins1_ne_zero 0 _, ⟨(affineChart (0 : Fin 2)).symm z₁, by simp [B],
        by simp [v, ins1, affineChart_symm_apply]⟩⟩)
  omega

private noncomputable def chart0Ball (z : Fin 1 → ℂ) : Set (ℙ ℂ (Fin 2 → ℂ)) :=
  (affineChart (0 : Fin 2)).symm '' Metric.ball z 1

private lemma isOpen_chart0Ball (z : Fin 1 → ℂ) : IsOpen (chart0Ball z) := by
  have h1 : chart0Ball z = (affineOpen (0 : Fin 2) : Set (ℙ ℂ (Fin 2 → ℂ))) ∩
      affineChart (0 : Fin 2) ⁻¹' Metric.ball z 1 := by
    ext x; simp only [chart0Ball, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ by simp, hwx ▸ by simpa using hw⟩,
      fun ⟨hx, hxW⟩ ↦
        ⟨affineChart 0 x, hxW, (affineChart 0).left_inv (by simpa using hx)⟩⟩
  rw [h1]
  exact (continuousOn_affineChart 0).isOpen_inter_preimage (isOpen_affineOpen 0) Metric.isOpen_ball

private lemma nonempty_chart0Ball (z : Fin 1 → ℂ) : (chart0Ball z).Nonempty :=
  ⟨_, ⟨z, Metric.mem_ball_self zero_lt_one, rfl⟩⟩

/-- Sharpness witness showing `IsPreconnected U` cannot be dropped from
`span_image_eq_of_isOpen_of_isPreconnected`. -/
theorem exists_span_image_ne_of_not_isPreconnected :
    ∃ (U B : Set (ℙ ℂ (Fin 2 → ℂ)))
      (f : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)),
      IsOpen U ∧ IsOpen B ∧ B.Nonempty ∧ B ⊆ U ∧
      MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) f U ∧
      Subspace.span (f '' B) ≠ Subspace.span (f '' U) ∧
      spanFinrank (f '' B) = 1 ∧ spanFinrank (f '' U) = 2 := by
  classical
  let z₂ : Fin 1 → ℂ := fun _ ↦ (3 : ℂ)
  let B := chart0Ball 0; let V₂ := chart0Ball z₂; let U := B ∪ V₂
  let p₀ : ℙ ℂ (Fin 2 → ℂ) := mk ℂ ![1, 0] e20
  let p₁ : ℙ ℂ (Fin 2 → ℂ) := mk ℂ ![0, 1] e21
  let f (x : ℙ ℂ (Fin 2 → ℂ)) := if x ∈ B then p₀ else p₁
  have hdisj : Disjoint B V₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hw⟩
    obtain rfl : w₁ = w₂ := by simpa using (congr_arg (affineChart (0 : Fin 2)) hw).symm
    have htri : dist (0 : Fin 1 → ℂ) z₂ < 2 := by
      linarith [dist_triangle_left 0 z₂ w₁, Metric.mem_ball.mp hw₁, Metric.mem_ball.mp hw₂]
    have h3 : (3 : ℝ) ≤ dist (0 : Fin 1 → ℂ) z₂ := by
      rw [dist_zero_left, Pi.norm_def]
      simp only [z₂, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton]; norm_num
    linarith
  have hf : MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) f U := by
    intro x hx; rcases hx with hxB | hxV₂
    · exact (((mdifferentiableOn_const (c := p₀) x hxB).mdifferentiableAt
        ((isOpen_chart0Ball 0).mem_nhds hxB)).congr_of_eventuallyEq
        (by filter_upwards [(isOpen_chart0Ball 0).mem_nhds hxB] with y hy
            simp [f, B, hy])).mdifferentiableWithinAt
    · have hnotB : ∀ᶠ y in 𝓝 x, y ∉ B := Filter.mem_of_superset
        ((isOpen_chart0Ball z₂).mem_nhds hxV₂) fun _ hy ↦ Set.disjoint_right.mp hdisj hy
      exact (((mdifferentiableOn_const (c := p₁) x hxV₂).mdifferentiableAt
        ((isOpen_chart0Ball z₂).mem_nhds hxV₂)).congr_of_eventuallyEq
        (by filter_upwards [hnotB] with y hy; simp [f, hy])).mdifferentiableWithinAt
  have hfB : f '' B = {p₀} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ by simpa [f, hx] using hxy.symm,
      fun hy ↦ let ⟨x, hx⟩ := nonempty_chart0Ball 0; ⟨x, hx, by simp [f, B, hx, hy]⟩⟩
  have hfU : f '' U = {p₀, p₁} := by
    ext y; simp only [Set.mem_image, U, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hx | hx, rfl⟩
      · exact Or.inl (by simp [f, hx])
      · exact Or.inr (by simp [f, Set.disjoint_right.mp hdisj hx])
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := nonempty_chart0Ball 0; exact ⟨x, Or.inl hx, by simp [f, B, hx]⟩
      · obtain ⟨x, hx⟩ := nonempty_chart0Ball z₂
        exact ⟨x, Or.inr hx, by simp [f, Set.disjoint_right.mp hdisj hx]⟩
  refine ⟨U, B, f, (isOpen_chart0Ball 0).union (isOpen_chart0Ball z₂), isOpen_chart0Ball 0,
    nonempty_chart0Ball 0, Set.subset_union_left, hf, fun heq ↦ ?_,
    by rw [hfB, spanFinrank_singleton], by rw [hfU]; exact fin2_pair_spanFinrank⟩
  have hfin : spanFinrank (f '' B) = spanFinrank (f '' U) := by
    rw [spanFinrank_def, spanFinrank_def, heq]
  rw [hfB, spanFinrank_singleton, hfU, fin2_pair_spanFinrank] at hfin; omega

end Witnesses

end Projectivization
