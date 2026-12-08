module

public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Abstract Combinatorial Cube Complexes

This module defines abstract combinatorial cube complexes (`AbstractCubeComplex V`) over an
arbitrary vertex type `V`, following Bridson–Haefliger and Osborne–Rouse–Wise / Jankiewicz–Norin–
Wise / Osajda: cubes are finite vertex sets closed under nonempty intersections and locally modeled
by subcubes of Boolean hypercubes `{0, 1}^d`.

## Main declarations

- **Core structure & skeleta**: `AbstractCubeComplex`, `AbstractCubeComplex.cubeDim`,
  `AbstractCubeComplex.card_eq_two_pow_cubeDim`, `AbstractCubeComplex.exists_coordEquiv`,
  `AbstractCubeComplex.oneSkeleton`, `AbstractCubeComplex.restrict`,
  `AbstractCubeComplex.cubicalAdj`, `AbstractCubeComplex.cubicalAdjGraph`,
  `AbstractCubeComplex.cubicalDist`, `AbstractCubeComplex.cubicalBall`,
  `AbstractCubeComplex.barycentricSubdivision`.
- **Hypercube coordinate helpers**: `AbstractCubeComplex.subcube_mem_of_subset`,
  `AbstractCubeComplex.cubeDim_subcube_eq_count_none`, `AbstractCubeComplex.adj_in_cube_iff`,
  `AbstractCubeComplex.cube_subset_of_adj_mem`, `AbstractCubeComplex.subcube_square_mem`.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PaperLib (SquareComplex)

/-- An abstract combinatorial cube complex on vertex type `V`: a family of finite nonempty vertex
sets (`cubes`) containing all singletons, closed under nonempty intersection, and locally
isomorphic as a face poset to a Boolean hypercube `{0, 1}^d`. -/
structure AbstractCubeComplex (V : Type*) where
  /-- The underlying set of cube vertex sets. -/
  cubes : Set (Finset V)
  /-- Every cube has at least one vertex. -/
  nonempty_of_mem : ∀ ⦃σ : Finset V⦄, σ ∈ cubes → σ.Nonempty
  /-- Every vertex forms a $0$-cube. -/
  singleton_mem : ∀ v : V, ({v} : Finset V) ∈ cubes
  /-- Nonempty intersections of cubes are cubes. -/
  inter_mem : ∀ [DecidableEq V] ⦃σ τ : Finset V⦄,
    σ ∈ cubes → τ ∈ cubes → (σ ∩ τ).Nonempty → σ ∩ τ ∈ cubes
  /-- Every cube `σ` admits a Boolean hypercube coordinate bijection identifying subcubes of `σ`
  with coordinate-restriction faces. -/
  hypercube_faces : ∀ ⦃σ : Finset V⦄, σ ∈ cubes →
    ∃ (d : ℕ) (e : σ ≃ (Fin d → Bool)), ∀ τ : Finset V, τ ⊆ σ →
      (τ ∈ cubes ↔ ∃ f : Fin d → Option Bool,
        (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b })

namespace AbstractCubeComplex

/-! ### 1. Core Carrier, Dimension, `1`-Skeleton, Distance, and Subdivision -/

section Core
variable {V : Type*}

instance instSetLike : SetLike (AbstractCubeComplex V) (Finset V) where
  coe := AbstractCubeComplex.cubes
  coe_injective | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

@[simp, grind =] lemma mem_cubes_iff {X : AbstractCubeComplex V} {σ : Finset V} :
    σ ∈ X.cubes ↔ σ ∈ X := Iff.rfl

lemma coe_def (X : AbstractCubeComplex V) : (X : Set (Finset V)) = X.cubes := rfl

/-- Two abstract cube complexes on `V` are equal iff they have the same cubes. -/
@[ext (iff := false)]
theorem ext {X Y : AbstractCubeComplex V} (h : ∀ σ, σ ∈ X ↔ σ ∈ Y) : X = Y :=
  SetLike.ext h

lemma ext_iff {X Y : AbstractCubeComplex V} : X = Y ↔ ∀ σ, σ ∈ X ↔ σ ∈ Y :=
  SetLike.ext_iff

/-- Combinatorial dimension of a cube `σ` in `X` (`log₂ |σ|` on cubes, guarded to `0` outside
`X.cubes`). -/
@[expose] def cubeDim (X : AbstractCubeComplex V) (σ : Finset V) : ℕ := by
  classical exact if σ ∈ X then Nat.log 2 σ.card else 0

lemma cubeDim_def (X : AbstractCubeComplex V) (σ : Finset V) :
    X.cubeDim σ = @ite ℕ (σ ∈ X) (Classical.propDecidable _) (Nat.log 2 σ.card) 0 := rfl

@[simp, grind =] lemma cubeDim_of_mem {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X) :
    X.cubeDim σ = Nat.log 2 σ.card := by
  rw [cubeDim_def]; split_ifs; rfl

@[simp] lemma cubeDim_singleton (X : AbstractCubeComplex V) (v : V) : X.cubeDim {v} = 0 := by
  rw [cubeDim_of_mem (X.singleton_mem v), Finset.card_singleton]; decide

/-- Every cube `σ ∈ X` has cardinality `2 ^ X.cubeDim σ`. -/
theorem card_eq_two_pow_cubeDim {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X) :
    σ.card = 2 ^ X.cubeDim σ := by
  obtain ⟨d, e, _⟩ := X.hypercube_faces hσ
  have hc : σ.card = 2 ^ d := by simpa [Fintype.card_coe] using Fintype.card_congr e
  rw [cubeDim_of_mem hσ, hc, Nat.log_pow (by decide : 1 < 2)]

/-- Every cube `σ ∈ X` admits a Boolean coordinate equivalence `σ ≃ (Fin (X.cubeDim σ) → Bool)`
identifying subcubes of `σ` with subcube patterns `Fin (X.cubeDim σ) → Option Bool`. -/
theorem exists_coordEquiv {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X) :
    ∃ e : σ ≃ (Fin (X.cubeDim σ) → Bool), ∀ τ : Finset V, τ ⊆ σ →
      (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
        (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }) := by
  obtain ⟨d, e, he⟩ := X.hypercube_faces hσ
  have hc : σ.card = 2 ^ d := by simpa [Fintype.card_coe] using Fintype.card_congr e
  have hd : X.cubeDim σ = d := by rw [cubeDim_of_mem hσ, hc, Nat.log_pow (by decide : 1 < 2)]
  exact hd ▸ ⟨e, he⟩

lemma cubeDim_le_of_subset {X : AbstractCubeComplex V} {τ σ : Finset V}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (hτσ : τ ⊆ σ) : X.cubeDim τ ≤ X.cubeDim σ :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (card_eq_two_pow_cubeDim hτ).symm.trans_le
      ((Finset.card_le_card hτσ).trans_eq (card_eq_two_pow_cubeDim hσ))

lemma cubeDim_lt_of_ssubset {X : AbstractCubeComplex V} {τ σ : Finset V}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (hτσ : τ ⊂ σ) : X.cubeDim τ < X.cubeDim σ :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
    (card_eq_two_pow_cubeDim hτ).symm.trans_lt
      ((Finset.card_lt_card hτσ).trans_eq (card_eq_two_pow_cubeDim hσ))

/-- The `1`-skeleton simple graph of `X`: distinct vertices `u ≠ v` are adjacent iff `{u, v}`
is a cube of `X`. -/
@[expose] def oneSkeleton (X : AbstractCubeComplex V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ σ ∈ X, (σ : Set V) = {u, v}
  symm := ⟨fun _ _ ⟨hne, σ, hσ, hs⟩ ↦ ⟨hne.symm, σ, hσ, hs.trans (Set.pair_comm _ _)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma oneSkeleton_def (X : AbstractCubeComplex V) :
    X.oneSkeleton.Adj = fun u v ↦ u ≠ v ∧ ∃ σ ∈ X, (σ : Set V) = {u, v} := rfl

lemma oneSkeleton_adj_iff {X : AbstractCubeComplex V} {u v : V} :
    X.oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ σ ∈ X, (σ : Set V) = {u, v} := Iff.rfl

@[simp, grind =] lemma oneSkeleton_adj [DecidableEq V] {X : AbstractCubeComplex V} {u v : V} :
    X.oneSkeleton.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ X := by
  rw [oneSkeleton_adj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨{u, v}, h, by simp⟩⟩
  rintro ⟨σ, hσ, hs⟩
  rwa [← Finset.coe_inj.mp (by simpa using hs : (σ : Set V) = (({u, v} : Finset V) : Set V))]

/-- Full subcomplex of `X` induced by a vertex subset `U : Set V`. -/
@[expose] def restrict (X : AbstractCubeComplex V) (U : Set V) : AbstractCubeComplex U where
  cubes := { σ : Finset U | ∃ τ ∈ X, (τ : Set V) = Subtype.val '' (σ : Set U) }
  nonempty_of_mem _ := fun ⟨τ, hτ, h⟩ ↦ by
    obtain ⟨x, hx⟩ := X.nonempty_of_mem hτ
    have hx' : x ∈ (τ : Set V) := hx
    rw [h] at hx'; exact ⟨hx'.choose, hx'.choose_spec.1⟩
  singleton_mem v := ⟨{v.1}, X.singleton_mem v.1, by simp⟩
  inter_mem := fun {_ σ τ} ⟨σ', hσ', hσeq⟩ ⟨τ', hτ', hτeq⟩ ⟨u, hu⟩ ↦ by
    classical
    refine ⟨σ' ∩ τ', X.inter_mem hσ' hτ' ⟨u.1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · change u.1 ∈ (σ' : Set V); rw [hσeq]; exact ⟨u, (Finset.mem_inter.mp hu).1, rfl⟩
    · change u.1 ∈ (τ' : Set V); rw [hτeq]; exact ⟨u, (Finset.mem_inter.mp hu).2, rfl⟩
    · simp only [Finset.coe_inter, hσeq, hτeq]; exact (Set.image_inter Subtype.val_injective).symm
  hypercube_faces σ := by
    rintro ⟨σ', hσ', hσeq⟩
    obtain ⟨d, e, he⟩ := X.hypercube_faces hσ'
    have hm : ∀ u : U, u ∈ σ ↔ u.1 ∈ σ' := fun u ↦ by
      rw [← Finset.mem_coe, ← Finset.mem_coe, hσeq]
      exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨_, hw, hq⟩ ↦ Subtype.ext hq ▸ hw⟩
    let e' : σ ≃ (Fin d → Bool) :=
      { toFun := fun x ↦ e ⟨x.1.1, (hm x.1).mp x.2⟩
        invFun := fun y ↦
          have hv : (e.symm y).1 ∈ U := by
            have h1 : (e.symm y).1 ∈ (σ' : Set V) := (e.symm y).2
            rw [hσeq] at h1; exact h1.choose_spec.2 ▸ h1.choose.2
          ⟨⟨(e.symm y).1, hv⟩, (hm _).mpr (e.symm y).2⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun y ↦ e.apply_symm_apply y }
    refine ⟨d, e', fun τ hτσ ↦ ?_⟩
    classical
    have hτsub : τ.image Subtype.val ⊆ σ' := fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact (hm u).mp (hτσ hu)
    have hsq : (∃ τ' ∈ X, (τ' : Set V) = Subtype.val '' (τ : Set U)) ↔
        τ.image Subtype.val ∈ X.cubes :=
      ⟨fun ⟨τ', hτ', hq⟩ ↦ (Finset.coe_injective (hq.trans Finset.coe_image.symm)) ▸ hτ',
        fun h ↦ ⟨τ.image Subtype.val, h, by simp⟩⟩
    change (∃ τ' ∈ X, (τ' : Set V) = Subtype.val '' (τ : Set U)) ↔ _
    rw [hsq, he (τ.image Subtype.val) hτsub]
    refine exists_congr fun f ↦ ⟨fun hf ↦ Set.ext fun x ↦ ?_, fun hf ↦ Set.ext fun y ↦ ?_⟩
    · refine ⟨fun hx ↦ ?_, fun ⟨hx, hfx⟩ ↦ ?_⟩
      · have hx' : (x.1 : V) ∈ (τ.image Subtype.val : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hx)
        rw [hf] at hx'; exact ⟨hτσ hx, hx'.choose_spec⟩
      · have hx' : (x.1 : V) ∈ (τ.image Subtype.val : Set V) := by
          rw [hf]; exact ⟨(hm x).mp hx, hfx⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
        rwa [← Subtype.ext hyx]
    · refine ⟨fun hy ↦ ?_, fun ⟨hy, hfy⟩ ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hx' : x ∈ (τ : Set U) := hx; rw [hf] at hx'
        exact ⟨(hm x).mp hx'.1, hx'.2⟩
      · have hy' : y ∈ (σ' : Set V) := hy; rw [hσeq] at hy'
        obtain ⟨x, hxσ, rfl⟩ := hy'
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val
          (by change x ∈ (τ : Set U); rw [hf]; exact ⟨hxσ, hfy⟩))

lemma mem_restrict_iff_set {X : AbstractCubeComplex V} {U : Set V} {σ : Finset U} :
    σ ∈ X.restrict U ↔ ∃ τ ∈ X, (τ : Set V) = Subtype.val '' (σ : Set U) := Iff.rfl

@[simp, grind =] lemma mem_restrict_iff [DecidableEq V] {X : AbstractCubeComplex V} {U : Set V}
    {σ : Finset U} : σ ∈ X.restrict U ↔ σ.image Subtype.val ∈ X :=
  ⟨fun ⟨τ, hτ, h⟩ ↦ (Finset.coe_injective (h.trans Finset.coe_image.symm)) ▸ hτ,
    fun h ↦ ⟨σ.image Subtype.val, h, by simp⟩⟩

/-- Two vertices are *cubically adjacent* in `X` if they belong to a common cube of `X`. -/
@[expose] def cubicalAdj (X : AbstractCubeComplex V) (u v : V) : Prop :=
  ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ

lemma cubicalAdj_def (X : AbstractCubeComplex V) (u v : V) :
    X.cubicalAdj u v = (∃ σ ∈ X, u ∈ σ ∧ v ∈ σ) := rfl

@[simp, grind =] lemma cubicalAdj_iff {X : AbstractCubeComplex V} {u v : V} :
    X.cubicalAdj u v ↔ ∃ σ ∈ X, u ∈ σ ∧ v ∈ σ := Iff.rfl

/-- The simple graph on `V` whose edges join distinct vertices lying in a common cube. -/
@[expose] def cubicalAdjGraph (X : AbstractCubeComplex V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ X.cubicalAdj u v
  symm := ⟨fun _ _ ⟨hne, σ, hσ, hu, hv⟩ ↦ ⟨hne.symm, σ, hσ, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma cubicalAdjGraph_def (X : AbstractCubeComplex V) :
    X.cubicalAdjGraph.Adj = fun u v ↦ u ≠ v ∧ X.cubicalAdj u v := rfl

@[simp, grind =] lemma cubicalAdjGraph_adj {X : AbstractCubeComplex V} {u v : V} :
    X.cubicalAdjGraph.Adj u v ↔ u ≠ v ∧ X.cubicalAdj u v := Iff.rfl

/-- Cubical distance between vertices `u` and `v` in `X` (`X.cubicalAdjGraph.dist u v`,
defaulting to `0` when `u` and `v` lie in distinct cubical components). -/
@[expose] def cubicalDist (X : AbstractCubeComplex V) (u v : V) : ℕ :=
  X.cubicalAdjGraph.dist u v

lemma cubicalDist_def (X : AbstractCubeComplex V) (u v : V) :
    X.cubicalDist u v = X.cubicalAdjGraph.dist u v := rfl

lemma cubicalDist_eq_zero_iff {X : AbstractCubeComplex V} {u v : V}
    (hr : X.cubicalAdjGraph.Reachable u v) : X.cubicalDist u v = 0 ↔ u = v :=
  hr.dist_eq_zero_iff

/-- The cubical `k`-ball around vertex `v` in `X`, defined as the full subcomplex restricted to
vertices reachable from `v` in `X.cubicalAdjGraph` at cubical distance at most `k` from `v`. -/
@[expose] def cubicalBall (X : AbstractCubeComplex V) (k : ℕ) (v : V) :
    AbstractCubeComplex { u : V // X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ k } :=
  X.restrict { u : V | X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ k }

lemma cubicalBall_def (X : AbstractCubeComplex V) (k : ℕ) (v : V) :
    X.cubicalBall k v =
      X.restrict { u : V | X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ k } := rfl

@[simp, grind =] lemma mem_cubicalBall_iff [DecidableEq V] {X : AbstractCubeComplex V} {k : ℕ}
    {v : V} {σ : Finset { u : V // X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ k }} :
    σ ∈ X.cubicalBall k v ↔ σ.image Subtype.val ∈ X := mem_restrict_iff

/-- A vertex `u` belongs to the vertex set of `X.cubicalBall k v` iff its extended cubical
distance from `v` in `X.cubicalAdjGraph` is at most `k`. -/
lemma reachable_and_cubicalDist_le_iff_edist_le {X : AbstractCubeComplex V} {v u : V} {k : ℕ} :
    (X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ k) ↔
      X.cubicalAdjGraph.edist v u ≤ k := by
  constructor
  · rintro ⟨hr, hle⟩
    rw [← hr.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hle
  · intro hle
    have hne : X.cubicalAdjGraph.edist v u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    have hr : X.cubicalAdjGraph.Reachable v u := SimpleGraph.reachable_of_edist_ne_top hne
    refine ⟨hr, (Nat.cast_le (α := ℕ∞)).mp ?_⟩
    rwa [cubicalDist_def, hr.coe_dist_eq_edist]

/-- The vertex set of the cubical `0`-ball around `v` consists solely of `v`, even when `X` is
disconnected. -/
lemma reachable_and_cubicalDist_le_zero_iff {X : AbstractCubeComplex V} {v u : V} :
    (X.cubicalAdjGraph.Reachable v u ∧ X.cubicalDist v u ≤ 0) ↔ u = v := by
  rw [reachable_and_cubicalDist_le_iff_edist_le, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff, eq_comm]

/-- First barycentric subdivision of `X`: the order complex of the face poset `(X.cubes, ⊆)`. -/
@[expose] def barycentricSubdivision (X : AbstractCubeComplex V) :
    AbstractSimplicialComplex { σ : Finset V // σ ∈ X } :=
  orderComplex { σ : Finset V // σ ∈ X }

lemma barycentricSubdivision_def (X : AbstractCubeComplex V) :
    X.barycentricSubdivision = orderComplex { σ : Finset V // σ ∈ X } := rfl

@[simp, grind =] lemma mem_barycentricSubdivision_iff {X : AbstractCubeComplex V}
    {S : Finset { σ : Finset V // σ ∈ X }} :
    S ∈ X.barycentricSubdivision ↔
      S.Nonempty ∧ IsChain (· ≤ ·) (S : Set { σ : Finset V // σ ∈ X }) :=
  mem_orderComplex_iff

end Core

/-! ### 2. Shared Hypercube Coordinate Helpers -/

section HypercubeHelpers
variable {V : Type*}

private lemma card_subcube_pattern {d : ℕ} (f : Fin d → Option Bool) :
    Fintype.card { x : Fin d → Bool // ∀ i, ∀ b ∈ f i, x i = b } =
      2 ^ (Finset.univ.filter fun i ↦ f i = none).card := by
  classical
  let free := Finset.univ.filter fun i : Fin d ↦ f i = none
  let e : { x : Fin d → Bool // ∀ i, ∀ b ∈ f i, x i = b } ≃ (free → Bool) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun g ↦ ⟨fun i ↦
          if h : f i = none then g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
          else (f i).getD false,
        fun i b hb ↦ by
          have hfn : f i ≠ none := fun h ↦ by simp [h] at hb
          simp only [dite_eq_right hfn]; rw [hb]; rfl⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        rcases h : f i with _ | b
        · simp only [h, ↓reduceDIte]
        · have hfn : f i ≠ none := by simp [h]
          dsimp only; rw [dite_eq_right hfn, h]; exact (x.2 i b h).symm)
      right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by
        have h : f i = none := (Finset.mem_filter.mp hi).2
        simp [h] }
  simpa using Fintype.card_congr e

/-- Construct the subcube `τ ⊆ σ` cut out by a partial Boolean pattern `f` under a hypercube
coordinate chart `e : σ ≃ (Fin (X.cubeDim σ) → Bool)`. -/
lemma subcube_mem_of_subset {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    (f : Fin (X.cubeDim σ) → Option Bool) :
    ∃ τ : Finset V, τ ⊆ σ ∧ τ ∈ X ∧
      ∀ x : V, x ∈ τ ↔ ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b := by
  classical
  let τ := σ.attach.filterMap (fun x ↦ if ∀ i, ∀ b ∈ f i, (e x) i = b then some x.1 else none)
    (fun x y a ha hb ↦ by
      simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
      exact Subtype.ext (ha.2.trans hb.2.symm))
  have hsub : τ ⊆ σ := fun x hx ↦ by
    simp only [τ, Finset.mem_filterMap, Finset.mem_attach, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq, Subtype.exists] at hx
    obtain ⟨y, hy, _, rfl⟩ := hx; exact hy
  have hmem : ∀ x : V, x ∈ τ ↔ ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b := fun x ↦ by
    simp only [τ, Finset.mem_filterMap, Finset.mem_attach, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq, Subtype.exists]
    exact ⟨fun ⟨y, hy, hp, heq⟩ ↦ ⟨heq ▸ hy, heq ▸ hp⟩, fun ⟨hx, hp⟩ ↦ ⟨x, hx, hp, rfl⟩⟩
  exact ⟨τ, hsub, (he τ hsub).mpr ⟨f, Set.ext hmem⟩, hmem⟩

/-- The dimension of a subcube `τ ⊆ σ` equals the number of free coordinates (`f i = none`) in
its defining pattern `f`. -/
lemma cubeDim_subcube_eq_count_none {X : AbstractCubeComplex V} {σ τ : Finset V}
    (hτ : τ ∈ X) (hτσ : τ ⊆ σ) {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    {f : Fin (X.cubeDim σ) → Option Bool}
    (hf : (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }) :
    X.cubeDim τ = (Finset.univ.filter fun i ↦ f i = none).card := by
  classical
  let e' : τ ≃ { y : Fin (X.cubeDim σ) → Bool // ∀ i, ∀ b ∈ f i, y i = b } :=
    { toFun := fun x ↦ ⟨e ⟨x.1, hτσ x.2⟩,
        (show x.1 ∈ (τ : Set V) from x.2) |> fun h ↦ (hf ▸ h).choose_spec⟩
      invFun := fun y ↦ ⟨(e.symm y.1).1, by
        have hy : (e.symm y.1).1 ∈ (τ : Set V) := by
          rw [hf]; exact ⟨(e.symm y.1).2, fun i b hb ↦ by simpa using y.2 i b hb⟩
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hc : τ.card = 2 ^ (Finset.univ.filter fun i ↦ f i = none).card := by
    rw [← card_subcube_pattern f]
    simpa [Fintype.card_coe] using Fintype.card_congr e'
  rw [card_eq_two_pow_cubeDim hτ] at hc
  exact (Nat.pow_right_injective (by decide : 1 < 2)) hc

/-- Two vertices inside a cube `σ ∈ X` are adjacent in `X.oneSkeleton` iff their Boolean
coordinates under a hypercube chart `e` differ in a single bit (`SquareComplex.flipBit`). -/
lemma adj_in_cube_iff {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    X.oneSkeleton.Adj u v ↔ ∃ i : Fin (X.cubeDim σ),
      e ⟨v, hv⟩ = SquareComplex.flipBit (e ⟨u, hu⟩) i := by
  classical
  constructor
  · intro hadj
    obtain ⟨hne, huv⟩ := oneSkeleton_adj.mp hadj
    have hsub : ({u, v} : Finset V) ⊆ σ := Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩
    obtain ⟨f, hf⟩ := (he {u, v} hsub).mp huv
    have hdim : X.cubeDim {u, v} = 1 := by
      rw [cubeDim_of_mem huv, Finset.card_pair hne]; decide
    have hcnt := cubeDim_subcube_eq_count_none huv hsub hf
    rw [hdim, eq_comm, Finset.card_eq_one] at hcnt
    obtain ⟨i, hi⟩ := hcnt
    have hne_none : ∀ k ≠ i, f k ≠ none := fun k hk hfn ↦
      hk ((Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfn⟩)))
    have hu' : ∀ k, ∀ b ∈ f k, e ⟨u, hu⟩ k = b :=
      (hf ▸ (by simp : u ∈ (({u, v} : Finset V) : Set V))).choose_spec
    have hv' : ∀ k, ∀ b ∈ f k, e ⟨v, hv⟩ k = b :=
      (hf ▸ (by simp : v ∈ (({u, v} : Finset V) : Set V))).choose_spec
    have hneq_rest : ∀ k ≠ i, e ⟨v, hv⟩ k = e ⟨u, hu⟩ k := fun k hk ↦ by
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hne_none k hk)
      rw [hv' k b hb, hu' k b hb]
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; rw [SquareComplex.flipBit_self]
      by_contra heq
      have heq_e : e ⟨v, hv⟩ = e ⟨u, hu⟩ := funext fun k ↦ by
        by_cases hk : k = j
        · subst hk; revert heq; cases e ⟨u, hu⟩ k <;> cases e ⟨v, hv⟩ k <;> decide
        · exact hneq_rest k hk
      exact hne (congrArg Subtype.val (e.injective heq_e)).symm
    · rw [SquareComplex.flipBit_apply_ne _ hji]; exact hneq_rest j hji
  · rintro ⟨i, hi⟩
    let f : Fin (X.cubeDim σ) → Option Bool := fun j ↦ if j = i then none else some (e ⟨u, hu⟩ j)
    obtain ⟨τ, _, hτ, hmem⟩ := subcube_mem_of_subset he f
    have hne : u ≠ v := fun huv ↦ by subst huv; have := congrFun hi i; simp at this
    have hpair : τ = {u, v} := by
      ext x; rw [hmem]; constructor
      · rintro ⟨hx, hfx⟩
        have hxi : e ⟨x, hx⟩ = e ⟨u, hu⟩ ∨ e ⟨x, hx⟩ = e ⟨v, hv⟩ := by
          by_cases hbx : e ⟨x, hx⟩ i = e ⟨u, hu⟩ i
          · left; ext j; by_cases hj : j = i
            · exact hj ▸ hbx
            · exact hfx j _ (by simp [f, hj])
          · right; ext j; rw [hi]; by_cases hj : j = i
            · subst hj; rw [SquareComplex.flipBit_self]
              revert hbx; cases e ⟨u, hu⟩ j <;> cases e ⟨x, hx⟩ j <;> decide
            · rw [SquareComplex.flipBit_apply_ne _ hj]; exact hfx j _ (by simp [f, hj])
        simpa using hxi.imp (fun h ↦ congrArg Subtype.val (e.injective h))
          (fun h ↦ congrArg Subtype.val (e.injective h))
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨hu, fun j b hb ↦ by
            by_cases hj : j = i
            · simp [f, hj] at hb
            · simp only [f, ite_eq_right hj, Option.mem_def, Option.some.injEq] at hb
              exact hb⟩
        · exact ⟨hv, fun j b hb ↦ by
            by_cases hj : j = i
            · simp [f, hj] at hb
            · simp only [f, ite_eq_right hj, Option.mem_def, Option.some.injEq] at hb
              rw [hi, SquareComplex.flipBit_apply_ne _ hj, hb]⟩
    exact oneSkeleton_adj.mpr ⟨hne, hpair ▸ hτ⟩

/-- A cube `σ ∈ X` containing `v` is contained in another cube `τ ∈ X` containing `v` provided
every `1`-skeleton neighbor of `v` in `σ` lies in `τ`. -/
lemma cube_subset_of_adj_mem {X : AbstractCubeComplex V} {σ τ : Finset V}
    (hσ : σ ∈ X) (hτ : τ ∈ X) {v : V} (hvσ : v ∈ σ) (hvτ : v ∈ τ)
    (hadj : ∀ w ∈ σ, X.oneSkeleton.Adj v w → w ∈ τ) : σ ⊆ τ := by
  classical
  have hinter : σ ∩ τ ∈ X := X.inter_mem hσ hτ ⟨v, Finset.mem_inter.mpr ⟨hvσ, hvτ⟩⟩
  obtain ⟨e, he⟩ := exists_coordEquiv hσ
  obtain ⟨f, hf⟩ := (he (σ ∩ τ) Finset.inter_subset_left).mp hinter
  have hnone : ∀ i : Fin (X.cubeDim σ), f i = none := fun i ↦ by
    by_contra hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    let y : Fin (X.cubeDim σ) → Bool := SquareComplex.flipBit (e ⟨v, hvσ⟩) i
    let w := (e.symm y).1
    have hwσ : w ∈ σ := (e.symm y).2
    have hwτ := hadj w hwσ ((adj_in_cube_iff he hvσ hwσ).mpr ⟨i, by simp [w, y]⟩)
    have hvin : v ∈ ((σ ∩ τ : Finset V) : Set V) := Finset.mem_inter.mpr ⟨hvσ, hvτ⟩
    have hwin : w ∈ ((σ ∩ τ : Finset V) : Set V) := Finset.mem_inter.mpr ⟨hwσ, hwτ⟩
    rw [hf] at hvin hwin
    have h1 := hvin.choose_spec i b hb
    have h2 := hwin.choose_spec i b hb
    have hy : e ⟨w, hwσ⟩ i = !(e ⟨v, hvσ⟩ i) := by simp [w, y]
    rw [hy, h1] at h2; cases b <;> simp at h2
  intro x hx
  have hx' : x ∈ ((σ ∩ τ : Finset V) : Set V) := hf ▸ ⟨hx, fun i b hb ↦ by simp [hnone i] at hb⟩
  exact (Finset.mem_inter.mp hx').2

/-- Given distinct coordinates `a ≠ b` and a base Boolean point `y`, the four corners obtained by
flipping `a` and `b` span a $2$-cube inside `σ`. -/
lemma subcube_square_mem {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    (y : Fin (X.cubeDim σ) → Bool) {a b : Fin (X.cubeDim σ)} (hab : a ≠ b) :
    ∃ τ ∈ X, X.cubeDim τ = 2 ∧
      (τ : Set V) = {(e.symm y).1, (e.symm (SquareComplex.flipBit y a)).1,
        (e.symm (SquareComplex.flipBit (SquareComplex.flipBit y a) b)).1,
        (e.symm (SquareComplex.flipBit y b)).1} := by
  classical
  let f : Fin (X.cubeDim σ) → Option Bool := fun k ↦ if k = a ∨ k = b then none else some (y k)
  obtain ⟨τ, hτsub, hτ, hmem⟩ := subcube_mem_of_subset he f
  have hc : (Finset.univ.filter fun k ↦ f k = none) = {a, b} := by
    ext k; simp [f, Finset.mem_insert, Finset.mem_singleton]; tauto
  have bnot : ∀ {u v : Bool}, u ≠ v → u = !v := by decide
  refine ⟨τ, hτ, by rw [cubeDim_subcube_eq_count_none hτ hτsub (Set.ext hmem), hc,
    Finset.card_pair hab], Set.ext fun w ↦ ?_⟩
  rw [Finset.mem_coe, hmem]
  refine ⟨fun ⟨hw, hfw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have hko : ∀ k, k ≠ a → k ≠ b → e ⟨w, hw⟩ k = y k := fun k hka hkb ↦
      hfw k (y k) (by simp [f, hka, hkb])
    have hcases : e ⟨w, hw⟩ = y ∨ e ⟨w, hw⟩ = SquareComplex.flipBit y a ∨
        e ⟨w, hw⟩ = SquareComplex.flipBit (SquareComplex.flipBit y a) b ∨
        e ⟨w, hw⟩ = SquareComplex.flipBit y b := by
      by_cases ha' : e ⟨w, hw⟩ a = y a <;> by_cases hb' : e ⟨w, hw⟩ b = y b
      · left; ext k; by_cases hka : k = a; · exact hka ▸ ha'
        by_cases hkb : k = b; · exact hkb ▸ hb'
        exact hko k hka hkb
      · right; right; right; ext k
        by_cases hka : k = a; · rw [hka, SquareComplex.flipBit_apply_ne _ hab]; exact ha'
        by_cases hkb : k = b; · rw [hkb, SquareComplex.flipBit_self]; exact bnot hb'
        rw [SquareComplex.flipBit_apply_ne _ hkb]; exact hko k hka hkb
      · right; left; ext k
        by_cases hka : k = a; · rw [hka, SquareComplex.flipBit_self]; exact bnot ha'
        by_cases hkb : k = b; · rw [hkb, SquareComplex.flipBit_apply_ne _ hab.symm]; exact hb'
        rw [SquareComplex.flipBit_apply_ne _ hka]; exact hko k hka hkb
      · right; right; left; ext k
        by_cases hka : k = a
        · rw [hka, SquareComplex.flipBit_apply_ne _ hab, SquareComplex.flipBit_self]
          exact bnot ha'
        by_cases hkb : k = b
        · rw [hkb, SquareComplex.flipBit_self, SquareComplex.flipBit_apply_ne _ hab.symm]
          exact bnot hb'
        rw [SquareComplex.flipBit_apply_ne _ hkb, SquareComplex.flipBit_apply_ne _ hka]
        exact hko k hka hkb
    rcases hcases with h | h | h | h
    · left; exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm).symm
    · right; left; exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm).symm
    · right; right; left; exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm).symm
    · right; right; right; exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm).symm
  · have hfix : ∀ {y' : Fin (X.cubeDim σ) → Bool},
        (∀ k, k ≠ a → k ≠ b → y' k = y k) →
        ∃ hx : (e.symm y').1 ∈ σ, ∀ i, ∀ c ∈ f i, (e ⟨(e.symm y').1, hx⟩) i = c :=
      fun {y'} hy' ↦ ⟨(e.symm y').2, fun k c hc ↦ by
        dsimp only [f] at hc; split_ifs at hc with hk
        · simp at hc
        · obtain ⟨hka, hkb⟩ := not_or.mp hk
          simp only [Option.mem_def, Option.some.injEq] at hc
          rw [← hc, e.apply_symm_apply, hy' k hka hkb]⟩
    rcases hw with rfl | rfl | rfl | rfl
    · exact hfix fun _ _ _ ↦ rfl
    · exact hfix fun k hka _ ↦ SquareComplex.flipBit_apply_ne _ hka
    · exact hfix fun k hka hkb ↦
        (SquareComplex.flipBit_apply_ne _ hkb).trans (SquareComplex.flipBit_apply_ne _ hka)
    · exact hfix fun k _ hkb ↦ SquareComplex.flipBit_apply_ne _ hkb

end HypercubeHelpers

end AbstractCubeComplex
