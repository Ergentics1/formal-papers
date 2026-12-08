/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.Subadditive

/-!
# Algebra of Strong Graph Powers, Fekete Convergence, and the $5$-Cycle

This module develops the structural isomorphism algebra of strong graph powers and indexed strong
products, Fekete's convergence theorem and product/power calculus for Shannon's zero-error
capacity `PaperLib.SimpleGraph.shannonCapacity`, and Lovász's evaluation of the $5$-cycle
`cycleGraph 5` (continuing `PaperLib.Combinatorics.SpectralGraph.ShannonCapacity`):

1. **Strong-power, indexed strong-product, and disjoint-union isomorphism calculus**:
   Indexed strong products `strongProdPi G`, congruence and `Fin` recursion laws, zero-power,
   additive, multiplicative, and product distributivity laws for `strongPow`, unit and empty-sum
   identities, right distributivity over `⊕g`, congruence and distributivity over `disjointUnion`,
   strong powers of indexed disjoint unions `Iso.disjointUnionStrongPow`, and the binomial
   decomposition `Iso.sumStrongPowFinset` and `indepNum_sum_strongPow`.
2. **Fekete convergence and core Shannon capacity calculus**:
   Positivity of `indepNum` and `shannonCapacity` on nonempty finite graphs, supermultiplicativity
   `(strongPow G m).indepNum * (strongPow G n).indepNum ≤ (strongPow G (m + n)).indepNum`, Fekete's
   limit theorem `tendsto_indepNum_strongPow_rpow_shannonCapacity`, strong-product
   supermultiplicativity `shannonCapacity_mul_le_strongProd`, the power law
   `shannonCapacity (strongPow G n) = shannonCapacity G ^ n` for all `n : ℕ` (including `n = 0`),
   and empty/edgeless boundary evaluations.
3. **Concrete $C_5$ evaluations and witnesses**:
   Exact evaluations `(cycleGraph 5).indepNum = 2`, `(strongPow (cycleGraph 5) 2).indepNum = 5`,
   `lovaszTheta (cycleGraph 5) = Real.sqrt 5` via Lovász's 3D umbrella orthonormal representation,
   `shannonCapacity (cycleGraph 5) = Real.sqrt 5`, and strict supermultiplicativity
   `(cycleGraph 5).indepNum * (cycleGraph 5).indepNum < (cycleGraph 5 ⊠ cycleGraph 5).indepNum`.

## Main declarations

* `SimpleGraph.strongProdPi`, `SimpleGraph.strongProdPi_def`, `SimpleGraph.strongProdPi_adj`,
  `SimpleGraph.Iso.strongProdPiCongr`, `SimpleGraph.Iso.strongProdPiFinZero`,
  `SimpleGraph.Iso.strongProdPiFinSucc`.
* `SimpleGraph.Iso.strongPowZero`, `PaperLib.SimpleGraph.indepNum_strongPow_zero`,
  `SimpleGraph.shannonCapacity_strongPow_zero`, `SimpleGraph.Iso.strongPowAdd`,
  `SimpleGraph.Iso.strongPowMul`, `SimpleGraph.Iso.strongProdStrongPow`,
  `SimpleGraph.Iso.strongProdSumDistribRight`, `SimpleGraph.Iso.strongProdUnitLeft`,
  `SimpleGraph.Iso.strongProdUnitRight`, `SimpleGraph.Iso.sumIsEmptyLeft`,
  `SimpleGraph.Iso.sumIsEmptyRight`.
* `SimpleGraph.Iso.disjointUnionCongr`, `SimpleGraph.Iso.strongProdDisjointUnionDistribLeft`,
  `SimpleGraph.Iso.strongProdDisjointUnionDistribRight`, `SimpleGraph.Iso.disjointUnionStrongPow`,
  `SimpleGraph.Iso.sumStrongPowFinset`, `SimpleGraph.indepNum_sum_strongPow`.
* `PaperLib.SimpleGraph.one_le_indepNum`, `SimpleGraph.one_le_shannonCapacity`,
  `SimpleGraph.indepNum_strongPow_mul_le`,
  `SimpleGraph.tendsto_indepNum_strongPow_rpow_shannonCapacity`,
  `SimpleGraph.shannonCapacity_mul_le_strongProd`, `SimpleGraph.shannonCapacity_strongPow`,
  `SimpleGraph.shannonCapacity_sum_eq_left_of_isEmpty`,
  `SimpleGraph.shannonCapacity_sum_eq_right_of_isEmpty`,
  `SimpleGraph.shannonCapacity_strongProd_eq_zero_of_isEmpty_left`,
  `SimpleGraph.shannonCapacity_strongProd_eq_zero_of_isEmpty_right`,
  `SimpleGraph.shannonCapacity_bot_of_finite`.
* `PaperLib.SimpleGraph.indepNum_cycleGraph_five`,
  `PaperLib.SimpleGraph.five_le_indepNum_strongPow_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five_le`,
  `PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five`,
  `SimpleGraph.indepNum_strongPow_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.shannonCapacity_cycleGraph_five`,
  `SimpleGraph.indepNum_cycleGraph_five_sq_lt_strongProd`.
-/

@[expose] public section

open scoped Finset Topology

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)
open PaperLib.SimpleGraph (strongPow strongPow_adj shannonCapacity shannonCapacity_nonneg
  shannonCapacity_eq_zero_of_isEmpty indepNum_le_shannonCapacity
  shannonCapacity_le_lovaszTheta lovaszTheta indepNum_le_lovaszTheta)

/-! ### 1. Strong-Power, Indexed Strong-Product, and Disjoint-Union Isomorphism Calculus -/

section StrongPowerAlgebra

/-- The **indexed strong product** $\boxtimes_{i \in \iota} G_i$ on `∀ i, W i`: distinct tuples
`u ≠ v` are adjacent iff at every coordinate `i`, either `u i = v i` or `(G i).Adj (u i) (v i)`. -/
def strongProdPi {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (∀ i, W i) where
  Adj u v := u ≠ v ∧ ∀ i, u i = v i ∨ (G i).Adj (u i) (v i)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ (h i).imp Eq.symm (G i).adj_symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.strongProdPi`. -/
theorem strongProdPi_def {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (u v : ∀ i, W i) :
    (strongProdPi G).Adj u v = (u ≠ v ∧ ∀ i, u i = v i ∨ (G i).Adj (u i) (v i)) :=
  rfl

/-- Adjacency characterization for `SimpleGraph.strongProdPi`. -/
@[simp, grind =]
theorem strongProdPi_adj {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    {u v : ∀ i, W i} :
    (strongProdPi G).Adj u v ↔ u ≠ v ∧ ∀ i, u i = v i ∨ (G i).Adj (u i) (v i) :=
  Iff.rfl

/-- Adjacency in `strongProdPi G` is decidable when `ι` is finite and each factor has decidable
equality and adjacency. -/
instance instDecidableRelStrongProdPiAdj {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, DecidableEq (W i)] (G : ∀ i, SimpleGraph (W i))
    [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (strongProdPi G).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ∀ i, u i = v i ∨ (G i).Adj (u i) (v i))

/-- Congruence graph isomorphism for indexed strong products under an index bijection `e` and
fiberwise graph isomorphisms `f i : G₁ i ≃g G₂ (e i)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdPiCongr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}
    {G₁ : ∀ i, SimpleGraph (W₁ i)} {G₂ : ∀ j, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (f : ∀ i, G₁ i ≃g G₂ (e i)) :
    strongProdPi G₁ ≃g strongProdPi G₂ where
  toEquiv := Equiv.piCongr e fun i ↦ (f i).toEquiv
  map_rel_iff' {u v} := by
    simp only [strongProdPi_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
    · have hi := h (e i)
      simp only [Equiv.piCongr_apply_apply, RelIso.coe_fn_toEquiv, EmbeddingLike.apply_eq_iff_eq,
        (f i).map_adj_iff] at hi
      exact hi
    · rw [← e.apply_symm_apply j]
      have hj := h (e.symm j)
      simpa only [Equiv.piCongr_apply_apply, RelIso.coe_fn_toEquiv, EmbeddingLike.apply_eq_iff_eq,
        (f (e.symm j)).map_adj_iff] using hj

/-- The indexed strong product over `Fin 0` is isomorphic to `(⊤ : SimpleGraph Unit)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdPiFinZero {W : Fin 0 → Type*} (G : ∀ i, SimpleGraph (W i)) :
    strongProdPi G ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ i := i.elim0
  left_inv u := funext fun i ↦ i.elim0
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have huv : u = v := funext fun i ↦ i.elim0
    simp [huv]

/-- Splitting off coordinate `0` from an indexed strong product over `Fin (n + 1)`. -/
@[simps!]
def Iso.strongProdPiFinSucc {n : ℕ} {W : Fin (n + 1) → Type*} (G : ∀ i, SimpleGraph (W i)) :
    strongProdPi G ≃g G 0 ⊠ strongProdPi (fun i : Fin n ↦ G i.succ) where
  toFun u := (u 0, fun i ↦ u i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv u := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, strongProdPi_adj]
    constructor
    · rintro ⟨hne, h0, htail⟩
      refine ⟨fun heq ↦ hne (Prod.ext (congrFun heq 0)
        (funext fun j : Fin n ↦ congrFun heq j.succ)), Fin.cases h0 fun j ↦ ?_⟩
      · rcases htail with hteq | ⟨_, htcoord⟩
        · exact Or.inl (congrFun hteq j)
        · exact htcoord j
    · rintro ⟨hne, hcoord⟩
      have hpair : (u 0, fun i : Fin n ↦ u i.succ) ≠ (v 0, fun i : Fin n ↦ v i.succ) := by
        intro hp
        apply hne
        ext i
        refine Fin.cases (congrArg Prod.fst hp) (fun j ↦ ?_) i
        exact congrFun (congrArg Prod.snd hp) j
      refine ⟨hpair, hcoord 0, ?_⟩
      by_cases hteq : (fun i : Fin n ↦ u i.succ) = (fun i : Fin n ↦ v i.succ)
      · exact Or.inl hteq
      · exact Or.inr ⟨hteq, fun j ↦ hcoord j.succ⟩

/-- Canonical graph isomorphism `strongPow G 0 ≃g (⊤ : SimpleGraph Unit)`. -/
@[simps!, simps toEquiv]
def Iso.strongPowZero {V : Type*} (G : SimpleGraph V) :
    strongPow G 0 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv u := funext fun i ↦ i.elim0
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have huv : u = v := funext fun i ↦ i.elim0
    simp [huv]

/-- The zero-th strong power of any graph has independence number `1`. -/
theorem _root_.PaperLib.SimpleGraph.indepNum_strongPow_zero {V : Type*} (G : SimpleGraph V) :
    (strongPow G 0).indepNum = 1 := by
  rw [indepNum_eq_of_iso (Iso.strongPowZero G), indepNum_top_of_nonempty]

/-- The zero-th strong power of any graph has Shannon capacity `1`. -/
theorem shannonCapacity_strongPow_zero {V : Type*} (G : SimpleGraph V) :
    shannonCapacity (strongPow G 0) = 1 := by
  rw [(Iso.strongPowZero G).shannonCapacity_eq, shannonCapacity_top]

/-- Additive isomorphism law for strong powers:
`strongPow G (m + n) ≃g strongPow G m ⊠ strongPow G n`. -/
@[simps!, simps toEquiv]
def Iso.strongPowAdd {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    strongPow G (m + n) ≃g strongPow G m ⊠ strongPow G n where
  toFun u := (fun i ↦ u (Fin.castAdd n i), fun j ↦ u (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv u := funext (Fin.addCases (fun i ↦ Fin.append_left _ _ i) fun j ↦ Fin.append_right _ _ j)
  right_inv p := Prod.ext (funext fun i ↦ Fin.append_left _ _ i)
    (funext fun j ↦ Fin.append_right _ _ j)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, strongPow_adj]
    constructor
    · rintro ⟨hne, hm, hn⟩
      refine ⟨fun heq ↦ hne (Prod.ext (funext fun i ↦ congrFun heq (Fin.castAdd n i))
        (funext fun j ↦ congrFun heq (Fin.natAdd m j))), Fin.addCases ?_ ?_⟩
      · intro i
        rcases hm with hmeq | ⟨_, hmcoord⟩
        · exact Or.inl (congrFun hmeq i)
        · exact hmcoord i
      · intro j
        rcases hn with hneq | ⟨_, hncoord⟩
        · exact Or.inl (congrFun hneq j)
        · exact hncoord j
    · rintro ⟨hne, hcoord⟩
      have hpair : (fun i ↦ u (Fin.castAdd n i), fun j ↦ u (Fin.natAdd m j)) ≠
          (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd m j)) := by
        intro hp
        apply hne
        ext k
        refine Fin.addCases (fun i ↦ congrFun (congrArg Prod.fst hp) i)
          (fun j ↦ congrFun (congrArg Prod.snd hp) j) k
      refine ⟨hpair, ?_, ?_⟩
      · by_cases hmeq : (fun i : Fin m ↦ u (Fin.castAdd n i)) = fun i ↦ v (Fin.castAdd n i)
        · exact Or.inl hmeq
        · exact Or.inr ⟨hmeq, fun i ↦ hcoord (Fin.castAdd n i)⟩
      · by_cases hneq : (fun j : Fin n ↦ u (Fin.natAdd m j)) = fun j ↦ v (Fin.natAdd m j)
        · exact Or.inl hneq
        · exact Or.inr ⟨hneq, fun j ↦ hcoord (Fin.natAdd m j)⟩

/-- Multiplicative isomorphism law for strong powers:
`strongPow G (m * n) ≃g strongPow (strongPow G m) n`. -/
@[simps!, simps toEquiv]
def Iso.strongPowMul {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    strongPow G (m * n) ≃g strongPow (strongPow G m) n where
  toFun u j i := u (finProdFinEquiv (i, j))
  invFun U k := U (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv u := funext fun k ↦ congrArg u (finProdFinEquiv.apply_symm_apply k)
  right_inv U := funext fun j ↦ funext fun i ↦ by
    change U (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = U j i
    rw [finProdFinEquiv.symm_apply_apply]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongPow_adj]
    constructor
    · rintro ⟨hne, houter⟩
      refine ⟨fun heq ↦ hne (funext fun j ↦ funext fun i ↦
        congrFun heq (finProdFinEquiv (i, j))), fun k ↦ ?_⟩
      have hk := houter (finProdFinEquiv.symm k).2
      rcases hk with heqj | ⟨_, hinner⟩
      · left
        have heval := congrFun heqj (finProdFinEquiv.symm k).1
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply k] at heval
      · have hi := hinner (finProdFinEquiv.symm k).1
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply k] at hi
    · rintro ⟨hne, hcoord⟩
      refine ⟨fun heq ↦ hne (funext fun k ↦ by
        have hfun := congrFun (congrFun heq (finProdFinEquiv.symm k).2)
          (finProdFinEquiv.symm k).1
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply k] at hfun), fun j ↦ ?_⟩
      by_cases heqj : (fun i : Fin m ↦ u (finProdFinEquiv (i, j))) =
          fun i ↦ v (finProdFinEquiv (i, j))
      · exact Or.inl heqj
      · exact Or.inr ⟨heqj, fun i ↦ hcoord (finProdFinEquiv (i, j))⟩

/-- Strong powers distribute over binary strong products:
`strongPow (G ⊠ H) k ≃g strongPow G k ⊠ strongPow H k`. -/
@[simps!, simps toEquiv]
def Iso.strongProdStrongPow {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    strongPow (G ⊠ H) k ≃g strongPow G k ⊠ strongPow H k where
  toEquiv := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ V) (fun _ ↦ W)
  map_rel_iff' {u v} := by
    simp only [strongProd_adj, strongPow_adj, Equiv.arrowProdEquivProdArrow_apply, ne_eq,
      Prod.mk.injEq, not_and]
    constructor
    · rintro ⟨hne, hL, hR⟩
      refine ⟨fun heq ↦ hne (funext fun i ↦ congrArg Prod.fst (congrFun heq i))
        (funext fun i ↦ congrArg Prod.snd (congrFun heq i)), fun i ↦ ?_⟩
      by_cases hui : u i = v i
      · exact Or.inl hui
      · refine Or.inr ⟨hui, ?_, ?_⟩
        · rcases hL with hLeq | ⟨_, hLc⟩
          · exact Or.inl (congrFun hLeq i)
          · exact hLc i
        · rcases hR with hReq | ⟨_, hRc⟩
          · exact Or.inl (congrFun hReq i)
          · exact hRc i
    · rintro ⟨hne, hcoord⟩
      refine ⟨fun h1 h2 ↦ hne (funext fun i ↦ Prod.ext (congrFun h1 i) (congrFun h2 i)), ?_, ?_⟩
      · by_cases hLeq : (fun i ↦ (u i).1) = fun i ↦ (v i).1
        · exact Or.inl hLeq
        · refine Or.inr ⟨hLeq, fun i ↦ ?_⟩
          rcases hcoord i with hui | ⟨_, h1, _⟩
          · exact Or.inl (congrArg Prod.fst hui)
          · exact h1
      · by_cases hReq : (fun i ↦ (u i).2) = fun i ↦ (v i).2
        · exact Or.inl hReq
        · refine Or.inr ⟨hReq, fun i ↦ ?_⟩
          rcases hcoord i with hui | ⟨_, _, h2⟩
          · exact Or.inl (congrArg Prod.snd hui)
          · exact h2

/-- Right distributivity of the strong product over binary disjoint graph sums:
`G ⊠ (H₁ ⊕g H₂) ≃g (G ⊠ H₁) ⊕g (G ⊠ H₂)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdSumDistribRight {V W₁ W₂ : Type*} (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) : G ⊠ (H₁ ⊕g H₂) ≃g (G ⊠ H₁) ⊕g (G ⊠ H₂) where
  toEquiv := Equiv.prodSumDistrib V W₁ W₂
  map_rel_iff' {x y} := by
    rcases x with ⟨a, u | u⟩ <;> rcases y with ⟨b, v | v⟩ <;>
      simp [strongProd_adj, Prod.ext_iff]

/-- Left unit law for the strong product with `(⊤ : SimpleGraph Unit)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdUnitLeft {V : Type*} (G : SimpleGraph V) :
    (⊤ : SimpleGraph Unit) ⊠ G ≃g G where
  toEquiv := Equiv.uniqueProd V Unit
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩, u⟩; rcases y with ⟨⟨⟩, v⟩
    simp only [Equiv.uniqueProd_apply, strongProd_adj, ne_eq, Prod.mk.injEq, true_and, true_or]
    exact ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inr hadj⟩, fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

/-- Right unit law for the strong product with `(⊤ : SimpleGraph Unit)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdUnitRight {V : Type*} (G : SimpleGraph V) :
    G ⊠ (⊤ : SimpleGraph Unit) ≃g G where
  toEquiv := Equiv.prodUnique V Unit
  map_rel_iff' {x y} := by
    rcases x with ⟨u, ⟨⟩⟩; rcases y with ⟨v, ⟨⟩⟩
    simp only [Equiv.prodUnique_apply, strongProd_adj, ne_eq, Prod.mk.injEq, and_true, true_or]
    exact ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inr hadj⟩, fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

/-- Canonical graph isomorphism `G ⊕g H ≃g H` when `V` is empty. -/
@[simps!, simps toEquiv]
def Iso.sumIsEmptyLeft {V W : Type*} [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g H where
  toEquiv := Equiv.emptySum V W
  map_rel_iff' {x y} := by
    rcases x with x | x
    · exact isEmptyElim x
    · rcases y with y | y
      · exact isEmptyElim y
      · simp

/-- Canonical graph isomorphism `G ⊕g H ≃g G` when `W` is empty. -/
@[simps!, simps toEquiv]
def Iso.sumIsEmptyRight {V W : Type*} [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g G where
  toEquiv := Equiv.sumEmpty V W
  map_rel_iff' {x y} := by
    rcases x with x | x
    · rcases y with y | y
      · simp
      · exact isEmptyElim y
    · exact isEmptyElim x

/-- Congruence graph isomorphism for indexed disjoint unions under an index bijection `e` and
fiberwise graph isomorphisms `f i : G₁ i ≃g G₂ (e i)`. -/
@[simps!, simps toEquiv]
def Iso.disjointUnionCongr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}
    {G₁ : ∀ i, SimpleGraph (W₁ i)} {G₂ : ∀ j, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (f : ∀ i, G₁ i ≃g G₂ (e i)) :
    disjointUnion G₁ ≃g disjointUnion G₂ where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (f i).toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    change (disjointUnion G₂).Adj ⟨e i, f i u⟩ ⟨e j, f j v⟩ ↔
      (disjointUnion G₁).Adj ⟨i, u⟩ ⟨j, v⟩
    rw [disjointUnion_adj, disjointUnion_adj]
    constructor
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      have hij : i = j := e.injective h
      subst hij
      exact ⟨rfl, (f i).map_adj_iff.mp hadj⟩
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      subst h
      exact ⟨rfl, (f i).map_adj_iff.mpr hadj⟩

/-- Left distributivity of the strong product over an indexed disjoint union:
`G ⊠ disjointUnion A ≃g disjointUnion (fun i ↦ G ⊠ A i)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdDisjointUnionDistribLeft {ι V : Type*} {W : ι → Type*} (G : SimpleGraph V)
    (A : ∀ i, SimpleGraph (W i)) :
    G ⊠ disjointUnion A ≃g disjointUnion (fun i ↦ G ⊠ A i) where
  toFun p := ⟨p.2.1, (p.1, p.2.2)⟩
  invFun q := (q.2.1, ⟨q.1, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨v₁, ⟨i, w₁⟩⟩; rcases y with ⟨v₂, ⟨j, w₂⟩⟩
    change (disjointUnion (fun i ↦ G ⊠ A i)).Adj ⟨i, (v₁, w₁)⟩ ⟨j, (v₂, w₂)⟩ ↔
      (G ⊠ disjointUnion A).Adj (v₁, ⟨i, w₁⟩) (v₂, ⟨j, w₂⟩)
    rw [disjointUnion_adj, strongProd_adj]
    constructor
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      subst h
      dsimp only at hadj
      rw [strongProd_adj] at hadj
      rcases hadj with ⟨hne, h1, h2⟩
      refine ⟨fun hp ↦ ?_, h1, h2.imp (fun hw ↦ Sigma.ext rfl (heq_of_eq hw)) fun hw ↦ ⟨rfl, hw⟩⟩
      have hfst : v₁ = v₂ := congrArg Prod.fst hp
      have hsnd : (⟨i, w₁⟩ : Σ a, W a) = ⟨i, w₂⟩ := congrArg Prod.snd hp
      exact hne (Prod.ext hfst (eq_of_heq (Sigma.mk.inj hsnd).2))
    · rintro ⟨hne, h1, h2⟩
      have hij : i = j := by
        rcases h2 with h2 | ⟨h, _⟩
        · exact congrArg Sigma.fst h2
        · exact h
      subst hij
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [strongProd_adj]
      refine ⟨fun hp ↦ ?_, h1, ?_⟩
      · have hfst : v₁ = v₂ := congrArg Prod.fst hp
        have hsnd : w₁ = w₂ := congrArg Prod.snd hp
        exact hne (Prod.ext hfst (congrArg (Sigma.mk i) hsnd))
      · rcases h2 with h2 | ⟨_, h2⟩
        · exact Or.inl (eq_of_heq (Sigma.mk.inj h2).2)
        · exact Or.inr h2

/-- Right distributivity of the strong product over an indexed disjoint union:
`disjointUnion A ⊠ G ≃g disjointUnion (fun i ↦ A i ⊠ G)`. -/
@[simps!, simps toEquiv]
def Iso.strongProdDisjointUnionDistribRight {ι V : Type*} {W : ι → Type*}
    (A : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    disjointUnion A ⊠ G ≃g disjointUnion (fun i ↦ A i ⊠ G) where
  toFun p := ⟨p.1.1, (p.1.2, p.2)⟩
  invFun q := (⟨q.1, q.2.1⟩, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨i, w₁⟩, v₁⟩; rcases y with ⟨⟨j, w₂⟩, v₂⟩
    change (disjointUnion (fun i ↦ A i ⊠ G)).Adj ⟨i, (w₁, v₁)⟩ ⟨j, (w₂, v₂)⟩ ↔
      (disjointUnion A ⊠ G).Adj (⟨i, w₁⟩, v₁) (⟨j, w₂⟩, v₂)
    rw [disjointUnion_adj, strongProd_adj]
    constructor
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      subst h
      dsimp only at hadj
      rw [strongProd_adj] at hadj
      rcases hadj with ⟨hne, h1, h2⟩
      refine ⟨fun hp ↦ ?_,
        h1.imp (fun hw ↦ Sigma.ext rfl (heq_of_eq hw)) fun hw ↦ ⟨rfl, hw⟩, h2⟩
      have hfst : (⟨i, w₁⟩ : Σ a, W a) = ⟨i, w₂⟩ := congrArg Prod.fst hp
      have hsnd : v₁ = v₂ := congrArg Prod.snd hp
      exact hne (Prod.ext (eq_of_heq (Sigma.mk.inj hfst).2) hsnd)
    · rintro ⟨hne, h1, h2⟩
      have hij : i = j := by
        rcases h1 with h1 | ⟨h, _⟩
        · exact congrArg Sigma.fst h1
        · exact h
      subst hij
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [strongProd_adj]
      refine ⟨fun hp ↦ ?_, ?_, h2⟩
      · have hfst : w₁ = w₂ := congrArg Prod.fst hp
        have hsnd : v₁ = v₂ := congrArg Prod.snd hp
        exact hne (Prod.ext (congrArg (Sigma.mk i) hfst) hsnd)
      · rcases h1 with h1 | ⟨_, h1⟩
        · exact Or.inl (eq_of_heq (Sigma.mk.inj h1).2)
        · exact Or.inr h1

/-- Strong powers of an indexed disjoint union split as the disjoint union of indexed strong
products along fiber-index profiles `φ : Fin k → ι`:
`strongPow (disjointUnion A) k ≃g`
`disjointUnion (fun φ : Fin k → ι ↦ strongProdPi (fun t ↦ A (φ t)))`. -/
@[simps!, simps toEquiv]
def Iso.disjointUnionStrongPow {ι : Type*} {W : ι → Type*} (A : ∀ i, SimpleGraph (W i))
    (k : ℕ) :
    strongPow (disjointUnion A) k ≃g
      disjointUnion (fun φ : Fin k → ι ↦ strongProdPi (fun t ↦ A (φ t))) where
  toFun f := ⟨fun t ↦ (f t).1, fun t ↦ (f t).2⟩
  invFun p t := ⟨p.1 t, p.2 t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {f g} := by
    have h_iff : ∀ p₁ p₂ : Σ φ : Fin k → ι, ∀ t : Fin k, W (φ t),
        (disjointUnion (fun φ : Fin k → ι ↦ strongProdPi (fun t ↦ A (φ t)))).Adj p₁ p₂ ↔
          (strongPow (disjointUnion A) k).Adj (fun t ↦ ⟨p₁.1 t, p₁.2 t⟩)
            (fun t ↦ ⟨p₂.1 t, p₂.2 t⟩) := by
      rintro ⟨φ₁, u₁⟩ ⟨φ₂, u₂⟩
      rw [disjointUnion_adj, strongPow_adj]
      constructor
      · rintro ⟨hφ, hadj⟩
        dsimp only at hφ hadj
        subst hφ
        rw [strongProdPi_adj] at hadj
        rcases hadj with ⟨hne, hcoord⟩
        refine ⟨fun hfg ↦ hne (funext fun t ↦ eq_of_heq (Sigma.mk.inj (congrFun hfg t)).2),
          fun t ↦ ?_⟩
        rcases hcoord t with heq | hadjt
        · exact Or.inl (congrArg (Sigma.mk (φ₁ t)) heq)
        · exact Or.inr ⟨rfl, hadjt⟩
      · rintro ⟨hne, hcoord⟩
        have hφ : φ₁ = φ₂ := funext fun t ↦ by
          rcases hcoord t with heq | ⟨h, _⟩
          · exact congrArg Sigma.fst heq
          · exact h
        subst hφ
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [strongProdPi_adj]
        refine ⟨fun heq ↦ hne (funext fun t ↦ congrArg (Sigma.mk (φ₁ t)) (congrFun heq t)),
          fun t ↦ ?_⟩
        rcases hcoord t with heq | ⟨_, hadjt⟩
        · exact Or.inl (eq_of_heq (Sigma.mk.inj heq).2)
        · exact Or.inr hadjt
    dsimp only [Equiv.coe_fn_mk]
    exact h_iff ⟨fun t ↦ (f t).1, fun t ↦ (f t).2⟩ ⟨fun t ↦ (g t).1, fun t ↦ (g t).2⟩

private lemma coe_orderIsoOfFin_eq_of_eq {n m₁ m₂ : ℕ} {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂)
    (h₁ : s₁.card = m₁) (h₂ : s₂.card = m₂) (hm : m₁ = m₂) (j : Fin m₁) :
    (s₁.orderIsoOfFin h₁ j).1 = (s₂.orderIsoOfFin h₂ (j.cast hm)).1 := by
  subst hs; subst h₁; subst h₂; rfl

private lemma sigma_pair_fin_ext {n : ℕ} {V W : Type*} {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂)
    {u₁ : Fin s₁.card → V} {v₁ : Fin (n - s₁.card) → W}
    {u₂ : Fin s₂.card → V} {v₂ : Fin (n - s₂.card) → W}
    (hu : ∀ j : Fin s₁.card, u₁ j = u₂ (j.cast (congrArg Finset.card hs)))
    (hv : ∀ k : Fin (n - s₁.card), v₁ k = v₂ (k.cast (by rw [hs]))) :
    (⟨s₁, (u₁, v₁)⟩ :
      Σ s : Finset (Fin n), (Fin s.card → V) × (Fin (n - s.card) → W)) = ⟨s₂, (u₂, v₂)⟩ := by
  subst hs
  exact congrArg (Sigma.mk s₁) (Prod.ext (funext hu) (funext hv))

private lemma compl_card_finset_fin {n : ℕ} (s : Finset (Fin n)) : sᶜ.card = n - s.card := by
  rw [Finset.card_compl, Fintype.card_fin]

private lemma isLeft_eq_of_eq_or_sum_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (h : x = y ∨ (G ⊕g H).Adj x y) : x.isLeft = y.isLeft := by
  rcases x with a | a <;> rcases y with b | b <;> simp_all

/-- Binomial disjoint-union decomposition of `strongPow (G ⊕g H) n` indexed by the left-support
subset `s = Finset.univ.filter (fun i ↦ (f i).isLeft) : Finset (Fin n)`. -/
@[simps!, simps toEquiv]
def Iso.sumStrongPowFinset {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :
    strongPow (G ⊕g H) n ≃g
      disjointUnion (fun s : Finset (Fin n) ↦ strongPow G s.card ⊠ strongPow H (n - s.card)) where
  toFun f :=
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ (f i).isLeft
    let eL := s.orderIsoOfFin rfl
    let eR := sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])
    ⟨s,
      (fun j ↦ match hf : f (eL j).1 with
        | .inl v => v
        | .inr _ => False.elim (by
            have hmem : (f (eL j).1).isLeft = true := (Finset.mem_filter.mp (eL j).2).2
            rw [hf] at hmem
            simp at hmem),
       fun k ↦ match hf : f (eR k).1 with
        | .inr w => w
        | .inl _ => False.elim (by
            have hmem : (f (eR k).1).isLeft ≠ true := fun ht ↦
              Finset.mem_compl.mp (eR k).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
            rw [hf] at hmem
            simp at hmem))⟩
  invFun p i :=
    let eL := p.1.orderIsoOfFin rfl
    let eR := p.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])
    if hi : i ∈ p.1 then .inl (p.2.1 (eL.symm ⟨i, hi⟩))
    else .inr (p.2.2 (eR.symm ⟨i, Finset.mem_compl.mpr hi⟩))
  left_inv f := by
    ext i
    dsimp only
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ (f i).isLeft
    rcases hfi : f i with v | w
    · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfi]⟩
      rw [dite_eq_left hi]
      have hs : ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i :=
        congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      have hsub : f ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 =
          Sum.inl v := by rw [hs, hfi]
      split
      · next v0 hv0 => rw [hsub] at hv0; cases hv0; rfl
      · next _ hv0 => rw [hsub] at hv0; cases hv0
    · have hi : i ∉ s := fun hm ↦ by
        have hL := (Finset.mem_filter.mp hm).2
        simp [hfi] at hL
      rw [dite_eq_right hi]
      have hcs : ((sᶜ.orderIsoOfFin (compl_card_finset_fin s))
          ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
            ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i :=
        congrArg Subtype.val ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).apply_symm_apply
          ⟨i, Finset.mem_compl.mpr hi⟩)
      have hsub : f ((sᶜ.orderIsoOfFin (compl_card_finset_fin s))
          ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
            ⟨i, Finset.mem_compl.mpr hi⟩)).1 = Sum.inr w := by rw [hcs, hfi]
      split
      · next w0 hw0 => rw [hsub] at hw0; cases hw0; rfl
      · next _ hw0 => rw [hsub] at hw0; cases hw0
  right_inv p := by
    rcases p with ⟨s, u, v⟩
    dsimp only
    let f : Fin n → V ⊕ W := fun i ↦
      if hi : i ∈ s then .inl (u ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩))
      else .inr (v ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
        ⟨i, Finset.mem_compl.mpr hi⟩))
    let s' : Finset (Fin n) := Finset.univ.filter fun i ↦ (f i).isLeft
    have hs : s' = s := by
      ext i
      simp only [s', f, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi <;> simp [hi]
    refine sigma_pair_fin_ext hs (fun j ↦ ?_) (fun k ↦ ?_)
    · have hj_mem : (s'.orderIsoOfFin rfl j).1 ∈ s := hs ▸ (s'.orderIsoOfFin rfl j).2
      have hmatch : f (s'.orderIsoOfFin rfl j).1 =
          Sum.inl (u ((s.orderIsoOfFin rfl).symm ⟨(s'.orderIsoOfFin rfl j).1, hj_mem⟩)) :=
        dite_eq_left hj_mem
      split
      · next v0 hv0 =>
        change f (s'.orderIsoOfFin rfl j).1 = Sum.inl v0 at hv0
        rw [hmatch] at hv0
        cases hv0
        congr 1
        apply (s.orderIsoOfFin rfl).symm_apply_eq.mpr
        apply Subtype.ext
        exact coe_orderIsoOfFin_eq_of_eq hs rfl rfl (congrArg Finset.card hs) j
      · next w0 hv0 =>
        change f (s'.orderIsoOfFin rfl j).1 = Sum.inr w0 at hv0
        rw [hmatch] at hv0
        cases hv0
    · have hk_not : (s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).1 ∉ s := by
        have hk_mem := (s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).2
        rw [Finset.mem_compl] at hk_mem
        intro h_in
        rw [← hs] at h_in
        exact hk_mem h_in
      have hmatch : f (s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).1 =
          Sum.inr (v ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
            ⟨(s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).1,
              Finset.mem_compl.mpr hk_not⟩)) :=
        dite_eq_right hk_not
      split
      · next w0 hw0 =>
        change f (s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).1 = Sum.inr w0 at hw0
        rw [hmatch] at hw0
        cases hw0
        congr 1
        apply (sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm_apply_eq.mpr
        apply Subtype.ext
        exact coe_orderIsoOfFin_eq_of_eq (congrArg (fun t : Finset (Fin n) ↦ tᶜ) hs)
          (compl_card_finset_fin s') (compl_card_finset_fin s) (by rw [hs]) k
      · next v0 hw0 =>
        change f (s'ᶜ.orderIsoOfFin (compl_card_finset_fin s') k).1 = Sum.inl v0 at hw0
        rw [hmatch] at hw0
        cases hw0
  map_rel_iff' {f g} := by
    let inv : (Σ s : Finset (Fin n), (Fin s.card → V) × (Fin (n - s.card) → W)) →
        (Fin n → V ⊕ W) := fun p i ↦
      if hi : i ∈ p.1 then .inl (p.2.1 ((p.1.orderIsoOfFin rfl).symm ⟨i, hi⟩))
      else .inr (p.2.2 ((p.1ᶜ.orderIsoOfFin (compl_card_finset_fin p.1)).symm
        ⟨i, Finset.mem_compl.mpr hi⟩))
    have h_iff : ∀ p₁ p₂ : Σ s : Finset (Fin n), (Fin s.card → V) × (Fin (n - s.card) → W),
        (disjointUnion (fun s : Finset (Fin n) ↦
          strongPow G s.card ⊠ strongPow H (n - s.card))).Adj p₁ p₂ ↔
        (strongPow (G ⊕g H) n).Adj (inv p₁) (inv p₂) := by
      rintro ⟨s₁, u₁, v₁⟩ ⟨s₂, u₂, v₂⟩
      constructor
      · rintro ⟨hs, hadj⟩
        dsimp only at hs hadj
        subst hs
        dsimp only at hadj
        rw [strongProd_adj] at hadj
        rcases hadj with ⟨hne, hL, hR⟩
        rw [strongPow_adj]
        refine ⟨fun heq ↦ hne (Prod.ext ?_ ?_), fun i ↦ ?_⟩
        · exact funext fun j ↦ by
            have heval := congrFun heq (s₁.orderIsoOfFin rfl j).1
            have hmem : (s₁.orderIsoOfFin rfl j).1 ∈ s₁ := (s₁.orderIsoOfFin rfl j).2
            dsimp only [inv] at heval
            rw [dite_eq_left hmem, dite_eq_left hmem, (s₁.orderIsoOfFin rfl).symm_apply_apply,
              Sum.inl.injEq] at heval
            exact heval
        · exact funext fun k ↦ by
            have hmemc : ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1 ∈ s₁ᶜ :=
              ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).2
            have hnot : ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1 ∉ s₁ :=
              Finset.mem_compl.mp hmemc
            have heval := congrFun heq
              ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1
            dsimp only [inv] at heval
            rw [dite_eq_right hnot, dite_eq_right hnot,
              (s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)).symm_apply_apply,
              Sum.inr.injEq] at heval
            exact heval
        · by_cases hi : i ∈ s₁
          · simp only [inv, hi, ↓reduceDIte]
            set j := (s₁.orderIsoOfFin rfl).symm ⟨i, hi⟩
            rcases hL with rfl | ⟨_, hLc⟩
            · exact Or.inl rfl
            · refine (hLc j).imp (fun hj ↦ ?_) fun hj ↦ sum_adj_inl.mpr hj
              dsimp only at hj
              rw [hj]
          · simp only [inv, hi, ↓reduceDIte]
            set k := (s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)).symm
              ⟨i, Finset.mem_compl.mpr hi⟩
            rcases hR with rfl | ⟨_, hRc⟩
            · exact Or.inl rfl
            · refine (hRc k).imp (fun hk ↦ ?_) fun hk ↦ sum_adj_inr.mpr hk
              dsimp only at hk
              rw [hk]
      · rw [strongPow_adj]
        rintro ⟨hne, hcoord⟩
        have hs : s₁ = s₂ := by
          ext i
          have his := isLeft_eq_of_eq_or_sum_adj (hcoord i)
          by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [inv]
        subst hs
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [strongProd_adj]
        refine ⟨fun hp ↦ hne (congrArg inv (congrArg (Sigma.mk s₁) hp)), ?_, ?_⟩
        · by_cases hu : u₁ = u₂
          · exact Or.inl hu
          · refine Or.inr ⟨hu, fun j ↦ ?_⟩
            have hmem : (s₁.orderIsoOfFin rfl j).1 ∈ s₁ := (s₁.orderIsoOfFin rfl j).2
            have hj := hcoord (s₁.orderIsoOfFin rfl j).1
            dsimp only [inv] at hj
            rw [dite_eq_left hmem, dite_eq_left hmem, (s₁.orderIsoOfFin rfl).symm_apply_apply,
              Sum.inl.injEq, sum_adj_inl] at hj
            exact hj
        · by_cases hv : v₁ = v₂
          · exact Or.inl hv
          · refine Or.inr ⟨hv, fun k ↦ ?_⟩
            have hmemc : ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1 ∈ s₁ᶜ :=
              ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).2
            have hnot : ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1 ∉ s₁ :=
              Finset.mem_compl.mp hmemc
            have hk := hcoord ((s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)) k).1
            dsimp only [inv] at hk
            rw [dite_eq_right hnot, dite_eq_right hnot,
              (s₁ᶜ.orderIsoOfFin (compl_card_finset_fin s₁)).symm_apply_apply,
              Sum.inr.injEq, sum_adj_inr] at hk
            exact hk
    let toF : (Fin n → V ⊕ W) →
        Σ s : Finset (Fin n), (Fin s.card → V) × (Fin (n - s.card) → W) := fun f ↦
      let s : Finset (Fin n) := Finset.univ.filter fun i ↦ (f i).isLeft
      let eL := s.orderIsoOfFin rfl
      let eR := sᶜ.orderIsoOfFin (compl_card_finset_fin s)
      ⟨s,
        (fun j ↦ match hf : f (eL j).1 with
          | .inl v => v
          | .inr _ => False.elim (by
              have hmem : (f (eL j).1).isLeft = true := (Finset.mem_filter.mp (eL j).2).2
              rw [hf] at hmem
              simp at hmem),
         fun k ↦ match hf : f (eR k).1 with
          | .inr w => w
          | .inl _ => False.elim (by
              have hmem : (f (eR k).1).isLeft ≠ true := fun ht ↦
                Finset.mem_compl.mp (eR k).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
              rw [hf] at hmem
              simp at hmem))⟩
    have h_inv_toF : ∀ h : Fin n → V ⊕ W, inv (toF h) = h := by
      intro h
      ext i
      dsimp only [inv, toF]
      let s : Finset (Fin n) := Finset.univ.filter fun i ↦ (h i).isLeft
      rcases hhi : h i with v | w
      · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hhi]⟩
        rw [dite_eq_left hi]
        have hs : ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hsub : h ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 =
            Sum.inl v := by rw [hs, hhi]
        split
        · next v0 hv0 => rw [hsub] at hv0; cases hv0; rfl
        · next _ hv0 => rw [hsub] at hv0; cases hv0
      · have hi : i ∉ s := fun hm ↦ by
          have hL := (Finset.mem_filter.mp hm).2
          simp [hhi] at hL
        rw [dite_eq_right hi]
        have hcs : ((sᶜ.orderIsoOfFin (compl_card_finset_fin s))
            ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
              ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i :=
          congrArg Subtype.val ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).apply_symm_apply
            ⟨i, Finset.mem_compl.mpr hi⟩)
        have hsub : h ((sᶜ.orderIsoOfFin (compl_card_finset_fin s))
            ((sᶜ.orderIsoOfFin (compl_card_finset_fin s)).symm
              ⟨i, Finset.mem_compl.mpr hi⟩)).1 = Sum.inr w := by rw [hcs, hhi]
        split
        · next w0 hw0 => rw [hsub] at hw0; cases hw0; rfl
        · next _ hw0 => rw [hsub] at hw0; cases hw0
    change (disjointUnion (fun s : Finset (Fin n) ↦
      strongPow G s.card ⊠ strongPow H (n - s.card))).Adj (toF f) (toF g) ↔
      (strongPow (G ⊕g H) n).Adj f g
    rw [h_iff (toF f) (toF g), h_inv_toF f, h_inv_toF g]

@[simp]
theorem Iso.sumStrongPowFinset_apply_fst {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (n : ℕ) (f : Fin n → V ⊕ W) :
    (Iso.sumStrongPowFinset G H n f).1 = Finset.univ.filter fun i ↦ (f i).isLeft :=
  rfl

/-- Binomial independence-number formula for strong powers of a disjoint sum:
`(strongPow (G ⊕g H) n).indepNum` equals
`∑ k ∈ Finset.range (n + 1), n.choose k * (strongPow G k ⊠ strongPow H (n - k)).indepNum`. -/
theorem indepNum_sum_strongPow {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (n : ℕ) :
    (strongPow (G ⊕g H) n).indepNum =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (strongPow G k ⊠ strongPow H (n - k)).indepNum := by
  classical
  rw [indepNum_eq_of_iso (Iso.sumStrongPowFinset G H n), indepNum_disjointUnion]
  have hmap : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))), s.card ∈ Finset.range (n + 1) :=
    fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to' hmap
    (fun k ↦ (strongPow G k ⊠ strongPow H (n - k)).indepNum)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard_choose : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_choose]
  refine Finset.card_bij (fun s _ ↦ s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ h) (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hs).2⟩, rfl⟩

end StrongPowerAlgebra

/-! ### 2. Fekete Convergence and Core Shannon Capacity Calculus -/

section ShannonPowerCapacity

/-- Any nonempty finite simple graph has independence number at least `1`. -/
theorem _root_.PaperLib.SimpleGraph.one_le_indepNum {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by simp
  simpa using hind.card_le_indepNum

/-- Any nonempty finite simple graph has Shannon capacity at least `1`. -/
theorem one_le_shannonCapacity {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ shannonCapacity G :=
  (by exact_mod_cast PaperLib.SimpleGraph.one_le_indepNum G : (1 : ℝ) ≤ G.indepNum).trans
    (indepNum_le_shannonCapacity G)

/-- Supermultiplicativity of independence numbers across strong powers:
`(strongPow G m).indepNum * (strongPow G n).indepNum ≤ (strongPow G (m + n)).indepNum`. -/
theorem indepNum_strongPow_mul_le {V : Type*} [Finite V] (G : SimpleGraph V) (m n : ℕ) :
    (strongPow G m).indepNum * (strongPow G n).indepNum ≤ (strongPow G (m + n)).indepNum := by
  rw [indepNum_eq_of_iso (Iso.strongPowAdd G m n)]
  exact (strongPow G m).indepNum_mul_le_strongProd (strongPow G n)

/-- **Fekete's limit theorem for Shannon capacity**: for every finite simple graph `G`,
`((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))` converges to `shannonCapacity G` as `k → ∞`. -/
theorem tendsto_indepNum_strongPow_rpow_shannonCapacity {V : Type*} [Finite V] (G : SimpleGraph V) :
    Filter.Tendsto (fun k : ℕ ↦ ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ)))
      Filter.atTop (𝓝 (shannonCapacity G)) := by
  by_cases hV : Nonempty V
  · have : Fintype V := Fintype.ofFinite V
    let a : ℕ → ℝ := fun k ↦ ((strongPow G k).indepNum : ℝ)
    have ha_ge : ∀ k : ℕ, 1 ≤ a k := fun k ↦ by
      have hne : Nonempty (Fin k → V) := ⟨fun _ ↦ Classical.choice hV⟩
      dsimp only [a]
      exact_mod_cast (PaperLib.SimpleGraph.one_le_indepNum (strongPow G k))
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ zero_lt_one.trans_le (ha_ge k)
    let u : ℕ → ℝ := fun k ↦ (a k)⁻¹
    have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ inv_nonneg.mpr (ha_pos k).le
    have hu_sub : Submultiplicative u := fun m n ↦ by
      have hmul : a m * a n ≤ a (m + n) := by
        dsimp only [a]
        exact_mod_cast G.indepNum_strongPow_mul_le m n
      dsimp only [u]
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos (ha_pos m) (ha_pos n)) hmul
    have hlim := hu_sub.tendsto_lim hu_nonneg
    have hlim_pos : 0 < hu_sub.lim := by
      have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have hle_lim : (Fintype.card V : ℝ)⁻¹ ≤ hu_sub.lim := by
        refine le_csInf ⟨u 1 ^ ((1 : ℕ) : ℝ)⁻¹, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
        rintro _ ⟨k, hk, rfl⟩
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
        have hcard_le : a k ≤ (Fintype.card V : ℝ) ^ k := by
          dsimp only [a]
          exact_mod_cast G.strongPow_indepNum_le_card_pow k
        have hrpow_le : a k ^ (k : ℝ)⁻¹ ≤ Fintype.card V := by
          calc a k ^ (k : ℝ)⁻¹
            _ ≤ ((Fintype.card V : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow (ha_pos k).le hcard_le (by positivity)
            _ = Fintype.card V := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le,
                mul_inv_cancel₀ hk_ne, Real.rpow_one]
        have harpow_pos : 0 < a k ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha_pos k) _
        dsimp only [u]
        rw [Real.inv_rpow (ha_pos k).le]
        exact inv_anti₀ harpow_pos hrpow_le
      exact (inv_pos.mpr hcard_pos).trans_le hle_lim
    have hlim_inv : Filter.Tendsto (fun k : ℕ ↦ (u k ^ (k : ℝ)⁻¹)⁻¹) Filter.atTop
        (𝓝 hu_sub.lim⁻¹) := hlim.inv₀ hlim_pos.ne'
    have hseq_eq : (fun k : ℕ ↦ (u k ^ (k : ℝ)⁻¹)⁻¹) = fun k : ℕ ↦ a k ^ (1 / (k : ℝ)) := by
      ext k
      simp only [u, Real.inv_rpow (ha_pos k).le, inv_inv, one_div]
    have hcap_eq : hu_sub.lim⁻¹ = shannonCapacity G := by
      have hcap_pos : 0 < shannonCapacity G := zero_lt_one.trans_le G.one_le_shannonCapacity
      refine le_antisymm ?_ ?_
      · rw [← inv_inv (shannonCapacity G)]
        refine inv_anti₀ (inv_pos.mpr hcap_pos) ?_
        refine le_csInf ⟨u 1 ^ ((1 : ℕ) : ℝ)⁻¹, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
        rintro _ ⟨k, hk, rfl⟩
        have hle : a k ^ (k : ℝ)⁻¹ ≤ shannonCapacity G := by
          simpa [one_div] using G.indepNum_rpow_le_shannonCapacity hk
        have harpow_pos : 0 < a k ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha_pos k) _
        dsimp only [u]
        rw [Real.inv_rpow (ha_pos k).le]
        exact inv_anti₀ harpow_pos hle
      · refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
        rintro _ ⟨k, hk, rfl⟩
        have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
        have hle : hu_sub.lim ≤ u k ^ (k : ℝ)⁻¹ := hu_sub.lim_le_rpow hu_nonneg hk_ne
        have hinv := inv_anti₀ hlim_pos hle
        simpa [u, Real.inv_rpow (ha_pos k).le, one_div] using hinv
    rwa [hseq_eq, hcap_eq] at hlim_inv
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [shannonCapacity_eq_zero_of_isEmpty G]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have h_empty : IsEmpty (Fin k → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hk⟩)⟩
    have hk_ne : (1 / (k : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk))
    dsimp only
    rw [(strongPow G k).indepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow hk_ne]

/-- **Supermultiplicativity of Shannon capacity under strong products**:
`shannonCapacity G * shannonCapacity H ≤ shannonCapacity (G ⊠ H)`. -/
theorem shannonCapacity_mul_le_strongProd {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    shannonCapacity G * shannonCapacity H ≤ shannonCapacity (G ⊠ H) := by
  have hprod := G.tendsto_indepNum_strongPow_rpow_shannonCapacity.mul
    H.tendsto_indepNum_strongPow_rpow_shannonCapacity
  have hrhs := (G ⊠ H).tendsto_indepNum_strongPow_rpow_shannonCapacity
  refine le_of_tendsto_of_tendsto' hprod hrhs fun k ↦ ?_
  have hle : (strongPow G k).indepNum * (strongPow H k).indepNum ≤
      (strongPow (G ⊠ H) k).indepNum := by
    rw [indepNum_eq_of_iso (Iso.strongProdStrongPow G H k)]
    exact (strongPow G k).indepNum_mul_le_strongProd (strongPow H k)
  have hcast : ((strongPow G k).indepNum : ℝ) * ((strongPow H k).indepNum : ℝ) ≤
      ((strongPow (G ⊠ H) k).indepNum : ℝ) := by
    exact_mod_cast hle
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hcast (by positivity)

/-- **Strong-power formula for Shannon capacity**: for every finite simple graph `G` and every
`n : ℕ` (including `n = 0`), `shannonCapacity (strongPow G n) = shannonCapacity G ^ n`. -/
theorem shannonCapacity_strongPow {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    shannonCapacity (strongPow G n) = shannonCapacity G ^ n := by
  rcases n with _ | n
  · rw [pow_zero, shannonCapacity_strongPow_zero]
  · have h_lower : ∀ m : ℕ, shannonCapacity G ^ m ≤ shannonCapacity (strongPow G m) := by
      intro m
      induction m with
      | zero => rw [pow_zero, shannonCapacity_strongPow_zero]
      | succ k ih =>
        rw [pow_succ', (Iso.strongPowSucc G k).shannonCapacity_eq]
        exact (mul_le_mul_of_nonneg_left ih (shannonCapacity_nonneg G)).trans
          (G.shannonCapacity_mul_le_strongProd (strongPow G k))
    refine le_antisymm ?_ (h_lower (n + 1))
    refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    have hnk : 1 ≤ (n + 1) * k := Nat.mul_pos (Nat.succ_pos n) hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    have hind_eq : (strongPow (strongPow G (n + 1)) k).indepNum =
        (strongPow G ((n + 1) * k)).indepNum :=
      (indepNum_eq_of_iso (Iso.strongPowMul G (n + 1) k)).symm
    have hbase : ((strongPow G ((n + 1) * k)).indepNum : ℝ) ^
        (1 / (((n + 1) * k : ℕ) : ℝ)) ≤ shannonCapacity G :=
      G.indepNum_rpow_le_shannonCapacity hnk
    have hrpow_eq : (((strongPow G ((n + 1) * k)).indepNum : ℝ) ^ (1 / (k : ℝ))) =
        (((strongPow G ((n + 1) * k)).indepNum : ℝ) ^
          (1 / (((n + 1) * k : ℕ) : ℝ))) ^ ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      field_simp [hk_ne]
    dsimp only
    rw [hind_eq, hrpow_eq]
    calc (((strongPow G ((n + 1) * k)).indepNum : ℝ) ^
          (1 / (((n + 1) * k : ℕ) : ℝ))) ^ ((n + 1 : ℕ) : ℝ)
      _ ≤ shannonCapacity G ^ ((n + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbase (by positivity)
      _ = shannonCapacity G ^ (n + 1) := Real.rpow_natCast _ _

/-- When `W` is empty, `shannonCapacity (G ⊕g H) = shannonCapacity G`. -/
theorem shannonCapacity_sum_eq_left_of_isEmpty {V W : Type*} [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : shannonCapacity (G ⊕g H) = shannonCapacity G :=
  (Iso.sumIsEmptyRight G H).shannonCapacity_eq

/-- When `V` is empty, `shannonCapacity (G ⊕g H) = shannonCapacity H`. -/
theorem shannonCapacity_sum_eq_right_of_isEmpty {V W : Type*} [IsEmpty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : shannonCapacity (G ⊕g H) = shannonCapacity H :=
  (Iso.sumIsEmptyLeft G H).shannonCapacity_eq

/-- When `V` is empty, `shannonCapacity (G ⊠ H) = 0`. -/
theorem shannonCapacity_strongProd_eq_zero_of_isEmpty_left {V W : Type*} [IsEmpty V]
    (G : SimpleGraph V) (H : SimpleGraph W) : shannonCapacity (G ⊠ H) = 0 := by
  have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.1⟩
  exact shannonCapacity_eq_zero_of_isEmpty (G ⊠ H)

/-- When `W` is empty, `shannonCapacity (G ⊠ H) = 0`. -/
theorem shannonCapacity_strongProd_eq_zero_of_isEmpty_right {V W : Type*} [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : shannonCapacity (G ⊠ H) = 0 := by
  have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.2⟩
  exact shannonCapacity_eq_zero_of_isEmpty (G ⊠ H)

/-- Exact Shannon capacity of a nonempty edgeless graph on a `[Finite V]` type:
`shannonCapacity (⊥ : SimpleGraph V) = Nat.card V`. -/
theorem shannonCapacity_bot_of_finite {V : Type*} [Finite V] [Nonempty V] :
    shannonCapacity (⊥ : SimpleGraph V) = Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  rw [shannonCapacity_bot, Nat.card_eq_fintype_card]

end ShannonPowerCapacity

/-! ### 3. Concrete $C_5$ Evaluations and Witnesses -/

section CycleFiveWitnesses

/-- The `5`-cycle has independence number `2`. -/
theorem _root_.PaperLib.SimpleGraph.indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hpair : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → ¬ (a ∈ S ∧ b ∈ S) :=
      fun a b hadj ⟨ha, hb⟩ ↦ hS.isIndepSet ha hb ((cycleGraph 5).ne_of_adj hadj) hadj
    have h01 : ¬ ((0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S) := hpair 0 1 (by decide)
    have h12 : ¬ ((1 : Fin 5) ∈ S ∧ (2 : Fin 5) ∈ S) := hpair 1 2 (by decide)
    have h23 : ¬ ((2 : Fin 5) ∈ S ∧ (3 : Fin 5) ∈ S) := hpair 2 3 (by decide)
    have h34 : ¬ ((3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S) := hpair 3 4 (by decide)
    have h40 : ¬ ((4 : Fin 5) ∈ S ∧ (0 : Fin 5) ∈ S) := hpair 4 0 (by decide)
    have hcard : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Fin.sum_univ_five] at hcard
    by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
      by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
      by_cases h4 : (4 : Fin 5) ∈ S <;> simp_all
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | decide
    simpa using hind.card_le_indepNum

/-- Explicit `5`-vertex independent set `{(0,0), (1,2), (2,4), (3,1), (4,3)}` in
`strongPow (cycleGraph 5) 2`, establishing `5 ≤ (strongPow (cycleGraph 5) 2).indepNum`. -/
theorem _root_.PaperLib.SimpleGraph.five_le_indepNum_strongPow_two_cycleGraph_five :
    5 ≤ (strongPow (cycleGraph 5) 2).indepNum := by
  let f : Fin 5 → (Fin 2 → Fin 5) := fun k ↦ ![k, 2 * k]
  have hf_inj : Function.Injective f := fun a b h ↦ by
    simpa [f] using congrFun h 0
  let S : Finset (Fin 2 → Fin 5) := Finset.univ.image f
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hS_ind : (strongPow (cycleGraph 5) 2).IsIndepSet (S : Set (Fin 2 → Fin 5)) := by
    intro u hu v hv huv hadj
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ huv (congrArg f h)
    rw [strongPow_adj] at hadj
    have h0 := hadj.2 0
    have h1 := hadj.2 1
    fin_cases a <;> fin_cases b <;>
      first | exact hab rfl | (revert h0 h1; decide)
  simpa [hS_card] using hS_ind.card_le_indepNum

private lemma cos_two_pi_mul_sub_div_five {j k : Fin 5} (hne : j ≠ k)
    (hna : ¬ (cycleGraph 5).Adj j k) :
    Real.cos (2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ)) / 5) = -Real.cos (Real.pi / 5) := by
  have hcases : (j.val : ℤ) - (k.val : ℤ) = 2 ∨ (j.val : ℤ) - (k.val : ℤ) = -2 ∨
      (j.val : ℤ) - (k.val : ℤ) = 3 ∨ (j.val : ℤ) - (k.val : ℤ) = -3 := by
    fin_cases j <;> fin_cases k <;> revert hne hna <;> decide
  have hcos_add_pi : ∀ x : ℝ, Real.cos (x + Real.pi) = -Real.cos x := fun x ↦ by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
    ring
  rcases hcases with h | h | h | h
  · have hr : (j.val : ℝ) - (k.val : ℝ) = 2 := by exact_mod_cast h
    rw [hr, show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  · have hr : (j.val : ℝ) - (k.val : ℝ) = -2 := by exact_mod_cast h
    rw [hr, show 2 * Real.pi * (-2) / 5 = -(Real.pi - Real.pi / 5) by ring,
      Real.cos_neg, Real.cos_pi_sub]
  · have hr : (j.val : ℝ) - (k.val : ℝ) = 3 := by exact_mod_cast h
    rw [hr, show 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi by ring, hcos_add_pi]
  · have hr : (j.val : ℝ) - (k.val : ℝ) = -3 := by exact_mod_cast h
    rw [hr, show 2 * Real.pi * (-3) / 5 = -(Real.pi / 5 + Real.pi) by ring,
      Real.cos_neg, hcos_add_pi]

/-- Lovász's 3-dimensional umbrella orthonormal representation gives
`lovaszTheta (cycleGraph 5) ≤ Real.sqrt 5`. -/
theorem _root_.PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five_le :
    lovaszTheta (cycleGraph 5) ≤ Real.sqrt 5 := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1_lt_sq5 : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  let a : ℝ := (Real.sqrt 5)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hsq5_pos
  have ha_lt_one : a < 1 := inv_lt_one_of_one_lt₀ h1_lt_sq5
  let r : ℝ := Real.sqrt a
  let s : ℝ := Real.sqrt (1 - a)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
  have hr_sq : r ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hs_sq : s ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha_lt_one.le)
  let u : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 ![r, s * Real.cos (2 * Real.pi * (k : ℝ) / 5),
      s * Real.sin (2 * Real.pi * (k : ℝ) / 5)]
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hinner_uu : ∀ j k : Fin 5,
      inner ℝ (u j) (u k) =
        r ^ 2 + s ^ 2 * Real.cos (2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ)) / 5) := by
    intro j k
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hu0 : ∀ m : Fin 5, u m 0 = r := fun _ ↦ rfl
    have hu1 : ∀ m : Fin 5, u m 1 = s * Real.cos (2 * Real.pi * (m : ℝ) / 5) := fun _ ↦ rfl
    have hu2 : ∀ m : Fin 5, u m 2 = s * Real.sin (2 * Real.pi * (m : ℝ) / 5) := fun _ ↦ rfl
    simp only [RCLike.inner_apply, conj_trivial]
    change (u k 0) * (u j 0) + (u k 1) * (u j 1) + (u k 2) * (u j 2) = _
    rw [hu0, hu0, hu1, hu1, hu2, hu2]
    have hsub : 2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ)) / 5 =
        2 * Real.pi * (j : ℝ) / 5 - 2 * Real.pi * (k : ℝ) / 5 := by ring
    rw [hsub, Real.cos_sub]
    ring
  have hu_rep : (cycleGraph 5).IsOrthonormalRep u := by
    refine ⟨fun k ↦ ?_, fun j k hne hna ↦ ?_⟩
    · have hnorm_sq : ‖u k‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_uu k k, sub_self, mul_zero, zero_div,
          Real.cos_zero, mul_one, hr_sq, hs_sq]
        ring
      nlinarith [norm_nonneg (u k)]
    · rw [hinner_uu j k, cos_two_pi_mul_sub_div_five hne hna, Real.cos_pi_div_five, hr_sq, hs_sq]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      dsimp only [a]
      field_simp [hsq5_pos.ne']
      nlinarith [hsq]
  have hc_norm : ‖c‖ = 1 := by
    have hcsq : ‖c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [c]
    nlinarith [norm_nonneg c]
  have hcu : ∀ k : Fin 5, inner ℝ c (u k) = r := fun k ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [c, u]
  have hcu_ne : ∀ k : Fin 5, inner ℝ c (u k) ≠ 0 := fun k ↦ by
    rw [hcu k]
    exact hr_pos.ne'
  have hbound := lovaszTheta_le_max_inv_sq_of_isOrthonormalRep hu_rep hc_norm hcu_ne
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 5 ↦ 1 / (inner ℝ c (u k)) ^ 2) =
      Real.sqrt 5 := by
    have hconst : ∀ k : Fin 5, 1 / (inner ℝ c (u k)) ^ 2 = Real.sqrt 5 := fun k ↦ by
      rw [hcu k, hr_sq]
      simp [a]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (hconst k).le) ?_
    exact (hconst 0).symm.trans_le
      (Finset.le_sup' (fun k : Fin 5 ↦ 1 / (inner ℝ c (u k)) ^ 2) (Finset.mem_univ 0))
  exact hbound.trans_eq hsup

/-- Exact evaluation of Lovász's $\vartheta$-number on the `5`-cycle:
`lovaszTheta (cycleGraph 5) = Real.sqrt 5`. -/
theorem _root_.PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five :
    lovaszTheta (cycleGraph 5) = Real.sqrt 5 := by
  refine le_antisymm PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five_le ?_
  have h5 : (5 : ℝ) ≤ (strongPow (cycleGraph 5) 2).indepNum := by
    exact_mod_cast PaperLib.SimpleGraph.five_le_indepNum_strongPow_two_cycleGraph_five
  have hle : (strongPow (cycleGraph 5) 2).indepNum ≤ lovaszTheta (cycleGraph 5) ^ 2 := by
    simpa [(cycleGraph 5).lovaszTheta_strongPow (by decide : 1 ≤ 2)] using
      indepNum_le_lovaszTheta (strongPow (cycleGraph 5) 2)
  have hsq : 5 ≤ lovaszTheta (cycleGraph 5) ^ 2 := h5.trans hle
  exact Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans (cycleGraph 5).one_le_lovaszTheta), hsq⟩

/-- The square strong power of the `5`-cycle has independence number `5`. -/
theorem indepNum_strongPow_two_cycleGraph_five : (strongPow (cycleGraph 5) 2).indepNum = 5 := by
  refine le_antisymm ?_ PaperLib.SimpleGraph.five_le_indepNum_strongPow_two_cycleGraph_five
  have hle : ((strongPow (cycleGraph 5) 2).indepNum : ℝ) ≤ lovaszTheta (cycleGraph 5) ^ 2 := by
    simpa [(cycleGraph 5).lovaszTheta_strongPow (by decide : 1 ≤ 2)] using
      indepNum_le_lovaszTheta (strongPow (cycleGraph 5) 2)
  rw [PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five, Real.sq_sqrt (by norm_num)] at hle
  exact_mod_cast hle

/-- Lovász's celebrated evaluation of the Shannon capacity of the `5`-cycle:
`shannonCapacity (cycleGraph 5) = Real.sqrt 5`. -/
theorem _root_.PaperLib.SimpleGraph.shannonCapacity_cycleGraph_five :
    shannonCapacity (cycleGraph 5) = Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · exact (shannonCapacity_le_lovaszTheta (cycleGraph 5)).trans_eq
      PaperLib.SimpleGraph.lovaszTheta_cycleGraph_five
  · have h := (cycleGraph 5).indepNum_rpow_le_shannonCapacity (k := 2) (by decide)
    rw [indepNum_strongPow_two_cycleGraph_five] at h
    norm_num at h
    rwa [← Real.sqrt_eq_rpow] at h

/-- Strict supermultiplicativity witness on `cycleGraph 5`:
`(cycleGraph 5).indepNum * (cycleGraph 5).indepNum < (cycleGraph 5 ⊠ cycleGraph 5).indepNum`. -/
theorem indepNum_cycleGraph_five_sq_lt_strongProd :
    (cycleGraph 5).indepNum * (cycleGraph 5).indepNum < (cycleGraph 5 ⊠ cycleGraph 5).indepNum := by
  have hprod : (cycleGraph 5 ⊠ cycleGraph 5).indepNum = 5 := by
    have hiso : strongPow (cycleGraph 5) 2 ≃g cycleGraph 5 ⊠ cycleGraph 5 :=
      (Iso.strongPowSucc (cycleGraph 5) 1).trans
        (Iso.strongProdCongr Iso.refl (Iso.strongPowOne (cycleGraph 5)))
    rw [← indepNum_eq_of_iso hiso, indepNum_strongPow_two_cycleGraph_five]
  rw [PaperLib.SimpleGraph.indepNum_cycleGraph_five, hprod]
  decide

end CycleFiveWitnesses

end SimpleGraph
