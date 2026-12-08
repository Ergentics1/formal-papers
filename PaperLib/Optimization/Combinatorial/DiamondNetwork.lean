module

public import PaperLib.Optimization.Combinatorial.RobustNetworkDesign
public import PaperLib.Optimization.Combinatorial.RobustNetworkDuality

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series-Parallel Diamond Networks and Dynamic Unit-Capacity Routing

This module constructs the recursive series-parallel diamond network family `D_m` (a simple graph
with `4 ^ m` unit-capacity edges and `2 + 2 * (4 ^ m - 1) / 3` vertices) together with its dynamic
unit-capacity demand polytope `𝒟_m`, and establishes its basic structural and dynamic routing
properties:

* Exact vertex and edge counts and simplicity of `D_m`.
* Dynamic congestion on `D_m` is exactly `1` for every `m ≥ 1`.
* The dynamic unit-capacity demand set `𝒟_m` is a polytope (the convex hull of a finite set).

## Main definitions

* `PaperLib.RobustNetwork.Diamond.Vert`, `PaperLib.RobustNetwork.Diamond.Edge`,
  `PaperLib.RobustNetwork.Diamond.Comm`: recursive vertex, edge, and commodity index types of the
  depth-`m` series-parallel diamond network `D_m`.
* `PaperLib.RobustNetwork.Diamond.network`: the depth-`m` diamond `Network`.
* `PaperLib.RobustNetwork.Diamond.unitDemandPolytope`: the demand polytope of demands dynamically
  routable on `D_m` within unit edge capacities.

## Main results

* `PaperLib.RobustNetwork.Diamond.card_vert`, `PaperLib.RobustNetwork.Diamond.card_edge`,
  `PaperLib.RobustNetwork.Diamond.isSimple`: exact vertex/edge counts and simplicity of `D_m`.
* `PaperLib.RobustNetwork.Diamond.minCongestion_dyn_eq_one`: dynamic congestion on `D_m` is `1`
  for every `m ≥ 1`.
* `PaperLib.RobustNetwork.Diamond.exists_finite_convexHull_unitDemandPolytope`: polyhedrality of
  the dynamic unit-capacity demand set `𝒟_m`.

## References

* N. Goyal, N. Olver, and F. B. Shepherd, *The VPN conjecture is true*, Journal of the ACM 60(3)
  (2013), Article 17 (preliminary version STOC 2008).
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129.
-/

public section

namespace PaperLib

namespace RobustNetwork

namespace Diamond

open Finset Matrix

/-! ### 1. Recursive series-parallel diamond graph `D_m` -/

/-- Internal (non-terminal) vertices of the depth-`m` diamond graph `D_m`. -/
@[expose] def IntVert : ℕ → Type
  | 0 => Empty
  | m + 1 => Bool ⊕ (Fin 4 × IntVert m)

/-- Vertex type of `D_m`: `inl false = s_m`, `inl true = t_m`, and `inr v` is an internal vertex. -/
abbrev Vert (m : ℕ) : Type := Bool ⊕ IntVert m

/-- Edge type of `D_m` (`4 ^ m` edges). -/
@[expose] def Edge : ℕ → Type
  | 0 => Unit
  | m + 1 => Fin 4 × Edge m

/-- Commodity type of `D_m`: one `(a, b)` commodity at every sub-diamond of depth `≥ 1`. -/
@[expose] def Comm : ℕ → Type
  | 0 => Empty
  | m + 1 => Unit ⊕ (Fin 4 × Comm m)

instance instDecidableEqIntVert : ∀ m, DecidableEq (IntVert m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | m + 1 =>
      let _ := instDecidableEqIntVert m
      inferInstanceAs (DecidableEq (Bool ⊕ (Fin 4 × IntVert m)))

instance instFintypeIntVert : ∀ m, Fintype (IntVert m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m + 1 =>
      let _ := instFintypeIntVert m
      inferInstanceAs (Fintype (Bool ⊕ (Fin 4 × IntVert m)))

instance instDecidableEqEdge : ∀ m, DecidableEq (Edge m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 =>
      let _ := instDecidableEqEdge m
      inferInstanceAs (DecidableEq (Fin 4 × Edge m))

instance instFintypeEdge : ∀ m, Fintype (Edge m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 =>
      let _ := instFintypeEdge m
      inferInstanceAs (Fintype (Fin 4 × Edge m))

instance instDecidableEqComm : ∀ m, DecidableEq (Comm m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | m + 1 =>
      let _ := instDecidableEqComm m
      inferInstanceAs (DecidableEq (Unit ⊕ (Fin 4 × Comm m)))

instance instFintypeComm : ∀ m, Fintype (Comm m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m + 1 =>
      let _ := instFintypeComm m
      inferInstanceAs (Fintype (Unit ⊕ (Fin 4 × Comm m)))

instance instNonemptyEdge : ∀ m, Nonempty (Edge m)
  | 0 => ⟨()⟩
  | m + 1 => ⟨(0, (instNonemptyEdge m).some)⟩

/-- Source terminal `s_m` of `D_m`. -/
@[expose] def srcVert (m : ℕ) : Vert m := Sum.inl false

/-- Sink terminal `t_m` of `D_m`. -/
@[expose] def dstVert (m : ℕ) : Vert m := Sum.inl true

/-- Middle vertex `a_{m+1}` of `D_{m+1}`. -/
@[expose] def midA (m : ℕ) : Vert (m + 1) := Sum.inr (Sum.inl false)

/-- Middle vertex `b_{m+1}` of `D_{m+1}`. -/
@[expose] def midB (m : ℕ) : Vert (m + 1) := Sum.inr (Sum.inl true)

@[simp]
theorem srcVert_ne_dstVert (m : ℕ) : srcVert m ≠ dstVert m := by
  intro h; cases h

@[simp]
theorem dstVert_ne_srcVert (m : ℕ) : dstVert m ≠ srcVert m :=
  (srcVert_ne_dstVert m).symm

@[simp]
theorem midA_ne_midB (m : ℕ) : midA m ≠ midB m := by
  intro h; cases h

@[simp]
theorem midB_ne_midA (m : ℕ) : midB m ≠ midA m :=
  (midA_ne_midB m).symm

@[simp]
theorem midA_ne_srcVert (m : ℕ) : midA m ≠ srcVert (m + 1) := by
  intro h; cases h

@[simp]
theorem midA_ne_dstVert (m : ℕ) : midA m ≠ dstVert (m + 1) := by
  intro h; cases h

@[simp]
theorem midB_ne_srcVert (m : ℕ) : midB m ≠ srcVert (m + 1) := by
  intro h; cases h

@[simp]
theorem midB_ne_dstVert (m : ℕ) : midB m ≠ dstVert (m + 1) := by
  intro h; cases h

/-- Vertex embedding of child copy `k ∈ {0, 1, 2, 3}` of `D_m` into `D_{m+1}`:
`0` is `(s, a)`, `1` is `(a, t)`, `2` is `(s, b)`, `3` is `(b, t)`. -/
def embedVert {m : ℕ} (k : Fin 4) : Vert m → Vert (m + 1)
  | Sum.inl false => match k with
      | ⟨0, _⟩ => srcVert (m + 1)
      | ⟨1, _⟩ => midA m
      | ⟨2, _⟩ => srcVert (m + 1)
      | ⟨3, _⟩ => midB m
  | Sum.inl true => match k with
      | ⟨0, _⟩ => midA m
      | ⟨1, _⟩ => dstVert (m + 1)
      | ⟨2, _⟩ => midB m
      | ⟨3, _⟩ => dstVert (m + 1)
  | Sum.inr v => Sum.inr (Sum.inr (k, v))

@[simp] theorem embedVert_zero_src (m : ℕ) : embedVert 0 (srcVert m) = srcVert (m + 1) := by rfl

@[simp] theorem embedVert_one_src (m : ℕ) : embedVert 1 (srcVert m) = midA m := by rfl

@[simp] theorem embedVert_two_src (m : ℕ) : embedVert 2 (srcVert m) = srcVert (m + 1) := by rfl

@[simp] theorem embedVert_three_src (m : ℕ) : embedVert 3 (srcVert m) = midB m := by rfl

@[simp] theorem embedVert_zero_dst (m : ℕ) : embedVert 0 (dstVert m) = midA m := by rfl

@[simp] theorem embedVert_one_dst (m : ℕ) : embedVert 1 (dstVert m) = dstVert (m + 1) := by rfl

@[simp] theorem embedVert_two_dst (m : ℕ) : embedVert 2 (dstVert m) = midB m := by rfl

@[simp] theorem embedVert_three_dst (m : ℕ) : embedVert 3 (dstVert m) = dstVert (m + 1) := by rfl

@[simp] theorem embedVert_inr {m : ℕ} (k : Fin 4) (v : IntVert m) :
    embedVert k (Sum.inr v) = Sum.inr (Sum.inr (k, v)) := by rfl

theorem embedVert_inr_ne_midA {m : ℕ} (k : Fin 4) (v : IntVert m) :
    embedVert k (Sum.inr v) ≠ midA m := by
  intro h; cases h

theorem embedVert_inr_ne_midB {m : ℕ} (k : Fin 4) (v : IntVert m) :
    embedVert k (Sum.inr v) ≠ midB m := by
  intro h; cases h

theorem embedVert_eq_inr_inr_fst {m : ℕ} {k k' : Fin 4} {u : Vert m} {v : IntVert m}
    (h : embedVert k' u = Sum.inr (Sum.inr (k, v))) : k' = k := by
  rcases u with (_ | _) | w
  · fin_cases k' <;> cases h
  · fin_cases k' <;> cases h
  · cases h; rfl

theorem embedVert_zero_eq_one {m : ℕ} {w u : Vert m} (h : embedVert 0 w = embedVert 1 u) :
    w = dstVert m ∧ u = srcVert m := by
  rcases w with (_ | _) | w <;> rcases u with (_ | _) | u
  all_goals first | exact ⟨rfl, rfl⟩ | (cases h)

theorem embedVert_two_eq_three {m : ℕ} {w u : Vert m} (h : embedVert 2 w = embedVert 3 u) :
    w = dstVert m ∧ u = srcVert m := by
  rcases w with (_ | _) | w <;> rcases u with (_ | _) | u
  all_goals first | exact ⟨rfl, rfl⟩ | (cases h)

theorem embedVert_eq_of_left_right {m : ℕ} {k₁ k₂ : Fin 4} (hk₁ : k₁ = 0 ∨ k₁ = 1)
    (hk₂ : k₂ = 2 ∨ k₂ = 3) {w u : Vert m} (h : embedVert k₁ w = embedVert k₂ u) :
    (k₁ = 0 ∧ k₂ = 2 ∧ w = srcVert m ∧ u = srcVert m) ∨
      (k₁ = 1 ∧ k₂ = 3 ∧ w = dstVert m ∧ u = dstVert m) := by
  rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;>
    rcases w with (_ | _) | w <;> rcases u with (_ | _) | u
  all_goals first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    | (cases h)

theorem embedVert_ne_midB_of_left {m : ℕ} {k : Fin 4} (hk : k = 0 ∨ k = 1) (w : Vert m) :
    embedVert k w ≠ midB m := by
  rcases hk with rfl | rfl <;> rcases w with (_ | _) | w <;> intro h <;> cases h

theorem embedVert_ne_midA_of_right {m : ℕ} {k : Fin 4} (hk : k = 2 ∨ k = 3) (w : Vert m) :
    embedVert k w ≠ midA m := by
  rcases hk with rfl | rfl <;> rcases w with (_ | _) | w <;> intro h <;> cases h

theorem embedVert_injective {m : ℕ} (k : Fin 4) : Function.Injective (embedVert (m := m) k) := by
  intro x y h
  fin_cases k <;> rcases x with (_ | _) | x <;> rcases y with (_ | _) | y
  all_goals first | rfl | (cases h; rfl) | cases h

/-- The depth-`m` series-parallel diamond network `D_m`. -/
def network : ∀ m, Network (Vert m) (Edge m) (Comm m)
  | 0 => {
      edgeSrc := fun _ => srcVert 0
      edgeDst := fun _ => dstVert 0
      commSrc := Empty.elim
      commDst := Empty.elim
    }
  | m + 1 => {
      edgeSrc := fun ⟨k, e⟩ => embedVert k ((network m).edgeSrc e)
      edgeDst := fun ⟨k, e⟩ => embedVert k ((network m).edgeDst e)
      commSrc := fun
        | Sum.inl () => midA m
        | Sum.inr ⟨k, h⟩ => embedVert k ((network m).commSrc h)
      commDst := fun
        | Sum.inl () => midB m
        | Sum.inr ⟨k, h⟩ => embedVert k ((network m).commDst h)
    }

@[simp]
theorem network_zero_edgeSrc (e : Edge 0) : (network 0).edgeSrc e = srcVert 0 := by rfl

@[simp]
theorem network_zero_edgeDst (e : Edge 0) : (network 0).edgeDst e = dstVert 0 := by rfl

@[simp]
theorem network_succ_edgeSrc (m : ℕ) (k : Fin 4) (e : Edge m) :
    (network (m + 1)).edgeSrc (k, e) = embedVert k ((network m).edgeSrc e) := by rfl

@[simp]
theorem network_succ_edgeDst (m : ℕ) (k : Fin 4) (e : Edge m) :
    (network (m + 1)).edgeDst (k, e) = embedVert k ((network m).edgeDst e) := by rfl

@[simp]
theorem network_succ_commSrc_inl (m : ℕ) : (network (m + 1)).commSrc (Sum.inl ()) = midA m := by rfl

@[simp]
theorem network_succ_commDst_inl (m : ℕ) : (network (m + 1)).commDst (Sum.inl ()) = midB m := by rfl

@[simp]
theorem network_succ_commSrc_inr (m : ℕ) (k : Fin 4) (h : Comm m) :
    (network (m + 1)).commSrc (Sum.inr (k, h)) = embedVert k ((network m).commSrc h) := by rfl

@[simp]
theorem network_succ_commDst_inr (m : ℕ) (k : Fin 4) (h : Comm m) :
    (network (m + 1)).commDst (Sum.inr (k, h)) = embedVert k ((network m).commDst h) := by rfl

private lemma sum_edge_succ {m : ℕ} (g : Edge (m + 1) → ℝ) :
    (∑ e : Edge (m + 1), g e) = ∑ k : Fin 4, ∑ e : Edge m, g (k, e) :=
  Fintype.sum_prod_type g

private lemma sum_comm_succ {m : ℕ} (g : Comm (m + 1) → ℝ) :
    (∑ h : Comm (m + 1), g h) =
      g (Sum.inl ()) + ∑ k : Fin 4, ∑ h : Comm m, g (Sum.inr (k, h)) := by
  have h1 : (∑ h : Comm (m + 1), g h) =
      (∑ u : Unit, g (Sum.inl u)) + ∑ p : Fin 4 × Comm m, g (Sum.inr p) :=
    Fintype.sum_sum_type g
  rw [h1, Fintype.sum_unique, Fintype.sum_prod_type]

private lemma card_filter_edge_succ {m : ℕ} (P : Edge (m + 1) → Prop) [dP : DecidablePred P]
    (Q : Fin 4 → Edge m → Prop) [∀ k, DecidablePred (Q k)]
    (hPQ : ∀ (k : Fin 4) (e : Edge m), P (k, e) ↔ Q k e) :
    (Finset.univ.filter P).card = ∑ k : Fin 4, (Finset.univ.filter (Q k)).card := by
  simp only [Finset.card_filter]
  calc (∑ e : Edge (m + 1), if P e then (1 : ℕ) else 0)
      = ∑ k : Fin 4, ∑ e : Edge m, @ite ℕ (P (k, e)) (dP (k, e)) 1 0 := Fintype.sum_prod_type _
    _ = ∑ k : Fin 4, ∑ e : Edge m, if Q k e then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases h : Q k e
        · simp [h, (hPQ k e).mpr h]
        · simp [h, mt (hPQ k e).mp h]

theorem card_edge : ∀ m, Fintype.card (Edge m) = 4 ^ m
  | 0 => by change Fintype.card Unit = 1; simp
  | m + 1 => by
      change Fintype.card (Fin 4 × Edge m) = 4 ^ (m + 1)
      rw [Fintype.card_prod, Fintype.card_fin, card_edge m, pow_succ']

theorem card_intVert : ∀ m, 3 * Fintype.card (IntVert m) + 2 = 2 * 4 ^ m
  | 0 => by change 3 * Fintype.card Empty + 2 = 2; simp
  | m + 1 => by
      change 3 * Fintype.card (Bool ⊕ (Fin 4 × IntVert m)) + 2 = 2 * 4 ^ (m + 1)
      rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
      have ih := card_intVert m
      rw [pow_succ']
      omega

theorem card_vert (m : ℕ) : 3 * Fintype.card (Vert m) = 2 * 4 ^ m + 4 := by
  rw [Fintype.card_sum, Fintype.card_bool]
  have h := card_intVert m
  omega

theorem card_vert_le_four_pow {m : ℕ} (hm : 1 ≤ m) : Fintype.card (Vert m) ≤ 4 ^ m := by
  have h := card_vert m
  have h4 : 4 ≤ 4 ^ m := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

/-- Every edge of `D_m` connects distinct vertices, and `D_m` has no parallel edges. -/
theorem isSimple : ∀ m, (network m).IsSimple
  | 0 => Network.isSimple_iff.mpr ⟨fun _ => srcVert_ne_dstVert 0,
      by rintro ⟨⟩ ⟨⟩ _; rfl⟩
  | m + 1 => by
      rw [Network.isSimple_iff]
      obtain ⟨hloop, hpar⟩ := Network.isSimple_iff.mp (isSimple m)
      constructor
      · rintro ⟨k, e⟩ h
        exact hloop e (embedVert_injective k h)
      · rintro ⟨k₁, e₁⟩ ⟨k₂, e₂⟩ h
        by_cases hk : k₁ = k₂
        · subst hk
          have hpair : s((network m).edgeSrc e₁, (network m).edgeDst e₁) =
              s((network m).edgeSrc e₂, (network m).edgeDst e₂) := by
            rw [Sym2.eq_iff] at h ⊢
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨embedVert_injective k₁ ha, embedVert_injective k₁ hb⟩
            · exact Or.inr ⟨embedVert_injective k₁ ha, embedVert_injective k₁ hb⟩
          exact Prod.ext rfl (hpar e₁ e₂ hpair)
        · exfalso
          have hne : (network m).edgeSrc e₁ ≠ (network m).edgeDst e₁ := hloop e₁
          have hpair_disj : ∀ (a b : Fin 4), a ≠ b →
              ∀ (u₁ v₁ u₂ v₂ : Vert m), u₁ ≠ v₁ →
                embedVert a u₁ = embedVert b u₂ →
                embedVert a v₁ = embedVert b v₂ → False := by
            intro a b hab u₁ v₁ u₂ v₂ huv h1 h2
            fin_cases a <;> fin_cases b
            all_goals try exact hab rfl
            all_goals
              rcases u₁ with (_ | _) | u₁ <;> rcases v₁ with (_ | _) | v₁ <;>
              rcases u₂ with (_ | _) | u₂ <;> rcases v₂ with (_ | _) | v₂
            all_goals cases h1
            all_goals cases h2
            all_goals exact huv rfl
          rw [Sym2.eq_iff] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hpair_disj k₁ k₂ hk _ _ _ _ hne ha hb
          · exact hpair_disj k₁ k₂ hk _ _ _ _ hne ha hb

/-! ### 2. Dynamic unit-capacity routing and the demand polytope `𝒟_m` -/

/-- The demand polytope `𝒟_m`: all nonnegative demands dynamically routable on `D_m` with unit
edge capacities. -/
def unitDemandPolytope (m : ℕ) : Set (Comm m → ℝ) :=
  {d | (∀ h, 0 ≤ d h) ∧ IsDynRoutable (network m) (fun _ => 1) d}

theorem mem_unitDemandPolytope_iff {m : ℕ} {d : Comm m → ℝ} :
    d ∈ unitDemandPolytope m ↔ (∀ h, 0 ≤ d h) ∧ IsDynRoutable (network m) (fun _ => 1) d :=
  Iff.rfl

/-- A single-commodity `s_m → t_m` flow of value `2 ^ m` in `D_m` with unit edge loads. -/
noncomputable def stFlow : ∀ m,
    {f : (Edge m → ℝ) × (Edge m → ℝ) //
      (∀ e, 0 ≤ f.1 e) ∧ (∀ e, 0 ≤ f.2 e) ∧
      (∀ e, f.1 e + f.2 e ≤ 1) ∧
      ∀ v : Vert m,
        (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
          (if (network m).edgeDst e = v then (1 : ℝ) else 0)) * (f.1 e - f.2 e)) =
        (if srcVert m = v then (2 : ℝ) ^ m else 0) - (if dstVert m = v then (2 : ℝ) ^ m else 0)}
  | 0 => ⟨(fun _ => 1, fun _ => 0), fun _ => zero_le_one, fun _ => le_rfl,
      fun _ => by norm_num, fun v => by
        have hu : ∀ g : Unit → ℝ, (∑ e : Unit, g e) = g () := Fintype.sum_unique
        change (∑ e : Unit, _) = _
        rw [hu]
        rcases v with (_ | _) | v
        · simp [network, srcVert, dstVert]
        · simp [network, srcVert, dstVert]
        · exact v.elim⟩
  | m + 1 => by
      obtain ⟨⟨f1, f2⟩, hf1, hf2, hload, hcons⟩ := stFlow m
      refine ⟨(fun ⟨_, e⟩ => f1 e, fun ⟨_, e⟩ => f2 e),
        fun ⟨_, e⟩ => hf1 e, fun ⟨_, e⟩ => hf2 e, fun ⟨_, e⟩ => hload e, fun v => ?_⟩
      rw [sum_edge_succ]
      simp only [network_succ_edgeSrc, network_succ_edgeDst]
      have hterm (k : Fin 4) (u : Vert m) (hvu : ∀ w : Vert m, embedVert k w = v ↔ w = u) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) * (f1 e - f2 e)) =
          (if srcVert m = u then (2 : ℝ) ^ m else 0) - (if dstVert m =
            u then (2 : ℝ) ^ m else 0) := by
        simpa only [hvu] using hcons u
      have hzero (k : Fin 4) (hno : ∀ w : Vert m, embedVert k w ≠ v) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) * (f1 e - f2 e)) =
              0 := by
        simp [hno]
      rw [Fin.sum_univ_four]
      rcases v with (_ | _) | ((_ | _) | ⟨k₀, v₀⟩)
      · rw [hterm 0 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 1 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 2 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 3 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        simp [srcVert, dstVert, pow_succ]; ring
      · rw [hzero 0 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 1 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 2 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 3 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        simp [srcVert, dstVert, pow_succ]; ring
      · rw [hterm 0 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hterm 1 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 2 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hzero 3 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        simp [srcVert, dstVert]
      · rw [hzero 0 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hzero 1 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 2 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hterm 3 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        simp [srcVert, dstVert]
      · have hself : ∀ w : Vert m, embedVert k₀ w = Sum.inr (Sum.inr (k₀, v₀)) ↔ w = Sum.inr v₀ :=
          fun w => by
            fin_cases k₀ <;> rcases w with (_ | _) | w <;>
              constructor <;> intro h <;> cases h <;> rfl
        have hother (k : Fin 4) (hk : k ≠ k₀) :
            ∀ w : Vert m, embedVert k w ≠ Sum.inr (Sum.inr (k₀, v₀)) :=
          fun w => by
            fin_cases k <;> fin_cases k₀
            all_goals try exact (hk rfl).elim
            all_goals rcases w with (_ | _) | w <;> intro h <;> cases h
        fin_cases k₀
        · rw [hterm 0 (Sum.inr v₀) hself, hzero 1 (hother 1 (by decide)),
              hzero 2 (hother 2 (by decide)), hzero 3 (hother 3 (by decide))]
          simp [srcVert, dstVert]
        · rw [hzero 0 (hother 0 (by decide)), hterm 1 (Sum.inr v₀) hself,
              hzero 2 (hother 2 (by decide)), hzero 3 (hother 3 (by decide))]
          simp [srcVert, dstVert]
        · rw [hzero 0 (hother 0 (by decide)), hzero 1 (hother 1 (by decide)),
              hterm 2 (Sum.inr v₀) hself, hzero 3 (hother 3 (by decide))]
          simp [srcVert, dstVert]
        · rw [hzero 0 (hother 0 (by decide)), hzero 1 (hother 1 (by decide)),
              hzero 2 (hother 2 (by decide)), hterm 3 (Sum.inr v₀) hself]
          simp [srcVert, dstVert]

/-- Routing `2 ^ m` units of the top-level `(a, b)` commodity on `D_{m+1}` using ONLY copies `0`
and `2` (leaving copies `1` and `3` at zero load). -/
noncomputable def abFlowLeft (m : ℕ) :
    RoutingFlow (network (m + 1)) (fun h => match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) where
  fwd h e := match h with
    | Sum.inl () =>
        if e.1 = 0 then (stFlow m).1.2 e.2 else if e.1 = 2 then (stFlow m).1.1 e.2 else 0
    | Sum.inr _ => 0
  bwd h e := match h with
    | Sum.inl () =>
        if e.1 = 0 then (stFlow m).1.1 e.2 else if e.1 = 2 then (stFlow m).1.2 e.2 else 0
    | Sum.inr _ => 0
  fwd_nonneg h e := by
    rcases h with u | ⟨k, h⟩
    · cases u
      dsimp only
      split_ifs
      · exact (stFlow m).2.2.1 e.2
      · exact (stFlow m).2.1 e.2
      · exact le_rfl
    · exact le_rfl
  bwd_nonneg h e := by
    rcases h with u | ⟨k, h⟩
    · cases u
      dsimp only
      split_ifs
      · exact (stFlow m).2.1 e.2
      · exact (stFlow m).2.2.1 e.2
      · exact le_rfl
    · exact le_rfl
  conserve h v := by
    rcases h with u | ⟨k, h⟩
    · cases u
      rw [sum_edge_succ]
      simp only [network_succ_edgeSrc, network_succ_edgeDst, network_succ_commSrc_inl,
        network_succ_commDst_inl]
      rw [Fin.sum_univ_four]
      simp only [↓reduceIte, Fin.reduceEq, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      have hcons := (stFlow m).2.2.2.2
      have h0 : (∑ e : Edge m, ((if embedVert 0 ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
          (if embedVert 0 ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
          ((stFlow m).1.2 e - (stFlow m).1.1 e)) =
        -(∑ e : Edge m, ((if embedVert 0 ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
          (if embedVert 0 ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
          ((stFlow m).1.1 e - (stFlow m).1.2 e)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h0]
      have hterm (k : Fin 4) (u : Vert m) (hvu : ∀ w : Vert m, embedVert k w = v ↔ w = u) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
            ((stFlow m).1.1 e - (stFlow m).1.2 e)) =
          (if srcVert m = u then (2 : ℝ) ^ m else 0) - (if dstVert m =
            u then (2 : ℝ) ^ m else 0) := by
        simpa only [hvu] using hcons u
      have hzero (k : Fin 4) (hno : ∀ w : Vert m, embedVert k w ≠ v) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
            ((stFlow m).1.1 e - (stFlow m).1.2 e)) = 0 := by
        simp [hno]
      rcases v with (_ | _) | ((_ | _) | ⟨k₀, v₀⟩)
      · rw [hterm 0 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hterm 2 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        simp [midA, midB]
      · rw [hzero 0 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hzero 2 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        simp [midA, midB]
      · rw [hterm 0 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 2 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        change -(0 - (2 : ℝ) ^ m) + 0 =
          (if midA m = midA m then (2 : ℝ) ^ m else 0) -
            (if midB m = midA m then (2 : ℝ) ^ m else 0)
        simp
      · rw [hzero 0 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 2 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        change -0 + (0 - (2 : ℝ) ^ m) =
          (if midA m = midB m then (2 : ℝ) ^ m else 0) -
            (if midB m = midB m then (2 : ℝ) ^ m else 0)
        simp
      · have hself (k : Fin 4) (hk : k = k₀) :
            ∀ w : Vert m, embedVert k w = Sum.inr (Sum.inr (k₀, v₀)) ↔ w = Sum.inr v₀ :=
          fun w => by
            subst hk
            fin_cases k <;> rcases w with (_ | _) | w <;>
              constructor <;> intro h <;> cases h <;> rfl
        have hother (k : Fin 4) (hk : k ≠ k₀) :
            ∀ w : Vert m, embedVert k w ≠ Sum.inr (Sum.inr (k₀, v₀)) :=
          fun w => by
            fin_cases k <;> fin_cases k₀
            all_goals try exact (hk rfl).elim
            all_goals rcases w with (_ | _) | w <;> intro h <;> cases h
        fin_cases k₀
        · rw [hterm 0 (Sum.inr v₀) (hself 0 rfl), hzero 2 (hother 2 (by decide))]
          simp only [srcVert, dstVert, reduceCtorEq, ↓reduceIte, sub_self, neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hzero 0 (hother 0 (by decide)), hzero 2 (hother 2 (by decide))]
          simp only [neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hzero 0 (hother 0 (by decide)), hterm 2 (Sum.inr v₀) (hself 2 rfl)]
          simp only [srcVert, dstVert, reduceCtorEq, ↓reduceIte, sub_self, neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hzero 0 (hother 0 (by decide)), hzero 2 (hother 2 (by decide))]
          simp only [neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
    · simp

/-- Routing `2 ^ m` units of the top-level `(a, b)` commodity on `D_{m+1}` using ONLY copies `1`
and `3` (leaving copies `0` and `2` at zero load). -/
noncomputable def abFlowRight (m : ℕ) :
    RoutingFlow (network (m + 1)) (fun h => match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) where
  fwd h e := match h with
    | Sum.inl () =>
        if e.1 = 1 then (stFlow m).1.1 e.2 else if e.1 = 3 then (stFlow m).1.2 e.2 else 0
    | Sum.inr _ => 0
  bwd h e := match h with
    | Sum.inl () =>
        if e.1 = 1 then (stFlow m).1.2 e.2 else if e.1 = 3 then (stFlow m).1.1 e.2 else 0
    | Sum.inr _ => 0
  fwd_nonneg h e := by
    rcases h with u | ⟨k, h⟩
    · cases u
      dsimp only
      split_ifs
      · exact (stFlow m).2.1 e.2
      · exact (stFlow m).2.2.1 e.2
      · exact le_rfl
    · exact le_rfl
  bwd_nonneg h e := by
    rcases h with u | ⟨k, h⟩
    · cases u
      dsimp only
      split_ifs
      · exact (stFlow m).2.2.1 e.2
      · exact (stFlow m).2.1 e.2
      · exact le_rfl
    · exact le_rfl
  conserve h v := by
    rcases h with u | ⟨k, h⟩
    · cases u
      rw [sum_edge_succ]
      simp only [network_succ_edgeSrc, network_succ_edgeDst, network_succ_commSrc_inl,
        network_succ_commDst_inl]
      rw [Fin.sum_univ_four]
      simp only [↓reduceIte, Fin.reduceEq, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
      have hcons := (stFlow m).2.2.2.2
      have h3 : (∑ e : Edge m, ((if embedVert 3 ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
          (if embedVert 3 ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
          ((stFlow m).1.2 e - (stFlow m).1.1 e)) =
        -(∑ e : Edge m, ((if embedVert 3 ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
          (if embedVert 3 ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
          ((stFlow m).1.1 e - (stFlow m).1.2 e)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h3]
      have hterm (k : Fin 4) (u : Vert m) (hvu : ∀ w : Vert m, embedVert k w = v ↔ w = u) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
            ((stFlow m).1.1 e - (stFlow m).1.2 e)) =
          (if srcVert m = u then (2 : ℝ) ^ m else 0) - (if dstVert m =
            u then (2 : ℝ) ^ m else 0) := by
        simpa only [hvu] using hcons u
      have hzero (k : Fin 4) (hno : ∀ w : Vert m, embedVert k w ≠ v) :
          (∑ e : Edge m, ((if embedVert k ((network m).edgeSrc e) = v then (1 : ℝ) else 0) -
            (if embedVert k ((network m).edgeDst e) = v then (1 : ℝ) else 0)) *
            ((stFlow m).1.1 e - (stFlow m).1.2 e)) = 0 := by
        simp [hno]
      rcases v with (_ | _) | ((_ | _) | ⟨k₀, v₀⟩)
      · rw [hzero 1 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hzero 3 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        simp [midA, midB]
      · rw [hterm 1 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hterm 3 (dstVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        simp [midA, midB]
      · rw [hterm 1 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl),
            hzero 3 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h)]
        rw [show (Sum.inr (Sum.inl false) : Vert (m + 1)) = midA m from rfl]
        simp
      · rw [hzero 1 (fun w => by rcases w with (_ | _) | w <;> intro h <;> cases h),
            hterm 3 (srcVert m) (fun w => by
              rcases w with (_ | _) | w <;> constructor <;> intro h <;> cases h <;> rfl)]
        rw [show (Sum.inr (Sum.inl true) : Vert (m + 1)) = midB m from rfl]
        simp
      · have hself (k : Fin 4) (hk : k = k₀) :
            ∀ w : Vert m, embedVert k w = Sum.inr (Sum.inr (k₀, v₀)) ↔ w = Sum.inr v₀ :=
          fun w => by
            subst hk
            fin_cases k <;> rcases w with (_ | _) | w <;>
              constructor <;> intro h <;> cases h <;> rfl
        have hother (k : Fin 4) (hk : k ≠ k₀) :
            ∀ w : Vert m, embedVert k w ≠ Sum.inr (Sum.inr (k₀, v₀)) :=
          fun w => by
            fin_cases k <;> fin_cases k₀
            all_goals try exact (hk rfl).elim
            all_goals rcases w with (_ | _) | w <;> intro h <;> cases h
        fin_cases k₀
        · rw [hzero 1 (hother 1 (by decide)), hzero 3 (hother 3 (by decide))]
          simp only [neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hterm 1 (Sum.inr v₀) (hself 1 rfl), hzero 3 (hother 3 (by decide))]
          simp only [srcVert, dstVert, reduceCtorEq, ↓reduceIte, sub_self, neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hzero 1 (hother 1 (by decide)), hzero 3 (hother 3 (by decide))]
          simp only [neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
        · rw [hzero 1 (hother 1 (by decide)), hterm 3 (Sum.inr v₀) (hself 3 rfl)]
          simp only [srcVert, dstVert, reduceCtorEq, ↓reduceIte, sub_self, neg_zero, add_zero]
          split_ifs with h1 _ h3 <;> first | (cases h1) | (cases h3) | ring
    · simp

theorem abFlowLeft_edgeLoad_le (m : ℕ) (e : Edge (m + 1)) :
    (abFlowLeft m).edgeLoad e ≤ 1 := by
  have hload := (stFlow m).2.2.2.1
  rw [RoutingFlow.edgeLoad_eq_sum, sum_comm_succ]
  simp only [abFlowLeft, add_zero, Finset.sum_const_zero]
  rcases e with ⟨k, e'⟩
  fin_cases k
  · simpa [add_comm] using hload e'
  · simp
  · simpa using hload e'
  · simp

theorem abFlowLeft_edgeLoad_eq_zero_right (m : ℕ) (k : Fin 4) (hk : k = 1 ∨ k = 3)
    (e' : Edge m) : (abFlowLeft m).edgeLoad ((k, e') : Edge (m + 1)) = 0 := by
  rw [RoutingFlow.edgeLoad_eq_sum (abFlowLeft m) (k, e'), sum_comm_succ]
  simp only [abFlowLeft]
  rcases hk with rfl | rfl <;> simp

theorem abFlowRight_edgeLoad_le (m : ℕ) (e : Edge (m + 1)) :
    (abFlowRight m).edgeLoad e ≤ 1 := by
  have hload := (stFlow m).2.2.2.1
  rw [RoutingFlow.edgeLoad_eq_sum, sum_comm_succ]
  simp only [abFlowRight, add_zero, Finset.sum_const_zero]
  rcases e with ⟨k, e'⟩
  fin_cases k
  · simp
  · simpa using hload e'
  · simp
  · simpa [add_comm] using hload e'

theorem abFlowRight_edgeLoad_eq_zero_left (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 2)
    (e' : Edge m) : (abFlowRight m).edgeLoad ((k, e') : Edge (m + 1)) = 0 := by
  rw [RoutingFlow.edgeLoad_eq_sum (abFlowRight m) (k, e'), sum_comm_succ]
  simp only [abFlowRight]
  rcases hk with rfl | rfl <;> simp

/-- Lifting a routing flow from child copy `k` of `D_m` into `D_{m+1}` with zero load outside
copy `k`. -/
def liftFlow {m : ℕ} (k : Fin 4) {d : Comm m → ℝ} (f : RoutingFlow (network m) d) :
    RoutingFlow (network (m + 1))
      (fun h => match h with | Sum.inr ⟨k', h'⟩ => if k' = k then d h' else 0 | _ => 0) where
  fwd h e := match h with
    | Sum.inr ⟨k₁, h'⟩ => if k₁ = k ∧ e.1 = k then f.fwd h' e.2 else 0
    | Sum.inl _ => 0
  bwd h e := match h with
    | Sum.inr ⟨k₁, h'⟩ => if k₁ = k ∧ e.1 = k then f.bwd h' e.2 else 0
    | Sum.inl _ => 0
  fwd_nonneg h e := by
    rcases h with u | ⟨k₁, h'⟩
    · cases u; exact le_rfl
    · dsimp only
      split_ifs
      · exact f.fwd_nonneg h' e.2
      · exact le_rfl
  bwd_nonneg h e := by
    rcases h with u | ⟨k₁, h'⟩
    · cases u; exact le_rfl
    · dsimp only
      split_ifs
      · exact f.bwd_nonneg h' e.2
      · exact le_rfl
  conserve h v := by
    rcases h with u | ⟨k₁, h'⟩
    · cases u; simp
    · by_cases hk : k₁ = k
      · subst hk
        rw [sum_edge_succ]
        simp only [network_succ_edgeSrc, network_succ_edgeDst, network_succ_commSrc_inr,
          network_succ_commDst_inr]
        rw [Finset.sum_eq_single k₁]
        · simp only [true_and, ↓reduceIte]
          by_cases hv : ∃ u : Vert m, embedVert k₁ u = v
          · obtain ⟨u, rfl⟩ := hv
            simpa only [(embedVert_injective k₁).eq_iff] using f.conserve h' u
          · push Not at hv
            simp [hv]
        · intro k₂ _ hk₂; simp [hk₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [hk]

theorem liftFlow_edgeLoad {m : ℕ} (k : Fin 4) {d : Comm m → ℝ}
    (f : RoutingFlow (network m) d) (k' : Fin 4) (e' : Edge m) :
    (liftFlow k f).edgeLoad ((k', e') : Edge (m + 1)) = if k' = k then f.edgeLoad e' else 0 := by
  rw [RoutingFlow.edgeLoad_eq_sum (liftFlow k f) (k', e'), sum_comm_succ]
  simp only [liftFlow, zero_add]
  by_cases hk : k' = k
  · subst hk
    simp only [and_true, ↓reduceIte]
    rw [Finset.sum_eq_single k']
    · rw [RoutingFlow.edgeLoad_eq_sum]
      simp
    · intro k₁ _ hk₁; simp [hk₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp [hk]

/-- The `s`-side vertex cut of `D_m`, containing `s_m` and avoiding `t_m`. -/
def sSide : ∀ m, Finset (Vert m)
  | 0 => {srcVert 0}
  | m + 1 =>
      insert (srcVert (m + 1))
        (((sSide m).image (embedVert 0)).filter (· ≠ srcVert (m + 1)) ∪
          ((sSide m).image (embedVert 2)).filter (· ≠ srcVert (m + 1)))

@[simp]
theorem srcVert_mem_sSide : ∀ m, srcVert m ∈ sSide m
  | 0 => by simp [sSide]
  | m + 1 => by simp [sSide]

@[simp]
theorem dstVert_notMem_sSide : ∀ m, dstVert m ∉ sSide m
  | 0 => by intro h; simp only [sSide, Finset.mem_singleton] at h; cases h
  | m + 1 => by
      simp only [sSide, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      rintro (h | ⟨⟨w, -, hw⟩, -⟩ | ⟨⟨w, -, hw⟩, -⟩)
      · cases h
      · rcases w with (_ | _) | w <;> cases hw
      · rcases w with (_ | _) | w <;> cases hw

theorem embedVert_mem_sSide_iff {m : ℕ} (k : Fin 4) (hk : k = 0 ∨ k = 2) (w : Vert m) :
    embedVert k w ∈ sSide (m + 1) ↔ w ∈ sSide m := by
  have hmem : ∀ u : Vert m, embedVert k u = srcVert (m + 1) → u = srcVert m := by
    intro u hu
    rcases hk with rfl | rfl <;> rcases u with (_ | _) | u
    all_goals first | rfl | (cases hu)
  simp only [sSide, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (h | ⟨⟨u, hu1, hu2⟩, -⟩ | ⟨⟨u, hu1, hu2⟩, -⟩)
    · rw [hmem w h]; exact srcVert_mem_sSide m
    · rcases hk with rfl | rfl
      · exact (embedVert_injective 0 hu2) ▸ hu1
      · rcases u with (_ | _) | u <;> rcases w with (_ | _) | w
        all_goals cases hu2
        exact srcVert_mem_sSide m
    · rcases hk with rfl | rfl
      · rcases u with (_ | _) | u <;> rcases w with (_ | _) | w
        all_goals cases hu2
        exact srcVert_mem_sSide m
      · exact (embedVert_injective 2 hu2) ▸ hu1
  · intro hw
    by_cases hsrc : embedVert k w = srcVert (m + 1)
    · exact Or.inl hsrc
    · rcases hk with rfl | rfl
      · exact Or.inr (Or.inl ⟨⟨w, hw, rfl⟩, hsrc⟩)
      · exact Or.inr (Or.inr ⟨⟨w, hw, rfl⟩, hsrc⟩)

theorem embedVert_notMem_sSide {m : ℕ} (k : Fin 4) (hk : k = 1 ∨ k = 3) (w : Vert m) :
    embedVert k w ∉ sSide (m + 1) := by
  simp only [sSide, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  rintro (h | ⟨⟨u, hu1, hu⟩, -⟩ | ⟨⟨u, hu1, hu⟩, -⟩)
  · rcases hk with rfl | rfl <;> rcases w with (_ | _) | w <;> cases h
  · rcases hk with rfl | rfl <;> rcases u with (_ | _) | u <;> rcases w with (_ | _) | w
    all_goals cases hu
    exact dstVert_notMem_sSide m hu1
  · rcases hk with rfl | rfl <;> rcases u with (_ | _) | u <;> rcases w with (_ | _) | w
    all_goals cases hu
    exact dstVert_notMem_sSide m hu1

/-- Number of edges of `D_m` crossing `sSide m` is exactly `2 ^ m`. -/
theorem card_sSide_cut : ∀ m,
    (Finset.univ.filter fun e : Edge m =>
      (network m).edgeSrc e ∈ sSide m ↔ (network m).edgeDst e ∉ sSide m).card = 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have hcard := card_filter_edge_succ (m := m)
        (fun e : Edge (m + 1) => (network (m + 1)).edgeSrc e ∈ sSide (m + 1) ↔
          (network (m + 1)).edgeDst e ∉ sSide (m + 1))
        (fun k e => embedVert k ((network m).edgeSrc e) ∈ sSide (m + 1) ↔
          embedVert k ((network m).edgeDst e) ∉ sSide (m + 1))
        (fun _ _ => Iff.rfl)
      rw [hcard, Fin.sum_univ_four]
      have h0 : (Finset.univ.filter fun e : Edge m =>
          embedVert 0 ((network m).edgeSrc e) ∈ sSide (m + 1) ↔
            embedVert 0 ((network m).edgeDst e) ∉ sSide (m + 1)).card = 2 ^ m := by
        simpa only [embedVert_mem_sSide_iff 0 (Or.inl rfl)] using card_sSide_cut m
      have h2 : (Finset.univ.filter fun e : Edge m =>
          embedVert 2 ((network m).edgeSrc e) ∈ sSide (m + 1) ↔
            embedVert 2 ((network m).edgeDst e) ∉ sSide (m + 1)).card = 2 ^ m := by
        simpa only [embedVert_mem_sSide_iff 2 (Or.inr rfl)] using card_sSide_cut m
      have h1 : (Finset.univ.filter fun e : Edge m =>
          embedVert 1 ((network m).edgeSrc e) ∈ sSide (m + 1) ↔
            embedVert 1 ((network m).edgeDst e) ∉ sSide (m + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _
        simp [embedVert_notMem_sSide 1 (Or.inl rfl)]
      have h3 : (Finset.univ.filter fun e : Edge m =>
          embedVert 3 ((network m).edgeSrc e) ∈ sSide (m + 1) ↔
            embedVert 3 ((network m).edgeDst e) ∉ sSide (m + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _
        simp [embedVert_notMem_sSide 3 (Or.inr rfl)]
      rw [h0, h1, h2, h3]
      ring

/-- Dynamic congestion of `D_m` (`m ≥ 1`) is exactly `1`. -/
theorem minCongestion_dyn_eq_one {m : ℕ} (hm : 1 ≤ m) :
    minCongestion (fun _ => 1) (dynCapSet (network m) (unitDemandPolytope m)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine minCongestion_le zero_le_one (u := fun _ => 1) ?_ (fun _ => by norm_num)
    exact mem_dynCapSet_iff.mpr ⟨fun _ => zero_le_one, fun _ hd => hd.2⟩
  · rcases m with _ | m
    · omega
    · rw [minCongestion_eq_sInf]
      refine le_csInf (primalCongestionSet_nonempty (fun _ => zero_lt_one)
        ⟨fun _ => 1, mem_dynCapSet_iff.mpr ⟨fun _ => zero_le_one, fun _ hd => hd.2⟩⟩) ?_
      rintro β ⟨_, u, hu, hle⟩
      let dstar : Comm (m + 1) → ℝ :=
        fun h => match h with | Sum.inl () => (2 : ℝ) ^ (m + 1) | _ => 0
      let fstar : RoutingFlow (network (m + 1)) dstar := by
        have hsum : (fun h : Comm (m + 1) => match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) +
            (fun h : Comm (m + 1) => match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) =
              dstar := by
          funext h
          change (match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) +
            (match h with | Sum.inl () => (2 : ℝ) ^ m | _ => 0) = dstar h
          rcases h with u | _
          · cases u; simp only [dstar, pow_succ]; ring
          · simp [dstar]
        exact hsum ▸ (abFlowLeft m).add (abFlowRight m)
      have hdstar : dstar ∈ unitDemandPolytope (m + 1) := by
        rw [mem_unitDemandPolytope_iff, isDynRoutable_iff]
        refine ⟨fun h => ?_, fstar, fun e => ?_⟩
        · rcases h with u | _
          · cases u; positivity
          · positivity
        · have hload : fstar.edgeLoad e =
              (abFlowLeft m).edgeLoad e + (abFlowRight m).edgeLoad e := by
            simp only [fstar]
            have hadd : ∀ (d₁ d₂ d' : Comm (m + 1) → ℝ) (hd : d₁ + d₂ = d')
                (f₁ : RoutingFlow (network (m + 1)) d₁) (f₂ : RoutingFlow (network (m + 1)) d₂),
                (hd ▸ f₁.add f₂ : RoutingFlow (network (m + 1)) d').edgeLoad e =
                  f₁.edgeLoad e + f₂.edgeLoad e := by
              rintro d₁ d₂ _ rfl f₁ f₂
              exact RoutingFlow.edgeLoad_add f₁ f₂ e
            exact hadd _ _ _ _ _ _
          rw [hload]
          rcases e with ⟨k, e'⟩
          fin_cases k
          · change (abFlowLeft m).edgeLoad (0, e') + (abFlowRight m).edgeLoad (0, e') ≤ 1
            rw [abFlowRight_edgeLoad_eq_zero_left m 0 (Or.inl rfl) e', add_zero]
            exact abFlowLeft_edgeLoad_le m (0, e')
          · change (abFlowLeft m).edgeLoad (1, e') + (abFlowRight m).edgeLoad (1, e') ≤ 1
            rw [abFlowLeft_edgeLoad_eq_zero_right m 1 (Or.inl rfl) e', zero_add]
            exact abFlowRight_edgeLoad_le m (1, e')
          · change (abFlowLeft m).edgeLoad (2, e') + (abFlowRight m).edgeLoad (2, e') ≤ 1
            rw [abFlowRight_edgeLoad_eq_zero_left m 2 (Or.inr rfl) e', add_zero]
            exact abFlowLeft_edgeLoad_le m (2, e')
          · change (abFlowLeft m).edgeLoad (3, e') + (abFlowRight m).edgeLoad (3, e') ≤ 1
            rw [abFlowLeft_edgeLoad_eq_zero_right m 3 (Or.inr rfl) e', zero_add]
            exact abFlowRight_edgeLoad_le m (3, e')
      have hrout : IsDynRoutable (network (m + 1)) u dstar :=
        (mem_dynCapSet_iff.mp hu).2 dstar hdstar
      let Sab : Finset (Vert (m + 1)) :=
        (((Finset.univ : Finset (Vert m)) \ sSide m).image (embedVert 0)) ∪
          ((sSide m).image (embedVert 1))
      have hcut := hrout.cut_lower_bound Sab
      have ha_mem : midA m ∈ Sab := by
        simp only [Sab, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨srcVert m, srcVert_mem_sSide m, rfl⟩
      have hb_not : midB m ∉ Sab := by
        simp only [Sab, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        rintro (⟨w, -, hw⟩ | ⟨w, -, hw⟩) <;>
          rcases w with (_ | _) | w <;> cases hw
      have hmem0 (w : Vert m) : embedVert 0 w ∈ Sab ↔ w ∉ sSide m := by
        simp only [Sab, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨u', hu', h⟩ | ⟨u', hu', h⟩)
          · exact (embedVert_injective 0 h) ▸ hu'
          · rcases w with (_ | _) | w <;> rcases u' with (_ | _) | u'
            all_goals cases h
            exact dstVert_notMem_sSide m
        · intro hw; exact Or.inl ⟨w, hw, rfl⟩
      have hmem1 (w : Vert m) : embedVert 1 w ∈ Sab ↔ w ∈ sSide m := by
        simp only [Sab, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨u', hu', h⟩ | ⟨u', hu', h⟩)
          · rcases w with (_ | _) | w <;> rcases u' with (_ | _) | u'
            all_goals cases h
            exact srcVert_mem_sSide m
          · exact (embedVert_injective 1 h) ▸ hu'
        · intro hw; exact Or.inr ⟨w, hw, rfl⟩
      have hnot23 (k : Fin 4) (hk : k = 2 ∨ k = 3) (w : Vert m) : embedVert k w ∉ Sab := by
        simp only [Sab, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        rintro (⟨u', hu', h⟩ | ⟨u', hu', h⟩)
        · rcases hk with rfl | rfl <;> rcases w with (_ | _) | w <;>
            rcases u' with (_ | _) | u'
          all_goals cases h
          exact hu' (srcVert_mem_sSide m)
        · rcases hk with rfl | rfl <;> rcases w with (_ | _) | w <;>
            rcases u' with (_ | _) | u'
          all_goals cases h
          exact dstVert_notMem_sSide m hu'
      have hlhs : (2 : ℝ) ^ (m + 1) ≤
          ∑ h : Comm (m + 1) with
            ((network (m + 1)).commSrc h ∈ Sab ↔ (network (m + 1)).commDst h ∉ Sab),
            |dstar h| := by
        let h0 : Comm (m + 1) := Sum.inl ()
        have hmem : h0 ∈ Finset.univ.filter (fun h : Comm (m + 1) =>
            ((network (m + 1)).commSrc h ∈ Sab ↔ (network (m + 1)).commDst h ∉ Sab)) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [h0, network, ha_mem, hb_not]⟩
        calc (2 : ℝ) ^ (m + 1) = |dstar h0| := by
              simp only [dstar, h0]; rw [abs_of_nonneg (by positivity)]
          _ ≤ _ := Finset.single_le_sum (fun h _ => abs_nonneg (dstar h)) hmem
      have hrhs : (∑ e : Edge (m + 1) with
            ((network (m + 1)).edgeSrc e ∈ Sab ↔ (network (m + 1)).edgeDst e ∉ Sab), u e) ≤
          (2 : ℝ) ^ (m + 1) * β := by
        calc (∑ e : Edge (m + 1) with
              ((network (m + 1)).edgeSrc e ∈ Sab ↔ (network (m + 1)).edgeDst e ∉ Sab), u e)
            ≤ ∑ e : Edge (m + 1) with
              ((network (m + 1)).edgeSrc e ∈ Sab ↔ (network (m + 1)).edgeDst e ∉ Sab), β :=
              Finset.sum_le_sum fun e _ => by simpa using hle e
          _ = ((Finset.univ.filter fun e : Edge (m + 1) =>
                ((network (m + 1)).edgeSrc e ∈ Sab ↔
                  (network (m + 1)).edgeDst e ∉ Sab)).card : ℝ) * β := by
              simp
          _ = (2 : ℝ) ^ (m + 1) * β := by
              congr 1
              have hcard := card_filter_edge_succ (m := m)
                (fun e : Edge (m + 1) => (network (m + 1)).edgeSrc e ∈ Sab ↔
                  (network (m + 1)).edgeDst e ∉ Sab)
                (fun k e => embedVert k ((network m).edgeSrc e) ∈ Sab ↔
                  embedVert k ((network m).edgeDst e) ∉ Sab)
                (fun _ _ => Iff.rfl)
              have hc0 : (Finset.univ.filter fun e : Edge m =>
                  embedVert 0 ((network m).edgeSrc e) ∈ Sab ↔
                    embedVert 0 ((network m).edgeDst e) ∉ Sab).card = 2 ^ m := by
                rw [← card_sSide_cut m]
                congr 1
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem0, not_not]
                tauto
              have hc1 : (Finset.univ.filter fun e : Edge m =>
                  embedVert 1 ((network m).edgeSrc e) ∈ Sab ↔
                    embedVert 1 ((network m).edgeDst e) ∉ Sab).card = 2 ^ m := by
                rw [← card_sSide_cut m]
                congr 1
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem1]
              have hc2 : (Finset.univ.filter fun e : Edge m =>
                  embedVert 2 ((network m).edgeSrc e) ∈ Sab ↔
                    embedVert 2 ((network m).edgeDst e) ∉ Sab).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e _; simp [hnot23 2 (Or.inl rfl)]
              have hc3 : (Finset.univ.filter fun e : Edge m =>
                  embedVert 3 ((network m).edgeSrc e) ∈ Sab ↔
                    embedVert 3 ((network m).edgeDst e) ∉ Sab).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e _; simp [hnot23 3 (Or.inr rfl)]
              rw [hcard, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
              push_cast; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      nlinarith

private lemma sum_ite_comm_mul {H E : Type*} [Fintype H] [Fintype E] [DecidableEq H]
    (h : H) (g : E → ℝ) (f : H → E → ℝ) :
    (∑ h' : H, ∑ e : E, (if h' = h then g e else 0) * f h' e) = ∑ e : E, g e * f h e := by
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
  · intro hm; exact (hm (Finset.mem_univ h)).elim

/-- Polyhedrality of `unitDemandPolytope m`. -/
theorem exists_finite_convexHull_unitDemandPolytope (m : ℕ) :
    ∃ S : Set (Comm m → ℝ), S.Finite ∧ unitDemandPolytope m = convexHull ℝ S := by
  classical
  let κ := (Comm m × Edge m) ⊕ (Comm m × Edge m)
  let ι := κ ⊕ (Comm m × Vert m) ⊕ (Comm m × Vert m) ⊕ Edge m ⊕ Comm m
  let A : Matrix ι (Comm m) ℝ := Matrix.of fun i h =>
    match i with
    | .inr (.inl ⟨h', v⟩) =>
        if h' = h then -((if (network m).commSrc h = v then (1 : ℝ) else 0) -
          (if (network m).commDst h = v then (1 : ℝ) else 0)) else 0
    | .inr (.inr (.inl ⟨h', v⟩)) =>
        if h' = h then ((if (network m).commSrc h = v then (1 : ℝ) else 0) -
          (if (network m).commDst h = v then (1 : ℝ) else 0)) else 0
    | .inr (.inr (.inr (.inr h'))) => if h' = h then -1 else 0
    | _ => 0
  let B : Matrix ι κ ℝ := Matrix.of fun i j =>
    match i, j with
    | .inl j', j => if j' = j then -1 else 0
    | .inr (.inl ⟨h, v⟩), .inl ⟨h', e⟩ =>
        if h' = h then (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
          (if (network m).edgeDst e = v then 1 else 0) else 0
    | .inr (.inl ⟨h, v⟩), .inr ⟨h', e⟩ =>
        if h' = h then -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
          (if (network m).edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inl ⟨h', e⟩ =>
        if h' = h then -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
          (if (network m).edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inr ⟨h', e⟩ =>
        if h' = h then (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
          (if (network m).edgeDst e = v then 1 else 0) else 0
    | .inr (.inr (.inr (.inl e))), .inl ⟨_, e'⟩ => if e' = e then 1 else 0
    | .inr (.inr (.inr (.inl e))), .inr ⟨_, e'⟩ => if e' = e then 1 else 0
    | _, _ => 0
  let b : ι → ℝ := fun i =>
    match i with
    | .inr (.inr (.inr (.inl _))) => 1
    | _ => 0
  have heq : unitDemandPolytope m = {d : Comm m → ℝ | ∃ ψ : κ → ℝ, A *ᵥ d + B *ᵥ ψ ≤ b} := by
    ext d
    simp only [unitDemandPolytope, Set.mem_ofPred_eq, isDynRoutable_iff]
    constructor
    · rintro ⟨hd0, f, hf⟩
      refine ⟨Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2), fun i => ?_⟩
      rcases i with (⟨h, e⟩ | ⟨h, e⟩) | ⟨h, v⟩ | ⟨h, v⟩ | e | h
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2) j) = -f.fwd h e := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1]; linarith [f.fwd_nonneg h e]
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2) j) = -f.bwd h e := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1]; linarith [f.bwd_nonneg h e]
      · dsimp only [κ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        rw [sum_ite_comm_mul h (fun e => (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0)) (fun h' e => f.fwd h' e),
            sum_ite_comm_mul h (fun e => -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0))) (fun h' e => f.bwd h' e)]
        have h1 : (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * f.fwd h e) +
          (∑ e : Edge m, -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * f.bwd h e) =
          ∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * (f.fwd h e - f.bwd h e) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        rw [h1, f.conserve h v]
        have hA : (∑ h' : Comm m, (if h = h' then
            -((if (network m).commSrc h' = v then (1 : ℝ) else 0) -
              (if (network m).commDst h' = v then 1 else 0)) else 0) * d h') =
          -((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then 1 else 0)) * d h := by simp
        rw [hA]
        split_ifs <;> linarith
      · dsimp only [κ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        rw [sum_ite_comm_mul h (fun e => -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0))) (fun h' e => f.fwd h' e),
            sum_ite_comm_mul h (fun e => (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0)) (fun h' e => f.bwd h' e)]
        have h1 : (∑ e : Edge m, -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * f.fwd h e) +
          (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * f.bwd h e) =
          -(∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * (f.fwd h e - f.bwd h e)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        rw [h1, f.conserve h v]
        have hA : (∑ h' : Comm m, (if h = h' then
            ((if (network m).commSrc h' = v then (1 : ℝ) else 0) -
              (if (network m).commDst h' = v then 1 else 0)) else 0) * d h') =
          ((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then 1 else 0)) * d h := by simp
        rw [hA]
        split_ifs <;> linarith
      · dsimp only [κ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h1 : (∑ h' : Comm m, ∑ e' : Edge m, (if e' = e then (1 : ℝ) else 0) * f.fwd h' e') +
          (∑ h' : Comm m, ∑ e' : Edge m, (if e' = e then (1 : ℝ) else 0) * f.bwd h' e') =
            f.edgeLoad e := by
          rw [RoutingFlow.edgeLoad_eq_sum]
          simp [Finset.sum_add_distrib]
        rw [h1]; exact hf e
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : (∑ h' : Comm m, (if h = h' then (-1 : ℝ) else 0) * d h') = -d h := by simp
        rw [h1]; linarith [hd0 h]
    · rintro ⟨ψ, hψ⟩
      have hd0 : ∀ h, 0 ≤ d h := fun h => by
        have h0 := hψ (.inr (.inr (.inr (.inr h))))
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero] at h0
        have h1 : (∑ h' : Comm m, (if h = h' then (-1 : ℝ) else 0) * d h') = -d h := by simp
        rw [h1] at h0; linarith
      have hfwd_nn (h : Comm m) (e : Edge m) : 0 ≤ ψ (.inl (h, e)) := by
        have h0 := hψ (.inl (.inl (h, e)))
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at h0
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) * ψ j) =
            -ψ (.inl (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0; linarith
      have hbwd_nn (h : Comm m) (e : Edge m) : 0 ≤ ψ (.inr (h, e)) := by
        have h0 := hψ (.inl (.inr (h, e)))
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at h0
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) * ψ j) =
            -ψ (.inr (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0; linarith
      have hcon (h : Comm m) (v : Vert m) :
          (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * (ψ (.inl (h, e)) - ψ (.inr (h, e)))) =
          (if (network m).commSrc h = v then d h else 0) -
            (if (network m).commDst h = v then d h else 0) := by
        have hle := hψ (.inr (.inl (h, v)))
        have hge := hψ (.inr (.inr (.inl (h, v))))
        dsimp only [κ] at hle hge
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type] at hle hge
        rw [sum_ite_comm_mul h (fun e => (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0)) (fun h' e => ψ (.inl (h', e))),
            sum_ite_comm_mul h (fun e => -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0))) (fun h' e => ψ (.inr (h', e)))] at hle
        rw [sum_ite_comm_mul h (fun e => -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0))) (fun h' e => ψ (.inl (h', e))),
            sum_ite_comm_mul h (fun e => (if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
              (if (network m).edgeDst e = v then 1 else 0)) (fun h' e => ψ (.inr (h', e)))] at hge
        have hA1 : (∑ h' : Comm m, (if h = h' then
            -((if (network m).commSrc h' = v then (1 : ℝ) else 0) -
              (if (network m).commDst h' = v then 1 else 0)) else 0) * d h') =
          -((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then 1 else 0)) * d h := by simp
        have hA2 : (∑ h' : Comm m, (if h = h' then
            ((if (network m).commSrc h' = v then (1 : ℝ) else 0) -
              (if (network m).commDst h' = v then 1 else 0)) else 0) * d h') =
          ((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then 1 else 0)) * d h := by simp
        rw [hA1] at hle
        rw [hA2] at hge
        have he1 : (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * (ψ (.inl (h, e)) - ψ (.inr (h, e)))) =
          (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * ψ (.inl (h, e))) +
          (∑ e : Edge m, -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * ψ (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        have he2 : -(∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * (ψ (.inl (h, e)) - ψ (.inr (h, e)))) =
          (∑ e : Edge m, -((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * ψ (.inl (h, e))) +
          (∑ e : Edge m, ((if (network m).edgeSrc e = v then (1 : ℝ) else 0) -
            (if (network m).edgeDst e = v then 1 else 0)) * ψ (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        have hdh : -((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then (1 : ℝ) else 0)) * d h =
          -((if (network m).commSrc h = v then d h else 0) -
            (if (network m).commDst h = v then d h else 0)) := by split_ifs <;> ring
        have hdh' : ((if (network m).commSrc h = v then (1 : ℝ) else 0) -
            (if (network m).commDst h = v then (1 : ℝ) else 0)) * d h =
          (if (network m).commSrc h = v then d h else 0) -
            (if (network m).commDst h = v then d h else 0) := by split_ifs <;> ring
        linarith
      refine ⟨hd0, ⟨fun h e => ψ (.inl (h, e)), fun h e => ψ (.inr (h, e)),
        hfwd_nn, hbwd_nn, hcon⟩, fun e => ?_⟩
      have h0 := hψ (.inr (.inr (.inr (.inl e))))
      dsimp only [κ] at h0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, b, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
        zero_add] at h0
      have h1 : (∑ h' : Comm m, ∑ e' : Edge m, (if e' =
        e then (1 : ℝ) else 0) * ψ (.inl (h', e'))) +
        (∑ h' : Comm m, ∑ e' : Edge m, (if e' = e then (1 : ℝ) else 0) * ψ (.inr (h', e'))) =
          ∑ h' : Comm m, (ψ (.inl (h', e)) + ψ (.inr (h', e))) := by
        simp [Finset.sum_add_distrib]
      rw [h1] at h0
      rw [RoutingFlow.edgeLoad_eq_sum]
      exact h0
  have hbdd : Bornology.IsBounded (unitDemandPolytope m) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(4 : ℝ) ^ m, fun d hd => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro h
    rw [Real.norm_eq_abs]
    have hcut := hd.2.cut_lower_bound {(network m).commSrc h}
    have hne_end : ∀ (k : ℕ) (c : Comm k), (network k).commSrc c ≠ (network k).commDst c := by
      intro k
      induction k with
      | zero => intro c; exact c.elim
      | succ k ih =>
          rintro (⟨⟩ | ⟨j, c⟩)
          · exact midA_ne_midB k
          · exact fun hc => ih c (embedVert_injective j hc)
    have hmem : h ∈ Finset.univ.filter (fun h' : Comm m =>
        (network m).commSrc h' ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
          (network m).commDst h' ∉ ({(network m).commSrc h} : Finset (Vert m))) := by
      simp [(hne_end m h).symm]
    calc |d h|
        ≤ ∑ h' : Comm m with
            ((network m).commSrc h' ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
              (network m).commDst h' ∉ ({(network m).commSrc h} : Finset (Vert m))),
            |d h'| := Finset.single_le_sum (fun h' _ => abs_nonneg (d h')) hmem
      _ ≤ ∑ e : Edge m with
            ((network m).edgeSrc e ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
              (network m).edgeDst e ∉ ({(network m).commSrc h} : Finset (Vert m))), (1 : ℝ) := hcut
      _ ≤ ∑ _e : Edge m, (1 : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one
      _ = (4 : ℝ) ^ m := by
          simp [card_edge]
  rw [heq] at hbdd ⊢
  exact exists_finite_convexHull_of_bounded_projection A B b hbdd


end Diamond

end RobustNetwork

end PaperLib
