module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Combinatorics.GraphImmersion.Clique
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Distance Chromatic Numbers, Partially Walk-Regular Graphs, and Polynomial Inertia Bounds

This module develops the foundational spectral and combinatorial machinery for distance powers of
finite simple graphs on top of `PaperLib.Combinatorics.SimpleGraph.DistancePower`,
`PaperLib.Combinatorics.SimpleGraph.Spectrum`,
`PaperLib.Combinatorics.SpectralGraph.FourCycleTrace`,
`PaperLib.Analysis.Matrix.HermitianSpectralCount`, and
`PaperLib.Combinatorics.GraphImmersion.Clique`:

1. **Distance chromatic numbers $\chi_k(G)$**: `SimpleGraph.distChromaticNum` defined as the
   chromatic number of the $k$-th distance power $G^{(k)}$, with base cases (`k = 0, 1`, `⊥`, `⊤`,
   empty graphs), monotonicity in both $k$ and $G$, isomorphism invariance, and the
   $\alpha_k$–$\chi_k$ packing bounds (`card_le_distIndepNum_mul_toNat_distChromaticNum`,
   `ceilDiv_distIndepNum_le_toNat_distChromaticNum`,
   `card_div_distIndepNum_le_toNat_distChromaticNum`).
2. **Elementary adjacency-power diagonal identities**: diagonal entries of $(A_G)^0$, $A_G$,
   and (reusing `SimpleGraph.adjMatrix_sq_apply_self` from `FourCycleTrace`) $(A_G)^2$, the local
   triangle finset `SimpleGraph.trianglesAt`, the length-$3$ closed-walk identity
   $((A_G)^3)_{vv} = 2 \cdot |G.\mathrm{trianglesAt}\;v|$, and the polynomial trace identity
   $\mathrm{tr}(p(A_G)) = \sum_i p(\lambda_i(G))$.
3. **`k`-partially walk-regular graphs**: `SimpleGraph.IsPartiallyWalkRegular` requiring
   $((A_G)^l)_{uu} = ((A_G)^l)_{vv}$ for all $l \le k$ and $u, v \in V$, closed-walk
   cardinality equivalence, universal $0$- and $1$-partial walk-regularity, $2$-partial
   walk-regularity for regular graphs, isomorphism invariance, vertex-transitivity sufficiency,
   and the constant-diagonal spectral average formula for polynomials of degree at most $k$.
4. **Extremal polynomial diagonal bounds**: `SimpleGraph.diagMin` ($w(p)$) and
   `SimpleGraph.diagMax` ($W(p)$), attainment by vertices, and collapse to the spectral average for
   $k$-partially walk-regular graphs.
5. **Abiad–Coutinho–Fiol (2019) polynomial inertia-type bounds**:
   `SimpleGraph.distIndepNum_le_inertia_poly` bounding $\alpha_k(G)$ by
   $\min\{|\{i : w(p) \le p(\lambda_i)\}|, |\{i : p(\lambda_i) \le W(p)\}|\}$ for every real
   polynomial $p$ of degree at most $k$, its specialization
   `SimpleGraph.IsPartiallyWalkRegular.distIndepNum_le_inertia_poly`, and the induced first lower
   bounds on $\chi_k(G)$ (`SimpleGraph.card_le_inertia_poly_mul_toNat_distChromaticNum`,
   `SimpleGraph.le_distChromaticNum_of_inertia_poly`).
6. **Concrete `[Nontrivial]` witnesses and separations**: exact computations and sharpness
   witnesses on `cycleGraph 4` ($C_4$), `pathGraph 4` ($P_4$), `completeGraph (Fin 3)` ($K_3$),
   and separation between `pathGraph 3` ($P_3$) and `cycleGraph 4` ($C_4$) for
   `SimpleGraph.IsPartiallyWalkRegular`.

## Main declarations

* **Distance chromatic numbers**: `SimpleGraph.distChromaticNum`,
  `SimpleGraph.distChromaticNum_def`, `SimpleGraph.distChromaticNum_one`,
  `SimpleGraph.distChromaticNum_zero`, `SimpleGraph.distChromaticNum_of_isEmpty`,
  `SimpleGraph.distChromaticNum_bot`, `SimpleGraph.distChromaticNum_top`,
  `SimpleGraph.distChromaticNum_le_card`, `SimpleGraph.distChromaticNum_ne_top`,
  `SimpleGraph.distChromaticNum_pos`, `SimpleGraph.distChromaticNum_mono`,
  `SimpleGraph.distChromaticNum_mono_graph`, `SimpleGraph.distChromaticNum_congr`,
  `SimpleGraph.card_le_distIndepNum_mul_toNat_distChromaticNum`,
  `SimpleGraph.ceilDiv_distIndepNum_le_toNat_distChromaticNum`,
  `SimpleGraph.card_div_distIndepNum_le_toNat_distChromaticNum`.
* **Diagonal identities and `trianglesAt`**: `SimpleGraph.adjMatrix_pow_zero_apply_self`,
  `SimpleGraph.adjMatrix_apply_self`,
  `SimpleGraph.trianglesAt`, `SimpleGraph.trianglesAt_def`, `SimpleGraph.mem_trianglesAt_iff`,
  `SimpleGraph.mem_trianglesAt_iff_exists`, `SimpleGraph.adjMatrix_cube_apply_self`,
  `SimpleGraph.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues`.
* **`k`-partially walk-regular graphs**: `SimpleGraph.IsPartiallyWalkRegular`,
  `SimpleGraph.isPartiallyWalkRegular_def`, `SimpleGraph.isPartiallyWalkRegular_iff_card_walk`,
  `SimpleGraph.IsPartiallyWalkRegular.anti`, `SimpleGraph.isPartiallyWalkRegular_zero`,
  `SimpleGraph.isPartiallyWalkRegular_one`,
  `SimpleGraph.IsRegularOfDegree.isPartiallyWalkRegular_two`,
  `SimpleGraph.Iso.adjMatrix_pow_apply`, `SimpleGraph.Iso.isPartiallyWalkRegular_iff`,
  `SimpleGraph.isPartiallyWalkRegular_of_forall_exists_iso`,
  `SimpleGraph.IsPartiallyWalkRegular.aeval_apply_diag_eq`,
  `SimpleGraph.IsPartiallyWalkRegular.aeval_apply_diag_eq_sum_eval_div`.
* **Diagonal extrema**: `SimpleGraph.diagMin`, `SimpleGraph.diagMax`, `SimpleGraph.diagMin_def`,
  `SimpleGraph.diagMax_def`, `SimpleGraph.diagMin_le`, `SimpleGraph.le_diagMax`,
  `SimpleGraph.diagMin_le_diagMax`, `SimpleGraph.exists_eq_diagMin`,
  `SimpleGraph.exists_eq_diagMax`, `SimpleGraph.IsPartiallyWalkRegular.diagMin_eq_apply`,
  `SimpleGraph.IsPartiallyWalkRegular.diagMax_eq_apply`,
  `SimpleGraph.IsPartiallyWalkRegular.diagMin_eq_diagMax`,
  `SimpleGraph.IsPartiallyWalkRegular.diagMin_eq_sum_eval_div`,
  `SimpleGraph.IsPartiallyWalkRegular.diagMax_eq_sum_eval_div`.
* **Abiad–Coutinho–Fiol (2019) inertia-type bounds**:
  `SimpleGraph.distIndepNum_le_inertia_poly`, `SimpleGraph.inertia_poly_pos`,
  `SimpleGraph.IsPartiallyWalkRegular.distIndepNum_le_inertia_poly`,
  `SimpleGraph.card_le_inertia_poly_mul_toNat_distChromaticNum`,
  `SimpleGraph.le_distChromaticNum_of_inertia_poly`,
  `SimpleGraph.ceilDiv_inertia_poly_le_toNat_distChromaticNum`,
  `SimpleGraph.IsPartiallyWalkRegular.card_le_inertia_poly_mul_toNat_distChromaticNum`,
  `SimpleGraph.IsPartiallyWalkRegular.le_distChromaticNum_of_inertia_poly`.
* **Concrete witnesses**: `SimpleGraph.isPartiallyWalkRegular_cycleGraph`,
  `SimpleGraph.distChromaticNum_cycleGraph_four_one`,
  `SimpleGraph.distIndepNum_cycleGraph_four_two`,
  `SimpleGraph.distChromaticNum_cycleGraph_four_two`,
  `SimpleGraph.charpoly_adjMatrix_cycleGraph_four`,
  `SimpleGraph.inertia_poly_cycleGraph_four_two_eq_one`,
  `SimpleGraph.distChromaticNum_pathGraph_four_one`,
  `SimpleGraph.distChromaticNum_pathGraph_four_two`,
  `SimpleGraph.distChromaticNum_pathGraph_four_three`,
  `SimpleGraph.diagMin_pathGraph_four_X_sq`,
  `SimpleGraph.diagMax_pathGraph_four_X_sq`,
  `SimpleGraph.not_isPartiallyWalkRegular_pathGraph_four_two`,
  `SimpleGraph.inertia_poly_pathGraph_four_X_sq_eq_two`,
  `SimpleGraph.isPartiallyWalkRegular_completeGraph`,
  `SimpleGraph.card_trianglesAt_completeGraph_fin_three`,
  `SimpleGraph.adjMatrix_cube_apply_self_completeGraph_fin_three`,
  `SimpleGraph.distChromaticNum_completeGraph_fin_three_one`,
  `SimpleGraph.isPartiallyWalkRegular_pathGraph_three_one`,
  `SimpleGraph.not_isPartiallyWalkRegular_pathGraph_three_two`,
  `SimpleGraph.card_trianglesAt_pathGraph_three`,
  `SimpleGraph.adjMatrix_cube_apply_self_pathGraph_three`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Distance Chromatic Numbers -/

section DistChromatic

variable {V W : Type*}

/-- The distance-$k$ chromatic number $\chi_k(G)$ of a simple graph $G$, defined as the
chromatic number of its $k$-th distance power $G^{(k)}$. -/
noncomputable def distChromaticNum (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  (G.graphPower k).chromaticNumber

/-- Definitional unfolding of `SimpleGraph.distChromaticNum`. -/
theorem distChromaticNum_def (G : SimpleGraph V) (k : ℕ) :
    G.distChromaticNum k = (G.graphPower k).chromaticNumber := rfl

/-- The $1$-distance chromatic number equals the ordinary chromatic number $\chi(G)$. -/
@[simp]
theorem distChromaticNum_one (G : SimpleGraph V) :
    G.distChromaticNum 1 = G.chromaticNumber := by
  rw [distChromaticNum_def, graphPower_one]

/-- On a nonempty vertex type, the $0$-distance chromatic number equals $1$. -/
@[simp]
theorem distChromaticNum_zero [Nonempty V] (G : SimpleGraph V) :
    G.distChromaticNum 0 = 1 := by
  rw [distChromaticNum_def, graphPower_zero, chromaticNumber_bot]

/-- On an empty vertex type, every distance chromatic number is $0$. -/
@[simp]
theorem distChromaticNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.distChromaticNum k = 0 := by
  rw [distChromaticNum_def, chromaticNumber_eq_zero_of_isEmpty]

/-- On a nonempty vertex type, every distance chromatic number of $\bot$ is $1$. -/
@[simp]
theorem distChromaticNum_bot [Nonempty V] (k : ℕ) :
    (⊥ : SimpleGraph V).distChromaticNum k = 1 := by
  rw [distChromaticNum_def, graphPower_bot, chromaticNumber_bot]

/-- On a finite vertex type, for $k \ge 1$, the $k$-distance chromatic number of $\top$ equals
$|V|$. -/
@[simp]
theorem distChromaticNum_top [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).distChromaticNum k = Fintype.card V := by
  rw [distChromaticNum_def, graphPower_top hk, chromaticNumber_top]

/-- On a finite vertex type, the distance chromatic number is bounded above by $|V|$. -/
theorem distChromaticNum_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distChromaticNum k ≤ Fintype.card V := by
  rw [distChromaticNum_def]
  exact (G.graphPower k).chromaticNumber_le_card

/-- On a finite vertex type, every distance chromatic number is finite (`≠ ⊤`). -/
theorem distChromaticNum_ne_top [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.distChromaticNum k ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (G.distChromaticNum_le_card k)

/-- On a nonempty vertex type, every distance chromatic number is positive. -/
theorem distChromaticNum_pos [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    0 < G.distChromaticNum k := by
  rw [pos_iff_ne_zero, ne_eq, distChromaticNum_def, chromaticNumber_eq_zero_iff]
  exact not_isEmpty_iff.mpr ‹Nonempty V›

/-- Monotonicity in the distance threshold: $k_1 \le k_2$ implies
$\chi_{k_1}(G) \le \chi_{k_2}(G)$. -/
@[gcongr, mono]
theorem distChromaticNum_mono (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.distChromaticNum k₁ ≤ G.distChromaticNum k₂ := by
  rw [distChromaticNum_def, distChromaticNum_def]
  exact chromaticNumber_mono _ (graphPower_mono le_rfl hk)

/-- Monotonicity in the graph: $G \le H$ implies $\chi_k(G) \le \chi_k(H)$. -/
@[gcongr, mono]
theorem distChromaticNum_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    G.distChromaticNum k ≤ H.distChromaticNum k := by
  rw [distChromaticNum_def, distChromaticNum_def]
  exact chromaticNumber_mono _ (graphPower_mono hGH le_rfl)

/-- Isomorphic graphs have identical distance chromatic numbers. -/
theorem distChromaticNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.distChromaticNum k = H.distChromaticNum k := by
  rw [distChromaticNum_def, distChromaticNum_def]
  exact chromaticNumber_congr (e.graphPower k)

/-- Every finite simple graph satisfies $|V| \le \alpha_k(G)\,\chi_k(G)$. -/
theorem card_le_distIndepNum_mul_toNat_distChromaticNum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V ≤ G.distIndepNum k * (G.distChromaticNum k).toNat := by
  rw [distIndepNum_def, distChromaticNum_def]
  exact card_le_indepNum_mul_toNat_chromaticNumber (G.graphPower k)

/-- Every nonempty finite simple graph satisfies $\lceil |V| / \alpha_k(G) \rceil \le \chi_k(G)$.
-/
theorem ceilDiv_distIndepNum_le_toNat_distChromaticNum [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V + G.distIndepNum k - 1) / G.distIndepNum k ≤
      (G.distChromaticNum k).toNat := by
  rw [distIndepNum_def, distChromaticNum_def]
  exact ceilDiv_indepNum_le_toNat_chromaticNumber (G.graphPower k)

/-- Every nonempty finite simple graph satisfies $|V| / \alpha_k(G) \le \chi_k(G)$
over $\mathbb{R}$. -/
theorem card_div_distIndepNum_le_toNat_distChromaticNum [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V : ℝ) / (G.distIndepNum k : ℝ) ≤ ((G.distChromaticNum k).toNat : ℝ) := by
  have hpos : (0 : ℝ) < (G.distIndepNum k : ℝ) := Nat.cast_pos.mpr (G.distIndepNum_pos k)
  rw [div_le_iff₀ hpos]
  exact_mod_cast (G.card_le_distIndepNum_mul_toNat_distChromaticNum k).trans_eq
    (Nat.mul_comm _ _)

end DistChromatic

/-! ### 2. Elementary Adjacency-Power Diagonal Identities and Local Triangles -/

section DiagonalIdentities

variable {V : Type*}

/-- The $(v, v)$-entry of $(A_G)^0$ equals $1$ over any semiring. -/
theorem adjMatrix_pow_zero_apply_self {R : Type*} [Semiring R] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix R) ^ 0) v v = 1 := by
  simp

/-- Every diagonal entry $(A_G)_{vv}$ equals $0$. -/
theorem adjMatrix_apply_self {R : Type*} [Zero R] [One R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.adjMatrix R v v = 0 := by
  simp

/-- The finset of $2$-element subsets $\{u, w\} \subseteq N_G(v)$ whose vertices are adjacent in
$G$, representing the triangles of $G$ containing $v$. -/
def trianglesAt (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (v : V)
    [Fintype (G.neighborSet v)] : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard 2).filter fun s : Finset V ↦
    ∀ u ∈ s, ∀ w ∈ s, u ≠ w → G.Adj u w

/-- Definitional unfolding of `SimpleGraph.trianglesAt`. -/
theorem trianglesAt_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (v : V)
    [Fintype (G.neighborSet v)] :
    G.trianglesAt v =
      ((G.neighborFinset v).powersetCard 2).filter fun s : Finset V ↦
        ∀ u ∈ s, ∀ w ∈ s, u ≠ w → G.Adj u w := rfl

/-- Membership characterization of `SimpleGraph.trianglesAt`. -/
@[simp, grind =]
theorem mem_trianglesAt_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    [Fintype (G.neighborSet v)] {s : Finset V} :
    s ∈ G.trianglesAt v ↔ s ⊆ G.neighborFinset v ∧ s.card = 2 ∧ G.IsClique (s : Set V) := by
  simp only [trianglesAt_def, Finset.mem_filter, Finset.mem_powersetCard, IsClique, Set.Pairwise,
    Finset.mem_coe]
  tauto

/-- Explicit pair characterization of `SimpleGraph.trianglesAt`: $s \in G.\mathrm{trianglesAt}\;v$
if and only if $s = \{u, w\}$ for some adjacent pair $u, w \in N_G(v)$. -/
theorem mem_trianglesAt_iff_exists [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} [Fintype (G.neighborSet v)] {s : Finset V} :
    s ∈ G.trianglesAt v ↔
      ∃ u ∈ G.neighborFinset v, ∃ w ∈ G.neighborFinset v, G.Adj u w ∧ s = {u, w} := by
  rw [mem_trianglesAt_iff]
  constructor
  · rintro ⟨hsub, hcard, hcliq⟩
    obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hu : u ∈ G.neighborFinset v := hsub (Finset.mem_insert_self u _)
    have hw : w ∈ G.neighborFinset v :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hadj : G.Adj u w :=
      hcliq (Finset.mem_coe.mpr (Finset.mem_insert_self u _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) hne
    exact ⟨u, hu, w, hw, hadj, rfl⟩
  · rintro ⟨u, hu, w, hw, hadj, rfl⟩
    refine ⟨?_, Finset.card_pair hadj.ne, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hxy rfl).elim

/-- The $(v, v)$-entry of $(A_G)^3$ equals $2 \cdot |G.\mathrm{trianglesAt}\;v|$ over any
semiring. -/
theorem adjMatrix_cube_apply_self {R : Type*} [Semiring R] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix R) ^ 3) v v = 2 * ((G.trianglesAt v).card : R) := by
  have hpow : ((G.adjMatrix R) ^ 3) v v =
      ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset v,
        if G.Adj u w then (1 : R) else 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, mul_adjMatrix_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [adjMatrix_mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [adjMatrix_apply]
  let S : Finset (V × V) :=
    (G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p ↦ G.Adj p.1 p.2
  have hS_card : ((S.card : ℕ) : R) = ((G.adjMatrix R) ^ 3) v v := by
    rw [hpow]
    have hcard_eq : S.card =
        ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset v,
          if G.Adj u w then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Finset.sum_product_right]
    rw [hcard_eq]
    push_cast
    rfl
  have hfib : S.card = 2 * (G.trianglesAt v).card := by
    have hmap : ∀ p ∈ S, ({p.1, p.2} : Finset V) ∈ G.trianglesAt v := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      exact mem_trianglesAt_iff_exists.mpr ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hpair : ∀ s ∈ G.trianglesAt v,
        (S.filter fun p ↦ ({p.1, p.2} : Finset V) = s).card = 2 := by
      intro s hs
      obtain ⟨u, hu, w, hw, hadj, rfl⟩ := mem_trianglesAt_iff_exists.mp hs
      have hfilt : (S.filter fun p ↦ ({p.1, p.2} : Finset V) = {u, w}) = {(u, w), (w, u)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hset⟩
          have ha_mem : a ∈ ({u, w} : Finset V) := hset ▸ Finset.mem_insert_self a {b}
          have hb_mem : b ∈ ({u, w} : Finset V) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact (G.irrefl hab).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (G.irrefl hab).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hw⟩, hadj⟩, rfl⟩
          · exact ⟨⟨⟨hw, hu⟩, hadj.symm⟩, Finset.pair_comm _ _⟩
      have hpne : (u, w) ≠ (w, u) := fun h ↦ hadj.ne (congrArg Prod.fst h)
      rw [hfilt, Finset.card_pair hpne]
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hS_card, hfib, Nat.cast_mul, Nat.cast_ofNat]

/-- Trace spectral formula for real polynomials of the adjacency matrix:
$\mathrm{tr}(p(A_G)) = \sum_i p(\lambda_i(G))$. -/
theorem trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
  have hA := G.isHermitian_adjMatrix_real
  rw [hA.aeval_eq_conj_diagonal p, Matrix.trace_mul_cycle]
  have hunit : (hA.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
      (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hunit, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  rw [← Fintype.sum_equiv e (fun v ↦ p.eval (hA.eigenvalues v))
    (fun i ↦ p.eval (G.adjEigenvalues i))]
  intro v
  simp only [e, adjEigenvalues_def, Matrix.IsHermitian.eigenvalues]

end DiagonalIdentities

/-! ### 3. `k`-Partially Walk-Regular Graphs -/

section PartiallyWalkRegular

variable {V W : Type*}

/-- A finite simple graph $G$ is *$k$-partially walk-regular* if for every $l \le k$, all vertices
have the same diagonal entry $((A_G)^l)_{uu}$, i.e., the same number of closed walks of length $l$.
-/
def IsPartiallyWalkRegular [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ l ≤ k, ∀ u v : V, ((G.adjMatrix ℝ) ^ l) u u = ((G.adjMatrix ℝ) ^ l) v v

/-- Definitional characterization of `SimpleGraph.IsPartiallyWalkRegular`. -/
theorem isPartiallyWalkRegular_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.IsPartiallyWalkRegular k ↔
      ∀ l ≤ k, ∀ u v : V, ((G.adjMatrix ℝ) ^ l) u u = ((G.adjMatrix ℝ) ^ l) v v :=
  Iff.rfl

/-- Closed-walk cardinality characterization of `SimpleGraph.IsPartiallyWalkRegular`. -/
theorem isPartiallyWalkRegular_iff_card_walk [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    G.IsPartiallyWalkRegular k ↔
      ∀ l ≤ k, ∀ u v : V,
        Fintype.card {w : G.Walk u u // w.length = l} =
          Fintype.card {w : G.Walk v v // w.length = l} := by
  rw [isPartiallyWalkRegular_def]
  refine forall₂_congr fun l _ ↦ forall₂_congr fun u v ↦ ?_
  rw [G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) l u u,
    G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) l v v, Nat.cast_inj]
  rfl

/-- Antitonicity of `SimpleGraph.IsPartiallyWalkRegular` in the degree bound $k$. -/
theorem IsPartiallyWalkRegular.anti [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.IsPartiallyWalkRegular k₂) :
    G.IsPartiallyWalkRegular k₁ :=
  fun l hl u v ↦ h l (hl.trans hk) u v

/-- Every finite simple graph is $0$-partially walk-regular. -/
@[simp]
theorem isPartiallyWalkRegular_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsPartiallyWalkRegular 0 := by
  intro l hl u v
  obtain rfl : l = 0 := Nat.le_zero.mp hl
  rw [G.adjMatrix_pow_zero_apply_self u, G.adjMatrix_pow_zero_apply_self v]

/-- Every finite simple graph is $1$-partially walk-regular. -/
@[simp]
theorem isPartiallyWalkRegular_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsPartiallyWalkRegular 1 := by
  intro l hl u v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
  · rw [G.adjMatrix_pow_zero_apply_self u, G.adjMatrix_pow_zero_apply_self v]
  · rw [pow_one, G.adjMatrix_apply_self u, G.adjMatrix_apply_self v]

/-- Every finite regular simple graph is $2$-partially walk-regular. -/
theorem IsRegularOfDegree.isPartiallyWalkRegular_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.IsPartiallyWalkRegular 2 := by
  intro l hl u v
  have hcases : l ≤ 1 ∨ l = 2 := by omega
  rcases hcases with h1 | rfl
  · exact G.isPartiallyWalkRegular_one l h1 u v
  · rw [G.adjMatrix_sq_apply_self u, G.adjMatrix_sq_apply_self v, hreg u, hreg v]

/-- Graph isomorphisms preserve entries of adjacency matrix powers over any semiring. -/
theorem Iso.adjMatrix_pow_apply {R : Type*} [Semiring R] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (l : ℕ) (u v : V) :
    ((G.adjMatrix R) ^ l) u v = ((H.adjMatrix R) ^ l) (e u) (e v) := by
  have hre : (G.adjMatrix R).reindex e.toEquiv e.toEquiv = H.adjMatrix R :=
    e.reindex_adjMatrix R
  have hmul : ∀ A B : Matrix V V R,
      (A * B).reindex e.toEquiv e.toEquiv =
        A.reindex e.toEquiv e.toEquiv * B.reindex e.toEquiv e.toEquiv := fun A B ↦ by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv e.symm.toEquiv _ _ fun z ↦ rfl).symm
  have hpow : ∀ m : ℕ, ((G.adjMatrix R) ^ m).reindex e.toEquiv e.toEquiv = (H.adjMatrix R) ^ m := by
    intro m
    induction m with
    | zero =>
      ext x y
      simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, pow_succ, hmul, ih, hre]
  have heq := congrFun (congrFun (hpow l) (e u)) (e v)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at heq
  have h1 : e.toEquiv.symm (e u) = u := e.symm_apply_apply u
  have h2 : e.toEquiv.symm (e v) = v := e.symm_apply_apply v
  rw [h1, h2] at heq
  exact heq

/-- Graph isomorphisms preserve $k$-partial walk-regularity. -/
theorem Iso.isPartiallyWalkRegular_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.IsPartiallyWalkRegular k ↔ H.IsPartiallyWalkRegular k := by
  simp only [isPartiallyWalkRegular_def]
  constructor
  · intro h l hl u' v'
    rw [← e.apply_symm_apply u', ← e.apply_symm_apply v', ← e.adjMatrix_pow_apply,
      ← e.adjMatrix_pow_apply]
    exact h l hl (e.symm u') (e.symm v')
  · intro h l hl u v
    rw [e.adjMatrix_pow_apply, e.adjMatrix_pow_apply]
    exact h l hl (e u) (e v)

/-- Every finite vertex-transitive simple graph is $k$-partially walk-regular for every $k$. -/
theorem isPartiallyWalkRegular_of_forall_exists_iso [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htrans : ∀ u v : V, ∃ e : G ≃g G, e u = v) (k : ℕ) :
    G.IsPartiallyWalkRegular k := by
  intro l _ u v
  obtain ⟨e, he⟩ := htrans u v
  rw [e.adjMatrix_pow_apply (R := ℝ) l u u, he]

private lemma aeval_adjMatrix_apply {F : Type*} [CommSemiring F] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : F[X]) (u v : V) :
    (Polynomial.aeval (G.adjMatrix F) p) u v =
      ∑ l ∈ Finset.range (p.natDegree + 1), p.coeff l * ((G.adjMatrix F) ^ l) u v := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- For a $k$-partially walk-regular graph $G$ and a polynomial $p$ of degree at most $k$, the
diagonal entries of $p(A_G)$ are constant across all vertices. -/
theorem IsPartiallyWalkRegular.aeval_apply_diag_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (u v : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u = (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
  rw [aeval_adjMatrix_apply, aeval_adjMatrix_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hp
  rw [hG l hlk u v]

/-- Constant-diagonal spectral formula: for a nonempty $k$-partially walk-regular graph $G$ and a
real polynomial $p$ of degree at most $k$, every diagonal entry of $p(A_G)$ equals the spectral
average $\frac{1}{|V|}\sum_i p(\lambda_i(G))$. -/
theorem IsPartiallyWalkRegular.aeval_apply_diag_eq_sum_eval_div [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]} (hp : p.natDegree ≤ k) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ) := by
  have htr : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
      (Fintype.card V : ℝ) * (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : ∀ v ∈ Finset.univ,
        (Polynomial.aeval (G.adjMatrix ℝ) p) v v = (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
      fun v _ ↦ hG.aeval_apply_diag_eq hp v u
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hpos, mul_comm, ← htr, G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues p]

end PartiallyWalkRegular

/-! ### 4. Extremal Polynomial Diagonal Entries -/

section DiagonalExtrema

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The minimum diagonal entry $w(p) = \min_{u \in V} p(A_G)_{uu}$ of $p(A_G)$ on a nonempty
finite graph. -/
noncomputable def diagMin (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (p : ℝ[X]) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- The maximum diagonal entry $W(p) = \max_{u \in V} p(A_G)_{uu}$ of $p(A_G)$ on a nonempty
finite graph. -/
noncomputable def diagMax (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (p : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- Definitional unfolding of `SimpleGraph.diagMin`. -/
theorem diagMin_def (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) :
    G.diagMin p =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- Definitional unfolding of `SimpleGraph.diagMax`. -/
theorem diagMax_def (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) :
    G.diagMax p =
      Finset.univ.sup' Finset.univ_nonempty fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- Every diagonal entry of $p(A_G)$ is at least `G.diagMin p`. -/
theorem diagMin_le (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) (u : V) :
    G.diagMin p ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  rw [diagMin_def]
  exact Finset.inf'_le _ (Finset.mem_univ u)

/-- Every diagonal entry of $p(A_G)$ is at most `G.diagMax p`. -/
theorem le_diagMax (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ G.diagMax p := by
  rw [diagMax_def]
  exact Finset.le_sup' (fun v ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) (Finset.mem_univ u)

/-- Always `G.diagMin p ≤ G.diagMax p` on a nonempty finite graph. -/
theorem diagMin_le_diagMax (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) :
    G.diagMin p ≤ G.diagMax p := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (G.diagMin_le p u).trans (G.le_diagMax p u)

/-- Lower-bound characterization of `SimpleGraph.diagMin`. -/
theorem le_diagMin_iff {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {p : ℝ[X]}
    {c : ℝ} :
    c ≤ G.diagMin p ↔ ∀ u : V, c ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  rw [diagMin_def, Finset.le_inf'_iff]
  simp

/-- Upper-bound characterization of `SimpleGraph.diagMax`. -/
theorem diagMax_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {p : ℝ[X]}
    {c : ℝ} :
    G.diagMax p ≤ c ↔ ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ c := by
  rw [diagMax_def, Finset.sup'_le_iff]
  simp

/-- There exists a vertex attaining `G.diagMin p`. -/
theorem exists_eq_diagMin (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) :
    ∃ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = G.diagMin p := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u
  exact ⟨u, hu.symm⟩

/-- There exists a vertex attaining `G.diagMax p`. -/
theorem exists_eq_diagMax (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (p : ℝ[X]) :
    ∃ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = G.diagMax p := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun u ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u
  exact ⟨u, hu.symm⟩

/-- For a constant polynomial `Polynomial.C c`, `G.diagMin (Polynomial.C c) = c`. -/
@[simp]
theorem diagMin_C (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (c : ℝ) :
    G.diagMin (Polynomial.C c) = c := by
  refine le_antisymm ?_ (le_diagMin_iff.mpr fun u ↦ by
    simp [Algebra.algebraMap_eq_smul_one])
  obtain ⟨u⟩ := ‹Nonempty V›
  simpa [Algebra.algebraMap_eq_smul_one] using G.diagMin_le (Polynomial.C c) u

/-- For a constant polynomial `Polynomial.C c`, `G.diagMax (Polynomial.C c) = c`. -/
@[simp]
theorem diagMax_C (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (c : ℝ) :
    G.diagMax (Polynomial.C c) = c := by
  refine le_antisymm (diagMax_le_iff.mpr fun u ↦ by
    simp [Algebra.algebraMap_eq_smul_one]) ?_
  obtain ⟨u⟩ := ‹Nonempty V›
  simpa [Algebra.algebraMap_eq_smul_one] using G.le_diagMax (Polynomial.C c) u

/-- Under $k$-partial walk-regularity and $\deg p \le k$, `G.diagMin p` equals every diagonal
entry of $p(A_G)$. -/
theorem IsPartiallyWalkRegular.diagMin_eq_apply [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (u : V) :
    G.diagMin p = (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  refine le_antisymm (G.diagMin_le p u) (le_diagMin_iff.mpr fun v ↦ ?_)
  rw [hG.aeval_apply_diag_eq hp u v]

/-- Under $k$-partial walk-regularity and $\deg p \le k$, `G.diagMax p` equals every diagonal
entry of $p(A_G)$. -/
theorem IsPartiallyWalkRegular.diagMax_eq_apply [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (u : V) :
    G.diagMax p = (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  refine le_antisymm (diagMax_le_iff.mpr fun v ↦ ?_) (G.le_diagMax p u)
  rw [hG.aeval_apply_diag_eq hp v u]

/-- Under $k$-partial walk-regularity and $\deg p \le k$, `G.diagMin p = G.diagMax p`. -/
theorem IsPartiallyWalkRegular.diagMin_eq_diagMax [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    G.diagMin p = G.diagMax p := by
  obtain ⟨u⟩ := ‹Nonempty V›
  rw [hG.diagMin_eq_apply hp u, hG.diagMax_eq_apply hp u]

/-- Under $k$-partial walk-regularity and $\deg p \le k$, `G.diagMin p` equals the spectral
average $\frac{1}{|V|}\sum_i p(\lambda_i(G))$. -/
theorem IsPartiallyWalkRegular.diagMin_eq_sum_eval_div [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    G.diagMin p =
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  rw [hG.diagMin_eq_apply hp u, hG.aeval_apply_diag_eq_sum_eval_div hp u]

/-- Under $k$-partial walk-regularity and $\deg p \le k$, `G.diagMax p` equals the spectral
average $\frac{1}{|V|}\sum_i p(\lambda_i(G))$. -/
theorem IsPartiallyWalkRegular.diagMax_eq_sum_eval_div [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    G.diagMax p =
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ) := by
  rw [← hG.diagMin_eq_diagMax hp, hG.diagMin_eq_sum_eval_div hp]

end DiagonalExtrema

/-! ### 5. Abiad–Coutinho–Fiol (2019) Inertia-Type Bound -/

section PowerInertiaBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_eigenvalues_aeval_ge_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (c : ℝ) :
    #{v : V | c ≤ (G.isHermitian_adjMatrix_real.aeval p).eigenvalues v} =
      #{i : Fin (Fintype.card V) | c ≤ p.eval (G.adjEigenvalues i)} := by
  rw [G.isHermitian_adjMatrix_real.card_eigenvalues_aeval_ge p c,
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (P := fun x ↦ c ≤ p.eval x)]
  simp only [adjEigenvalues_def]

private lemma card_eigenvalues_aeval_le_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (c : ℝ) :
    #{v : V | (G.isHermitian_adjMatrix_real.aeval p).eigenvalues v ≤ c} =
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ c} := by
  rw [G.isHermitian_adjMatrix_real.card_eigenvalues_aeval_le p c,
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (P := fun x ↦ p.eval x ≤ c)]
  simp only [adjEigenvalues_def]

private lemma mem_diagonal_eigenvalues_iff {m : Type*} [Fintype m] [DecidableEq m]
    {d : m → ℝ} {B : Matrix m m ℝ} (hBd : B = Matrix.diagonal d) (hB : B.IsHermitian) (j : m) :
    ∃ u : m, hB.eigenvalues j = d u := by
  have hmem : hB.eigenvalues j ∈ Multiset.map hB.eigenvalues Finset.univ.val :=
    Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hroots : Multiset.map hB.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have hr := hB.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id] at hr
    change B.charpoly.roots = Multiset.map hB.eigenvalues Finset.univ.val at hr
    rw [← hr, hBd, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hroots, Multiset.mem_map] at hmem
  obtain ⟨u, _, hu⟩ := hmem
  exact ⟨u, hu.symm⟩

/-- **Abiad–Coutinho–Fiol (2019) inertia-type bound**: for every finite nonempty simple graph $G$
and every real polynomial $p$ of degree at most $k$,
$$\alpha_k(G) \le \min\bigl\{|\{i : w(p) \le p(\lambda_i(G))\}|,
  |\{i : p(\lambda_i(G)) \le W(p)\}|\bigr\}.$$ -/
theorem distIndepNum_le_inertia_poly [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    G.distIndepNum k ≤
      min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} := by
  obtain ⟨s, hs⟩ := G.exists_isNDistIndepSet_distIndepNum k
  have hs_indep : G.IsDistIndepSet k (s : Set V) := hs.isDistIndepSet
  have hs_card : s.card = G.distIndepNum k := hs.card_eq
  let M : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) p
  have hM : M.IsHermitian := G.isHermitian_adjMatrix_real.aeval p
  let f : ↥(s : Set V) ↪ V := Function.Embedding.subtype (· ∈ s)
  let B : Matrix ↥(s : Set V) ↥(s : Set V) ℝ := M.submatrix f f
  have hB : B.IsHermitian := hM.submatrix f
  let d : ↥(s : Set V) → ℝ := fun u ↦ M u.1 u.1
  have hBd : B = Matrix.diagonal d := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [B, d, f]
    · have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      have hlt : (k : ℕ∞) < G.edist u.1 v.1 :=
        isDistIndepSet_iff.mp hs_indep u.2 v.2 hne
      have hzero : M u.1 v.1 = 0 := aeval_adjMatrix_apply_eq_zero_of_lt_edist hp hlt
      simp [B, f, huv, hzero]
  have hinter : Matrix.Interlaces hB hM := Matrix.Interlaces.submatrix hM f
  have hge_B : ∀ j : ↥(s : Set V), G.diagMin p ≤ hB.eigenvalues j := fun j ↦ by
    obtain ⟨u, hu⟩ := mem_diagonal_eigenvalues_iff hBd hB j
    exact hu ▸ G.diagMin_le p u.1
  have hle_B : ∀ j : ↥(s : Set V), hB.eigenvalues j ≤ G.diagMax p := fun j ↦ by
    obtain ⟨u, hu⟩ := mem_diagonal_eigenvalues_iff hBd hB j
    exact hu ▸ G.le_diagMax p u.1
  have hcard_ge : s.card ≤
      #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)} := by
    rw [← card_eigenvalues_aeval_ge_eq G p (G.diagMin p), ← Fintype.card_coe s]
    exact hinter.card_le_card_eigenvalues_ge hge_B
  have hcard_le : s.card ≤
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} := by
    rw [← card_eigenvalues_aeval_le_eq G p (G.diagMax p), ← Fintype.card_coe s]
    exact hinter.card_le_card_eigenvalues_le hle_B
  rw [← hs_card]
  exact le_min hcard_ge hcard_le

/-- On every finite nonempty simple graph, the inertia-type polynomial denominator is strictly
positive for every polynomial $p$. -/
theorem inertia_poly_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    0 < min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} :=
  lt_of_lt_of_le (G.distIndepNum_pos p.natDegree) (G.distIndepNum_le_inertia_poly le_rfl)

/-- Inertia-type upper bound on $\alpha_k(G)$ specialized to $k$-partially walk-regular graphs. -/
theorem IsPartiallyWalkRegular.distIndepNum_le_inertia_poly [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    G.distIndepNum k ≤
      min #{i : Fin (Fintype.card V) |
            (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) / (Fintype.card V : ℝ) ≤
              p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) |
            p.eval (G.adjEigenvalues i) ≤
              (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) /
                (Fintype.card V : ℝ)} := by
  have h := G.distIndepNum_le_inertia_poly hp
  rwa [hG.diagMin_eq_sum_eval_div hp, hG.diagMax_eq_sum_eval_div hp] at h

/-- Multiplicative form of the first inertia-type lower bound on $\chi_k(G)$. -/
theorem card_le_inertia_poly_mul_toNat_distChromaticNum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    Fintype.card V ≤
      min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} *
        (G.distChromaticNum k).toNat :=
  (G.card_le_distIndepNum_mul_toNat_distChromaticNum k).trans
    (Nat.mul_le_mul_right _ (G.distIndepNum_le_inertia_poly hp))

/-- Ceiling-division form of the first inertia-type lower bound on $\chi_k(G)$. -/
theorem ceilDiv_inertia_poly_le_toNat_distChromaticNum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V +
        min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} - 1) /
      min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} ≤
        (G.distChromaticNum k).toNat := by
  have hpos := G.inertia_poly_pos p
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have hprod := G.card_le_inertia_poly_mul_toNat_distChromaticNum hp
  have hcomm :
      (G.distChromaticNum k).toNat *
          min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
              #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} =
        min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} *
          (G.distChromaticNum k).toNat :=
    Nat.mul_comm _ _
  omega

/-- **First inertia-type lower bound on $\chi_k(G)$** (real division form, with positive
denominator guaranteed by `SimpleGraph.inertia_poly_pos`). -/
theorem le_distChromaticNum_of_inertia_poly [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V : ℝ) /
      ((min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} : ℕ) :
          ℝ) ≤
      ((G.distChromaticNum k).toNat : ℝ) := by
  have hpos : (0 : ℝ) <
      ((min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} : ℕ) :
          ℝ) :=
    Nat.cast_pos.mpr (G.inertia_poly_pos p)
  rw [div_le_iff₀ hpos]
  exact_mod_cast (G.card_le_inertia_poly_mul_toNat_distChromaticNum hp).trans_eq
    (Nat.mul_comm _ _)

/-- Multiplicative form of the first inertia-type lower bound on $\chi_k(G)$ for $k$-partially
walk-regular graphs. -/
theorem IsPartiallyWalkRegular.card_le_inertia_poly_mul_toNat_distChromaticNum [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    Fintype.card V ≤
      min #{i : Fin (Fintype.card V) |
            (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) / (Fintype.card V : ℝ) ≤
              p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) |
            p.eval (G.adjEigenvalues i) ≤
              (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) /
                (Fintype.card V : ℝ)} *
        (G.distChromaticNum k).toNat := by
  have h := G.card_le_inertia_poly_mul_toNat_distChromaticNum hp
  rwa [hG.diagMin_eq_sum_eval_div hp, hG.diagMax_eq_sum_eval_div hp] at h

/-- Real division form of the first inertia-type lower bound on $\chi_k(G)$ for $k$-partially
walk-regular graphs. -/
theorem IsPartiallyWalkRegular.le_distChromaticNum_of_inertia_poly [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V : ℝ) /
      ((min #{i : Fin (Fintype.card V) |
              (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) / (Fintype.card V : ℝ) ≤
                p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) |
              p.eval (G.adjEigenvalues i) ≤
                (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) /
                  (Fintype.card V : ℝ)} : ℕ) : ℝ) ≤
      ((G.distChromaticNum k).toNat : ℝ) := by
  have h := G.le_distChromaticNum_of_inertia_poly hp
  rwa [hG.diagMin_eq_sum_eval_div hp, hG.diagMax_eq_sum_eval_div hp] at h

end PowerInertiaBound

/-! ### 6. Concrete `[Nontrivial]` Witnesses and Sharpness Checks -/

section Witnesses

/-- Every cycle graph `cycleGraph m` is $k$-partially walk-regular for every $k \in \mathbb{N}$. -/
theorem isPartiallyWalkRegular_cycleGraph (m k : ℕ) :
    (cycleGraph m).IsPartiallyWalkRegular k := by
  refine isPartiallyWalkRegular_of_forall_exists_iso (cycleGraph m) (fun u v ↦ ?_) k
  match m with
  | 0 => exact u.elim0
  | 1 => exact ⟨Iso.refl, Subsingleton.elim u v⟩
  | n + 2 =>
    refine ⟨⟨{
      toFun := fun x ↦ x + (v - u)
      invFun := fun x ↦ x - (v - u)
      left_inv := fun x ↦ add_sub_cancel_right x _
      right_inv := fun x ↦ sub_add_cancel x _ }, ?_⟩, add_sub_cancel u v⟩
    intro x y
    simp only [Equiv.coe_fn_mk, cycleGraph_adj]
    have h1 : x + (v - u) - (y + (v - u)) = x - y := add_sub_add_right_eq_sub x y (v - u)
    have h2 : y + (v - u) - (x + (v - u)) = y - x := add_sub_add_right_eq_sub y x (v - u)
    rw [h1, h2]

private lemma graphPower_cycleGraph_four_two :
    (cycleGraph 4).graphPower 2 = ⊤ := by
  ext u v
  simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
  intro hne
  have hadj1 : (cycleGraph 4).Adj u (u + 1) := by
    rw [cycleGraph_adj]; right; exact add_sub_cancel_left u 1
  have hadj2 : (cycleGraph 4).Adj (u + 1) (u + 2) := by
    rw [cycleGraph_adj]; right; rw [show u + 2 = u + 1 + 1 by abel]; exact add_sub_cancel_left _ 1
  have htri : (cycleGraph 4).edist u (u + 1) ≤ 1 := (edist_le hadj1.toWalk).trans (by simp)
  have htri2 : (cycleGraph 4).edist (u + 1) (u + 2) ≤ 1 := (edist_le hadj2.toWalk).trans (by simp)
  have hcases : (cycleGraph 4).Adj u v ∨ v = u + 2 := by
    revert hne; fin_cases u <;> fin_cases v <;> decide
  rcases hcases with hadj | rfl
  · exact (edist_le hadj.toWalk).trans (by simp)
  · refine ((cycleGraph 4).edist_triangle (v := u + 1)).trans ?_
    calc (cycleGraph 4).edist u (u + 1) + (cycleGraph 4).edist (u + 1) (u + 2)
        ≤ (1 : ℕ∞) + 1 := add_le_add htri htri2
      _ = (2 : ℕ) := rfl

/-- Exact $1$-distance chromatic number of $C_4$: $\chi_1(C_4) = 2$. -/
theorem distChromaticNum_cycleGraph_four_one :
    (cycleGraph 4).distChromaticNum 1 = 2 := by
  rw [distChromaticNum_one]
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_two, chromaticNumber_le_iff_colorable]
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · exact two_le_chromaticNumber_of_adj (by decide : (cycleGraph 4).Adj 0 1)

/-- Exact $2$-independence number of $C_4$: $\alpha_2(C_4) = 1$. -/
theorem distIndepNum_cycleGraph_four_two :
    (cycleGraph 4).distIndepNum 2 = 1 := by
  rw [distIndepNum_def, graphPower_cycleGraph_four_two, ← distIndepNum_one, distIndepNum_top le_rfl]

/-- Exact $2$-distance chromatic number of $C_4$: $\chi_2(C_4) = 4$. -/
theorem distChromaticNum_cycleGraph_four_two :
    (cycleGraph 4).distChromaticNum 2 = 4 := by
  rw [distChromaticNum_def, graphPower_cycleGraph_four_two, chromaticNumber_top, Fintype.card_fin]
  norm_num

/-- Characteristic polynomial of `cycleGraph 4` over $\mathbb{R}$: $X^4 - 4X^2$. -/
theorem charpoly_adjMatrix_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ).charpoly = Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 := by
  rw [Matrix.charpoly]
  let M : Matrix (Fin 4) (Fin 4) ℝ[X] := ((cycleGraph 4).adjMatrix ℝ).charmatrix
  change M.det = Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2
  have hadj_nat : ∀ i j : Fin 4,
      (cycleGraph 4).Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hM : ∀ i j : Fin 4, M i j =
      if i.val = j.val then Polynomial.X
      else if (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val then -1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [M, Matrix.charmatrix_apply_eq]
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp only [M, Matrix.charmatrix_apply_ne _ _ _ hij, adjMatrix_apply, hadj_nat, hval,
        ↓reduceIte]
      split_ifs <;> simp
  have hs0 : ∀ a : Fin 3, (0 : Fin 4).succAbove a = a.succ := fun _ ↦ rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h02 : M 0 2 = 0 := by rw [hM]; norm_num
  rw [h02, mul_zero, zero_mul, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, h10, h11, h12, h30, h31, h32,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hM]
  have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hsucc2]
  norm_num
  ring

/-- Sharpness of the Abiad–Coutinho–Fiol inertia-type bound on $C_4$ at $k = 2$ with
$p(X) = X^2 + 2X$: the bound gives $\alpha_2(C_4) \le 1$ and $\chi_2(C_4) \ge 4 / 1 = 4$. -/
theorem inertia_poly_cycleGraph_four_two_eq_one :
    min #{i : Fin (Fintype.card (Fin 4)) |
          (cycleGraph 4).diagMin (Polynomial.X ^ 2 + 2 * Polynomial.X) ≤
            (Polynomial.X ^ 2 + 2 * Polynomial.X).eval ((cycleGraph 4).adjEigenvalues i)}
        #{i : Fin (Fintype.card (Fin 4)) |
          (Polynomial.X ^ 2 + 2 * Polynomial.X).eval ((cycleGraph 4).adjEigenvalues i) ≤
            (cycleGraph 4).diagMax (Polynomial.X ^ 2 + 2 * Polynomial.X)} = 1 := by
  let p : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X
  have hp_deg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · simp
  have hdiag : (cycleGraph 4).diagMin p = 2 := by
    rw [(isPartiallyWalkRegular_cycleGraph 4 2).diagMin_eq_apply hp_deg 0]
    have h2X : (2 : ℝ[X]) * Polynomial.X = Polynomial.C 2 * Polynomial.X := by
      rw [Polynomial.C_ofNat]
    have hp_eval : (Polynomial.aeval ((cycleGraph 4).adjMatrix ℝ) p) 0 0 =
        (((cycleGraph 4).adjMatrix ℝ) ^ 2) 0 0 + 2 * ((cycleGraph 4).adjMatrix ℝ) 0 0 := by
      have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X := by simp only [p, h2X]
      rw [hp_eq, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [hp_eval, adjMatrix_sq_apply_self, adjMatrix_apply_self, mul_zero, add_zero,
      cycleGraph_degree_three_le]
    norm_num
  have hroots : Multiset.map (cycleGraph 4).adjEigenvalues Finset.univ.val =
      ({2, 0, 0, -2} : Multiset ℝ) := by
    have hfac : ((cycleGraph 4).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C 2) * Polynomial.X * Polynomial.X *
          (Polynomial.X - Polynomial.C (-2)) := by
      rw [charpoly_adjMatrix_cycleGraph_four]
      simp only [Polynomial.C_neg, Polynomial.C_ofNat]
      ring
    rw [← roots_charpoly_adjMatrix_real, hfac,
      Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero)
          Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero)
        Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero)]
    simp only [Polynomial.roots_X_sub_C, Polynomial.roots_X]
    abel
  have hcard_ge :
      #{i : Fin (Fintype.card (Fin 4)) |
          (cycleGraph 4).diagMin p ≤ p.eval ((cycleGraph 4).adjEigenvalues i)} = 1 := by
    rw [hdiag]
    have hfilt :
        #{i : Fin (Fintype.card (Fin 4)) | 2 ≤ p.eval ((cycleGraph 4).adjEigenvalues i)} =
          (Multiset.filter (fun x : ℝ ↦ 2 ≤ p.eval x)
            (Multiset.map (cycleGraph 4).adjEigenvalues Finset.univ.val)).card := by
      rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hfilt, hroots]
    have hp_val : ∀ x : ℝ, p.eval x = x ^ 2 + 2 * x := fun x ↦ by simp [p]
    simp [hp_val]
    norm_num
  have hge_one : 1 ≤ min
      #{i : Fin (Fintype.card (Fin 4)) |
        (cycleGraph 4).diagMin p ≤ p.eval ((cycleGraph 4).adjEigenvalues i)}
      #{i : Fin (Fintype.card (Fin 4)) |
        p.eval ((cycleGraph 4).adjEigenvalues i) ≤ (cycleGraph 4).diagMax p} := by
    have hbound := (cycleGraph 4).distIndepNum_le_inertia_poly hp_deg
    rwa [distIndepNum_cycleGraph_four_two] at hbound
  have hle_one : min
      #{i : Fin (Fintype.card (Fin 4)) |
        (cycleGraph 4).diagMin p ≤ p.eval ((cycleGraph 4).adjEigenvalues i)}
      #{i : Fin (Fintype.card (Fin 4)) |
        p.eval ((cycleGraph 4).adjEigenvalues i) ≤ (cycleGraph 4).diagMax p} ≤ 1 :=
    (min_le_left _ _).trans_eq hcard_ge
  exact le_antisymm hle_one hge_one

/-- Exact $1$-distance chromatic number of $P_4$: $\chi_1(P_4) = 2$. -/
theorem distChromaticNum_pathGraph_four_one :
    (pathGraph 4).distChromaticNum 1 = 2 := by
  rw [distChromaticNum_one]
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_two, chromaticNumber_le_iff_colorable]
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  · exact two_le_chromaticNumber_of_adj (by decide : (pathGraph 4).Adj 0 1)

/-- Exact $2$-distance chromatic number of $P_4$: $\chi_2(P_4) = 3$. -/
theorem distChromaticNum_pathGraph_four_two :
    (pathGraph 4).distChromaticNum 2 = 3 := by
  rw [distChromaticNum_def]
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_three, chromaticNumber_le_iff_colorable]
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    rw [graphPower_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all [edist_pathGraph] <;> norm_num at *
  · rw [← Nat.cast_three]
    refine le_chromaticNumber_of_pairwise_adj (by simp) (Fin.castLE (by decide) : Fin 3 → Fin 4)
      fun i j hij ↦ ?_
    dsimp only
    rw [graphPower_adj]
    fin_cases i <;> fin_cases j <;> simp_all [edist_pathGraph]

/-- Exact $3$-distance chromatic number of $P_4$: $\chi_3(P_4) = 4$. -/
theorem distChromaticNum_pathGraph_four_three :
    (pathGraph 4).distChromaticNum 3 = 4 := by
  have htop : (pathGraph 4).graphPower 3 = ⊤ := by
    ext u v
    simp only [graphPower_adj, edist_pathGraph, top_adj, and_iff_left_iff_imp]
    intro _
    exact_mod_cast (show (v : ℕ) - u + (u - v) ≤ 3 by omega)
  rw [distChromaticNum_def, htop, chromaticNumber_top, Fintype.card_fin]
  norm_num

/-- Minimum diagonal entry of $A(P_4)^2$: $w(X^2) = 1$. -/
theorem diagMin_pathGraph_four_X_sq :
    (pathGraph 4).diagMin (Polynomial.X ^ 2) = 1 := by
  have hentry : ∀ v : Fin 4,
      (Polynomial.aeval ((pathGraph 4).adjMatrix ℝ) (Polynomial.X ^ 2 : ℝ[X])) v v =
        ((pathGraph 4).degree v : ℝ) := fun v ↦ by
    simp only [map_pow, Polynomial.aeval_X, adjMatrix_sq_apply_self]
  refine le_antisymm ?_ ?_
  · have h0 := (pathGraph 4).diagMin_le (Polynomial.X ^ 2) 0
    rw [hentry 0] at h0
    have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
    simpa [hdeg0] using h0
  · rw [le_diagMin_iff]
    intro v
    rw [hentry v]
    have hdeg : 1 ≤ (pathGraph 4).degree v := by fin_cases v <;> decide
    exact_mod_cast hdeg

/-- Maximum diagonal entry of $A(P_4)^2$: $W(X^2) = 2$. -/
theorem diagMax_pathGraph_four_X_sq :
    (pathGraph 4).diagMax (Polynomial.X ^ 2) = 2 := by
  have hentry : ∀ v : Fin 4,
      (Polynomial.aeval ((pathGraph 4).adjMatrix ℝ) (Polynomial.X ^ 2 : ℝ[X])) v v =
        ((pathGraph 4).degree v : ℝ) := fun v ↦ by
    simp only [map_pow, Polynomial.aeval_X, adjMatrix_sq_apply_self]
  refine le_antisymm ?_ ?_
  · rw [diagMax_le_iff]
    intro v
    rw [hentry v]
    have hdeg : (pathGraph 4).degree v ≤ 2 := by fin_cases v <;> decide
    exact_mod_cast hdeg
  · have h1 := (pathGraph 4).le_diagMax (Polynomial.X ^ 2) 1
    rw [hentry 1] at h1
    have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
    simpa [hdeg1] using h1

/-- $P_4$ is not $2$-partially walk-regular since degrees at vertices $0$ and $1$ differ. -/
theorem not_isPartiallyWalkRegular_pathGraph_four_two :
    ¬ (pathGraph 4).IsPartiallyWalkRegular 2 := by
  intro h
  have h01 := h 2 le_rfl 0 1
  rw [adjMatrix_sq_apply_self, adjMatrix_sq_apply_self] at h01
  have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
  rw [hdeg0, hdeg1] at h01
  norm_num at h01

/-- Sharpness of the non-regular Abiad–Coutinho–Fiol inertia-type bound on $P_4$ at $k = 2$ with
$p(X) = X^2$: the bound equals $2 = \alpha_2(P_4)$. -/
theorem inertia_poly_pathGraph_four_X_sq_eq_two :
    min #{i : Fin (Fintype.card (Fin 4)) |
          (pathGraph 4).diagMin (Polynomial.X ^ 2) ≤
            (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i)}
        #{i : Fin (Fintype.card (Fin 4)) |
          (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i) ≤
            (pathGraph 4).diagMax (Polynomial.X ^ 2)} = 2 := by
  rw [diagMin_pathGraph_four_X_sq]
  have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hlt1 : 1 < 2 * Real.cos (Real.pi / 5) := by
    have hstrict := Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 5 < Real.pi / 3)
    linarith [hcos_pi3]
  have hlt2_hi : 2 * Real.cos (2 * Real.pi / 5) < 1 := by
    have hstrict := Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 3 < 2 * Real.pi / 5)
    linarith [hcos_pi3]
  have hlt2_lo : 0 < 2 * Real.cos (2 * Real.pi / 5) := by
    have hpos := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have heig : ∀ i : Fin 4,
      (pathGraph 4).adjEigenvalues (Fin.cast (Fintype.card_fin 4).symm i) =
        2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / 5) := fun i ↦ by
    rw [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 4 i, pathAdjEigenvalue_apply]
    norm_num
  have h0 : 1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues 0) := by
    rw [show (0 : Fin (Fintype.card (Fin 4))) = Fin.cast (Fintype.card_fin 4).symm 0 from rfl,
      heig 0, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul]
    nlinarith
  have h1 : ¬ 1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues 1) := by
    rw [show (1 : Fin (Fintype.card (Fin 4))) = Fin.cast (Fintype.card_fin 4).symm 1 from rfl,
      heig 1, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two]
    nlinarith
  have h2 : ¬ 1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues 2) := by
    rw [show (2 : Fin (Fintype.card (Fin 4))) = Fin.cast (Fintype.card_fin 4).symm 2 from rfl,
      heig 2, Polynomial.eval_pow, Polynomial.eval_X]
    have hpi : (((2 : Fin 4).val : ℝ) + 1) * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 := by
      norm_num; ring
    rw [hpi, Real.cos_pi_sub]
    nlinarith
  have h3 : 1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues 3) := by
    rw [show (3 : Fin (Fintype.card (Fin 4))) = Fin.cast (Fintype.card_fin 4).symm 3 from rfl,
      heig 3, Polynomial.eval_pow, Polynomial.eval_X]
    have hpi : (((3 : Fin 4).val : ℝ) + 1) * Real.pi / 5 = Real.pi - Real.pi / 5 := by
      norm_num; ring
    rw [hpi, Real.cos_pi_sub]
    nlinarith
  have hfilt :
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦
        1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i)) =
        {(0 : Fin (Fintype.card (Fin 4))), 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hfin : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp [Fin.ext_iff]
    constructor
    · intro hi
      rcases hfin with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h1 hi).elim
      · exact (h2 hi).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact h0
      · exact h3
  have hcard_ge :
      #{i : Fin (Fintype.card (Fin 4)) |
          1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i)} = 2 := by
    rw [hfilt, Finset.card_pair (by decide)]
  have hge_two : 2 ≤ min
      #{i : Fin (Fintype.card (Fin 4)) |
        1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i)}
      #{i : Fin (Fintype.card (Fin 4)) |
        (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i) ≤
          (pathGraph 4).diagMax (Polynomial.X ^ 2)} := by
    have hbound := (pathGraph 4).distIndepNum_le_inertia_poly
      (k := 2) (p := Polynomial.X ^ 2) (by simp)
    rwa [distIndepNum_pathGraph_four_two, diagMin_pathGraph_four_X_sq] at hbound
  have hle_two : min
      #{i : Fin (Fintype.card (Fin 4)) |
        1 ≤ (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i)}
      #{i : Fin (Fintype.card (Fin 4)) |
        (Polynomial.X ^ 2).eval ((pathGraph 4).adjEigenvalues i) ≤
          (pathGraph 4).diagMax (Polynomial.X ^ 2)} ≤ 2 :=
    (min_le_left _ _).trans_eq hcard_ge
  exact le_antisymm hle_two hge_two

/-- Every complete graph `completeGraph V` on a finite vertex type is $k$-partially walk-regular
for every $k \in \mathbb{N}$. -/
theorem isPartiallyWalkRegular_completeGraph (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (completeGraph V).IsPartiallyWalkRegular k := by
  refine isPartiallyWalkRegular_of_forall_exists_iso (completeGraph V) (fun u v ↦ ?_) k
  refine ⟨⟨Equiv.swap u v, fun {_ _} ↦ ?_⟩, Equiv.swap_apply_left u v⟩
  simp

/-- At every vertex of $K_3$, there is a unique local triangle (`trianglesAt`). -/
theorem card_trianglesAt_completeGraph_fin_three (v : Fin 3) :
    ((completeGraph (Fin 3)).trianglesAt v).card = 1 := by
  fin_cases v <;> decide

/-- At every vertex of $K_3$, the cube of the adjacency matrix has diagonal entry $2$. -/
theorem adjMatrix_cube_apply_self_completeGraph_fin_three (v : Fin 3) :
    (((completeGraph (Fin 3)).adjMatrix ℝ) ^ 3) v v = 2 := by
  rw [adjMatrix_cube_apply_self, card_trianglesAt_completeGraph_fin_three]
  norm_num

/-- Exact $1$-distance chromatic number of $K_3$: $\chi_1(K_3) = 3$. -/
theorem distChromaticNum_completeGraph_fin_three_one :
    (completeGraph (Fin 3)).distChromaticNum 1 = 3 := by
  rw [distChromaticNum_one, chromaticNumber_top, Fintype.card_fin]
  norm_num

/-- Separation witness (positive side): $P_3$ is $1$-partially walk-regular. -/
theorem isPartiallyWalkRegular_pathGraph_three_one :
    (pathGraph 3).IsPartiallyWalkRegular 1 :=
  isPartiallyWalkRegular_one (pathGraph 3)

/-- Separation witness (negative side): $P_3$ is not $2$-partially walk-regular (unlike $C_4$). -/
theorem not_isPartiallyWalkRegular_pathGraph_three_two :
    ¬ (pathGraph 3).IsPartiallyWalkRegular 2 := by
  intro h
  have h01 := h 2 le_rfl 0 1
  rw [adjMatrix_sq_apply_self, adjMatrix_sq_apply_self] at h01
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  rw [hdeg0, hdeg1] at h01
  norm_num at h01

/-- At every vertex of $P_3$, there are $0$ local triangles (`trianglesAt`). -/
theorem card_trianglesAt_pathGraph_three (v : Fin 3) :
    ((pathGraph 3).trianglesAt v).card = 0 := by
  fin_cases v <;> decide

/-- At every vertex of $P_3$, the cube of the adjacency matrix has diagonal entry $0$. -/
theorem adjMatrix_cube_apply_self_pathGraph_three (v : Fin 3) :
    (((pathGraph 3).adjMatrix ℝ) ^ 3) v v = 0 := by
  rw [adjMatrix_cube_apply_self, card_trianglesAt_pathGraph_three]
  norm_num

end Witnesses

end SimpleGraph
