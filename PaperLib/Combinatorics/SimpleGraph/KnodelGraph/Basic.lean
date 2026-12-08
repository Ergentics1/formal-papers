module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.FinCases

/-!
# Knödel Graphs: Structure, Regularity, Bipartiteness, and Domination Conjectures

Foundational theory of Knödel graphs $W_{k, n}$ (`SimpleGraph.generalKnodelGraph`) and
$W_n = W_{\lfloor \log_2 n \rfloor, n}$ (`SimpleGraph.knodelGraph`) on `Fin n`, including modular
adjacency characterizations, bipartiteness by vertex parity for even `n`, $k$-regularity and
maximum/minimum degree formulas, the Berge domination lower bound, exact domination numbers for
small even orders ($n \in \{6, 8, 12\}$), and the three open domination conjectures of
Racicot and Rosso (2022).

## Main declarations

- **Definitions and adjacency API**: `SimpleGraph.generalKnodelGraph`,
  `SimpleGraph.generalKnodelGraph_def`, `SimpleGraph.knodelGraph`, `SimpleGraph.knodelGraph_def`,
  `SimpleGraph.generalKnodelGraph_adj`, `SimpleGraph.knodelGraph_adj`,
  `SimpleGraph.instDecidableRelGeneralKnodelGraphAdj`,
  `SimpleGraph.instDecidableRelKnodelGraphAdj`, `SimpleGraph.generalKnodelGraph_mono`,
  `SimpleGraph.generalKnodelGraph_le_knodelGraph`,
  `SimpleGraph.generalKnodelGraph_adj_iff_of_even`, `SimpleGraph.knodelGraph_adj_iff_of_even`,
  `SimpleGraph.generalKnodelGraph_zero_left`, `SimpleGraph.knodelGraph_zero_right`,
  `SimpleGraph.knodelGraph_two_eq_top`.
- **Parity bipartiteness and part cardinalities**: `SimpleGraph.knodelEvenVertices`,
  `SimpleGraph.knodelOddVertices`, `SimpleGraph.knodelEvenVertices_def`,
  `SimpleGraph.knodelOddVertices_def`, `SimpleGraph.mem_knodelEvenVertices`,
  `SimpleGraph.mem_knodelOddVertices`, `SimpleGraph.disjoint_knodelEvenVertices_knodelOddVertices`,
  `SimpleGraph.knodelEvenVertices_union_knodelOddVertices`,
  `SimpleGraph.isBipartiteWith_generalKnodelGraph_parity`,
  `SimpleGraph.isBipartiteWith_knodelGraph_parity`, `SimpleGraph.isBipartite_generalKnodelGraph`,
  `SimpleGraph.isBipartite_knodelGraph`, `SimpleGraph.knodelEvenFinEquiv`,
  `SimpleGraph.knodelOddFinEquiv`, `SimpleGraph.card_filter_even_fin_eq`,
  `SimpleGraph.card_filter_odd_fin_eq`.
- **Regularity, degrees, and edge count**: `SimpleGraph.knodelNeighborVertex`,
  `SimpleGraph.knodelNeighborVertex_adj`, `SimpleGraph.knodelNeighborVertex_injOn`,
  `SimpleGraph.generalKnodelGraph_neighborFinset_eq_image`,
  `SimpleGraph.isRegularOfDegree_generalKnodelGraph_of_le`,
  `SimpleGraph.isRegularOfDegree_knodelGraph`, `SimpleGraph.maxDegree_knodelGraph`,
  `SimpleGraph.minDegree_knodelGraph`, `SimpleGraph.card_edgeFinset_knodelGraph`.
- **Domination bounds and concrete benchmarks**:
  `SimpleGraph.card_le_dominationNumber_mul_maxDegree_add_one`,
  `SimpleGraph.card_le_dominationNumber_mul_add_one_of_isRegularOfDegree`,
  `SimpleGraph.ceil_div_log_le_dominationNumber_knodelGraph`,
  `SimpleGraph.knodelGraph_six_dominationNumber`,
  `SimpleGraph.knodelGraph_eight_dominationNumber`,
  `SimpleGraph.knodelGraph_twelve_dominationNumber`.
- **Canonical open domination conjectures (Racicot–Rosso 2022)**:
  `SimpleGraph.KnodelModPrimeDominationConjecture`,
  `SimpleGraph.knodelModPrimeDominationConjecture_def`,
  `SimpleGraph.KnodelModPrimePowDominationConjecture`,
  `SimpleGraph.knodelModPrimePowDominationConjecture_def`,
  `SimpleGraph.KnodelAsymptoticDominationConjecture`,
  `SimpleGraph.knodelAsymptoticDominationConjecture_def`,
  and active benchmark witnesses (`SimpleGraph.isPrimitiveRoot_two_zmod_three`,
  `SimpleGraph.isPrimitiveRoot_two_zmod_nine`,
  `SimpleGraph.knodelModPrimeDominationConjecture_witness_six`,
  `SimpleGraph.knodelModPrimeDominationConjecture_witness_eight`,
  `SimpleGraph.knodelModPrimeDominationConjecture_witness_twelve`,
  `SimpleGraph.knodelAsymptoticDominationConjecture_lower_bound`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition and Basic Adjacency API -/

section Core

/-- The generalized Knödel graph $W_{k, n}$ on `Fin n`: distinct vertices `x` and `y` are
adjacent iff $(x + y) \bmod n = (2^t - 1) \bmod n$ for some integer $1 \le t \le k$. -/
def generalKnodelGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ t ∈ Finset.Icc 1 k, (x.val + y.val) % n = (2 ^ t - 1) % n
  symm := ⟨fun _ _ ⟨hne, t, ht, hmod⟩ ↦ ⟨hne.symm, t, ht, by rw [add_comm]; exact hmod⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.generalKnodelGraph`. -/
lemma generalKnodelGraph_def (k n : ℕ) :
    generalKnodelGraph k n =
      { Adj := fun x y ↦
          x ≠ y ∧ ∃ t ∈ Finset.Icc 1 k, (x.val + y.val) % n = (2 ^ t - 1) % n
        symm := ⟨fun _ _ ⟨hne, t, ht, hmod⟩ ↦ ⟨hne.symm, t, ht, by rw [add_comm]; exact hmod⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- The Knödel graph $W_n = W_{\lfloor \log_2 n \rfloor, n}$ on `Fin n`. -/
def knodelGraph (n : ℕ) : SimpleGraph (Fin n) :=
  generalKnodelGraph (Nat.log 2 n) n

/-- Definitional unfolding of `SimpleGraph.knodelGraph`. -/
lemma knodelGraph_def (n : ℕ) :
    knodelGraph n = generalKnodelGraph (Nat.log 2 n) n :=
  rfl

@[simp, grind =]
lemma generalKnodelGraph_adj (k n : ℕ) (x y : Fin n) :
    (generalKnodelGraph k n).Adj x y ↔
      x ≠ y ∧ ∃ t ∈ Finset.Icc 1 k, (x.val + y.val) % n = (2 ^ t - 1) % n :=
  Iff.rfl

@[simp, grind =]
lemma knodelGraph_adj (n : ℕ) (x y : Fin n) :
    (knodelGraph n).Adj x y ↔
      x ≠ y ∧ ∃ t ∈ Finset.Icc 1 (Nat.log 2 n), (x.val + y.val) % n = (2 ^ t - 1) % n :=
  Iff.rfl

/-- Adjacency in `SimpleGraph.generalKnodelGraph k n` is decidable. -/
instance instDecidableRelGeneralKnodelGraphAdj (k n : ℕ) :
    DecidableRel (generalKnodelGraph k n).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ∃ t ∈ Finset.Icc 1 k, (x.val + y.val) % n = (2 ^ t - 1) % n))

/-- Adjacency in `SimpleGraph.knodelGraph n` is decidable. -/
instance instDecidableRelKnodelGraphAdj (n : ℕ) :
    DecidableRel (knodelGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((generalKnodelGraph (Nat.log 2 n) n).Adj x y))

/-- Increasing the exponent bound `k` yields a supergraph of `generalKnodelGraph k n`. -/
lemma generalKnodelGraph_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) :
    generalKnodelGraph k₁ n ≤ generalKnodelGraph k₂ n := by
  intro x y ⟨hne, t, ht, hmod⟩
  exact ⟨hne, t, Finset.Icc_subset_Icc_right hk ht, hmod⟩

/-- For `k ≤ Nat.log 2 n`, `generalKnodelGraph k n` is a subgraph of `knodelGraph n`. -/
lemma generalKnodelGraph_le_knodelGraph {k n : ℕ} (hk : k ≤ Nat.log 2 n) :
    generalKnodelGraph k n ≤ knodelGraph n :=
  generalKnodelGraph_mono hk

private lemma two_pow_sub_one_mod_two {t : ℕ} (ht : 1 ≤ t) : (2 ^ t - 1) % 2 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.pow_add, Nat.pow_one]
  omega

private lemma ne_of_add_mod_eq_two_pow_sub_one {n t : ℕ} (hn : Even n) (ht : 1 ≤ t)
    {x y : Fin n} (hmod : (x.val + y.val) % n = (2 ^ t - 1) % n) : x ≠ y := by
  rintro rfl
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp hn
  have hmod2 : (x.val + x.val) % 2 = (2 ^ t - 1) % 2 := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hmod, Nat.mod_mod_of_dvd _ hdvd]
  have hodd : (2 ^ t - 1) % 2 = 1 := two_pow_sub_one_mod_two ht
  omega

/-- When `n` is even, the congruence `(x + y) % n = (2 ^ t - 1) % n` (`1 ≤ t`) automatically
forces `x ≠ y` because `2 * x` is even whereas `2 ^ t - 1` is odd. -/
theorem generalKnodelGraph_adj_iff_of_even {k n : ℕ} (hn : Even n) (x y : Fin n) :
    (generalKnodelGraph k n).Adj x y ↔
      ∃ t ∈ Finset.Icc 1 k, (x.val + y.val) % n = (2 ^ t - 1) % n := by
  rw [generalKnodelGraph_adj]
  refine ⟨fun h ↦ h.2, fun ⟨t, ht, hmod⟩ ↦ ⟨?_, t, ht, hmod⟩⟩
  exact ne_of_add_mod_eq_two_pow_sub_one hn (Finset.mem_Icc.mp ht).1 hmod

/-- When `n` is even, adjacency in `knodelGraph n` reduces purely to the modular sum condition. -/
theorem knodelGraph_adj_iff_of_even {n : ℕ} (hn : Even n) (x y : Fin n) :
    (knodelGraph n).Adj x y ↔
      ∃ t ∈ Finset.Icc 1 (Nat.log 2 n), (x.val + y.val) % n = (2 ^ t - 1) % n :=
  generalKnodelGraph_adj_iff_of_even hn x y

@[simp]
lemma generalKnodelGraph_zero_left (n : ℕ) : generalKnodelGraph 0 n = ⊥ := by
  ext x y
  simp

@[simp]
lemma knodelGraph_zero_right : knodelGraph 0 = ⊥ := by
  ext x
  exact x.elim0

/-- $W_2$ is isomorphic (and equal) to $K_2$ on `Fin 2`. -/
lemma knodelGraph_two_eq_top : knodelGraph 2 = ⊤ := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

end Core

/-! ### 2. Bipartiteness by Vertex Parity -/

section Bipartite

/-- The set of even-indexed vertices in `Fin n`. -/
def knodelEvenVertices (n : ℕ) : Set (Fin n) := {x | Even x.val}

/-- The set of odd-indexed vertices in `Fin n`. -/
def knodelOddVertices (n : ℕ) : Set (Fin n) := {x | Odd x.val}

lemma knodelEvenVertices_def (n : ℕ) : knodelEvenVertices n = {x | Even x.val} := rfl

lemma knodelOddVertices_def (n : ℕ) : knodelOddVertices n = {x | Odd x.val} := rfl

@[simp, grind =]
lemma mem_knodelEvenVertices {n : ℕ} (x : Fin n) : x ∈ knodelEvenVertices n ↔ Even x.val :=
  Iff.rfl

@[simp, grind =]
lemma mem_knodelOddVertices {n : ℕ} (x : Fin n) : x ∈ knodelOddVertices n ↔ Odd x.val :=
  Iff.rfl

/-- Even and odd vertex classes in `Fin n` are disjoint. -/
theorem disjoint_knodelEvenVertices_knodelOddVertices (n : ℕ) :
    Disjoint (knodelEvenVertices n) (knodelOddVertices n) :=
  Set.disjoint_left.mpr fun _ he ho ↦ (Nat.not_even_iff_odd.mpr ho) he

/-- Even and odd vertex classes cover all of `Fin n`. -/
theorem knodelEvenVertices_union_knodelOddVertices (n : ℕ) :
    knodelEvenVertices n ∪ knodelOddVertices n = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Nat.even_or_odd x.val

/-- For even `n`, `generalKnodelGraph k n` is bipartite with respect to vertex parity. -/
theorem isBipartiteWith_generalKnodelGraph_parity {k n : ℕ} (hn : Even n) :
    (generalKnodelGraph k n).IsBipartiteWith (knodelEvenVertices n) (knodelOddVertices n) := by
  refine ⟨disjoint_knodelEvenVertices_knodelOddVertices n, fun x y hadj ↦ ?_⟩
  obtain ⟨t, ht, hmod⟩ := (generalKnodelGraph_adj_iff_of_even hn x y).mp hadj
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp hn
  have hmod2 : (x.val + y.val) % 2 = (2 ^ t - 1) % 2 := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hmod, Nat.mod_mod_of_dvd _ hdvd]
  have hodd : (2 ^ t - 1) % 2 = 1 := two_pow_sub_one_mod_two (Finset.mem_Icc.mp ht).1
  rcases Nat.even_or_odd x.val with hx | hx <;> rcases Nat.even_or_odd y.val with hy | hy
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    omega
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    omega

/-- For even `n`, `knodelGraph n` is bipartite with respect to vertex parity. -/
theorem isBipartiteWith_knodelGraph_parity {n : ℕ} (hn : Even n) :
    (knodelGraph n).IsBipartiteWith (knodelEvenVertices n) (knodelOddVertices n) :=
  isBipartiteWith_generalKnodelGraph_parity hn

/-- For even `n`, `generalKnodelGraph k n` is bipartite. -/
theorem isBipartite_generalKnodelGraph {k n : ℕ} (hn : Even n) :
    (generalKnodelGraph k n).IsBipartite :=
  (isBipartiteWith_generalKnodelGraph_parity hn).isBipartite

/-- For even `n`, `knodelGraph n` is bipartite. -/
theorem isBipartite_knodelGraph {n : ℕ} (hn : Even n) :
    (knodelGraph n).IsBipartite :=
  (isBipartiteWith_knodelGraph_parity hn).isBipartite

/-- Explicit equivalence between even vertices of `Fin n` and `Fin (n / 2)` when `n` is even. -/
def knodelEvenFinEquiv {n : ℕ} (hn : Even n) : {x : Fin n // Even x.val} ≃ Fin (n / 2) where
  toFun x := ⟨x.1.val / 2, by
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have := x.1.isLt
    omega⟩
  invFun i := ⟨⟨2 * i.val, by
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have := i.isLt
    omega⟩, even_two_mul i.val⟩
  left_inv x := Subtype.ext (Fin.ext (by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp x.2
    dsimp
    omega))
  right_inv i := Fin.ext (by dsimp; omega)

/-- Explicit equivalence between odd vertices of `Fin n` and `Fin (n / 2)` when `n` is even. -/
def knodelOddFinEquiv {n : ℕ} (hn : Even n) : {x : Fin n // Odd x.val} ≃ Fin (n / 2) where
  toFun x := ⟨x.1.val / 2, by
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have := x.1.isLt
    omega⟩
  invFun i := ⟨⟨2 * i.val + 1, by
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have := i.isLt
    omega⟩, ⟨i.val, rfl⟩⟩
  left_inv x := Subtype.ext (Fin.ext (by
    obtain ⟨k, hk⟩ := x.2
    dsimp
    omega))
  right_inv i := Fin.ext (by dsimp; omega)

/-- When `n` is even, exactly `n / 2` vertices of `Fin n` have even index. -/
theorem card_filter_even_fin_eq {n : ℕ} (hn : Even n) :
    (Finset.univ.filter (fun x : Fin n ↦ Even x.val)).card = n / 2 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (knodelEvenFinEquiv hn), Fintype.card_fin]

/-- When `n` is even, exactly `n / 2` vertices of `Fin n` have odd index. -/
theorem card_filter_odd_fin_eq {n : ℕ} (hn : Even n) :
    (Finset.univ.filter (fun x : Fin n ↦ Odd x.val)).card = n / 2 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (knodelOddFinEquiv hn), Fintype.card_fin]

end Bipartite

/-! ### 3. Regularity, Maximum Degree, and Edge Count -/

section Regularity

/-- The neighbor of `x : Fin n` along dimension `t`, given by `(2 ^ t - 1 + n - x % n) % n`. -/
def knodelNeighborVertex (n : ℕ) (hn0 : 0 < n) (x : Fin n) (t : ℕ) : Fin n :=
  ⟨(2 ^ t - 1 + n - x.val % n) % n, Nat.mod_lt _ hn0⟩

private lemma add_knodelNeighborVertex_mod {n : ℕ} (hn0 : 0 < n) (x : Fin n) (t : ℕ) :
    (x.val + (knodelNeighborVertex n hn0 x t).val) % n = (2 ^ t - 1) % n := by
  have hx : x.val < n := x.isLt
  have hmodx : x.val % n = x.val := Nat.mod_eq_of_lt hx
  dsimp [knodelNeighborVertex]
  rw [hmodx, Nat.add_mod_mod]
  have hadd : x.val + (2 ^ t - 1 + n - x.val) = (2 ^ t - 1) + n := by omega
  rw [hadd, Nat.add_mod_right]

/-- For `t ∈ Finset.Icc 1 k`, `knodelNeighborVertex n hn0 x t` is adjacent to `x` in
`generalKnodelGraph k n` when `n` is even. -/
theorem knodelNeighborVertex_adj {k n : ℕ} (hn : Even n) (hn0 : 0 < n) (x : Fin n)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 k) :
    (generalKnodelGraph k n).Adj x (knodelNeighborVertex n hn0 x t) :=
  (generalKnodelGraph_adj_iff_of_even hn x _).mpr
    ⟨t, ht, add_knodelNeighborVertex_mod hn0 x t⟩

private lemma eq_of_mod_eq_of_sub_lt {a b n : ℕ} (hab : a ≤ b) (hsub : b - a < n)
    (hmod : a % n = b % n) : a = b := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hdiv : a / n = b / n := by
    rcases lt_trichotomy (a / n) (b / n) with hlt | heq | hgt
    · have hmul : n * (a / n) + n ≤ n * (b / n) := by
        simpa [Nat.mul_add_one] using Nat.mul_le_mul_left n hlt
      omega
    · exact heq
    · have hmul : n * (b / n) + n ≤ n * (a / n) := by
        simpa [Nat.mul_add_one] using Nat.mul_le_mul_left n hgt
      omega
  rw [← ha, ← hb, hdiv, hmod]

private lemma two_pow_sub_one_mod_injOn {k n : ℕ} (hn0 : 0 < n) (hk : k ≤ Nat.log 2 n) :
    Set.InjOn (fun t ↦ (2 ^ t - 1) % n) (Finset.Icc 1 k) := by
  intro t₁ ht₁ t₂ ht₂ hmod
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have h1 : 1 ≤ 2 ^ t₁ := Nat.one_le_two_pow
    have h2 : 2 ^ t₁ < 2 ^ t₂ := Nat.pow_lt_pow_right one_lt_two hlt
    have h3 : 2 ^ t₂ ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right Nat.zero_lt_two ((Finset.mem_Icc.mp ht₂).2.trans hk)
    have h4 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0.ne'
    have heq := eq_of_mod_eq_of_sub_lt (by omega : 2 ^ t₁ - 1 ≤ 2 ^ t₂ - 1) (by omega) hmod
    omega
  · rfl
  · have h1 : 1 ≤ 2 ^ t₂ := Nat.one_le_two_pow
    have h2 : 2 ^ t₂ < 2 ^ t₁ := Nat.pow_lt_pow_right one_lt_two hgt
    have h3 : 2 ^ t₁ ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right Nat.zero_lt_two ((Finset.mem_Icc.mp ht₁).2.trans hk)
    have h4 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0.ne'
    have heq := eq_of_mod_eq_of_sub_lt (by omega : 2 ^ t₂ - 1 ≤ 2 ^ t₁ - 1) (by omega) hmod.symm
    omega

/-- For `k ≤ Nat.log 2 n`, the neighbor map `t ↦ knodelNeighborVertex n hn0 x t` is injective on
`Finset.Icc 1 k`. -/
theorem knodelNeighborVertex_injOn {k n : ℕ} (hn0 : 0 < n) (hk : k ≤ Nat.log 2 n) (x : Fin n) :
    Set.InjOn (knodelNeighborVertex n hn0 x) (Finset.Icc 1 k) := by
  intro t₁ ht₁ t₂ ht₂ heq
  apply two_pow_sub_one_mod_injOn hn0 hk ht₁ ht₂
  dsimp only
  rw [← add_knodelNeighborVertex_mod hn0 x t₁, ← add_knodelNeighborVertex_mod hn0 x t₂, heq]

/-- For even `n`, the neighbor finset of `x` in `generalKnodelGraph k n` is the image of
`Finset.Icc 1 k` under `knodelNeighborVertex n hn0 x`. -/
theorem generalKnodelGraph_neighborFinset_eq_image {k n : ℕ} (hn : Even n) (hn0 : 0 < n)
    (x : Fin n) :
    (generalKnodelGraph k n).neighborFinset x =
      (Finset.Icc 1 k).image (knodelNeighborVertex n hn0 x) := by
  ext y
  rw [mem_neighborFinset, Finset.mem_image, generalKnodelGraph_adj_iff_of_even hn x y]
  refine ⟨fun ⟨t, ht, hmod⟩ ↦ ⟨t, ht, Fin.ext ?_⟩, ?_⟩
  · have hx : x.val < n := x.isLt
    have hy : y.val < n := y.isLt
    dsimp [knodelNeighborVertex]
    rw [Nat.mod_eq_of_lt hx]
    calc
      (2 ^ t - 1 + n - x.val) % n = ((2 ^ t - 1) + (n - x.val)) % n := by congr 1; omega
      _ = ((2 ^ t - 1) % n + (n - x.val)) % n := (Nat.mod_add_mod _ _ _).symm
      _ = ((x.val + y.val) % n + (n - x.val)) % n := by rw [hmod]
      _ = ((x.val + y.val) + (n - x.val)) % n := Nat.mod_add_mod _ _ _
      _ = (y.val + n) % n := by congr 1; omega
      _ = y.val % n := Nat.add_mod_right _ _
      _ = y.val := Nat.mod_eq_of_lt hy
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, add_knodelNeighborVertex_mod hn0 x t⟩

/-- For even `n` and `k ≤ Nat.log 2 n`, `generalKnodelGraph k n` is `k`-regular. -/
theorem isRegularOfDegree_generalKnodelGraph_of_le {k n : ℕ} (hn : Even n)
    (hk : k ≤ Nat.log 2 n) :
    (generalKnodelGraph k n).IsRegularOfDegree k := by
  intro x
  have hn0 : 0 < n := Nat.zero_lt_of_lt x.isLt
  rw [← card_neighborFinset_eq_degree, generalKnodelGraph_neighborFinset_eq_image hn hn0 x,
    Finset.card_image_of_injOn (knodelNeighborVertex_injOn hn0 hk x), Nat.card_Icc]
  omega

/-- For even `n`, `knodelGraph n` is `(Nat.log 2 n)`-regular. -/
theorem isRegularOfDegree_knodelGraph {n : ℕ} (hn : Even n) :
    (knodelGraph n).IsRegularOfDegree (Nat.log 2 n) :=
  isRegularOfDegree_generalKnodelGraph_of_le hn le_rfl

/-- For even `n ≥ 2`, the maximum degree of `knodelGraph n` equals `Nat.log 2 n`. -/
theorem maxDegree_knodelGraph {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (knodelGraph n).maxDegree = Nat.log 2 n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (isRegularOfDegree_knodelGraph hn).maxDegree_eq

/-- For even `n ≥ 2`, the minimum degree of `knodelGraph n` equals `Nat.log 2 n`. -/
theorem minDegree_knodelGraph {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (knodelGraph n).minDegree = Nat.log 2 n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (isRegularOfDegree_knodelGraph hn).minDegree_eq

/-- For even `n`, `knodelGraph n` has `(n / 2) * Nat.log 2 n` edges. -/
theorem card_edgeFinset_knodelGraph {n : ℕ} (hn : Even n) :
    (knodelGraph n).edgeFinset.card = (n / 2) * Nat.log 2 n := by
  have hsum := (knodelGraph n).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (knodelGraph n).degree v = Nat.log 2 n :=
    isRegularOfDegree_knodelGraph hn
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  rw [Nat.mul_div_right m Nat.zero_lt_two]
  have h2 : 2 * (m * Nat.log 2 (2 * m)) = 2 * (knodelGraph (2 * m)).edgeFinset.card := by
    simpa [Nat.mul_assoc] using hsum
  exact Nat.mul_left_cancel Nat.zero_lt_two h2.symm

end Regularity

/-! ### 4. Domination Bounds and Concrete Benchmarks -/

section DominationBenchmarks

/-- Berge's degree lower bound on domination number: `|V| ≤ γ(G) * (Δ(G) + 1)`. -/
theorem card_le_dominationNumber_mul_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ G.dominationNumber * (G.maxDegree + 1) := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have huniv : (Finset.univ : Finset V) = S.biUnion G.closedNeighborFinset := by
    rw [← (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS,
      G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (S.biUnion G.closedNeighborFinset).card := by rw [huniv]
    _ ≤ ∑ v ∈ S, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, (G.maxDegree + 1) := Finset.sum_le_sum fun v _ ↦ by
        rw [closedNeighborFinset_def]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
    _ = S.card * (G.maxDegree + 1) := Finset.sum_const_nat fun _ _ ↦ rfl
    _ = G.dominationNumber * (G.maxDegree + 1) := by rw [hcard]

/-- Berge's regularity lower bound on domination number: `|V| ≤ γ(G) * (r + 1)` when `G` is
`r`-regular. -/
theorem card_le_dominationNumber_mul_add_one_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    Fintype.card V ≤ G.dominationNumber * (r + 1) := by
  rcases isEmpty_or_nonempty V with hem | hne
  · simp [Fintype.card_eq_zero]
  · simpa [hreg.maxDegree_eq] using G.card_le_dominationNumber_mul_maxDegree_add_one

/-- For every even `n`, the domination number of `knodelGraph n` satisfies the ceiling-division
Berge lower bound `⌈n / (⌊log₂ n⌋ + 1)⌉ ≤ γ(W_n)`. -/
theorem ceil_div_log_le_dominationNumber_knodelGraph {n : ℕ} (hn : Even n) :
    (n + Nat.log 2 n) / (Nat.log 2 n + 1) ≤ (knodelGraph n).dominationNumber := by
  have hreg : (knodelGraph n).IsRegularOfDegree (Nat.log 2 n) :=
    isRegularOfDegree_knodelGraph hn
  have hberge := card_le_dominationNumber_mul_add_one_of_isRegularOfDegree hreg
  rw [Fintype.card_fin] at hberge
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos _), Nat.mul_comm, Nat.succ_eq_add_one,
    Nat.add_sub_cancel]
  exact Nat.add_le_add_right hberge _

/-- The Knödel graph $W_6$ on `6` vertices has domination number `2`. -/
theorem knodelGraph_six_dominationNumber : (knodelGraph 6).dominationNumber = 2 := by
  have hdom : (knodelGraph 6).IsDominatingSet (({0, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    simp only [isDominatingSet_iff, Finset.mem_coe]
    decide
  have hle : (knodelGraph 6).dominationNumber ≤ 2 :=
    (knodelGraph 6).dominationNumber_le_of_isDominatingSet hdom
  have hlog : Nat.log 2 6 = 2 := by decide
  have hreg : (knodelGraph 6).IsRegularOfDegree 2 :=
    hlog ▸ isRegularOfDegree_knodelGraph (by decide : Even 6)
  have hberge := card_le_dominationNumber_mul_add_one_of_isRegularOfDegree hreg
  simp only [Fintype.card_fin] at hberge
  omega

/-- The Knödel graph $W_8$ on `8` vertices has domination number `2`. -/
theorem knodelGraph_eight_dominationNumber : (knodelGraph 8).dominationNumber = 2 := by
  have hdom : (knodelGraph 8).IsDominatingSet (({0, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
    simp only [isDominatingSet_iff, Finset.mem_coe]
    decide
  have hle : (knodelGraph 8).dominationNumber ≤ 2 :=
    (knodelGraph 8).dominationNumber_le_of_isDominatingSet hdom
  have hlog : Nat.log 2 8 = 3 := by decide
  have hreg : (knodelGraph 8).IsRegularOfDegree 3 :=
    hlog ▸ isRegularOfDegree_knodelGraph (by decide : Even 8)
  have hberge := card_le_dominationNumber_mul_add_one_of_isRegularOfDegree hreg
  simp only [Fintype.card_fin] at hberge
  omega

private lemma exists_triple_subset_of_card_le_three {α : Type*} [DecidableEq α] [Nonempty α]
    {S : Finset α} (hS : S.card ≤ 3) : ∃ a b c : α, S ⊆ {a, b, c} := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  rcases hcard : S.card with _ | _ | _ | k
  · rw [Finset.card_eq_zero.mp hcard]
    exact ⟨x₀, x₀, x₀, Finset.empty_subset _⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨a, a, a, fun x hx ↦ by simp_all⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨a, b, b, fun x hx ↦ by simp_all⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
    exact ⟨a, b, c, Finset.Subset.rfl⟩

/-- The Knödel graph $W_{12}$ on `12` vertices has domination number `4` (showing that the Berge
bound `⌈12 / 4⌉ = 3` is strict at $n = 12$). -/
theorem knodelGraph_twelve_dominationNumber : (knodelGraph 12).dominationNumber = 4 := by
  have hdom :
      (knodelGraph 12).IsDominatingSet (({0, 1, 4, 5} : Finset (Fin 12)) : Set (Fin 12)) := by
    simp only [isDominatingSet_iff, Finset.mem_coe]
    decide
  have hle : (knodelGraph 12).dominationNumber ≤ 4 :=
    (knodelGraph 12).dominationNumber_le_of_isDominatingSet hdom
  refine le_antisymm hle ?_
  by_contra! hlt
  obtain ⟨S, hS, hcard⟩ := (knodelGraph 12).exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨a, b, c, hsub⟩ := exists_triple_subset_of_card_le_three (by omega : S.card ≤ 3)
  have hno3 : ∀ u v w : Fin 12,
      ¬ (knodelGraph 12).IsDominatingSet (({u, v, w} : Finset (Fin 12)) : Set (Fin 12)) := by
    simp only [isDominatingSet_iff, Finset.mem_coe]
    decide
  exact hno3 a b c (hS.mono (Finset.coe_subset.mpr hsub))

end DominationBenchmarks

/-! ### 5. Canonical Open Domination Conjectures -/

section OpenConjectures

/-- **Racicot–Rosso Prime-Modulus Domination Conjecture** (Racicot & Rosso, *Domination in Knödel
graphs*, Discrete Math. Theor. Comput. Sci. 24(1), 2022, #16, Section 4):
for every even `n ≥ 6` and every odd prime `p ≤ ⌈log₂ n⌉` such that `2` is a primitive root
modulo `p`, the domination number satisfies `γ(W_n) ≤ ⌈n / p⌉ = (n + p - 1) / p`. -/
def KnodelModPrimeDominationConjecture : Prop :=
  ∀ n p : ℕ, Even n → 6 ≤ n → p.Prime → Odd p → p ≤ Nat.clog 2 n →
    IsPrimitiveRoot (2 : ZMod p) (p - 1) →
    (knodelGraph n).dominationNumber ≤ (n + p - 1) / p

/-- Definitional unfolding of `SimpleGraph.KnodelModPrimeDominationConjecture`. -/
lemma knodelModPrimeDominationConjecture_def :
    KnodelModPrimeDominationConjecture ↔
      ∀ n p : ℕ, Even n → 6 ≤ n → p.Prime → Odd p → p ≤ Nat.clog 2 n →
        IsPrimitiveRoot (2 : ZMod p) (p - 1) →
        (knodelGraph n).dominationNumber ≤ (n + p - 1) / p :=
  Iff.rfl

/-- **Racicot–Rosso Prime-Power-Modulus Domination Conjecture** (Racicot & Rosso, *Domination in
Knödel graphs*, Discrete Math. Theor. Comput. Sci. 24(1), 2022, #16, Section 4):
for every even `n ≥ 6`, odd prime `p`, and `k ≥ 2` with `φ(p ^ k) < ⌈log₂ n⌉` such that `2` is a
primitive root modulo `p ^ k`, the domination number satisfies
`γ(W_n) ≤ ⌈2 * n / p ^ k⌉ = (2 * n + p ^ k - 1) / p ^ k`. -/
def KnodelModPrimePowDominationConjecture : Prop :=
  ∀ n p k : ℕ, Even n → 6 ≤ n → p.Prime → Odd p → 2 ≤ k →
    (p ^ k).totient < Nat.clog 2 n →
    IsPrimitiveRoot (2 : ZMod (p ^ k)) (p ^ k).totient →
    (knodelGraph n).dominationNumber ≤ (2 * n + p ^ k - 1) / p ^ k

/-- Definitional unfolding of `SimpleGraph.KnodelModPrimePowDominationConjecture`. -/
lemma knodelModPrimePowDominationConjecture_def :
    KnodelModPrimePowDominationConjecture ↔
      ∀ n p k : ℕ, Even n → 6 ≤ n → p.Prime → Odd p → 2 ≤ k →
        (p ^ k).totient < Nat.clog 2 n →
        IsPrimitiveRoot (2 : ZMod (p ^ k)) (p ^ k).totient →
        (knodelGraph n).dominationNumber ≤ (2 * n + p ^ k - 1) / p ^ k :=
  Iff.rfl

/-- **Racicot–Rosso Asymptotic Domination Conjecture** (Racicot & Rosso, *Domination in Knödel
graphs*, Discrete Math. Theor. Comput. Sci. 24(1), 2022, #16, Section 4):
there exists a constant `C > 0` such that for all even `n ≥ 6`,
`⌈n / (⌊log₂ n⌋ + 1)⌉ ≤ γ(W_n) ≤ ⌈n / (⌊log₂ n⌋ + 1)⌉ + C * log n`. -/
def KnodelAsymptoticDominationConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 6 ≤ n →
    (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
      ((knodelGraph n).dominationNumber : ℝ) ∧
    ((knodelGraph n).dominationNumber : ℝ) ≤
      (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) + C * Real.log (n : ℝ)

/-- Definitional unfolding of `SimpleGraph.KnodelAsymptoticDominationConjecture`. -/
lemma knodelAsymptoticDominationConjecture_def :
    KnodelAsymptoticDominationConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 6 ≤ n →
        (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
          ((knodelGraph n).dominationNumber : ℝ) ∧
        ((knodelGraph n).dominationNumber : ℝ) ≤
          (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) + C * Real.log (n : ℝ) :=
  Iff.rfl

/-- `2` is a primitive root modulo `3`. -/
theorem isPrimitiveRoot_two_zmod_three : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hrem : l % 2 = 1 := by omega
  have hdecomp : l = 2 * (l / 2) + 1 := by omega
  rw [hdecomp, pow_add, pow_mul, pow_one, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow,
    one_mul] at hl
  exact absurd hl (by decide)

/-- `2` is a primitive root modulo `9 = 3 ^ 2`, inhabiting the primitive-root hypothesis of
`SimpleGraph.KnodelModPrimePowDominationConjecture`. -/
theorem isPrimitiveRoot_two_zmod_nine :
    IsPrimitiveRoot (2 : ZMod (3 ^ 2)) (3 ^ 2).totient := by
  have htot : (3 ^ 2).totient = 6 := by decide
  rw [htot, IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hdecomp : l = 6 * (l / 6) + l % 6 := (Nat.div_add_mod l 6).symm
  rw [hdecomp, pow_add, pow_mul, show (2 : ZMod (3 ^ 2)) ^ 6 = 1 by decide, one_pow, one_mul] at hl
  have hrem : l % 6 = 1 ∨ l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4 ∨ l % 6 = 5 := by omega
  rcases hrem with h | h | h | h | h <;> rw [h] at hl <;> exact absurd hl (by decide)

/-- Benchmark verification of `SimpleGraph.KnodelModPrimeDominationConjecture` at `(n = 6, p = 3)`,
where the upper bound `γ(W_6) ≤ ⌈6 / 3⌉ = 2` is tight. -/
theorem knodelModPrimeDominationConjecture_witness_six :
    Even 6 ∧ 6 ≤ 6 ∧ Nat.Prime 3 ∧ Odd 3 ∧ 3 ≤ Nat.clog 2 6 ∧
      IsPrimitiveRoot (2 : ZMod 3) (3 - 1) ∧
      (knodelGraph 6).dominationNumber ≤ (6 + 3 - 1) / 3 := by
  refine ⟨by decide, le_rfl, by decide, by decide, by decide, isPrimitiveRoot_two_zmod_three, ?_⟩
  rw [knodelGraph_six_dominationNumber]

/-- Benchmark verification of `SimpleGraph.KnodelModPrimeDominationConjecture` at
`(n = 8, p = 3)`. -/
theorem knodelModPrimeDominationConjecture_witness_eight :
    Even 8 ∧ 6 ≤ 8 ∧ Nat.Prime 3 ∧ Odd 3 ∧ 3 ≤ Nat.clog 2 8 ∧
      IsPrimitiveRoot (2 : ZMod 3) (3 - 1) ∧
      (knodelGraph 8).dominationNumber ≤ (8 + 3 - 1) / 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, isPrimitiveRoot_two_zmod_three, ?_⟩
  rw [knodelGraph_eight_dominationNumber]
  decide

/-- Benchmark verification of `SimpleGraph.KnodelModPrimeDominationConjecture` at
`(n = 12, p = 3)`, where the upper bound `γ(W_12) ≤ ⌈12 / 3⌉ = 4` is tight. -/
theorem knodelModPrimeDominationConjecture_witness_twelve :
    Even 12 ∧ 6 ≤ 12 ∧ Nat.Prime 3 ∧ Odd 3 ∧ 3 ≤ Nat.clog 2 12 ∧
      IsPrimitiveRoot (2 : ZMod 3) (3 - 1) ∧
      (knodelGraph 12).dominationNumber ≤ (12 + 3 - 1) / 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, isPrimitiveRoot_two_zmod_three, ?_⟩
  rw [knodelGraph_twelve_dominationNumber]

/-- The lower bound in `SimpleGraph.KnodelAsymptoticDominationConjecture` holds unconditionally for
all even `n ≥ 6` (and matches `γ(W_n)` with `C = 1` on `n ∈ {6, 8, 12}`). -/
theorem knodelAsymptoticDominationConjecture_lower_bound :
    ∀ n : ℕ, Even n → 6 ≤ n →
      (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
        ((knodelGraph n).dominationNumber : ℝ) :=
  fun _ hn _ ↦ Nat.cast_le.mpr (ceil_div_log_le_dominationNumber_knodelGraph hn)

end OpenConjectures

end SimpleGraph
