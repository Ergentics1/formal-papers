module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Combinatorics.AssociationScheme.ThetaBody
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Analysis.Matrix.Order

/-!
# Strong Graph Powers, Shannon Capacity, Orthonormal Representations, and Ratio Bounds

This module develops the theory of strong graph powers, Shannon zero-error capacity, Lovász's
dual SDP and real orthonormal representation characterizations of the Lovász $\vartheta$-number,
Hoffman's equality characterization, and Haemers's ratio bound on `SimpleGraph`:

1. **Strong graph powers and Shannon capacity**: The $k$-fold strong power `G.strongPow k` on
   `Fin k → V`, canonical isomorphisms (`Iso.strongPowOne`, `Iso.strongPowSucc`,
   `Iso.strongPowCongr`), supermultiplicativity of independence numbers on strong products and
   strong powers, and the Shannon zero-error capacity `G.shannonCapacity`.
2. **Lovász dual SDP, strong-product multiplicativity, and orthonormal representations**:
   Weak and strong SDP duality for `lovaszTheta G` (via antiblocking duality on `G.thetaBody`),
   multiplicativity `lovaszTheta (G ⊠ H) = lovaszTheta G * lovaszTheta H`, the Lovász Shannon
   capacity sandwich `(G.indepNum : ℝ) ≤ shannonCapacity G ≤ lovaszTheta G`, and Lovász's real
   orthonormal representations `G.IsOrthonormalRep u` with upper bound and exact attainment.
3. **Hoffman equality characterization and Haemers ratio bound**: Exact `iff` characterizations
   of equality in Hoffman's ratio bound for both individual independent sets and `G.indepNum` on
   regular graphs, together with Haemers's spectral ratio bound in terms of minimum degree and
   extreme adjacency eigenvalues.
4. **Concrete witnesses**: Exact evaluations and non-vacuity / separation witnesses on `Fin 2` and
   `Fin 3`.

## Main declarations

* `PaperLib.SimpleGraph.strongPow`, `SimpleGraph.strongPow_def`,
  `PaperLib.SimpleGraph.strongPow_adj`,
  `SimpleGraph.Iso.strongPowOne`, `SimpleGraph.Iso.strongPowSucc`,
  `SimpleGraph.Iso.strongPowCongr`, `SimpleGraph.indepNum_mul_le_strongProd`,
  `SimpleGraph.indepNum_pow_le_strongPow`, `SimpleGraph.strongPow_indepNum_le_card_pow`.
* `PaperLib.SimpleGraph.shannonCapacity`, `SimpleGraph.shannonCapacity_def`,
  `SimpleGraph.bddAbove_shannonCapacity_set`, `SimpleGraph.shannonCapacity_le_card`,
  `PaperLib.SimpleGraph.shannonCapacity_nonneg`,
  `PaperLib.SimpleGraph.shannonCapacity_eq_zero_of_isEmpty`,
  `SimpleGraph.Iso.shannonCapacity_eq`, `SimpleGraph.shannonCapacity_anti`,
  `SimpleGraph.indepNum_rpow_le_shannonCapacity`,
  `PaperLib.SimpleGraph.indepNum_le_shannonCapacity`.
* `SimpleGraph.lovaszTheta_le_of_dual_certificate`,
  `SimpleGraph.exists_dual_certificate_eq_lovaszTheta`,
  `SimpleGraph.lovaszTheta_strongProd`, `SimpleGraph.lovaszTheta_strongPow`,
  `PaperLib.SimpleGraph.shannonCapacity_le_lovaszTheta`,
  `SimpleGraph.indepNum_le_shannonCapacity_and_le_lovaszTheta`,
  `SimpleGraph.shannonCapacity_top`, `SimpleGraph.shannonCapacity_bot`.
* `SimpleGraph.IsOrthonormalRep`, `SimpleGraph.isOrthonormalRep_def`,
  `SimpleGraph.isOrthonormalRep_iff`,
  `SimpleGraph.lovaszTheta_le_max_inv_sq_of_isOrthonormalRep`,
  `SimpleGraph.exists_isOrthonormalRep_eq_lovaszTheta`.
* `SimpleGraph.card_eq_hoffman_ratio_iff_of_isIndepSet`,
  `SimpleGraph.indepNum_eq_hoffman_ratio_iff`, `SimpleGraph.indepNum_le_haemers_bound`.
* `SimpleGraph.shannonCapacity_top_fin_two`, `SimpleGraph.shannonCapacity_bot_fin_two`,
  `SimpleGraph.shannonCapacity_top_fin_three`,
  `SimpleGraph.isOrthonormalRep_top_fin_two_and_not_bot`,
  `SimpleGraph.hoffman_equality_top_fin_two`, `SimpleGraph.haemers_bound_top_fin_two`.
-/

@[expose] public section

open scoped Finset Matrix Kronecker

namespace PaperLib.SimpleGraph

section StrongPowDef

variable {V : Type*}

/-- The $k$-fold **strong graph power** $G^{\boxtimes k}$ on vertex set `Fin k → V`: two distinct
$k$-tuples `u, v` are adjacent iff at every coordinate `i : Fin k`, `u i = v i` or
`G.Adj (u i) (v i)`. -/
def strongPow (G : _root_.SimpleGraph V) (k : ℕ) : _root_.SimpleGraph (Fin k → V) where
  Adj u v := u ≠ v ∧ ∀ i : Fin k, u i = v i ∨ G.Adj (u i) (v i)
  symm := ⟨fun _ _ ⟨hne, hcoord⟩ ↦
    ⟨hne.symm, fun i ↦ (hcoord i).imp Eq.symm G.adj_symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.strongPow`. -/
@[simp, grind =]
theorem strongPow_adj {G : _root_.SimpleGraph V} {k : ℕ} {u v : Fin k → V} :
    (strongPow G k).Adj u v ↔ u ≠ v ∧ ∀ i : Fin k, u i = v i ∨ G.Adj (u i) (v i) :=
  Iff.rfl

end StrongPowDef

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (strongPow strongPow_adj lovaszTheta)
open PaperLib.GrundyDomination (strongProd_adj)

/-! ### 1. Strong Graph Powers and Shannon Zero-Error Capacity -/

section StrongPow

variable {V W : Type*}

/-- Definitional unfolding of `PaperLib.SimpleGraph.strongPow`. -/
theorem strongPow_def (G : SimpleGraph V) (k : ℕ) (u v : Fin k → V) :
    (strongPow G k).Adj u v = (u ≠ v ∧ ∀ i : Fin k, u i = v i ∨ G.Adj (u i) (v i)) :=
  rfl

/-- Adjacency in `strongPow G k` is decidable when equality and adjacency in `G` are decidable. -/
instance instDecidableRelStrongPowAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : DecidableRel (strongPow G k).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ∀ i : Fin k, u i = v i ∨ G.Adj (u i) (v i))

/-- Subgraph monotonicity of `PaperLib.SimpleGraph.strongPow`. -/
theorem strongPow_mono {G H : SimpleGraph V} (h : G ≤ H) (k : ℕ) :
    strongPow G k ≤ strongPow H k := fun _ _ ⟨hne, hcoord⟩ ↦
  ⟨hne, fun i ↦ (hcoord i).imp id (fun hadj ↦ h hadj)⟩

/-- Canonical graph isomorphism $G^{\boxtimes 1} \simeq_g G$ evaluating at `0 : Fin 1`. -/
@[simps!, simps toEquiv]
def Iso.strongPowOne (G : SimpleGraph V) : strongPow G 1 ≃g G where
  toFun u := u 0
  invFun v _ := v
  left_inv u := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongPow_adj]
    refine ⟨fun hadj ↦ ⟨fun heq ↦ G.ne_of_adj hadj (congrFun heq 0),
        fun i ↦ by rw [Fin.eq_zero i]; exact Or.inr hadj⟩,
      fun ⟨hne, hcoord⟩ ↦ ?_⟩
    rcases hcoord 0 with h0 | h0
    · exfalso; exact hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    · exact h0

/-- Canonical graph isomorphism $G^{\boxtimes (k + 1)} \simeq_g G \boxtimes G^{\boxtimes k}$
splitting off coordinate `0`. -/
@[simps!, simps toEquiv]
def Iso.strongPowSucc (G : SimpleGraph V) (k : ℕ) :
    strongPow G (k + 1) ≃g G ⊠ strongPow G k where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  left_inv u := Fin.cons_self_tail u
  right_inv p := by ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, strongPow_adj]
    constructor
    · rintro ⟨hne, h0, htail⟩
      refine ⟨fun heq ↦ hne (Prod.ext (congrFun heq 0) (congrArg Fin.tail heq)), fun i ↦ ?_⟩
      refine Fin.cases h0 (fun j ↦ ?_) i
      rcases htail with hteq | ⟨_, htcoord⟩
      · exact Or.inl (congrFun hteq j)
      · exact htcoord j
    · rintro ⟨hne, hcoord⟩
      have hpair : (u 0, Fin.tail u) ≠ (v 0, Fin.tail v) := by
        intro hp
        apply hne
        ext i
        refine Fin.cases (congrArg Prod.fst hp) (fun j ↦ ?_) i
        exact congrFun (congrArg Prod.snd hp) j
      refine ⟨hpair, hcoord 0, ?_⟩
      by_cases hteq : Fin.tail u = Fin.tail v
      · exact Or.inl hteq
      · exact Or.inr ⟨hteq, fun j ↦ hcoord j.succ⟩

/-- Congruence graph isomorphism $(G \simeq_g H) \to G^{\boxtimes k} \simeq_g H^{\boxtimes k}$. -/
@[simps!, simps toEquiv]
def Iso.strongPowCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    strongPow G k ≃g strongPow H k where
  toEquiv := Equiv.piCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' {u v} := by
    change (strongPow H k).Adj (fun i ↦ e (u i)) (fun i ↦ e (v i)) ↔ (strongPow G k).Adj u v
    simp only [strongPow_adj, ne_eq, funext_iff, EmbeddingLike.apply_eq_iff_eq, e.map_rel_iff]

/-- Supermultiplicativity of the independence number under the strong product:
`G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum`. -/
theorem indepNum_mul_le_strongProd [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  have hind : (G ⊠ H).IsIndepSet ((s ×ˢ t : Finset (V × W)) : Set (V × W)) := by
    intro p hp q hq hpq hadj
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hq
    rw [strongProd_adj] at hadj
    rcases hadj with ⟨_, h1, h2⟩
    have h1eq : p.1 = q.1 := h1.resolve_right fun hadj1 ↦
      hs.isIndepSet hp.1 hq.1 (G.ne_of_adj hadj1) hadj1
    have h2eq : p.2 = q.2 := h2.resolve_right fun hadj2 ↦
      ht.isIndepSet hp.2 hq.2 (H.ne_of_adj hadj2) hadj2
    exact hpq (Prod.ext h1eq h2eq)
  have hcard := hind.card_le_indepNum
  simpa [Finset.card_product, hs.card_eq, ht.card_eq] using hcard

/-- Supermultiplicativity of the independence number on strong powers: for all `1 ≤ k`,
`G.indepNum ^ k ≤ (strongPow G k).indepNum`. -/
theorem indepNum_pow_le_strongPow [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.indepNum ^ k ≤ (strongPow G k).indepNum := by
  have := Fintype.ofFinite V
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, indepNum_eq_of_iso (Iso.strongPowOne G)]
  | succ m _ ih =>
    rw [pow_succ, indepNum_eq_of_iso (Iso.strongPowSucc G m)]
    calc G.indepNum ^ m * G.indepNum
      _ ≤ (strongPow G m).indepNum * G.indepNum := Nat.mul_le_mul_right _ ih
      _ = G.indepNum * (strongPow G m).indepNum := Nat.mul_comm _ _
      _ ≤ (G ⊠ strongPow G m).indepNum := G.indepNum_mul_le_strongProd (strongPow G m)

/-- Cardinality upper bound for strong powers: `(strongPow G k).indepNum ≤ Fintype.card V ^ k`. -/
theorem strongPow_indepNum_le_card_pow [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (strongPow G k).indepNum ≤ Fintype.card V ^ k := by
  obtain ⟨s, hs⟩ := (strongPow G k).exists_isNIndepSet_indepNum
  have hle : s.card ≤ Fintype.card (Fin k → V) := s.card_le_univ
  simpa [hs.card_eq, Fintype.card_fun, Fintype.card_fin] using hle

end StrongPow

section ShannonCapacity

variable {V : Type*}

/-- The **Shannon zero-error capacity** of a simple graph `G`:
$\Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k}$. -/
noncomputable def _root_.PaperLib.SimpleGraph.shannonCapacity (G : SimpleGraph V) : ℝ :=
  sSup ((fun k : ℕ ↦ ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))) '' {k : ℕ | 1 ≤ k})

open PaperLib.SimpleGraph (shannonCapacity)

/-- Definitional unfolding of `PaperLib.SimpleGraph.shannonCapacity`. -/
theorem shannonCapacity_def (G : SimpleGraph V) :
    shannonCapacity G =
      sSup ((fun k : ℕ ↦ ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))) '' {k : ℕ | 1 ≤ k}) :=
  rfl

/-- On a finite vertex type, the defining supremum set of `shannonCapacity G` is bounded above. -/
theorem bddAbove_shannonCapacity_set [Finite V] (G : SimpleGraph V) :
    BddAbove
      ((fun k : ℕ ↦ ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))) '' {k : ℕ | 1 ≤ k}) := by
  have := Fintype.ofFinite V
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbase : ((strongPow G k).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ k := by
    exact_mod_cast G.strongPow_indepNum_le_card_pow k
  calc ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))
    _ ≤ ((Fintype.card V : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hbase (by positivity)
    _ = (Fintype.card V : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]

/-- `shannonCapacity G` is bounded above by `Fintype.card V` on any finite graph. -/
theorem shannonCapacity_le_card [Fintype V] (G : SimpleGraph V) :
    shannonCapacity G ≤ Fintype.card V :=
  csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ fun _ ⟨k, hk, hr⟩ ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hbase : ((strongPow G k).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ k := by
      exact_mod_cast G.strongPow_indepNum_le_card_pow k
    rw [← hr]
    calc ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))
      _ ≤ ((Fintype.card V : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hbase (by positivity)
      _ = (Fintype.card V : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_pos.ne',
          Real.rpow_one]

/-- `shannonCapacity G` is always nonnegative. -/
theorem _root_.PaperLib.SimpleGraph.shannonCapacity_nonneg (G : SimpleGraph V) :
    0 ≤ shannonCapacity G := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨k, _, rfl⟩
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- On an empty vertex type, `shannonCapacity G = 0`. -/
@[simp]
theorem _root_.PaperLib.SimpleGraph.shannonCapacity_eq_zero_of_isEmpty [IsEmpty V]
    (G : SimpleGraph V) :
    shannonCapacity G = 0 := by
  refine le_antisymm ?_ (PaperLib.SimpleGraph.shannonCapacity_nonneg G)
  refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have h_empty : IsEmpty (Fin k → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hk⟩)⟩
  have hk_ne : (1 / (k : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk))
  dsimp only
  rw [(strongPow G k).indepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow hk_ne]

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shannonCapacity`. -/
theorem Iso.shannonCapacity_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : shannonCapacity G = shannonCapacity H := by
  simp only [shannonCapacity_def]
  congr 1
  refine Set.image_congr fun k _ ↦ ?_
  rw [indepNum_eq_of_iso (Iso.strongPowCongr e k)]

/-- Subgraph antitonicity of `PaperLib.SimpleGraph.shannonCapacity`: if `G ≤ H` on a finite vertex
type, then `shannonCapacity H ≤ shannonCapacity G`. -/
@[gcongr]
theorem shannonCapacity_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    shannonCapacity H ≤ shannonCapacity G := by
  refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have hind : ((strongPow H k).indepNum : ℝ) ≤ ((strongPow G k).indepNum : ℝ) := by
    exact_mod_cast indepNum_anti (strongPow_mono h k)
  have hrpow : ((strongPow H k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤
      ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hind (by positivity)
  exact hrpow.trans (le_csSup G.bddAbove_shannonCapacity_set ⟨k, hk, rfl⟩)

/-- Every finite strong power gives a lower bound on `shannonCapacity G`. -/
theorem indepNum_rpow_le_shannonCapacity [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤ shannonCapacity G :=
  le_csSup G.bddAbove_shannonCapacity_set ⟨k, hk, rfl⟩

/-- `G.indepNum` is a lower bound for `shannonCapacity G`. -/
theorem _root_.PaperLib.SimpleGraph.indepNum_le_shannonCapacity [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ shannonCapacity G := by
  have h1 := G.indepNum_rpow_le_shannonCapacity (k := 1) le_rfl
  simpa [indepNum_eq_of_iso (Iso.strongPowOne G)] using h1

end ShannonCapacity

/-! ### 2. Lovász Dual SDP Certificate, Multiplicativity, and Orthonormal Representations -/

section LovaszDualAndProduct

private lemma posSemidef_trace_mul_nonneg {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (M * B).trace := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU_psd : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hU_psd.diag_nonneg (hB.eigenvalues_nonneg i)

/-- **Lovász dual SDP weak duality**: if a matrix `M` satisfies `M u u ≤ t` on the diagonal,
vanishes on non-edges of `G`, and `M - J ⪰ 0`, then `lovaszTheta G ≤ t`. -/
theorem lovaszTheta_le_of_dual_certificate {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} {t : ℝ} (hdiag : ∀ u : V, M u u ≤ t)
    (hoff : ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0)
    (hMJ : (M - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef) :
    lovaszTheta G ≤ t := by
  rw [lovaszTheta_le_iff]
  rintro B ⟨hB_psd, hB_tr, hB_adj⟩
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  have htr_nn : 0 ≤ ((M - J) * B).trace := posSemidef_trace_mul_nonneg hMJ hB_psd
  have hMB_tr : (M * B).trace = ∑ u : V, M u u * B u u := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (by simp)
    by_cases hadj : G.Adj u v
    · have hBsymm := hB_psd.isHermitian.apply v u
      simp only [star_trivial] at hBsymm
      rw [← hBsymm, hB_adj u v hadj, mul_zero]
    · rw [hoff u v hvu.symm hadj, zero_mul]
  have hJB_tr : (J * B).trace = ∑ u : V, ∑ v : V, B u v := by
    simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
    exact Finset.sum_comm
  have hMB_le : (M * B).trace ≤ t := by
    rw [hMB_tr]
    calc ∑ u : V, M u u * B u u
      _ ≤ ∑ u : V, t * B u u := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (hdiag u) hB_psd.diag_nonneg
      _ = t * ∑ u : V, B u u := (Finset.mul_sum _ _ _).symm
      _ = t := by simpa [Matrix.trace] using congrArg (t * ·) hB_tr
  rw [Matrix.sub_mul, Matrix.trace_sub, hJB_tr] at htr_nn
  linarith

/-- **Lovász dual SDP strong duality & attainment**: on any nonempty finite simple graph `G`,
there exists a positive-semidefinite matrix `C` with diagonal entries `lovaszTheta G`, vanishing on
non-edges of `G`, such that `C - J ⪰ 0`. -/
theorem exists_dual_certificate_eq_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ C : Matrix V V ℝ,
      C.PosSemidef ∧ (∀ u : V, C u u = lovaszTheta G) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → C u v = 0) ∧
      (C - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
  let θ : ℝ := lovaszTheta G
  have hθ_ge : 1 ≤ θ := G.one_le_lovaszTheta
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ_ge
  let y : V → ℝ := fun _ ↦ θ⁻¹
  have hy_mem : y ∈ Gᶜ.thetaBody := by
    rw [mem_thetaBody_compl_iff]
    refine ⟨fun _ ↦ inv_nonneg.mpr hθ_pos.le, fun x hx ↦ ?_⟩
    have hbdd : BddAbove ((fun z : V → ℝ ↦ ∑ i : V, (1 : ℝ) * z i) '' G.thetaBody) := by
      refine ⟨(Fintype.card V : ℝ), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨_, Z, _, hZdiag, hZsub⟩
      have hz_le : ∀ i : V, z i ≤ 1 := fun i ↦ by
        have hq : 0 ≤ (Z - Matrix.vecMulVec z z) i i := hZsub.diag_nonneg
        simp only [Matrix.sub_apply, Matrix.vecMulVec_apply,
          show Z i i = z i from congr_fun hZdiag i] at hq
        nlinarith
      calc ∑ i : V, (1 : ℝ) * z i
        _ ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by simpa using hz_le i
        _ = (Fintype.card V : ℝ) := by simp
    have hsupp :=
      G.weightedLovaszTheta_eq_sSup_thetaBody (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    rw [weightedLovaszTheta_ones] at hsupp
    have hsum_x : (∑ i : V, x i) ≤ θ := by
      simpa only [one_mul] using (le_csSup hbdd ⟨x, hx, rfl⟩).trans_eq hsupp.symm
    calc ∑ i : V, x i * y i
      _ = (∑ i : V, x i) * θ⁻¹ := by simp only [y, ← Finset.sum_mul]
      _ ≤ θ * θ⁻¹ := mul_le_mul_of_nonneg_right hsum_x (inv_nonneg.mpr hθ_pos.le)
      _ = 1 := mul_inv_cancel₀ hθ_pos.ne'
  rw [mem_thetaBody_iff] at hy_mem
  rcases hy_mem with ⟨_, Y, hY_cone, hY_diag, hY_sub⟩
  rw [mem_lovaszCone_iff] at hY_cone
  rcases hY_cone with ⟨hY_psd, hY_adj⟩
  let C : Matrix V V ℝ := (θ ^ 2) • Y
  refine ⟨C, hY_psd.smul (sq_nonneg θ), fun u ↦ ?_, fun u v huv hna ↦ ?_, ?_⟩
  · have hYu : Y u u = θ⁻¹ := congrFun hY_diag u
    simp only [C, Matrix.smul_apply, smul_eq_mul, hYu]
    calc θ ^ 2 * θ⁻¹ = θ := by field_simp [hθ_pos.ne']
      _ = lovaszTheta G := rfl
  · have hYuv : Y u v = 0 := hY_adj u v ⟨huv, hna⟩
    simp [C, hYuv]
  · have heq : C - Matrix.of (fun _ _ : V ↦ (1 : ℝ)) = (θ ^ 2) • (Y - Matrix.vecMulVec y y) := by
      ext u v
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, y]
      field_simp [hθ_pos.ne']
    exact heq ▸ hY_sub.smul (sq_nonneg θ)

/-- On an empty vertex type, `lovaszTheta G = 0`. -/
private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : lovaszTheta G = 0 := by
  have hS : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have := hB.2.1
    simp [Matrix.trace] at this
  simp [lovaszTheta_def, hS]

/-- **Strong-product multiplicativity of `lovaszTheta`**: for any finite simple graphs `G` and `H`,
`lovaszTheta (G ⊠ H) = lovaszTheta G * lovaszTheta H`. -/
theorem lovaszTheta_strongProd {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) : lovaszTheta (G ⊠ H) = lovaszTheta G * lovaszTheta H := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · refine le_antisymm ?_ ?_
      · obtain ⟨C₁, _, hC₁_diag, hC₁_off, hC₁J⟩ := G.exists_dual_certificate_eq_lovaszTheta
        obtain ⟨C₂, hC₂_psd, hC₂_diag, hC₂_off, hC₂J⟩ := H.exists_dual_certificate_eq_lovaszTheta
        let J₁ : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
        let J₂ : Matrix W W ℝ := Matrix.of (fun _ _ : W ↦ (1 : ℝ))
        have hJ₁_psd : J₁.PosSemidef := by
          have hJ₁_eq : J₁ = Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) := by
            ext; simp [J₁, Matrix.vecMulVec_apply]
          rw [hJ₁_eq]
          simpa only [star_trivial] using
            Matrix.posSemidef_vecMulVec_self_star (fun _ : V ↦ (1 : ℝ))
        have hJ_prod : Matrix.of (fun _ _ : V × W ↦ (1 : ℝ)) = J₁ ⊗ₖ J₂ := by
          ext p q; simp [J₁, J₂]
        have hsub : (C₁ ⊗ₖ C₂ - Matrix.of (fun _ _ : V × W ↦ (1 : ℝ))).PosSemidef := by
          have heq : C₁ ⊗ₖ C₂ - J₁ ⊗ₖ J₂ = (C₁ - J₁) ⊗ₖ C₂ + J₁ ⊗ₖ (C₂ - J₂) := by
            ext p q; simp [Matrix.kroneckerMap_apply]; ring
          rw [hJ_prod, heq]
          exact (hC₁J.kronecker hC₂_psd).add (hJ₁_psd.kronecker hC₂J)
        refine lovaszTheta_le_of_dual_certificate (M := C₁ ⊗ₖ C₂) ?_ ?_ hsub
        · intro ⟨u, v⟩
          simp [Matrix.kroneckerMap_apply, hC₁_diag u, hC₂_diag v]
        · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hne hna
          rw [strongProd_adj] at hna
          simp only [hne, ne_eq, not_false_eq_true, true_and, not_and] at hna
          by_cases h1 : u₁ = v₁ ∨ G.Adj u₁ v₁
          · have h2 : ¬ (u₂ = v₂ ∨ H.Adj u₂ v₂) := hna h1
            push Not at h2
            simp [Matrix.kroneckerMap_apply, hC₂_off u₂ v₂ h2.1 h2.2]
          · push Not at h1
            simp [Matrix.kroneckerMap_apply, hC₁_off u₁ v₁ h1.1 h1.2]
      · obtain ⟨B₁, ⟨hB₁_psd, hB₁_tr, hB₁_adj⟩, hB₁_sum⟩ :=
          G.exists_mem_lovaszThetaSet_eq_lovaszTheta
        obtain ⟨B₂, ⟨hB₂_psd, hB₂_tr, hB₂_adj⟩, hB₂_sum⟩ :=
          H.exists_mem_lovaszThetaSet_eq_lovaszTheta
        have hmem : B₁ ⊗ₖ B₂ ∈ (G ⊠ H).lovaszThetaSet := by
          refine ⟨hB₁_psd.kronecker hB₂_psd, ?_, ?_⟩
          · rw [Matrix.trace_kronecker, hB₁_tr, hB₂_tr, mul_one]
          · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hadj
            rw [strongProd_adj_iff_three_cases] at hadj
            rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
            · simp [Matrix.kroneckerMap_apply, hB₂_adj u₂ v₂ h2]
            · simp [Matrix.kroneckerMap_apply, hB₁_adj u₁ v₁ h1]
            · simp [Matrix.kroneckerMap_apply, hB₁_adj u₁ v₁ h1]
        have hsum : (∑ p : V × W, ∑ q : V × W, (B₁ ⊗ₖ B₂) p q) =
            lovaszTheta G * lovaszTheta H := by
          rw [← hB₁_sum, ← hB₂_sum]
          simp only [Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
          calc ∑ u₁ : V, ∑ u₂ : W, ∑ v₁ : V, ∑ v₂ : W, B₁ u₁ v₁ * B₂ u₂ v₂
            _ = ∑ u₁ : V, ∑ u₂ : W, (∑ v₁ : V, B₁ u₁ v₁) * ∑ v₂ : W, B₂ u₂ v₂ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                (Finset.sum_mul_sum _ _ _ _).symm
            _ = ∑ u₁ : V, (∑ v₁ : V, B₁ u₁ v₁) * ∑ u₂ : W, ∑ v₂ : W, B₂ u₂ v₂ :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
            _ = (∑ u₁ : V, ∑ v₁ : V, B₁ u₁ v₁) * ∑ u₂ : W, ∑ v₂ : W, B₂ u₂ v₂ :=
              (Finset.sum_mul _ _ _).symm
        exact hsum ▸ sum_le_lovaszTheta hmem
    · have : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.2⟩
      rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty H, mul_zero]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.1⟩
    rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty G, zero_mul]

/-- Power formula for `lovaszTheta` on strong powers: for `1 ≤ k`,
`lovaszTheta (strongPow G k) = lovaszTheta G ^ k`. -/
theorem lovaszTheta_strongPow {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : lovaszTheta (strongPow G k) = lovaszTheta G ^ k := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    rcases m with _ | m
    · rw [pow_one, lovaszTheta_congr (Iso.strongPowOne G)]
    · rw [lovaszTheta_congr (Iso.strongPowSucc G (m + 1)), lovaszTheta_strongProd,
        ih (Nat.succ_le_succ (Nat.zero_le m)), mul_comm, pow_succ]
      ring

/-- **Lovász upper bound on Shannon capacity**: `shannonCapacity G ≤ lovaszTheta G`. -/
theorem _root_.PaperLib.SimpleGraph.shannonCapacity_le_lovaszTheta {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    PaperLib.SimpleGraph.shannonCapacity G ≤ lovaszTheta G := by
  by_cases hV : Nonempty V
  · have hθ_nn : 0 ≤ lovaszTheta G := (zero_le_one.trans G.one_le_lovaszTheta)
    refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    have hpow_ne : Nonempty (Fin k → V) := ⟨fun _ ↦ Classical.choice hV⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hle : ((strongPow G k).indepNum : ℝ) ≤ lovaszTheta G ^ k := by
      simpa [G.lovaszTheta_strongPow hk] using
        PaperLib.SimpleGraph.indepNum_le_lovaszTheta (strongPow G k)
    calc ((strongPow G k).indepNum : ℝ) ^ (1 / (k : ℝ))
      _ ≤ (lovaszTheta G ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = lovaszTheta G := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_nn, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [PaperLib.SimpleGraph.shannonCapacity_eq_zero_of_isEmpty G, lovaszTheta_eq_zero_of_isEmpty]

/-- **Lovász's Shannon capacity sandwich**:
`(G.indepNum : ℝ) ≤ shannonCapacity G ∧ shannonCapacity G ≤ lovaszTheta G`. -/
theorem indepNum_le_shannonCapacity_and_le_lovaszTheta {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ PaperLib.SimpleGraph.shannonCapacity G ∧
      PaperLib.SimpleGraph.shannonCapacity G ≤ lovaszTheta G :=
  ⟨PaperLib.SimpleGraph.indepNum_le_shannonCapacity G,
    PaperLib.SimpleGraph.shannonCapacity_le_lovaszTheta G⟩

/-- Exact Shannon capacity of a nonempty complete graph:
`shannonCapacity (⊤ : SimpleGraph V) = 1`. -/
@[simp]
theorem shannonCapacity_top {V : Type*} [Finite V] [Nonempty V] :
    PaperLib.SimpleGraph.shannonCapacity (⊤ : SimpleGraph V) = 1 := by
  have := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · exact (PaperLib.SimpleGraph.shannonCapacity_le_lovaszTheta (⊤ : SimpleGraph V)).trans_eq
      lovaszTheta_top
  · have hind : (⊤ : SimpleGraph V).indepNum = 1 := indepNum_top_of_nonempty (V := V)
    simpa [hind] using PaperLib.SimpleGraph.indepNum_le_shannonCapacity (⊤ : SimpleGraph V)

/-- Exact Shannon capacity of a nonempty edgeless graph:
`shannonCapacity (⊥ : SimpleGraph V) = Fintype.card V`. -/
@[simp]
theorem shannonCapacity_bot {V : Type*} [Fintype V] [Nonempty V] :
    PaperLib.SimpleGraph.shannonCapacity (⊥ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · exact (PaperLib.SimpleGraph.shannonCapacity_le_lovaszTheta (⊥ : SimpleGraph V)).trans_eq
      lovaszTheta_bot
  · have hind : (⊥ : SimpleGraph V).indepNum = Fintype.card V := by
      simp [indepNum_bot]
    simpa [hind] using PaperLib.SimpleGraph.indepNum_le_shannonCapacity (⊥ : SimpleGraph V)

end LovaszDualAndProduct

/-! ### 3. Lovász's Real Orthonormal Representations -/

section OrthonormalRep

/-- A **real orthonormal representation** of a simple graph `G` in `EuclideanSpace ℝ (Fin d)`:
each vertex is assigned a unit vector, and nonadjacent distinct vertices are assigned orthogonal
vectors. -/
def IsOrthonormalRep {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : V, ‖u i‖ = 1) ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → inner ℝ (u i) (u j) = 0

/-- Definitional unfolding of `SimpleGraph.IsOrthonormalRep`. -/
theorem isOrthonormalRep_def {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) :
    G.IsOrthonormalRep u =
      ((∀ i : V, ‖u i‖ = 1) ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → inner ℝ (u i) (u j) = 0) :=
  rfl

/-- Characterization of `SimpleGraph.IsOrthonormalRep`. -/
@[simp, grind =]
theorem isOrthonormalRep_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {u : V → EuclideanSpace ℝ (Fin d)} :
    G.IsOrthonormalRep u ↔
      (∀ i : V, ‖u i‖ = 1) ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → inner ℝ (u i) (u j) = 0 :=
  Iff.rfl

/-- An orthonormal representation of `G` remains an orthonormal representation of any supergraph
`H ≥ G`. -/
theorem IsOrthonormalRep.mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) {d : ℕ}
    {u : V → EuclideanSpace ℝ (Fin d)} (hu : G.IsOrthonormalRep u) : H.IsOrthonormalRep u :=
  ⟨hu.1, fun i j hij hna ↦ hu.2 i j hij fun hadj ↦ hna (hGH hadj)⟩

/-- **Orthonormal representation upper bound for `lovaszTheta`**: for any real orthonormal
representation `u` of `G` and any unit vector `c` not orthogonal to any `u i`,
`lovaszTheta G ≤ max_i 1 / (inner ℝ c (u i)) ^ 2`. -/
theorem lovaszTheta_le_max_inv_sq_of_isOrthonormalRep {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)} (hu : G.IsOrthonormalRep u)
    {c : EuclideanSpace ℝ (Fin d)} (hc : ‖c‖ = 1) (hcu : ∀ i : V, inner ℝ c (u i) ≠ 0) :
    lovaszTheta G ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) := by
  let M : Matrix V V ℝ :=
    Matrix.of fun i j ↦ inner ℝ (u i) (u j) / (inner ℝ c (u i) * inner ℝ c (u j))
  have hM_symm : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp [M, real_inner_comm, mul_comm]
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hMJ_psd : (M - J).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM_symm.isHermitian.sub hJ_symm.isHermitian) fun x ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := ∑ i : V, (x i / inner ℝ c (u i)) • u i
    have hvv : x ⬝ᵥ (M *ᵥ x) = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (u j) (u i)]
      ring
    have hcv : inner ℝ c v = ∑ i : V, x i := by
      simp only [v, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact div_mul_cancel₀ (x i) (hcu i)
    have hcs : (∑ i : V, x i) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← hcv]
      have h1 : |inner ℝ c v| ≤ ‖c‖ * ‖v‖ := abs_real_inner_le_norm c v
      rw [hc, one_mul] at h1
      calc (inner ℝ c v) ^ 2
        _ = |inner ℝ c v| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (inner ℝ c v)]) h1
    have hxJx : x ⬝ᵥ (J *ᵥ x) = (∑ i : V, x i) ^ 2 := by
      simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hvv, hxJx]
    linarith
  refine lovaszTheta_le_of_dual_certificate (M := M) ?_ ?_ hMJ_psd
  · intro i
    have hii : M i i = 1 / (inner ℝ c (u i)) ^ 2 := by
      simp only [M, Matrix.of_apply, real_inner_self_eq_norm_sq, hu.1 i, sq, mul_one]
    rw [hii]
    exact Finset.le_sup' (fun j : V ↦ 1 / (inner ℝ c (u j)) ^ 2) (Finset.mem_univ i)
  · intro i j hij hna
    simp [M, hu.2 i j hij hna]

/-- **Attainment of Lovász's orthonormal representation characterization**: for any nonempty
finite simple graph `G`, there exist a dimension `d : ℕ`, a real orthonormal representation
`u : V → EuclideanSpace ℝ (Fin d)` of `G`, and a unit vector `c` with `inner ℝ c (u i) ≠ 0` for
all `i` achieving `max_i 1 / (inner ℝ c (u i)) ^ 2 = lovaszTheta G`. -/
theorem exists_isOrthonormalRep_eq_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
      G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) =
        lovaszTheta G := by
  classical
  obtain ⟨C, _, hC_diag, hC_off, hCJ_psd⟩ := G.exists_dual_certificate_eq_lovaszTheta
  let θ : ℝ := lovaszTheta G
  have hθ_pos : 0 < θ := zero_lt_one.trans_le G.one_le_lovaszTheta
  let K : Matrix V V ℝ := C - Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let U : Matrix V V ℝ := (hCJ_psd.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hK_eq : K = U * Matrix.diagonal hCJ_psd.isHermitian.eigenvalues * Uᴴ := by
    simpa [K, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hCJ_psd.isHermitian.spectral_theorem
  have hK_entry : ∀ i j : V,
      K i j = ∑ a : V, U i a * hCJ_psd.isHermitian.eigenvalues a * U j a := fun i j ↦ by
    conv_lhs => rw [hK_eq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, star_trivial, mul_assoc]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let sθ : ℝ := Real.sqrt θ
  have hsθ_pos : 0 < sθ := Real.sqrt_pos.mpr hθ_pos
  let u : V → EuclideanSpace ℝ (Fin (Fintype.card V + 1)) := fun i ↦
    WithLp.toLp 2 (Fin.cons sθ⁻¹ fun k ↦
      sθ⁻¹ * Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) * U i (e k))
  let c : EuclideanSpace ℝ (Fin (Fintype.card V + 1)) := WithLp.toLp 2 (Fin.cons 1 0)
  have hinner_uu : ∀ i j : V, inner ℝ (u i) (u j) = θ⁻¹ * C i j := fun i j ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ k : Fin (Fintype.card V),
        (sθ⁻¹ * Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) * U j (e k)) *
          (sθ⁻¹ * Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) * U i (e k)) =
          θ⁻¹ * (U i (e k) * hCJ_psd.isHermitian.eigenvalues (e k) * U j (e k)) := fun k ↦ by
      have hsq : Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) *
          Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) =
          hCJ_psd.isHermitian.eigenvalues (e k) :=
        Real.mul_self_sqrt (hCJ_psd.eigenvalues_nonneg (e k))
      have hsθsq : sθ⁻¹ * sθ⁻¹ = θ⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hθ_pos.le]
      calc (sθ⁻¹ * Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) * U j (e k)) *
            (sθ⁻¹ * Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) * U i (e k))
        _ = (sθ⁻¹ * sθ⁻¹) * (U i (e k) *
            (Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k)) *
              Real.sqrt (hCJ_psd.isHermitian.eigenvalues (e k))) * U j (e k)) := by ring
        _ = θ⁻¹ * (U i (e k) * hCJ_psd.isHermitian.eigenvalues (e k) * U j (e k)) := by
          rw [hsq, hsθsq]
    simp_rw [hterm, ← Finset.mul_sum,
      e.sum_comp (fun a ↦ U i a * hCJ_psd.isHermitian.eigenvalues a * U j a)]
    rw [← hK_entry i j]
    have hsθsq : sθ⁻¹ * sθ⁻¹ = θ⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hθ_pos.le]
    calc sθ⁻¹ * sθ⁻¹ + θ⁻¹ * K i j = θ⁻¹ * (1 + K i j) := by rw [hsθsq]; ring
      _ = θ⁻¹ * C i j := by simp [K]
  have hu_rep : G.IsOrthonormalRep u := by
    refine ⟨fun i ↦ ?_, fun i j hij hna ↦ ?_⟩
    · have hnorm_sq : ‖u i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_uu i i, hC_diag i, inv_mul_cancel₀ hθ_pos.ne']
      nlinarith [norm_nonneg (u i)]
    · rw [hinner_uu i j, hC_off i j hij hna, mul_zero]
  have hc_norm : ‖c‖ = 1 := by
    have hcsq : ‖c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_succ]
      simp [c]
    nlinarith [norm_nonneg c]
  have hcu : ∀ i : V, inner ℝ c (u i) = sθ⁻¹ := fun i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [c, u]
  have hcu_ne : ∀ i : V, inner ℝ c (u i) ≠ 0 := fun i ↦ by
    rw [hcu i]
    exact inv_ne_zero hsθ_pos.ne'
  have hval :
      Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) = θ := by
    have hconst : ∀ i : V, 1 / (inner ℝ c (u i)) ^ 2 = θ := fun i ↦ by
      rw [hcu i, inv_pow, one_div, inv_inv, Real.sq_sqrt hθ_pos.le]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hconst i).le) ?_
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (hconst v₀).symm.trans_le
      (Finset.le_sup' (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) (Finset.mem_univ v₀))
  exact ⟨Fintype.card V + 1, u, c, hu_rep, hc_norm, hcu_ne, hval⟩

end OrthonormalRep

/-! ### 4. Hoffman Equality Characterization and Haemers Ratio Bound -/

section HoffmanAndHaemers

private lemma dotProduct_mulVec_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      ∑ i : V, hA.eigenvalues i *
        (((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i *
          ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i) ∧
    x ⬝ᵥ x =
      ∑ i : V, ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i *
        ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let y : V → ℝ := Uᵀ *ᵥ x
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨?_, ?_⟩
  · calc x ⬝ᵥ (A *ᵥ x)
      _ = x ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ x) := by conv_lhs => rw [hA_eq]
      _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      _ = ∑ i : V, hA.eigenvalues i * (y i * y i) := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · calc x ⬝ᵥ x
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hUU, Matrix.one_mulVec]
      _ = ∑ i : V, y i * y i := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl

private lemma dotProduct_mulVec_le_eigenvalues₀_zero' {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Nat.zero_le _)) (mul_self_nonneg _)

private lemma eigenvalues₀_last_mul_le_dotProduct_mulVec' {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))) (mul_self_nonneg _)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- **Hoffman equality characterization for an independent set**: on a nonempty `d`-regular graph
`G` (`1 ≤ d`) with least adjacency eigenvalue `μ`, an independent set `S` attains Hoffman's ratio
bound if and only if every vertex outside `S` has exactly `-μ` neighbors in `S`. -/
theorem card_eq_hoffman_ratio_iff_of_isIndepSet {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (S.card : ℝ) = -(Fintype.card V : ℝ) * μ / ((d : ℝ) - μ) ↔
      ∀ v ∉ S, ((G.neighborFinset v ∩ S).card : ℝ) = -μ := by
  intro hA μ
  have hμ_lt : μ < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdenom_pos : 0 < (d : ℝ) - μ := by linarith
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  constructor
  · intro hcard v hvS
    let s : ℝ := S.card
    let c : ℝ := s / n
    let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
    let y : V → ℝ := fun u ↦ x u - c
    have hx_sum : (∑ u : V, x u) = s := by simp [x, s]
    have hxx : x ⬝ᵥ x = s := by simp [dotProduct, x, s]
    have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 0 := by
      simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, x]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, one_mul]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hwS : w ∉ S := fun hwS ↦ hS hu hwS (G.ne_of_adj hadj) hadj
        simp [hwS]
      · simp [hu]
    have hA1 : G.adjMatrix ℝ *ᵥ Function.const V c = Function.const V ((d : ℝ) * c) := by
      ext u
      exact G.adjMatrix_mulVec_const_apply_of_regular hreg
    have hAx_const : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V c) = (d : ℝ) * c * s := by
      rw [hA1]
      simp only [dotProduct, Function.const_apply, ← Finset.sum_mul, hx_sum]
      ring
    have hconst_Ax : Function.const V c ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (d : ℝ) * c * s := by
      have hcomm := hA.star_dotProduct_mulVec_comm (Function.const V c) x
      simp only [star_trivial] at hcomm
      rw [hcomm, hAx_const]
    have hyy : y ⬝ᵥ y = s - s ^ 2 / n := by
      have hy_vec : y = x - Function.const V c := funext fun _ ↦ rfl
      rw [hy_vec, dotProduct_sub, sub_dotProduct, sub_dotProduct, hxx]
      have hxc : x ⬝ᵥ Function.const V c = s * c := by
        simp [dotProduct, Function.const_apply, ← Finset.sum_mul, hx_sum]
      have hcx : Function.const V c ⬝ᵥ x = c * s := by
        simp [dotProduct, Function.const_apply, ← Finset.mul_sum, hx_sum]
      have hcc : Function.const V c ⬝ᵥ Function.const V c = c * c * n := by
        simp [dotProduct, Function.const_apply, n]
        ring
      rw [hxc, hcx, hcc]
      dsimp [c]
      field_simp [hn_ne]
      ring
    have hyAy : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = -(d : ℝ) * s ^ 2 / n := by
      have hy_vec : y = x - Function.const V c := funext fun _ ↦ rfl
      rw [hy_vec, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hxAx,
        hAx_const, hconst_Ax, hA1]
      have hcc : Function.const V c ⬝ᵥ Function.const V ((d : ℝ) * c) = (d : ℝ) * c * c * n := by
        simp [dotProduct, Function.const_apply, n]
        ring
      rw [hcc]
      dsimp [c]
      field_simp [hn_ne]
      ring
    let P : Matrix V V ℝ := G.adjMatrix ℝ - μ • (1 : Matrix V V ℝ)
    have hP_herm : P.IsHermitian :=
      hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
    have hP_psd : P.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP_herm fun z ↦ ?_
      have hray := eigenvalues₀_last_mul_le_dotProduct_mulVec' hA z
      change μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) at hray
      simp only [P, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith
    have hrel : ((d : ℝ) - μ) * s = -n * μ := by
      simpa [s, n, mul_comm] using (eq_div_iff hdenom_pos.ne').mp hcard
    have hyPy : star y ⬝ᵥ (P *ᵥ y) = 0 := by
      simp only [P, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hyAy, hyy]
      have hmul_zero : -n * μ - ((d : ℝ) - μ) * s = 0 := by linarith
      calc -(d : ℝ) * s ^ 2 / n - μ * (s - s ^ 2 / n)
        _ = s * (-n * μ - ((d : ℝ) - μ) * s) / n := by field_simp [hn_ne]; ring
        _ = 0 := by rw [hmul_zero, mul_zero, zero_div]
    have hPy : P *ᵥ y = 0 := (hP_psd.dotProduct_mulVec_zero_iff).mp hyPy
    have hPy_v : (P *ᵥ y) v = 0 := congrFun hPy v
    have hAx_v : (G.adjMatrix ℝ *ᵥ x) v = ((G.neighborFinset v ∩ S).card : ℝ) := by
      simp only [SimpleGraph.adjMatrix_mulVec_apply, x, Finset.sum_boole,
        Finset.filter_mem_eq_inter]
    have hAy_v : (G.adjMatrix ℝ *ᵥ y) v = (G.adjMatrix ℝ *ᵥ x) v - (d : ℝ) * c := by
      have hy_vec : y = x - Function.const V c := funext fun _ ↦ rfl
      rw [hy_vec, Matrix.mulVec_sub, Pi.sub_apply, hA1]
      rfl
    simp only [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hAy_v, hAx_v] at hPy_v
    have hyv : y v = -c := by simp [y, x, hvS]
    rw [hyv] at hPy_v
    have hdeg_eq : ((G.neighborFinset v ∩ S).card : ℝ) = ((d : ℝ) - μ) * c := by linarith
    rw [hdeg_eq]
    dsimp [c]
    field_simp [hn_ne]
    linarith
  · intro hdeg
    have hdouble_nat : S.card * d = ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card := by
      have hS_side : S.card * d = ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hsub : G.neighborFinset u ⊆ Sᶜ := fun w hw ↦ by
          rw [Finset.mem_compl]
          have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          exact fun hwS ↦ hS hu hwS (G.ne_of_adj hadj) hadj
        rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree, hreg.degree_eq u]
      have hcount : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card =
          ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card := by
        have h1 : ∀ u : V, (G.neighborFinset u ∩ Sᶜ).card =
            ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 := fun u ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [G.mem_neighborFinset u v]
        have h2 : ∀ v : V, (G.neighborFinset v ∩ S).card =
            ∑ u ∈ S, if G.Adj u v then 1 else 0 := fun v ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          exact Finset.sum_congr rfl fun u _ ↦ by simp [G.mem_neighborFinset v u, G.adj_comm]
        calc ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card
          _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 :=
            Finset.sum_congr rfl fun u _ ↦ h1 u
          _ = ∑ v ∈ Sᶜ, ∑ u ∈ S, if G.Adj u v then 1 else 0 := Finset.sum_comm
          _ = ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card :=
            Finset.sum_congr rfl fun v _ ↦ (h2 v).symm
      exact hS_side.trans hcount
    have hdouble_real : (S.card : ℝ) * (d : ℝ) = (n - (S.card : ℝ)) * (-μ) := by
      have hcast : ((S.card * d : ℕ) : ℝ) = ∑ v ∈ Sᶜ, ((G.neighborFinset v ∩ S).card : ℝ) := by
        exact_mod_cast hdouble_nat
      push_cast at hcast
      rw [Finset.sum_congr rfl fun v hv ↦ hdeg v (Finset.mem_compl.mp hv), Finset.sum_const,
        Finset.card_compl, nsmul_eq_mul, Nat.cast_sub S.card_le_univ] at hcast
      exact hcast
    rw [eq_div_iff hdenom_pos.ne']
    linarith

/-- **Global Hoffman equality characterization**: on a nonempty `d`-regular graph `G` (`1 ≤ d`)
with least adjacency eigenvalue `μ`, `G.indepNum` equals the Hoffman ratio `-|V| * μ / (d - μ)`
if and only if there exists an independent set `S` such that every vertex outside `S` has `-μ`
neighbors in `S`. -/
theorem indepNum_eq_hoffman_ratio_iff {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.indepNum : ℝ) = -(Fintype.card V : ℝ) * μ / ((d : ℝ) - μ) ↔
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
        ∀ v ∉ S, ((G.neighborFinset v ∩ S).card : ℝ) = -μ := by
  intro hA μ
  constructor
  · intro heq
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    refine ⟨S, hS.isIndepSet,
      (G.card_eq_hoffman_ratio_iff_of_isIndepSet hreg hd hS.isIndepSet).mp ?_⟩
    simpa [hS.card_eq] using heq
  · rintro ⟨S, hS, hdeg⟩
    have hS_eq : (S.card : ℝ) = -(Fintype.card V : ℝ) * μ / ((d : ℝ) - μ) :=
      (G.card_eq_hoffman_ratio_iff_of_isIndepSet hreg hd hS).mpr hdeg
    have hS_le : (S.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hS.card_le_indepNum
    have hind_le : (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * μ / ((d : ℝ) - μ) :=
      G.indepNum_le_hoffman_ratio hreg hd
    exact le_antisymm hind_le (hS_eq ▸ hS_le)

private lemma haemers_two_by_two_roots (β γ : ℝ) :
    let disc := Real.sqrt (β ^ 2 + 4 * γ ^ 2)
    let μ₁ := (β + disc) / 2
    let μ₂ := (β - disc) / 2
    μ₂ ≤ 0 ∧ μ₁ ^ 2 = β * μ₁ + γ ^ 2 ∧ μ₂ ^ 2 = β * μ₂ + γ ^ 2 ∧ μ₁ * (-μ₂) = γ ^ 2 := by
  intro disc μ₁ μ₂
  have hdisc_sq : disc ^ 2 = β ^ 2 + 4 * γ ^ 2 := Real.sq_sqrt (by positivity)
  have hdisc_ge : |β| ≤ disc := by
    rw [← sq_le_sq₀ (abs_nonneg β) (Real.sqrt_nonneg _), sq_abs, hdisc_sq]
    linarith [sq_nonneg γ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [μ₂]
    linarith [le_abs_self β, hdisc_ge]
  · dsimp [μ₁]
    nlinarith [hdisc_sq]
  · dsimp [μ₂]
    nlinarith [hdisc_sq]
  · dsimp [μ₁, μ₂]
    nlinarith [hdisc_sq]

private lemma haemers_extreme_eigenvalues_sign (hδ : 0 < G.minDegree) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 ∧
      0 < hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  intro hA
  have hA_ne : G.adjMatrix ℝ ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hdeg_pos : 0 < G.degree v₀ := hδ.trans_le (G.minDegree_le_degree v₀)
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    obtain ⟨w₀, hw₀⟩ := hdeg_pos
    intro hzero
    have hentry := congrFun (congrFun hzero v₀) w₀
    simp [adjMatrix_apply, (G.mem_neighborFinset v₀ w₀).mp hw₀] at hentry
  have htr : (G.adjMatrix ℝ).trace = 0 := by simp [SimpleGraph.trace_adjMatrix]
  refine ⟨?_, ?_⟩
  · have hsum : (∑ i : V, hA.eigenvalues i) = 0 := by
      simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
    by_contra! hnn
    exact hA_ne (hA.eigenvalues_eq_zero_iff.mp (funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn.trans
        (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _)))).mp hsum i
        (Finset.mem_univ i)))
  · have hsum : (∑ i : V, -hA.eigenvalues i) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
    by_contra! hnp
    exact hA_ne (hA.eigenvalues_eq_zero_iff.mp (funext fun i ↦
      neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ neg_nonneg.mpr
        ((hA.eigenvalues₀_antitone (Fin.zero_le _)).trans hnp)).mp hsum i
        (Finset.mem_univ i))))

private lemma haemers_two_vec_gamma_sq_le {S : Finset V} (hS_ind : G.IsIndepSet (S : Set V))
    (hk_pos : 0 < S.card) (hk_lt_n : S.card < Fintype.card V) (hδ : 0 < G.minDegree) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let eCross : ℕ := ∑ u ∈ S, G.degree u
    ((eCross : ℝ) / (Real.sqrt S.card * Real.sqrt ((Fintype.card V : ℝ) - S.card))) ^ 2 ≤
      -lam₁ * lamN := by
  intro hA lam₁ lamN eCross
  obtain ⟨_, hlam₁_pos⟩ := G.haemers_extreme_eigenvalues_sign hδ
  have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
  let k : ℝ := S.card; let n : ℝ := Fintype.card V
  have hk_r_pos : 0 < k := Nat.cast_pos.mpr hk_pos
  have hnk_pos : 0 < n - k := by
    have hlt : (S.card : ℝ) < Fintype.card V := by exact_mod_cast hk_lt_n
    dsimp [k, n]; linarith
  let sk : ℝ := Real.sqrt k; let snk : ℝ := Real.sqrt (n - k)
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hk_r_pos
  have hsnk_pos : 0 < snk := Real.sqrt_pos.mpr hnk_pos
  let e₁ : V → ℝ := fun u ↦ if u ∈ S then sk⁻¹ else 0
  let e₂ : V → ℝ := fun u ↦ if u ∈ S then 0 else snk⁻¹
  have he₁₁ : e₁ ⬝ᵥ e₁ = 1 := by
    have hpt : ∀ u : V, e₁ u * e₁ u = if u ∈ S then sk⁻¹ * sk⁻¹ else 0 := fun u ↦ by
      by_cases hu : u ∈ S <;> simp [e₁, hu]
    change (∑ u : V, e₁ u * e₁ u) = 1
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hk_r_pos.le]; exact mul_inv_cancel₀ hk_r_pos.ne'
  have he₂₂ : e₂ ⬝ᵥ e₂ = 1 := by
    have hpt : ∀ u : V, e₂ u * e₂ u = if u ∈ Sᶜ then snk⁻¹ * snk⁻¹ else 0 := fun u ↦ by
      by_cases hu : u ∈ S <;> simp [e₂, hu]
    change (∑ u : V, e₂ u * e₂ u) = 1
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_compl,
      nsmul_eq_mul, Nat.cast_sub S.card_le_univ]
    rw [← mul_inv, Real.mul_self_sqrt hnk_pos.le]; exact mul_inv_cancel₀ hnk_pos.ne'
  have he₁₂ : e₁ ⬝ᵥ e₂ = 0 := by
    simp only [dotProduct, e₁, e₂]
    exact Finset.sum_eq_zero fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]
  have he₂₁ : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, he₁₂]
  have he₁Ae₁ : e₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ e₁) = 0 := by
    simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, e₁]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw ↦ ?_)
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      have hwS : w ∉ S := fun hwS ↦ hS_ind hu hwS (G.ne_of_adj hadj) hadj
      simp [hwS]
    · simp [hu]
  let γ : ℝ := (eCross : ℝ) / (sk * snk)
  let β : ℝ := e₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ e₂)
  have heCross_ge : k * (G.minDegree : ℝ) ≤ (eCross : ℝ) := by
    have hnat : S.card * G.minDegree ≤ eCross := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
    dsimp only [k]; exact_mod_cast hnat
  have hγ_pos : 0 < γ := div_pos (lt_of_lt_of_le (mul_pos hk_r_pos hδ_pos) heCross_ge)
    (mul_pos hsk_pos hsnk_pos)
  have he₁Ae₂ : e₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ e₂) = γ := by
    change (∑ u : V, e₁ u * (G.adjMatrix ℝ *ᵥ e₂) u) = γ
    have hpt : ∀ u : V, e₁ u * (G.adjMatrix ℝ *ᵥ e₂) u =
        if u ∈ S then sk⁻¹ * ((G.degree u : ℝ) * snk⁻¹) else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, e₁, SimpleGraph.adjMatrix_mulVec_apply]
        congr 1
        have hsub : ∀ w ∈ G.neighborFinset u, w ∉ S := fun w hw hwS ↦ by
          have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          exact hS_ind hu hwS (G.ne_of_adj hadj) hadj
        dsimp only [e₂]
        rw [Finset.sum_congr rfl fun w hw ↦ ite_eq_right (hsub w hw), Finset.sum_const,
          G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      · simp [e₁, hu]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ u ∈ S, sk⁻¹ * ((G.degree u : ℝ) * snk⁻¹)
      _ = sk⁻¹ * snk⁻¹ * ∑ u ∈ S, (G.degree u : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = γ := by
        have hcast : (∑ u ∈ S, (G.degree u : ℝ)) = (eCross : ℝ) := by simp [eCross]
        rw [hcast]; dsimp [γ]; ring
  have he₂Ae₁ : e₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ e₁) = γ := by
    have hcomm := hA.star_dotProduct_mulVec_comm e₂ e₁
    simp only [star_trivial] at hcomm; rw [hcomm, he₁Ae₂]
  let disc : ℝ := Real.sqrt (β ^ 2 + 4 * γ ^ 2)
  let μ₁ : ℝ := (β + disc) / 2; let μ₂ : ℝ := (β - disc) / 2
  obtain ⟨hμ₂_np, hμ₁_quad, hμ₂_quad, hμ₁_prod_μ₂⟩ := haemers_two_by_two_roots β γ
  have hquad_2x2 : ∀ a b : ℝ,
      (a • e₁ + b • e₂) ⬝ᵥ (a • e₁ + b • e₂) = a ^ 2 + b ^ 2 ∧
      (a • e₁ + b • e₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (a • e₁ + b • e₂)) = 2 * γ * a * b + β * b ^ 2 := by
    intro a b; refine ⟨?_, ?_⟩
    · simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        he₁₁, he₂₂, he₁₂, he₂₁]; ring
    · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, he₁Ae₁, he₁Ae₂, he₂Ae₁, show
          e₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ e₂) = β from rfl]; ring
  have hμ₁_le_lam₁ : μ₁ ≤ lam₁ := by
    obtain ⟨hn, hq⟩ := hquad_2x2 γ μ₁
    have hpos : 0 < γ ^ 2 + μ₁ ^ 2 := by positivity
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero' hA (γ • e₁ + μ₁ • e₂)
    change (γ • e₁ + μ₁ • e₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (γ • e₁ + μ₁ • e₂)) ≤
      lam₁ * ((γ • e₁ + μ₁ • e₂) ⬝ᵥ (γ • e₁ + μ₁ • e₂)) at hray
    rw [hn, hq] at hray
    have hmul_eq : 2 * γ * γ * μ₁ + β * μ₁ ^ 2 = μ₁ * (γ ^ 2 + μ₁ ^ 2) := by
      linear_combination -μ₁ * hμ₁_quad
    rw [hmul_eq] at hray; exact le_of_mul_le_mul_right hray hpos
  have hlamN_le_μ₂ : lamN ≤ μ₂ := by
    obtain ⟨hn, hq⟩ := hquad_2x2 γ μ₂
    have hpos : 0 < γ ^ 2 + μ₂ ^ 2 := by positivity
    have hray := eigenvalues₀_last_mul_le_dotProduct_mulVec' hA (γ • e₁ + μ₂ • e₂)
    change lamN * ((γ • e₁ + μ₂ • e₂) ⬝ᵥ (γ • e₁ + μ₂ • e₂)) ≤
      (γ • e₁ + μ₂ • e₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (γ • e₁ + μ₂ • e₂)) at hray
    rw [hn, hq] at hray
    have hmul_eq : 2 * γ * γ * μ₂ + β * μ₂ ^ 2 = μ₂ * (γ ^ 2 + μ₂ ^ 2) := by
      linear_combination -μ₂ * hμ₂_quad
    rw [hmul_eq] at hray; exact le_of_mul_le_mul_right hray hpos
  have hneg_μ₂ : 0 ≤ -μ₂ := neg_nonneg.mpr hμ₂_np
  calc γ ^ 2
    _ = μ₁ * (-μ₂) := hμ₁_prod_μ₂.symm
    _ ≤ lam₁ * (-lamN) := mul_le_mul hμ₁_le_lam₁ (neg_le_neg hlamN_le_μ₂) hneg_μ₂ hlam₁_pos.le
    _ = -lam₁ * lamN := by ring

/-- **Haemers ratio bound**: for any nonempty finite simple graph `G` with minimum degree
`δ = G.minDegree > 0`, maximum adjacency eigenvalue `λ₁`, and minimum adjacency eigenvalue `λ_n`,
we have `λ_n < 0 < λ₁`, `0 < δ ^ 2 - λ₁ * λ_n`, and
`(G.indepNum : ℝ) ≤ |V| * (-λ₁ * λ_n) / (δ ^ 2 - λ₁ * λ_n)`. -/
theorem indepNum_le_haemers_bound (hδ : 0 < G.minDegree) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ 0 < lam₁ ∧ 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN ∧
      (G.indepNum : ℝ) ≤
        (Fintype.card V : ℝ) * (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
  intro hA lam₁ lamN
  obtain ⟨hlamN_lt, hlam₁_pos⟩ := G.haemers_extreme_eigenvalues_sign hδ
  have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
  have hdenom_pos : 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN := by nlinarith
  refine ⟨hlamN_lt, hlam₁_pos, hdenom_pos, ?_⟩
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hk_pos : 0 < S.card := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : 1 ≤ S.card := by simpa [hS.card_eq] using hsing.card_le_indepNum
    omega
  have hk_lt_n : S.card < Fintype.card V := by
    by_contra! hge
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm S.card_le_univ hge)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hdeg_pos : 0 < G.degree v₀ := hδ.trans_le (G.minDegree_le_degree v₀)
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    obtain ⟨w₀, hw₀⟩ := hdeg_pos
    have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
    exact hS.isIndepSet (by simp [hS_univ]) (by simp [hS_univ]) (G.ne_of_adj hadj) hadj
  let k : ℝ := S.card; let n : ℝ := Fintype.card V
  have hk_r_pos : 0 < k := Nat.cast_pos.mpr hk_pos
  have hnk_pos : 0 < n - k := by
    have hlt : (S.card : ℝ) < Fintype.card V := by exact_mod_cast hk_lt_n
    dsimp [k, n]; linarith
  let eCross : ℕ := ∑ u ∈ S, G.degree u
  have heCross_ge : k * (G.minDegree : ℝ) ≤ (eCross : ℝ) := by
    have hnat : S.card * G.minDegree ≤ eCross := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
    dsimp only [k]; exact_mod_cast hnat
  let sk : ℝ := Real.sqrt k; let snk : ℝ := Real.sqrt (n - k)
  let γ : ℝ := (eCross : ℝ) / (sk * snk)
  have hγ_sq_le : γ ^ 2 ≤ -lam₁ * lamN :=
    G.haemers_two_vec_gamma_sq_le hS.isIndepSet hk_pos hk_lt_n hδ
  have hγ_sq_ge : k ^ 2 * (G.minDegree : ℝ) ^ 2 / (k * (n - k)) ≤ γ ^ 2 := by
    have h1 : (k * (G.minDegree : ℝ)) ^ 2 ≤ (eCross : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hk_r_pos hδ_pos).le heCross_ge 2
    have hsq_den : (sk * snk) ^ 2 = k * (n - k) := by
      rw [mul_pow, Real.sq_sqrt hk_r_pos.le, Real.sq_sqrt hnk_pos.le]
    calc k ^ 2 * (G.minDegree : ℝ) ^ 2 / (k * (n - k))
      _ = (k * (G.minDegree : ℝ)) ^ 2 / (sk * snk) ^ 2 := by rw [hsq_den]; ring
      _ ≤ (eCross : ℝ) ^ 2 / (sk * snk) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = γ ^ 2 := by dsimp [γ]; rw [div_pow]
  have hcleared : k * (G.minDegree : ℝ) ^ 2 ≤ (-lam₁ * lamN) * (n - k) := by
    have h1 : k ^ 2 * (G.minDegree : ℝ) ^ 2 ≤ (-lam₁ * lamN) * (k * (n - k)) :=
      (div_le_iff₀ (mul_pos hk_r_pos hnk_pos)).mp (hγ_sq_ge.trans hγ_sq_le)
    have h2 : k * (k * (G.minDegree : ℝ) ^ 2) ≤ k * ((-lam₁ * lamN) * (n - k)) := by linarith
    exact le_of_mul_le_mul_left h2 hk_r_pos
  rw [le_div_iff₀ hdenom_pos]
  have hk_eq : (G.indepNum : ℝ) = k := by
    dsimp only [k]; exact_mod_cast hS.card_eq.symm
  rw [hk_eq]; linarith

end HoffmanAndHaemers

/-! ### 5. Concrete Evaluations and Non-Vacuity Witnesses on `Fin 2` and `Fin 3` -/

section ConcreteWitnesses

/-- Exact evaluation on `Fin 2`: `shannonCapacity (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem shannonCapacity_top_fin_two :
    PaperLib.SimpleGraph.shannonCapacity (⊤ : SimpleGraph (Fin 2)) = 1 :=
  shannonCapacity_top

/-- Exact evaluation on `Fin 2`: `shannonCapacity (⊥ : SimpleGraph (Fin 2)) = 2`. -/
theorem shannonCapacity_bot_fin_two :
    PaperLib.SimpleGraph.shannonCapacity (⊥ : SimpleGraph (Fin 2)) = 2 := by
  simp

/-- Exact evaluation on `Fin 3`: `shannonCapacity (⊤ : SimpleGraph (Fin 3)) = 1`. -/
theorem shannonCapacity_top_fin_three :
    PaperLib.SimpleGraph.shannonCapacity (⊤ : SimpleGraph (Fin 3)) = 1 :=
  shannonCapacity_top

/-- Positive and negative witnesses for `SimpleGraph.IsOrthonormalRep` on `Fin 2`: the constant
unit vector `![1]` is a 1-dimensional orthonormal representation of `⊤ : SimpleGraph (Fin 2)` but
not of `⊥ : SimpleGraph (Fin 2)`. -/
theorem isOrthonormalRep_top_fin_two_and_not_bot :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    (⊤ : SimpleGraph (Fin 2)).IsOrthonormalRep u ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsOrthonormalRep u := by
  intro u
  refine ⟨⟨fun i ↦ ?_, fun i j hij hna ↦ False.elim (hna hij)⟩, fun hbot ↦ ?_⟩
  · have hnorm_sq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [u]
    nlinarith [norm_nonneg (u i)]
  · have h01 := hbot.2 0 1 (by decide) (by simp)
    rw [PiLp.inner_apply] at h01
    simp [u] at h01

/-- Concrete Hoffman equality witness on `⊤ : SimpleGraph (Fin 2)`: the least adjacency
eigenvalue is `-1`, `{0}` is an independent set meeting Hoffman's ratio bound `1`, and every
vertex outside `{0}` has `-(-1) = 1` neighbor in `{0}`. -/
theorem hoffman_equality_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨1, by decide⟩
    μ = -1 ∧ (G.indepNum : ℝ) = -(2 : ℝ) * μ / ((1 : ℝ) - μ) ∧
      ∀ v ∉ ({0} : Finset (Fin 2)), ((G.neighborFinset v ∩ {0}).card : ℝ) = -μ := by
  intro G hA μ
  have hμ_ge : -1 ≤ μ := by
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin _)
    let x : Fin 2 → ℝ := (Matrix.IsHermitian.eigenvectorBasis hA (e ⟨1, by decide⟩)).ofLp
    have hx_norm : x ⬝ᵥ x = 1 := by
      have hsq := congrArg (· ^ 2)
        ((Matrix.IsHermitian.eigenvectorBasis hA).norm_eq_one (e ⟨1, by decide⟩))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [dotProduct, sq, x] using hsq
    have hx_eig : G.adjMatrix ℝ *ᵥ x = μ • x := by
      have h := Matrix.IsHermitian.mulVec_eigenvectorBasis hA (e ⟨1, by decide⟩)
      have heig : hA.eigenvalues (e ⟨1, by decide⟩) = μ := by
        simp only [Matrix.IsHermitian.eigenvalues, e]
        rw [Equiv.symm_apply_apply]
      rwa [heig] at h
    have hq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = μ := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
    have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 * x 0 * x 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G, adjMatrix_apply]
      ring
    have hxx : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hx_norm
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hμ_le : μ ≤ -1 := by
    let v : Fin 2 → ℝ := ![1, -1]
    have hray := eigenvalues₀_last_mul_le_dotProduct_mulVec' hA v
    have hvv : v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    have hvAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = -2 := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G, adjMatrix_apply]; norm_num
    change μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) at hray
    rw [hvv, hvAv] at hray
    linarith
  have hμ_eq : μ = -1 := le_antisymm hμ_le hμ_ge
  have hind : G.indepNum = 1 := indepNum_top_of_nonempty (V := Fin 2)
  refine ⟨hμ_eq, ?_, ?_⟩
  · rw [hind, hμ_eq]; norm_num
  · intro v hv
    fin_cases v
    · simp at hv
    · change ((G.neighborFinset (1 : Fin 2) ∩ {0}).card : ℝ) = -μ
      have hmem : (G.neighborFinset (1 : Fin 2) ∩ {0}) = {0} := by
        ext w; fin_cases w <;> simp [G]
      rw [hmem, hμ_eq]
      norm_num

/-- Concrete Haemers bound witness on `⊤ : SimpleGraph (Fin 2)`: `minDegree = 1`, `λ₁ = 1`,
`λ_n = -1`, and Haemers's ratio bound evaluates tightly to `1 = G.indepNum`. -/
theorem haemers_bound_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, by decide⟩
    let lamN := hA.eigenvalues₀ ⟨1, by decide⟩
    G.minDegree = 1 ∧ lamN < 0 ∧ 0 < lam₁ ∧
      (G.indepNum : ℝ) ≤
        (Fintype.card (Fin 2) : ℝ) * (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
  intro G hA lam₁ lamN
  have hmin : G.minDegree = 1 := by simp [G, minDegree_top]
  have hδ : 0 < G.minDegree := by omega
  obtain ⟨h1, h2, _, h4⟩ := G.indepNum_le_haemers_bound hδ
  exact ⟨hmin, h1, h2, h4⟩

end ConcreteWitnesses

end SimpleGraph
