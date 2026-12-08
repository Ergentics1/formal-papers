module

public import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
public import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
public import PaperLib.RepresentationTheory.Weingarten.SeriesInvariance
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# The Matsumoto--Novak Character--Hook--Content Formula and Sign Parity

This module expands the central Jucys--Murphy complete homogeneous evaluations
$\mathrm{ev}_J(h_r) \in Z(\mathbb{Q}[S_d])$ across the irreducible Specht representations of $S_d$
and proves the Matsumoto--Novak rational character--hook--content formula, continuity, strict
positivity on $\{x > 0 : x(d - 1) < 1\}$, and sign parity of $M_\alpha(x)$:

1. **Cell-content symmetric evaluations and bounds**: `Nat.Partition.evalHsymmCellContents`
   evaluates $h_r$ on cell contents $c(\Box) = j - i$ of $D(\lambda)$, and downward closure bounds
   $i + j \le d - 1$ and $|c(\Box)| \le d - 1$ so $h(\Box)(1 - c(\Box) x) > 0$ on $|x|(d - 1) < 1$.
2. **Specht eigenvalues and Fourier expansion**: via `TauCeti.spechtOrthogonalRep`,
   $\mathrm{ev}_J(h_r)$ acts on $S^\lambda$ by $h_r((c(\Box))_{\Box \in D(\lambda)})$, decomposing
   $\mathrm{ev}_J(h_r)$ in `TauCeti.spechtBlockIdempotent` and expressing $m^r(\alpha)$ via
   $\chi^\lambda_\alpha$ and hook lengths.
3. **Matsumoto--Novak rational formula, positivity, and sign parity**: formal and analytic rational
   expansion of $M_\alpha(x)$, exact rational evaluation `Nat.Partition.monotoneWalkRatEval`,
   continuity, strict positivity via minimal-length contiguous-cycle monotone walks, and sign
   parity $M_\alpha(-x) = (-1)^{d - \ell(\alpha)} M_\alpha(x)$.

## Main declarations

- `Nat.Partition.evalHsymmCellContents`, `Nat.Partition.eval_hsymm_cellContent_finEquiv`,
  `Nat.Partition.eval_symmetric_cellContent_finEquiv_eq`: evaluation of $h_r$ on cell contents.
- `YoungDiagram.add_coord_succ_le_card`, `YoungDiagram.add_coord_le_pred_of_mem_ofPartition`,
  `YoungDiagram.abs_cellContent_le_pred_of_mem_ofPartition`,
  `YoungDiagram.abs_cellContent_mul_lt_one`, `YoungDiagram.one_sub_cellContent_mul_pos`,
  `YoungDiagram.hookLength_mul_one_sub_cellContent_mul_pos`: cell-content bounds and positivity.
- `Equiv.Perm.asAlgebraHom_jucysMurphyEval_hsymm_spechtOrthogonalRep`,
  `Equiv.Perm.asAlgebraHom_jucysMurphyEval_hsymm_spechtModuleℝ`,
  `Equiv.Perm.asAlgebraHom_jucysMurphyEval_hsymm_spechtModule`,
  `Equiv.Perm.jucysMurphyEval_hsymm_eq_sum_spechtBlockIdempotent`,
  `Nat.Partition.monotoneWalkCount_rat_eq_sum_spechtCharValue`,
  `Nat.Partition.monotoneWalkCount_real_eq_sum_spechtCharValue`: Specht eigenvalues and Fourier
  expansion of $m^r(\alpha)$.
- `Nat.Partition.monotoneWalkPowerSeries_rat_eq_sum_spechtCharValue`,
  `Nat.Partition.monotoneWalkSeries_eq_sum_spechtCharValue`, `Nat.Partition.monotoneWalkRatEval`,
  `Nat.Partition.cast_monotoneWalkRatEval_eq_monotoneWalkSeries`,
  `Nat.Partition.continuousOn_monotoneWalkSeries`, `Nat.Partition.monotoneWalkSeries_pos`,
  `Nat.Partition.monotoneWalkRatEval_pos`, `Nat.Partition.monotoneWalkSeries_neg`: rational
  formula, continuity, strict positivity, and sign parity.
-/

public section
open scoped BigOperators

namespace Nat.Partition

/-- Complete homogeneous symmetric polynomial $h_r$ evaluated on the integer cell contents
$c(\Box) = j - i$ of `YoungDiagram.ofPartition lam`. -/
noncomputable def evalHsymmCellContents {d : ℕ} (lam : d.Partition) (r : ℕ) : ℤ :=
  MvPolynomial.eval (fun c : ↥(YoungDiagram.ofPartition lam).cells ↦ YoungDiagram.cellContent c.1)
    (MvPolynomial.hsymm ↥(YoungDiagram.ofPartition lam).cells ℤ r)

/-- Explicit `MvPolynomial.eval` formula for `Nat.Partition.evalHsymmCellContents`. -/
theorem evalHsymmCellContents_def {d : ℕ} (lam : d.Partition) (r : ℕ) :
    lam.evalHsymmCellContents r = MvPolynomial.eval
      (fun c : ↥(YoungDiagram.ofPartition lam).cells ↦ YoungDiagram.cellContent c.1)
      (MvPolynomial.hsymm ↥(YoungDiagram.ofPartition lam).cells ℤ r) := (rfl)

@[simp, grind =]
theorem evalHsymmCellContents_zero {d : ℕ} (lam : d.Partition) :
    lam.evalHsymmCellContents 0 = 1 := by simp [evalHsymmCellContents_def]

/-- At `r = 1`, `evalHsymmCellContents` equals `(YoungDiagram.ofPartition lam).contentSum`. -/
theorem evalHsymmCellContents_one {d : ℕ} (lam : d.Partition) :
    lam.evalHsymmCellContents 1 = (YoungDiagram.ofPartition lam).contentSum := by
  rw [evalHsymmCellContents_def, MvPolynomial.hsymm_one, map_sum, YoungDiagram.contentSum_def,
    ← Finset.sum_coe_sort (YoungDiagram.ofPartition lam).cells]
  exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.eval_X _

/-- Evaluating `MvPolynomial.hsymm ι R r` on the cell contents of `YoungDiagram.ofPartition lam`
along `e : ι ≃ ↥(YoungDiagram.ofPartition lam).cells` yields `(lam.evalHsymmCellContents r : R)`. -/
theorem eval_hsymm_cellContent_equiv {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (lam : d.Partition) (r : ℕ) (e : ι ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    MvPolynomial.eval (fun k : ι ↦ (YoungDiagram.cellContent (e k).1 : R))
        (MvPolynomial.hsymm ι R r) = (lam.evalHsymmCellContents r : R) := by
  let D := YoungDiagram.ofPartition lam
  rw [← MvPolynomial.rename_hsymm ↥D.cells R r e.symm, MvPolynomial.eval_rename,
    TauCeti.eval_hsymm, evalHsymmCellContents_def, TauCeti.eval_hsymm, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Int.cast_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun c _ ↦ by simp)

/-- Evaluating `MvPolynomial.hsymm (Fin d) R r` on the cell contents of
`YoungDiagram.ofPartition lam` along `e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells`. -/
theorem eval_hsymm_cellContent_finEquiv {R : Type*} [CommRing R] {d : ℕ} (lam : d.Partition)
    (r : ℕ) (e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : R))
        (MvPolynomial.hsymm (Fin d) R r) = (lam.evalHsymmCellContents r : R) :=
  lam.eval_hsymm_cellContent_equiv r e

/-- Any symmetric polynomial $P \in R[x_0, \dots, x_{d-1}]^{S_d}$ takes the same value on the cell
contents of `YoungDiagram.ofPartition lam` for all bijections from `Fin d`. -/
theorem eval_symmetric_cellContent_finEquiv_eq {R : Type*} [CommRing R] {d : ℕ}
    (lam : d.Partition) {P : MvPolynomial (Fin d) R} (hP : P.IsSymmetric)
    (e₁ e₂ : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e₁ k).1 : R)) P =
      MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e₂ k).1 : R)) P := by
  let π : Equiv.Perm (Fin d) := e₁.trans e₂.symm
  have hcomp : (fun k : Fin d ↦ (YoungDiagram.cellContent (e₂ k).1 : R)) ∘ π =
      fun k : Fin d ↦ (YoungDiagram.cellContent (e₁ k).1 : R) := by funext k; simp [π]
  rw [← hcomp, ← MvPolynomial.eval_rename, hP π]

@[simp, grind =]
theorem evalHsymmCellContents_conjugate {d : ℕ} (lam : d.Partition) (r : ℕ) :
    lam.conjugate.evalHsymmCellContents r = (-1 : ℤ) ^ r * lam.evalHsymmCellContents r := by
  let D := YoungDiagram.ofPartition lam
  let e : ↥(YoungDiagram.ofPartition lam.conjugate).cells ≃ ↥D.cells :=
    (Equiv.subtypeEquivRight fun c ↦ by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.ofPartition_conjugate]).trans D.transposeCellsEquiv
  have hcast := lam.conjugate.eval_hsymm_cellContent_equiv (R := ℤ) r e.symm
  simp only [Int.cast_id] at hcast; rw [← hcast]
  have hneg : (fun c : ↥D.cells ↦ YoungDiagram.cellContent (e.symm c).1) =
      fun c : ↥D.cells ↦ (-1 : ℤ) * YoungDiagram.cellContent c.1 := by
    funext c; rw [show (e.symm c).1 = c.1.swap by simp [e], YoungDiagram.cellContent_swap,
      neg_one_mul]
  rw [hneg]; exact (MvPolynomial.isHomogeneous_hsymm (σ := ↥D.cells) (R := ℤ) r).eval₂_const_mul
    (RingHom.id ℤ) (fun c : ↥D.cells ↦ YoungDiagram.cellContent c.1) (-1 : ℤ)

end Nat.Partition

/-! ### Cell-content magnitude bounds on Young diagrams -/

namespace YoungDiagram

/-- **Hook-arm-column counting bound:** for `c ∈ D.cells`, `c.1 + c.2 + 1 ≤ D.card`. -/
theorem add_coord_succ_le_card {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D.cells) :
    c.1 + c.2 + 1 ≤ D.card := by
  have hc' : c ∈ D := (D.mem_cells c).mp hc
  let S₁ : Finset (ℕ × ℕ) := (Finset.range (c.1 + 1)).image (·, 0)
  let S₂ : Finset (ℕ × ℕ) := (Finset.Ico 1 (c.2 + 1)).image (c.1, ·)
  have hsub₁ : S₁ ⊆ D.cells := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (D.mem_cells _).mpr
      (D.up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Nat.zero_le _) hc')
  have hsub₂ : S₂ ⊆ D.cells := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; exact (D.mem_cells _).mpr
      (D.up_left_mem le_rfl (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2) hc')
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hp₂
    have := (Finset.mem_Ico.mp hj).1; have := (Prod.mk.inj heq).2; omega
  have hcard₁ : S₁.card = c.1 + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
  have hcard₂ : S₂.card = c.2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]; omega
  have hle : (S₁ ∪ S₂).card ≤ D.cells.card := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂] at hle; change _ ≤ D.cells.card; omega

/-- For `1 ≤ d`, `lam : d.Partition`, and `c ∈ (ofPartition lam).cells`, `c.1 + c.2 ≤ d - 1`. -/
theorem add_coord_le_pred_of_mem_ofPartition {d : ℕ} (hd : 1 ≤ d) {lam : d.Partition}
    {c : ℕ × ℕ} (hc : c ∈ (ofPartition lam).cells) : c.1 + c.2 ≤ d - 1 :=
  (Nat.le_sub_iff_add_le hd).mpr (by simpa only [card_ofPartition] using add_coord_succ_le_card hc)

/-- For `1 ≤ d`, `lam : d.Partition`, and `c ∈ (ofPartition lam).cells`,
`|cellContent c| ≤ (d : ℤ) - 1`. -/
theorem abs_cellContent_le_pred_of_mem_ofPartition {d : ℕ} (hd : 1 ≤ d) {lam : d.Partition}
    {c : ℕ × ℕ} (hc : c ∈ (ofPartition lam).cells) : |cellContent c| ≤ (d : ℤ) - 1 := by
  have := add_coord_le_pred_of_mem_ofPartition hd hc; rw [cellContent_def, abs_le]; omega

/-- Uniform cell-content magnitude bound `|cellContent c| ≤ (d : ℤ) - 1` for all `d : ℕ`. -/
theorem abs_cellContent_le_of_mem_ofPartition {d : ℕ} {lam : d.Partition} {c : ℕ × ℕ}
    (hc : c ∈ (ofPartition lam).cells) : |cellContent c| ≤ (d : ℤ) - 1 := by
  have hcard := add_coord_succ_le_card hc; rw [card_ofPartition] at hcard
  exact abs_cellContent_le_pred_of_mem_ofPartition (by omega) hc

/-- For `c ∈ (ofPartition lam).cells` and `|x| * ((d : ℝ) - 1) < 1`,
`|(cellContent c : ℝ) * x| < 1`. -/
theorem abs_cellContent_mul_lt_one {d : ℕ} {lam : d.Partition} {c : ℕ × ℕ}
    (hc : c ∈ (ofPartition lam).cells) {x : ℝ} (hx : |x| * ((d : ℝ) - 1) < 1) :
    |(cellContent c : ℝ) * x| < 1 := by
  have hle : |(cellContent c : ℝ)| ≤ (d : ℝ) - 1 := by
    have hcast : ((|cellContent c| : ℤ) : ℝ) ≤ (((d : ℤ) - 1 : ℤ) : ℝ) := by
      exact_mod_cast abs_cellContent_le_of_mem_ofPartition hc
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hcast
  calc |(cellContent c : ℝ) * x| = |x| * |(cellContent c : ℝ)| := by rw [abs_mul, mul_comm]
    _ ≤ |x| * ((d : ℝ) - 1) := mul_le_mul_of_nonneg_left hle (abs_nonneg x)
    _ < 1 := hx

/-- For `c ∈ (ofPartition lam).cells` and `|x| * ((d : ℝ) - 1) < 1`,
`0 < 1 - (cellContent c : ℝ) * x`. -/
theorem one_sub_cellContent_mul_pos {d : ℕ} {lam : d.Partition} {c : ℕ × ℕ}
    (hc : c ∈ (ofPartition lam).cells) {x : ℝ} (hx : |x| * ((d : ℝ) - 1) < 1) :
    0 < 1 - (cellContent c : ℝ) * x := by
  linarith [(abs_lt.mp (abs_cellContent_mul_lt_one hc hx)).2]

/-- For `c ∈ (ofPartition lam).cells` and `|x| * ((d : ℝ) - 1) < 1`,
`0 < hookLength c * (1 - cellContent c * x)`. -/
theorem hookLength_mul_one_sub_cellContent_mul_pos {d : ℕ} {lam : d.Partition} {c : ℕ × ℕ}
    (hc : c ∈ (ofPartition lam).cells) {x : ℝ} (hx : |x| * ((d : ℝ) - 1) < 1) :
    0 < ((ofPartition lam).hookLength c : ℝ) * (1 - (cellContent c : ℝ) * x) :=
  mul_pos (Nat.cast_pos.mpr ((ofPartition lam).hookLength_pos c))
    (one_sub_cellContent_mul_pos hc hx)

private lemma prod_hookLength_mul_one_sub_cellContent_mul_pos {d : ℕ} (lam : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    0 < ∏ c ∈ (ofPartition lam).cells,
      (((ofPartition lam).hookLength c : ℝ) * (1 - (cellContent c : ℝ) * x)) :=
  Finset.prod_pos fun _ hc ↦ hookLength_mul_one_sub_cellContent_mul_pos hc hx

end YoungDiagram

/-! ### Specht Jucys--Murphy eigenvalues and character expansion of monotone walk numbers -/

namespace Equiv.Perm

section

open TauCeti

/-- On each Gelfand--Tsetlin basis vector `e_T` of `TauCeti.spechtOrthogonalRep lam`, every
polynomial `P` in the Jucys--Murphy elements acts by evaluating `P` at `c(T⁻¹(k))`. -/
theorem spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval_basisFun {d : ℕ} (lam : d.Partition)
    (P : MvPolynomial (Fin d) ℝ) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (spechtOrthogonalRep lam).asAlgebraHom (jucysMurphyEval ℝ d P)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
      MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ)) P •
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, Module.algebraMap_end_apply]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, map_add, add_smul]
  | mul_X P₁ k ih => rw [map_mul, map_mul, mul_apply_eq_comp, jucysMurphyEval_X,
      spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun, map_smul, ih, smul_smul, mul_comm,
      map_mul, MvPolynomial.eval_X]

/-- On `TauCeti.spechtOrthogonalRep lam`, `jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)`
acts by `(lam.evalHsymmCellContents r : ℝ)`. -/
theorem asAlgebraHom_jucysMurphyEval_hsymm_spechtOrthogonalRep {d : ℕ} (lam : d.Partition)
    (r : ℕ) : (spechtOrthogonalRep lam).asAlgebraHom
      (jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)) =
      (lam.evalHsymmCellContents r : ℝ) • LinearMap.id := by
  let b := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ
  refine b.toBasis.ext fun T ↦ ?_
  let eT := (finCongr (YoungDiagram.card_ofPartition lam).symm).trans T.toTableau.symm
  rw [congrFun (OrthonormalBasis.coe_toBasis b) T,
    spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval_basisFun, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact congrArg (· • b T) (lam.eval_hsymm_cellContent_finEquiv r eT)

/-- On `TauCeti.spechtModuleℝ lam`, `jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)` acts by
`(lam.evalHsymmCellContents r : ℝ)`. -/
theorem asAlgebraHom_jucysMurphyEval_hsymm_spechtModuleℝ {d : ℕ} (lam : d.Partition) (r : ℕ) :
    Representation.asAlgebraHom (spechtModuleℝ lam).ρ
      (jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)) =
      (lam.evalHsymmCellContents r : ℝ) • LinearMap.id := by
  obtain ⟨e⟩ := nonempty_equiv_spechtOrthogonalRep lam; ext x
  have hint := e.toIntertwiningMap.apply_asAlgebraHom
    (jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)) (e.symm x)
  rw [asAlgebraHom_jucysMurphyEval_hsymm_spechtOrthogonalRep, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, Representation.Equiv.coe_toIntertwiningMap,
    e.apply_symm_apply] at hint; exact hint.symm

private lemma mapAlgHom_jucysMurphyEval_hsymm (d r : ℕ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ ℝ)
      (jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)) =
      jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r) := by
  have hmap_jm : ∀ k : Fin d, MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ ℝ)
      (Equiv.Perm.jucysMurphy ℚ k) = Equiv.Perm.jucysMurphy ℝ k := fun k ↦ by
    rw [Equiv.Perm.jucysMurphy_def, Equiv.Perm.jucysMurphy_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, map_one]
  let ψ := (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ ℝ)).comp
    (jucysMurphyEval ℚ d)
  let ψ' := ((jucysMurphyEval ℝ d).restrictScalars ℚ).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℝ))
  have heq : ψ = ψ' := MvPolynomial.algHom_ext fun k ↦ by simp [ψ, ψ', hmap_jm]
  simpa only [ψ, ψ', AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    MvPolynomial.mapAlgHom_apply, MvPolynomial.map_hsymm] using
    DFunLike.congr_fun heq (MvPolynomial.hsymm (Fin d) ℚ r)

/-- On `TauCeti.spechtModule (R := ℚ) lam`, `jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)`
acts by `(lam.evalHsymmCellContents r : ℚ)`. -/
theorem asAlgebraHom_jucysMurphyEval_hsymm_spechtModule {d : ℕ} (lam : d.Partition) (r : ℕ) :
    Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
      (jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)) =
      (lam.evalHsymmCellContents r : ℚ) • LinearMap.id := by
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr d.factorial_ne_zero⟩
  let ρℚ : Representation ℚ (Equiv.Perm (Fin d)) _ := (spechtModule (R := ℚ) lam).ρ
  let zℚ := jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)
  have hz_center := Equiv.Perm.jucysMurphyEval_hsymm_mem_center ℚ d r
  let f : Representation.IntertwiningMap ρℚ ρℚ :=
    { toLinearMap := ρℚ.asAlgebraHom zℚ
      isIntertwining' := fun g ↦ by
        rw [← Representation.asAlgebraHom_single_one, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
        exact congrArg ρℚ.asAlgebraHom
          (Subalgebra.mem_center_iff.mp hz_center (MonoidAlgebra.single g 1)).symm }
  obtain ⟨ω, hω⟩ :=
    (algebraMap_intertwiningMap_spechtModule_bijective_of_neZero_factorial ℚ lam).surjective f
  have hf_eq : ρℚ.asAlgebraHom zℚ = ω • LinearMap.id := LinearMap.ext fun v ↦ by
    have hv := DFunLike.congr_fun hω v
    rw [Representation.IntertwiningMap.algebraMap_apply,
      Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
      id_eq] at hv
    exact hv.symm
  have hbc : ∀ x : MonoidAlgebra ℚ (Equiv.Perm (Fin d)),
      (Representation.baseChange ℝ ρℚ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ ℝ) x) =
        (ρℚ.asAlgebraHom x).baseChange ℝ := fun x ↦
    MonoidAlgebra.induction_linear x (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
      (fun g q ↦ by
        rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single, Algebra.ofId_apply, Representation.baseChange_apply,
          LinearMap.baseChange_smul, IsScalarTower.algebraMap_smul])
  have hreal : Representation.asAlgebraHom (spechtModuleℝ lam).ρ
      (jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)) = (ω : ℝ) • LinearMap.id := by
    suffices ∀ X : FDRep ℝ (Equiv.Perm (Fin d)),
        X = FDRep.of (Representation.baseChange ℝ ρℚ) →
        Representation.asAlgebraHom X.ρ
          (jucysMurphyEval ℝ d (MvPolynomial.hsymm (Fin d) ℝ r)) = (ω : ℝ) • LinearMap.id from
      this (spechtModuleℝ lam) (spechtModuleℝ_def lam)
    rintro _ rfl; change (Representation.baseChange ℝ ρℚ).asAlgebraHom _ = _
    rw [← mapAlgHom_jucysMurphyEval_hsymm d r, hbc zℚ, hf_eq, LinearMap.baseChange_smul,
      LinearMap.baseChange_id]; rfl
  rw [asAlgebraHom_jucysMurphyEval_hsymm_spechtModuleℝ] at hreal
  have _ : Nontrivial (spechtModuleℝ lam) :=
    Module.nontrivial_of_finrank_pos ((finrank_spechtModuleℝ lam).symm ▸ finrank_spechtModule_pos _)
  obtain ⟨v, hv⟩ := exists_ne (0 : spechtModuleℝ lam)
  have hω_real : (ω : ℝ) = (lam.evalHsymmCellContents r : ℝ) :=
    smul_left_injective ℝ hv
      (by simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hreal.symm v)
  rw [hf_eq, show ω = (lam.evalHsymmCellContents r : ℚ) from
    Rat.cast_injective (by simpa only [Rat.cast_intCast] using hω_real)]

/-- **Spectral expansion of $\mathrm{ev}_J(h_r)$ in the Specht block central idempotents.** -/
theorem jucysMurphyEval_hsymm_eq_sum_spechtBlockIdempotent (d r : ℕ) :
    jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r) =
      ∑ lam : d.Partition, (lam.evalHsymmCellContents r : ℚ) • spechtBlockIdempotent ℚ lam := by
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr d.factorial_ne_zero⟩
  let z := jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)
  let w := ∑ lam : d.Partition, (lam.evalHsymmCellContents r : ℚ) • spechtBlockIdempotent ℚ lam
  have hz_mem := Equiv.Perm.jucysMurphyEval_hsymm_mem_center ℚ d r
  have hw_mem : w ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin d))) :=
    Subalgebra.sum_mem _ fun lam _ ↦
      Subalgebra.smul_mem _ (spechtBlockIdempotent_mem_center ℚ lam) _
  have hw_act : ∀ ν : d.Partition,
      Representation.asAlgebraHom (spechtModule (R := ℚ) ν).ρ w =
        (ν.evalHsymmCellContents r : ℚ) • LinearMap.id := fun ν ↦ by
    rw [map_sum, Finset.sum_eq_single ν (fun lam _ hlam ↦ by
      rw [map_smul, asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne ℚ hlam.symm, smul_zero])
      (by simp), map_smul, asAlgebraHom_spechtBlockIdempotent_spechtModule_self]
  let μ₀ : d.Partition := _root_.Nat.Partition.indiscrete d
  let Z := Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin d)))
  let u₁ : Z := ⟨z - w + spechtBlockIdempotent ℚ μ₀,
    Subalgebra.add_mem _ (Subalgebra.sub_mem _ hz_mem hw_mem)
      (spechtBlockIdempotent_mem_center ℚ μ₀)⟩
  let u₂ : Z := ⟨spechtBlockIdempotent ℚ μ₀, spechtBlockIdempotent_mem_center ℚ μ₀⟩
  obtain ⟨_, -, huniq⟩ := existsUnique_center_spechtBlockIdempotent ℚ μ₀
  have hu₁ : u₁ = u₂ := by
    refine (huniq u₁ ⟨?_, fun ν hν ↦ ?_⟩).trans (huniq u₂ ⟨?_, fun ν hν ↦ ?_⟩).symm
    · change Representation.asAlgebraHom _ (z - w + spechtBlockIdempotent ℚ μ₀) = _
      rw [map_add, map_sub, asAlgebraHom_jucysMurphyEval_hsymm_spechtModule, hw_act, sub_self,
        zero_add, asAlgebraHom_spechtBlockIdempotent_spechtModule_self]
    · change Representation.asAlgebraHom _ (z - w + spechtBlockIdempotent ℚ μ₀) = _
      rw [map_add, map_sub, asAlgebraHom_jucysMurphyEval_hsymm_spechtModule, hw_act, sub_self,
        zero_add, asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne ℚ hν]
    · exact asAlgebraHom_spechtBlockIdempotent_spechtModule_self ℚ μ₀
    · exact asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne ℚ hν
  exact sub_eq_zero.mp (add_right_cancel ((congrArg Subtype.val hu₁).trans (zero_add _).symm))

end

end Equiv.Perm

namespace Nat.Partition

private lemma spechtChar_eq_spechtCharValue_of_parts_eq {d : ℕ} (lam α : d.Partition)
    {σ : Equiv.Perm (Fin d)} (hσ : σ.partition.parts = α.parts) :
    TauCeti.spechtChar lam σ = TauCeti.spechtCharValue lam α := by
  rw [TauCeti.spechtChar_eq_value]
  exact congrArg (TauCeti.spechtCharValue lam)
    (Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk d σ).trans hσ))

/-- **Character--hook--content expansion of $m^r(\alpha)$ over $\mathbb{Q}$.** -/
theorem monotoneWalkCount_rat_eq_sum_spechtCharValue {d : ℕ} (α : d.Partition) (r : ℕ) :
    (α.monotoneWalkCount r : ℚ) = ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℚ) /
      (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength c : ℚ)) *
      (lam.evalHsymmCellContents r : ℚ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_eq α
  have hwalk := monotoneWalkCount_eq_of_parts_eq hσ r
  have hcoeff := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin d)) ↦ x.coeff σ)
    (Equiv.Perm.jucysMurphyEval_hsymm_eq_sum_spechtBlockIdempotent d r)
  have hlhs : (TauCeti.jucysMurphyEval ℚ d (MvPolynomial.hsymm (Fin d) ℚ r)).coeff σ =
      (α.monotoneWalkCount r : ℚ) := by
    rw [Equiv.Perm.jucysMurphyEval_hsymm ℚ d r, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single σ (fun _ _ hne ↦ by simp [MonoidAlgebra.coeff_single, hne])
      (fun h ↦ absurd (Finset.mem_univ σ) h)]; simp [hwalk]
  rw [hlhs, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff; rw [hcoeff]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, TauCeti.spechtBlockIdempotent_coeff,
    TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength,
    spechtChar_eq_spechtCharValue_of_parts_eq lam α hσ, div_eq_mul_inv,
    ← mul_assoc (d.factorial : ℚ)⁻¹, inv_mul_cancel₀ hfac, one_mul]; ring

/-- **Character--hook--content expansion of $m^r(\alpha)$ over $\mathbb{R}$.** -/
theorem monotoneWalkCount_real_eq_sum_spechtCharValue {d : ℕ} (α : d.Partition) (r : ℕ) :
    (α.monotoneWalkCount r : ℝ) = ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℝ) /
      (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength c : ℝ)) *
      (lam.evalHsymmCellContents r : ℝ) := by
  simpa only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_prod] using congrArg ((↑) : ℚ → ℝ) (α.monotoneWalkCount_rat_eq_sum_spechtCharValue r)

/-! ### Matsumoto--Novak character--hook--content rational formula and strict positivity -/

private lemma inv_one_sub_C_mul_X {k : Type*} [Field k] (u : k) :
    (1 - PowerSeries.C u * PowerSeries.X : PowerSeries k)⁻¹ = PowerSeries.mk fun r ↦ u ^ r := by
  have h0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C u * PowerSeries.X : PowerSeries k) ≠ 0 := by simp
  rw [PowerSeries.inv_eq_iff_mul_eq_one h0]; ext (_ | r); · simp
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ, sub_self,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero r)]

private lemma prod_inv_powerSeries {k ι : Type*} [Field k] (s : Finset ι)
    (f : ι → PowerSeries k) : (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

/-- For `lam : d.Partition`, the formal hook--content denominator has nonzero constant term. -/
theorem constantCoeff_prod_hookLength_mul_one_sub_cellContent_ne_zero {d : ℕ}
    (lam : d.Partition) :
    PowerSeries.constantCoeff (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
      PowerSeries.C ((YoungDiagram.ofPartition lam).hookLength c : ℚ) *
        (1 - PowerSeries.C (YoungDiagram.cellContent c : ℚ) * PowerSeries.X)) ≠ 0 := by
  rw [map_prod]; refine Finset.prod_ne_zero_iff.mpr fun c _ ↦ ?_
  simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, sub_zero, mul_one]
  exact Nat.cast_ne_zero.mpr ((YoungDiagram.ofPartition lam).hookLength_pos c).ne'

/-- **Matsumoto--Novak rational formula in `PowerSeries ℚ`.** -/
theorem monotoneWalkPowerSeries_rat_eq_sum_spechtCharValue {d : ℕ} (α : d.Partition) :
    α.monotoneWalkPowerSeries ℚ = ∑ lam : d.Partition,
      PowerSeries.C (TauCeti.spechtCharValue lam α : ℚ) *
        (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          PowerSeries.C ((YoungDiagram.ofPartition lam).hookLength c : ℚ) *
            (1 - PowerSeries.C (YoungDiagram.cellContent c : ℚ) * PowerSeries.X))⁻¹ := by
  have hprod_hsymm : ∀ lam : d.Partition, (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (1 - PowerSeries.C (YoungDiagram.cellContent c : ℚ) * PowerSeries.X)⁻¹) =
      PowerSeries.mk fun r ↦ (lam.evalHsymmCellContents r : ℚ) := fun lam ↦ by
    let D := YoungDiagram.ofPartition lam; simp_rw [inv_one_sub_C_mul_X]
    rw [← Finset.prod_coe_sort D.cells
      (fun c ↦ PowerSeries.mk fun r ↦ (YoungDiagram.cellContent c : ℚ) ^ r)]
    refine (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := ↥D.cells) (R := ℚ) (S := ℚ)
      (fun c : ↥D.cells ↦ (YoungDiagram.cellContent c.1 : ℚ))).symm.trans ?_
    ext r; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, MvPolynomial.aeval_def,
      Algebra.algebraMap_self]
    exact lam.eval_hsymm_cellContent_equiv r (Equiv.refl _)
  ext r; rw [coeff_monotoneWalkPowerSeries, map_sum, α.monotoneWalkCount_rat_eq_sum_spechtCharValue]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  let D := YoungDiagram.ofPartition lam; rw [prod_inv_powerSeries]
  have hsplit : (∏ c ∈ D.cells, (PowerSeries.C (D.hookLength c : ℚ) *
        (1 - PowerSeries.C (YoungDiagram.cellContent c : ℚ) * PowerSeries.X))⁻¹) =
      PowerSeries.C (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ *
        ∏ c ∈ D.cells, (1 - PowerSeries.C (YoungDiagram.cellContent c : ℚ) * PowerSeries.X)⁻¹ := by
    simp_rw [PowerSeries.mul_inv_rev, mul_comm _ (PowerSeries.C _)⁻¹]
    rw [Finset.prod_mul_distrib]; congr 1; simp_rw [PowerSeries.C_inv]
    rw [← map_prod, ← Finset.prod_inv_distrib]
  rw [hsplit, hprod_hsymm lam, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, div_eq_mul_inv]

private lemma summable_norm_and_tsum_prod_powerSeries {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℝ) (hsum : ∀ i ∈ s, Summable fun n ↦ ‖PowerSeries.coeff n (F i)‖) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (∏ i ∈ s, F i)‖) ∧
      (∑' n, PowerSeries.coeff n (∏ i ∈ s, F i)) = ∏ i ∈ s, ∑' n, PowerSeries.coeff n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_, ?_⟩
    · rw [Finset.prod_empty, PowerSeries.coeff_one,
        ite_eq_right (fun h0 ↦ hn (Finset.mem_singleton.mpr h0)), norm_zero]
    · rw [Finset.prod_empty, Finset.prod_empty, tsum_eq_single 0 (fun n hn ↦ by
        simp [PowerSeries.coeff_one, hn])]; simp
  | @insert a s ha ih =>
    obtain ⟨hnorm_s, htsum_s⟩ := ih fun i hi ↦ hsum i (Finset.mem_insert_of_mem hi)
    have hnorm_a := hsum a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← htsum_s]
    generalize (∏ i ∈ s, F i) = P at hnorm_s ⊢; generalize F a = Q at hnorm_a ⊢
    have hmaj := summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg hnorm_a hnorm_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj, ?_⟩
    · rw [PowerSeries.coeff_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul])
    · simp_rw [PowerSeries.coeff_mul]
      exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_a hnorm_s).symm

private lemma summable_and_tsum_evalHsymmCellContents {d : ℕ} (lam : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    Summable (fun r : ℕ ↦ (lam.evalHsymmCellContents r : ℝ) * x ^ r) ∧
      (∑' r : ℕ, (lam.evalHsymmCellContents r : ℝ) * x ^ r) =
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (1 - (YoungDiagram.cellContent c : ℝ) * x)⁻¹ := by
  let D := YoungDiagram.ofPartition lam
  let u : ↥D.cells → ℝ := fun c ↦ (YoungDiagram.cellContent c.1 : ℝ) * x
  let F : ↥D.cells → PowerSeries ℝ := fun c ↦ PowerSeries.mk fun n ↦ (u c) ^ n
  have hu_lt : ∀ c : ↥D.cells, |u c| < 1 := fun c ↦ YoungDiagram.abs_cellContent_mul_lt_one c.2 hx
  have hprod := (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℝ) u).symm
  have hcoeff : ∀ r : ℕ, PowerSeries.coeff r (∏ c : ↥D.cells, F c) =
      (lam.evalHsymmCellContents r : ℝ) * x ^ r := fun r ↦ by
    rw [hprod, PowerSeries.coeff_mk, MvPolynomial.aeval_def]
    have hscal : (fun c : ↥D.cells ↦ x * (YoungDiagram.cellContent c.1 : ℝ)) = u := by
      funext c; simp [u, mul_comm]
    have hhom := (MvPolynomial.isHomogeneous_hsymm (σ := ↥D.cells) (R := ℝ) r).eval₂_const_mul
      (algebraMap ℝ ℝ) (fun c : ↥D.cells ↦ (YoungDiagram.cellContent c.1 : ℝ)) x
    rw [← hscal, hhom, mul_comm (x ^ r), Algebra.algebraMap_self]
    exact congrArg (· * x ^ r) (lam.eval_hsymm_cellContent_equiv r (Equiv.refl _))
  obtain ⟨hnorm, htsum⟩ := summable_norm_and_tsum_prod_powerSeries (Finset.univ : Finset ↥D.cells)
    F fun c _ ↦ by
      have hn : (fun n ↦ ‖PowerSeries.coeff n (F c)‖) = fun n ↦ |u c| ^ n := by
        funext n; rw [PowerSeries.coeff_mk, norm_pow, Real.norm_eq_abs]
      rw [hn]; exact summable_geometric_of_lt_one (abs_nonneg _) (hu_lt c)
  have hnorm' : Summable fun r ↦ ‖(lam.evalHsymmCellContents r : ℝ) * x ^ r‖ := by
    simpa only [hcoeff] using hnorm
  simp_rw [hcoeff] at htsum; refine ⟨Summable.of_norm hnorm', htsum.trans ?_⟩
  rw [← Finset.prod_coe_sort D.cells (fun c ↦ (1 - (YoungDiagram.cellContent c : ℝ) * x)⁻¹)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  dsimp only [F]; simp_rw [PowerSeries.coeff_mk]; exact tsum_geometric_of_abs_lt_one (hu_lt c)

private lemma prod_inv_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (f i)⁻¹) = (∏ i ∈ s, f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_inv]

/-- **Matsumoto--Novak analytic character--hook--content rational formula** on `|x|(d - 1) < 1`. -/
theorem monotoneWalkSeries_eq_sum_spechtCharValue {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    α.monotoneWalkSeries x = ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℝ) /
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (((YoungDiagram.ofPartition lam).hookLength c : ℝ) *
          (1 - (YoungDiagram.cellContent c : ℝ) * x)) := by
  let w : d.Partition → ℝ := fun lam ↦ (TauCeti.spechtCharValue lam α : ℝ) /
    ∏ c ∈ (YoungDiagram.ofPartition lam).cells, ((YoungDiagram.ofPartition lam).hookLength c : ℝ)
  have hterm : ∀ r : ℕ, ((α.monotoneWalkCount r : ℝ) * x ^ r) =
      ∑ lam : d.Partition, w lam * ((lam.evalHsymmCellContents r : ℝ) * x ^ r) := fun r ↦ by
    rw [α.monotoneWalkCount_real_eq_sum_spechtCharValue r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun lam _ ↦ by dsimp only [w]; ring
  rw [monotoneWalkSeries_def]; simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun lam _ ↦
    (summable_and_tsum_evalHsymmCellContents lam hx).1.mul_left (w lam)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [tsum_mul_left, (summable_and_tsum_evalHsymmCellContents lam hx).2]; dsimp only [w]
  rw [Finset.prod_mul_distrib, prod_inv_real, ← div_eq_mul_inv, div_div]

/-- Exact rational Matsumoto--Novak character--hook--content expression at `q : ℚ`. -/
noncomputable def monotoneWalkRatEval {d : ℕ} (α : d.Partition) (q : ℚ) : ℚ :=
  ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℚ) /
    ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
      (((YoungDiagram.ofPartition lam).hookLength c : ℚ) *
        (1 - (YoungDiagram.cellContent c : ℚ) * q))

/-- Explicit character--hook--content sum formula for `Nat.Partition.monotoneWalkRatEval`. -/
theorem monotoneWalkRatEval_def {d : ℕ} (α : d.Partition) (q : ℚ) :
    α.monotoneWalkRatEval q = ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℚ) /
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (((YoungDiagram.ofPartition lam).hookLength c : ℚ) *
          (1 - (YoungDiagram.cellContent c : ℚ) * q)) := (rfl)

/-- Whenever `|(q : ℝ)| * ((d : ℝ) - 1) < 1`, `(α.monotoneWalkRatEval q : ℝ)` equals
`α.monotoneWalkSeries (q : ℝ)`. -/
theorem cast_monotoneWalkRatEval_eq_monotoneWalkSeries {d : ℕ} (α : d.Partition) {q : ℚ}
    (hq : |(q : ℝ)| * ((d : ℝ) - 1) < 1) :
    ((α.monotoneWalkRatEval q : ℚ) : ℝ) = α.monotoneWalkSeries (q : ℝ) := by
  rw [monotoneWalkRatEval_def, α.monotoneWalkSeries_eq_sum_spechtCharValue hq]
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_intCast, Rat.cast_prod, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_sub, Rat.cast_one]

/-- `α.monotoneWalkSeries` is continuous on `{x : ℝ | |x| * ((d : ℝ) - 1) < 1}`. -/
theorem continuousOn_monotoneWalkSeries {d : ℕ} (α : d.Partition) :
    ContinuousOn α.monotoneWalkSeries {x : ℝ | |x| * ((d : ℝ) - 1) < 1} := by
  refine (continuousOn_finsetSum _ fun lam _ ↦ ContinuousOn.div continuousOn_const ?_ ?_).congr
    fun x hx ↦ α.monotoneWalkSeries_eq_sum_spechtCharValue hx
  · refine continuousOn_finsetProd _ fun c _ ↦ continuousOn_const.mul ?_
    exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  · exact fun x hx ↦ (YoungDiagram.prod_hookLength_mul_one_sub_cellContent_mul_pos lam hx).ne'

/-- `α.monotoneWalkSeries` is continuous on `{x : ℝ | 0 < x ∧ x * ((d : ℝ) - 1) < 1}`. -/
theorem continuousOn_monotoneWalkSeries_pos {d : ℕ} (α : d.Partition) :
    ContinuousOn α.monotoneWalkSeries {x : ℝ | 0 < x ∧ x * ((d : ℝ) - 1) < 1} :=
  α.continuousOn_monotoneWalkSeries.mono fun x ⟨hx0, hx⟩ ↦ by
    simpa only [Set.mem_ofPred_eq, abs_of_pos hx0] using hx

/-- When `2 ≤ d`, `α.monotoneWalkSeries` is continuous on `(0, 1 / (d - 1))`. -/
theorem continuousOn_monotoneWalkSeries_Ioo {d : ℕ} (hd : 2 ≤ d) (α : d.Partition) :
    ContinuousOn α.monotoneWalkSeries (Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  exact α.continuousOn_monotoneWalkSeries_pos.mono fun _ ⟨hx0, hx1⟩ ↦
    ⟨hx0, (lt_div_iff₀ hd1).mp hx1⟩

private lemma finRotate_monotoneSwapSteps : ∀ p : ℕ, 1 ≤ p → ∃ L : List (Equiv.Perm (Fin p)),
    L.length = p - 1 ∧ Equiv.Perm.IsMonotoneSwapSteps L ∧ L.prod = finRotate p
  | 0, hp => absurd hp (by omega)
  | 1, _ => ⟨[], by simp, by simp [Equiv.Perm.isMonotoneSwapSteps_iff],
      by simp [Subsingleton.elim (finRotate 1) 1]⟩
  | m + 2, _ => by
    let L : List (Equiv.Perm (Fin (m + 2))) := List.ofFn fun k : Fin (m + 1) ↦
      Equiv.swap (⟨k.val, by omega⟩ : Fin (m + 2)) ⟨k.val + 1, by omega⟩
    have hswaps : ∀ τ ∈ L, τ.IsSwap := fun τ hτ ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hτ
      exact Equiv.Perm.swap_isSwap_iff.mpr (Fin.ne_of_val_ne (by dsimp; omega))
    have hmono : (L.map Equiv.Perm.stanleyBianeLabel).Pairwise (· ≤ ·) := by
      rw [List.map_ofFn, List.pairwise_ofFn]; intro a b hab; dsimp only [Function.comp_def]
      rw [Equiv.Perm.stanleyBianeLabel_swap_of_lt (Fin.lt_def.mpr (by dsimp; omega)),
        Equiv.Perm.stanleyBianeLabel_swap_of_lt (Fin.lt_def.mpr (by dsimp; omega))]
      have := Fin.lt_def.mp hab; dsimp only; omega
    have hprod : ∀ (n : ℕ) (hn : n ≤ m + 1), ((List.ofFn fun k : Fin n ↦
        Equiv.swap (⟨k.val, by omega⟩ : Fin (m + 2)) ⟨k.val + 1, by omega⟩).prod) =
        Equiv.Perm.contiguousCycle' 0 (n + 1) (by omega) := by
      intro n hn; induction n with
      | zero => simp [Equiv.Perm.contiguousCycle_one]
      | succ n ih =>
        rw [List.ofFn_succ', List.prod_concat]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; ext x; simp only [Equiv.Perm.mul_apply, Equiv.Perm.val_contiguousCycle,
          Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> (try dsimp only at *) <;> omega
    exact ⟨L, by simp [L], Equiv.Perm.isMonotoneSwapSteps_iff.mpr ⟨hswaps, hmono⟩,
      (hprod (m + 1) le_rfl).trans (Equiv.Perm.contiguousCycle_zero_self _)⟩

private lemma finSumPerm_swap_left {m n : ℕ} (a b : Fin m) :
    Equiv.Perm.finSumPerm (Equiv.swap a b) (1 : Equiv.Perm (Fin n)) =
      Equiv.swap (Fin.castAdd n a) (Fin.castAdd n b) := by
  ext x; induction x using Fin.addCases with
  | left i =>
    rw [Equiv.Perm.finSumPerm_apply_castAdd]
    rcases eq_or_ne i a with rfl | hia; · simp
    rcases eq_or_ne i b with rfl | hib; · simp
    rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
      ((Fin.castAdd_injective m n).ne hia) ((Fin.castAdd_injective m n).ne hib)]
  | right _ =>
    rw [Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]

private lemma finSumPerm_swap_right {m n : ℕ} (a b : Fin n) :
    Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin m)) (Equiv.swap a b) =
      Equiv.swap (Fin.natAdd m a) (Fin.natAdd m b) := by
  ext x; induction x using Fin.addCases with
  | left _ =>
    rw [Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
  | right j =>
    rw [Equiv.Perm.finSumPerm_apply_natAdd]
    rcases eq_or_ne j a with rfl | hja; · simp
    rcases eq_or_ne j b with rfl | hjb; · simp
    rw [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne
      ((Fin.natAdd_injective n m).ne hja) ((Fin.natAdd_injective n m).ne hjb)]

private lemma stanleyBianeLabel_finCongr {d₁ d₂ : ℕ} (h : d₁ = d₂) {τ : Equiv.Perm (Fin d₁)}
    (hτ : τ.IsSwap) : ((finCongr h).permCongr τ).IsSwap ∧
      Equiv.Perm.stanleyBianeLabel ((finCongr h).permCongr τ) = Equiv.Perm.stanleyBianeLabel τ := by
  subst h; rw [show (finCongr (rfl : d₁ = d₁)).permCongr τ = τ by ext; simp]; exact ⟨hτ, rfl⟩

private lemma exists_monotoneSwapSteps_of_pos_list :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 1 ≤ p) →
      ∃ (σ : Equiv.Perm (Fin ps.sum)) (L : List (Equiv.Perm (Fin ps.sum))),
        σ.partition.parts = ↑ps ∧ L.length = ps.sum - ps.length ∧
          Equiv.Perm.IsMonotoneSwapSteps L ∧ L.prod = σ
  | [], _ =>
    have : IsEmpty (Fin [].sum) := Fin.isEmpty
    ⟨1, [], Equiv.Perm.parts_partition_of_isEmpty 1, by simp,
      by simp [Equiv.Perm.isMonotoneSwapSteps_iff], List.prod_nil⟩
  | p :: ps, hps => by
    have hp : 1 ≤ p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 1 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    obtain ⟨L₁, hlen₁, hmono₁, hprod₁⟩ := finRotate_monotoneSwapSteps p hp
    obtain ⟨σ₂, L₂, hparts₂, hlen₂, hmono₂, hprod₂⟩ := exists_monotoneSwapSteps_of_pos_list ps hps'
    let m := p; let n := ps.sum
    let ι₁ := (Equiv.Perm.finSumPermHom m n).comp (MonoidHom.inl _ _)
    let ι₂ := (Equiv.Perm.finSumPermHom m n).comp (MonoidHom.inr _ _)
    have hι₁_eq : ∀ τ, ι₁ τ = Equiv.Perm.finSumPerm τ 1 := fun τ ↦ by simp [ι₁]
    have hι₂_eq : ∀ τ, ι₂ τ = Equiv.Perm.finSumPerm 1 τ := fun τ ↦ by simp [ι₂]
    have hι₁ : ∀ {τ : Equiv.Perm (Fin m)}, τ.IsSwap →
        (ι₁ τ).IsSwap ∧ Equiv.Perm.stanleyBianeLabel (ι₁ τ) = Equiv.Perm.stanleyBianeLabel τ := by
      rintro _ ⟨a, b, hab, rfl⟩
      have hne := (Fin.castAdd_injective m n).ne hab; rw [hι₁_eq, finSumPerm_swap_left]
      exact ⟨Equiv.Perm.swap_isSwap_iff.mpr hne, by
        rw [Equiv.Perm.stanleyBianeLabel_swap hne, Equiv.Perm.stanleyBianeLabel_swap hab]; rfl⟩
    have hι₂ : ∀ {τ : Equiv.Perm (Fin n)}, τ.IsSwap → (ι₂ τ).IsSwap ∧
          Equiv.Perm.stanleyBianeLabel (ι₂ τ) = m + Equiv.Perm.stanleyBianeLabel τ := by
      rintro _ ⟨a, b, hab, rfl⟩
      have hne := (Fin.natAdd_injective n m).ne hab; rw [hι₂_eq, finSumPerm_swap_right]
      refine ⟨Equiv.Perm.swap_isSwap_iff.mpr hne, ?_⟩
      rw [Equiv.Perm.stanleyBianeLabel_swap hne, Equiv.Perm.stanleyBianeLabel_swap hab]
      simp only [Fin.val_natAdd]; omega
    obtain ⟨hsw₁, hp₁⟩ := Equiv.Perm.isMonotoneSwapSteps_iff.mp hmono₁
    obtain ⟨hsw₂, hp₂⟩ := Equiv.Perm.isMonotoneSwapSteps_iff.mp hmono₂
    have hm₁ : Equiv.Perm.IsMonotoneSwapSteps (L₁.map ι₁) := by
      rw [Equiv.Perm.isMonotoneSwapSteps_iff, List.map_map, Function.comp_def]
      exact ⟨fun g hg ↦ by obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hg; exact (hι₁ (hsw₁ τ hτ)).1,
        by rwa [List.map_congr_left fun τ hτ ↦ (hι₁ (hsw₁ τ hτ)).2]⟩
    have hm₂ : Equiv.Perm.IsMonotoneSwapSteps (L₂.map ι₂) := by
      rw [Equiv.Perm.isMonotoneSwapSteps_iff, List.map_map, Function.comp_def]
      refine ⟨fun g hg ↦ by obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hg; exact (hι₂ (hsw₂ τ hτ)).1,
        ?_⟩
      rw [(List.map_congr_left fun τ hτ ↦ (hι₂ (hsw₂ τ hτ)).2).trans List.map_map.symm]
      exact List.Pairwise.map (m + ·) (fun _ _ hab ↦ by omega) hp₂
    have hm₁₂ : Equiv.Perm.IsMonotoneSwapSteps (L₁.map ι₁ ++ L₂.map ι₂) := by
      refine Equiv.Perm.isMonotoneSwapSteps_append.mpr ⟨hm₁, hm₂, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
      obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp hg₁; obtain ⟨τ₂, hτ₂, rfl⟩ := List.mem_map.mp hg₂
      rw [(hι₁ (hsw₁ τ₁ hτ₁)).2, (hι₂ (hsw₂ τ₂ hτ₂)).2]
      have := Equiv.Perm.stanleyBianeLabel_lt_of_isSwap (hsw₁ τ₁ hτ₁); omega
    have hrot_parts : (finRotate p).partition.parts = {p} := by
      have horb : TauCeti.orbitCount (finRotate p) = 1 := by
        rw [← Equiv.Perm.contiguousCycle_zero_self,
          Equiv.Perm.orbitCount_contiguousCycle (by omega) hp]; omega
      rw [Equiv.Perm.orbitCount_eq_card_parts_partition, Multiset.card_eq_one] at horb
      obtain ⟨q, hq⟩ := horb; have hsum := (finRotate p).partition.parts_sum
      rw [hq, Multiset.sum_singleton, Fintype.card_fin] at hsum; rw [hq, hsum]
    have hps_le : ps.length ≤ ps.sum := by simpa using (List.sum_le_sum fun q hq ↦ hps' q hq)
    have hmn : m + n = (p :: ps).sum := List.sum_cons.symm
    let ψ := (finCongr hmn).permCongrHom
    have hψ_eq : ∀ τ, ψ τ = (finCongr hmn).permCongr τ := fun _ ↦ rfl
    let L₀ := L₁.map ι₁ ++ L₂.map ι₂
    obtain ⟨hsw₀, hp₀⟩ := Equiv.Perm.isMonotoneSwapSteps_iff.mp hm₁₂
    refine ⟨ψ (Equiv.Perm.finSumPerm (finRotate p) σ₂), L₀.map ψ, ?_, ?_, ?_, ?_⟩
    · rw [hψ_eq, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_finSumPerm,
        hrot_parts, hparts₂, Multiset.singleton_add, Multiset.cons_coe]
    · simp only [L₀, List.length_map, List.length_append, hlen₁, hlen₂, List.sum_cons,
        List.length_cons]; omega
    · rw [Equiv.Perm.isMonotoneSwapSteps_iff, List.map_map, Function.comp_def]
      refine ⟨fun g hg ↦ by obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hg; exact
        (stanleyBianeLabel_finCongr hmn (hsw₀ τ hτ)).1, ?_⟩
      simp_rw [hψ_eq]
      rwa [List.map_congr_left fun τ hτ ↦ (stanleyBianeLabel_finCongr hmn (hsw₀ τ hτ)).2]
    · rw [← map_list_prod ψ]; refine congrArg ψ ?_
      rw [show L₀ = L₁.map ι₁ ++ L₂.map ι₂ from rfl, List.prod_append, ← map_list_prod ι₁,
        ← map_list_prod ι₂, hprod₁, hprod₂, hι₁_eq, hι₂_eq, Equiv.Perm.finSumPerm_mul, mul_one,
        one_mul]

/-- **Existence of a geodesic monotone walk:** `0 < α.monotoneWalkCount (d - α.parts.card)`. -/
theorem monotoneWalkCount_sub_card_parts_pos {d : ℕ} (α : d.Partition) :
    0 < α.monotoneWalkCount (d - α.parts.card) := by
  let ps := α.parts.toList
  have hps_coe : (↑ps : Multiset ℕ) = α.parts := Multiset.coe_toList α.parts
  obtain ⟨σ, L, hparts, hlen, hmono, hprod⟩ := exists_monotoneSwapSteps_of_pos_list ps fun p hp ↦
    α.parts_pos (hps_coe ▸ Multiset.mem_coe.mpr hp)
  have hsum : ps.sum = d := by rw [← Multiset.sum_coe, hps_coe, α.parts_sum]
  have hlen_ps : ps.length = α.parts.card := by rw [← hps_coe]; simp
  rw [monotoneWalkCount_eq_of_parts_eq (hparts.trans hps_coe),
    Equiv.Perm.monotoneWalkCount_eq_card_walk, Fintype.card_pos_iff]
  exact ⟨(Equiv.Perm.monotoneCayleyWalkEquivSwapSteps (d - α.parts.card) 1 σ).symm
    ⟨L, by rw [hlen, hsum, hlen_ps], hmono, by simpa using hprod⟩⟩

/-- **Strict positivity of `Nat.Partition.monotoneWalkSeries`** when `0 < x` and `x(d - 1) < 1`. -/
theorem monotoneWalkSeries_pos {d : ℕ} (α : d.Partition) {x : ℝ} (hx0 : 0 < x)
    (hx : x * ((d : ℝ) - 1) < 1) : 0 < α.monotoneWalkSeries x := by
  have habs : |x| * ((d : ℝ) - 1) < 1 := by rwa [abs_of_pos hx0]
  have hsum := α.summable_monotoneWalkCount_mul_pow habs
  let r₀ := d - α.parts.card; rw [monotoneWalkSeries_def]
  exact lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr α.monotoneWalkCount_sub_card_parts_pos) (pow_pos hx0 r₀))
    (hsum.le_tsum r₀ fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le r))

/-- When `2 ≤ d` and `x ∈ (0, 1 / (d - 1))`, `0 < α.monotoneWalkSeries x`. -/
theorem monotoneWalkSeries_pos_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) (α : d.Partition) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) : 0 < α.monotoneWalkSeries x := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  exact α.monotoneWalkSeries_pos hx.1 ((lt_div_iff₀ hd1).mp hx.2)

/-- For `q : ℚ` with `0 < q` and `(q : ℝ) * ((d : ℝ) - 1) < 1`, `0 < α.monotoneWalkRatEval q`. -/
theorem monotoneWalkRatEval_pos {d : ℕ} (α : d.Partition) {q : ℚ} (hq0 : 0 < q)
    (hq : (q : ℝ) * ((d : ℝ) - 1) < 1) : 0 < α.monotoneWalkRatEval q := by
  have hq0_real : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  have habs : |(q : ℝ)| * ((d : ℝ) - 1) < 1 := by rwa [abs_of_pos hq0_real]
  refine (Rat.cast_pos (K := ℝ)).mp ?_
  rw [α.cast_monotoneWalkRatEval_eq_monotoneWalkSeries habs]
  exact α.monotoneWalkSeries_pos hq0_real hq

/-- For `q : ℚ` with `0 < q` and `(q : ℝ) * ((d : ℝ) - 1) < 1`, `α.monotoneWalkSeries (q : ℝ)` is
the cast of a strictly positive rational number. -/
theorem exists_pos_rat_monotoneWalkSeries_eq {d : ℕ} (α : d.Partition) {q : ℚ} (hq0 : 0 < q)
    (hq : (q : ℝ) * ((d : ℝ) - 1) < 1) :
    ∃ r : ℚ, 0 < r ∧ α.monotoneWalkSeries (q : ℝ) = (r : ℝ) := by
  have hq0_real : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  have habs : |(q : ℝ)| * ((d : ℝ) - 1) < 1 := by rwa [abs_of_pos hq0_real]
  exact ⟨α.monotoneWalkRatEval q, α.monotoneWalkRatEval_pos hq0 hq,
    (α.cast_monotoneWalkRatEval_eq_monotoneWalkSeries habs).symm⟩

/-! ### Sign parity and unitary Weingarten connection -/

private lemma sign_prod_isSwap {d : ℕ} :
    ∀ {L : List (Equiv.Perm (Fin d))}, (∀ τ ∈ L, τ.IsSwap) →
      Equiv.Perm.sign L.prod = (-1 : ℤˣ) ^ L.length
  | [], _ => by simp
  | τ :: L, hL => by
    rw [List.prod_cons, map_mul, (hL τ List.mem_cons_self).sign_eq,
      sign_prod_isSwap fun g hg ↦ hL g (List.mem_cons_of_mem _ hg), List.length_cons,
      pow_add, pow_one, mul_comm]

/-- Whenever `α.monotoneWalkCount r ≠ 0`, `(-1 : ℤ) ^ r = (-1 : ℤ) ^ (d - α.parts.card)`. -/
theorem neg_one_pow_eq_of_monotoneWalkCount_ne_zero {d r : ℕ} {α : d.Partition}
    (h : α.monotoneWalkCount r ≠ 0) : (-1 : ℤ) ^ r = (-1 : ℤ) ^ (d - α.parts.card) := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_eq α
  rw [monotoneWalkCount_eq_of_parts_eq hσ, Equiv.Perm.monotoneWalkCount_eq_card_walk] at h
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  obtain ⟨L, hlen, hmono, hprod⟩ := Equiv.Perm.monotoneCayleyWalkEquivSwapSteps r 1 σ w
  have hsgn₁ : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ r := by
    rw [← show L.prod = σ by simpa using hprod,
      sign_prod_isSwap (Equiv.Perm.isMonotoneSwapSteps_iff.mp hmono).1, hlen]
  have hsgn₂ : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (d - α.parts.card) := by
    rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin,
      Equiv.Perm.orbitCount_eq_card_parts_partition, hσ]
  simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
    congrArg (Units.val : ℤˣ → ℤ) (hsgn₁.symm.trans hsgn₂)

/-- **Sign parity of `Nat.Partition.monotoneWalkRatEval`.** -/
theorem monotoneWalkRatEval_neg {d : ℕ} (α : d.Partition) (q : ℚ) :
    α.monotoneWalkRatEval (-q) = (-1 : ℚ) ^ (d - α.parts.card) * α.monotoneWalkRatEval q := by
  let conjEquiv : d.Partition ≃ d.Partition :=
    { toFun := Nat.Partition.conjugate, invFun := Nat.Partition.conjugate
      left_inv := Nat.Partition.conjugate_conjugate
      right_inv := Nat.Partition.conjugate_conjugate }
  rw [monotoneWalkRatEval_def, monotoneWalkRatEval_def, Finset.mul_sum, ← conjEquiv.sum_comp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  change (TauCeti.spechtCharValue lam.conjugate α : ℚ) / (∏ c ∈
    (YoungDiagram.ofPartition lam.conjugate).cells,
    (((YoungDiagram.ofPartition lam.conjugate).hookLength c : ℚ) *
      (1 - (YoungDiagram.cellContent c : ℚ) * (-q)))) = _
  have hchar : (TauCeti.spechtCharValue lam.conjugate α : ℚ) =
      (-1 : ℚ) ^ (d - α.parts.card) * (TauCeti.spechtCharValue lam α : ℚ) := by
    have hle : α.parts.card ≤ d := α.card_parts_le
    have hpow : (-1 : ℚ) ^ (d + α.parts.card) = (-1 : ℚ) ^ (d - α.parts.card) := by
      rw [show d + α.parts.card = d - α.parts.card + 2 * α.parts.card by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hc : (TauCeti.spechtCharValue lam.conjugate α : ℚ) =
        (-1 : ℚ) ^ (d + α.parts.card) * (TauCeti.spechtCharValue lam α : ℚ) := by
      exact_mod_cast TauCeti.spechtCharValue_conjugate lam α
    rw [hc, hpow]
  have hdenom : (∏ c ∈ (YoungDiagram.ofPartition lam.conjugate).cells,
      (((YoungDiagram.ofPartition lam.conjugate).hookLength c : ℚ) *
        (1 - (YoungDiagram.cellContent c : ℚ) * (-q)))) =
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (((YoungDiagram.ofPartition lam).hookLength c : ℚ) *
          (1 - (YoungDiagram.cellContent c : ℚ) * q)) := by
    rw [YoungDiagram.ofPartition_conjugate]
    refine Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp) fun c _ ↦ ?_
    simp only [Equiv.prodComm_apply, YoungDiagram.hookLength_transpose]
    have hc := congrArg (Int.cast : ℤ → ℚ) (YoungDiagram.cellContent_swap c)
    rw [Int.cast_neg] at hc; rw [show (YoungDiagram.cellContent c : ℚ) =
      -(YoungDiagram.cellContent c.swap : ℚ) by linarith]; ring
  rw [hchar, hdenom, mul_div_assoc]

/-- **Sign parity of `Nat.Partition.monotoneWalkSeries`** on `|x|(d - 1) < 1`. -/
theorem monotoneWalkSeries_neg {d : ℕ} (α : d.Partition) {x : ℝ} (hx : |x| * ((d : ℝ) - 1) < 1) :
    α.monotoneWalkSeries (-x) = (-1 : ℝ) ^ (d - α.parts.card) * α.monotoneWalkSeries x := by
  have hx_neg : |-x| * ((d : ℝ) - 1) < 1 := by rwa [abs_neg]
  have hsum_pos := (α.summable_monotoneWalkCount_mul_pow hx).hasSum
  have hsum_neg := (α.summable_monotoneWalkCount_mul_pow hx_neg).hasSum
  have hterm : (fun r : ℕ ↦ (α.monotoneWalkCount r : ℝ) * (-x) ^ r) =
      fun r : ℕ ↦ (-1 : ℝ) ^ (d - α.parts.card) * ((α.monotoneWalkCount r : ℝ) * x ^ r) := by
    funext r; by_cases h0 : α.monotoneWalkCount r = 0; · simp [h0]
    have hp : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (d - α.parts.card) := by
      exact_mod_cast neg_one_pow_eq_of_monotoneWalkCount_ne_zero h0
    rw [neg_eq_neg_one_mul x, mul_pow, hp]; ring
  rw [monotoneWalkSeries_def, monotoneWalkSeries_def]
  exact hsum_neg.unique (hterm ▸ hsum_pos.mul_left ((-1 : ℝ) ^ (d - α.parts.card)))

end Nat.Partition
