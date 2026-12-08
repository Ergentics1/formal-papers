module

public import PaperLib.Dynamics.Homeostasis.MultipleInput
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Multiset.Lattice

/-!
# MISO Core Cancellation, Vector Determinants, and Pleiotropic Classification

This module develops MISO core cancellation and unique-factorization decomposition of the formal
MISO vector determinant into pleiotropic and coincidental homeostasis factors:

1. **MISO core cancellation**:
   `Dynamics.misoCoreVertexSet`, `Dynamics.mem_misoCoreVertexSet_output_of_nonempty`,
   `Dynamics.mem_misoCoreVertexSet_input_of_isDownstream`,
   `Dynamics.det_generalizedHomeostasisMatrix_eq_zero_of_misoCoreVertexSet_empty`,
   `Dynamics.core_reduction_det_miso`, and
   `Dynamics.det_generalizedHomeostasisMatrix_eq_zero_iff_core`.
2. **Formal MISO vector determinant and UFD factorization**:
   `Dynamics.FormalMISOEntryVar`, `Dynamics.formalMISOJacobian`,
   `Dynamics.formalMISOInputSensitivity`, `Dynamics.misoVectorDet`,
   `Dynamics.misoVectorDet_eq_zero_of_empty`, `Dynamics.misoVectorDet_ne_zero_of_nonempty`,
   `Dynamics.exists_pleiotropic_coincidental_factors_misoVectorDet`,
   `Dynamics.misoVectorDet_eval_eq_zero_iff_pleiotropic_or_coincidental`,
   `Dynamics.misoEvalVal`, and `Dynamics.fderiv_output_eq_zero_iff_pleiotropic_or_coincidental`.
3. **2-input / 2-parameter non-vacuity witnesses**:
   `Dynamics.misoWitnessDigraph`, `Dynamics.misoWitnessInputs`, `Dynamics.misoWitnessSupports`,
   `Dynamics.misoWitness_pleiotropic_and_coincidental_factors`,
   `Dynamics.misoPleiotropicWitness_admissible_stable_and_homeostatic`, and
   `Dynamics.misoCoincidentalWitness_admissible_stable_and_homeostatic`.

## Main declarations

- `Dynamics.misoCoreVertexSet`, `Dynamics.mem_misoCoreVertexSet_output_of_nonempty`,
  `Dynamics.mem_misoCoreVertexSet_input_of_isDownstream`,
  `Dynamics.det_generalizedHomeostasisMatrix_eq_zero_of_misoCoreVertexSet_empty`,
  `Dynamics.core_reduction_det_miso`, `Dynamics.det_generalizedHomeostasisMatrix_eq_zero_iff_core`
- `Dynamics.FormalMISOEntryVar`, `Dynamics.formalMISOJacobian`,
  `Dynamics.formalMISOInputSensitivity`, `Dynamics.misoVectorDet`,
  `Dynamics.misoVectorDet_eq_zero_of_empty`, `Dynamics.misoVectorDet_ne_zero_of_nonempty`,
  `Dynamics.exists_pleiotropic_coincidental_factors_misoVectorDet`,
  `Dynamics.misoVectorDet_eval_eq_zero_iff_pleiotropic_or_coincidental`, `Dynamics.misoEvalVal`,
  `Dynamics.fderiv_output_eq_zero_iff_pleiotropic_or_coincidental`
- `Dynamics.misoWitnessDigraph`, `Dynamics.misoWitnessInputs`, `Dynamics.misoWitnessSupports`,
  `Dynamics.misoWitness_pleiotropic_and_coincidental_factors`,
  `Dynamics.misoPleiotropicWitness_admissible_stable_and_homeostatic`,
  `Dynamics.misoCoincidentalWitness_admissible_stable_and_homeostatic`
-/

@[expose] public section

open Filter Finset Function Matrix Relation
open scoped Topology

namespace Dynamics

private noncomputable def coordProj (W : Type*) (w : W) :
    EuclideanSpace ℝ W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : W ↦ ℝ) w

section MISOZeroSet
variable {V InIdx ParamIdx : Type*}

/-- Parameter-specialized core vertex set `V_{c, M}` of vertices downstream from `ι m` for some
`m ∈ S` and upstream from `o`. -/
def misoCoreVertexSet (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V) : Set V :=
  {v : V | (∃ m ∈ S, IsDownstream G (ι m) v) ∧ IsUpstream G o v}

/-- Definitional unfolding of `Dynamics.misoCoreVertexSet`. -/
lemma misoCoreVertexSet_def (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V) :
    misoCoreVertexSet G ι S o =
      {v : V | (∃ m ∈ S, IsDownstream G (ι m) v) ∧ IsUpstream G o v} := rfl

/-- Membership characterization for `Dynamics.misoCoreVertexSet`. -/
@[simp, grind =] theorem mem_misoCoreVertexSet {G : Digraph V} {ι : InIdx → V}
    {S : Set InIdx} {o v : V} :
    v ∈ misoCoreVertexSet G ι S o ↔
      (∃ m ∈ S, IsDownstream G (ι m) v) ∧ IsUpstream G o v := .rfl

/-- If `misoCoreVertexSet G ι S o` is nonempty, then `o ∈ misoCoreVertexSet G ι S o`. -/
theorem mem_misoCoreVertexSet_output_of_nonempty {G : Digraph V} {ι : InIdx → V}
    {S : Set InIdx} {o : V} (h : (misoCoreVertexSet G ι S o).Nonempty) :
    o ∈ misoCoreVertexSet G ι S o := by
  obtain ⟨v, ⟨m, hm, hmv⟩, hvo⟩ := h
  exact ⟨⟨m, hm, hmv.trans hvo⟩, isUpstream_refl G o⟩

/-- If `m ∈ S` and `IsDownstream G (ι m) o`, then `ι m ∈ misoCoreVertexSet G ι S o`. -/
theorem mem_misoCoreVertexSet_input_of_isDownstream {G : Digraph V} {ι : InIdx → V}
    {S : Set InIdx} {o : V} {m : InIdx} (hm : m ∈ S) (hdown : IsDownstream G (ι m) o) :
    ι m ∈ misoCoreVertexSet G ι S o :=
  ⟨⟨m, hm, isDownstream_refl G (ι m)⟩, hdown⟩

private lemma isDownstream_augmentedDigraph_of_chain
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (v : V) :
    ∀ L : List (Option V), ∀ u : V,
      L.IsChain (augmentedDigraph G (fun m : S ↦ ι m.1)).Adj →
      L.head? = some (some u) → L.getLast? = some (some v) → IsDownstream G u v := by
  let ιS : S → V := fun m ↦ ι m.1
  intro L
  induction L with
  | nil => intro _ _ h0; simp at h0
  | cons a t ih =>
    intro u hch hhd hlt
    obtain rfl : a = some u := Option.some.inj hhd
    cases t with
    | nil =>
      obtain rfl : u = v := Option.some.inj (Option.some.inj hlt)
      exact isDownstream_refl G u
    | cons b rest =>
      rw [List.isChain_cons_cons] at hch
      rcases b with _ | w
      · exact False.elim ((augmentedDigraph_adj_some_none G ιS u).mp hch.1)
      · exact (isDownstream_of_adj ((augmentedDigraph_adj_some_some G ιS u w).mp hch.1)).trans
          (ih w hch.2 rfl (by simpa [List.getLast?_cons_cons] using hlt))

private lemma isDownstream_augmentedDigraph_some_iff
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (u v : V) :
    IsDownstream (augmentedDigraph G (fun m : S ↦ ι m.1)) (some u) (some v) ↔
      IsDownstream G u v := by
  let ιS : S → V := fun m ↦ ι m.1
  refine ⟨fun h ↦ ?_, fun h ↦ h.lift some fun _ _ hadj ↦
    (augmentedDigraph_adj_some_some G ιS _ _).mpr hadj⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  exact isDownstream_augmentedDigraph_of_chain G ι S v p.vertices u (Digraph.isChain_vertices p)
    (@Quiver.Path.vertices_head? _ ⟨(augmentedDigraph G ιS).AdjHom⟩ (some u) (some v) p)
    p.vertices_getLast?

private lemma isDownstream_augmentedDigraph_sub_iff
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (v : V) :
    IsDownstream (augmentedDigraph G (fun m : S ↦ ι m.1)) none (some v) ↔
      ∃ m ∈ S, IsDownstream G (ι m) v := by
  let ιS : S → V := fun m ↦ ι m.1
  constructor
  · intro h
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
    have haux : ∀ L : List (Option V),
        L.IsChain (augmentedDigraph G ιS).Adj →
        L.head? = some none → L.getLast? = some (some v) →
        ∃ m ∈ S, IsDownstream G (ι m) v := by
      intro L
      induction L with
      | nil => intro _ h0; simp at h0
      | cons x t ih =>
        intro hch' hhd' hlt'
        obtain rfl : x = none := Option.some.inj hhd'
        cases t with
        | nil => simp at hlt'
        | cons y rest =>
          rw [List.isChain_cons_cons] at hch'
          rcases y with _ | u
          · exact ih hch'.2 rfl (by simpa [List.getLast?_cons_cons] using hlt')
          · obtain ⟨⟨m, hm⟩, rfl⟩ := (augmentedDigraph_adj_none_some G ιS u).mp hch'.1
            exact ⟨m, hm, isDownstream_augmentedDigraph_of_chain G ι S v
              (some (ι m) :: rest) (ι m) hch'.2 rfl hlt'⟩
    exact haux p.vertices (Digraph.isChain_vertices p)
      (@Quiver.Path.vertices_head? _ ⟨(augmentedDigraph G ιS).AdjHom⟩ none (some v) p)
      p.vertices_getLast?
  · rintro ⟨m, hm, hmv⟩
    exact (isDownstream_of_adj
      ((augmentedDigraph_adj_none_some G ιS (ι m)).mpr ⟨⟨m, hm⟩, rfl⟩)).trans
      ((isDownstream_augmentedDigraph_some_iff G ι S (ι m) v).mpr hmv)

private lemma isMatrixCompatible_augmentedJacobian {R : Type*} [CommRing R]
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (J : Matrix V V R) (a : R) (b : V → R)
    (hComp : IsMatrixCompatible G J) (hb : ∀ v : V, v ∉ ι '' S → b v = 0) :
    IsMatrixCompatible (augmentedDigraph G (fun m : S ↦ ι m.1)) (augmentedJacobian J a b) := by
  let ιS : S → V := fun m ↦ ι m.1
  intro r c hne hnadj
  rcases r with _ | i <;> rcases c with _ | j
  · exact absurd rfl hne
  · exact augmentedJacobian_apply_none_some J a b j
  · rw [augmentedJacobian_apply_some_none]
    exact hb i fun ⟨m, hm, hmi⟩ ↦
      hnadj ((augmentedDigraph_adj_none_some G ιS i).mpr ⟨⟨m, hm⟩, hmi⟩)
  · rw [augmentedJacobian_apply_some_some]
    exact hComp i j (fun h ↦ hne (congrArg some h))
      (fun h ↦ hnadj ((augmentedDigraph_adj_some_some G ιS j i).mpr h))

/-- **Core cancellation (empty case)**: if `misoCoreVertexSet G ι S o = ∅`, then for any matrix
`J` compatible with `G` and any `b` supported on `ι '' S`,
`(generalizedHomeostasisMatrix J b o).det = 0`. -/
theorem det_generalizedHomeostasisMatrix_eq_zero_of_misoCoreVertexSet_empty {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V) (J : Matrix V V R) (b : V → R)
    (hComp : IsMatrixCompatible G J) (hb : ∀ v : V, v ∉ ι '' S → b v = 0)
    (hEmpty : misoCoreVertexSet G ι S o = ∅) :
    (generalizedHomeostasisMatrix J b o).det = 0 := by
  classical
  let ιS : S → V := fun m ↦ ι m.1
  let Gaug := augmentedDigraph G ιS
  have hNotDown : ¬ IsDownstream Gaug none (some o) := by
    intro hdown
    rw [isDownstream_augmentedDigraph_sub_iff] at hdown
    have ho : o ∈ misoCoreVertexSet G ι S o := ⟨hdown, isUpstream_refl G o⟩
    rw [hEmpty] at ho; exact ho
  have hFdet0 := det_formalHomeostasisMatrix_eq_zero_of_not_isDownstream hNotDown
  let Jaug : Matrix (Option V) (Option V) R := augmentedJacobian J (0 : R) b
  have hCompAug := isMatrixCompatible_augmentedJacobian G ι S J (0 : R) b hComp hb
  let φ : FormalEntryVar Gaug → R := fun e ↦ Jaug e.1.1 e.1.2
  let ev : MvPolynomial (FormalEntryVar Gaug) ℤ →+* R :=
    { toFun := MvPolynomial.eval₂ (Int.castRingHom R) φ
      map_one' := MvPolynomial.eval₂_one (Int.castRingHom R) φ
      map_mul' := fun p q ↦ MvPolynomial.eval₂_mul (Int.castRingHom R) φ
      map_zero' := MvPolynomial.eval₂_zero (Int.castRingHom R) φ
      map_add' := fun p q ↦ MvPolynomial.eval₂_add (Int.castRingHom R) φ }
  have hmap : ev.mapMatrix (formalJacobian Gaug) = Jaug := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, ev]
    by_cases h : r = c ∨ Gaug.Adj c r
    · rw [formalJacobian_apply_pos Gaug h, MvPolynomial.eval₂_X]
    · rw [formalJacobian_apply_neg Gaug h, MvPolynomial.eval₂_zero]
      push Not at h; exact (hCompAug r c h.1.symm h.2).symm
  have hAugDet0 : (sisoHomeostasisMatrix Jaug none (some o)).det = 0 := by
    have hsub : sisoHomeostasisMatrix Jaug none (some o) =
        ev.mapMatrix (sisoHomeostasisMatrix (formalJacobian Gaug) none (some o)) := by
      rw [← hmap]; ext r c; simp
    rw [hsub, ← RingHom.map_det, hFdet0, map_zero]
  rw [← neg_eq_zero, ← det_sisoHomeostasisMatrix_augmentedJacobian J (0 : R) b o]
  exact hAugDet0

private lemma det_submatrix_two_blocks_equiv {Idx A B R : Type*}
    [CommRing R] [Fintype Idx] [DecidableEq Idx] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (M : Matrix Idx Idx R) (p : Idx → Prop)
    (eA : A ≃ {x : Idx // p x}) (eB : B ≃ {x : Idx // ¬ p x})
    (hZero : ∀ u v : Idx, p u → ¬ p v → M u v = 0) :
    M.det =
      (M.submatrix (Subtype.val ∘ eA) (Subtype.val ∘ eA)).det *
        (M.submatrix (Subtype.val ∘ eB) (Subtype.val ∘ eB)).det := by
  classical
  let blk : Idx → Fin 2 := fun x ↦ if p x then 0 else 1
  have hAcyc : (blockDependencyDigraph M blk blk).IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_linearOrder]
    refine ⟨OrderDual.instLinearOrder (Fin 2), fun b₁ b₂ hadj ↦ ?_⟩
    obtain ⟨hne, u, v, rfl, rfl, hM⟩ := hadj
    dsimp only [blk] at hne ⊢
    by_cases hu : p u <;> by_cases hv : p v
    · simp [hu, hv] at hne
    · exact False.elim (hM (hZero u v hu hv))
    · simp only [hu, ↓reduceIte, hv]; decide
    · simp [hu, hv] at hne
  have hprod := det_eq_prod_blocks_of_isAcyclic M blk hAcyc
  rw [hprod, Fin.prod_univ_two]
  let e0 : A ≃ {r : Idx // blk r = 0} :=
    eA.trans (Equiv.subtypeEquivRight fun x ↦ by dsimp only [blk]; split_ifs <;> simp_all)
  let e1 : B ≃ {r : Idx // blk r = 1} :=
    eB.trans (Equiv.subtypeEquivRight fun x ↦ by dsimp only [blk]; split_ifs <;> simp_all)
  rw [← Matrix.det_submatrix_equiv_self e0, ← Matrix.det_submatrix_equiv_self e1]
  rfl

private lemma det_sisoHomeostasisMatrix_congr {W₁ W₂ R : Type*}
    [CommRing R] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (e : W₁ ≃ W₂) (M : Matrix W₂ W₂ R) (ι₁ o₁ : W₁) :
    (sisoHomeostasisMatrix (M.submatrix e e) ι₁ o₁).det =
      (sisoHomeostasisMatrix M (e ι₁) (e o₁)).det := by
  let eSub : {w : W₁ // w ≠ ι₁} ≃ {w : W₂ // w ≠ e ι₁} :=
    Equiv.subtypeEquiv e (fun _ ↦ e.injective.ne_iff.symm)
  rw [← Matrix.det_submatrix_equiv_self eSub.symm]
  refine congrArg Matrix.det ?_
  ext r c
  simp only [Matrix.submatrix_apply, sisoHomeostasisMatrix_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, eSub]
  have hr : e (e.symm r.1) = r.1 := e.apply_symm_apply r.1
  rw [hr]
  refine congrArg (M r.1) ?_
  rcases eq_or_ne (e.symm c.1) ι₁ with h1 | h1
  · have hc1 : c.1 = e ι₁ := e.symm_apply_eq.mp h1
    rw [h1, hc1, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · rcases eq_or_ne (e.symm c.1) o₁ with h2 | h2
    · have hc2 : c.1 = e o₁ := e.symm_apply_eq.mp h2
      rw [h2, hc2, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (e.symm_apply_eq.mpr h))
          (fun h ↦ h2 (e.symm_apply_eq.mpr h)), e.apply_symm_apply]

private lemma augmented_core_siso_det {R : Type*}
    [CommRing R] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V)
    (J : Matrix V V R) (b : V → R)
    (hDownAug : IsDownstream (augmentedDigraph G (fun m : S ↦ ι m.1)) none (some o))
    [Fintype (coreVertexSet (augmentedDigraph G (fun m : S ↦ ι m.1)) none (some o))]
    [Fintype (misoCoreVertexSet G ι S o)] :
    let ιS : S → V := fun m ↦ ι m.1
    let Gaug := augmentedDigraph G ιS
    let Jaug : Matrix (Option V) (Option V) R := augmentedJacobian J (0 : R) b
    let Vc := misoCoreVertexSet G ι S o
    let JVc : Matrix Vc Vc R := J.submatrix Subtype.val Subtype.val
    let oc : Vc := ⟨o, by
      have h := hDownAug
      rw [isDownstream_augmentedDigraph_sub_iff] at h
      exact ⟨h, isUpstream_refl G o⟩⟩
    (sisoHomeostasisMatrix
      (Jaug.submatrix (Subtype.val : coreVertexSet Gaug none (some o) → Option V) Subtype.val)
      ⟨none, ReflTransGen.refl, hDownAug⟩
      ⟨some o, hDownAug, ReflTransGen.refl⟩).det =
      - (generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc).det := by
  classical
  intro ιS Gaug Jaug Vc JVc oc
  let eAugC : Option Vc ≃ coreVertexSet Gaug none (some o) :=
    { toFun := fun r ↦ match r with
        | none => ⟨none, isDownstream_refl Gaug none, hDownAug⟩
        | some v => ⟨some v.1,
            (isDownstream_augmentedDigraph_sub_iff G ι S v.1).mpr v.2.1,
            (isDownstream_augmentedDigraph_some_iff G ι S v.1 o).mpr v.2.2⟩
      invFun := fun w ↦ match w with
        | ⟨none, _⟩ => none
        | ⟨some v, hw⟩ => some ⟨v,
            (isDownstream_augmentedDigraph_sub_iff G ι S v).mp hw.1,
            (isDownstream_augmentedDigraph_some_iff G ι S v o).mp hw.2⟩
      left_inv := fun w ↦ by rcases w with _ | ⟨v, hv⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨_ | v, hw⟩ <;> rfl }
  have hMatAugC :
      (Jaug.submatrix (Subtype.val : coreVertexSet Gaug none (some o) → Option V)
        Subtype.val).submatrix eAugC eAugC =
        augmentedJacobian JVc (0 : R) (b ∘ Subtype.val) := by
    ext r c; rcases r with _ | ⟨i, hi⟩ <;> rcases c with _ | ⟨j, hj⟩ <;> rfl
  have hcongr := det_sisoHomeostasisMatrix_congr eAugC
    (Jaug.submatrix (Subtype.val : coreVertexSet Gaug none (some o) → Option V) Subtype.val)
    none (some oc)
  have hnone_eq : eAugC none = ⟨none, ReflTransGen.refl, hDownAug⟩ := rfl
  have hoc_eq : eAugC (some oc) = ⟨some o, hDownAug, ReflTransGen.refl⟩ := rfl
  rw [hnone_eq, hoc_eq, hMatAugC, det_sisoHomeostasisMatrix_augmentedJacobian] at hcongr
  exact hcongr.symm

/-- **Core cancellation (nonempty case)**: when `V_c := misoCoreVertexSet G ι S o` is nonempty,
`W := {v : V | v ∉ V_c}` partitions block-triangularly into `V₁` and `V₃` with
`det(J_W) = det(J_{V₁}) * det(J_{V₃})`, `det(J) = det(J_W) * det(J_{V_c})`, and
`det(generalizedHomeostasisMatrix J b o) = ± det(J_W) *
det(generalizedHomeostasisMatrix J_{V_c} b|_{V_c} o_c)`. -/
theorem core_reduction_det_miso {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V) (J : Matrix V V R) (b : V → R)
    (hComp : IsMatrixCompatible G J) (hb : ∀ v : V, v ∉ ι '' S → b v = 0)
    (hNonempty : (misoCoreVertexSet G ι S o).Nonempty)
    [Fintype (misoCoreVertexSet G ι S o)]
    [Fintype {v : V | v ∉ misoCoreVertexSet G ι S o}]
    [Fintype {v : V | IsUpstream G o v ∧ ¬ (∃ m ∈ S, IsDownstream G (ι m) v)}]
    [Fintype {v : V | ¬ IsUpstream G o v}] :
    let Vc := misoCoreVertexSet G ι S o
    let W := {v : V | v ∉ Vc}
    let V₁ := {v : V | IsUpstream G o v ∧ ¬ (∃ m ∈ S, IsDownstream G (ι m) v)}
    let V₃ := {v : V | ¬ IsUpstream G o v}
    let JW := J.submatrix (Subtype.val : W → V) Subtype.val
    let JV₁ := J.submatrix (Subtype.val : V₁ → V) Subtype.val
    let JV₃ := J.submatrix (Subtype.val : V₃ → V) Subtype.val
    let JVc := J.submatrix (Subtype.val : Vc → V) Subtype.val
    let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩
    JW.det = JV₁.det * JV₃.det ∧
    J.det = JW.det * JVc.det ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (generalizedHomeostasisMatrix J b o).det =
        ε * JW.det * (generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc).det) := by
  classical
  intro Vc W V₁ V₃ JW JV₁ JV₃ JVc oc
  let A₁ := {v : V | ¬ (∃ m ∈ S, IsDownstream G (ι m) v)}
  let A₃ := {v : V | (∃ m ∈ S, IsDownstream G (ι m) v) ∧ ¬ IsUpstream G o v}
  let JA₁ : Matrix A₁ A₁ R := J.submatrix Subtype.val Subtype.val
  let JA₃ : Matrix A₃ A₃ R := J.submatrix Subtype.val Subtype.val
  have hUpClosed : ∀ u v : V, IsUpstream G o u → ¬ IsUpstream G o v → J u v = 0 :=
    fun u v hu hv ↦ by
      have huv : v ≠ u := fun h ↦ hv (h ▸ hu)
      by_contra hnz
      have hadj : G.Adj v u := by by_contra hn; exact hnz (hComp u v huv hn)
      exact hv (ReflTransGen.trans (isUpstream_of_adj hadj) hu)
  have hDownClosed : ∀ u v : V, ¬ (∃ m ∈ S, IsDownstream G (ι m) u) →
      ¬ ¬ (∃ m ∈ S, IsDownstream G (ι m) v) → J u v = 0 := fun u v hu hv ↦ by
    have huv : v ≠ u := fun h ↦ hv (h ▸ hu)
    by_contra hnz
    have hadj : G.Adj v u := by by_contra hn; exact hnz (hComp u v huv hn)
    obtain ⟨m, hm, hmv⟩ := not_not.mp hv
    exact hu ⟨m, hm, hmv.trans (isDownstream_of_adj hadj)⟩
  let eW1 : V₁ ≃ {v : W // IsUpstream G o v.1} :=
    { toFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2.2 h.1⟩, v.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, fun hd ↦ x.1.2 ⟨hd, x.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eW3 : V₃ ≃ {v : W // ¬ IsUpstream G o v.1} :=
    { toFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2 h.2⟩, v.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hJW13 : JW.det = JV₁.det * JV₃.det :=
    det_submatrix_two_blocks_equiv JW (fun v : W ↦ IsUpstream G o v.1) eW1 eW3
      (fun u v hu hv ↦ hUpClosed u.1 v.1 hu hv)
  let eWA1 : A₁ ≃ {v : W // ¬ (∃ m ∈ S, IsDownstream G (ι m) v.1)} :=
    { toFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2 h.1⟩, v.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eWA3 : A₃ ≃ {v : W // ¬ ¬ (∃ m ∈ S, IsDownstream G (ι m) v.1)} :=
    { toFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2.2 h.2⟩, not_not.mpr v.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, not_not.mp x.2, fun hu ↦ x.1.2 ⟨not_not.mp x.2, hu⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hJWA : JW.det = JA₁.det * JA₃.det :=
    det_submatrix_two_blocks_equiv JW (fun v : W ↦ ¬ (∃ m ∈ S, IsDownstream G (ι m) v.1)) eWA1 eWA3
      (fun u v hu hv ↦ hDownClosed u.1 v.1 hu hv)
  let ιS : S → V := fun m ↦ ι m.1
  let Gaug := augmentedDigraph G ιS
  let Jaug : Matrix (Option V) (Option V) R := augmentedJacobian J (0 : R) b
  have hCompAug := isMatrixCompatible_augmentedJacobian G ι S J (0 : R) b hComp hb
  have hDownAug : IsDownstream Gaug none (some o) := by
    rw [isDownstream_augmentedDigraph_sub_iff]
    exact (mem_misoCoreVertexSet_output_of_nonempty hNonempty).1
  obtain ⟨_, hHaug_det⟩ := core_reduction_det_siso Gaug Jaug none (some o) hCompAug
  obtain ⟨ε₀, hε₀, hHaug_eq⟩ := hHaug_det hDownAug
  let eAug1 : {w : Option V | ¬ IsDownstream Gaug none w} ≃ A₁ :=
    { toFun := fun w ↦ match w with
        | ⟨none, hw⟩ => False.elim (hw (isDownstream_refl Gaug none))
        | ⟨some v, hw⟩ => ⟨v, fun hd ↦ hw ((isDownstream_augmentedDigraph_sub_iff G ι S v).mpr hd)⟩
      invFun := fun v ↦ ⟨some v.1, fun hd ↦
        v.2 ((isDownstream_augmentedDigraph_sub_iff G ι S v.1).mp hd)⟩
      left_inv := fun w ↦ by
        rcases w with ⟨_ | v, hw⟩
        · exact False.elim (hw (isDownstream_refl Gaug none))
        · rfl
      right_inv := fun _ ↦ rfl }
  let eAug3 : {w : Option V | IsDownstream Gaug none w ∧ ¬ IsUpstream Gaug (some o) w} ≃ A₃ :=
    { toFun := fun w ↦ match w with
        | ⟨none, hw⟩ => False.elim (hw.2 hDownAug)
        | ⟨some v, hw⟩ => ⟨v, (isDownstream_augmentedDigraph_sub_iff G ι S v).mp hw.1,
            fun hu ↦ hw.2 ((isDownstream_augmentedDigraph_some_iff G ι S v o).mpr hu)⟩
      invFun := fun v ↦ ⟨some v.1, (isDownstream_augmentedDigraph_sub_iff G ι S v.1).mpr v.2.1,
        fun hu ↦ v.2.2 ((isDownstream_augmentedDigraph_some_iff G ι S v.1 o).mp hu)⟩
      left_inv := fun w ↦ by rcases w with ⟨_ | v, hw⟩; exacts [False.elim (hw.2 hDownAug), rfl]
      right_inv := fun _ ↦ rfl }
  have hDetAug1 :
      (Jaug.submatrix (Subtype.val : {w | ¬ IsDownstream Gaug none w} → Option V)
        Subtype.val).det = JA₁.det := by
    rw [← Matrix.det_submatrix_equiv_self eAug1.symm]; congr 1
  have hDetAug3 :
      (Jaug.submatrix
        (Subtype.val : {w | IsDownstream Gaug none w ∧ ¬ IsUpstream Gaug (some o) w} → Option V)
        Subtype.val).det = JA₃.det := by
    rw [← Matrix.det_submatrix_equiv_self eAug3.symm]; congr 1
  have hDetAugC := augmented_core_siso_det G ι S o J b hDownAug
  have hJ_eq : J.det = JW.det * JVc.det := by
    have hA1 : J.det = JA₁.det * (J.submatrix (Subtype.val : {v : V // ¬ (v ∈ A₁)} → V)
        Subtype.val).det :=
      det_submatrix_two_blocks_equiv J (fun v : V ↦ v ∈ A₁) (Equiv.refl _) (Equiv.refl _)
        hDownClosed
    let JnotA1 : Matrix {v : V // ¬ (v ∈ A₁)} {v : V // ¬ (v ∈ A₁)} R :=
      J.submatrix Subtype.val Subtype.val
    let eC : Vc ≃ {x : {v : V // ¬ (v ∈ A₁)} // IsUpstream G o x.1} :=
      { toFun := fun v ↦ ⟨⟨v.1, not_not.mpr v.2.1⟩, v.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, not_not.mp x.1.2, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let e3 : A₃ ≃ {x : {v : V // ¬ (v ∈ A₁)} // ¬ IsUpstream G o x.1} :=
      { toFun := fun v ↦ ⟨⟨v.1, not_not.mpr v.2.1⟩, v.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, not_not.mp x.1.2, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hA2 : JnotA1.det = JVc.det * JA₃.det :=
      det_submatrix_two_blocks_equiv JnotA1 (fun x ↦ IsUpstream G o x.1) eC e3
        (fun u v hu hv ↦ hUpClosed u.1 v.1 hu hv)
    rw [hA1, hA2, hJWA]; ring
  refine ⟨hJW13, hJ_eq, ε₀, hε₀, ?_⟩
  have hgen : (generalizedHomeostasisMatrix J b o).det =
      - (sisoHomeostasisMatrix Jaug none (some o)).det := by
    rw [det_sisoHomeostasisMatrix_augmentedJacobian, neg_neg]
  rw [hgen, hHaug_eq, hDetAug1, hDetAug3, hDetAugC, hJWA]; ring

/-- At a linearly stable equilibrium (`IsLinearlyStableMatrix J`), `det(J_{W_M}) ≠ 0`, so
`det(generalizedHomeostasisMatrix J b o) = 0` iff
`det(generalizedHomeostasisMatrix J_{V_{c, M}} b|_{V_{c, M}} o_c) = 0`. -/
theorem det_generalizedHomeostasisMatrix_eq_zero_iff_core
    [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : Set InIdx) (o : V) (J : Matrix V V ℝ) (b : V → ℝ)
    (hComp : IsMatrixCompatible G J) (hStab : IsLinearlyStableMatrix J)
    (hb : ∀ v : V, v ∉ ι '' S → b v = 0) (hNonempty : (misoCoreVertexSet G ι S o).Nonempty)
    [Fintype (misoCoreVertexSet G ι S o)] :
    let Vc := misoCoreVertexSet G ι S o
    let JVc := J.submatrix (Subtype.val : Vc → V) Subtype.val
    let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩
    (generalizedHomeostasisMatrix J b o).det = 0 ↔
      (generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc).det = 0 := by
  classical
  intro Vc JVc oc
  obtain ⟨_, hJ_eq, ε, hε, hfac⟩ := core_reduction_det_miso G ι S o J b hComp hb hNonempty
  have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  have hWdet : (J.submatrix (Subtype.val : {v : V | v ∉ Vc} → V) Subtype.val).det ≠ 0 :=
    left_ne_zero_of_mul (hJ_eq ▸ hJdet)
  have hε0 : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right hε0, or_iff_right hWdet]

/-- Index type for nonzero formal entries of `(G, ι, S)`: spatial coupling indeterminates
`Sum.inl e` (`e : FormalEntryVar G`) and input sensitivity indeterminates `Sum.inr ⟨(M, j), hj⟩`. -/
abbrev FormalMISOEntryVar (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) : Type _ :=
  FormalEntryVar G ⊕ {p : ParamIdx × V // p.2 ∈ ι '' S p.1}

/-- Definitional unfolding of `Dynamics.FormalMISOEntryVar`. -/
lemma formalMISOEntryVar_def (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) :
    FormalMISOEntryVar G ι S =
      (FormalEntryVar G ⊕ {p : ParamIdx × V // p.2 ∈ ι '' S p.1}) := rfl

/-- Formal spatial Jacobian matrix over `MvPolynomial (FormalMISOEntryVar G ι S) ℤ`. -/
noncomputable def formalMISOJacobian [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) :
    Matrix V V (MvPolynomial (FormalMISOEntryVar G ι S) ℤ) :=
  (formalJacobian G).map (MvPolynomial.rename Sum.inl)

/-- Definitional unfolding of `Dynamics.formalMISOJacobian`. -/
lemma formalMISOJacobian_def [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) :
    formalMISOJacobian G ι S = (formalJacobian G).map (MvPolynomial.rename Sum.inl) := rfl

/-- Entry formula for `Dynamics.formalMISOJacobian` when `i = j ∨ G.Adj j i`. -/
@[simp, grind =] theorem formalMISOJacobian_apply_pos [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    {i j : V} (h : i = j ∨ G.Adj j i) :
    formalMISOJacobian G ι S i j = MvPolynomial.X (Sum.inl ⟨(i, j), h⟩) := by
  simp [formalMISOJacobian, formalJacobian_apply_pos G h]

/-- Entry formula for `Dynamics.formalMISOJacobian` when `¬ (i = j ∨ G.Adj j i)`. -/
@[simp, grind =] theorem formalMISOJacobian_apply_neg [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    {i j : V} (h : ¬ (i = j ∨ G.Adj j i)) :
    formalMISOJacobian G ι S i j = 0 := by
  simp [formalMISOJacobian, formalJacobian_apply_neg G h]

/-- Formal `M`-th parameter sensitivity vector over `MvPolynomial (FormalMISOEntryVar G ι S) ℤ`. -/
noncomputable def formalMISOInputSensitivity
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (M : ParamIdx) :
    V → MvPolynomial (FormalMISOEntryVar G ι S) ℤ := by
  classical
  exact fun j ↦ if hj : j ∈ ι '' S M then MvPolynomial.X (Sum.inr ⟨(M, j), hj⟩) else 0

/-- Definitional unfolding of `Dynamics.formalMISOInputSensitivity`. -/
lemma formalMISOInputSensitivity_def
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (M : ParamIdx) :
    formalMISOInputSensitivity G ι S M = fun j ↦ by
      classical
      exact if hj : j ∈ ι '' S M then MvPolynomial.X (Sum.inr ⟨(M, j), hj⟩) else 0 := rfl

/-- Entry formula for `Dynamics.formalMISOInputSensitivity` when `j ∈ ι '' S M`. -/
@[simp, grind =] theorem formalMISOInputSensitivity_apply_pos
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (M : ParamIdx) {j : V} (hj : j ∈ ι '' S M) :
    formalMISOInputSensitivity G ι S M j = MvPolynomial.X (Sum.inr ⟨(M, j), hj⟩) := by
  classical
  simp [formalMISOInputSensitivity, hj]

/-- Entry formula for `Dynamics.formalMISOInputSensitivity` when `j ∉ ι '' S M`. -/
@[simp, grind =] theorem formalMISOInputSensitivity_apply_neg
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (M : ParamIdx) {j : V} (hj : j ∉ ι '' S M) :
    formalMISOInputSensitivity G ι S M j = 0 := by
  classical
  simp [formalMISOInputSensitivity, hj]

/-- The `M`-th component `det⟨H_{I_M}⟩` of the formal MISO vector determinant in
`MvPolynomial (FormalMISOEntryVar G ι S) ℤ` (`0` when `misoCoreVertexSet G ι (S M) o = ∅`). -/
noncomputable def misoVectorDet [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    MvPolynomial (FormalMISOEntryVar G ι S) ℤ := by
  classical
  exact if hM : (misoCoreVertexSet G ι (S M) o).Nonempty then
    let Vc := misoCoreVertexSet G ι (S M) o
    let Jc := (formalMISOJacobian G ι S).submatrix (Subtype.val : Vc → V) Subtype.val
    let bc := formalMISOInputSensitivity G ι S M ∘ Subtype.val
    let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hM⟩
    (generalizedHomeostasisMatrix Jc bc oc).det
  else 0

/-- Definitional unfolding of `Dynamics.misoVectorDet`. -/
lemma misoVectorDet_def [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    misoVectorDet G ι S o M = by
      classical
      exact if hM : (misoCoreVertexSet G ι (S M) o).Nonempty then
        let Vc := misoCoreVertexSet G ι (S M) o
        let Jc := (formalMISOJacobian G ι S).submatrix (Subtype.val : Vc → V) Subtype.val
        let bc := formalMISOInputSensitivity G ι S M ∘ Subtype.val
        let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hM⟩
        (generalizedHomeostasisMatrix Jc bc oc).det
      else 0 := rfl

/-- When `misoCoreVertexSet G ι (S M) o = ∅`, `misoVectorDet G ι S o M = 0`. -/
theorem misoVectorDet_eq_zero_of_empty [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    (hEmpty : misoCoreVertexSet G ι (S M) o = ∅) :
    misoVectorDet G ι S o M = 0 := by
  classical
  have hnot : ¬ (misoCoreVertexSet G ι (S M) o).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]; exact hEmpty
  simp [misoVectorDet, hnot]

/-- Whenever `(misoCoreVertexSet G ι (S M) o).Nonempty`, `misoVectorDet G ι S o M` is nonzero in
`MvPolynomial (FormalMISOEntryVar G ι S) ℤ`. -/
theorem misoVectorDet_ne_zero_of_nonempty [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    (hM : (misoCoreVertexSet G ι (S M) o).Nonempty) :
    misoVectorDet G ι S o M ≠ 0 := by
  classical
  simp only [misoVectorDet, dite_eq_left hM]
  let Vc := misoCoreVertexSet G ι (S M) o
  let Jc : Matrix Vc Vc (MvPolynomial (FormalMISOEntryVar G ι S) ℤ) :=
    (formalMISOJacobian G ι S).submatrix Subtype.val Subtype.val
  let bc : Vc → MvPolynomial (FormalMISOEntryVar G ι S) ℤ :=
    formalMISOInputSensitivity G ι S M ∘ Subtype.val
  let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hM⟩
  let ιS : S M → V := fun m ↦ ι m.1
  let Gaug := augmentedDigraph G ιS
  have hDownAug : IsDownstream Gaug none (some o) := by
    rw [isDownstream_augmentedDigraph_sub_iff]
    exact (mem_misoCoreVertexSet_output_of_nonempty hM).1
  have hFne0 : (sisoHomeostasisMatrix (formalJacobian Gaug) none (some o)).det ≠ 0 :=
    (det_formalHomeostasisMatrix_ne_zero_iff_isDownstream Gaug none (some o)).mpr hDownAug
  obtain ⟨_, hHaug_det⟩ := core_reduction_det_siso Gaug (formalJacobian Gaug) none (some o)
    (isMatrixCompatible_formalJacobian Gaug)
  obtain ⟨ε₀, _, hHaug_eq⟩ := hHaug_det hDownAug
  have hCoreNe0 : (sisoHomeostasisMatrix
      ((formalJacobian Gaug).submatrix (Subtype.val : coreVertexSet Gaug none (some o) → Option V)
        Subtype.val)
      ⟨none, ReflTransGen.refl, hDownAug⟩
      ⟨some o, hDownAug, ReflTransGen.refl⟩).det ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hHaug_eq; exact hFne0 hHaug_eq
  let JaugV : Matrix V V (MvPolynomial (FormalEntryVar Gaug) ℤ) :=
    Matrix.of fun i j ↦ formalJacobian Gaug (some i) (some j)
  let baugV : V → MvPolynomial (FormalEntryVar Gaug) ℤ := fun i ↦ formalJacobian Gaug (some i) none
  have hAugCore := augmented_core_siso_det G ι (S M) o JaugV baugV hDownAug
  dsimp only at hAugCore
  have hSisoEq :
      sisoHomeostasisMatrix
        ((augmentedJacobian JaugV (0 : MvPolynomial (FormalEntryVar Gaug) ℤ) baugV).submatrix
          (Subtype.val : coreVertexSet Gaug none (some o) → Option V) Subtype.val)
        ⟨none, ReflTransGen.refl, hDownAug⟩ ⟨some o, hDownAug, ReflTransGen.refl⟩ =
      sisoHomeostasisMatrix
        ((formalJacobian Gaug).submatrix
          (Subtype.val : coreVertexSet Gaug none (some o) → Option V) Subtype.val)
        ⟨none, ReflTransGen.refl, hDownAug⟩ ⟨some o, hDownAug, ReflTransGen.refl⟩ := by
    refine Matrix.ext fun ⟨⟨r, hr⟩, hrne⟩ ⟨⟨c, hc⟩, hcne⟩ ↦ ?_
    rcases r with _ | i
    · exact absurd rfl hrne
    · simp only [sisoHomeostasisMatrix_apply, Matrix.submatrix_apply]
      rcases Equiv.swap (⟨none, ReflTransGen.refl, hDownAug⟩ : coreVertexSet Gaug none (some o))
          ⟨some o, hDownAug, ReflTransGen.refl⟩ ⟨c, hc⟩ with ⟨_ | j, _⟩ <;> rfl
  rw [hSisoEq] at hAugCore
  let φ : FormalMISOEntryVar G ι S → MvPolynomial (FormalEntryVar Gaug) ℤ := fun e ↦ match e with
    | Sum.inl ⟨(i, j), _⟩ => formalJacobian Gaug (some i) (some j)
    | Sum.inr ⟨(M', j), _⟩ => if M' = M then formalJacobian Gaug (some j) none else 0
  have heval_mat :
      (MvPolynomial.aeval φ).toRingHom.mapMatrix (generalizedHomeostasisMatrix Jc bc oc) =
        generalizedHomeostasisMatrix (JaugV.submatrix (Subtype.val : Vc → V) Subtype.val)
          (baugV ∘ Subtype.val) ⟨o, by
            have h := hDownAug
            rw [isDownstream_augmentedDigraph_sub_iff] at h
            exact ⟨h, isUpstream_refl G o⟩⟩ := by
    refine Matrix.ext fun r c ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    by_cases hco : c = oc
    · subst hco
      rw [generalizedHomeostasisMatrix_apply_same, generalizedHomeostasisMatrix_apply_same]
      by_cases hr : r.1 ∈ ι '' S M
      · simp [bc, formalMISOInputSensitivity_apply_pos G ι S M hr, φ, baugV]
      · simp only [bc, formalMISOInputSensitivity_apply_neg G ι S M hr, map_zero, neg_zero,
          Function.comp_apply, baugV]
        have hnadj : ¬ ((some r.1 : Option V) = none ∨ Gaug.Adj none (some r.1)) := by
          rintro (h | h)
          · exact Option.some_ne_none r.1 h
          · obtain ⟨⟨m, hm⟩, hm_eq⟩ := (augmentedDigraph_adj_none_some G ιS r.1).mp h
            exact hr ⟨m, hm, hm_eq⟩
        rw [formalJacobian_apply_neg Gaug hnadj, neg_zero]
    · have hco' : c ≠ ⟨o, by
          have h := hDownAug
          rw [isDownstream_augmentedDigraph_sub_iff] at h
          exact ⟨h, isUpstream_refl G o⟩⟩ := fun h ↦ hco (Subtype.ext (congrArg Subtype.val h))
      rw [generalizedHomeostasisMatrix_apply_ne _ _ hco,
        generalizedHomeostasisMatrix_apply_ne _ _ hco']
      by_cases hadj : r.1 = c.1 ∨ G.Adj c.1 r.1
      · simp [Jc, formalMISOJacobian_apply_pos G ι S hadj, φ, JaugV]
      · simp only [Jc, formalMISOJacobian_apply_neg G ι S hadj, map_zero, Matrix.submatrix_apply,
          JaugV, Matrix.of_apply]
        have hnadj : ¬ ((some r.1 : Option V) = some c.1 ∨ Gaug.Adj (some c.1) (some r.1)) := by
          rintro (h | h)
          · exact hadj (Or.inl (Option.some.inj h))
          · exact hadj (Or.inr ((augmentedDigraph_adj_some_some G ιS c.1 r.1).mp h))
        exact (formalJacobian_apply_neg Gaug hnadj).symm
  intro h0
  have hev0 :
      ((MvPolynomial.aeval φ).toRingHom.mapMatrix (generalizedHomeostasisMatrix Jc bc oc)).det =
        0 := by
    rw [← RingHom.map_det, h0, map_zero]
  rw [heval_mat, ← neg_eq_zero, ← hAugCore] at hev0
  exact hCoreNe0 hev0

private lemma isUnit_mvPolynomial_int_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsUnit p ↔ p = 1 ∨ p = -1 := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  constructor
  · rintro ⟨r, hr, rfl⟩; rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, isUnit_one, by simp⟩
    · exact ⟨-1, isUnit_neg_one, by simp⟩

/-- **UFD decomposition of the MISO vector determinant into pleiotropic and coincidental
irreducible factors**: when `[Finite ParamIdx] [Nonempty ParamIdx]` and
`(misoCoreVertexSet G ι (S M) o).Nonempty` for every `M : ParamIdx`, there exist multisets
`pleiotropicFactors` and `coincidentalFactors M` of irreducible polynomials in
`MvPolynomial (FormalMISOEntryVar G ι S) ℤ` decomposing `misoVectorDet G ι S o M` with
`pleiotropicFactors.prod` equal to the exact GCD across all `M`. -/
theorem exists_pleiotropic_coincidental_factors_misoVectorDet
    [Fintype V] [DecidableEq V] [Finite ParamIdx] [Nonempty ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (hNonempty : ∀ M : ParamIdx, (misoCoreVertexSet G ι (S M) o).Nonempty) :
    ∃ (pleiotropicFactors : Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ))
      (coincidentalFactors : ParamIdx → Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ)),
      (∀ p ∈ pleiotropicFactors, Irreducible p) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, Irreducible q) ∧
      (∀ p ∈ pleiotropicFactors, ∀ M : ParamIdx, p ∣ misoVectorDet G ι S o M) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, q ∣ misoVectorDet G ι S o M) ∧
      (∀ q : MvPolynomial (FormalMISOEntryVar G ι S) ℤ,
        ¬ ∀ M : ParamIdx, ∃ q' ∈ coincidentalFactors M, Associated q q') ∧
      (∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        misoVectorDet G ι S o M =
          ε * pleiotropicFactors.prod * (coincidentalFactors M).prod) := by
  classical
  let _ : Fintype ParamIdx := Fintype.ofFinite ParamIdx
  let R := MvPolynomial (FormalMISOEntryVar G ι S) ℤ
  let h : ParamIdx → R := fun M ↦ misoVectorDet G ι S o M
  have hh0 : ∀ M : ParamIdx, h M ≠ 0 := fun M ↦
    misoVectorDet_ne_zero_of_nonempty G ι S o M (hNonempty M)
  let F : ParamIdx → Multiset (Associates R) := fun M ↦
    (UniqueFactorizationMonoid.factors (h M)).map Associates.mk
  have hF_irr : ∀ M : ParamIdx, ∀ a ∈ F M, Irreducible a := fun M a ha ↦ by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha
    exact Associates.irreducible_mk.mpr (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  let rep : Associates R → R := fun a ↦ (Associates.mk_surjective a).choose
  have hrep : ∀ a : Associates R, Associates.mk (rep a) = a := fun a ↦
    (Associates.mk_surjective a).choose_spec
  have hrep_irr : ∀ a : Associates R, Irreducible a → Irreducible (rep a) := fun a ha ↦
    Associates.irreducible_mk.mp (by rw [hrep a]; exact ha)
  let P_common : Multiset (Associates R) :=
    (Finset.univ : Finset ParamIdx).inf' Finset.univ_nonempty F
  let C_rem : ParamIdx → Multiset (Associates R) := fun M ↦ F M - P_common
  let pleiotropic : Multiset R := P_common.map rep
  let coincidental : ParamIdx → Multiset R := fun M ↦ (C_rem M).map rep
  have hP_le : ∀ M : ParamIdx, P_common ≤ F M := fun M ↦ Finset.inf'_le F (Finset.mem_univ M)
  have hF_split : ∀ M : ParamIdx, F M = P_common + C_rem M := fun M ↦
    (add_tsub_cancel_of_le (hP_le M)).symm
  have hP_irr : ∀ p ∈ pleiotropic, Irreducible p := fun p hp ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    exact hrep_irr a (hF_irr _ a (Multiset.mem_of_le (hP_le (Classical.arbitrary ParamIdx)) ha))
  have hC_irr : ∀ M : ParamIdx, ∀ q ∈ coincidental M, Irreducible q := fun M q hq ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    exact hrep_irr a (hF_irr M a (Multiset.mem_of_le (Multiset.sub_le_self (F M) P_common) ha))
  have hprod_assoc : ∀ M : ParamIdx,
      Associated (pleiotropic.prod * (coincidental M).prod) (h M) := by
    intro M
    rw [← Associates.mk_eq_mk_iff_associated, ← Associates.mk_mul_mk]
    have hmap_out : ∀ s : Multiset (Associates R), Associates.mk (s.map rep).prod = s.prod :=
      fun s ↦ by
        rw [← Associates.mkMonoidHom_apply, MonoidHom.map_multiset_prod, Multiset.map_map]
        have hid : (⇑Associates.mkMonoidHom ∘ rep : Associates R → Associates R) = id :=
          funext hrep
        rw [hid, Multiset.map_id]
    rw [hmap_out P_common, hmap_out (C_rem M), ← Multiset.prod_add, ← hF_split M]
    trans Associates.mk (UniqueFactorizationMonoid.factors (h M)).prod
    · dsimp only [F]; rw [← Associates.mkMonoidHom_apply, MonoidHom.map_multiset_prod]; rfl
    · exact Associates.mk_eq_mk_iff_associated.mpr (UniqueFactorizationMonoid.factors_prod (hh0 M))
  have hfac_eq : ∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      h M = ε * pleiotropic.prod * (coincidental M).prod := fun M ↦ by
    obtain ⟨u, hu⟩ := hprod_assoc M
    rcases (isUnit_mvPolynomial_int_iff (u : R)).mp u.isUnit with hu1 | hu1
    · exact ⟨1, Or.inl rfl, by rw [← hu, hu1]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [← hu, hu1]; ring⟩
  have hP_dvd : ∀ p ∈ pleiotropic, ∀ M : ParamIdx, p ∣ h M := fun p hp M ↦ by
    obtain ⟨ε, _, hM⟩ := hfac_eq M
    rw [hM, mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Multiset.dvd_prod hp) _) _
  have hC_dvd : ∀ M : ParamIdx, ∀ q ∈ coincidental M, q ∣ h M := fun M q hq ↦ by
    obtain ⟨ε, _, hM⟩ := hfac_eq M
    rw [hM]
    exact dvd_mul_of_dvd_right (Multiset.dvd_prod hq) _
  have hno_common : ∀ q : R,
      ¬ ∀ M : ParamIdx, ∃ q' ∈ coincidental M, Associated q q' := by
    intro q hq
    let a : Associates R := Associates.mk q
    have ha_mem : ∀ M : ParamIdx, a ∈ C_rem M := fun M ↦ by
      obtain ⟨q', hq', hqq'⟩ := hq M
      obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp hq'
      have ha_eq : a = a' :=
        (Associates.mk_eq_mk_iff_associated.mpr hqq').trans (hrep a')
      exact ha_eq ▸ ha'
    have hle_inf : P_common + {a} ≤ P_common :=
      Finset.le_inf' (s := (Finset.univ : Finset ParamIdx)) Finset.univ_nonempty (f := F)
        fun M _ ↦ by
          rw [hF_split M]
          exact add_le_add_right (Multiset.singleton_le.mpr (ha_mem M)) P_common
    have hcount := Multiset.count_le_of_le a hle_inf
    simp at hcount
  exact ⟨pleiotropic, coincidental, hP_irr, hC_irr, hP_dvd, hC_dvd, hno_common, hfac_eq⟩

/-- **Zero-set characterization of the MISO vector determinant**: for any valuation
`val : FormalMISOEntryVar G ι S → ℝ`, `MvPolynomial.aeval val (misoVectorDet G ι S o M) = 0` for
all `M` iff either some pleiotropic factor vanishes under `val` or for every `M` at least one
coincidental factor for `M` vanishes under `val`. -/
theorem misoVectorDet_eval_eq_zero_iff_pleiotropic_or_coincidental
    [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (pleiotropicFactors : Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ))
    (coincidentalFactors : ParamIdx → Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ))
    (hfac : ∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      misoVectorDet G ι S o M =
        ε * pleiotropicFactors.prod * (coincidentalFactors M).prod)
    (val : FormalMISOEntryVar G ι S → ℝ) :
    (∀ M : ParamIdx, MvPolynomial.aeval val (misoVectorDet G ι S o M) = 0) ↔
      (∃ p ∈ pleiotropicFactors, MvPolynomial.aeval val p = 0) ∨
        (∀ M : ParamIdx, ∃ q ∈ coincidentalFactors M, MvPolynomial.aeval val q = 0) := by
  have heval_M : ∀ M : ParamIdx,
      MvPolynomial.aeval val (misoVectorDet G ι S o M) = 0 ↔
        (∃ p ∈ pleiotropicFactors, MvPolynomial.aeval val p = 0) ∨
          (∃ q ∈ coincidentalFactors M, MvPolynomial.aeval val q = 0) := fun M ↦ by
    obtain ⟨ε, hε, hM⟩ := hfac M
    have hε0 : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    rw [hM, map_mul, map_mul, map_intCast, mul_eq_zero, mul_eq_zero, or_iff_right hε0]
    have hprod_iff : ∀ s : Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ),
        MvPolynomial.aeval val s.prod = 0 ↔ ∃ p ∈ s, MvPolynomial.aeval val p = 0 := fun s ↦ by
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [hprod_iff pleiotropicFactors, hprod_iff (coincidentalFactors M)]
  simp only [heval_M]
  constructor
  · intro h
    by_cases hp : ∃ p ∈ pleiotropicFactors, MvPolynomial.aeval val p = 0
    · exact Or.inl hp
    · exact Or.inr fun M ↦ (h M).resolve_left hp
  · rintro (hp | hq) M
    · exact Or.inl hp
    · exact Or.inr (hq M)

/-- Valuation of `FormalMISOEntryVar G ι S` at an equilibrium `(X₀, I₀)` of `F`. -/
noncomputable def misoEvalVal [Fintype V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    FormalMISOEntryVar G ι S → ℝ
  | Sum.inl ⟨(i, j), _⟩ => misoSpatialJacobian F X₀ I₀ i j
  | Sum.inr ⟨(M, j), _⟩ => misoInputSensitivity F X₀ I₀ M j

/-- Definitional unfolding of `Dynamics.misoEvalVal`. -/
lemma misoEvalVal_def [Fintype V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    misoEvalVal G ι S F X₀ I₀ = fun e ↦ match e with
      | Sum.inl ⟨(i, j), _⟩ => misoSpatialJacobian F X₀ I₀ i j
      | Sum.inr ⟨(M, j), _⟩ => misoInputSensitivity F X₀ I₀ M j := rfl

/-- Evaluation of `Dynamics.misoEvalVal` on spatial entries. -/
@[simp, grind =] theorem misoEvalVal_inl [Fintype V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) (e : FormalEntryVar G) :
    misoEvalVal G ι S F X₀ I₀ (Sum.inl e) = misoSpatialJacobian F X₀ I₀ e.1.1 e.1.2 := rfl

/-- Evaluation of `Dynamics.misoEvalVal` on input sensitivity entries. -/
@[simp, grind =] theorem misoEvalVal_inr [Fintype V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx)
    (p : {p : ParamIdx × V // p.2 ∈ ι '' S p.1}) :
    misoEvalVal G ι S F X₀ I₀ (Sum.inr p) = misoInputSensitivity F X₀ I₀ p.1.1 p.1.2 := rfl

/-- **Dynamical pleiotropic vs. coincidental homeostasis theorem**: at a linearly stable equilibrium
`(X₀, I₀)` of an admissible MISO vector field `F` with `supp(∂_{I_M} F) ⊆ ι '' S M` and
`(misoCoreVertexSet G ι (S M) o).Nonempty` for all `M`, `fderiv ℝ (fun I ↦ X I o) I₀ = 0` iff
either a pleiotropic irreducible factor of `misoVectorDet G ι S o` vanishes at `(X₀, I₀)`, or every
parameter `M` has a coincidental irreducible factor vanishing at `(X₀, I₀)`. -/
theorem fderiv_output_eq_zero_iff_pleiotropic_or_coincidental
    [Fintype V] [DecidableEq V] [Fintype ParamIdx] [Nonempty ParamIdx]
    {G : Digraph V} {ι : InIdx → V} (S : ParamIdx → Set InIdx) (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀))
    (hSupp : ∀ M : ParamIdx, ∀ j : V, j ∉ ι '' S M → misoInputSensitivity F X₀ I₀ M j = 0)
    (hNonempty : ∀ M : ParamIdx, (misoCoreVertexSet G ι (S M) o).Nonempty)
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0)
    (hDiff : DifferentiableAt ℝ X I₀) :
    ∃ (pleiotropicFactors : Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ))
      (coincidentalFactors : ParamIdx → Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ)),
      (∀ p ∈ pleiotropicFactors, Irreducible p) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, Irreducible q) ∧
      (∀ p ∈ pleiotropicFactors, ∀ M : ParamIdx, p ∣ misoVectorDet G ι S o M) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, q ∣ misoVectorDet G ι S o M) ∧
      (∀ q : MvPolynomial (FormalMISOEntryVar G ι S) ℤ,
        ¬ ∀ M : ParamIdx, ∃ q' ∈ coincidentalFactors M, Associated q q') ∧
      (∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        misoVectorDet G ι S o M =
          ε * pleiotropicFactors.prod * (coincidentalFactors M).prod) ∧
      (fderiv ℝ (fun I ↦ X I o) I₀ = 0 ↔
        (∃ p ∈ pleiotropicFactors, MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) p = 0) ∨
          (∀ M : ParamIdx, ∃ q ∈ coincidentalFactors M,
            MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) q = 0)) := by
  classical
  obtain ⟨pleio, coinc, hP_irr, hC_irr, hP_dvd, hC_dvd, hno_common, hfac⟩ :=
    exists_pleiotropic_coincidental_factors_misoVectorDet G ι S o hNonempty
  refine ⟨pleio, coinc, hP_irr, hC_irr, hP_dvd, hC_dvd, hno_common, hfac, ?_⟩
  rw [fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix o hAdm hStab hX₀ hFX hDiff,
    ← misoVectorDet_eval_eq_zero_iff_pleiotropic_or_coincidental G ι S o pleio coinc hfac
      (misoEvalVal G ι S F X₀ I₀)]
  refine forall_congr' fun M ↦ ?_
  have hM := hNonempty M
  let Vc := misoCoreVertexSet G ι (S M) o
  let J := misoSpatialJacobian F X₀ I₀
  let b := misoInputSensitivity F X₀ I₀ M
  let JVc : Matrix Vc Vc ℝ := J.submatrix Subtype.val Subtype.val
  let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hM⟩
  have hcore := det_generalizedHomeostasisMatrix_eq_zero_iff_core G ι (S M) o J b
    hAdm.2.2.1 hStab (hSupp M) hM
  dsimp only at hcore
  change (generalizedHomeostasisMatrix J b o).det = 0 ↔ _
  rw [hcore]
  have heval_mat :
      (MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀)).toRingHom.mapMatrix
        (generalizedHomeostasisMatrix
          ((formalMISOJacobian G ι S).submatrix (Subtype.val : Vc → V) Subtype.val)
          (formalMISOInputSensitivity G ι S M ∘ Subtype.val) oc) =
        generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    by_cases hco : c = oc
    · subst hco
      rw [generalizedHomeostasisMatrix_apply_same, generalizedHomeostasisMatrix_apply_same]
      by_cases hr : r.1 ∈ ι '' S M
      · simp [formalMISOInputSensitivity_apply_pos G ι S M hr, b]
      · rw [Function.comp_apply, formalMISOInputSensitivity_apply_neg G ι S M hr, neg_zero,
          map_zero]
        dsimp only [b]; rw [Function.comp_apply, hSupp M r.1 hr, neg_zero]
    · rw [generalizedHomeostasisMatrix_apply_ne _ _ hco,
        generalizedHomeostasisMatrix_apply_ne _ _ hco]
      by_cases hadj : r.1 = c.1 ∨ G.Adj c.1 r.1
      · simp [formalMISOJacobian_apply_pos G ι S hadj, JVc, J]
      · push Not at hadj
        rw [Matrix.submatrix_apply, formalMISOJacobian_apply_neg G ι S (not_or.mpr hadj), map_zero]
        dsimp only [JVc, J]; rw [Matrix.submatrix_apply, hAdm.2.2.1 r.1 c.1 hadj.1.symm hadj.2]
  have heval_det :
      MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) (misoVectorDet G ι S o M) =
        (generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc).det := by
    simp only [misoVectorDet, dite_eq_left hM]
    change (MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀)).toRingHom
        (generalizedHomeostasisMatrix
          ((formalMISOJacobian G ι S).submatrix (Subtype.val : Vc → V) Subtype.val)
          (formalMISOInputSensitivity G ι S M ∘ Subtype.val) oc).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (by simpa only [AlgHom.toRingHom_eq_coe] using heval_mat)
  rw [heval_det]

end MISOZeroSet

/-! ### Section 4: Concrete 2-Input-Node / 2-Parameter Non-Vacuity Witnesses -/

section Witnesses

/-- Canonical 4-node / 2-input-node MISO digraph with inputs `0, 1`, buffer `2`, and output `3`
(`0 → 3`, `1 → 3`, `3 → 2`, `2 → 3`, plus self-loops). -/
def misoWitnessDigraph : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (1, 3), (3, 2), (2, 3)}

/-- Input embedding `Fin 2 → Fin 4` sending `0 ↦ 0` and `1 ↦ 1`. -/
def misoWitnessInputs : Fin 2 → Fin 4 := Fin.castAdd 2

/-- Parameter-affected input subsets `S 0 = {0}` and `S 1 = {1}`. -/
def misoWitnessSupports : Fin 2 → Set (Fin 2) := fun M ↦ {M}

private lemma misoWitness_not_isDownstream_01 : ¬ IsDownstream misoWitnessDigraph 0 1 := by
  suffices h : ∀ u : Fin 4, u ≠ 1 → ¬ IsDownstream misoWitnessDigraph u 1 from h 0 (by decide)
  intro u hu hdown
  induction hdown using ReflTransGen.head_induction_on with
  | refl => exact hu rfl
  | @head a b hab _ ih => apply ih; fin_cases a <;> fin_cases b <;> simp_all [misoWitnessDigraph]

private lemma misoWitness_not_isDownstream_10 : ¬ IsDownstream misoWitnessDigraph 1 0 := by
  suffices h : ∀ u : Fin 4, u ≠ 0 → ¬ IsDownstream misoWitnessDigraph u 0 from h 1 (by decide)
  intro u hu hdown
  induction hdown using ReflTransGen.head_induction_on with
  | refl => exact hu rfl
  | @head a b hab _ ih => apply ih; fin_cases a <;> fin_cases b <;> simp_all [misoWitnessDigraph]

private lemma misoWitness_core0 :
    misoCoreVertexSet misoWitnessDigraph misoWitnessInputs (misoWitnessSupports 0) 3 =
      {0, 2, 3} := by
  have h03 : IsDownstream misoWitnessDigraph 0 3 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  have h32 : IsDownstream misoWitnessDigraph 3 2 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  have h23 : IsDownstream misoWitnessDigraph 2 3 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  ext v; fin_cases v
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨0, rfl, isDownstream_refl _ _⟩, h03⟩⟩
  · exact ⟨fun h ↦ False.elim (misoWitness_not_isDownstream_01 (by
      simpa [misoWitnessSupports, misoWitnessInputs] using h.1)), fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨0, rfl, h03.trans h32⟩, h23⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨0, rfl, h03⟩, isUpstream_refl _ _⟩⟩

private lemma misoWitness_core1 :
    misoCoreVertexSet misoWitnessDigraph misoWitnessInputs (misoWitnessSupports 1) 3 =
      {1, 2, 3} := by
  have h13 : IsDownstream misoWitnessDigraph 1 3 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  have h32 : IsDownstream misoWitnessDigraph 3 2 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  have h23 : IsDownstream misoWitnessDigraph 2 3 :=
    isDownstream_of_adj (by simp [misoWitnessDigraph])
  ext v; fin_cases v
  · exact ⟨fun h ↦ False.elim (misoWitness_not_isDownstream_10 (by
      simpa [misoWitnessSupports, misoWitnessInputs] using h.1)), fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨1, rfl, isDownstream_refl _ _⟩, h13⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨1, rfl, h13.trans h32⟩, h23⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨⟨1, rfl, h13⟩, isUpstream_refl _ _⟩⟩

private lemma irreducible_mvPolynomial_X {σ : Type*} (x : σ) :
    Irreducible (MvPolynomial.X x : MvPolynomial σ ℤ) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases (isUnit_mvPolynomial_int_iff (MvPolynomial.X x)).mp hu with h | h <;>
      have hdeg := congrArg MvPolynomial.totalDegree h <;> simp at hdeg
  · obtain ⟨r, hr, ha | ha⟩ :=
      MvPolynomial.dvd_X_iff_exists.mp (⟨b, hab⟩ : a ∣ MvPolynomial.X x)
    · left; rw [ha]; exact RingHom.isUnit_map MvPolynomial.C hr
    · right
      have hb : MvPolynomial.C r * b = 1 := by
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero x)
        calc MvPolynomial.X x * (MvPolynomial.C r * b)
            = (r • MvPolynomial.X x) * b := by rw [Algebra.smul_def]; simp; ring
          _ = a * b := by rw [← ha]
          _ = MvPolynomial.X x * 1 := by rw [← hab, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C r, by rw [mul_comm, hb]⟩

private lemma not_dvd_X_mul_of_ne {σ : Type*} (x y z w : σ)
    (hxy : y ≠ x) (hxz : z ≠ x) (hxw : w ≠ x) :
    ¬ (MvPolynomial.X x ∣
      (MvPolynomial.X y * MvPolynomial.X z * MvPolynomial.X w : MvPolynomial σ ℤ)) := by
  classical
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval fun e ↦ if e = x then (0 : ℤ) else 1) hq
  simp [hxy, hxz, hxw] at hev

/-- **Formal polynomial witness of pleiotropic and coincidental factors**: on
`(misoWitnessDigraph, misoWitnessInputs, misoWitnessSupports)`, `misoVectorDet ... 3 0 =
X_0I0 * X_30 * X_22` and `misoVectorDet ... 3 1 = X_1I1 * X_31 * X_22`. -/
theorem misoWitness_pleiotropic_and_coincidental_factors :
    let X22 : MvPolynomial
        (FormalMISOEntryVar misoWitnessDigraph misoWitnessInputs misoWitnessSupports) ℤ :=
      MvPolynomial.X (Sum.inl ⟨(2, 2), Or.inl rfl⟩)
    let X0I0 : MvPolynomial
        (FormalMISOEntryVar misoWitnessDigraph misoWitnessInputs misoWitnessSupports) ℤ :=
      MvPolynomial.X (Sum.inr ⟨(0, 0), ⟨0, rfl, rfl⟩⟩)
    let X30 : MvPolynomial
        (FormalMISOEntryVar misoWitnessDigraph misoWitnessInputs misoWitnessSupports) ℤ :=
      MvPolynomial.X (Sum.inl ⟨(3, 0), Or.inr (by simp [misoWitnessDigraph])⟩)
    let X1I1 : MvPolynomial
        (FormalMISOEntryVar misoWitnessDigraph misoWitnessInputs misoWitnessSupports) ℤ :=
      MvPolynomial.X (Sum.inr ⟨(1, 1), ⟨1, rfl, rfl⟩⟩)
    let X31 : MvPolynomial
        (FormalMISOEntryVar misoWitnessDigraph misoWitnessInputs misoWitnessSupports) ℤ :=
      MvPolynomial.X (Sum.inl ⟨(3, 1), Or.inr (by simp [misoWitnessDigraph])⟩)
    Irreducible X22 ∧ Irreducible X0I0 ∧ Irreducible X30 ∧ Irreducible X1I1 ∧ Irreducible X31 ∧
    misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 0 = X0I0 * X30 * X22 ∧
    misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 1 = X1I1 * X31 * X22 ∧
    ¬ (X0I0 ∣ misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 1) ∧
    ¬ (X1I1 ∣ misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 0) := by
  classical
  intro X22 X0I0 X30 X1I1 X31
  have hne0 : (misoCoreVertexSet misoWitnessDigraph misoWitnessInputs
      (misoWitnessSupports 0) 3).Nonempty := ⟨3, by simp [misoWitness_core0]⟩
  have hne1 : (misoCoreVertexSet misoWitnessDigraph misoWitnessInputs
      (misoWitnessSupports 1) 3).Nonempty := ⟨3, by simp [misoWitness_core1]⟩
  let e0 :
      Fin 3 ≃ misoCoreVertexSet misoWitnessDigraph misoWitnessInputs (misoWitnessSupports 0) 3 :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨0, by simp [misoWitness_core0]⟩
        | 1 => ⟨2, by simp [misoWitness_core0]⟩
        | 2 => ⟨3, by simp [misoWitness_core0]⟩
      invFun := fun v ↦ match v with
        | ⟨0, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
        | ⟨1, hv⟩ => False.elim (by simp [misoWitness_core0] at hv)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v <;> first | rfl | exact False.elim (by simp [misoWitness_core0] at hv) }
  let e1 :
      Fin 3 ≃ misoCoreVertexSet misoWitnessDigraph misoWitnessInputs (misoWitnessSupports 1) 3 :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨1, by simp [misoWitness_core1]⟩
        | 1 => ⟨2, by simp [misoWitness_core1]⟩
        | 2 => ⟨3, by simp [misoWitness_core1]⟩
      invFun := fun v ↦ match v with
        | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
        | ⟨0, hv⟩ => False.elim (by simp [misoWitness_core1] at hv)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v <;> first | rfl | exact False.elim (by simp [misoWitness_core1] at hv) }
  have hdet0 : misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 0 =
      X0I0 * X30 * X22 := by
    simp only [misoVectorDet, dite_eq_left hne0]
    rw [← Matrix.det_submatrix_equiv_self e0, Matrix.det_fin_three]
    have hm0 : (0 : Fin 4) ∈ misoWitnessInputs '' misoWitnessSupports 0 := ⟨0, rfl, rfl⟩
    have hn2 : (2 : Fin 4) ∉ misoWitnessInputs '' misoWitnessSupports 0 := by
      simp [misoWitnessInputs, misoWitnessSupports]
    have hn3 : (3 : Fin 4) ∉ misoWitnessInputs '' misoWitnessSupports 0 := by
      simp [misoWitnessInputs, misoWitnessSupports]
    have h01 : ¬ ((0 : Fin 4) = 2 ∨ misoWitnessDigraph.Adj 2 0) := by simp [misoWitnessDigraph]
    have h10 : ¬ ((2 : Fin 4) = 0 ∨ misoWitnessDigraph.Adj 0 2) := by simp [misoWitnessDigraph]
    have h30 : (3 : Fin 4) = 0 ∨ misoWitnessDigraph.Adj 0 3 := Or.inr (by simp [misoWitnessDigraph])
    have h32 : (3 : Fin 4) = 2 ∨ misoWitnessDigraph.Adj 2 3 := Or.inr (by simp [misoWitnessDigraph])
    simp only [Matrix.submatrix_apply, e0, Equiv.coe_fn_mk, Fin.isValue, ne_eq,
      Subtype.mk.injEq, Fin.reduceEq, not_false_eq_true, generalizedHomeostasisMatrix_apply_ne,
      generalizedHomeostasisMatrix_apply_same, Function.comp_apply,
      formalMISOJacobian_apply_pos _ _ _ (Or.inl rfl),
      formalMISOJacobian_apply_neg _ _ _ h01, formalMISOJacobian_apply_neg _ _ _ h10,
      formalMISOJacobian_apply_pos _ _ _ h30, formalMISOJacobian_apply_pos _ _ _ h32,
      formalMISOInputSensitivity_apply_pos _ _ _ _ hm0,
      formalMISOInputSensitivity_apply_neg _ _ _ _ hn2,
      formalMISOInputSensitivity_apply_neg _ _ _ _ hn3]
    dsimp only [X0I0, X30, X22]; ring
  have hdet1 : misoVectorDet misoWitnessDigraph misoWitnessInputs misoWitnessSupports 3 1 =
      X1I1 * X31 * X22 := by
    simp only [misoVectorDet, dite_eq_left hne1]
    rw [← Matrix.det_submatrix_equiv_self e1, Matrix.det_fin_three]
    have hm1 : (1 : Fin 4) ∈ misoWitnessInputs '' misoWitnessSupports 1 := ⟨1, rfl, rfl⟩
    have hn2 : (2 : Fin 4) ∉ misoWitnessInputs '' misoWitnessSupports 1 := by
      simp [misoWitnessInputs, misoWitnessSupports]
    have hn3 : (3 : Fin 4) ∉ misoWitnessInputs '' misoWitnessSupports 1 := by
      simp [misoWitnessInputs, misoWitnessSupports]
    have h01 : ¬ ((1 : Fin 4) = 2 ∨ misoWitnessDigraph.Adj 2 1) := by simp [misoWitnessDigraph]
    have h10 : ¬ ((2 : Fin 4) = 1 ∨ misoWitnessDigraph.Adj 1 2) := by simp [misoWitnessDigraph]
    have h31 : (3 : Fin 4) = 1 ∨ misoWitnessDigraph.Adj 1 3 := Or.inr (by simp [misoWitnessDigraph])
    have h32 : (3 : Fin 4) = 2 ∨ misoWitnessDigraph.Adj 2 3 := Or.inr (by simp [misoWitnessDigraph])
    simp only [Matrix.submatrix_apply, e1, Equiv.coe_fn_mk, Fin.isValue, ne_eq,
      Subtype.mk.injEq, Fin.reduceEq, not_false_eq_true, generalizedHomeostasisMatrix_apply_ne,
      generalizedHomeostasisMatrix_apply_same, Function.comp_apply,
      formalMISOJacobian_apply_pos _ _ _ (Or.inl rfl),
      formalMISOJacobian_apply_neg _ _ _ h01, formalMISOJacobian_apply_neg _ _ _ h10,
      formalMISOJacobian_apply_pos _ _ _ h31, formalMISOJacobian_apply_pos _ _ _ h32,
      formalMISOInputSensitivity_apply_pos _ _ _ _ hm1,
      formalMISOInputSensitivity_apply_neg _ _ _ _ hn2,
      formalMISOInputSensitivity_apply_neg _ _ _ _ hn3]
    dsimp only [X1I1, X31, X22]; ring
  refine ⟨irreducible_mvPolynomial_X _, irreducible_mvPolynomial_X _,
    irreducible_mvPolynomial_X _, irreducible_mvPolynomial_X _, irreducible_mvPolynomial_X _,
    hdet0, hdet1, ?_, ?_⟩
  · rw [hdet1]; exact not_dvd_X_mul_of_ne _ _ _ _ (by decide) (by decide) (by decide)
  · rw [hdet0]; exact not_dvd_X_mul_of_ne _ _ _ _ (by decide) (by decide) (by decide)

private lemma isLinearlyStableMatrix_fin4_block (J : Matrix (Fin 4) (Fin 4) ℝ)
    (h0 : J 0 0 = -1 ∧ J 0 1 = 0 ∧ J 0 2 = 0 ∧ J 0 3 = 0)
    (h1 : J 1 0 = 0 ∧ J 1 1 = -1 ∧ J 1 2 = 0 ∧ J 1 3 = 0)
    (htr : J 2 2 + J 3 3 < 0)
    (hdet : 0 < J 2 2 * J 3 3 - J 2 3 * J 3 2) :
    IsLinearlyStableMatrix J := by
  intro μ hμ
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, (J i j : ℂ) * v j = μ * v i := fun i ↦ by
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun hv_mem i
  have h0eq : (μ + 1) * v 0 = 0 := by
    have hr := hrow 0
    rw [Fin.sum_univ_four, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] at hr
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
      zero_mul, add_zero] at hr
    linear_combination -hr
  have h1eq : (μ + 1) * v 1 = 0 := by
    have hr := hrow 1
    rw [Fin.sum_univ_four, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2] at hr
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, zero_add,
      add_zero] at hr
    linear_combination -hr
  by_cases hμ1 : μ + 1 = 0
  · have hμeq : μ = -1 := eq_neg_of_add_eq_zero_left hμ1; rw [hμeq]; norm_num
  · have hv0' : v 0 = 0 := (mul_eq_zero.mp h0eq).resolve_left hμ1
    have hv1' : v 1 = 0 := (mul_eq_zero.mp h1eq).resolve_left hμ1
    have h2eq : (μ - J 2 2) * v 2 - (J 2 3 : ℂ) * v 3 = 0 := by
      have hr := hrow 2; rw [Fin.sum_univ_four, hv0', hv1'] at hr
      simp only [mul_zero, zero_add] at hr; linear_combination -hr
    have h3eq : - (J 3 2 : ℂ) * v 2 + (μ - J 3 3) * v 3 = 0 := by
      have hr := hrow 3; rw [Fin.sum_univ_four, hv0', hv1'] at hr
      simp only [mul_zero, zero_add] at hr; linear_combination -hr
    let T : ℂ := ((J 2 2 + J 3 3 : ℝ) : ℂ)
    let D : ℂ := ((J 2 2 * J 3 3 - J 2 3 * J 3 2 : ℝ) : ℂ)
    have hquad2 : (μ * μ - T * μ + D) * v 2 = 0 := by
      simp only [T, D, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination (μ - J 3 3) * h2eq + (J 2 3 : ℂ) * h3eq
    have hquad3 : (μ * μ - T * μ + D) * v 3 = 0 := by
      simp only [T, D, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination (J 3 2 : ℂ) * h2eq + (μ - J 2 2) * h3eq
    by_cases hq0 : μ * μ - T * μ + D = 0
    · have him : (μ * μ - T * μ + D).im = 0 := by rw [hq0]; simp
      have hre : (μ * μ - T * μ + D).re = 0 := by rw [hq0]; simp
      simp only [T, D, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at him
      simp only [T, D, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      by_cases him0 : μ.im = 0
      · rw [him0, mul_zero, sub_zero] at hre
        by_contra hge; push Not at hge
        have h1' : 0 ≤ μ.re * μ.re := mul_self_nonneg μ.re
        have h2' : 0 ≤ - (J 2 2 + J 3 3) * μ.re := mul_nonneg (by linarith) hge
        linarith
      · have h2re : 2 * μ.re - (J 2 2 + J 3 3) = 0 :=
          (mul_eq_zero.mp (by linear_combination him :
            (2 * μ.re - (J 2 2 + J 3 3)) * μ.im = 0)).resolve_right him0
        linarith
    · have hv2' : v 2 = 0 := (mul_eq_zero.mp hquad2).resolve_left hq0
      have hv3' : v 3 = 0 := (mul_eq_zero.mp hquad3).resolve_left hq0
      exact (hv0 (funext fun i ↦ by fin_cases i <;> assumption)).elim

private lemma misoJacobian_and_sens_of_hasStrictFDerivAt
    {F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hStrict : HasStrictFDerivAt F L
      ((0 : EuclideanSpace ℝ (Fin 4)), (0 : EuclideanSpace ℝ (Fin 2)))) :
    (∀ i j : Fin 4, misoSpatialJacobian F 0 0 i j =
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j, 0)).ofLp i) ∧
    (∀ M : Fin 2, ∀ j : Fin 4, misoInputSensitivity F 0 0 M j =
      (L (0, EuclideanSpace.basisFun (Fin 2) ℝ M)).ofLp j) := by
  have hFX := hStrict.comp (f := fun x : EuclideanSpace ℝ (Fin 4) ↦
    (x, (0 : EuclideanSpace ℝ (Fin 2)))) 0
    ((hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4))).prodMk
      (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 4))))
  have hFI := hStrict.comp (f := fun I : EuclideanSpace ℝ (Fin 2) ↦
    ((0 : EuclideanSpace ℝ (Fin 4)), I)) 0
    ((hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 2))).prodMk
      (hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))))
  refine ⟨fun i j ↦ ?_, fun M j ↦ ?_⟩
  · rw [misoSpatialJacobian_apply]
    have hf : (fun x : EuclideanSpace ℝ (Fin 4) ↦ (F (x, 0)).ofLp i) =
        (fun x ↦ coordProj (Fin 4) i (F (x, 0))) := rfl
    rw [hf, ((coordProj (Fin 4) i).hasStrictFDerivAt.comp
      (f := fun x ↦ F (x, (0 : EuclideanSpace ℝ (Fin 2)))) 0 hFX).hasFDerivAt.fderiv]; rfl
  · rw [misoInputSensitivity_apply]
    have hf : (fun I : EuclideanSpace ℝ (Fin 2) ↦ (F (0, I)).ofLp j) =
        (fun I ↦ coordProj (Fin 4) j (F (0, I))) := rfl
    rw [hf, ((coordProj (Fin 4) j).hasStrictFDerivAt.comp
      (f := fun I ↦ F ((0 : EuclideanSpace ℝ (Fin 4)), I)) 0 hFI).hasFDerivAt.fderiv]; rfl

/-- Linearly stable 2-input / 2-parameter MISO vector field on `misoWitnessDigraph` exhibiting
pleiotropic homeostasis via integral feedback at buffer node `2` (`dx₂/dt = x₃`). -/
noncomputable def misoPleiotropicWitnessField :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
  fun p ↦ WithLp.toLp 2 ![p.2 0 - p.1 0, p.2 1 - p.1 1, p.1 3, p.1 0 + p.1 1 - p.1 2 - p.1 3]

private noncomputable def misoPleiotropicLinearMap :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := misoPleiotropicWitnessField
     map_add' := fun p q ↦ by
       ext i; fin_cases i <;> simp [misoPleiotropicWitnessField] <;> ring
     map_smul' := fun c p ↦ by
       ext i; fin_cases i <;> simp [misoPleiotropicWitnessField] <;> ring } :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap

/-- **Joint analytical witness of pleiotropic MISO homeostasis**: `misoPleiotropicWitnessField`
is MISO-admissible and linearly stable at `(0, 0)`, its pleiotropic factor `f_{2, x_2}` vanishes,
and the output gradient `fderiv ℝ (fun I ↦ X I 3) 0` vanishes identically. -/
theorem misoPleiotropicWitness_admissible_stable_and_homeostatic :
    IsAdmissibleMISO misoWitnessDigraph misoWitnessInputs misoPleiotropicWitnessField 0 0 ∧
      IsLinearlyStableMatrix (misoSpatialJacobian misoPleiotropicWitnessField 0 0) ∧
      misoSpatialJacobian misoPleiotropicWitnessField 0 0 2 2 = 0 ∧
      ∃ X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4),
        X 0 = 0 ∧ (∀ᶠ I in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
          misoPleiotropicWitnessField (X I, I) = 0) ∧
        fderiv ℝ (fun I ↦ X I 3) (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hStrict : HasStrictFDerivAt misoPleiotropicWitnessField misoPleiotropicLinearMap
      ((0 : EuclideanSpace ℝ (Fin 4)), (0 : EuclideanSpace ℝ (Fin 2))) :=
    misoPleiotropicLinearMap.hasStrictFDerivAt
  obtain ⟨hJ, hSens⟩ := misoJacobian_and_sens_of_hasStrictFDerivAt hStrict
  have hAdm : IsAdmissibleMISO misoWitnessDigraph misoWitnessInputs
      misoPleiotropicWitnessField 0 0 := by
    refine ⟨by ext i; fin_cases i <;> simp [misoPleiotropicWitnessField],
      ⟨misoPleiotropicLinearMap, hStrict⟩, fun i j hij hnadj ↦ ?_, fun M j hj ↦ ?_⟩
    · rw [hJ i j]; fin_cases i <;> fin_cases j <;>
        simp_all [misoWitnessDigraph, misoPleiotropicLinearMap, misoPleiotropicWitnessField]
    · rw [hSens M j]; fin_cases M <;> fin_cases j <;>
        simp_all [misoWitnessInputs, misoPleiotropicLinearMap, misoPleiotropicWitnessField]
  have hStab : IsLinearlyStableMatrix (misoSpatialJacobian misoPleiotropicWitnessField 0 0) := by
    refine isLinearlyStableMatrix_fin4_block _ ?_ ?_ ?_ ?_
    · rw [hJ 0 0, hJ 0 1, hJ 0 2, hJ 0 3]
      simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
    · rw [hJ 1 0, hJ 1 1, hJ 1 2, hJ 1 3]
      simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
    · rw [hJ 2 2, hJ 3 3]; simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
    · rw [hJ 2 2, hJ 3 3, hJ 2 3, hJ 3 2]
      simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
  have h22 : misoSpatialJacobian misoPleiotropicWitnessField 0 0 2 2 = 0 := by
    rw [hJ 2 2]; simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
  obtain ⟨X, hX₀, hFX, ⟨_, hXStrict⟩, _⟩ := exists_implicitEq_and_gradient_miso 3 hAdm hStab
  have hfderiv0 : fderiv ℝ (fun I ↦ X I 3) (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix 3 hAdm hStab
      hX₀ hFX hXStrict.differentiableAt]
    intro M
    refine Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 4) fun c ↦ ?_
    by_cases hc3 : c = 3
    · subst hc3; rw [generalizedHomeostasisMatrix_apply_same, hSens M 2]
      fin_cases M <;> simp [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
    · rw [generalizedHomeostasisMatrix_apply_ne _ _ hc3, hJ 2 c]
      fin_cases c <;> simp_all [misoPleiotropicLinearMap, misoPleiotropicWitnessField]
  exact ⟨hAdm, hStab, h22, X, hX₀, hFX, hfderiv0⟩

/-- Linearly stable 2-input / 2-parameter MISO vector field on `misoWitnessDigraph` exhibiting
coincidental homeostasis at `(0, 0)` where `f_{2, x_2} = -1 ≠ 0` while `f_{3, x_0} = 0` and
`f_{3, x_1} = 0` vanish simultaneously. -/
noncomputable def misoCoincidentalWitnessField :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
  fun p ↦ WithLp.toLp 2 ![
    p.2 0 - p.1 0,
    p.2 1 - p.1 1,
    p.1 3 - p.1 2,
    p.1 0 * p.1 0 + p.1 1 * p.1 1 - p.1 2 - p.1 3]

private noncomputable def misoCoincidentalLinearMap :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 ![p.2 0 - p.1 0, p.2 1 - p.1 1, p.1 3 - p.1 2, - p.1 2 - p.1 3]
     map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring } :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap

private noncomputable def misoEmbedCoord3 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun t ↦ WithLp.toLp 2 ![0, 0, 0, t]
     map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp } :
    ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap

/-- **Joint analytical witness of coincidental MISO homeostasis**: `misoCoincidentalWitnessField`
is MISO-admissible and linearly stable at `(0, 0)`, the pleiotropic factor `f_{2, x_2} = -1` is
nonzero, both coincidental factors `f_{3, x_0} = 0` and `f_{3, x_1} = 0` vanish, and
`fderiv ℝ (fun I ↦ X I 3) 0 = 0`. -/
theorem misoCoincidentalWitness_admissible_stable_and_homeostatic :
    IsAdmissibleMISO misoWitnessDigraph misoWitnessInputs misoCoincidentalWitnessField 0 0 ∧
      IsLinearlyStableMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0) ∧
      misoSpatialJacobian misoCoincidentalWitnessField 0 0 2 2 ≠ 0 ∧
      misoSpatialJacobian misoCoincidentalWitnessField 0 0 3 0 = 0 ∧
      misoSpatialJacobian misoCoincidentalWitnessField 0 0 3 1 = 0 ∧
      ∃ X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4),
        X 0 = 0 ∧ (∀ᶠ I in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
          misoCoincidentalWitnessField (X I, I) = 0) ∧
        fderiv ℝ (fun I ↦ X I 3) (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hStrict : HasStrictFDerivAt misoCoincidentalWitnessField misoCoincidentalLinearMap
      ((0 : EuclideanSpace ℝ (Fin 4)), (0 : EuclideanSpace ℝ (Fin 2))) := by
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) := (0, 0)
    have hmul0 : HasStrictFDerivAt (fun x : ℝ ↦ x * x) (0 : ℝ →L[ℝ] ℝ) 0 := by
      convert (hasStrictFDerivAt_id (0 : ℝ)).mul (hasStrictFDerivAt_id (0 : ℝ)) using 1
      · ext x; rfl
      · ext; simp
    have hsq : ∀ idx : Fin 4, HasStrictFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1 idx * p.1 idx)
        (0 : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) p₀ := fun idx ↦ by
      have hc := (coordProj (Fin 4) idx).hasStrictFDerivAt.comp p₀
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 2))).hasStrictFDerivAt
      simpa [p₀, coordProj] using hmul0.comp p₀ hc
    have hrem := misoEmbedCoord3.hasStrictFDerivAt.comp p₀ ((hsq 0).add (hsq 1))
    have hsum := misoCoincidentalLinearMap.hasStrictFDerivAt.add hrem
    convert hsum using 1
    · ext p i; fin_cases i <;> simp [misoCoincidentalWitnessField, misoCoincidentalLinearMap,
        misoEmbedCoord3]; ring
    · simp
  obtain ⟨hJ, hSens⟩ := misoJacobian_and_sens_of_hasStrictFDerivAt hStrict
  have hAdm : IsAdmissibleMISO misoWitnessDigraph misoWitnessInputs
      misoCoincidentalWitnessField 0 0 := by
    refine ⟨by ext i; fin_cases i <;> simp [misoCoincidentalWitnessField],
      ⟨misoCoincidentalLinearMap, hStrict⟩, fun i j hij hnadj ↦ ?_, fun M j hj ↦ ?_⟩
    · rw [hJ i j]; fin_cases i <;> fin_cases j <;>
        simp_all [misoWitnessDigraph, misoCoincidentalLinearMap]
    · rw [hSens M j]; fin_cases M <;> fin_cases j <;>
        simp_all [misoWitnessInputs, misoCoincidentalLinearMap]
  have hStab : IsLinearlyStableMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0) := by
    refine isLinearlyStableMatrix_fin4_block _ ?_ ?_ ?_ ?_
    · rw [hJ 0 0, hJ 0 1, hJ 0 2, hJ 0 3]; simp [misoCoincidentalLinearMap]
    · rw [hJ 1 0, hJ 1 1, hJ 1 2, hJ 1 3]; simp [misoCoincidentalLinearMap]
    · rw [hJ 2 2, hJ 3 3]; simp [misoCoincidentalLinearMap]
    · rw [hJ 2 2, hJ 3 3, hJ 2 3, hJ 3 2]; simp [misoCoincidentalLinearMap]
  have h22 : misoSpatialJacobian misoCoincidentalWitnessField 0 0 2 2 ≠ 0 := by
    rw [hJ 2 2]; simp [misoCoincidentalLinearMap]
  have h30 : misoSpatialJacobian misoCoincidentalWitnessField 0 0 3 0 = 0 := by
    rw [hJ 3 0]; simp [misoCoincidentalLinearMap]
  have h31 : misoSpatialJacobian misoCoincidentalWitnessField 0 0 3 1 = 0 := by
    rw [hJ 3 1]; simp [misoCoincidentalLinearMap]
  obtain ⟨X, hX₀, hFX, ⟨_, hXStrict⟩, _⟩ := exists_implicitEq_and_gradient_miso 3 hAdm hStab
  have hfderiv0 : fderiv ℝ (fun I ↦ X I 3) (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix 3 hAdm hStab
      hX₀ hFX hXStrict.differentiableAt]
    intro M
    fin_cases M
    · refine Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 3) fun r ↦ ?_
      change generalizedHomeostasisMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0)
          (misoInputSensitivity misoCoincidentalWitnessField 0 0 0) 3 r 0 =
        generalizedHomeostasisMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0)
          (misoInputSensitivity misoCoincidentalWitnessField 0 0 0) 3 r 3
      rw [generalizedHomeostasisMatrix_apply_ne _ _ (by decide),
        generalizedHomeostasisMatrix_apply_same, hJ r 0, hSens 0 r]
      fin_cases r <;> simp [misoCoincidentalLinearMap]
    · refine Matrix.det_zero_of_column_eq (by decide : (1 : Fin 4) ≠ 3) fun r ↦ ?_
      change generalizedHomeostasisMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0)
          (misoInputSensitivity misoCoincidentalWitnessField 0 0 1) 3 r 1 =
        generalizedHomeostasisMatrix (misoSpatialJacobian misoCoincidentalWitnessField 0 0)
          (misoInputSensitivity misoCoincidentalWitnessField 0 0 1) 3 r 3
      rw [generalizedHomeostasisMatrix_apply_ne _ _ (by decide),
        generalizedHomeostasisMatrix_apply_same, hJ r 1, hSens 1 r]
      fin_cases r <;> simp [misoCoincidentalLinearMap]
  exact ⟨hAdm, hStab, h22, h30, h31, X, hX₀, hFX, hfderiv0⟩

end Witnesses

end Dynamics
