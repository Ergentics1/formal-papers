module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Topology of the Coordinate-Line Triangle Arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$

This module develops the real-projective topology of the standard coordinate-line triangle
arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$: scale-invariant quadratic coordinate ratios
`qRatio`, the six open coordinate segments `coordOpenEdge`, and the four open antipodal octants
`coordOctant`, together with their connectedness, exact endpoint closures, disjoint open covers, and
exact topological frontiers matching the boundary structure of
`TauCeti.SurfaceModel.hemiOctahedron`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LineArrangement.CoordinateTriangleTopology

/-- If a subspace `U` is covered by pairwise disjoint connected sets `A i = U ∩ W i` cut out by
open sets `W i`, then the connected component of any `x ∈ A i` in `U` equals `A i`. -/
theorem connectedComponentIn_eq_of_disjoint_open_cover {X ι : Type*} [TopologicalSpace X]
    {U : Set X} {A W : ι → Set X}
    (hcover : U = ⋃ i, A i) (hconn : ∀ i, IsConnected (A i)) (hopen : ∀ i, IsOpen (W i))
    (hinter : ∀ i, A i = U ∩ W i) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {i : ι} {x : X} (hx : x ∈ A i) : connectedComponentIn U x = A i := by
  have hAU : A i ⊆ U := hcover ▸ Set.subset_iUnion A i
  refine Set.Subset.antisymm ?_ ((hconn i).isPreconnected.subset_connectedComponentIn hx hAU)
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ▸ connectedComponentIn_subset U x hy)
  by_contra hnot
  have hne : j ≠ i := fun h ↦ hnot (h ▸ hj)
  let V₂ : Set X := ⋃ k ∈ ({i} : Set ι)ᶜ, W k
  have hsub : connectedComponentIn U x ⊆ W i ∪ V₂ := by
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover ▸ connectedComponentIn_subset U x hz)
    rw [hinter k] at hk
    by_cases hki : k = i
    · exact .inl (hki ▸ hk.2)
    · exact .inr (Set.mem_biUnion (Set.mem_compl_singleton_iff.mpr hki) hk.2)
  obtain ⟨z, hzC, hz₁, hz₂⟩ := isPreconnected_connectedComponentIn (W i) V₂ (hopen i)
    (isOpen_biUnion fun k _ ↦ hopen k) hsub
    ⟨x, mem_connectedComponentIn (hAU hx), (hinter i ▸ hx).2⟩
    ⟨y, hy, Set.mem_biUnion (Set.mem_compl_singleton_iff.mpr hne) (hinter j ▸ hj).2⟩
  obtain ⟨k, hki, hzk⟩ := Set.mem_iUnion₂.mp hz₂
  have hzU : z ∈ U := connectedComponentIn_subset U x hzC
  have hzAi : z ∈ A i := (hinter i).symm ▸ ⟨hzU, hz₁⟩
  have hzAk : z ∈ A k := (hinter k).symm ▸ ⟨hzU, hzk⟩
  exact Set.disjoint_left.mp (hdisj (Ne.symm (Set.mem_compl_singleton_iff.mp hki))) hzAi hzAk

/-- If a continuous ray `γ : ℝ → X` maps `(0, ∞)` into `S`, then `γ 0 ∈ closure S`. -/
theorem mem_closure_of_ray {X : Type*} [TopologicalSpace X] {S : Set X} {γ : ℝ → X}
    (hcont : Continuous γ) (hsub : ∀ t > 0, γ t ∈ S) : γ 0 ∈ closure S :=
  closure_mono (by rintro _ ⟨t, (ht : 0 < t), rfl⟩; exact hsub t ht)
    (image_closure_subset_closure_image (s := Set.Ioi (0 : ℝ)) hcont
      ⟨0, by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl, rfl⟩)

/-- Sign factor `±1` indexing the two open segments on each coordinate line. -/
def coordSign (s : Bool) : ℝ := if s then -1 else 1

/-- Representative sign vectors for the four antipodal octants of
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$
matching the four faces of `TauCeti.SurfaceModel.hemiOctahedron`. -/
def faceSign : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![-1, 1, 1]

lemma coordSign_sq (s : Bool) : coordSign s * coordSign s = 1 := by
  cases s <;> norm_num [coordSign]

lemma faceSign_sq (f : Fin 4) (i : Fin 3) : faceSign f i * faceSign f i = 1 := by
  fin_cases f <;> fin_cases i <;> norm_num [faceSign]

lemma faceSign_ne_zero (f : Fin 4) (i : Fin 3) : faceSign f i ≠ 0 := by
  fin_cases f <;> fin_cases i <;> norm_num [faceSign]

lemma coordSign_hemiOctahedronSide (f : Fin 4) (i : Fin 3) :
    coordSign (TauCeti.SurfaceModel.hemiOctahedronSide f i).2.1 =
      faceSign f ((TauCeti.SurfaceModel.hemiOctahedronSide f i).1 + 1) *
        faceSign f ((TauCeti.SurfaceModel.hemiOctahedronSide f i).1 + 2) := by
  fin_cases f <;> fin_cases i <;>
    norm_num [TauCeti.SurfaceModel.hemiOctahedronSide, coordSign, faceSign]

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def qNorm (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

lemma qNorm_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < qNorm x := by
  by_contra h
  apply hx
  ext i
  have hle : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 0 := not_lt.mp h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  fin_cases i <;> assumption

/-- Continuous scale-invariant quadratic coordinate ratio `[x] ↦ (x i * x j) / ‖x‖²` on
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
noncomputable def qRatio (i j : Fin 3) : ℙ ℝ (Fin 3 → ℝ) → ℝ :=
  Projectivization.lift (fun v ↦ (v.1 i * v.1 j) / qNorm v.1) fun v w t h ↦ by
    have ht : t ≠ 0 := fun h0 ↦ v.2 (by rw [h, h0, zero_smul])
    have hnw : qNorm w.1 ≠ 0 := (qNorm_pos w.2).ne'
    rw [h]
    simp only [qNorm, Pi.smul_apply, smul_eq_mul]
    field_simp [ht, hnw]

lemma qRatio_mk {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    qRatio i j (Projectivization.mk ℝ x hx) = (x i * x j) / qNorm x :=
  Projectivization.lift_mk _ _ _ _

lemma continuous_qRatio (i j : Fin 3) : Continuous (qRatio i j) := by
  rw [(Projectivization.isQuotientMap_mk' (K := ℝ) (V := Fin 3 → ℝ)).continuous_iff]
  change Continuous fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦ (v.1 i * v.1 j) / qNorm v.1
  have hcoord : ∀ k : Fin 3, Continuous fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦ v.1 k :=
    fun k ↦ (continuous_apply k).comp continuous_subtype_val
  refine ((hcoord i).mul (hcoord j)).div ?_ fun v ↦ (qNorm_pos v.2).ne'
  exact (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)

lemma mem_orthogonalLine_mk_single {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : Fin 3) :
    Projectivization.mk ℝ x hx ∈
        Projectivization.orthogonalLine (Projectivization.mk ℝ (Pi.single k 1) (by simp)) ↔
      x k = 0 := by
  rw [Projectivization.mem_orthogonalLine_iff, Projectivization.orthogonal_mk, dotProduct,
    Fin.sum_univ_three]
  fin_cases k <;> simp

lemma qRatio_self_eq_zero_iff {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : Fin 3) :
    qRatio k k (Projectivization.mk ℝ x hx) = 0 ↔ x k = 0 := by
  rw [qRatio_mk, div_eq_zero_iff]
  simp [(qNorm_pos hx).ne']

lemma mk_eq_mk_single_iff {x : Fin 3 → ℝ} (hx : x ≠ 0) (i : Fin 3) :
    Projectivization.mk ℝ x hx = Projectivization.mk ℝ (Pi.single i 1) (by simp) ↔
      x (i + 1) = 0 ∧ x (i + 2) = 0 := by
  rw [Projectivization.mk_eq_mk_iff ℝ]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrFun hc (i + 1)
    have h2 := congrFun hc (i + 2)
    have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
    have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
    simp [hne1, hne2] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    have hxi : x i ≠ 0 := fun h0 ↦ hx <| funext fun j ↦ by
      have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl <;> assumption
    refine ⟨Units.mk0 (x i) hxi, funext fun j ↦ ?_⟩
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · simp
    · have hne : i + 1 ≠ i := by fin_cases i <;> decide
      simp [hne, h1]
    · have hne : i + 2 ≠ i := by fin_cases i <;> decide
      simp [hne, h2]

/-- Open half-space cutting out one of the two open segments on the `k`-th coordinate line. -/
def coordSignOpen (k : Fin 3) (s : Bool) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | 0 < coordSign s * qRatio (k + 1) (k + 2) p}

/-- Open coordinate segment `(k, s)` on the `k`-th coordinate line `x_k = 0`. -/
def coordOpenEdge (k : Fin 3) (s : Bool) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | qRatio k k p = 0 ∧ 0 < coordSign s * qRatio (k + 1) (k + 2) p}

/-- Closed coordinate segment `(k, s)` on the `k`-th coordinate line `x_k = 0`. -/
def coordClosedEdge (k : Fin 3) (s : Bool) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | qRatio k k p = 0 ∧ 0 ≤ coordSign s * qRatio (k + 1) (k + 2) p}

/-- Open antipodal octant indexed by face `f : Fin 4` of `hemiOctahedron`. -/
def coordOctant (f : Fin 4) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ k : Fin 3, 0 < faceSign f (k + 1) * faceSign f (k + 2) * qRatio (k + 1) (k + 2) p}

/-- Closed antipodal octant indexed by face `f : Fin 4` of `hemiOctahedron`. -/
def coordClosedOctant (f : Fin 4) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ k : Fin 3, 0 ≤ faceSign f (k + 1) * faceSign f (k + 2) * qRatio (k + 1) (k + 2) p}

lemma mem_coordOpenEdge_mk {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : Fin 3) (s : Bool) :
    Projectivization.mk ℝ x hx ∈ coordOpenEdge k s ↔
      x k = 0 ∧ 0 < coordSign s * (x (k + 1) * x (k + 2)) := by
  have hn := qNorm_pos hx
  change qRatio k k _ = 0 ∧ 0 < coordSign s * qRatio (k + 1) (k + 2) _ ↔ _
  rw [qRatio_self_eq_zero_iff, qRatio_mk, ← mul_div_assoc, div_pos_iff_of_pos_right hn]

lemma mem_coordClosedEdge_mk {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : Fin 3) (s : Bool) :
    Projectivization.mk ℝ x hx ∈ coordClosedEdge k s ↔
      x k = 0 ∧ 0 ≤ coordSign s * (x (k + 1) * x (k + 2)) := by
  have hn := qNorm_pos hx
  change qRatio k k _ = 0 ∧ 0 ≤ coordSign s * qRatio (k + 1) (k + 2) _ ↔ _
  rw [qRatio_self_eq_zero_iff, qRatio_mk, ← mul_div_assoc, div_nonneg_iff]
  simp [hn.le, hn.not_ge]

lemma mem_coordOctant_mk {x : Fin 3 → ℝ} (hx : x ≠ 0) (f : Fin 4) :
    Projectivization.mk ℝ x hx ∈ coordOctant f ↔
      ∀ k : Fin 3, 0 < faceSign f (k + 1) * faceSign f (k + 2) * (x (k + 1) * x (k + 2)) := by
  have hn := qNorm_pos hx
  change (∀ k : Fin 3, 0 < faceSign f (k + 1) * faceSign f (k + 2) *
      qRatio (k + 1) (k + 2) _) ↔ _
  simp_rw [qRatio_mk, ← mul_div_assoc, div_pos_iff_of_pos_right hn]

lemma mem_coordClosedOctant_mk {x : Fin 3 → ℝ} (hx : x ≠ 0) (f : Fin 4) :
    Projectivization.mk ℝ x hx ∈ coordClosedOctant f ↔
      ∀ k : Fin 3, 0 ≤ faceSign f (k + 1) * faceSign f (k + 2) * (x (k + 1) * x (k + 2)) := by
  have hn := qNorm_pos hx
  change (∀ k : Fin 3, 0 ≤ faceSign f (k + 1) * faceSign f (k + 2) *
      qRatio (k + 1) (k + 2) _) ↔ _
  simp_rw [qRatio_mk, ← mul_div_assoc, div_nonneg_iff]
  simp [hn.le, hn.not_ge]

lemma isOpen_coordSignOpen (k : Fin 3) (s : Bool) : IsOpen (coordSignOpen k s) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_qRatio _ _))

lemma isClosed_coordClosedEdge (k : Fin 3) (s : Bool) : IsClosed (coordClosedEdge k s) :=
  (isClosed_eq (continuous_qRatio k k) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_qRatio _ _)))

lemma isOpen_coordOctant (f : Fin 4) : IsOpen (coordOctant f) := by
  have hEq : coordOctant f = ⋂ k : Fin 3,
      {p | 0 < faceSign f (k + 1) * faceSign f (k + 2) * qRatio (k + 1) (k + 2) p} := by
    ext p; simp [coordOctant]
  rw [hEq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (continuous_const.mul (continuous_qRatio _ _))

lemma isClosed_coordClosedOctant (f : Fin 4) : IsClosed (coordClosedOctant f) := by
  have hEq : coordClosedOctant f = ⋂ k : Fin 3,
      {p | 0 ≤ faceSign f (k + 1) * faceSign f (k + 2) * qRatio (k + 1) (k + 2) p} := by
    ext p; simp [coordClosedOctant]
  rw [hEq]
  exact isClosed_iInter fun k ↦
    isClosed_le continuous_const (continuous_const.mul (continuous_qRatio _ _))

private def edgeVec (a b : Fin 3) (s : Bool) (t : ℝ) : Fin 3 → ℝ :=
  fun j ↦ if j = a then 1 else if j = b then coordSign s * t else 0

private lemma edgeVec_ne_zero (a b : Fin 3) (s : Bool) (t : ℝ) : edgeVec a b s t ≠ 0 := fun h ↦ by
  have := congrFun h a; simp [edgeVec] at this

private lemma continuous_edgeRay (a b : Fin 3) (s : Bool) :
    Continuous fun t : ℝ ↦ Projectivization.mk ℝ (edgeVec a b s t) (edgeVec_ne_zero a b s t) :=
  Projectivization.continuous_mk (continuous_pi fun j ↦ by
    by_cases h1 : j = a
    · have : (fun t : ℝ ↦ edgeVec a b s t j) = fun _ ↦ 1 := funext fun _ ↦ by simp [edgeVec, h1]
      rw [this]; exact continuous_const
    · by_cases h2 : j = b
      · have : (fun t : ℝ ↦ edgeVec a b s t j) = fun t ↦ coordSign s * t :=
          funext fun _ ↦ by simp only [edgeVec, h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
        rw [this]; exact continuous_const.mul continuous_id
      · have : (fun t : ℝ ↦ edgeVec a b s t j) = fun _ ↦ 0 :=
          funext fun _ ↦ by simp only [edgeVec, h1, h2, ↓reduceIte]
        rw [this]; exact continuous_const) (edgeVec_ne_zero a b s)

theorem isConnected_coordOpenEdge (k : Fin 3) (s : Bool) :
    IsConnected (coordOpenEdge k s) := by
  let γ : ℝ → ℙ ℝ (Fin 3 → ℝ) :=
    fun t ↦ Projectivization.mk ℝ (edgeVec (k + 1) (k + 2) s t) (edgeVec_ne_zero _ _ s t)
  have h12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hk1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k ≠ k + 2 := by fin_cases k <;> decide
  have himg : coordOpenEdge k s = γ '' Set.Ioi (0 : ℝ) := by
    ext p
    induction p using Projectivization.ind with | h x hx =>
    rw [Set.mem_image]
    constructor
    · intro hp
      obtain ⟨hxk, hpos⟩ := (mem_coordOpenEdge_mk hx k s).mp hp
      have hx1 : x (k + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul, mul_zero] at hpos; exact lt_irrefl 0 hpos
      refine ⟨coordSign s * (x (k + 2) / x (k + 1)), ?_, ?_⟩
      · have hsq : 0 < x (k + 1) ^ 2 := sq_pos_of_ne_zero hx1
        have heq : coordSign s * (x (k + 2) / x (k + 1)) =
            (coordSign s * (x (k + 1) * x (k + 2))) / x (k + 1) ^ 2 := by field_simp [hx1]
        rw [heq]; exact div_pos hpos hsq
      · rw [Projectivization.mk_eq_mk_iff ℝ]
        refine ⟨Units.mk0 (x (k + 1))⁻¹ (inv_ne_zero hx1), funext fun j ↦ ?_⟩
        have hj : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases k <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl
        · simp [edgeVec, hk1, hk2, hxk]
        · simp [edgeVec, inv_mul_cancel₀ hx1]
        · simp only [edgeVec, h12.symm, ↓reduceIte, Units.smul_def, Pi.smul_apply, smul_eq_mul,
            Units.val_mk0]
          calc (x (k + 1))⁻¹ * x (k + 2)
              = (coordSign s * coordSign s) * (x (k + 2) / x (k + 1)) := by
                rw [coordSign_sq, one_mul, div_eq_inv_mul]
            _ = coordSign s * (coordSign s * (x (k + 2) / x (k + 1))) := by ring
    · rintro ⟨t, ht, hEq⟩
      rw [← hEq, mem_coordOpenEdge_mk]
      simp only [edgeVec, hk1, hk2, h12.symm, ↓reduceIte, one_mul]
      exact ⟨trivial, by rw [← mul_assoc, coordSign_sq, one_mul]; exact ht⟩
  rw [himg]
  exact isConnected_Ioi.image γ (continuous_edgeRay (k + 1) (k + 2) s).continuousOn

theorem closure_coordOpenEdge (k : Fin 3) (s : Bool) :
    closure (coordOpenEdge k s) = coordClosedEdge k s ∧
      coordClosedEdge k s = coordOpenEdge k s ∪
        {Projectivization.mk ℝ (Pi.single (k + 1) 1) (by simp),
          Projectivization.mk ℝ (Pi.single (k + 2) 1) (by simp)} := by
  have h12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hk1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k ≠ k + 2 := by fin_cases k <;> decide
  have hdecomp : coordClosedEdge k s = coordOpenEdge k s ∪
      {Projectivization.mk ℝ (Pi.single (k + 1) 1) (by simp),
        Projectivization.mk ℝ (Pi.single (k + 2) 1) (by simp)} := by
    ext p
    induction p using Projectivization.ind with | h x hx =>
    rw [mem_coordClosedEdge_mk hx, Set.mem_union, mem_coordOpenEdge_mk hx, Set.mem_insert_iff,
      Set.mem_singleton_iff, mk_eq_mk_single_iff hx, mk_eq_mk_single_iff hx]
    have h11 : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
    have h12' : k + 1 + 2 = k := by fin_cases k <;> decide
    have h21 : k + 2 + 1 = k := by fin_cases k <;> decide
    have h22 : k + 2 + 2 = k + 1 := by fin_cases k <;> decide
    rw [h11, h12', h21, h22]
    constructor
    · rintro ⟨hxk, hnn⟩
      rcases hnn.eq_or_lt with h0 | hlt
      · have hne : coordSign s ≠ 0 := by cases s <;> norm_num [coordSign]
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hne) with h1 | h2
        · exact .inr (.inr ⟨hxk, h1⟩)
        · exact .inr (.inl ⟨h2, hxk⟩)
      · exact .inl ⟨hxk, hlt⟩
    · rintro (⟨hxk, hlt⟩ | ⟨h2, hxk⟩ | ⟨hxk, h1⟩)
      · exact ⟨hxk, hlt.le⟩
      · exact ⟨hxk, by rw [h2, mul_zero, mul_zero]⟩
      · exact ⟨hxk, by rw [h1, zero_mul, mul_zero]⟩
  refine ⟨Set.Subset.antisymm (closure_minimal (fun p hp ↦ ⟨hp.1, hp.2.le⟩)
      (isClosed_coordClosedEdge k s)) ?_, hdecomp⟩
  rw [hdecomp]
  refine Set.union_subset subset_closure (Set.pair_subset ?_ ?_)
  · have h0 : Projectivization.mk ℝ (edgeVec (k + 1) (k + 2) s 0) (edgeVec_ne_zero _ _ s 0) =
        Projectivization.mk ℝ (Pi.single (k + 1) 1) (by simp) :=
      (mk_eq_mk_single_iff _ _).mpr <| by
        have h11 : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
        have h12' : k + 1 + 2 = k := by fin_cases k <;> decide
        simp [h11, h12', edgeVec, h12.symm, hk1]
    rw [← h0]
    refine mem_closure_of_ray (continuous_edgeRay (k + 1) (k + 2) s) fun t ht ↦ ?_
    rw [mem_coordOpenEdge_mk]
    simp only [edgeVec, hk1, hk2, h12.symm, ↓reduceIte, one_mul]
    exact ⟨trivial, by rw [← mul_assoc, coordSign_sq, one_mul]; exact ht⟩
  · have h0 : Projectivization.mk ℝ (edgeVec (k + 2) (k + 1) s 0) (edgeVec_ne_zero _ _ s 0) =
        Projectivization.mk ℝ (Pi.single (k + 2) 1) (by simp) :=
      (mk_eq_mk_single_iff _ _).mpr <| by
        have h21 : k + 2 + 1 = k := by fin_cases k <;> decide
        have h22 : k + 2 + 2 = k + 1 := by fin_cases k <;> decide
        simp [h21, h22, edgeVec, h12, hk2]
    rw [← h0]
    refine mem_closure_of_ray (continuous_edgeRay (k + 2) (k + 1) s) fun t ht ↦ ?_
    rw [mem_coordOpenEdge_mk]
    simp only [edgeVec, hk1, hk2, h12, ↓reduceIte, mul_one]
    exact ⟨trivial, by rw [← mul_assoc, coordSign_sq, one_mul]; exact ht⟩

private def octVec (f : Fin 4) (uv : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i ↦ faceSign f i * ![1, uv.1, uv.2] i

private lemma octVec_ne_zero (f : Fin 4) (uv : ℝ × ℝ) : octVec f uv ≠ 0 := fun h ↦ by
  have := congrFun h 0; simp [octVec, faceSign_ne_zero] at this

theorem isConnected_coordOctant (f : Fin 4) : IsConnected (coordOctant f) := by
  let ψ : ℝ × ℝ → ℙ ℝ (Fin 3 → ℝ) :=
    fun uv ↦ Projectivization.mk ℝ (octVec f uv) (octVec_ne_zero f uv)
  have hcont : Continuous ψ := Projectivization.continuous_mk (continuous_pi fun i ↦ by
    fin_cases i
    · change Continuous fun _ : ℝ × ℝ ↦ faceSign f 0 * 1
      exact continuous_const
    · change Continuous fun uv : ℝ × ℝ ↦ faceSign f 1 * uv.1
      exact continuous_const.mul continuous_fst
    · change Continuous fun uv : ℝ × ℝ ↦ faceSign f 2 * uv.2
      exact continuous_const.mul continuous_snd) (octVec_ne_zero f)
  have himg : coordOctant f = ψ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext p
    induction p using Projectivization.ind with | h x hx =>
    rw [Set.mem_image]
    constructor
    · intro hp
      have hpos := (mem_coordOctant_mk hx f).mp hp
      have hx0 : x 0 ≠ 0 := fun h0 ↦ by
        have := hpos 1
        rw [show (1 : Fin 3) + 2 = 0 by decide, h0, mul_zero, mul_zero] at this
        exact lt_irrefl 0 this
      refine ⟨(faceSign f 0 * faceSign f 1 * (x 1 / x 0),
        faceSign f 0 * faceSign f 2 * (x 2 / x 0)), ⟨?_, ?_⟩, ?_⟩
      · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        have heq : faceSign f 0 * faceSign f 1 * (x 1 / x 0) =
            (faceSign f 0 * faceSign f 1 * (x 0 * x 1)) / x 0 ^ 2 := by field_simp [hx0]
        rw [heq]; exact div_pos (by simpa [mul_comm] using hpos 2) hsq
      · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        have heq : faceSign f 0 * faceSign f 2 * (x 2 / x 0) =
            (faceSign f 2 * faceSign f 0 * (x 2 * x 0)) / x 0 ^ 2 := by field_simp [hx0]
        rw [heq]; exact div_pos (hpos 1) hsq
      · rw [Projectivization.mk_eq_mk_iff ℝ]
        refine ⟨Units.mk0 (faceSign f 0 * (x 0)⁻¹)
          (mul_ne_zero (faceSign_ne_zero f 0) (inv_ne_zero hx0)), funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [octVec, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
          change faceSign f 0 * (x 0)⁻¹ * x 0 = faceSign f 0 * 1
          rw [mul_assoc, inv_mul_cancel₀ hx0]
        · simp only [octVec, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
          change faceSign f 0 * (x 0)⁻¹ * x 1 =
            faceSign f 1 * (faceSign f 0 * faceSign f 1 * (x 1 / x 0))
          calc faceSign f 0 * (x 0)⁻¹ * x 1
              = (faceSign f 1 * faceSign f 1) * faceSign f 0 * (x 1 / x 0) := by
                rw [faceSign_sq, one_mul]; ring
            _ = faceSign f 1 * (faceSign f 0 * faceSign f 1 * (x 1 / x 0)) := by ring
        · simp only [octVec, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
          change faceSign f 0 * (x 0)⁻¹ * x 2 =
            faceSign f 2 * (faceSign f 0 * faceSign f 2 * (x 2 / x 0))
          calc faceSign f 0 * (x 0)⁻¹ * x 2
              = (faceSign f 2 * faceSign f 2) * faceSign f 0 * (x 2 / x 0) := by
                rw [faceSign_sq, one_mul]; ring
            _ = faceSign f 2 * (faceSign f 0 * faceSign f 2 * (x 2 / x 0)) := by ring
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
      have hu' : 0 < u := hu
      have hv' : 0 < v := hv
      rw [← hEq, mem_coordOctant_mk]
      intro k
      dsimp only [octVec]
      have hsq : faceSign f (k + 1) * faceSign f (k + 2) *
          (faceSign f (k + 1) * ![1, u, v] (k + 1) * (faceSign f (k + 2) * ![1, u, v] (k + 2))) =
          ![1, u, v] (k + 1) * ![1, u, v] (k + 2) := by
        calc _ = (faceSign f (k + 1) * faceSign f (k + 1)) *
              (faceSign f (k + 2) * faceSign f (k + 2)) *
              (![1, u, v] (k + 1) * ![1, u, v] (k + 2)) := by ring
          _ = _ := by rw [faceSign_sq, faceSign_sq, one_mul, one_mul]
      rw [hsq]
      fin_cases k
      · exact mul_pos hu' hv'
      · simpa using hv'
      · simpa using hu'
  rw [himg]
  exact (isConnected_Ioi.prod isConnected_Ioi).image ψ hcont.continuousOn

theorem closure_coordOctant (f : Fin 4) : closure (coordOctant f) = coordClosedOctant f := by
  refine Set.Subset.antisymm
    (closure_minimal (fun p hp k ↦ (hp k).le) (isClosed_coordClosedOctant f)) ?_
  intro p hp
  induction p using Projectivization.ind with | h x hx =>
  have hnn := (mem_coordClosedOctant_mk hx f).mp hp
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, x i ≠ 0 := Function.ne_iff.mp hx
  let ε : ℝ := if 0 < faceSign f i₀ * x i₀ then 1 else -1
  have hε_sq : ε * ε = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have hε_ne : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  let y : Fin 3 → ℝ := ε • x
  have hy_pos0 : 0 < faceSign f i₀ * y i₀ := by
    have hnz : faceSign f i₀ * x i₀ ≠ 0 := mul_ne_zero (faceSign_ne_zero f i₀) hi₀
    dsimp [y, ε]; split_ifs with h
    · rw [one_mul]; exact h
    · have hlt : faceSign f i₀ * x i₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hnz
      linarith
  have hy_nn : ∀ j : Fin 3, 0 ≤ faceSign f j * y j := by
    intro j
    by_cases hji : j = i₀
    · exact hji ▸ hy_pos0.le
    · have hprod : 0 ≤ (faceSign f i₀ * y i₀) * (faceSign f j * y j) := by
        have hk : ∃ k : Fin 3, (k + 1 = i₀ ∧ k + 2 = j) ∨ (k + 1 = j ∧ k + 2 = i₀) := by
          revert hji; fin_cases i₀ <;> fin_cases j <;> decide
        obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hk
        · have heq : (faceSign f (k + 1) * y (k + 1)) * (faceSign f (k + 2) * y (k + 2)) =
              (ε * ε) * (faceSign f (k + 1) * faceSign f (k + 2) * (x (k + 1) * x (k + 2))) := by
            simp only [y, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq, hε_sq, one_mul]; exact hnn k
        · have heq : (faceSign f (k + 2) * y (k + 2)) * (faceSign f (k + 1) * y (k + 1)) =
              (ε * ε) * (faceSign f (k + 1) * faceSign f (k + 2) * (x (k + 1) * x (k + 2))) := by
            simp only [y, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq, hε_sq, one_mul]; exact hnn k
      exact nonneg_of_mul_nonneg_right hprod hy_pos0
  let v : ℝ → Fin 3 → ℝ := fun t i ↦ y i + max t 0 * faceSign f i
  have hv_ne : ∀ t, v t ≠ 0 := fun t h0 ↦ by
    have hval : v t i₀ = 0 := by simpa using congrFun h0 i₀
    have hpos : 0 < faceSign f i₀ * v t i₀ := by
      dsimp [v]
      calc 0 < faceSign f i₀ * y i₀ + max t 0 := by linarith [le_max_right t 0]
        _ = faceSign f i₀ * y i₀ + max t 0 * (faceSign f i₀ * faceSign f i₀) := by
          rw [faceSign_sq, mul_one]
        _ = faceSign f i₀ * (y i₀ + max t 0 * faceSign f i₀) := by ring
    rw [hval, mul_zero] at hpos; exact lt_irrefl 0 hpos
  let γ : ℝ → ℙ ℝ (Fin 3 → ℝ) := fun t ↦ Projectivization.mk ℝ (v t) (hv_ne t)
  have hγ0 : γ 0 = Projectivization.mk ℝ x hx := by
    rw [Projectivization.mk_eq_mk_iff ℝ]
    exact ⟨Units.mk0 ε hε_ne, funext fun i ↦ by simp [v, y, Units.smul_def]⟩
  rw [← hγ0]
  refine mem_closure_of_ray (Projectivization.continuous_mk (continuous_pi fun i ↦
    continuous_const.add ((continuous_id.max continuous_const).mul continuous_const)) hv_ne)
    fun t ht ↦ (mem_coordOctant_mk (hv_ne t) f).mpr fun k ↦ ?_
  have hpos : ∀ i : Fin 3, 0 < faceSign f i * v t i := fun i ↦ by
    dsimp [v]
    calc 0 < faceSign f i * y i + max t 0 := by linarith [hy_nn i, le_max_left t 0]
      _ = faceSign f i * y i + max t 0 * (faceSign f i * faceSign f i) := by
        rw [faceSign_sq, mul_one]
      _ = faceSign f i * (y i + max t 0 * faceSign f i) := by ring
  have heq : faceSign f (k + 1) * faceSign f (k + 2) * (v t (k + 1) * v t (k + 2)) =
      (faceSign f (k + 1) * v t (k + 1)) * (faceSign f (k + 2) * v t (k + 2)) := by ring
  rw [heq]; exact mul_pos (hpos (k + 1)) (hpos (k + 2))

theorem pairwise_disjoint_coordOpenEdge :
    Pairwise fun a b : Fin 3 × Bool ↦ Disjoint (coordOpenEdge a.1 a.2) (coordOpenEdge b.1 b.2) := by
  rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  induction p using Projectivization.ind with | h x hx =>
  obtain ⟨hk₁, hs₁⟩ := (mem_coordOpenEdge_mk hx k₁ s₁).mp hp₁
  obtain ⟨hk₂, hs₂⟩ := (mem_coordOpenEdge_mk hx k₂ s₂).mp hp₂
  by_cases hk : k₁ = k₂
  · subst hk
    have hs : s₁ ≠ s₂ := fun h ↦ hne (Prod.ext rfl h)
    cases s₁ <;> cases s₂ <;> simp_all [coordSign] <;> linarith
  · have hmul : x (k₁ + 1) * x (k₁ + 2) = 0 := by
      have h : k₁ + 1 = k₂ ∨ k₁ + 2 = k₂ := by revert hk; fin_cases k₁ <;> fin_cases k₂ <;> decide
      rcases h with h1 | h2
      · rw [h1, hk₂, zero_mul]
      · rw [h2, hk₂, mul_zero]
    rw [hmul, mul_zero] at hs₁; exact lt_irrefl 0 hs₁

theorem pairwise_disjoint_coordOctant :
    Pairwise fun f₁ f₂ : Fin 4 ↦ Disjoint (coordOctant f₁) (coordOctant f₂) := by
  intro f₁ f₂ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  induction p using Projectivization.ind with | h x hx =>
  have h1 := (mem_coordOctant_mk hx f₁).mp hp₁
  have h2 := (mem_coordOctant_mk hx f₂).mp hp₂
  fin_cases f₁ <;> fin_cases f₂ <;> first | exact hne rfl |
    (have := h1 1; have := h2 1; norm_num [faceSign] at *; linarith) |
    (have := h1 2; have := h2 2; norm_num [faceSign] at *; linarith)

lemma mul_eq_zero_of_mk_eq_mk_single {x : Fin 3 → ℝ} (hx : x ≠ 0) {k j : Fin 3}
    (h : Projectivization.mk ℝ x hx = Projectivization.mk ℝ (Pi.single j 1) (by simp)) :
    x (k + 1) * x (k + 2) = 0 := by
  have hEq := (mk_eq_mk_single_iff hx j).mp h
  have hjc : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases k <;> fin_cases j <;> decide
  rcases hjc with rfl | rfl | rfl
  · rw [hEq.1, zero_mul]
  · rw [show k + 2 = k + 1 + 1 by fin_cases k <;> decide, hEq.1, mul_zero]
  · rw [show k + 1 = k + 2 + 2 by fin_cases k <;> decide, hEq.2, zero_mul]

theorem line_sdiff_range_single_eq_union_coordOpenEdge (k : Fin 3) :
    Projectivization.orthogonalLine (Projectivization.mk ℝ (Pi.single k 1) (by simp)) \
        Set.range (fun i : Fin 3 ↦ Projectivization.mk ℝ (Pi.single i 1) (by simp)) =
      coordOpenEdge k false ∪ coordOpenEdge k true := by
  ext p
  induction p using Projectivization.ind with | h x hx =>
  rw [Set.mem_sdiff, mem_orthogonalLine_mk_single hx, Set.mem_range, Set.mem_union,
    mem_coordOpenEdge_mk hx, mem_coordOpenEdge_mk hx]
  constructor
  · rintro ⟨hxk, hnot⟩
    have hmul_ne : x (k + 1) * x (k + 2) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · refine hnot ⟨k + 2, ((mk_eq_mk_single_iff hx _).mpr ?_).symm⟩
        have ha : k + 2 + 1 = k := by fin_cases k <;> decide
        have hb : k + 2 + 2 = k + 1 := by fin_cases k <;> decide
        exact ⟨by rw [ha]; exact hxk, by rw [hb]; exact h1⟩
      · refine hnot ⟨k + 1, ((mk_eq_mk_single_iff hx _).mpr ?_).symm⟩
        have ha : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
        have hb : k + 1 + 2 = k := by fin_cases k <;> decide
        exact ⟨by rw [ha]; exact h2, by rw [hb]; exact hxk⟩
    rcases lt_or_gt_of_ne hmul_ne with hlt | hgt
    · exact .inr ⟨hxk, by simp [coordSign]; linarith⟩
    · exact .inl ⟨hxk, by simp [coordSign]; linarith⟩
  · rintro (⟨hxk, hpos⟩ | ⟨hxk, hpos⟩)
    · refine ⟨hxk, fun ⟨j, hj⟩ ↦ ?_⟩
      rw [mul_eq_zero_of_mk_eq_mk_single hx hj.symm, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · refine ⟨hxk, fun ⟨j, hj⟩ ↦ ?_⟩
      rw [mul_eq_zero_of_mk_eq_mk_single hx hj.symm, mul_zero] at hpos; exact lt_irrefl 0 hpos

theorem coordOpenEdge_eq_inter_coordSignOpen (k : Fin 3) (b : Bool) :
    coordOpenEdge k b = (coordOpenEdge k false ∪ coordOpenEdge k true) ∩ coordSignOpen k b := by
  refine Set.Subset.antisymm (fun p hp ↦ ⟨by cases b <;> simp [hp], hp.2⟩) ?_
  rintro p ⟨hpL, hpS⟩
  rcases hpL with h | h
  · cases b
    · exact h
    · have h1 : 0 < coordSign false * qRatio (k + 1) (k + 2) p := h.2
      have h2 : 0 < coordSign true * qRatio (k + 1) (k + 2) p := hpS
      simp only [coordSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h1 h2; linarith
  · cases b
    · have h1 : 0 < coordSign true * qRatio (k + 1) (k + 2) p := h.2
      have h2 : 0 < coordSign false * qRatio (k + 1) (k + 2) p := hpS
      simp only [coordSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h1 h2; linarith
    · exact h

theorem compl_iUnion_orthogonalLine_eq_iUnion_coordOctant :
    (⋃ k : Fin 3, Projectivization.orthogonalLine
        (Projectivization.mk ℝ (Pi.single k 1) (by simp)))ᶜ =
      ⋃ f : Fin 4, coordOctant f := by
  ext p
  induction p using Projectivization.ind with | h x hx =>
  simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_orthogonalLine_mk_single hx, not_exists,
    mem_coordOctant_mk hx]
  constructor
  · intro hne
    have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
    rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with h01 | h01 <;>
      rcases lt_or_gt_of_ne (mul_ne_zero h0 h2) with h02 | h02
    · refine ⟨3, fun k ↦ ?_⟩
      have h12 : 0 < x 1 * x 2 := by
        have : 0 < (x 0 * x 1) * (x 0 * x 2) := mul_pos_of_neg_of_neg h01 h02
        nlinarith [sq_pos_of_ne_zero h0]
      fin_cases k <;> norm_num [faceSign] <;> linarith
    · refine ⟨2, fun k ↦ ?_⟩
      have h12 : x 1 * x 2 < 0 := by
        have : (x 0 * x 1) * (x 0 * x 2) < 0 := mul_neg_of_neg_of_pos h01 h02
        nlinarith [sq_pos_of_ne_zero h0]
      fin_cases k <;> norm_num [faceSign] <;> linarith
    · refine ⟨1, fun k ↦ ?_⟩
      have h12 : x 1 * x 2 < 0 := by
        have : (x 0 * x 1) * (x 0 * x 2) < 0 := mul_neg_of_pos_of_neg h01 h02
        nlinarith [sq_pos_of_ne_zero h0]
      fin_cases k <;> norm_num [faceSign] <;> linarith
    · refine ⟨0, fun k ↦ ?_⟩
      have h12 : 0 < x 1 * x 2 := by
        have : 0 < (x 0 * x 1) * (x 0 * x 2) := mul_pos h01 h02
        nlinarith [sq_pos_of_ne_zero h0]
      fin_cases k <;> norm_num [faceSign] <;> linarith
  · rintro ⟨f, hpos⟩ k hxk
    have hp := hpos (k + 2)
    rw [show k + 2 + 1 = k by fin_cases k <;> decide, hxk, zero_mul, mul_zero] at hp
    exact lt_irrefl 0 hp

theorem frontier_coordOctant_eq_iUnion_closure_coordOpenEdge (f : Fin 4) :
    frontier (coordOctant f) =
      ⋃ i : Fin 3, closure (coordOpenEdge (TauCeti.SurfaceModel.hemiOctahedronSide f i).1
        (TauCeti.SurfaceModel.hemiOctahedronSide f i).2.1) := by
  rw [frontier, (isOpen_coordOctant f).interior_eq, closure_coordOctant f]
  ext p
  induction p using Projectivization.ind with | h x hx =>
  rw [Set.mem_sdiff, mem_coordClosedOctant_mk hx f, mem_coordOctant_mk hx f, Set.mem_iUnion]
  simp_rw [(closure_coordOpenEdge _ _).1, mem_coordClosedEdge_mk hx,
    coordSign_hemiOctahedronSide]
  constructor
  · rintro ⟨hnn, hnot⟩
    push Not at hnot
    obtain ⟨k, hk_le⟩ := hnot
    have hmul0 : x (k + 1) * x (k + 2) = 0 :=
      (mul_eq_zero.mp (le_antisymm hk_le (hnn k))).resolve_left
        (mul_ne_zero (faceSign_ne_zero f (k + 1)) (faceSign_ne_zero f (k + 2)))
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, x m = 0 := by
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact ⟨k + 1, h1⟩
      · exact ⟨k + 2, h2⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (TauCeti.SurfaceModel.hemiOctahedronSide f i).1 = m := by
      fin_cases f <;> fin_cases m <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    exact ⟨i, hi ▸ hm, hi ▸ hnn m⟩
  · rintro ⟨i, hxi, hside_nn⟩
    generalize (TauCeti.SurfaceModel.hemiOctahedronSide f i).1 = m at hxi hside_nn
    refine ⟨fun k ↦ ?_, fun hall ↦ ?_⟩
    · by_cases hkm : k = m
      · exact hkm ▸ hside_nn
      · have hc : k + 1 = m ∨ k + 2 = m := by
          revert hkm; fin_cases k <;> fin_cases m <;> decide
        rcases hc with h1 | h2
        · rw [h1, hxi, zero_mul, mul_zero]
        · rw [h2, hxi, mul_zero, mul_zero]
    · have hp := hall (m + 2)
      rw [show m + 2 + 1 = m by fin_cases m <;> decide, hxi, zero_mul, mul_zero] at hp
      exact lt_irrefl 0 hp

end LineArrangement.CoordinateTriangleTopology
