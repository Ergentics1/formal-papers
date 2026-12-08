module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Combinatorial Ideal Triangulations and Concave Variational Criteria

Reusable Layer 3 combinatorial and analytic foundations for ideal triangulations of punctured
oriented surfaces $S_{g, n}$ ($g > 1$, $n > 0$), prescribed cusp curvatures and discrete
Gauss--Bonnet identities, diagonally dominated negative-definite Hessians, strict concavity from
negative directional second derivatives, and variational uniqueness of interior maxima.

## Main declarations

* `HyperbolicSurface.eulerChar`, `HyperbolicSurface.absEulerChar`,
  `HyperbolicSurface.idealTriangleCount`, `HyperbolicSurface.idealEdgeCount`: Euler characteristic
  and face/edge counts of ideal triangulations of $S_{g, n}$, with `eulerChar_neg`,
  `neg_eulerChar_eq`, `three_mul_idealTriangleCount_eq_two_mul_idealEdgeCount`,
  `idealTriangleCount_sub_idealEdgeCount_eq_eulerChar`,
  `idealTriangleCount_sub_idealEdgeCount_eq_neg_eulerChar`,
  `idealEdgeCount_sub_idealTriangleCount_eq_neg_eulerChar`, `six_le_idealTriangleCount`, and
  `nine_le_idealEdgeCount`.
* `HyperbolicSurface.TriangleSide`, `HyperbolicSurface.IdealTriangulation`: bundled combinatorial
  ideal triangulation of $S_{g, n}$ (allowing loops, multiple edges, and self-glued faces, with
  single-orbit cusp fibers under vertex rotation), with `IdealTriangulation.orientedEdgeReverse`,
  `IdealTriangulation.sideEquivOrientedEdge`, `IdealTriangulation.cornerRotate`,
  `IdealTriangulation.cornerRotatePerm`,
  `IdealTriangulation.cornerVertex_eq_iff_exists_iterate_cornerRotate`,
  `IdealTriangulation.cornerOrbitEquivCusp`, oriented edge partitions (`orientedEdgesFrom`,
  `properOrientedEdgesFrom`, `loopOrientedEdgesAt`, `directedProperEdges`), `card_corners_at_le`,
  and `hessian_row_sum_orientedEdges_identity`.
* `HyperbolicSurface.IsAdmissibleCurvature`, `HyperbolicSurface.isAdmissibleCurvature_iff`,
  `HyperbolicSurface.isAdmissibleCurvature_iff_sum_coneAngle_lt`,
  `HyperbolicSurface.isAdmissibleCurvature_zero`,
  `HyperbolicSurface.IdealTriangulation.sum_curvature_eq_two_pi_euler_add_area`,
  `HyperbolicSurface.IdealTriangulation.isAdmissibleCurvature_of_pos_area`: admissible prescribed
  cusp curvatures and discrete Gauss--Bonnet.
* `HyperbolicSurface.quadraticForm_eq_sub_sq_add_rowSum`,
  `HyperbolicSurface.quadraticForm_neg_of_offDiag_nonneg_of_rowSum_neg`,
  `HyperbolicSurface.strictConcaveOn_univ_of_deriv2_neg`,
  `HyperbolicSurface.strictConcaveOn_univ_of_hasDerivAt2_neg`,
  `HyperbolicSurface.lt_of_strictConcaveOn_of_isMaxOn_interior`,
  `HyperbolicSurface.strictConcaveOn_sub_lt_fderiv`,
  `HyperbolicSurface.existsUnique_critical_of_strictConcaveOn_of_isMaxOn_interior`,
  `HyperbolicSurface.existsUnique_fderiv_zero_of_strictConcaveOn_of_isMaxOn_interior`: negative
  definiteness of diagonally dominated symmetric matrices, strict concavity, and uniqueness of
  interior critical points.
* `HyperbolicSurface.genusTwoTwoCuspTriangulation`,
  `HyperbolicSurface.genusTwoThreeCuspTriangulation`,
  `HyperbolicSurface.genusTwoThreeCuspTriangulation_directedProperEdges_zero_two`,
  `HyperbolicSurface.octahedronGlue`, `HyperbolicSurface.not_exists_idealTriangulation_octahedron`,
  `HyperbolicSurface.isAdmissibleCurvature_witness`,
  `HyperbolicSurface.not_isAdmissibleCurvature_of_ge_two_pi`,
  `HyperbolicSurface.not_isAdmissibleCurvature_of_sum_le`: explicit nontrivial witnesses.
-/

@[expose] public section

open scoped Topology

namespace HyperbolicSurface

/-! ### Euler characteristic and combinatorial face/edge counts -/

/-- The Euler characteristic `χ(S_{g, n}) = 2 - 2g - n` of a genus-`g` surface with `n`
punctures. -/
def eulerChar (g n : ℕ) : ℤ := 2 - 2 * (g : ℤ) - (n : ℤ)

theorem eulerChar_def (g n : ℕ) : eulerChar g n = 2 - 2 * (g : ℤ) - (n : ℤ) := rfl

/-- The nonnegative magnitude `n + 2g - 2` of the Euler characteristic of `S_{g, n}` (equal to
`-χ(S_{g, n})` whenever `2 ≤ n + 2g`). -/
def absEulerChar (g n : ℕ) : ℕ := n + 2 * g - 2

theorem absEulerChar_def (g n : ℕ) : absEulerChar g n = n + 2 * g - 2 := rfl

/-- The number `2(n + 2g - 2)` of faces in an ideal triangulation of `S_{g, n}`. -/
def idealTriangleCount (g n : ℕ) : ℕ := 2 * absEulerChar g n

theorem idealTriangleCount_def (g n : ℕ) : idealTriangleCount g n = 2 * absEulerChar g n := rfl

/-- The number `3(n + 2g - 2)` of undirected edges in an ideal triangulation of `S_{g, n}`. -/
def idealEdgeCount (g n : ℕ) : ℕ := 3 * absEulerChar g n

theorem idealEdgeCount_def (g n : ℕ) : idealEdgeCount g n = 3 * absEulerChar g n := rfl

/-- For `g > 1` and `n > 0`, the absolute Euler characteristic `n + 2g - 2` is at least `3`. -/
theorem three_le_absEulerChar {g n : ℕ} (hg : 1 < g) (hn : 0 < n) : 3 ≤ absEulerChar g n := by
  rw [absEulerChar_def]; omega

/-- For `g > 1` and `n > 0`, the Euler characteristic `χ(S_{g, n})` is strictly negative. -/
theorem eulerChar_neg {g n : ℕ} (hg : 1 < g) (hn : 0 < n) : eulerChar g n < 0 := by
  rw [eulerChar_def]; omega

/-- For `g > 1` and `n > 0`, `-χ(S_{g, n})` equals `absEulerChar g n`. -/
theorem neg_eulerChar_eq {g n : ℕ} (hg : 1 < g) (hn : 0 < n) :
    -eulerChar g n = (absEulerChar g n : ℤ) := by
  rw [eulerChar_def, absEulerChar_def]; omega

/-- Every ideal triangulation satisfies the double-counting identity `3 |F| = 2 |E|`. -/
theorem three_mul_idealTriangleCount_eq_two_mul_idealEdgeCount (g n : ℕ) :
    3 * idealTriangleCount g n = 2 * idealEdgeCount g n := by
  rw [idealTriangleCount_def, idealEdgeCount_def]; ring

/-- The integer face-minus-edge count `|F| - |E|` equals `χ(S_{g, n}) = -absEulerChar g n` for
`g > 1`, `n > 0`. -/
theorem idealTriangleCount_sub_idealEdgeCount_eq_eulerChar {g n : ℕ} (hg : 1 < g) (hn : 0 < n) :
    (idealTriangleCount g n : ℤ) - (idealEdgeCount g n : ℤ) = eulerChar g n := by
  rw [idealTriangleCount_def, idealEdgeCount_def, eulerChar_def, absEulerChar_def]; omega

/-- For all `g` and `n`, the integer face-minus-edge count `|F| - |E|` equals
`-(absEulerChar g n : ℤ)`. -/
theorem idealTriangleCount_sub_idealEdgeCount_eq_neg_eulerChar (g n : ℕ) :
    (idealTriangleCount g n : ℤ) - (idealEdgeCount g n : ℤ) = -(absEulerChar g n : ℤ) := by
  rw [idealTriangleCount_def, idealEdgeCount_def]; push_cast; ring

/-- The integer edge-minus-face count `|E| - |F|` equals `-χ(S_{g, n})` for `g > 1`, `n > 0`. -/
theorem idealEdgeCount_sub_idealTriangleCount_eq_neg_eulerChar {g n : ℕ} (hg : 1 < g) (hn : 0 < n) :
    (idealEdgeCount g n : ℤ) - (idealTriangleCount g n : ℤ) = -eulerChar g n := by
  rw [idealTriangleCount_def, idealEdgeCount_def, eulerChar_def, absEulerChar_def]; omega

/-- The natural-number difference `|E| - |F|` equals `absEulerChar g n`. -/
theorem idealEdgeCount_sub_idealTriangleCount_eq_absEulerChar (g n : ℕ) :
    idealEdgeCount g n - idealTriangleCount g n = absEulerChar g n := by
  rw [idealEdgeCount_def, idealTriangleCount_def]; omega

/-- Every ideal triangulation of `S_{g, n}` (`g > 1`, `n > 0`) has at least `6` faces. -/
theorem six_le_idealTriangleCount {g n : ℕ} (hg : 1 < g) (hn : 0 < n) :
    6 ≤ idealTriangleCount g n := by
  rw [idealTriangleCount_def]; have := three_le_absEulerChar hg hn; omega

/-- Every ideal triangulation of `S_{g, n}` (`g > 1`, `n > 0`) has at least `9` edges. -/
theorem nine_le_idealEdgeCount {g n : ℕ} (hg : 1 < g) (hn : 0 < n) :
    9 ≤ idealEdgeCount g n := by
  rw [idealEdgeCount_def]; have := three_le_absEulerChar hg hn; omega

/-! ### Combinatorial ideal triangulations and oriented edge partitions -/

/-- A triangle side `(f, k)` in a triangulation with face set `F`: side `k` of face `f` lies
opposite corner `k` and connects corners `k + 1` and `k + 2` in cyclic `Fin 3` order. -/
abbrev TriangleSide (F : Type*) := F × Fin 3

/-- A combinatorial ideal triangulation of a punctured oriented surface `S_{g, n}` (`g > 1`,
`n > 0`) with face type `F` and undirected edge type `E`, allowing loops, multiple edges, and
self-glued triangles. Side `(f, k)` lies opposite corner `k`, runs from corner `k + 1` to corner
`k + 2`, and is glued to a distinct side `glue (f, k)` along the same edge with opposite
orientation. The dual graph on faces is connected and each cusp fiber of `cornerVertex` is a single
orbit under the vertex-rotation step `(f, k) ↦ ((glue (f, k + 2)).1, (glue (f, k + 2)).2 + 2)`, so
the quotient surface is a genuine connected oriented surface of genus `g` with `n` cusps. -/
@[ext]
structure IdealTriangulation (g n : ℕ) (F E : Type*) [Fintype F] [Fintype E] where
  /-- Genus strictly exceeds `1`. -/
  one_lt_genus : 1 < g
  /-- Number of cusps is positive. -/
  cusp_pos : 0 < n
  /-- Side-gluing involution pairing each triangle side with the opposite side across its edge. -/
  glue : F × Fin 3 → F × Fin 3
  /-- Side gluing is an involution. -/
  glue_involutive : Function.Involutive glue
  /-- No side is glued to itself. -/
  glue_ne : ∀ s, glue s ≠ s
  /-- Undirected edge carried by each triangle side. -/
  edgeOf : F × Fin 3 → E
  /-- Glued sides lie on the same undirected edge. -/
  edgeOf_glue : ∀ s, edgeOf (glue s) = edgeOf s
  /-- Two sides share an edge if and only if they coincide or are glued to each other. -/
  edgeOf_eq_iff : ∀ s t, edgeOf s = edgeOf t ↔ t = s ∨ t = glue s
  /-- Every undirected edge is realized by a triangle side. -/
  surjective_edgeOf : Function.Surjective edgeOf
  /-- Orientation flag of a side relative to the reference orientation of its undirected edge. -/
  sideDir : F × Fin 3 → Bool
  /-- Glued sides carry opposite orientations of their shared edge. -/
  sideDir_glue : ∀ s, sideDir (glue s) = !(sideDir s)
  /-- Cusp index at each triangle corner `(f, k)`. -/
  cornerVertex : F × Fin 3 → Fin n
  /-- Every cusp appears at least once as a triangle corner. -/
  surjective_cornerVertex : Function.Surjective cornerVertex
  /-- Source cusp of an undirected edge under its reference orientation (`false`). -/
  edgeStart : E → Fin n
  /-- Target cusp of an undirected edge under its reference orientation (`false`). -/
  edgeEnd : E → Fin n
  /-- Corner `k + 1` matches the source of the oriented edge carried by side `(f, k)`. -/
  cornerVertex_next : ∀ f k,
    cornerVertex (f, k + 1) =
      if sideDir (f, k) then edgeEnd (edgeOf (f, k)) else edgeStart (edgeOf (f, k))
  /-- Corner `k + 2` matches the target of the oriented edge carried by side `(f, k)`. -/
  cornerVertex_prev : ∀ f k,
    cornerVertex (f, k + 2) =
      if sideDir (f, k) then edgeStart (edgeOf (f, k)) else edgeEnd (edgeOf (f, k))
  /-- Number of faces equals `2(n + 2g - 2)`. -/
  card_faces : Fintype.card F = idealTriangleCount g n
  /-- Number of undirected edges equals `3(n + 2g - 2)`. -/
  card_edges : Fintype.card E = idealEdgeCount g n
  /-- The dual graph on faces is connected across side gluings. -/
  connected : ∀ f₁ f₂ : F, Relation.ReflTransGen (fun a b ↦ ∃ k, (glue (a, k)).1 = b) f₁ f₂
  /-- Corners assigned to the same cusp form a single orbit under the vertex-rotation step
  `(f, k) ↦ ((glue (f, k + 2)).1, (glue (f, k + 2)).2 + 2)` around that cusp. -/
  cornerVertex_single_orbit : ∀ c₁ c₂ : F × Fin 3,
    cornerVertex c₁ = cornerVertex c₂ →
      ∃ m : ℕ, (fun c : F × Fin 3 ↦
        ((glue (c.1, c.2 + 2)).1, (glue (c.1, c.2 + 2)).2 + 2))^[m] c₁ = c₂

namespace IdealTriangulation

/-- Reversal of an oriented edge `(e, b) ↦ (e, !b)`. -/
def orientedEdgeReverse {E : Type*} (e : E × Bool) : E × Bool := (e.1, !e.2)

theorem orientedEdgeReverse_def {E : Type*} (e : E × Bool) :
    orientedEdgeReverse e = (e.1, !e.2) := rfl

@[simp, grind =] theorem orientedEdgeReverse_fst {E : Type*} (e : E × Bool) :
    (orientedEdgeReverse e).1 = e.1 := rfl

@[simp, grind =] theorem orientedEdgeReverse_snd {E : Type*} (e : E × Bool) :
    (orientedEdgeReverse e).2 = !e.2 := rfl

@[simp, grind =] theorem orientedEdgeReverse_reverse {E : Type*} (e : E × Bool) :
    orientedEdgeReverse (orientedEdgeReverse e) = e := by rcases e with ⟨e, b⟩; cases b <;> rfl

theorem orientedEdgeReverse_involutive {E : Type*} :
    Function.Involutive (orientedEdgeReverse (E := E)) := orientedEdgeReverse_reverse

theorem orientedEdgeReverse_ne {E : Type*} (e : E × Bool) : orientedEdgeReverse e ≠ e := by
  rcases e with ⟨e, b⟩; cases b <;> simp [orientedEdgeReverse_def]

section Combinatorics

variable {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E] (T : IdealTriangulation g n F E)

@[simp, grind =] theorem glue_glue (s : F × Fin 3) : T.glue (T.glue s) = s := T.glue_involutive s

theorem glue_injective : Function.Injective T.glue := T.glue_involutive.injective

/-- Starting cusp of an oriented edge `(e, b)`: `edgeStart e` if `b = false`, `edgeEnd e` if
`b = true`. -/
def orientedEdgeSource (e : E × Bool) : Fin n :=
  if e.2 then T.edgeEnd e.1 else T.edgeStart e.1

theorem orientedEdgeSource_def (e : E × Bool) :
    T.orientedEdgeSource e = if e.2 then T.edgeEnd e.1 else T.edgeStart e.1 := rfl

@[simp, grind =] theorem orientedEdgeSource_false (e : E) :
    T.orientedEdgeSource (e, false) = T.edgeStart e := rfl

@[simp, grind =] theorem orientedEdgeSource_true (e : E) :
    T.orientedEdgeSource (e, true) = T.edgeEnd e := rfl

/-- Ending cusp of an oriented edge `(e, b)`: `edgeEnd e` if `b = false`, `edgeStart e` if
`b = true`. -/
def orientedEdgeTarget (e : E × Bool) : Fin n :=
  if e.2 then T.edgeStart e.1 else T.edgeEnd e.1

theorem orientedEdgeTarget_def (e : E × Bool) :
    T.orientedEdgeTarget e = if e.2 then T.edgeStart e.1 else T.edgeEnd e.1 := rfl

@[simp, grind =] theorem orientedEdgeTarget_false (e : E) :
    T.orientedEdgeTarget (e, false) = T.edgeEnd e := rfl

@[simp, grind =] theorem orientedEdgeTarget_true (e : E) :
    T.orientedEdgeTarget (e, true) = T.edgeStart e := rfl

@[simp, grind =] theorem orientedEdgeSource_reverse (e : E × Bool) :
    T.orientedEdgeSource (orientedEdgeReverse e) = T.orientedEdgeTarget e := by
  rcases e with ⟨e, b⟩; cases b <;> rfl

@[simp, grind =] theorem orientedEdgeTarget_reverse (e : E × Bool) :
    T.orientedEdgeTarget (orientedEdgeReverse e) = T.orientedEdgeSource e := by
  rcases e with ⟨e, b⟩; cases b <;> rfl

/-- The map `s ↦ (edgeOf s, sideDir s)` from triangle sides to oriented edges is bijective. -/
theorem bijective_toOrientedEdge :
    Function.Bijective (fun s : F × Fin 3 ↦ (T.edgeOf s, T.sideDir s)) := by
  constructor
  · intro s t h
    have hedge : T.edgeOf s = T.edgeOf t := congrArg Prod.fst h
    have hdir : T.sideDir s = T.sideDir t := congrArg Prod.snd h
    rcases (T.edgeOf_eq_iff s t).mp hedge with rfl | rfl
    · rfl
    · rw [T.sideDir_glue] at hdir
      cases hs : T.sideDir s <;> simp [hs] at hdir
  · rintro ⟨e, b⟩
    obtain ⟨s, hs⟩ := T.surjective_edgeOf e
    by_cases hdir : T.sideDir s = b
    · exact ⟨s, Prod.ext hs hdir⟩
    · refine ⟨T.glue s, Prod.ext ?_ ?_⟩
      · dsimp only; rw [T.edgeOf_glue, hs]
      · dsimp only; rw [T.sideDir_glue]; cases hb : b <;> cases hsd : T.sideDir s <;> simp_all

/-- Canonical bijection `(F × Fin 3) ≃ (E × Bool)` sending each triangle side `s` to its
oriented edge `(edgeOf s, sideDir s)`. -/
noncomputable def sideEquivOrientedEdge : (F × Fin 3) ≃ (E × Bool) :=
  Equiv.ofBijective (fun s ↦ (T.edgeOf s, T.sideDir s)) T.bijective_toOrientedEdge

theorem sideEquivOrientedEdge_def :
    T.sideEquivOrientedEdge =
      Equiv.ofBijective (fun s ↦ (T.edgeOf s, T.sideDir s)) T.bijective_toOrientedEdge := rfl

@[simp, grind =] theorem sideEquivOrientedEdge_apply (s : F × Fin 3) :
    T.sideEquivOrientedEdge s = (T.edgeOf s, T.sideDir s) := rfl

@[grind =] theorem sideEquivOrientedEdge_glue (s : F × Fin 3) :
    T.sideEquivOrientedEdge (T.glue s) = orientedEdgeReverse (T.sideEquivOrientedEdge s) :=
  Prod.ext (T.edgeOf_glue s) (T.sideDir_glue s)

@[simp, grind =] theorem sideEquivOrientedEdge_symm_reverse (e : E × Bool) :
    T.sideEquivOrientedEdge.symm (orientedEdgeReverse e) =
      T.glue (T.sideEquivOrientedEdge.symm e) := by
  apply T.sideEquivOrientedEdge.injective
  rw [Equiv.apply_symm_apply, T.sideEquivOrientedEdge_glue, Equiv.apply_symm_apply]

theorem cornerVertex_next_eq_source (f : F) (k : Fin 3) :
    T.cornerVertex (f, k + 1) = T.orientedEdgeSource (T.sideEquivOrientedEdge (f, k)) := by
  rw [T.cornerVertex_next, orientedEdgeSource_def, sideEquivOrientedEdge_apply]

theorem cornerVertex_prev_eq_target (f : F) (k : Fin 3) :
    T.cornerVertex (f, k + 2) = T.orientedEdgeTarget (T.sideEquivOrientedEdge (f, k)) := by
  rw [T.cornerVertex_prev, orientedEdgeTarget_def, sideEquivOrientedEdge_apply]

/-- One cyclic step around a cusp: from corner `(f, k)`, cross its outgoing side `(f, k + 2)` to
the matching corner `(f', k' + 2)` of the glued face `(f', k') = glue (f, k + 2)`. -/
def cornerRotate (c : F × Fin 3) : F × Fin 3 :=
  ((T.glue (c.1, c.2 + 2)).1, (T.glue (c.1, c.2 + 2)).2 + 2)

theorem cornerRotate_def (c : F × Fin 3) :
    T.cornerRotate c = ((T.glue (c.1, c.2 + 2)).1, (T.glue (c.1, c.2 + 2)).2 + 2) := rfl

/-- Inverse vertex-rotation step around a cusp: from corner `(f, k)`, cross its incoming side
`(f, k + 1)` to the matching corner `(f', k' + 1)` of `(f', k') = glue (f, k + 1)`. -/
def cornerRotateInv (c : F × Fin 3) : F × Fin 3 :=
  ((T.glue (c.1, c.2 + 1)).1, (T.glue (c.1, c.2 + 1)).2 + 1)

theorem cornerRotateInv_def (c : F × Fin 3) :
    T.cornerRotateInv c = ((T.glue (c.1, c.2 + 1)).1, (T.glue (c.1, c.2 + 1)).2 + 1) := rfl

@[simp, grind =] theorem cornerRotateInv_cornerRotate (c : F × Fin 3) :
    T.cornerRotateInv (T.cornerRotate c) = c := by
  rcases c with ⟨f, k⟩
  dsimp only [cornerRotateInv_def, cornerRotate_def]
  have h1 : (T.glue (f, k + 2)).2 + 2 + 1 = (T.glue (f, k + 2)).2 := by
    generalize (T.glue (f, k + 2)).2 = j; fin_cases j <;> decide
  rw [h1, Prod.mk.eta, T.glue_glue]
  exact Prod.ext rfl (show k + 2 + 1 = k by fin_cases k <;> decide)

@[simp, grind =] theorem cornerRotate_cornerRotateInv (c : F × Fin 3) :
    T.cornerRotate (T.cornerRotateInv c) = c := by
  rcases c with ⟨f, k⟩
  dsimp only [cornerRotate_def, cornerRotateInv_def]
  have h1 : (T.glue (f, k + 1)).2 + 1 + 2 = (T.glue (f, k + 1)).2 := by
    generalize (T.glue (f, k + 1)).2 = j; fin_cases j <;> decide
  rw [h1, Prod.mk.eta, T.glue_glue]
  exact Prod.ext rfl (show k + 1 + 2 = k by fin_cases k <;> decide)

/-- The vertex-rotation map `cornerRotate` is a bijection on triangle corners. -/
theorem bijective_cornerRotate : Function.Bijective T.cornerRotate :=
  ⟨Function.LeftInverse.injective T.cornerRotateInv_cornerRotate,
   Function.RightInverse.surjective T.cornerRotate_cornerRotateInv⟩

/-- The vertex-rotation permutation on triangle corners around each cusp. -/
def cornerRotatePerm : Equiv.Perm (F × Fin 3) :=
  ⟨T.cornerRotate, T.cornerRotateInv, T.cornerRotateInv_cornerRotate,
   T.cornerRotate_cornerRotateInv⟩

theorem cornerRotatePerm_def :
    T.cornerRotatePerm =
      ⟨T.cornerRotate, T.cornerRotateInv, T.cornerRotateInv_cornerRotate,
       T.cornerRotate_cornerRotateInv⟩ := rfl

@[simp, grind =] theorem cornerRotatePerm_apply (c : F × Fin 3) :
    T.cornerRotatePerm c = T.cornerRotate c := rfl

@[simp, grind =] theorem cornerRotatePerm_symm_apply (c : F × Fin 3) :
    T.cornerRotatePerm.symm c = T.cornerRotateInv c := rfl

/-- Vertex rotation preserves the assigned cusp `cornerVertex`. -/
@[simp, grind =] theorem cornerVertex_cornerRotate (c : F × Fin 3) :
    T.cornerVertex (T.cornerRotate c) = T.cornerVertex c := by
  rcases c with ⟨f, k⟩
  rw [cornerRotate_def, T.cornerVertex_prev_eq_target, Prod.mk.eta, T.sideEquivOrientedEdge_glue,
    T.orientedEdgeTarget_reverse, ← T.cornerVertex_next_eq_source]
  exact congrArg (fun j ↦ T.cornerVertex (f, j)) (show k + 2 + 1 = k by fin_cases k <;> decide)

/-- Every iterate of `cornerRotate` preserves the assigned cusp `cornerVertex`. -/
@[simp, grind =] theorem cornerVertex_iterate_cornerRotate (m : ℕ) (c : F × Fin 3) :
    T.cornerVertex (T.cornerRotate^[m] c) = T.cornerVertex c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', T.cornerVertex_cornerRotate, ih]

/-- Two corners belong to the same cusp if and only if one is a `cornerRotate`-iterate of the
other. -/
theorem cornerVertex_eq_iff_exists_iterate_cornerRotate (c₁ c₂ : F × Fin 3) :
    T.cornerVertex c₁ = T.cornerVertex c₂ ↔ ∃ m : ℕ, T.cornerRotate^[m] c₁ = c₂ :=
  ⟨T.cornerVertex_single_orbit c₁ c₂, fun ⟨m, hm⟩ ↦ by
    rw [← hm, T.cornerVertex_iterate_cornerRotate]⟩

/-- Two corners belong to the same cusp if and only if they are connected by `cornerRotate`
steps. -/
theorem cornerVertex_eq_iff_reflTransGen_cornerRotate (c₁ c₂ : F × Fin 3) :
    T.cornerVertex c₁ = T.cornerVertex c₂ ↔
      Relation.ReflTransGen (fun a b ↦ T.cornerRotate a = b) c₁ c₂ := by
  rw [T.cornerVertex_eq_iff_exists_iterate_cornerRotate]
  constructor
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail rfl
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hstep]⟩

/-- The orbit equivalence relation on corners generated by `cornerRotate`. -/
def cornerOrbitSetoid : Setoid (F × Fin 3) where
  r c₁ c₂ := ∃ m : ℕ, T.cornerRotate^[m] c₁ = c₂
  iseqv :=
    ⟨fun _ ↦ ⟨0, rfl⟩,
     fun h ↦ (T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mp
       ((T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mpr h).symm,
     fun h₁ h₂ ↦ (T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mp
       (((T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mpr h₁).trans
         ((T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mpr h₂))⟩

/-- Canonical bijection between the `cornerRotate`-orbits (topological cusps of the glued surface)
and `Fin n`, induced by `cornerVertex`. -/
noncomputable def cornerOrbitEquivCusp : Quotient T.cornerOrbitSetoid ≃ Fin n :=
  Equiv.ofBijective
    (Quotient.lift T.cornerVertex fun _ _ h ↦
      (T.cornerVertex_eq_iff_exists_iterate_cornerRotate _ _).mpr h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ h' ↦
        Quotient.sound ((T.cornerVertex_eq_iff_exists_iterate_cornerRotate c₁ c₂).mp h')) h,
     fun i ↦ let ⟨c, hc⟩ := T.surjective_cornerVertex i; ⟨⟦c⟧, hc⟩⟩

theorem cornerOrbitEquivCusp_mk (c : F × Fin 3) :
    T.cornerOrbitEquivCusp ⟦c⟧ = T.cornerVertex c := rfl

/-- The finset `E^{or}_i(T)` of all oriented edges starting at cusp `i`. -/
def orientedEdgesFrom (i : Fin n) : Finset (E × Bool) :=
  Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i

theorem orientedEdgesFrom_def (i : Fin n) :
    T.orientedEdgesFrom i = Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i := rfl

@[simp, grind =] theorem mem_orientedEdgesFrom {i : Fin n} {e : E × Bool} :
    e ∈ T.orientedEdgesFrom i ↔ T.orientedEdgeSource e = i := by simp [orientedEdgesFrom_def]

/-- The finset `E^{orp}_i(T)` of proper oriented edges starting at `i` and ending at a distinct
cusp. -/
def properOrientedEdgesFrom (i : Fin n) : Finset (E × Bool) :=
  Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e ≠ i

theorem properOrientedEdgesFrom_def (i : Fin n) :
    T.properOrientedEdgesFrom i =
      Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e ≠ i := rfl

@[simp, grind =] theorem mem_properOrientedEdgesFrom {i : Fin n} {e : E × Bool} :
    e ∈ T.properOrientedEdgesFrom i ↔
      T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e ≠ i := by
  simp [properOrientedEdgesFrom_def]

/-- The finset `E^{orl}_i(T)` of oriented loops starting and ending at cusp `i`. -/
def loopOrientedEdgesAt (i : Fin n) : Finset (E × Bool) :=
  Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = i

theorem loopOrientedEdgesAt_def (i : Fin n) :
    T.loopOrientedEdgesAt i =
      Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = i := rfl

@[simp, grind =] theorem mem_loopOrientedEdgesAt {i : Fin n} {e : E × Bool} :
    e ∈ T.loopOrientedEdgesAt i ↔ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = i := by
  simp [loopOrientedEdgesAt_def]

/-- The finset `E^{orp}_{ij}(T)` of proper oriented edges from cusp `i` to a distinct cusp `j`
(empty when `i = j`). -/
def directedProperEdges (i j : Fin n) : Finset (E × Bool) :=
  Finset.univ.filter fun e ↦ T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = j ∧ i ≠ j

theorem directedProperEdges_def (i j : Fin n) :
    T.directedProperEdges i j =
      Finset.univ.filter fun e ↦
        T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = j ∧ i ≠ j := rfl

@[simp, grind =] theorem mem_directedProperEdges {i j : Fin n} {e : E × Bool} :
    e ∈ T.directedProperEdges i j ↔
      T.orientedEdgeSource e = i ∧ T.orientedEdgeTarget e = j ∧ i ≠ j := by
  simp [directedProperEdges_def]

@[simp, grind =] theorem directedProperEdges_self (i : Fin n) :
    T.directedProperEdges i i = ∅ := by ext e; simp

include T in
/-- The total number of triangle sides equals `6(n + 2g - 2)`. -/
theorem card_sides : Fintype.card (F × Fin 3) = 6 * absEulerChar g n := by
  rw [Fintype.card_prod, T.card_faces, Fintype.card_fin, idealTriangleCount_def]; ring

include T in
/-- The total number of oriented edges equals `6(n + 2g - 2)`. -/
theorem card_orientedEdges : Fintype.card (E × Bool) = 6 * absEulerChar g n := by
  rw [Fintype.card_prod, T.card_edges, Fintype.card_bool, idealEdgeCount_def]; ring

/-- Proper oriented edges and oriented loops at cusp `i` are disjoint. -/
theorem disjoint_properOrientedEdgesFrom_loopOrientedEdgesAt (i : Fin n) :
    Disjoint (T.properOrientedEdgesFrom i) (T.loopOrientedEdgesAt i) := by
  rw [Finset.disjoint_left]
  intro e hp hl
  exact (T.mem_properOrientedEdgesFrom.mp hp).2 (T.mem_loopOrientedEdgesAt.mp hl).2

/-- Every oriented edge starting at `i` is the disjoint union of proper oriented edges and
oriented loops at `i`. -/
theorem properOrientedEdgesFrom_union_loopOrientedEdgesAt (i : Fin n) :
    (T.properOrientedEdgesFrom i).disjUnion (T.loopOrientedEdgesAt i)
      (T.disjoint_properOrientedEdgesFrom_loopOrientedEdgesAt i) = T.orientedEdgesFrom i := by
  ext e
  simp only [Finset.mem_disjUnion, mem_properOrientedEdgesFrom, mem_loopOrientedEdgesAt,
    mem_orientedEdgesFrom]
  by_cases h : T.orientedEdgeTarget e = i <;> tauto

/-- For distinct targets `j₁ ≠ j₂`, the sets `E^{orp}_{i j₁}(T)` and `E^{orp}_{i j₂}(T)` are
disjoint. -/
theorem pairwiseDisjoint_directedProperEdges (i : Fin n) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (T.directedProperEdges i) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e h₁ h₂
  exact hne ((T.mem_directedProperEdges.mp h₁).2.1.symm.trans (T.mem_directedProperEdges.mp h₂).2.1)

/-- The proper oriented edges starting at `i` partition by their terminal cusp `j ≠ i`. -/
theorem biUnion_directedProperEdges_eq_properOrientedEdgesFrom (i : Fin n) :
    (Finset.univ.erase i).disjiUnion (T.directedProperEdges i)
      ((T.pairwiseDisjoint_directedProperEdges i).subset (Set.subset_univ _)) =
      T.properOrientedEdgesFrom i := by
  ext e
  simp only [Finset.mem_disjiUnion, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_directedProperEdges, mem_properOrientedEdgesFrom]
  exact ⟨fun ⟨j, hji, hs, ht, _⟩ ↦ ⟨hs, ht.symm ▸ hji⟩,
    fun ⟨hs, ht⟩ ↦ ⟨T.orientedEdgeTarget e, ht, hs, rfl, ht.symm⟩⟩

/-- Reversal gives a bijection between `E^{orp}_{ij}(T)` and `E^{orp}_{ji}(T)`, so they have
equal cardinality. -/
theorem card_directedProperEdges_symm (i j : Fin n) :
    (T.directedProperEdges i j).card = (T.directedProperEdges j i).card := by
  have hrev : ∀ {u v : Fin n} {e : E × Bool}, e ∈ T.directedProperEdges u v →
      orientedEdgeReverse e ∈ T.directedProperEdges v u := fun he ↦ by
    rw [mem_directedProperEdges] at he ⊢
    exact ⟨by rw [T.orientedEdgeSource_reverse]; exact he.2.1,
      by rw [T.orientedEdgeTarget_reverse]; exact he.1, he.2.2.symm⟩
  exact Finset.card_bij (fun e _ ↦ orientedEdgeReverse e) (fun _ ↦ hrev)
    (fun _ _ _ _ h ↦ orientedEdgeReverse_involutive.injective h)
    (fun e he ↦ ⟨orientedEdgeReverse e, hrev he, orientedEdgeReverse_reverse e⟩)

/-- The number of oriented edges starting at cusp `i` equals the number of triangle corners at
cusp `i`. -/
theorem card_orientedEdgesFrom_eq_card_corners_at (i : Fin n) :
    (T.orientedEdgesFrom i).card =
      (Finset.univ.filter fun s : F × Fin 3 ↦ T.cornerVertex s = i).card := by
  symm
  refine Finset.card_bij (fun s _ ↦ T.sideEquivOrientedEdge (s.1, s.2 + 2)) ?_ ?_ ?_
  · rintro ⟨f, k⟩ hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [mem_orientedEdgesFrom, ← T.cornerVertex_next_eq_source f (k + 2)]
    simpa [show k + 2 + 1 = k by fin_cases k <;> decide] using hs
  · rintro ⟨f₁, k₁⟩ _ ⟨f₂, k₂⟩ _ h
    rcases Prod.mk.inj (T.sideEquivOrientedEdge.injective h) with ⟨hf, hk⟩
    exact Prod.ext hf (add_right_cancel hk)
  · intro e he
    rw [mem_orientedEdgesFrom] at he
    rcases hs : T.sideEquivOrientedEdge.symm e with ⟨f, k⟩
    refine ⟨(f, k + 1), ?_, by simp [show k + 1 + 2 = k by fin_cases k <;> decide, ← hs]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [T.cornerVertex_next_eq_source, ← hs, Equiv.apply_symm_apply]; exact he

/-- Every cusp `i` has at least one outgoing oriented edge. -/
theorem nonempty_orientedEdgesFrom (i : Fin n) : (T.orientedEdgesFrom i).Nonempty := by
  obtain ⟨⟨f, k⟩, hfk⟩ := T.surjective_cornerVertex i
  refine ⟨T.sideEquivOrientedEdge (f, k + 2), ?_⟩
  rw [mem_orientedEdgesFrom, ← T.cornerVertex_next_eq_source]
  simpa [show k + 2 + 1 = k by fin_cases k <;> decide] using hfk

/-- The number of triangle corners incident to any single cusp `i` is bounded above by
`6(n + 2g - 2)`. -/
theorem card_corners_at_le (i : Fin n) :
    (Finset.univ.filter fun s : F × Fin 3 ↦ T.cornerVertex s = i).card ≤
      6 * absEulerChar g n :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, T.card_sides])

/-- General additive cancellation across proper edges, loops, and directed proper edges at cusp
`i`: combining `a + b` on proper edges, `2b` on loops, and `b - a` summed over `j ≠ i` cancels `a`
and yields `2b` over all outgoing oriented edges `E^{or}_i(T)`. -/
theorem sum_proper_add_loop_eq_orientedEdgesFrom (i : Fin n) (a b : E × Bool → ℝ) :
    (∑ e ∈ T.properOrientedEdgesFrom i, (a e + b e)) +
      (∑ e ∈ T.loopOrientedEdgesAt i, (2 * b e)) +
      (∑ j ∈ Finset.univ.erase i, ∑ e ∈ T.directedProperEdges i j, (b e - a e)) =
    ∑ e ∈ T.orientedEdgesFrom i, (2 * b e) := by
  have hbiUnion : ∑ j ∈ Finset.univ.erase i, ∑ e ∈ T.directedProperEdges i j, (b e - a e) =
      ∑ e ∈ T.properOrientedEdgesFrom i, (b e - a e) := by
    rw [← T.biUnion_directedProperEdges_eq_properOrientedEdgesFrom i, Finset.sum_disjiUnion]
  have hunion : ∑ e ∈ T.orientedEdgesFrom i, (2 * b e) =
      (∑ e ∈ T.properOrientedEdgesFrom i, (2 * b e)) +
        (∑ e ∈ T.loopOrientedEdgesAt i, (2 * b e)) := by
    rw [← T.properOrientedEdgesFrom_union_loopOrientedEdgesAt i, Finset.sum_disjUnion]
  have hcomb : (∑ e ∈ T.properOrientedEdgesFrom i, (a e + b e)) +
      (∑ e ∈ T.properOrientedEdgesFrom i, (b e - a e)) =
      ∑ e ∈ T.properOrientedEdgesFrom i, (2 * b e) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hbiUnion, hunion]; linarith

/-- Exact algebraic Hessian row-sum cancellation identity over oriented edges at cusp `i`:
summing the diagonal contribution (proper edges weighted by `(α_e² + c) / (2 α_e²)` plus loops
weighted by `c / α_e²`) with all off-diagonal contributions `j ≠ i` (weighted by
`(c - α_e²) / (2 α_e²)`) cancels the `α_e²` terms and yields `∑_{e ∈ E^{or}_i} (c / α_e²) w_e`. -/
theorem hessian_row_sum_orientedEdges_identity (i : Fin n) (c : ℝ) (αSq w : E × Bool → ℝ)
    (hα : ∀ e ∈ T.orientedEdgesFrom i, αSq e ≠ 0) :
    ((∑ e ∈ T.properOrientedEdgesFrom i, (αSq e + c) / (2 * αSq e) * w e) +
      (∑ e ∈ T.loopOrientedEdgesAt i, c / αSq e * w e)) +
      (∑ j ∈ Finset.univ.erase i,
        ∑ e ∈ T.directedProperEdges i j, (c - αSq e) / (2 * αSq e) * w e) =
    ∑ e ∈ T.orientedEdgesFrom i, c / αSq e * w e := by
  let a : E × Bool → ℝ := fun e ↦ w e / 2
  let b : E × Bool → ℝ := fun e ↦ c / (2 * αSq e) * w e
  have hb : ∀ e ∈ T.orientedEdgesFrom i, c / αSq e * w e = 2 * b e := fun e he ↦ by
    have hne := hα e he; dsimp [b]; field_simp [hne]
  rw [Finset.sum_congr rfl fun e he ↦ (by
        have hne := hα e (T.mem_orientedEdgesFrom.mpr (T.mem_properOrientedEdgesFrom.mp he).1)
        dsimp [a, b]; field_simp [hne] : (αSq e + c) / (2 * αSq e) * w e = a e + b e),
      Finset.sum_congr rfl fun e he ↦ hb e
        (T.mem_orientedEdgesFrom.mpr (T.mem_loopOrientedEdgesAt.mp he).1),
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e he ↦ (by
        have hne := hα e (T.mem_orientedEdgesFrom.mpr (T.mem_directedProperEdges.mp he).1)
        dsimp [a, b]; field_simp [hne] : (c - αSq e) / (2 * αSq e) * w e = b e - a e),
      Finset.sum_congr rfl hb]
  exact T.sum_proper_add_loop_eq_orientedEdgesFrom i a b

/-- Row-sum version of `hessian_row_sum_orientedEdges_identity` for an arbitrary `row : Fin n → ℝ`
matching the diagonal and off-diagonal oriented-edge formulas at cusp `i`. -/
theorem sum_row_eq_orientedEdgesFrom_of_entries (i : Fin n) (c : ℝ) (αSq w : E × Bool → ℝ)
    (row : Fin n → ℝ) (hα : ∀ e ∈ T.orientedEdgesFrom i, αSq e ≠ 0)
    (hdiag : row i =
      (∑ e ∈ T.properOrientedEdgesFrom i, (αSq e + c) / (2 * αSq e) * w e) +
      (∑ e ∈ T.loopOrientedEdgesAt i, c / αSq e * w e))
    (hoff : ∀ j ≠ i, row j =
      ∑ e ∈ T.directedProperEdges i j, (c - αSq e) / (2 * αSq e) * w e) :
    ∑ j, row j = ∑ e ∈ T.orientedEdgesFrom i, c / αSq e * w e := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag,
    Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)]
  exact T.hessian_row_sum_orientedEdges_identity i c αSq w hα

end Combinatorics

/-- Helper to establish `cornerVertex_single_orbit` for a finite triangulation by checking
reachability to and from a chosen basepoint corner in each cusp fiber within `N` steps. -/
theorem cornerVertex_single_orbit_of_basepoint {α ι : Type*} (r : α → α) (v : α → ι)
    (base : ι → α) (N : ℕ)
    (hto : ∀ c : α, ∃ m : Fin N, r^[m.val] c = base (v c))
    (hfrom : ∀ c : α, ∃ m : Fin N, r^[m.val] (base (v c)) = c) :
    ∀ c₁ c₂ : α, v c₁ = v c₂ → ∃ m : ℕ, r^[m] c₁ = c₂ := by
  intro c₁ c₂ hv
  obtain ⟨m₁, hm₁⟩ := hto c₁
  obtain ⟨m₂, hm₂⟩ := hfrom c₂
  refine ⟨m₂.val + m₁.val, ?_⟩
  rw [Function.iterate_add_apply, hm₁, hv, hm₂]

end IdealTriangulation

/-! ### Admissible prescribed curvatures and discrete Gauss–Bonnet -/

/-- A prescribed cusp curvature function `κ : Fin n → ℝ` on `S_{g, n}` is admissible if every
cusp curvature satisfies `κ i < 2π` (positive cone angle `2π - κ i`) and the total curvature
satisfies the discrete Gauss–Bonnet inequality `∑ i, κ i > 2π(2 - 2g)`. -/
def IsAdmissibleCurvature (g n : ℕ) (κ : Fin n → ℝ) : Prop :=
  (∀ i, κ i < 2 * Real.pi) ∧ 2 * Real.pi * (2 - 2 * (g : ℝ)) < ∑ i, κ i

theorem isAdmissibleCurvature_def (g n : ℕ) (κ : Fin n → ℝ) :
    IsAdmissibleCurvature g n κ =
      ((∀ i, κ i < 2 * Real.pi) ∧ 2 * Real.pi * (2 - 2 * (g : ℝ)) < ∑ i, κ i) := rfl

@[simp, grind =] theorem isAdmissibleCurvature_iff (g n : ℕ) (κ : Fin n → ℝ) :
    IsAdmissibleCurvature g n κ ↔
      (∀ i, κ i < 2 * Real.pi) ∧ 2 * Real.pi * (2 - 2 * (g : ℝ)) < ∑ i, κ i := Iff.rfl

/-- Equivalent formulation of `IsAdmissibleCurvature` in terms of prescribed cone angles
`μ i = 2π - κ i`: every cone angle is strictly positive and their sum is strictly less than
`2π(n + 2g - 2)`. -/
theorem isAdmissibleCurvature_iff_sum_coneAngle_lt {g n : ℕ} (hg : 1 ≤ g) (κ : Fin n → ℝ) :
    IsAdmissibleCurvature g n κ ↔
      (∀ i, 0 < 2 * Real.pi - κ i) ∧
        ∑ i, (2 * Real.pi - κ i) < 2 * Real.pi * (absEulerChar g n : ℝ) := by
  have habs : (absEulerChar g n : ℝ) = (n : ℝ) + 2 * (g : ℝ) - 2 := by
    rw [absEulerChar_def, Nat.cast_sub (by omega : 2 ≤ n + 2 * g)]; push_cast; ring
  have hsum : ∑ i : Fin n, (2 * Real.pi - κ i) = 2 * Real.pi * (n : ℝ) - ∑ i, κ i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [isAdmissibleCurvature_iff, habs, hsum]
  exact ⟨fun ⟨h1, h2'⟩ ↦ ⟨fun i ↦ sub_pos.mpr (h1 i), by linarith⟩,
    fun ⟨h1, h2'⟩ ↦ ⟨fun i ↦ sub_pos.mp (h1 i), by linarith⟩⟩

/-- Zero prescribed curvature (smooth hyperbolic metric with cone angles `2π`) is admissible
whenever `g > 1`. -/
theorem isAdmissibleCurvature_zero {g : ℕ} (hg : 1 < g) (n : ℕ) :
    IsAdmissibleCurvature g n 0 := by
  rw [isAdmissibleCurvature_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  refine ⟨fun _ ↦ by simpa using mul_pos two_pos hpi, ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]; nlinarith

namespace IdealTriangulation

/-- Discrete Gauss–Bonnet identity on any ideal triangulation `T` of `S_{g, n}`: for any corner
angle assignment `ω : F × Fin 3 → ℝ`, the sum of cusp curvatures `2π - ∑_{s at i} ω s` equals
`2π(2 - 2g)` plus the sum of triangle area defects `π - ∑_{k : Fin 3} ω (f, k)`. -/
theorem sum_curvature_eq_two_pi_euler_add_area {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E]
    (T : IdealTriangulation g n F E) (ω : F × Fin 3 → ℝ) :
    ∑ i : Fin n, (2 * Real.pi - ∑ s ∈ Finset.univ.filter (fun s ↦ T.cornerVertex s = i), ω s) =
      2 * Real.pi * (2 - 2 * (g : ℝ)) + ∑ f : F, (Real.pi - ∑ k : Fin 3, ω (f, k)) := by
  have hfiber :
      ∑ i : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ T.cornerVertex s = i), ω s =
        ∑ s : F × Fin 3, ω s :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) ω
  have h2 : 2 ≤ n + 2 * g := by have := T.one_lt_genus; omega
  have hcard : (Fintype.card F : ℝ) = 2 * ((n : ℝ) + 2 * (g : ℝ) - 2) := by
    rw [T.card_faces, idealTriangleCount_def, absEulerChar_def]
    push_cast
    rw [Nat.cast_sub h2]; push_cast; ring
  rw [Finset.sum_sub_distrib, hfiber, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  ring

/-- Any corner-angle assignment on `T` with strictly positive cusp cone angles and strictly
positive triangle area defects induces an admissible curvature function `κ`. -/
theorem isAdmissibleCurvature_of_pos_area {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E]
    (T : IdealTriangulation g n F E) (ω : F × Fin 3 → ℝ)
    (hcone : ∀ i : Fin n, 0 < ∑ s ∈ Finset.univ.filter (fun s ↦ T.cornerVertex s = i), ω s)
    (harea : ∀ f : F, 0 < Real.pi - ∑ k : Fin 3, ω (f, k)) :
    IsAdmissibleCurvature g n
      (fun i ↦ 2 * Real.pi - ∑ s ∈ Finset.univ.filter (fun s ↦ T.cornerVertex s = i), ω s) := by
  rw [isAdmissibleCurvature_iff]
  refine ⟨fun i ↦ by linarith [hcone i], ?_⟩
  rw [T.sum_curvature_eq_two_pi_euler_add_area ω]
  have hFne : (Finset.univ : Finset F).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, T.card_faces]
    have := six_le_idealTriangleCount T.one_lt_genus T.cusp_pos; omega
  linarith [Finset.sum_pos (fun f _ ↦ harea f) hFne]

end IdealTriangulation

/-! ### Diagonally dominated Hessians, strict concavity, and variational uniqueness -/

/-- Exact symmetric quadratic-form identity separating pairwise differences from row sums:
`∑_{i, j} X_{ij} v_i v_j = -(1/2) ∑_{i, j} X_{ij} (v_i - v_j)² + ∑_i (∑_j X_{ij}) v_i²`. -/
theorem quadraticForm_eq_sub_sq_add_rowSum {ι : Type*} [Fintype ι] (X : ι → ι → ℝ)
    (hX : ∀ i j, X i j = X j i) (v : ι → ℝ) :
    ∑ i, ∑ j, X i j * v i * v j =
      -(1 / 2 : ℝ) * (∑ i, ∑ j, X i j * (v i - v j) ^ 2) +
        ∑ i, (∑ j, X i j) * v i ^ 2 := by
  have hexpand :
      ∑ i, ∑ j, X i j * (v i - v j) ^ 2 =
        (∑ i, ∑ j, X i j * v i ^ 2) - 2 * (∑ i, ∑ j, X i j * v i * v j) +
          (∑ i, ∑ j, X i j * v j ^ 2) := by
    have hterm : ∀ i j,
        X i j * (v i - v j) ^ 2 =
          (X i j * v i ^ 2 - 2 * (X i j * v i * v j)) + X i j * v j ^ 2 := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsym : ∑ i, ∑ j, X i j * v j ^ 2 = ∑ i, ∑ j, X i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hX j i]
  have hrow : ∑ i, (∑ j, X i j) * v i ^ 2 = ∑ i, ∑ j, X i j * v i ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
  rw [hexpand, hsym, hrow]; ring

/-- A symmetric matrix with nonnegative off-diagonal entries (`X_{ij} ≥ 0` for `i ≠ j`) and
strictly negative row sums (`∑_j X_{ij} < 0` for all `i`) is strictly negative definite. -/
theorem quadraticForm_neg_of_offDiag_nonneg_of_rowSum_neg {ι : Type*} [Fintype ι]
    (X : ι → ι → ℝ) (hX : ∀ i j, X i j = X j i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ X i j) (hrow : ∀ i, ∑ j, X i j < 0)
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∑ i, ∑ j, X i j * v i * v j < 0 := by
  rw [quadraticForm_eq_sub_sq_add_rowSum X hX v]
  have hdiff_nonneg : 0 ≤ ∑ i, ∑ j, X i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (hoff i j hij) (sq_nonneg _)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hrow_neg : ∑ i, (∑ j, X i j) * v i ^ 2 < 0 :=
    (Finset.sum_lt_sum (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hrow i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_neg_of_pos (hrow i₀) (sq_pos_of_ne_zero hi₀)⟩).trans_eq
      Finset.sum_const_zero
  linarith

/-- If every nontrivial affine restriction `t ↦ f (x + t • v)` (`v ≠ 0`) is continuous on `ℝ` and
has strictly negative second derivative everywhere, then `f` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_univ_of_deriv2_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ}
    (hcont : ∀ x v : E, v ≠ 0 → Continuous fun t : ℝ ↦ f (x + t • v))
    (hderiv2 : ∀ x v : E, v ≠ 0 → ∀ t : ℝ, deriv^[2] (fun s : ℝ ↦ f (x + s • v)) t < 0) :
    StrictConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hv : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h1d := _root_.strictConcaveOn_univ_of_deriv2_neg (hcont x (y - x) hv) (hderiv2 x (y - x) hv)
  have hstep := h1d.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hmid : x + (a • (0 : ℝ) + b • (1 : ℝ)) • (y - x) = a • x + b • y := by
    rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp, ← show 1 - b = a by linarith, sub_smul,
      one_smul, smul_sub]; abel
  simpa only [show x + (0 : ℝ) • (y - x) = x by simp,
    show x + (1 : ℝ) • (y - x) = y by simp, hmid] using hstep

/-- `HasDerivAt` version of `strictConcaveOn_univ_of_deriv2_neg`: if every nontrivial line
restriction `t ↦ f (x + t • v)` (`v ≠ 0`) admits first and second derivatives `g` and `h''` with
`h'' t < 0` everywhere, then `f` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_univ_of_hasDerivAt2_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ}
    (hderiv : ∀ x v : E, v ≠ 0 → ∃ g h'' : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (g t) t) ∧
      (∀ t, HasDerivAt g (h'' t) t) ∧ (∀ t, h'' t < 0)) :
    StrictConcaveOn ℝ Set.univ f := by
  refine strictConcaveOn_univ_of_deriv2_neg (fun x v hv ↦ ?_) (fun x v hv t ↦ ?_)
  · obtain ⟨g, _, hg, _, _⟩ := hderiv x v hv
    exact continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  · obtain ⟨g, h'', hg, hh'', hneg⟩ := hderiv x v hv
    change deriv (deriv (fun s : ℝ ↦ f (x + s • v))) t < 0
    rw [funext fun s ↦ (hg s).deriv, (hh'' t).deriv]; exact hneg t

/-- If `f` is strictly concave on `Set.univ` and attains a maximum on `Q` at an interior point
`r₀ ∈ interior Q`, then `r₀` is the unique strict global maximizer of `f` on the whole space. -/
theorem lt_of_strictConcaveOn_of_isMaxOn_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f : E → ℝ} {Q : Set E} {r₀ : E}
    (hconc : StrictConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Q r₀) (hr₀ : r₀ ∈ interior Q)
    {r : E} (hr : r ≠ r₀) : f r < f r₀ := by
  have hQ : Q ∈ 𝓝 r₀ := mem_interior_iff_mem_nhds.mp hr₀
  have hcont : Continuous (fun t : ℝ ↦ r₀ + t • (r - r₀)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <|
    hcont.continuousAt.preimage_mem_nhds ((by simp : r₀ + (0 : ℝ) • (r - r₀) = r₀).symm ▸ hQ)
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrt_mem : r₀ + t • (r - r₀) ∈ Q := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hcomb : (1 - t) • r₀ + t • r = r₀ + t • (r - r₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hstrict :=
    hconc.2 (Set.mem_univ r₀) (Set.mem_univ r) hr.symm (sub_pos.mpr ht_lt_one) ht_pos (by ring)
  rw [hcomb] at hstrict
  have hlt : (1 - t) * f r₀ + t * f r < f r₀ := lt_of_lt_of_le hstrict (hmax hrt_mem)
  exact lt_of_mul_lt_mul_left (by linarith : t * f r < t * f r₀) ht_pos.le

/-- First-order strict upper-bound inequality for a Fréchet-differentiable strictly concave
function on `Set.univ`: `f y - f r < L (y - r)` for every `y ≠ r`. -/
theorem strictConcaveOn_sub_lt_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {r y : E}
    (hconc : StrictConcaveOn ℝ Set.univ f) (hL : HasFDerivAt f L r) (hy : y ≠ r) :
    f y - f r < L (y - r) := by
  let γ : ℝ → E := fun t ↦ r + t • (y - r)
  have hφ_conc : StrictConcaveOn ℝ Set.univ (f ∘ γ) := by
    refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab ↦ ?_⟩
    have hγne : γ s ≠ γ t := fun heq ↦ by
      rcases smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq) :
          (s - t) • (y - r) = 0) with hst' | hyr
      · exact hst (sub_eq_zero.mp hst')
      · exact hy (sub_eq_zero.mp hyr)
    have haff : a • γ s + b • γ t = γ (a • s + b • t) := by
      dsimp [γ]; simp only [smul_add, smul_smul]
      calc
        a • r + (a * s) • (y - r) + (b • r + (b * t) • (y - r)) =
            (a + b) • r + (a * s + b * t) • (y - r) := by rw [add_smul, add_smul]; abel
        _ = r + (a * s + b * t) • (y - r) := by rw [hab, one_smul]
    simpa [Function.comp_apply, haff] using
      hconc.2 (Set.mem_univ (γ s)) (Set.mem_univ (γ t)) hγne ha hb hab
  have h1 : HasDerivAt (fun t : ℝ ↦ t • (y - r)) ((1 : ℝ) • (y - r)) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (y - r)
  rw [one_smul] at h1
  simpa [slope_def_field, γ] using hφ_conc.slope_lt_of_hasDerivAt (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 : ℝ)) zero_lt_one (hL.comp_hasDerivAt_of_eq 0 (h1.const_add r) (by simp [γ]))

/-- Variational critical-point theorem on `Fin n → ℝ`: if `f` is strictly concave on `Set.univ`
with coordinate partial derivatives `g`, satisfies the concave gradient upper bound, and attains
a maximum on `Q` at an interior point `r₀ ∈ interior Q`, then `r₀` is the unique critical point
of `f` and the unique strict global maximizer on `Fin n → ℝ`. -/
theorem existsUnique_critical_of_strictConcaveOn_of_isMaxOn_interior {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {Q : Set (Fin n → ℝ)} {r₀ : Fin n → ℝ}
    (hconc : StrictConcaveOn ℝ Set.univ f)
    (hderiv : ∀ r i, HasDerivAt (fun t ↦ f (Function.update r i t)) (g r i) (r i))
    (hgrad : ∀ r y, f y - f r ≤ ∑ i, g r i * (y i - r i))
    (hmax : IsMaxOn f Q r₀) (hr₀ : r₀ ∈ interior Q) :
    g r₀ = 0 ∧ (∀ r, g r = 0 → r = r₀) ∧ (∀ r, r ≠ r₀ → f r < f r₀) := by
  have hglobal : ∀ r, r ≠ r₀ → f r < f r₀ := fun r hr ↦
    lt_of_strictConcaveOn_of_isMaxOn_interior hconc hmax hr₀ hr
  refine ⟨funext fun i ↦ ?_, fun r hgr ↦ ?_, hglobal⟩
  · have hloc : IsLocalMax (fun t ↦ f (Function.update r₀ i t)) (r₀ i) :=
      Filter.Eventually.of_forall fun t ↦ by
        by_cases hti : t = r₀ i
        · simp [hti]
        · simpa using (hglobal _ fun heq ↦ hti (by simpa using congrFun heq i)).le
    exact hloc.hasDerivAt_eq_zero (hderiv r₀ i)
  · by_contra hne
    have hg := hgrad r r₀; simp [hgr] at hg; linarith [hglobal r hne]

/-- Fréchet-derivative variational uniqueness theorem on any real normed space `E`: if `f` is
strictly concave and Fréchet-differentiable everywhere with derivative `L` and attains a maximum
on `Q` at an interior point `r₀ ∈ interior Q`, then `r₀` is the unique point where `L r = 0` and
the unique strict global maximizer of `f` on `E`. -/
theorem existsUnique_fderiv_zero_of_strictConcaveOn_of_isMaxOn_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E → E →L[ℝ] ℝ} {Q : Set E} {r₀ : E}
    (hconc : StrictConcaveOn ℝ Set.univ f)
    (hfderiv : ∀ r, HasFDerivAt f (L r) r)
    (hmax : IsMaxOn f Q r₀) (hr₀ : r₀ ∈ interior Q) :
    L r₀ = 0 ∧ (∀ r, L r = 0 → r = r₀) ∧ (∀ r, r ≠ r₀ → f r < f r₀) := by
  have hglobal : ∀ r, r ≠ r₀ → f r < f r₀ := fun r hr ↦
    lt_of_strictConcaveOn_of_isMaxOn_interior hconc hmax hr₀ hr
  have hloc : IsLocalMax f r₀ := Filter.Eventually.of_forall fun r ↦ by
    by_cases h : r = r₀
    · simp [h]
    · exact (hglobal r h).le
  refine ⟨hloc.hasFDerivAt_eq_zero (hfderiv r₀), fun r hLr ↦ ?_, hglobal⟩
  by_contra hne
  have hlt := strictConcaveOn_sub_lt_fderiv hconc (hfderiv r) (Ne.symm hne)
  simp [hLr] at hlt; linarith [hglobal r hne]

end HyperbolicSurface
end

/-! ### Explicit nontrivial witness triangulations and curvature witnesses -/

public section
namespace HyperbolicSurface

private theorem reflTransGen_cycle_connected {m : ℕ} [NeZero m] {R : Fin m → Fin m → Prop}
    (hstep : ∀ i : Fin m, R i (i + 1)) (a b : Fin m) :
    Relation.ReflTransGen R a b := by
  have hadd : ∀ d : ℕ, Relation.ReflTransGen R a (a + Fin.ofNat m d) := fun d ↦ by
    induction d with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ d ih =>
      have hsucc : a + Fin.ofNat m (d + 1) = (a + Fin.ofNat m d) + 1 := by
        ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; symm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (a.val + d % m), Nat.mod_mod,
          ← Nat.add_mod]
        have h1 : (a.val + d % m + 1) % m = (a.val + 1 + d % m) % m := by congr 1; omega
        rw [h1, Nat.add_mod (a.val + 1), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hsucc]; exact ih.trans (Relation.ReflTransGen.single (hstep _))
  have heq : a + Fin.ofNat m (b.val + m - a.val) = b := by
    ext; simp only [Fin.val_add, Fin.val_ofNat]
    have ha := a.isLt; have hb := b.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + m - a.val) = b.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  rw [← heq]; exact hadd (b.val + m - a.val)

private def s22Glue (s : Fin 8 × Fin 3) : Fin 8 × Fin 3 :=
  if s.2 = 0 then
    (if s.1.val < 2 then s.1 + 2 else if s.1.val < 4 then s.1 - 2
      else if s.1.val < 6 then s.1 + 2 else s.1 - 2, 0)
  else if s.2 = 1 then (s.1 + 1, 2) else (s.1 - 1, 1)

private def s22EdgeOf (s : Fin 8 × Fin 3) : Fin 12 :=
  if s.2 = 0 then
    if s.1.val = 0 ∨ s.1.val = 2 then 8 else if s.1.val = 1 ∨ s.1.val = 3 then 9
    else if s.1.val = 4 ∨ s.1.val = 6 then 10 else 11
  else if s.2 = 1 then Fin.castLE (by decide) (s.1 + 1) else Fin.castLE (by decide) s.1

/-- Concrete combinatorial ideal triangulation of `S_{2, 2}` (`g = 2`, `n = 2`, `|F| = 8`,
`|E| = 12`) obtained by coning a regular commutator `8`-gon from an interior cusp `1` to the
boundary cusp `0`. -/
def genusTwoTwoCuspTriangulation : IdealTriangulation 2 2 (Fin 8) (Fin 12) where
  one_lt_genus := by decide
  cusp_pos := by decide
  glue := s22Glue
  glue_involutive := fun s ↦ by revert s; decide
  glue_ne := by decide
  edgeOf := s22EdgeOf
  edgeOf_glue := by decide
  edgeOf_eq_iff := fun ⟨f, k⟩ t ↦ by revert t; fin_cases f <;> fin_cases k <;> decide
  surjective_edgeOf := fun e ↦ by revert e; decide
  sideDir := fun s ↦
    if s.2 = 0 then !(s.1.val = 0 ∨ s.1.val = 1 ∨ s.1.val = 4 ∨ s.1.val = 5)
    else if s.2 = 1 then false else true
  sideDir_glue := by decide
  cornerVertex := fun s ↦ if s.2 = 0 then 1 else 0
  surjective_cornerVertex := fun i ↦ by revert i; decide
  edgeStart := fun _ ↦ 0
  edgeEnd := fun e ↦ if e.val < 8 then 1 else 0
  cornerVertex_next := by decide
  cornerVertex_prev := by decide
  card_faces := by decide
  card_edges := by decide
  connected := reflTransGen_cycle_connected (fun i ↦ ⟨1, by fin_cases i <;> decide⟩)
  cornerVertex_single_orbit :=
    IdealTriangulation.cornerVertex_single_orbit_of_basepoint
      (fun c : Fin 8 × Fin 3 ↦ ((s22Glue (c.1, c.2 + 2)).1, (s22Glue (c.1, c.2 + 2)).2 + 2))
      (fun s ↦ if s.2 = 0 then 1 else 0)
      (fun i : Fin 2 ↦ if i = 0 then (0, 1) else (0, 0)) 16 (by decide) (by decide)

private def s23Glue (s : Fin 10 × Fin 3) : Fin 10 × Fin 3 :=
  if s.2 = 0 then
    (if s.1 = 0 then 8 else if s.1 = 8 then 0 else if s.1 = 2 then 9 else if s.1 = 9 then 2
      else if s.1 = 1 then 3 else if s.1 = 3 then 1 else if s.1 = 4 then 6 else if s.1 = 6 then 4
      else if s.1 = 5 then 7 else 5, 0)
  else if s.2 = 1 then
    (if s.1.val < 7 then s.1 + 1 else if s.1 = 7 then 0 else if s.1 = 8 then 9 else 8, 2)
  else
    (if s.1 = 0 then 7 else if s.1.val < 8 then s.1 - 1 else if s.1 = 8 then 9 else 8, 1)

private def s23EdgeOf (s : Fin 10 × Fin 3) : Fin 15 :=
  if s.2 = 0 then
    if s.1 = 0 ∨ s.1 = 8 then 8 else if s.1 = 1 ∨ s.1 = 3 then 9
    else if s.1 = 4 ∨ s.1 = 6 then 10 else if s.1 = 5 ∨ s.1 = 7 then 11 else 14
  else if s.2 = 1 then
    if s.1.val < 7 then Fin.castLE (by decide) (s.1 + 1)
    else if s.1 = 7 then 0 else if s.1 = 8 then 12 else 13
  else
    if s.1.val < 8 then Fin.castLE (by decide) s.1 else if s.1 = 8 then 13 else 12

private def s23EdgeEnd (e : Fin 15) : Fin 3 :=
  if e.val < 8 then 0 else if e.val = 12 ∨ e.val = 13 then 2 else 1

private theorem s23_connected (f₁ f₂ : Fin 10) :
    Relation.ReflTransGen (fun a b : Fin 10 ↦ ∃ k : Fin 3, (s23Glue (a, k)).1 = b) f₁ f₂ := by
  let R : Fin 10 → Fin 10 → Prop := fun a b ↦ ∃ k : Fin 3, (s23Glue (a, k)).1 = b
  have h8 : ∀ a b : Fin 8, Relation.ReflTransGen R (Fin.castLE (by decide) a)
      (Fin.castLE (by decide) b) := fun a b ↦
    (reflTransGen_cycle_connected
      (R := fun x y : Fin 8 ↦ R (Fin.castLE (by decide) x) (Fin.castLE (by decide) y))
      (fun i ↦ ⟨1, by fin_cases i <;> decide⟩) a b).lift (Fin.castLE (by decide)) fun _ _ h ↦ h
  have h08 : Relation.ReflTransGen R 0 8 := Relation.ReflTransGen.single ⟨0, by decide⟩
  have h80 : Relation.ReflTransGen R 8 0 := Relation.ReflTransGen.single ⟨0, by decide⟩
  have h89 : Relation.ReflTransGen R 8 9 := Relation.ReflTransGen.single ⟨1, by decide⟩
  have h98 : Relation.ReflTransGen R 9 8 := Relation.ReflTransGen.single ⟨1, by decide⟩
  have hto0 : ∀ a : Fin 10, Relation.ReflTransGen R a 0 := fun a ↦
    if ha : a.val < 8 then h8 ⟨a.val, ha⟩ 0
    else if h8eq : a = 8 then h8eq ▸ h80
    else (show a = 9 by ext; have := a.isLt; omega) ▸ h98.trans h80
  have hfrom0 : ∀ b : Fin 10, Relation.ReflTransGen R 0 b := fun b ↦
    if hb : b.val < 8 then h8 0 ⟨b.val, hb⟩
    else if h8eq : b = 8 then h8eq ▸ h08
    else (show b = 9 by ext; have := b.isLt; omega) ▸ h08.trans h89
  exact (hto0 f₁).trans (hfrom0 f₂)

/-- Concrete combinatorial ideal triangulation of `S_{2, 3}` (`g = 2`, `n = 3`, `|F| = 10`,
`|E| = 15`) in which cusps `0` and `2` are separated by cusp `1` and share no connecting edge. -/
def genusTwoThreeCuspTriangulation : IdealTriangulation 2 3 (Fin 10) (Fin 15) where
  one_lt_genus := by decide
  cusp_pos := by decide
  glue := s23Glue
  glue_involutive := fun s ↦ by revert s; decide
  glue_ne := by decide
  edgeOf := s23EdgeOf
  edgeOf_glue := by decide
  edgeOf_eq_iff := fun ⟨f, k⟩ t ↦ by revert t; fin_cases f <;> fin_cases k <;> decide
  surjective_edgeOf := fun e ↦ by revert e; decide
  sideDir := fun s ↦
    if s.2 = 0 then !(s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 4 ∨ s.1 = 5)
    else if s.2 = 1 then false else true
  sideDir_glue := by decide
  cornerVertex := fun s ↦ if s.2 = 0 then (if s.1.val < 8 then 0 else 2) else 1
  surjective_cornerVertex := fun i ↦ by revert i; decide
  edgeStart := fun _ ↦ 1
  edgeEnd := s23EdgeEnd
  cornerVertex_next := by decide
  cornerVertex_prev := by decide
  card_faces := by decide
  card_edges := by decide
  connected := s23_connected
  cornerVertex_single_orbit :=
    IdealTriangulation.cornerVertex_single_orbit_of_basepoint
      (fun c : Fin 10 × Fin 3 ↦ ((s23Glue (c.1, c.2 + 2)).1, (s23Glue (c.1, c.2 + 2)).2 + 2))
      (fun s ↦ if s.2 = 0 then (if s.1.val < 8 then 0 else 2) else 1)
      (fun i : Fin 3 ↦ if i = 0 then (0, 0) else if i = 1 then (0, 1) else (8, 0)) 20
      (by decide) (by decide)

/-- In `genusTwoThreeCuspTriangulation`, there are no proper oriented edges from cusp `0` to
cusp `2`. -/
theorem genusTwoThreeCuspTriangulation_directedProperEdges_zero_two :
    genusTwoThreeCuspTriangulation.directedProperEdges 0 2 = ∅ := by
  ext ⟨e, b⟩
  simp only [IdealTriangulation.mem_directedProperEdges, Finset.notMem_empty, iff_false, not_and]
  intro hs ht
  fin_cases b <;> fin_cases e <;>
    simp [IdealTriangulation.orientedEdgeSource_def, IdealTriangulation.orientedEdgeTarget_def,
      genusTwoThreeCuspTriangulation, s23EdgeEnd] at hs ht

/-- Side-gluing involution of the regular octahedron (`S_{0, 6}`: `8` faces, `12` edges, `6`
four-corner vertex orbits). -/
def octahedronGlue (s : Fin 8 × Fin 3) : Fin 8 × Fin 3 :=
  if s.2 = 0 then (if s.1.val < 4 then s.1 + 4 else s.1 - 4, 0)
  else if s.1.val < 4 then
    if s.2 = 1 then (if s.1 = 3 then 0 else s.1 + 1, 2)
    else (if s.1 = 0 then 3 else s.1 - 1, 1)
  else
    if s.2 = 1 then (if s.1 = 4 then 7 else s.1 - 1, 2)
    else (if s.1 = 7 then 4 else s.1 + 1, 1)

theorem octahedronGlue_involutive : Function.Involutive octahedronGlue := fun s ↦ by
  revert s; decide

theorem octahedronGlue_ne (s : Fin 8 × Fin 3) : octahedronGlue s ≠ s := by
  revert s; decide

/-- **Negative witness (excluding merged-cusp lower-genus surfaces)**: the regular octahedron
(`S_{0, 6}`, which has `8 = idealTriangleCount 2 2` faces and `12 = idealEdgeCount 2 2` edges but
`6` vertex orbits) cannot carry any `IdealTriangulation 2 2 (Fin 8) (Fin 12)` structure. -/
theorem not_exists_idealTriangulation_octahedron :
    ¬ ∃ T : IdealTriangulation 2 2 (Fin 8) (Fin 12), T.glue = octahedronGlue := by
  rintro ⟨T, hglue⟩
  let r : Fin 8 × Fin 3 → Fin 8 × Fin 3 :=
    fun c ↦ ((octahedronGlue (c.1, c.2 + 2)).1, (octahedronGlue (c.1, c.2 + 2)).2 + 2)
  have hr4 : ∀ c : Fin 8 × Fin 3, r^[4] c = c := by decide
  have hmod : ∀ (m : ℕ) (c : Fin 8 × Fin 3), r^[m] c = r^[m % 4] c := fun m c ↦ by
    have hq : ∀ q : ℕ, r^[4 * q] c = c := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by omega, Function.iterate_add_apply, ih, hr4]
    conv_lhs => rw [← Nat.div_add_mod m 4]
    rw [Nat.add_comm, Function.iterate_add_apply, hq (m / 4)]
  have hdisj : ∀ (x y : Fin 8 × Fin 3), (∀ k : Fin 4, r^[k.val] x ≠ y) →
      T.cornerVertex x ≠ T.cornerVertex y := fun x y hne hv ↦ by
    obtain ⟨m, hm⟩ := T.cornerVertex_single_orbit x y hv
    have hm' : r^[m] x = y := by simpa [r, hglue] using hm
    rw [hmod m x] at hm'
    exact hne ⟨m % 4, Nat.mod_lt m (by decide)⟩ hm'
  have h01 : T.cornerVertex (0, 0) ≠ T.cornerVertex (0, 1) := hdisj _ _ (by decide)
  have h02 : T.cornerVertex (0, 0) ≠ T.cornerVertex (4, 0) := hdisj _ _ (by decide)
  have h12 : T.cornerVertex (0, 1) ≠ T.cornerVertex (4, 0) := hdisj _ _ (by decide)
  generalize T.cornerVertex (0, 0) = v₀ at h01 h02
  generalize T.cornerVertex (0, 1) = v₁ at h01 h12
  generalize T.cornerVertex (4, 0) = v₂ at h02 h12
  fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all

/-- Positive witness for `IsAdmissibleCurvature` on `Fin 2` (`g = 2`, `n = 2`) with a nonzero
prescribed curvature vector. -/
theorem isAdmissibleCurvature_witness : IsAdmissibleCurvature 2 2 ![Real.pi, -Real.pi] := by
  rw [isAdmissibleCurvature_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, ?_⟩
  simp [Fin.sum_univ_two]; linarith

/-- Negative witness for `IsAdmissibleCurvature` on `Fin 2` (`g = 2`, `n = 2`) violating the upper
bound `κ i < 2π`. -/
theorem not_isAdmissibleCurvature_of_ge_two_pi :
    ¬ IsAdmissibleCurvature 2 2 ![2 * Real.pi, 0] := by
  rw [isAdmissibleCurvature_iff]; rintro ⟨h, _⟩; have h0 := h 0; simp at h0

/-- Negative witness for `IsAdmissibleCurvature` on `Fin 2` (`g = 2`, `n = 2`) satisfying
`κ i < 2π` at every cusp while violating the discrete Gauss–Bonnet lower bound
`∑ i, κ i > 2π(2 - 2g)`. -/
theorem not_isAdmissibleCurvature_of_sum_le :
    ¬ IsAdmissibleCurvature 2 2 ![-2 * Real.pi, -2 * Real.pi] := by
  rw [isAdmissibleCurvature_iff]; rintro ⟨_, hsum⟩; simp [Fin.sum_univ_two] at hsum; linarith

end HyperbolicSurface
end
