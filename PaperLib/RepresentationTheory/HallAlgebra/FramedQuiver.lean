module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
public import TauCeti.RepresentationTheory.Quiver.Symmetrify

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Framed Quiver Representations and Nakajima Quiver Variety Dimension Identities

This module develops framed (and co-framed) quiver representations `Quiver.FramedQuiverRep` on
`TauCeti.QuiverRep` and Nakajima's doubled framed quiver representations
`Quiver.DoubledFramedQuiverRep` on the doubled quiver `Quiver.Symmetrify Q`, together with the
representation, framing, gauge, cotangent doubled, weight-defect, and expected complex and real
dimension invariants of Nakajima quiver varieties directly on `(Q : Type u) [Quiver.{v} Q]`,
proves Hamiltonian symplectic-reduction, Cartan self-pairing, framing biadditivity, quadratic
gauge-shift, and `Qᵒᵖ` orientation-invariance identities, establishes `Module.finrank` vector-space
dimension bridges over fields (including the doubled cotangent space $\mathbf{M}(V, W)$), and
evaluates the Kronecker quiver invariants on `TauCeti.Quiver.Kronecker Bool`.

## Main declarations

- `Quiver.FramedQuiverRep`, `Quiver.FramedQuiverRep.zero`, `Quiver.FramedQuiverRep.gaugeDimVec`,
  `Quiver.FramedQuiverRep.framingDimVec`: framed and co-framed quiver representations built on
  `TauCeti.QuiverRep` and their integer gauge and framing dimension vectors.
- `Quiver.DoubledFramedQuiverRep`, `Quiver.DoubledFramedQuiverRep.arrowMap`,
  `Quiver.DoubledFramedQuiverRep.reverseArrowMap`, `Quiver.DoubledFramedQuiverRep.ofData`:
  Nakajima's doubled framed quiver representations on `Quiver.Symmetrify Q` with forward and
  reverse arrow maps together with incoming framing and outgoing co-framing maps.
- `Quiver.repSpaceDim`, `Quiver.framingPairing`, `Quiver.framingBilinMap`, `Quiver.gaugeDim`,
  `Quiver.doubledRepDim`, `Quiver.nakajimaDefect`, `Quiver.nakajimaExpectedDim`,
  `Quiver.nakajimaRealDim`: Nakajima quiver variety dimension invariants.
- `Quiver.titsForm_eq_gaugeDim_sub_repSpaceDim`,
  `Quiver.titsPolarForm_self_eq_two_mul_gaugeDim_sub_repSpaceDim`,
  `Quiver.nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim`,
  `Quiver.nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm`,
  `Quiver.nakajimaRealDim_eq_two_doubledRepDim_sub_four_gaugeDim`: symplectic-reduction and Cartan
  self-pairing dimension identities.
- `Quiver.framingPairing_add_right`, `Quiver.framingPairing_add_left`,
  `Quiver.nakajimaDefect_add_right`, `Quiver.nakajimaDefect_add_left`,
  `Quiver.nakajimaExpectedDim_add_left`: framing biadditivity and quadratic gauge-shift expansions.
- `Quiver.repSpaceDim_opposite`, `Quiver.titsForm_opposite`, `Quiver.doubledRepDim_opposite`,
  `Quiver.nakajimaDefect_opposite`, `Quiver.nakajimaExpectedDim_opposite`: orientation invariance
  under arrow reversal `Qᵒᵖ`.
- `Quiver.repSpaceDim_symmetrify`, `Quiver.doubledRepDim_eq_repSpaceDim_symmetrify_add`,
  `Quiver.repSpaceDim_dimVector_eq_finrank`, `Quiver.framingPairing_dimVec_eq_finrank`,
  `Quiver.gaugeDim_dimVector_eq_finrank`, `Quiver.doubledRepDim_dimVec_eq_finrank`,
  `Quiver.doubledRepDim_dimVec_eq_finrank_split`: vector-space `Module.finrank` bridges over fields,
  matching `Quiver.doubledRepDim` to Nakajima's doubled cotangent space $\mathbf{M}(V, W)$.
-/

@[expose] public section

section FramedQuiverRepresentations

open scoped BigOperators ZeroObject
open CategoryTheory CategoryTheory.Limits Opposite

namespace Quiver

universe w u v t m

/-- A *framed (and co-framed) quiver representation* of a quiver `Q` over a ring `k` with vertex
framing modules `W : Q → Type m`, consisting of an unframed quiver representation
`rep : TauCeti.QuiverRep.{w, u, v, t} k Q`, incoming framing linear maps
`inMap i : W i →ₗ[k] vertexSpace i`, and outgoing co-framing linear maps
`outMap i : vertexSpace i →ₗ[k] W i`. Applying `FramedQuiverRep` to the doubled quiver
`Quiver.Symmetrify Q` yields Nakajima's doubled framed quiver representation
`Quiver.DoubledFramedQuiverRep k Q W` modeling Nakajima's cotangent space $\mathbf{M}(V, W)$. -/
@[ext]
structure FramedQuiverRep (k : Type w) (Q : Type u) [Ring k] [Quiver.{v} Q]
    (W : Q → Type m) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] where
  /-- Underlying unframed quiver representation $V \in \mathrm{Rep}_k(Q)$. -/
  rep : TauCeti.QuiverRep.{w, u, v, t} k Q
  /-- Incoming framing homomorphisms $I_i : W_i \to_k V_i$ at each vertex $i \in Q$. -/
  inMap : ∀ i : Q, W i →ₗ[k] TauCeti.QuiverRep.vertexSpace k Q rep i
  /-- Outgoing co-framing homomorphisms $J_i : V_i \to_k W_i$ at each vertex $i \in Q$. -/
  outMap : ∀ i : Q, TauCeti.QuiverRep.vertexSpace k Q rep i →ₗ[k] W i

namespace FramedQuiverRep

section Ring

variable {k : Type w} {Q : Type u} [Ring k] [Quiver.{v} Q]
  {W : Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

variable (k Q W) in
/-- The zero framed quiver representation, with underlying zero functor `0` and zero incoming and
outgoing framing maps. -/
noncomputable def zero : FramedQuiverRep.{w, u, v, w, m} k Q W where
  rep := 0
  inMap _ := 0
  outMap _ := 0

/-- Default `Inhabited` instance on `FramedQuiverRep` given by `FramedQuiverRep.zero`. -/
noncomputable instance instInhabited : Inhabited (FramedQuiverRep.{w, u, v, w, m} k Q W) :=
  ⟨zero k Q W⟩

/-- The underlying representation of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_rep : (zero k Q W).rep = 0 :=
  rfl

/-- Every incoming framing map of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_inMap (i : Q) : (zero k Q W).inMap i = 0 :=
  rfl

/-- Every outgoing co-framing map of `FramedQuiverRep.zero` is `0`. -/
@[simp, grind =]
theorem zero_outMap (i : Q) : (zero k Q W).outMap i = 0 :=
  rfl

/-- Gauge dimension vector $i \mapsto (\mathrm{rk}_k(V_i) : \mathbb{Z}) \in \mathbb{Z}^Q$ of a
framed quiver representation, using `Module.finrank` (which evaluates to `0` if $V_i$ is not free
of finite rank over $k$). -/
noncomputable def gaugeDimVec (F : FramedQuiverRep.{w, u, v, t, m} k Q W) : Q → ℤ :=
  fun i ↦ (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ)

/-- Unfolded definition of `Quiver.FramedQuiverRep.gaugeDimVec`. -/
theorem gaugeDimVec_def (F : FramedQuiverRep.{w, u, v, t, m} k Q W) :
    F.gaugeDimVec = fun i ↦ (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ) :=
  rfl

/-- Evaluation of `FramedQuiverRep.gaugeDimVec` at vertex `i : Q`. -/
@[simp, grind =]
theorem gaugeDimVec_apply (F : FramedQuiverRep.{w, u, v, t, m} k Q W) (i : Q) :
    F.gaugeDimVec i = (Module.finrank k (TauCeti.QuiverRep.vertexSpace k Q F.rep i) : ℤ) :=
  rfl

/-- Framing dimension vector $i \mapsto (\mathrm{rk}_k(W_i) : \mathbb{Z}) \in \mathbb{Z}^Q$ of a
framed quiver representation, using `Module.finrank`. -/
noncomputable def framingDimVec (F : FramedQuiverRep.{w, u, v, t, m} k Q W) : Q → ℤ :=
  let _ := F.rep
  fun i ↦ (Module.finrank k (W i) : ℤ)

/-- Unfolded definition of `Quiver.FramedQuiverRep.framingDimVec`. -/
theorem framingDimVec_def (F : FramedQuiverRep.{w, u, v, t, m} k Q W) :
    F.framingDimVec = fun i ↦ (Module.finrank k (W i) : ℤ) :=
  rfl

/-- Evaluation of `FramedQuiverRep.framingDimVec` at vertex `i : Q`. -/
@[simp, grind =]
theorem framingDimVec_apply (F : FramedQuiverRep.{w, u, v, t, m} k Q W) (i : Q) :
    F.framingDimVec i = (Module.finrank k (W i) : ℤ) :=
  rfl

end Ring

section Field

variable {K : Type w} {Q : Type u} [Field K] [Quiver.{v} Q]
  {W : Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Over a field `K`, `FramedQuiverRep.gaugeDimVec` agrees vertexwise with the integer cast of
`TauCeti.dimVector F.rep`. -/
theorem gaugeDimVec_eq_natCast_dimVector (F : FramedQuiverRep.{w, u, v, t, m} K Q W) :
    F.gaugeDimVec = fun i ↦ (TauCeti.dimVector F.rep i : ℤ) := by
  ext i
  rw [gaugeDimVec_apply, TauCeti.dimVector_apply]
  rfl

end Field

end FramedQuiverRep

/-- A *doubled framed quiver representation* of a quiver `Q` over a ring `k` with vertex framing
modules `W : Symmetrify Q → Type m`, defined as a framed and co-framed representation of the
doubled quiver `Quiver.Symmetrify Q`. It carries a vertex module $V_i$ at each vertex $i \in Q$,
forward arrow maps $B_e : V_a \to_k V_b$ and reverse arrow maps $B_{e^*} : V_b \to_k V_a$ for every
arrow $e : a \to b$ of $Q$, incoming framing maps $I_i : W_i \to_k V_i$, and outgoing co-framing
maps $J_i : V_i \to_k W_i$, modeling Nakajima's cotangent space $\mathbf{M}(V, W)$. -/
abbrev DoubledFramedQuiverRep (k : Type w) (Q : Type u) [Ring k] [Quiver.{v + 1} Q]
    (W : Symmetrify Q → Type m) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] :=
  FramedQuiverRep.{w, u, v + 1, t, m} k (Symmetrify Q) W

namespace DoubledFramedQuiverRep

section Ring

variable {k : Type w} {Q : Type u} [Ring k] [Quiver.{v + 1} Q]
  {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Forward arrow linear map $B_e : V_a \to_k V_b$ of a doubled framed quiver representation along
an original arrow `e : a ⟶ b`. -/
noncomputable def arrowMap (F : DoubledFramedQuiverRep.{w, u, v, t, m} k Q W) {a b : Q}
    (e : a ⟶ b) :
    TauCeti.QuiverRep.vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj a) →ₗ[k]
      TauCeti.QuiverRep.vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj b) :=
  TauCeti.QuiverRep.mapₗ k (Symmetrify Q) F.rep (Symmetrify.of.map e).toPath

/-- Definitional unfolding of `Quiver.DoubledFramedQuiverRep.arrowMap`. -/
theorem arrowMap_def (F : DoubledFramedQuiverRep.{w, u, v, t, m} k Q W) {a b : Q} (e : a ⟶ b) :
    arrowMap F e =
      TauCeti.QuiverRep.mapₗ k (Symmetrify Q) F.rep (Symmetrify.of.map e).toPath :=
  rfl

/-- Reverse arrow linear map $B_{e^*} : V_b \to_k V_a$ of a doubled framed quiver representation
along the formal reverse of an original arrow `e : a ⟶ b`. -/
noncomputable def reverseArrowMap (F : DoubledFramedQuiverRep.{w, u, v, t, m} k Q W) {a b : Q}
    (e : a ⟶ b) :
    TauCeti.QuiverRep.vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj b) →ₗ[k]
      TauCeti.QuiverRep.vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj a) :=
  TauCeti.QuiverRep.mapₗ k (Symmetrify Q) F.rep (Quiver.reverse (Symmetrify.of.map e)).toPath

/-- Definitional unfolding of `Quiver.DoubledFramedQuiverRep.reverseArrowMap`. -/
theorem reverseArrowMap_def (F : DoubledFramedQuiverRep.{w, u, v, t, m} k Q W) {a b : Q}
    (e : a ⟶ b) :
    reverseArrowMap F e =
      TauCeti.QuiverRep.mapₗ k (Symmetrify Q) F.rep
        (Quiver.reverse (Symmetrify.of.map e)).toPath :=
  rfl

/-- Underlying prefunctor `Symmetrify Q ⥤q ModuleCat.{t} k` built from vertex modules `V`, forward
arrow maps `fwd`, and reverse arrow maps `rev`. -/
noncomputable def ofDataPrefunctor (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a)) :
    Symmetrify Q ⥤q ModuleCat.{t} k where
  obj i := (fun j : Q ↦ ModuleCat.of k (V j)) i
  map {x y} f :=
    (fun (a b : Q) (g : (a ⟶ b) ⊕ (b ⟶ a)) ↦
      (match g with
      | Sum.inl e => ModuleCat.ofHom (fwd a b e)
      | Sum.inr e => ModuleCat.ofHom (rev b a e) :
        ModuleCat.of k (V a) ⟶ ModuleCat.of k (V b))) x y f

/-- Construct a `DoubledFramedQuiverRep k Q W` directly from vertex modules `V`, forward arrow maps
`fwd`, reverse arrow maps `rev`, incoming framing maps `inMap`, and outgoing co-framing maps
`outMap`. -/
noncomputable def ofData (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i)) :
    DoubledFramedQuiverRep.{w, u, v, t, m} k Q W where
  rep := Paths.lift (ofDataPrefunctor V fwd rev)
  inMap := fun i : Symmetrify Q ↦ (fun j : Q ↦ inMap j) i
  outMap := fun i : Symmetrify Q ↦ (fun j : Q ↦ outMap j) i

/-- Identification of the vertex space of `DoubledFramedQuiverRep.ofData V fwd rev inMap outMap`
at `i : Q` with `V i`. -/
noncomputable def ofDataVertexEquiv (V : Q → Type t) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i)) (i : Q) :
    TauCeti.QuiverRep.vertexSpace k (Symmetrify Q)
      (ofData V fwd rev inMap outMap).rep (Symmetrify.of.obj i) ≃ₗ[k] V i :=
  LinearEquiv.refl k (V i)

/-- Forward arrow evaluation of `Quiver.DoubledFramedQuiverRep.ofData`. -/
@[simp, grind =]
theorem ofData_arrowMap (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i))
    {a b : Q} (e : a ⟶ b)
    (x : TauCeti.QuiverRep.vertexSpace k (Symmetrify Q)
      (ofData V fwd rev inMap outMap).rep (Symmetrify.of.obj a)) :
    ofDataVertexEquiv V fwd rev inMap outMap b (arrowMap (ofData V fwd rev inMap outMap) e x) =
      fwd a b e (ofDataVertexEquiv V fwd rev inMap outMap a x) :=
  congrArg (fun φ ↦ ofDataVertexEquiv V fwd rev inMap outMap b (ModuleCat.Hom.hom φ x))
    (Paths.lift_toPath (ofDataPrefunctor V fwd rev) (Symmetrify.of.map e))

/-- Reverse arrow evaluation of `Quiver.DoubledFramedQuiverRep.ofData`. -/
@[simp, grind =]
theorem ofData_reverseArrowMap (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i))
    {a b : Q} (e : a ⟶ b)
    (y : TauCeti.QuiverRep.vertexSpace k (Symmetrify Q)
      (ofData V fwd rev inMap outMap).rep (Symmetrify.of.obj b)) :
    ofDataVertexEquiv V fwd rev inMap outMap a
        (reverseArrowMap (ofData V fwd rev inMap outMap) e y) =
      rev a b e (ofDataVertexEquiv V fwd rev inMap outMap b y) :=
  congrArg (fun φ ↦ ofDataVertexEquiv V fwd rev inMap outMap a (ModuleCat.Hom.hom φ y))
    (Paths.lift_toPath (ofDataPrefunctor V fwd rev) (Quiver.reverse (Symmetrify.of.map e)))

/-- Incoming framing evaluation of `Quiver.DoubledFramedQuiverRep.ofData`. -/
@[simp, grind =]
theorem ofData_inMap (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i)) (i : Q)
    (w : W (Symmetrify.of.obj i)) :
    ofDataVertexEquiv V fwd rev inMap outMap i
        ((ofData V fwd rev inMap outMap).inMap (Symmetrify.of.obj i) w) =
      inMap i w :=
  rfl

/-- Outgoing co-framing evaluation of `Quiver.DoubledFramedQuiverRep.ofData`. -/
@[simp, grind =]
theorem ofData_outMap (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (fwd : ∀ (a b : Q), (a ⟶ b) → (V a →ₗ[k] V b))
    (rev : ∀ (a b : Q), (a ⟶ b) → (V b →ₗ[k] V a))
    (inMap : ∀ i : Q, W (Symmetrify.of.obj i) →ₗ[k] V i)
    (outMap : ∀ i : Q, V i →ₗ[k] W (Symmetrify.of.obj i)) (i : Q)
    (x : TauCeti.QuiverRep.vertexSpace k (Symmetrify Q)
      (ofData V fwd rev inMap outMap).rep (Symmetrify.of.obj i)) :
    (ofData V fwd rev inMap outMap).outMap (Symmetrify.of.obj i) x =
      outMap i (ofDataVertexEquiv V fwd rev inMap outMap i x) :=
  rfl

end Ring

end DoubledFramedQuiverRep

section VertexOnlyInvariants

universe u'

variable (Q : Type u') [Fintype Q]

/-- Framing dimension pairing $v \cdot w = \sum_{i \in Q} v(i) w(i)$ of gauge and framing dimension
vectors $v, w \in \mathbb{Z}^Q$. -/
def framingPairing (v w : Q → ℤ) : ℤ :=
  ∑ i : Q, v i * w i

/-- Evaluation of `Quiver.framingPairing` as $\sum_{i \in Q} v(i) w(i)$. -/
@[simp, grind =]
theorem framingPairing_apply (v w : Q → ℤ) :
    framingPairing Q v w = ∑ i : Q, v i * w i :=
  rfl

/-- The framing pairing $v \cdot w = \sum_{i \in Q} v(i) w(i)$ bundled as a $\mathbb{Z}$-bilinear
form on $\mathbb{Z}^Q$. -/
def framingBilinMap : LinearMap.BilinForm ℤ (Q → ℤ) :=
  LinearMap.mk₂ ℤ (framingPairing Q)
    (fun v₁ v₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_assoc, ← Finset.mul_sum])
    (fun v w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_left_comm, ← Finset.mul_sum])

/-- Unfolded definition of `Quiver.framingBilinMap`. -/
theorem framingBilinMap_def (v w : Q → ℤ) :
    framingBilinMap Q v w = ∑ i : Q, v i * w i :=
  rfl

/-- Evaluation of `Quiver.framingBilinMap` in terms of `Quiver.framingPairing`. -/
@[simp, grind =]
theorem framingBilinMap_apply (v w : Q → ℤ) :
    framingBilinMap Q v w = framingPairing Q v w :=
  rfl

/-- Right additivity $v \cdot (w_1 + w_2) = v \cdot w_1 + v \cdot w_2$ of
`Quiver.framingPairing`. -/
theorem framingPairing_add_right (v w₁ w₂ : Q → ℤ) :
    framingPairing Q v (w₁ + w₂) = framingPairing Q v w₁ + framingPairing Q v w₂ := by
  simp only [framingPairing_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left additivity $(v_1 + v_2) \cdot w = v_1 \cdot w + v_2 \cdot w$ of `Quiver.framingPairing`. -/
theorem framingPairing_add_left (v₁ v₂ w : Q → ℤ) :
    framingPairing Q (v₁ + v₂) w = framingPairing Q v₁ w + framingPairing Q v₂ w := by
  simp only [framingPairing_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Dimension $\sum_{i \in Q} v(i)^2$ of the vertex reductive gauge group
$\mathrm{GL}(v) = \prod_{i \in Q} \mathrm{GL}(V_i)$ (and of its Lie algebra $\mathfrak{gl}(v)$). -/
def gaugeDim (v : Q → ℤ) : ℤ :=
  ∑ i : Q, v i * v i

/-- Evaluation of `Quiver.gaugeDim` as $\sum_{i \in Q} v(i) v(i)$. -/
@[simp, grind =]
theorem gaugeDim_apply (v : Q → ℤ) :
    gaugeDim Q v = ∑ i : Q, v i * v i :=
  rfl

private theorem framingPairing_opposite_aux [Fintype Qᵒᵖ] (v w : Q → ℤ) :
    framingPairing Qᵒᵖ (v ∘ unop) (w ∘ unop) = framingPairing Q v w := by
  rw [framingPairing_apply, framingPairing_apply]
  exact Fintype.sum_equiv Opposite.equivToOpposite.symm
    (fun x ↦ (v ∘ unop) x * (w ∘ unop) x) (fun i ↦ v i * w i) (fun _ ↦ rfl)

end VertexOnlyInvariants

section NakajimaInvariants

universe u' v'

variable (Q : Type u') [Quiver.{v'} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Dimension $\sum_{a, b \in Q} \lvert a \longrightarrow b \rvert \cdot (v(a) v(b))$ of the
unframed representation space $\mathrm{Rep}(Q, v)$ of a finite quiver $Q$. -/
def repSpaceDim (v : Q → ℤ) : ℤ :=
  ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (v a * v b)

/-- Evaluation of `Quiver.repSpaceDim` as a double sum over vertex pairs. -/
@[simp, grind =]
theorem repSpaceDim_apply (v : Q → ℤ) :
    repSpaceDim Q v = ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (v a * v b) :=
  rfl

/-- Complex dimension $2(\dim \mathrm{Rep}(Q, v) + v \cdot w)$ of Nakajima's cotangent doubled
framed representation space $\mathbf{M}(v, w)$. -/
def doubledRepDim (v w : Q → ℤ) : ℤ :=
  2 * (repSpaceDim Q v + framingPairing Q v w)

/-- Evaluation of `Quiver.doubledRepDim` as $2(\dim \mathrm{Rep}(Q, v) + v \cdot w)$. -/
@[simp, grind =]
theorem doubledRepDim_apply (v w : Q → ℤ) :
    doubledRepDim Q v w = 2 * (repSpaceDim Q v + framingPairing Q v w) :=
  rfl

/-- Nakajima weight defect $\mathrm{def}_Q(v, w) = v \cdot w - q_Q(v)$, where $q_Q$ is
`TauCeti.titsForm Q`. -/
def nakajimaDefect (v w : Q → ℤ) : ℤ :=
  framingPairing Q v w - TauCeti.titsForm Q v

/-- Evaluation of `Quiver.nakajimaDefect` as $v \cdot w - q_Q(v)$. -/
@[simp, grind =]
theorem nakajimaDefect_apply (v w : Q → ℤ) :
    nakajimaDefect Q v w = framingPairing Q v w - TauCeti.titsForm Q v :=
  rfl

/-- Expected complex dimension $2\,\mathrm{def}_Q(v, w) = 2(v \cdot w - q_Q(v))$ of the Nakajima
quiver variety $\mathfrak{M}_\theta(v, w)$. -/
def nakajimaExpectedDim (v w : Q → ℤ) : ℤ :=
  2 * nakajimaDefect Q v w

/-- Evaluation of `Quiver.nakajimaExpectedDim` as $2\,\mathrm{def}_Q(v, w)$. -/
@[simp, grind =]
theorem nakajimaExpectedDim_apply (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = 2 * nakajimaDefect Q v w :=
  rfl

/-- Expected real (hyperkähler) dimension $4\,\mathrm{def}_Q(v, w)$ of the Nakajima quiver variety
$\mathfrak{M}_\theta(v, w)$. -/
def nakajimaRealDim (v w : Q → ℤ) : ℤ :=
  4 * nakajimaDefect Q v w

/-- Evaluation of `Quiver.nakajimaRealDim` as $4\,\mathrm{def}_Q(v, w)$. -/
@[simp, grind =]
theorem nakajimaRealDim_apply (v w : Q → ℤ) :
    nakajimaRealDim Q v w = 4 * nakajimaDefect Q v w :=
  rfl

/-! ### Symplectic reduction and Cartan self-pairing identities -/

/-- The Tits quadratic form `TauCeti.titsForm Q v` equals
$\dim \mathrm{GL}(v) - \dim \mathrm{Rep}(Q, v)$. -/
theorem titsForm_eq_gaugeDim_sub_repSpaceDim (v : Q → ℤ) :
    TauCeti.titsForm Q v = gaugeDim Q v - repSpaceDim Q v := by
  rw [TauCeti.titsForm_def, TauCeti.eulerForm_eq_sum_card, gaugeDim_apply, repSpaceDim_apply]

/-- The polarized Tits self-pairing `TauCeti.titsPolarForm Q v v` equals
$2(\dim \mathrm{GL}(v) - \dim \mathrm{Rep}(Q, v))$. -/
theorem titsPolarForm_self_eq_two_mul_gaugeDim_sub_repSpaceDim (v : Q → ℤ) :
    TauCeti.titsPolarForm Q v v = 2 * (gaugeDim Q v - repSpaceDim Q v) := by
  rw [TauCeti.titsPolarForm_def, ← TauCeti.titsForm_def, titsForm_eq_gaugeDim_sub_repSpaceDim]
  ring

/-- Hamiltonian symplectic-reduction formula: the expected complex dimension of
$\mathfrak{M}_\theta(v, w)$ equals
$\dim_{\mathbb{C}} \mathbf{M}(v, w) - 2 \dim \mathrm{GL}(v)$. -/
theorem nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = doubledRepDim Q v w - 2 * gaugeDim Q v := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, doubledRepDim_apply,
    titsForm_eq_gaugeDim_sub_repSpaceDim]
  ring

/-- Kac--Moody weight-space dimension formula: the expected complex dimension of
$\mathfrak{M}_\theta(v, w)$ equals $2(v \cdot w) - (v, v)_Q$. -/
theorem nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm (v w : Q → ℤ) :
    nakajimaExpectedDim Q v w = 2 * framingPairing Q v w - TauCeti.titsPolarForm Q v v := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, TauCeti.titsPolarForm_def,
    ← TauCeti.titsForm_def]
  ring

/-- Real symplectic-reduction formula: the expected real dimension of $\mathfrak{M}_\theta(v, w)$
equals $2 \dim_{\mathbb{C}} \mathbf{M}(v, w) - 4 \dim \mathrm{GL}(v)$. -/
theorem nakajimaRealDim_eq_two_doubledRepDim_sub_four_gaugeDim (v w : Q → ℤ) :
    nakajimaRealDim Q v w = 2 * doubledRepDim Q v w - 4 * gaugeDim Q v := by
  have h := nakajimaExpectedDim_eq_doubledRepDim_sub_two_gaugeDim Q v w
  rw [nakajimaExpectedDim_apply] at h
  rw [nakajimaRealDim_apply]
  linarith

/-! ### Quadratic gauge-shift expansions -/

/-- Framing shift identity $\mathrm{def}_Q(v, w_1 + w_2) = \mathrm{def}_Q(v, w_1) + v \cdot w_2$. -/
theorem nakajimaDefect_add_right (v w₁ w₂ : Q → ℤ) :
    nakajimaDefect Q v (w₁ + w₂) = nakajimaDefect Q v w₁ + framingPairing Q v w₂ := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, framingPairing_add_right]
  ring

/-- Quadratic gauge-shift expansion
$\mathrm{def}_Q(v_1 + v_2, w) = \mathrm{def}_Q(v_1, w) + \mathrm{def}_Q(v_2, w) - (v_1, v_2)_Q$. -/
theorem nakajimaDefect_add_left (v₁ v₂ w : Q → ℤ) :
    nakajimaDefect Q (v₁ + v₂) w =
      nakajimaDefect Q v₁ w + nakajimaDefect Q v₂ w - TauCeti.titsPolarForm Q v₁ v₂ := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, nakajimaDefect_apply,
    framingPairing_add_left, TauCeti.titsForm_add]
  ring

/-- Quadratic gauge-shift expansion for the expected complex dimension:
$2\,\mathrm{def}_Q(v_1 + v_2, w) = 2\,\mathrm{def}_Q(v_1, w) + 2\,\mathrm{def}_Q(v_2, w) -
2(v_1, v_2)_Q$. -/
theorem nakajimaExpectedDim_add_left (v₁ v₂ w : Q → ℤ) :
    nakajimaExpectedDim Q (v₁ + v₂) w =
      nakajimaExpectedDim Q v₁ w + nakajimaExpectedDim Q v₂ w -
        2 * TauCeti.titsPolarForm Q v₁ v₂ := by
  rw [nakajimaExpectedDim_apply, nakajimaExpectedDim_apply, nakajimaExpectedDim_apply,
    nakajimaDefect_add_left]
  ring

/-! ### Orientation invariance under `Qᵒᵖ` -/

section OppositeInvariance

variable [Fintype Qᵒᵖ] [∀ a b : Qᵒᵖ, Fintype (a ⟶ b)]

/-- Reversing all arrows of $Q$ preserves the unframed representation dimension
`Quiver.repSpaceDim`. -/
theorem repSpaceDim_opposite (v : Q → ℤ) :
    repSpaceDim Qᵒᵖ (v ∘ unop) = repSpaceDim Q v := by
  rw [repSpaceDim_apply, repSpaceDim_apply]
  have houter :
      (∑ a : Qᵒᵖ, ∑ b : Qᵒᵖ, (Fintype.card (a ⟶ b) : ℤ) * ((v ∘ unop) a * (v ∘ unop) b)) =
        ∑ a : Q, ∑ b : Q, (Fintype.card (b ⟶ a) : ℤ) * (v a * v b) := by
    refine Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun a ↦ ?_
    refine Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun b ↦ ?_
    have hcard : Fintype.card (a ⟶ b) = Fintype.card (unop b ⟶ unop a) :=
      Fintype.card_congr Quiver.Hom.opEquiv.symm
    change (Fintype.card (a ⟶ b) : ℤ) * (v (unop a) * v (unop b)) =
      (Fintype.card (unop b ⟶ unop a) : ℤ) * (v (unop a) * v (unop b))
    rw [hcard]
  rw [houter, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Reversing all arrows of $Q$ preserves the Tits quadratic form `TauCeti.titsForm`. -/
theorem titsForm_opposite (v : Q → ℤ) :
    TauCeti.titsForm Qᵒᵖ (v ∘ unop) = TauCeti.titsForm Q v := by
  have hgauge : gaugeDim Qᵒᵖ (v ∘ unop) = gaugeDim Q v :=
    framingPairing_opposite_aux Q v v
  rw [titsForm_eq_gaugeDim_sub_repSpaceDim, titsForm_eq_gaugeDim_sub_repSpaceDim,
    hgauge, repSpaceDim_opposite]

/-- Reversing all arrows of $Q$ preserves `Quiver.doubledRepDim`. -/
theorem doubledRepDim_opposite (v w : Q → ℤ) :
    doubledRepDim Qᵒᵖ (v ∘ unop) (w ∘ unop) = doubledRepDim Q v w := by
  rw [doubledRepDim_apply, doubledRepDim_apply, repSpaceDim_opposite,
    framingPairing_opposite_aux]

/-- Reversing all arrows of $Q$ preserves the Nakajima weight defect `Quiver.nakajimaDefect`. -/
theorem nakajimaDefect_opposite (v w : Q → ℤ) :
    nakajimaDefect Qᵒᵖ (v ∘ unop) (w ∘ unop) = nakajimaDefect Q v w := by
  rw [nakajimaDefect_apply, nakajimaDefect_apply, framingPairing_opposite_aux, titsForm_opposite]

/-- Reversing all arrows of $Q$ preserves the expected complex dimension
`Quiver.nakajimaExpectedDim`. -/
theorem nakajimaExpectedDim_opposite (v w : Q → ℤ) :
    nakajimaExpectedDim Qᵒᵖ (v ∘ unop) (w ∘ unop) = nakajimaExpectedDim Q v w := by
  rw [nakajimaExpectedDim_apply, nakajimaExpectedDim_apply, nakajimaDefect_opposite]

end OppositeInvariance

/-! ### Vector-space `Module.finrank` bridges over fields -/

/-- Over a field $K$, for any vertexwise finite-dimensional quiver representation $V$ of a finite
quiver $Q$, `Quiver.repSpaceDim` on its cast dimension vector equals the `Module.finrank` of the
product arrow-homomorphism space
$\prod_{a, b \in Q} \prod_{e : a \longrightarrow b} \mathrm{Hom}_K(V_a, V_b)$. -/
theorem repSpaceDim_dimVector_eq_finrank.{w', t'} {K : Type w'} [Field K]
    (V : TauCeti.QuiverRep.{w', u', v', t'} K Q)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q V i)] :
    repSpaceDim Q (fun i ↦ (TauCeti.dimVector V i : ℤ)) =
      (Module.finrank K
        (∀ (a b : Q) (_ : a ⟶ b),
          TauCeti.QuiverRep.vertexSpace K Q V a →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K Q V b) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, repSpaceDim_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Module.finrank_pi_fintype K, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Module.finrank_pi_fintype K, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_linearMap K K, Nat.cast_mul, Nat.cast_mul,
    TauCeti.dimVector_apply, TauCeti.dimVector_apply]
  rfl

omit [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Over a field $K$, for any vertexwise finite-dimensional framed quiver representation $F$ of a
quiver $Q$ with finite vertex set and finite-dimensional framing spaces $W_i$,
`Quiver.framingPairing F.gaugeDimVec F.framingDimVec` equals the `Module.finrank` of
$\prod_{i \in Q} \mathrm{Hom}_K(W_i, V_i)$. -/
theorem framingPairing_dimVec_eq_finrank.{w', t', m'} {K : Type w'} [Field K]
    (W : Q → Type m') [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
    (F : FramedQuiverRep.{w', u', v', t', m'} K Q W)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q F.rep i)] :
    framingPairing Q F.gaugeDimVec F.framingDimVec =
      (Module.finrank K
        (∀ i : Q, W i →ₗ[K] TauCeti.QuiverRep.vertexSpace K Q F.rep i) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_linearMap K K, Nat.cast_mul, mul_comm]
  rfl

omit [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Over a field $K$, for any vertexwise finite-dimensional quiver representation $V$ of a quiver
$Q$ with finite vertex set, `Quiver.gaugeDim` on its cast dimension vector equals the
`Module.finrank` of the gauge Lie algebra $\prod_{i \in Q} \mathrm{End}_K(V_i)$. -/
theorem gaugeDim_dimVector_eq_finrank.{w', t'} {K : Type w'} [Field K]
    (V : TauCeti.QuiverRep.{w', u', v', t'} K Q)
    [∀ i : Q, FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K Q V i)] :
    gaugeDim Q (fun i ↦ (TauCeti.dimVector V i : ℤ)) =
      (Module.finrank K
        (∀ i : Q, Module.End K (TauCeti.QuiverRep.vertexSpace K Q V i)) : ℤ) := by
  classical
  rw [Module.finrank_pi_fintype K, Nat.cast_sum, gaugeDim_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_linearMap K K, Nat.cast_mul, TauCeti.dimVector_apply]
  rfl

end NakajimaInvariants

section DoubledQuiverBridges

universe u' v'

variable (Q : Type u') [Quiver.{v' + 1} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- The unframed representation space dimension of the doubled quiver `Quiver.Symmetrify Q` equals
twice `Quiver.repSpaceDim Q v`. -/
theorem repSpaceDim_symmetrify (v : Q → ℤ) :
    repSpaceDim (Symmetrify Q) (fun i : Symmetrify Q ↦ v i) = 2 * repSpaceDim Q v := by
  rw [repSpaceDim_apply, repSpaceDim_apply]
  change (∑ a : Q, ∑ b : Q,
      (Fintype.card (Symmetrify.of.obj a ⟶ Symmetrify.of.obj b) : ℤ) * (v a * v b)) = _
  simp_rw [TauCeti.card_symmetrify_hom, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hrev : (∑ a : Q, ∑ b : Q, (Fintype.card (b ⟶ a) : ℤ) * (v a * v b)) =
      ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (v a * v b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrev, two_mul]

/-- `Quiver.doubledRepDim Q v w` equals the representation space dimension of the doubled quiver
`Quiver.Symmetrify Q` plus twice the framing pairing $v \cdot w$ (counting incoming framing maps
$W_i \to V_i$ and outgoing co-framing maps $V_i \to W_i$). -/
theorem doubledRepDim_eq_repSpaceDim_symmetrify_add (v w : Q → ℤ) :
    doubledRepDim Q v w =
      repSpaceDim (Symmetrify Q) (fun i : Symmetrify Q ↦ v i) + 2 * framingPairing Q v w := by
  rw [doubledRepDim_apply, repSpaceDim_symmetrify]
  ring

/-- Over a field $K$, for any vertexwise finite-dimensional doubled framed quiver representation
`F : Quiver.DoubledFramedQuiverRep K Q W` of a finite quiver $Q$ with finite-dimensional framing
spaces $W_i$, `Quiver.doubledRepDim` on its gauge and framing dimension vectors equals the
`Module.finrank` of Nakajima's doubled cotangent space
$\mathrm{Rep}_K(\overline{Q}, V) \times \prod_i \mathrm{Hom}_K(W_i, V_i) \times
\prod_i \mathrm{Hom}_K(V_i, W_i)$. -/
theorem doubledRepDim_dimVec_eq_finrank.{w', t', m'} {K : Type w'} [Field K]
    (W : Symmetrify Q → Type m') [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
    (F : DoubledFramedQuiverRep.{w', u', v', t', m'} K Q W)
    [∀ i : Symmetrify Q,
      FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep i)] :
    doubledRepDim Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        ((∀ (a b : Symmetrify Q) (_ : a ⟶ b),
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep a →ₗ[K]
              TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep b) ×
         (∀ i : Q, W (Symmetrify.of.obj i) →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i)) ×
         (∀ i : Q,
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i) →ₗ[K]
              W (Symmetrify.of.obj i))) : ℤ) := by
  classical
  have hrep : repSpaceDim (Symmetrify Q)
        (fun i : Symmetrify Q ↦ F.gaugeDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ (a b : Symmetrify Q) (_ : a ⟶ b),
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep a →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep b) : ℤ) := by
    have h := repSpaceDim_dimVector_eq_finrank (Symmetrify Q) F.rep
    rw [← FramedQuiverRep.gaugeDimVec_eq_natCast_dimVector F] at h
    exact h
  have hin : framingPairing Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ i : Q, W (Symmetrify.of.obj i) →ₗ[K]
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap K K, Nat.cast_mul, mul_comm]
    rfl
  have hout : framingPairing Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ i : Q,
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i) →ₗ[K]
            W (Symmetrify.of.obj i)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap K K, Nat.cast_mul]
    rfl
  rw [doubledRepDim_eq_repSpaceDim_symmetrify_add, Module.finrank_prod, Module.finrank_prod,
    Nat.cast_add, Nat.cast_add, hrep, two_mul]
  linarith [hin, hout]

/-- Split-arrow form of `Quiver.doubledRepDim_dimVec_eq_finrank`: `Quiver.doubledRepDim` equals
the `Module.finrank` of the product of forward arrow maps $V_a \to V_b$, reverse arrow maps
$V_b \to V_a$, incoming framing maps $W_i \to V_i$, and outgoing co-framing maps $V_i \to W_i$. -/
theorem doubledRepDim_dimVec_eq_finrank_split.{w', t', m'} {K : Type w'} [Field K]
    (W : Symmetrify Q → Type m') [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
    (F : DoubledFramedQuiverRep.{w', u', v', t', m'} K Q W)
    [∀ i : Symmetrify Q,
      FiniteDimensional K (TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep i)] :
    doubledRepDim Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        ((∀ (a b : Q) (_ : a ⟶ b),
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj a) →ₗ[K]
              TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj b)) ×
         (∀ (a b : Q) (_ : a ⟶ b),
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj b) →ₗ[K]
              TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj a)) ×
         (∀ i : Q, W (Symmetrify.of.obj i) →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i)) ×
         (∀ i : Q,
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i) →ₗ[K]
              W (Symmetrify.of.obj i))) : ℤ) := by
  classical
  have hfwd : repSpaceDim Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ (a b : Q) (_ : a ⟶ b),
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj a) →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj b)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, repSpaceDim_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Module.finrank_pi_fintype K, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Module.finrank_pi_fintype K, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_linearMap K K, Nat.cast_mul, Nat.cast_mul]
    rfl
  have hrev : repSpaceDim Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ (a b : Q) (_ : a ⟶ b),
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj b) →ₗ[K]
            TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj a)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, repSpaceDim_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Module.finrank_pi_fintype K, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Module.finrank_pi_fintype K, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_linearMap K K, Nat.cast_mul, Nat.cast_mul]
    simp only [FramedQuiverRep.gaugeDimVec_apply]
    ring
  have hin : framingPairing Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ i : Q, W (Symmetrify.of.obj i) →ₗ[K]
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap K K, Nat.cast_mul, mul_comm]
    rfl
  have hout : framingPairing Q (fun i : Q ↦ F.gaugeDimVec (Symmetrify.of.obj i))
        (fun i : Q ↦ F.framingDimVec (Symmetrify.of.obj i)) =
      (Module.finrank K
        (∀ i : Q,
          TauCeti.QuiverRep.vertexSpace K (Symmetrify Q) F.rep (Symmetrify.of.obj i) →ₗ[K]
            W (Symmetrify.of.obj i)) : ℤ) := by
    rw [Module.finrank_pi_fintype K, Nat.cast_sum, framingPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap K K, Nat.cast_mul]
    rfl
  rw [doubledRepDim_apply, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith [hfwd, hrev, hin, hout]

end DoubledQuiverBridges

section KroneckerEvaluation

open TauCeti.Quiver

/-- On the two-arrow Kronecker quiver `TauCeti.Quiver.Kronecker Bool` at gauge dimension vector
$v = (1, 1)$, the Tits quadratic form vanishes: $q_Q(1) = 0$. -/
theorem kroneckerBool_titsForm_one :
    TauCeti.titsForm (Kronecker Bool) 1 = 0 := by
  rw [Kronecker.titsForm_one]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the framing pairing
evaluates to $v \cdot w = 4$. -/
theorem kroneckerBool_framingPairing_one_two :
    framingPairing (Kronecker Bool) 1 2 = 4 := by
  rw [framingPairing_apply, Kronecker.sum_univ]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the Nakajima weight
defect evaluates to $\mathrm{def}_Q(1, 2) = 4$. -/
theorem kroneckerBool_nakajimaDefect_one_two :
    nakajimaDefect (Kronecker Bool) 1 2 = 4 := by
  rw [nakajimaDefect_apply, kroneckerBool_framingPairing_one_two, kroneckerBool_titsForm_one]
  norm_num

/-- On `TauCeti.Quiver.Kronecker Bool` with $v = (1, 1)$ and $w = (2, 2)$, the expected complex
dimension of the Nakajima quiver variety evaluates to $2\,\mathrm{def}_Q(1, 2) = 8$. -/
theorem kroneckerBool_nakajimaExpectedDim_one_two :
    nakajimaExpectedDim (Kronecker Bool) 1 2 = 8 := by
  rw [nakajimaExpectedDim_apply, kroneckerBool_nakajimaDefect_one_two]
  norm_num

/-- Negative-dimension witness: on `TauCeti.Quiver.Kronecker Bool` with gauge vector
$e_{\mathrm{src}}$ and zero framing $w = 0$, the Nakajima weight defect is $-1$ and the expected
complex dimension is $-2$. -/
theorem kroneckerBool_nakajimaExpectedDim_single_zero :
    nakajimaExpectedDim (Kronecker Bool) (Pi.single Kronecker.src 1) 0 = -2 := by
  rw [nakajimaExpectedDim_apply, nakajimaDefect_apply, framingPairing_apply, TauCeti.titsForm_def,
    Kronecker.eulerForm_apply]
  simp [Kronecker.src_ne_tgt.symm]

/-- Non-degeneracy witness: over any nontrivial ring $k$ and nonempty quiver $Q$, there exist
distinct framed quiver representations `F₁ ≠ F₀` of `Q` with vertex framing spaces `W _ := k`,
where `F₁` has non-zero incoming and outgoing framing maps. -/
theorem exists_framedQuiverRep_ne {k : Type w} {Q : Type u} [Ring k] [Nontrivial k]
    [Quiver.{v} Q] [Nonempty Q] :
    ∃ F₀ F₁ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k),
      F₁ ≠ F₀ ∧ ∃ i : Q, F₁.inMap i ≠ 0 ∧ F₁.outMap i ≠ 0 := by
  let R : TauCeti.QuiverRep.{w, u, v, w} k Q := (Functor.const (Paths Q)).obj (ModuleCat.of k k)
  let F₀ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k) := ⟨R, fun _ ↦ 0, fun _ ↦ 0⟩
  let F₁ : FramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k) :=
    ⟨R, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hid_ne : (LinearMap.id : k →ₗ[k] k) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : k) ≠ 0) (by simpa using LinearMap.congr_fun h (1 : k))
  refine ⟨F₀, F₁, fun h ↦ ?_, q, hid_ne, hid_ne⟩
  exact hid_ne (congrFun (eq_of_heq (by rw [h] : HEq F₁.inMap F₀.inMap)) q)

/-- Non-degeneracy witness for `Quiver.DoubledFramedQuiverRep`: over any nontrivial ring $k$ and
any quiver $Q$ carrying an arrow `e : a ⟶ b`, there exist distinct doubled framed quiver
representations `F₀ ≠ F₁` sharing the same forward arrow maps and framing maps yet separated by
their reverse arrow maps (`reverseArrowMap F₀ e = 0`, `reverseArrowMap F₁ e ≠ 0`), with all four
cotangent-space components (forward arrow, reverse arrow, incoming framing, outgoing co-framing)
simultaneously non-zero on `F₁`. -/
theorem exists_doubledFramedQuiverRep_ne {k : Type w} {Q : Type u} [Ring k] [Nontrivial k]
    [Quiver.{v + 1} Q] {a b : Q} (e : a ⟶ b) :
    ∃ F₀ F₁ : DoubledFramedQuiverRep.{w, u, v, w, w} k Q (fun _ ↦ k),
      F₁ ≠ F₀ ∧
        DoubledFramedQuiverRep.arrowMap F₁ e ≠ 0 ∧
        DoubledFramedQuiverRep.reverseArrowMap F₁ e ≠ 0 ∧
        DoubledFramedQuiverRep.reverseArrowMap F₀ e = 0 ∧
        F₁.inMap (Symmetrify.of.obj a) ≠ 0 ∧
        F₁.outMap (Symmetrify.of.obj a) ≠ 0 := by
  let Wk : Symmetrify Q → Type w := fun _ ↦ k
  let Vk : Q → Type w := fun _ ↦ k
  let idMap : k →ₗ[k] k := LinearMap.id
  let F₀ : DoubledFramedQuiverRep.{w, u, v, w, w} k Q Wk :=
    DoubledFramedQuiverRep.ofData (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ 0) (fun _ ↦ idMap) (fun _ ↦ idMap)
  let F₁ : DoubledFramedQuiverRep.{w, u, v, w, w} k Q Wk :=
    DoubledFramedQuiverRep.ofData (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap)
  let e₀ := DoubledFramedQuiverRep.ofDataVertexEquiv (Q := Q) (W := Wk) Vk
    (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ 0) (fun _ ↦ idMap) (fun _ ↦ idMap)
  let e₁ := DoubledFramedQuiverRep.ofDataVertexEquiv (Q := Q) (W := Wk) Vk
    (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap)
  have hrev0 : DoubledFramedQuiverRep.reverseArrowMap F₀ e = 0 := by
    refine LinearMap.ext fun y ↦ (e₀ a).injective ?_
    rw [LinearMap.zero_apply, map_zero]
    exact DoubledFramedQuiverRep.ofData_reverseArrowMap (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ 0) (fun _ ↦ idMap) (fun _ ↦ idMap) e y
  have hrev1 : DoubledFramedQuiverRep.reverseArrowMap F₁ e ≠ 0 := by
    intro h0
    have hval := DoubledFramedQuiverRep.ofData_reverseArrowMap (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap) e ((e₁ b).symm 1)
    rw [h0, LinearMap.zero_apply, map_zero, LinearMap.id_apply,
      LinearEquiv.apply_symm_apply] at hval
    exact one_ne_zero hval.symm
  have hfwd1 : DoubledFramedQuiverRep.arrowMap F₁ e ≠ 0 := by
    intro h0
    have hval := DoubledFramedQuiverRep.ofData_arrowMap (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap) e ((e₁ a).symm 1)
    rw [h0, LinearMap.zero_apply, map_zero, LinearMap.id_apply,
      LinearEquiv.apply_symm_apply] at hval
    exact one_ne_zero hval.symm
  have hin1 : F₁.inMap (Symmetrify.of.obj a) ≠ 0 := by
    intro h0
    have hval := DoubledFramedQuiverRep.ofData_inMap (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap) a 1
    rw [h0, LinearMap.zero_apply, map_zero, LinearMap.id_apply] at hval
    exact one_ne_zero hval.symm
  have hout1 : F₁.outMap (Symmetrify.of.obj a) ≠ 0 := by
    intro h0
    have hval := DoubledFramedQuiverRep.ofData_outMap (W := Wk) Vk
      (fun _ _ _ ↦ idMap) (fun _ _ _ ↦ idMap) (fun _ ↦ idMap) (fun _ ↦ idMap) a ((e₁ a).symm 1)
    rw [h0, LinearMap.zero_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hval
    exact one_ne_zero hval.symm
  refine ⟨F₀, F₁, fun h ↦ ?_, hfwd1, hrev1, hrev0, hin1, hout1⟩
  exact (show ∀ G : DoubledFramedQuiverRep.{w, u, v, w, w} k Q Wk,
      F₁ = G → DoubledFramedQuiverRep.reverseArrowMap G e = 0 → False from by
    rintro _ rfl; exact hrev1) F₀ h hrev0

end KroneckerEvaluation

end Quiver

end FramedQuiverRepresentations
