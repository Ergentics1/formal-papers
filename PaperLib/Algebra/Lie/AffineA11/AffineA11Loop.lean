module

public import PaperLib.Algebra.Lie.AffineA11.AffineA11Algebra
public import PaperLib.Algebra.LieSuperalgebra.IrreducibleQuotient
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerchModular

import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FinCases

/-!
# Affine Lie Superalgebra $\widehat{A}(1,1)$: Loop Realization, Modules, and Denominators

Constructs the concrete affine Lie superalgebra
$\widehat{A}(1,1) = \mathfrak{psl}(2\mid 2)[t, t^{-1}] \oplus \mathbb{C}K \oplus \mathbb{C}d$
over $\mathbb{C}$ (`AffineA11Alg`), proves its `ZMod 2`-graded Lie superalgebra structure using the
invariant supersymmetric supertrace form on $\mathfrak{psl}(2\mid 2)$, establishes its canonical
`SuperTriangularDecomposition` (`a11Triangular`) with $4$-dimensional Cartan subalgebra identified
with `Cartan` via `affCartanEquiv`, parameterizes irreducible highest-weight modules `A11Irred`,
and defines `(±)` untwisted and $w_0$-twisted characters (`a11Char`, `a11CharTw`), Weyl--Kac
denominators (`a11Denom`, `a11DenomTw`), and the open Weyl--Kac convergence chamber
`InWeylKacCone`.

## Main declarations

- `PaperLib.Algebra.Lie.AffineA11.AffineA11Alg`, `PaperLib.Algebra.Lie.AffineA11.loopGen`,
  `PaperLib.Algebra.Lie.AffineA11.centralK`, `PaperLib.Algebra.Lie.AffineA11.derivD`,
  `PaperLib.Algebra.Lie.AffineA11.affCartanMap`,
  `PaperLib.Algebra.Lie.AffineA11.affineA11Grading`,
  `PaperLib.Algebra.Lie.AffineA11.instLieSuperalgebraAffineA11Alg`:
  concrete affine Lie superalgebra.
- `PaperLib.Algebra.Lie.AffineA11.a11H`, `PaperLib.Algebra.Lie.AffineA11.a11NNeg`,
  `PaperLib.Algebra.Lie.AffineA11.a11NPos`, `PaperLib.Algebra.Lie.AffineA11.a11GradingCartan`,
  `PaperLib.Algebra.Lie.AffineA11.a11Triangular`, `PaperLib.Algebra.Lie.AffineA11.affCartanEquiv`:
  triangular decomposition and Cartan isomorphism.
- `PaperLib.Algebra.Lie.AffineA11.a11Weight`, `PaperLib.Algebra.Lie.AffineA11.A11Irred`,
  `PaperLib.Algebra.Lie.AffineA11.a11IrredGrading`,
  `PaperLib.Algebra.Lie.AffineA11.nonempty_a11Irred_equiv_iff`,
  `PaperLib.Algebra.Lie.AffineA11.a11IrredParityShiftEquiv`:
  highest-weight modules and classification.
- `PaperLib.Algebra.Lie.AffineA11.a11WeightVal`, `PaperLib.Algebra.Lie.AffineA11.a11Char`,
  `PaperLib.Algebra.Lie.AffineA11.a11CharTw`, `PaperLib.Algebra.Lie.AffineA11.a11Char_irred_zero`,
  `PaperLib.Algebra.Lie.AffineA11.a11Denom`, `PaperLib.Algebra.Lie.AffineA11.a11DenomTw`,
  `PaperLib.Algebra.Lie.AffineA11.InWeylKacCone`,
  `PaperLib.Algebra.Lie.AffineA11.InTwistedWeylKacCone`:
  characters, denominators, and convergence cones.
-/

public section

noncomputable section

namespace PaperLib.Algebra.Lie.AffineA11

open Superalgebra LieSuperalgebra Complex ModularForm
open scoped DirectSum Real ModularForm

/-! ### 1. Carrier, Grading, and Bracket of $\widehat{A}(1,1)$ -/

/-- Concrete carrier of $\widehat{A}(1,1) = \mathfrak{psl}(2\mid 2)[t, t^{-1}] \oplus \mathbb{C}K
\oplus \mathbb{C}d$. -/
@[ext]
structure AffineA11Alg where
  /-- Laurent polynomial loop component in $\mathfrak{psl}(2\mid 2)[t, t^{-1}]$. -/
  loop : ℤ →₀ psl22
  /-- Coefficient of the canonical central element $K$ (corresponding to $\delta$). -/
  cK : ℂ
  /-- Coefficient of the scaling derivation $d$ (corresponding to $\Lambda_0$). -/
  cd : ℂ

instance : Zero AffineA11Alg := ⟨⟨0, 0, 0⟩⟩

instance : Add AffineA11Alg := ⟨fun x y ↦ ⟨x.loop + y.loop, x.cK + y.cK, x.cd + y.cd⟩⟩

instance : Neg AffineA11Alg := ⟨fun x ↦ ⟨-x.loop, -x.cK, -x.cd⟩⟩

instance : Sub AffineA11Alg := ⟨fun x y ↦ ⟨x.loop - y.loop, x.cK - y.cK, x.cd - y.cd⟩⟩

instance : SMul ℕ AffineA11Alg := ⟨fun n x ↦ ⟨n • x.loop, n • x.cK, n • x.cd⟩⟩

instance : SMul ℤ AffineA11Alg := ⟨fun n x ↦ ⟨n • x.loop, n • x.cK, n • x.cd⟩⟩

instance : SMul ℂ AffineA11Alg := ⟨fun c x ↦ ⟨c • x.loop, c * x.cK, c * x.cd⟩⟩

instance : Inhabited AffineA11Alg := ⟨0⟩

instance : AddCommGroup AffineA11Alg where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n x :=
    AffineA11Alg.ext (SubNegMonoid.zsmul_succ' n x.loop)
      (SubNegMonoid.zsmul_succ' n x.cK) (SubNegMonoid.zsmul_succ' n x.cd)
  zsmul_neg' n x :=
    AffineA11Alg.ext (SubNegMonoid.zsmul_neg' n x.loop)
      (SubNegMonoid.zsmul_neg' n x.cK) (SubNegMonoid.zsmul_neg' n x.cd)
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℂ AffineA11Alg where
  one_smul x := AffineA11Alg.ext (one_smul _ x.loop) (one_mul x.cK) (one_mul x.cd)
  mul_smul c d x :=
    AffineA11Alg.ext (mul_smul c d x.loop) (mul_assoc c d x.cK) (mul_assoc c d x.cd)
  smul_zero c := AffineA11Alg.ext (smul_zero c) (mul_zero c) (mul_zero c)
  smul_add c x y :=
    AffineA11Alg.ext (smul_add c x.loop y.loop) (mul_add c x.cK y.cK) (mul_add c x.cd y.cd)
  add_smul c d x :=
    AffineA11Alg.ext (add_smul c d x.loop) (add_mul c d x.cK) (add_mul c d x.cd)
  zero_smul x := AffineA11Alg.ext (zero_smul _ x.loop) (zero_mul x.cK) (zero_mul x.cd)

@[simp, grind =] theorem zero_loop : (0 : AffineA11Alg).loop = 0 := (rfl)

@[simp, grind =] theorem zero_cK : (0 : AffineA11Alg).cK = 0 := (rfl)

@[simp, grind =] theorem zero_cd : (0 : AffineA11Alg).cd = 0 := (rfl)

@[simp, grind =] theorem add_loop (x y : AffineA11Alg) : (x + y).loop = x.loop + y.loop := (rfl)

@[simp, grind =] theorem add_cK (x y : AffineA11Alg) : (x + y).cK = x.cK + y.cK := (rfl)

@[simp, grind =] theorem add_cd (x y : AffineA11Alg) : (x + y).cd = x.cd + y.cd := (rfl)

@[simp, grind =] theorem neg_loop (x : AffineA11Alg) : (-x).loop = -x.loop := (rfl)

@[simp, grind =] theorem neg_cK (x : AffineA11Alg) : (-x).cK = -x.cK := (rfl)

@[simp, grind =] theorem neg_cd (x : AffineA11Alg) : (-x).cd = -x.cd := (rfl)

@[simp, grind =] theorem sub_loop (x y : AffineA11Alg) : (x - y).loop = x.loop - y.loop := (rfl)

@[simp, grind =] theorem sub_cK (x y : AffineA11Alg) : (x - y).cK = x.cK - y.cK := (rfl)

@[simp, grind =] theorem sub_cd (x y : AffineA11Alg) : (x - y).cd = x.cd - y.cd := (rfl)

@[simp, grind =] theorem smul_loop (c : ℂ) (x : AffineA11Alg) : (c • x).loop = c • x.loop := (rfl)

@[simp, grind =] theorem smul_cK (c : ℂ) (x : AffineA11Alg) : (c • x).cK = c * x.cK := (rfl)

@[simp, grind =] theorem smul_cd (c : ℂ) (x : AffineA11Alg) : (c • x).cd = c * x.cd := (rfl)

/-- Loop generator $x \otimes t^n \in \widehat{A}(1,1)$ as a `ℂ`-linear map in `x`. -/
def loopGen (n : ℤ) : psl22 →ₗ[ℂ] AffineA11Alg where
  toFun x := ⟨Finsupp.single n x, 0, 0⟩
  map_add' x y := AffineA11Alg.ext (Finsupp.single_add n x y) (zero_add 0).symm (zero_add 0).symm
  map_smul' c x := AffineA11Alg.ext (Finsupp.smul_single c n x).symm (mul_zero c).symm
    (mul_zero c).symm

theorem loopGen_apply (n : ℤ) (x : psl22) : loopGen n x = ⟨Finsupp.single n x, 0, 0⟩ := (rfl)

/-- Canonical central element $K \in \widehat{A}(1,1)$. -/
def centralK : AffineA11Alg := ⟨0, 1, 0⟩

/-- Scaling derivation $d \in \widehat{A}(1,1)$. -/
def derivD : AffineA11Alg := ⟨0, 0, 1⟩

/-- Canonical embedding `Cartan →ₗ[ℂ] AffineA11Alg` sending
`u ↦ psl22CartanMap(u) ⊗ t^0 + u.delta • K + u.lam0 • d`. -/
def affCartanMap : Cartan →ₗ[ℂ] AffineA11Alg where
  toFun u := ⟨Finsupp.single 0 (psl22CartanMap u), u.delta, u.lam0⟩
  map_add' u v := AffineA11Alg.ext (by rw [map_add, Finsupp.single_add]; rfl) rfl rfl
  map_smul' c u := AffineA11Alg.ext
    (by dsimp only [RingHom.id_apply]; rw [smul_loop, map_smul, Finsupp.smul_single]) rfl rfl

theorem affCartanMap_apply (u : Cartan) :
    affCartanMap u = ⟨Finsupp.single 0 (psl22CartanMap u), u.delta, u.lam0⟩ := (rfl)

theorem affCartanMap_injective : Function.Injective affCartanMap := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [affCartanMap_apply] at hu
  have hl : psl22CartanMap u = 0 := by
    simpa using congrArg (fun x : AffineA11Alg ↦ x.loop 0) hu
  have hd : u.delta = 0 := congrArg AffineA11Alg.cK hu
  have h0 : u.lam0 = 0 := congrArg AffineA11Alg.cd hu
  obtain ⟨hth, ha2⟩ := (psl22CartanMap_eq_zero_iff u).mp hl
  ext <;> assumption

/-- `ZMod 2`-parity grading on `AffineA11Alg`: `K` and `d` are even (`0`), while `x ⊗ t^n`
inherits the parity of `x ∈ psl22`. -/
def affineA11Grading (i : ZMod 2) : Submodule ℂ AffineA11Alg where
  carrier := {X | (∀ n : ℤ, X.loop n ∈ psl22Grading i) ∧ (i ≠ 0 → X.cK = 0 ∧ X.cd = 0)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ ⟨rfl, rfl⟩⟩
  add_mem' hX hY := ⟨fun n ↦ by simp [add_mem (hX.1 n) (hY.1 n)],
    fun hi ↦ ⟨by simp [(hX.2 hi).1, (hY.2 hi).1], by simp [(hX.2 hi).2, (hY.2 hi).2]⟩⟩
  smul_mem' c _ hX := ⟨fun n ↦ by simp [Submodule.smul_mem _ c (hX.1 n)],
    fun hi ↦ ⟨by simp [(hX.2 hi).1], by simp [(hX.2 hi).2]⟩⟩

theorem mem_affineA11Grading_iff {i : ZMod 2} {X : AffineA11Alg} :
    X ∈ affineA11Grading i ↔
      (∀ n : ℤ, X.loop n ∈ psl22Grading i) ∧ (i ≠ 0 → X.cK = 0 ∧ X.cd = 0) := Iff.rfl

private def projLoop (i : ZMod 2) : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ (Finsupp.lsingle n).comp (proj psl22Grading i)

@[simp] private lemma projLoop_single (i : ZMod 2) (n : ℤ) (x : psl22) :
    projLoop i (Finsupp.single n x) = Finsupp.single n (proj psl22Grading i x) := by
  simp [projLoop]

private lemma projLoop_apply (i : ZMod 2) (f : ℤ →₀ psl22) (n : ℤ) :
    projLoop i f n = proj psl22Grading i (f n) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
  | single m x =>
    rw [projLoop_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

private lemma projLoop_eq_self {i : ZMod 2} {f : ℤ →₀ psl22}
    (hf : ∀ n : ℤ, f n ∈ psl22Grading i) : projLoop i f = f := by
  ext n; rw [projLoop_apply, proj_of_mem_same _ (hf n)]

private lemma projLoop_zero_add_one (f : ℤ →₀ psl22) : projLoop 0 f + projLoop 1 f = f := by
  ext n; simp [projLoop_apply, proj_zero_add_proj_one]

private def projA11 (i : ZMod 2) : AffineA11Alg →ₗ[ℂ] AffineA11Alg where
  toFun X := if i = 0 then ⟨projLoop 0 X.loop, X.cK, X.cd⟩ else ⟨projLoop 1 X.loop, 0, 0⟩
  map_add' X Y := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> refine AffineA11Alg.ext ?_ ?_ ?_ <;> simp
  map_smul' c X := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> refine AffineA11Alg.ext ?_ ?_ ?_ <;> simp

private lemma projA11_mem (i : ZMod 2) (X : AffineA11Alg) : projA11 i X ∈ affineA11Grading i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact ⟨fun n ↦ by simp [projA11, projLoop_apply, proj_mem], fun h ↦ absurd rfl h⟩
  · exact ⟨fun n ↦ by simp [projA11, projLoop_apply, proj_mem], fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Direct-sum `ZMod 2`-decomposition witness for `affineA11Grading` on `AffineA11Alg`. -/
@[instance_reducible]
def mkDecompositionAffineA11Grading : DirectSum.Decomposition affineA11Grading :=
  let mkP (i : ZMod 2) : AffineA11Alg →ₗ[ℂ] ↥(affineA11Grading i) :=
    (projA11 i).codRestrict (affineA11Grading i) (projA11_mem i)
  DirectSum.Decomposition.ofLinearMap affineA11Grading
    ((DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(affineA11Grading i)) 0).comp (mkP 0) +
      (DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(affineA11Grading i)) 1).comp (mkP 1))
    (LinearMap.ext fun X ↦ by
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      exact AffineA11Alg.ext (projLoop_zero_add_one X.loop) (by simp [projA11]) (by simp [projA11]))
    (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun Y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : mkP 0 (Y : AffineA11Alg) = Y := Subtype.ext <| AffineA11Alg.ext
          (projLoop_eq_self Y.2.1) (by simp [mkP, projA11]) (by simp [mkP, projA11])
        have h1 : mkP 1 (Y : AffineA11Alg) = 0 := Subtype.ext <| AffineA11Alg.ext
          (by ext n; simp [mkP, projA11, projLoop_apply,
                proj_of_mem_ne _ (Y.2.1 n) (by decide : (0 : ZMod 2) ≠ 1)])
          (by simp [mkP, projA11]) (by simp [mkP, projA11])
        rw [h0, h1, map_zero, add_zero]
      · obtain ⟨hcK, hcd⟩ := Y.2.2 (by decide)
        have h0 : mkP 0 (Y : AffineA11Alg) = 0 := Subtype.ext <| AffineA11Alg.ext
          (by ext n; simp [mkP, projA11, projLoop_apply,
                proj_of_mem_ne _ (Y.2.1 n) (by decide : (1 : ZMod 2) ≠ 0)])
          (by simp [mkP, projA11, hcK]) (by simp [mkP, projA11, hcd])
        have h1 : mkP 1 (Y : AffineA11Alg) = Y := Subtype.ext <| AffineA11Alg.ext
          (projLoop_eq_self Y.2.1) (by simp [mkP, projA11, hcK]) (by simp [mkP, projA11, hcd])
        rw [h0, h1, map_zero, zero_add])

instance instDecompositionAffineA11Grading : DirectSum.Decomposition affineA11Grading :=
  mkDecompositionAffineA11Grading

private lemma proj_affineA11Grading_eq (i : ZMod 2) (X : AffineA11Alg) :
    proj affineA11Grading i X = projA11 i X := by
  have hsum : projA11 0 X + projA11 1 X = X :=
    AffineA11Alg.ext (projLoop_zero_add_one X.loop) (by simp [projA11]) (by simp [projA11])
  conv_lhs => rw [← hsum]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ (projA11_mem 0 X),
      proj_of_mem_ne _ (projA11_mem 1 X) (by decide : (1 : ZMod 2) ≠ 0), add_zero]
  · rw [map_add, proj_of_mem_ne _ (projA11_mem 0 X) (by decide : (0 : ZMod 2) ≠ 1),
      proj_of_mem_same _ (projA11_mem 1 X), zero_add]

private def loopBrkInner (m : ℤ) (x : psl22) : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ (Finsupp.lsingle (m + n)).comp (bracket psl22Grading x)

private def loopBrkMid (m : ℤ) : psl22 →ₗ[ℂ] (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) where
  toFun := loopBrkInner m
  map_add' x₁ x₂ := Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun y ↦ by simp [loopBrkInner]
  map_smul' c x := Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun y ↦ by simp [loopBrkInner]

/-- Pointwise loop bracket `[f, g]` on `ℤ →₀ psl22`. -/
def loopBrk : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ loopBrkMid

@[simp] theorem loopBrk_single (m n : ℤ) (x y : psl22) :
    loopBrk (Finsupp.single m x) (Finsupp.single n y) =
      Finsupp.single (m + n) (bracket psl22Grading x y) := by
  simp [loopBrk, loopBrkMid, loopBrkInner]

private def cocycleInner (m : ℤ) (x : psl22) : (ℤ →₀ psl22) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun n : ℤ ↦ if m + n = 0 then (m : ℂ) • psl22BilinForm x else 0

private lemma cocycleInner_single (m n : ℤ) (x y : psl22) :
    cocycleInner m x (Finsupp.single n y) =
      if m + n = 0 then (m : ℂ) * psl22BilinForm x y else 0 := by
  simp only [cocycleInner, Finsupp.lsum_single]
  split_ifs <;> simp

private def cocycleMid (m : ℤ) : psl22 →ₗ[ℂ] (ℤ →₀ psl22) →ₗ[ℂ] ℂ where
  toFun := cocycleInner m
  map_add' x₁ x₂ := Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
      cocycleInner_single]
    split_ifs <;> simp [mul_add]
  map_smul' c x := Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
      RingHom.id_apply, cocycleInner_single, smul_eq_mul]
    split_ifs
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    · simp

/-- Standard affine $2$-cocycle $\sum_{m+n=0} m (f_m \mid g_n)$ on `ℤ →₀ psl22`. -/
def loopCocycle : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ cocycleMid

@[simp] theorem loopCocycle_single (m n : ℤ) (x y : psl22) :
    loopCocycle (Finsupp.single m x) (Finsupp.single n y) =
      if m + n = 0 then (m : ℂ) * psl22BilinForm x y else 0 := by
  simp [loopCocycle, cocycleMid, cocycleInner_single]

/-- Scaling derivation $t \frac{d}{dt}$ (`n ↦ n • f n`) on `ℤ →₀ psl22`. -/
def loopDeriv : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ (n : ℂ) • Finsupp.lsingle n

@[simp] theorem loopDeriv_single (n : ℤ) (x : psl22) :
    loopDeriv (Finsupp.single n x) = (n : ℂ) • Finsupp.single n x := by
  simp [loopDeriv]

private lemma loopDeriv_apply (f : ℤ →₀ psl22) (n : ℤ) : loopDeriv f n = (n : ℂ) • f n := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single m x =>
    rw [loopDeriv_single, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp only [smul_zero]

private lemma loopDeriv_loopBrk (f g : ℤ →₀ psl22) :
    loopDeriv (loopBrk f g) = loopBrk (loopDeriv f) g + loopBrk f (loopDeriv g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      abel
    | single n y =>
      simp only [loopBrk_single, loopDeriv_single, map_smul, LinearMap.smul_apply, ← add_smul]
      congr 1; push_cast; ring

private lemma loopCocycle_loopDeriv_add (f g : ℤ →₀ psl22) :
    loopCocycle (loopDeriv f) g + loopCocycle f (loopDeriv g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination h₁ + h₂
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      have hm1 : loopCocycle (loopDeriv (Finsupp.single m x)) (g₁ + g₂) =
          loopCocycle (loopDeriv (Finsupp.single m x)) g₁ +
            loopCocycle (loopDeriv (Finsupp.single m x)) g₂ := map_add _ g₁ g₂
      have hm2 : loopCocycle (Finsupp.single m x) (loopDeriv (g₁ + g₂)) =
          loopCocycle (Finsupp.single m x) (loopDeriv g₁) +
            loopCocycle (Finsupp.single m x) (loopDeriv g₂) := by rw [map_add, map_add]
      rw [hm1, hm2]
      linear_combination h₁ + h₂
    | single n y =>
      simp only [loopDeriv_single, map_smul, LinearMap.smul_apply, loopCocycle_single, smul_eq_mul]
      split_ifs with hmn
      · have hn : (n : ℂ) = -(m : ℂ) := by
          have : n = -m := by omega
          rw [this, Int.cast_neg]
        rw [hn]; ring
      · simp

/-- Affine Lie superbracket on `AffineA11Alg`:
`[(f, cK₁, cd₁), (g, cK₂, cd₂)] = ([f, g] + cd₁ d(g) - cd₂ d(f), cocycle(f, g), 0)`. -/
def affineA11Bracket : AffineA11Alg →ₗ[ℂ] AffineA11Alg →ₗ[ℂ] AffineA11Alg where
  toFun X :=
    { toFun := fun Y ↦
        ⟨loopBrk X.loop Y.loop + X.cd • loopDeriv Y.loop - Y.cd • loopDeriv X.loop,
          loopCocycle X.loop Y.loop, 0⟩
      map_add' := fun Y₁ Y₂ ↦ by
        refine AffineA11Alg.ext ?_ (by simp) (by simp)
        simp only [add_loop, add_cd, map_add, smul_add, add_smul]
        abel
      map_smul' := fun c Y ↦ by
        refine AffineA11Alg.ext ?_ (by simp) (by simp)
        simp only [smul_loop, smul_cd, RingHom.id_apply, map_smul, smul_sub, smul_add,
          mul_smul, smul_comm X.cd c] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    refine AffineA11Alg.ext ?_ (by simp) (by simp)
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_loop, add_cd,
      map_add, smul_add, add_smul]
    abel
  map_smul' c X := LinearMap.ext fun Y ↦ by
    refine AffineA11Alg.ext ?_ (by simp) (by simp)
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_loop, smul_cd,
      RingHom.id_apply, map_smul, smul_sub, smul_add, mul_smul, smul_comm Y.cd c]

private lemma units_smul_eq_int_smul_alg {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : ℤˣ) (x : M) : u • x = (u : ℂ) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma loopBrk_projLoop_mem (i j : ZMod 2) (f g : ℤ →₀ psl22) (k : ℤ) :
    loopBrk (projLoop i f) (projLoop j g) k ∈ psl22Grading (i + j) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply]
    exact add_mem h₁ h₂
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply]; exact add_mem h₁ h₂
    | single n y =>
      rw [projLoop_single, projLoop_single, loopBrk_single, Finsupp.single_apply]
      split_ifs
      · exact bracket_mem_grading (proj_mem psl22Grading i x) (proj_mem psl22Grading j y)
      · exact zero_mem _

private lemma loopCocycle_projLoop_eq_zero_of_ne {i j : ZMod 2} (hne : i ≠ j)
    (f g : ℤ →₀ psl22) : loopCocycle (projLoop i f) (projLoop j g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single n y =>
      rw [projLoop_single, projLoop_single, loopCocycle_single,
        psl22BilinForm_eq_zero_of_ne hne (proj_mem _ i x) (proj_mem _ j y)]
      simp

private lemma loopBrk_projLoop_skew (i j : ZMod 2) (f g : ℤ →₀ psl22) :
    loopBrk (projLoop i f) (projLoop j g) =
      -(koszulSign i j • loopBrk (projLoop j g) (projLoop i f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
      abel
    | single n y =>
      rw [projLoop_single, projLoop_single, loopBrk_single, loopBrk_single, add_comm n m,
        bracket_skew (proj_mem psl22Grading i x) (proj_mem psl22Grading j y),
        Finsupp.single_neg, units_smul_eq_int_smul_alg, units_smul_eq_int_smul_alg,
        Finsupp.smul_single]

private lemma loopCocycle_projLoop_skew (i j : ZMod 2) (f g : ℤ →₀ psl22) :
    loopCocycle (projLoop i f) (projLoop j g) =
      -(koszulSign i j • loopCocycle (projLoop j g) (projLoop i f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
      abel
    | single n y =>
      rw [projLoop_single, projLoop_single, loopCocycle_single, loopCocycle_single, add_comm n m,
        units_smul_eq_int_smul_alg, smul_eq_mul]
      split_ifs with hmn
      · have hn : (n : ℂ) = -(m : ℂ) := by
          have : n = -m := by omega
          rw [this, Int.cast_neg]
        rw [hn, psl22BilinForm_supersymm (proj_mem _ i x) (proj_mem _ j y),
          units_smul_eq_int_smul_alg, smul_eq_mul]
        ring
      · simp

private lemma loopBrk_projLoop_jacobi (i j : ZMod 2) (f g h : ℤ →₀ psl22) :
    loopBrk (projLoop i f) (loopBrk (projLoop j g) h) =
      loopBrk (loopBrk (projLoop i f) (projLoop j g)) h +
        koszulSign i j • loopBrk (projLoop j g) (loopBrk (projLoop i f) h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
      abel
    | single n y =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add h₁ h₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂, smul_add]
        abel
      | single k z =>
        simp only [projLoop_single, loopBrk_single]
        rw [bracket_jacobi z (proj_mem psl22Grading i x) (proj_mem psl22Grading j y),
          Finsupp.single_add, units_smul_eq_int_smul_alg, units_smul_eq_int_smul_alg,
          Finsupp.smul_single]
        have hadd1 : m + (n + k) = m + n + k := by omega
        have hadd2 : n + (m + k) = m + n + k := by omega
        rw [hadd1, hadd2]

private lemma psl22BilinForm_jacobi_cocycle {i j : ZMod 2} {x y : psl22} (z : psl22)
    (hx : x ∈ psl22Grading i) (hy : y ∈ psl22Grading j) (m n : ℤ) :
    (m : ℂ) * psl22BilinForm x (bracket psl22Grading y z) =
      ((m : ℂ) + (n : ℂ)) * psl22BilinForm (bracket psl22Grading x y) z +
        (koszulSign i j : ℂ) * ((n : ℂ) * psl22BilinForm y (bracket psl22Grading x z)) := by
  have hz_decomp := proj_zero_add_proj_one psl22Grading z
  suffices hhom : ∀ {l : ZMod 2} {w : psl22}, w ∈ psl22Grading l →
      (m : ℂ) * psl22BilinForm x (bracket psl22Grading y w) =
        ((m : ℂ) + (n : ℂ)) * psl22BilinForm (bracket psl22Grading x y) w +
          (koszulSign i j : ℂ) * ((n : ℂ) * psl22BilinForm y (bracket psl22Grading x w)) by
    conv_lhs => rw [← hz_decomp, map_add, map_add, mul_add]
    conv_rhs =>
      rw [← hz_decomp, map_add, map_add, map_add, mul_add, mul_add, mul_add, add_add_add_comm]
    rw [hhom (proj_mem psl22Grading 0 z), hhom (proj_mem psl22Grading 1 z)]
  intro l w hw
  rw [psl22BilinForm_invariant w hx hy]
  by_cases hsum : i + j + l = 0
  · have hrel : psl22BilinForm y (bracket psl22Grading x w) =
        -(koszulSign i j : ℂ) * psl22BilinForm x (bracket psl22Grading y w) := by
      rw [psl22BilinForm_supersymm hy (bracket_mem_grading hx hw),
        units_smul_eq_int_smul_alg, smul_eq_mul, psl22BilinForm_invariant y hx hw,
        bracket_skew hw hy, map_neg, units_smul_eq_int_smul_alg, map_smul, smul_eq_mul]
      have hsignZ : (koszulSign j (i + l) : ℤ) * -(koszulSign l j : ℤ) = -(koszulSign i j : ℤ) := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one l with rfl | rfl <;> revert hsum <;> decide
      have hsignC : (koszulSign j (i + l) : ℂ) * -(koszulSign l j : ℂ) = -(koszulSign i j : ℂ) := by
        exact_mod_cast hsignZ
      linear_combination psl22BilinForm x (bracket psl22Grading y w) * hsignC
    have hsq : (koszulSign i j : ℂ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (koszulSign i j) with h1 | h1 <;> simp [h1]
    rw [hrel]
    linear_combination ((n : ℂ) * psl22BilinForm x (bracket psl22Grading y w)) * hsq
  · have hne1 : i ≠ j + l := fun h ↦ hsum <| by
      rw [h]; rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one l with rfl | rfl <;> decide
    have hne2 : j ≠ i + l := fun h ↦ hsum <| by
      subst h; rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one l with rfl | rfl <;> decide
    rw [psl22BilinForm_eq_zero_of_ne hne1 hx (bracket_mem_grading hy hw),
      psl22BilinForm_eq_zero_of_ne hne2 hy (bracket_mem_grading hx hw)]
    simp

private lemma loopCocycle_projLoop_jacobi (i j : ZMod 2) (f g h : ℤ →₀ psl22) :
    loopCocycle (projLoop i f) (loopBrk (projLoop j g) h) =
      loopCocycle (loopBrk (projLoop i f) (projLoop j g)) h +
        koszulSign i j • loopCocycle (projLoop j g) (loopBrk (projLoop i f) h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
      abel
    | single n y =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add h₁ h₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂, smul_add]
        abel
      | single k z =>
        simp only [projLoop_single, loopBrk_single, loopCocycle_single,
          units_smul_eq_int_smul_alg, smul_eq_mul]
        split_ifs with h1 h2 h3
        · push_cast
          exact psl22BilinForm_jacobi_cocycle z (proj_mem _ i x) (proj_mem _ j y) m n
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · rw [zero_add, mul_zero]

/-- Non-exposed builder for `LieSuperalgebra ℂ affineA11Grading`. -/
@[instance_reducible]
def mkLieSuperalgebraAffineA11Alg : LieSuperalgebra ℂ affineA11Grading where
  bracket := affineA11Bracket
  bracket_mem_grading {i j X Y} hX hY := by
    refine ⟨fun k ↦ ?_, fun hij ↦ ?_⟩
    · simp only [affineA11Bracket, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.add_apply,
        Finsupp.sub_apply, Finsupp.coe_smul, Pi.smul_apply, loopDeriv_apply]
      have hlp : loopBrk X.loop Y.loop k ∈ psl22Grading (i + j) := by
        rw [← projLoop_eq_self hX.1, ← projLoop_eq_self hY.1]
        exact loopBrk_projLoop_mem i j X.loop Y.loop k
      refine sub_mem (add_mem hlp ?_) ?_
      · by_cases hi : i = 0
        · subst hi; rw [zero_add]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hY.1 k))
        · rw [(hX.2 hi).2, zero_smul]; exact zero_mem _
      · by_cases hj : j = 0
        · subst hj; rw [add_zero]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hX.1 k))
        · rw [(hY.2 hj).2, zero_smul]; exact zero_mem _
    · refine ⟨?_, rfl⟩
      change loopCocycle X.loop Y.loop = 0
      have hne : i ≠ j := fun h ↦ hij <| by
        subst h; rcases eq_zero_or_eq_one i with rfl | rfl <;> decide
      rw [← projLoop_eq_self hX.1, ← projLoop_eq_self hY.1]
      exact loopCocycle_projLoop_eq_zero_of_ne hne X.loop Y.loop
  bracket_skew {i j X Y} hX hY := by
    have hks : X.cd = (koszulSign i j : ℂ) * X.cd ∧ Y.cd = (koszulSign i j : ℂ) * Y.cd := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · simp
      · simp
      · simp
      · simp [(hX.2 (by decide)).2, (hY.2 (by decide)).2]
    refine AffineA11Alg.ext ?_ ?_ (by simp [affineA11Bracket, units_smul_eq_int_smul_alg])
    · simp only [affineA11Bracket, LinearMap.coe_mk, AddHom.coe_mk, neg_loop,
        units_smul_eq_int_smul_alg, smul_loop]
      have hskew : loopBrk X.loop Y.loop = -(koszulSign i j • loopBrk Y.loop X.loop) := by
        conv_lhs => rw [← projLoop_eq_self hX.1, ← projLoop_eq_self hY.1]
        rw [loopBrk_projLoop_skew, projLoop_eq_self hY.1, projLoop_eq_self hX.1]
      rw [hskew, units_smul_eq_int_smul_alg, smul_sub, smul_add, smul_smul, smul_smul,
        ← hks.1, ← hks.2]
      abel
    · simp only [affineA11Bracket, LinearMap.coe_mk, AddHom.coe_mk, neg_cK]
      have hc : loopCocycle X.loop Y.loop = -(koszulSign i j • loopCocycle Y.loop X.loop) := by
        conv_lhs => rw [← projLoop_eq_self hX.1, ← projLoop_eq_self hY.1]
        rw [loopCocycle_projLoop_skew, projLoop_eq_self hY.1, projLoop_eq_self hX.1]
      simpa [units_smul_eq_int_smul_alg] using hc
  bracket_jacobi {i j X Y} Z hX hY := by
    have hks : (i = 0 ∨ X.cd = 0) ∧ (j = 0 ∨ Y.cd = 0) :=
      ⟨by rcases eq_zero_or_eq_one i with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (hX.2 (by decide)).2,
       by rcases eq_zero_or_eq_one j with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (hY.2 (by decide)).2⟩
    have hks1 : (koszulSign i j : ℂ) * X.cd = X.cd := by
      rcases hks.1 with rfl | h0
      · simp
      · simp [h0]
    have hks2 : (koszulSign i j : ℂ) * Y.cd = Y.cd := by
      rcases hks.2 with rfl | h0
      · simp
      · simp [h0]
    have hXd : ∀ n : ℤ, (loopDeriv X.loop) n ∈ psl22Grading i := fun n ↦ by
      rw [loopDeriv_apply]; exact Submodule.smul_mem _ _ (hX.1 n)
    refine AffineA11Alg.ext ?_ ?_ (by simp [affineA11Bracket, units_smul_eq_int_smul_alg])
    · simp only [affineA11Bracket, LinearMap.coe_mk, AddHom.coe_mk, add_loop,
        units_smul_eq_int_smul_alg, smul_loop]
      have hj : loopBrk X.loop (loopBrk Y.loop Z.loop) =
          loopBrk (loopBrk X.loop Y.loop) Z.loop +
            (koszulSign i j : ℂ) • loopBrk Y.loop (loopBrk X.loop Z.loop) := by
        have hraw := loopBrk_projLoop_jacobi i j X.loop Y.loop Z.loop
        rwa [projLoop_eq_self hX.1, projLoop_eq_self hY.1, units_smul_eq_int_smul_alg] at hraw
      have hskewD : loopBrk (loopDeriv X.loop) Y.loop =
          -((koszulSign i j : ℂ) • loopBrk Y.loop (loopDeriv X.loop)) := by
        conv_lhs => rw [← projLoop_eq_self hXd, ← projLoop_eq_self hY.1]
        rw [loopBrk_projLoop_skew, projLoop_eq_self hY.1, projLoop_eq_self hXd,
          units_smul_eq_int_smul_alg]
      have hd1 := loopDeriv_loopBrk Y.loop Z.loop
      have hd2 := loopDeriv_loopBrk X.loop Z.loop
      have hd3 := loopDeriv_loopBrk X.loop Y.loop
      have hks2_x : (koszulSign i j : ℂ) * (Y.cd * X.cd) = X.cd * Y.cd := by
        rw [← mul_assoc, hks2, mul_comm]
      have hks2_z : (koszulSign i j : ℂ) * (Y.cd * Z.cd) = Z.cd * Y.cd := by
        rw [← mul_assoc, hks2, mul_comm]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, hd1, hd2, hd3, hskewD, smul_neg, smul_add, smul_sub, smul_smul,
        zero_smul, sub_zero, add_zero, hks1, hks2, hks2_x, hks2_z, hj]
      rw [mul_comm Z.cd X.cd, mul_comm Z.cd (koszulSign i j : ℂ)]
      abel
    · simp only [affineA11Bracket, LinearMap.coe_mk, AddHom.coe_mk, add_cK,
        units_smul_eq_int_smul_alg, smul_cK]
      have hc : loopCocycle X.loop (loopBrk Y.loop Z.loop) =
          loopCocycle (loopBrk X.loop Y.loop) Z.loop +
            (koszulSign i j : ℂ) * loopCocycle Y.loop (loopBrk X.loop Z.loop) := by
        have hraw := loopCocycle_projLoop_jacobi i j X.loop Y.loop Z.loop
        rwa [projLoop_eq_self hX.1, projLoop_eq_self hY.1, units_smul_eq_int_smul_alg,
          smul_eq_mul] at hraw
      have hcskewD : loopCocycle (loopDeriv X.loop) Y.loop =
          -(koszulSign i j : ℂ) * loopCocycle Y.loop (loopDeriv X.loop) := by
        have hraw := loopCocycle_projLoop_skew i j (loopDeriv X.loop) Y.loop
        rw [projLoop_eq_self hXd, projLoop_eq_self hY.1, units_smul_eq_int_smul_alg,
          smul_eq_mul] at hraw
        linear_combination hraw
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      have hcd1 : loopCocycle X.loop (loopDeriv Z.loop) = -loopCocycle (loopDeriv X.loop) Z.loop :=
        eq_neg_of_add_eq_zero_right (loopCocycle_loopDeriv_add X.loop Z.loop)
      have hcd2 : loopCocycle Y.loop (loopDeriv Z.loop) = -loopCocycle (loopDeriv Y.loop) Z.loop :=
        eq_neg_of_add_eq_zero_right (loopCocycle_loopDeriv_add Y.loop Z.loop)
      have hcd3 : loopCocycle X.loop (loopDeriv Y.loop) = -loopCocycle (loopDeriv X.loop) Y.loop :=
        eq_neg_of_add_eq_zero_right (loopCocycle_loopDeriv_add X.loop Y.loop)
      rw [hcd1, hcd2, hcd3, hcskewD]
      linear_combination hc + hks1 * loopCocycle (loopDeriv Y.loop) Z.loop

instance instLieSuperalgebraAffineA11Alg : LieSuperalgebra ℂ affineA11Grading :=
  mkLieSuperalgebraAffineA11Alg

@[grind =] theorem affineA11_bracket_apply (X Y : AffineA11Alg) :
    bracket affineA11Grading X Y =
      ⟨loopBrk X.loop Y.loop + X.cd • loopDeriv Y.loop - Y.cd • loopDeriv X.loop,
        loopCocycle X.loop Y.loop, 0⟩ := (rfl)

theorem bracket_affCartanMap_loopGen (u : Cartan) (n : ℤ) (x : psl22) :
    bracket affineA11Grading (affCartanMap u) (loopGen n x) =
      loopGen n (bracket psl22Grading (psl22CartanMap u) x + (u.lam0 * (n : ℂ)) • x) := by
  refine AffineA11Alg.ext ?_ ?_ rfl
  · simp only [affineA11_bracket_apply, affCartanMap_apply, loopGen_apply, zero_smul, sub_zero,
      loopBrk_single, zero_add, loopDeriv_single, smul_smul, Finsupp.single_add,
      Finsupp.smul_single]
  · simp [affineA11_bracket_apply, affCartanMap_apply, loopGen_apply]

/-! ### 2. Triangular Decomposition and Cartan Identification -/

/-- Cartan subalgebra $\mathfrak{h} \subseteq \widehat{A}(1,1)$, equal to the range of
`affCartanMap`. -/
def a11H : Submodule ℂ AffineA11Alg := LinearMap.range affCartanMap

theorem a11H_def : a11H = LinearMap.range affCartanMap := (rfl)

theorem mem_a11H_iff {X : AffineA11Alg} :
    X ∈ a11H ↔ ∃ u : Cartan, affCartanMap u = X := Iff.rfl

/-- Negative nilradical $\widehat{\mathfrak{n}}_- = (\mathfrak{psl}(2\mid 2) \otimes
t^{-1}\mathbb{C}[t^{-1}]) \oplus (\mathfrak{n}_- \otimes 1)$. -/
def a11NNeg : Submodule ℂ AffineA11Alg where
  carrier := {X | X.cK = 0 ∧ X.cd = 0 ∧ (∀ n : ℤ, 0 < n → X.loop n = 0) ∧
    X.loop 0 ∈ psl22NegSubmodule}
  zero_mem' := ⟨rfl, rfl, fun _ _ ↦ rfl, zero_mem _⟩
  add_mem' hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2.1, hY.2.1],
    fun n hn ↦ by simp [hX.2.2.1 n hn, hY.2.2.1 n hn], add_mem hX.2.2.2 hY.2.2.2⟩
  smul_mem' c _ hX := ⟨by simp [hX.1], by simp [hX.2.1],
    fun n hn ↦ by simp [hX.2.2.1 n hn], Submodule.smul_mem _ c hX.2.2.2⟩

theorem mem_a11NNeg_iff {X : AffineA11Alg} :
    X ∈ a11NNeg ↔ X.cK = 0 ∧ X.cd = 0 ∧ (∀ n : ℤ, 0 < n → X.loop n = 0) ∧
      X.loop 0 ∈ psl22NegSubmodule := Iff.rfl

/-- Positive nilradical $\widehat{\mathfrak{n}}_+ = (\mathfrak{psl}(2\mid 2) \otimes
t\mathbb{C}[t]) \oplus (\mathfrak{n}_+ \otimes 1)$. -/
def a11NPos : Submodule ℂ AffineA11Alg where
  carrier := {X | X.cK = 0 ∧ X.cd = 0 ∧ (∀ n : ℤ, n < 0 → X.loop n = 0) ∧
    X.loop 0 ∈ psl22PosSubmodule}
  zero_mem' := ⟨rfl, rfl, fun _ _ ↦ rfl, zero_mem _⟩
  add_mem' hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2.1, hY.2.1],
    fun n hn ↦ by simp [hX.2.2.1 n hn, hY.2.2.1 n hn], add_mem hX.2.2.2 hY.2.2.2⟩
  smul_mem' c _ hX := ⟨by simp [hX.1], by simp [hX.2.1],
    fun n hn ↦ by simp [hX.2.2.1 n hn], Submodule.smul_mem _ c hX.2.2.2⟩

theorem mem_a11NPos_iff {X : AffineA11Alg} :
    X ∈ a11NPos ↔ X.cK = 0 ∧ X.cd = 0 ∧ (∀ n : ℤ, n < 0 → X.loop n = 0) ∧
      X.loop 0 ∈ psl22PosSubmodule := Iff.rfl

/-- Regular Cartan grading vector $4\Lambda_0 + \frac{3}{2}\theta - \frac{1}{2}\alpha_2$, on which
every simple root $\alpha_0, \alpha_1, \alpha_2, \alpha_3$ pairs to $+1$. -/
def a11GradingCartan : Cartan := ⟨4, 3 / 2, -(1 / 2 : ℂ), 0⟩

theorem a11GradingCartan_def : a11GradingCartan = ⟨4, 3 / 2, -(1 / 2 : ℂ), 0⟩ := (rfl)

/-- Regular Cartan grading element in `AffineA11Alg`. -/
def a11GradingElem : AffineA11Alg := affCartanMap a11GradingCartan

theorem a11GradingElem_def : a11GradingElem = affCartanMap a11GradingCartan := (rfl)

theorem a11GradingElem_mem_a11H : a11GradingElem ∈ a11H := ⟨a11GradingCartan, rfl⟩

private def filterNonpos : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ if n ≤ 0 then Finsupp.lsingle n else 0

@[simp] private lemma filterNonpos_single (n : ℤ) (x : psl22) :
    filterNonpos (Finsupp.single n x) = if n ≤ 0 then Finsupp.single n x else 0 := by
  simp only [filterNonpos, Finsupp.lsum_single]; split_ifs <;> simp

private lemma filterNonpos_eq_self {f : ℤ →₀ psl22} (hf : ∀ n, 0 < n → f n = 0) :
    filterNonpos f = f := by
  ext k
  have h : ∀ g : ℤ →₀ psl22, filterNonpos g k = if k ≤ 0 then g k else 0 := fun g ↦ by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]; split_ifs <;> simp
    | single m x =>
      rw [filterNonpos_single]; by_cases hmk : m = k
      · subst hmk; split_ifs <;> simp
      · split_ifs <;> simp [hmk]
  rw [h]; split_ifs with hk
  · rfl
  · exact (hf k (not_le.mp hk)).symm

private def filterNonneg : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ if 0 ≤ n then Finsupp.lsingle n else 0

@[simp] private lemma filterNonneg_single (n : ℤ) (x : psl22) :
    filterNonneg (Finsupp.single n x) = if 0 ≤ n then Finsupp.single n x else 0 := by
  simp only [filterNonneg, Finsupp.lsum_single]; split_ifs <;> simp

private lemma filterNonneg_eq_self {f : ℤ →₀ psl22} (hf : ∀ n, n < 0 → f n = 0) :
    filterNonneg f = f := by
  ext k
  have h : ∀ g : ℤ →₀ psl22, filterNonneg g k = if 0 ≤ k then g k else 0 := fun g ↦ by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]; split_ifs <;> simp
    | single m x =>
      rw [filterNonneg_single]; by_cases hmk : m = k
      · subst hmk; split_ifs <;> simp
      · split_ifs <;> simp [hmk]
  rw [h]; split_ifs with hk
  · rfl
  · exact (hf k (not_le.mp hk)).symm

private lemma loopBrk_filterNonpos (f g : ℤ →₀ psl22) :
    (∀ k, 0 < k → loopBrk (filterNonpos f) (filterNonpos g) k = 0) ∧
      loopBrk (filterNonpos f) (filterNonpos g) 0 =
        bracket psl22Grading (filterNonpos f 0) (filterNonpos g 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    refine ⟨fun k hk ↦ by simp [h₁.1 k hk, h₂.1 k hk],
      by simp [h₁.2, h₂.2]⟩
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      refine ⟨fun k hk ↦ by
          rw [map_add, map_add, Finsupp.add_apply, h₁.1 k hk, h₂.1 k hk, add_zero],
        by rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, h₁.2, h₂.2]⟩
    | single n y =>
      rw [filterNonpos_single, filterNonpos_single]
      split_ifs with hm hn
      · refine ⟨fun k hk ↦ ?_, ?_⟩
        · rw [loopBrk_single, Finsupp.single_apply]
          split_ifs with h
          · omega
          · rfl
        · rw [loopBrk_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> first | rfl | omega | simp
      · simp
      · simp
      · simp

private lemma loopBrk_filterNonneg (f g : ℤ →₀ psl22) :
    (∀ k, k < 0 → loopBrk (filterNonneg f) (filterNonneg g) k = 0) ∧
      loopBrk (filterNonneg f) (filterNonneg g) 0 =
        bracket psl22Grading (filterNonneg f 0) (filterNonneg g 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    refine ⟨fun k hk ↦ by simp [h₁.1 k hk, h₂.1 k hk],
      by simp [h₁.2, h₂.2]⟩
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      refine ⟨fun k hk ↦ by
          rw [map_add, map_add, Finsupp.add_apply, h₁.1 k hk, h₂.1 k hk, add_zero],
        by rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, h₁.2, h₂.2]⟩
    | single n y =>
      rw [filterNonneg_single, filterNonneg_single]
      split_ifs with hm hn
      · refine ⟨fun k hk ↦ ?_, ?_⟩
        · rw [loopBrk_single, Finsupp.single_apply]
          split_ifs with h
          · omega
          · rfl
        · rw [loopBrk_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> first | rfl | omega | simp
      · simp
      · simp
      · simp

private lemma loopCocycle_filterNonpos (f g : ℤ →₀ psl22) :
    loopCocycle (filterNonpos f) (filterNonpos g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single n y =>
      rw [filterNonpos_single, filterNonpos_single]
      split_ifs with hm hn
      · rw [loopCocycle_single]; split_ifs with h0
        · have hm0 : m = 0 := by omega
          subst hm0; simp
        · rfl
      · simp
      · simp
      · simp

private lemma loopCocycle_filterNonneg (f g : ℤ →₀ psl22) :
    loopCocycle (filterNonneg f) (filterNonneg g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single n y =>
      rw [filterNonneg_single, filterNonneg_single]
      split_ifs with hm hn
      · rw [loopCocycle_single]; split_ifs with h0
        · have hm0 : m = 0 := by omega
          subst hm0; simp
        · rfl
      · simp
      · simp
      · simp

private lemma loopGen_mem_eigenspace_gradingElem {n : ℤ} {x : psl22} {k : ℕ+}
    (hx : bracket psl22Grading (psl22CartanMap a11GradingCartan) x + (4 * (n : ℂ)) • x =
      -((k : ℕ) : ℂ) • x) :
    loopGen n x ∈
      Module.End.eigenspace (bracket affineA11Grading a11GradingElem) (-((k : ℕ) : ℂ)) := by
  rw [Module.End.mem_eigenspace_iff]
  change bracket affineA11Grading (affCartanMap a11GradingCartan) (loopGen n x) =
    -((k : ℕ) : ℂ) • loopGen n x
  rw [bracket_affCartanMap_loopGen, show a11GradingCartan.lam0 = 4 from rfl, hx, map_smul]

private lemma loopGen_zero_negRoots_mem_iSup {q : psl22} (hq : q ∈ psl22NegSubmodule) :
    loopGen 0 q ∈ ⨆ k : ℕ+,
      Module.End.eigenspace (bracket affineA11Grading a11GradingElem) (-((k : ℕ) : ℂ)) := by
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
    (psl22NegSubmodule_mem_span_negRoots hq)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · refine Submodule.mem_iSup_of_mem ⟨1, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E20]; simp [a11GradingCartan]; norm_num
  · refine Submodule.mem_iSup_of_mem ⟨1, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E32]; simp [a11GradingCartan]
  · refine Submodule.mem_iSup_of_mem ⟨1, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E13]; simp [a11GradingCartan]; norm_num
  · refine Submodule.mem_iSup_of_mem ⟨2, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E30]; simp [a11GradingCartan]; norm_num
  · refine Submodule.mem_iSup_of_mem ⟨2, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E12]; simp [a11GradingCartan]; norm_num
  · refine Submodule.mem_iSup_of_mem ⟨3, by decide⟩ (loopGen_mem_eigenspace_gradingElem ?_)
    rw [psl22_bracket_cartan_E10]; simp [a11GradingCartan]; norm_num

private lemma loopGen_neg_mode_mem_iSup {n : ℤ} (hn : n < 0) (q : psl22) :
    loopGen n q ∈ ⨆ k : ℕ+,
      Module.End.eigenspace (bracket affineA11Grading a11GradingElem) (-((k : ℕ) : ℂ)) := by
  let m : ℕ := (-n).toNat
  have hm_eq : (n : ℂ) = -(m : ℂ) := by
    have : n = -(m : ℤ) := by simp [m]; omega
    exact_mod_cast this
  have hm1 : 1 ≤ m := by simp [m]; omega
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
    (psl22_mem_span_gen q)
  rcases hr with (rfl | rfl) | ⟨i, j, hij, rfl⟩
  · let k_pos : ℕ+ := ⟨4 * m, by omega⟩
    refine Submodule.mem_iSup_of_mem k_pos (loopGen_mem_eigenspace_gradingElem (k := k_pos) ?_)
    rw [psl22CartanSubmodule_bracket_eq_zero (psl22CartanMap_mem_psl22CartanSubmodule _)
      (psl22CartanMap_mem_psl22CartanSubmodule _), zero_add, hm_eq]
    dsimp [k_pos]; congr 1; push_cast; ring
  · let k_pos : ℕ+ := ⟨4 * m, by omega⟩
    refine Submodule.mem_iSup_of_mem k_pos (loopGen_mem_eigenspace_gradingElem (k := k_pos) ?_)
    rw [psl22CartanSubmodule_bracket_eq_zero (psl22CartanMap_mem_psl22CartanSubmodule _)
      (psl22CartanMap_mem_psl22CartanSubmodule _), zero_add, hm_eq]
    dsimp [k_pos]; congr 1; push_cast; ring
  · let w : Fin 4 → ℤ := ![1, -2, 0, -1]
    have hroot : ∃ d : ℤ, -3 ≤ d ∧ d ≤ 3 ∧
        ![a11GradingCartan.theta, -a11GradingCartan.theta,
          -a11GradingCartan.alpha2, a11GradingCartan.alpha2] i -
        ![a11GradingCartan.theta, -a11GradingCartan.theta,
          -a11GradingCartan.alpha2, a11GradingCartan.alpha2] j = (d : ℂ) :=
      ⟨w i - w j,
       by fin_cases i <;> fin_cases j <;> decide,
       by fin_cases i <;> fin_cases j <;> decide,
       by fin_cases i <;> fin_cases j <;> dsimp [w, a11GradingCartan] <;> norm_num⟩
    obtain ⟨d, hd1, hd2, hd_eq⟩ := hroot
    let k_nat : ℕ := (4 * (m : ℤ) - d).toNat
    have hk_pos : 0 < k_nat := by simp [k_nat]; omega
    let k_pnat : ℕ+ := ⟨k_nat, hk_pos⟩
    have hk_cast : (d : ℂ) + 4 * (n : ℂ) = -((k_nat : ℂ)) := by
      have hkZ : (k_nat : ℤ) = 4 * (m : ℤ) - d := by simp [k_nat]; omega
      have h1 : (k_nat : ℂ) = 4 * (m : ℂ) - (d : ℂ) := by exact_mod_cast hkZ
      rw [h1, hm_eq]; ring
    refine Submodule.mem_iSup_of_mem k_pnat (loopGen_mem_eigenspace_gradingElem (k := k_pnat) ?_)
    rw [psl22_bracket_cartan_psl22E, hd_eq, ← add_smul]
    dsimp [k_pnat]; rw [hk_cast]

/-- Canonical triangular decomposition $\widehat{A}(1,1) = \widehat{\mathfrak{n}}_- \oplus
\mathfrak{h} \oplus \widehat{\mathfrak{n}}_+$. -/
def a11Triangular : SuperTriangularDecomposition ℂ AffineA11Alg affineA11Grading where
  H := a11H
  nNeg := a11NNeg
  nPos := a11NPos
  H_even := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun n ↦ ?_, fun h ↦ absurd rfl h⟩
    rw [affCartanMap_apply, Finsupp.single_apply]
    split_ifs
    · exact psl22CartanMap_mem_zero u
    · exact zero_mem _
  H_abelian := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine AffineA11Alg.ext ?_ (by simp [affineA11_bracket_apply, affCartanMap_apply])
      (by simp [affineA11_bracket_apply, affCartanMap_apply])
    simp only [affineA11_bracket_apply, affCartanMap_apply, loopBrk_single, add_zero,
      loopDeriv_single, Int.cast_zero, zero_smul, smul_zero, sub_zero, zero_loop]
    rw [psl22CartanSubmodule_bracket_eq_zero (psl22CartanMap_mem_psl22CartanSubmodule u)
      (psl22CartanMap_mem_psl22CartanSubmodule v), Finsupp.single_zero]
  nNeg_graded := fun i X hX ↦ by
    rw [proj_affineA11Grading_eq]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · refine ⟨hX.1, hX.2.1, fun n hn ↦ ?_, ?_⟩
      · simp [projA11, projLoop_apply, hX.2.2.1 n hn]
      · simpa [projA11, projLoop_apply] using isGradedSubmodule_psl22NegSubmodule 0 _ hX.2.2.2
    · refine ⟨rfl, rfl, fun n hn ↦ ?_, ?_⟩
      · simp [projA11, projLoop_apply, hX.2.2.1 n hn]
      · simpa [projA11, projLoop_apply] using isGradedSubmodule_psl22NegSubmodule 1 _ hX.2.2.2
  nNeg_sub := fun X hX Y hY ↦ by
    have hsup := loopBrk_filterNonpos X.loop Y.loop
    rw [filterNonpos_eq_self hX.2.2.1, filterNonpos_eq_self hY.2.2.1] at hsup
    have hcoc := loopCocycle_filterNonpos X.loop Y.loop
    rw [filterNonpos_eq_self hX.2.2.1, filterNonpos_eq_self hY.2.2.1] at hcoc
    refine ⟨hcoc, rfl, fun k hk ↦ ?_, ?_⟩
    · simp [affineA11_bracket_apply, hX.2.1, hY.2.1, hsup.1 k hk]
    · simp [affineA11_bracket_apply, hX.2.1, hY.2.1, hsup.2,
        psl22NegSubmodule_bracket_mem hX.2.2.2 hY.2.2.2]
  nPos_graded := fun i X hX ↦ by
    rw [proj_affineA11Grading_eq]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · refine ⟨hX.1, hX.2.1, fun n hn ↦ ?_, ?_⟩
      · simp [projA11, projLoop_apply, hX.2.2.1 n hn]
      · simpa [projA11, projLoop_apply] using isGradedSubmodule_psl22PosSubmodule 0 _ hX.2.2.2
    · refine ⟨rfl, rfl, fun n hn ↦ ?_, ?_⟩
      · simp [projA11, projLoop_apply, hX.2.2.1 n hn]
      · simpa [projA11, projLoop_apply] using isGradedSubmodule_psl22PosSubmodule 1 _ hX.2.2.2
  nPos_sub := fun X hX Y hY ↦ by
    have hsup := loopBrk_filterNonneg X.loop Y.loop
    rw [filterNonneg_eq_self hX.2.2.1, filterNonneg_eq_self hY.2.2.1] at hsup
    have hcoc := loopCocycle_filterNonneg X.loop Y.loop
    rw [filterNonneg_eq_self hX.2.2.1, filterNonneg_eq_self hY.2.2.1] at hcoc
    refine ⟨hcoc, rfl, fun k hk ↦ ?_, ?_⟩
    · simp [affineA11_bracket_apply, hX.2.1, hY.2.1, hsup.1 k hk]
    · simp [affineA11_bracket_apply, hX.2.1, hY.2.1, hsup.2,
        psl22PosSubmodule_bracket_mem hX.2.2.2 hY.2.2.2]
  borel_mul := by
    rintro _ ⟨u, rfl⟩ Y hY
    have hu_nn : ∀ n, n < 0 → (affCartanMap u).loop n = 0 := fun n hn ↦ by
      rw [affCartanMap_apply, Finsupp.single_apply]
      split_ifs with h0
      · omega
      · rfl
    have hsup := loopBrk_filterNonneg (affCartanMap u).loop Y.loop
    rw [filterNonneg_eq_self hu_nn, filterNonneg_eq_self hY.2.2.1] at hsup
    have hcoc := loopCocycle_filterNonneg (affCartanMap u).loop Y.loop
    rw [filterNonneg_eq_self hu_nn, filterNonneg_eq_self hY.2.2.1] at hcoc
    refine ⟨hcoc, rfl, fun k hk ↦ ?_, ?_⟩
    · simp [affineA11_bracket_apply, hY.2.1, hsup.1 k hk, loopDeriv_apply, hY.2.2.1 k hk]
    · simp only [affineA11_bracket_apply, hY.2.1, zero_smul, sub_zero, Finsupp.add_apply,
        Finsupp.coe_smul, Pi.smul_apply, loopDeriv_apply, Int.cast_zero, smul_zero, add_zero]
      rw [hsup.2, affCartanMap_apply]
      dsimp only
      rw [Finsupp.single_eq_same]
      exact psl22Cartan_psl22Pos_bracket_mem (psl22CartanMap_mem_psl22CartanSubmodule u) hY.2.2.2
  H_inf_nPos := eq_bot_iff.mpr <| by
    rintro _ ⟨⟨u, rfl⟩, hP⟩
    rw [Submodule.mem_bot]
    have hcK : u.delta = 0 := hP.1
    have hcd : u.lam0 = 0 := hP.2.1
    have h0 : psl22CartanMap u ∈ psl22PosSubmodule := by simpa [affCartanMap_apply] using hP.2.2.2
    have htri := psl22_tri_unique (zero_mem _) (psl22CartanMap_mem_psl22CartanSubmodule u)
      (neg_mem h0) (by abel)
    obtain ⟨hth, ha2⟩ := (psl22CartanMap_eq_zero_iff u).mp htri.2.1
    have hu0 : u = 0 := by ext <;> assumption
    rw [hu0, map_zero]
  isCompl := by
    refine ⟨disjoint_iff_inf_le.mpr fun X ⟨hN, hB⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun X _ ↦ ?_⟩
    · rw [Submodule.mem_bot]
      obtain ⟨_, ⟨u, rfl⟩, P, hP, rfl⟩ := Submodule.mem_sup.mp hB
      have hdelta : u.delta = 0 := by simpa [affCartanMap_apply, hP.1] using hN.1
      have hlam0 : u.lam0 = 0 := by simpa [affCartanMap_apply, hP.2.1] using hN.2.1
      have hpos : ∀ n : ℤ, 0 < n → P.loop n = 0 := fun n hn ↦ by
        have := hN.2.2.1 n hn
        simpa [affCartanMap_apply, show ¬(0 : ℤ) = n by omega] using this
      have hneg : ∀ n : ℤ, n < 0 → P.loop n = 0 := hP.2.2.1
      have h0_mem : psl22CartanMap u + P.loop 0 ∈ psl22NegSubmodule := by
        simpa [affCartanMap_apply] using hN.2.2.2
      have htri := psl22_tri_unique (neg_mem h0_mem)
        (psl22CartanMap_mem_psl22CartanSubmodule u) hP.2.2.2 (by abel)
      obtain ⟨hth, ha2⟩ := (psl22CartanMap_eq_zero_iff u).mp htri.2.1
      have hu0 : u = 0 := by ext <;> assumption
      have hP0 : P = 0 := by
        ext n
        · rcases lt_trichotomy n 0 with hlt | rfl | hgt
          · exact hneg n hlt
          · exact htri.2.2
          · exact hpos n hgt
        · exact hP.1
        · exact hP.2.1
      rw [hu0, hP0, map_zero, add_zero]
    · obtain ⟨n0, hn0, h0, hh0, p0, hp0, hdec0⟩ := psl22_eq_add_tri (X.loop 0)
      obtain ⟨u0, rfl⟩ := mem_psl22CartanSubmodule_iff.mp hh0
      let u : Cartan := ⟨X.cd, u0.theta, u0.alpha2, X.cK⟩
      have hu_map : psl22CartanMap u = psl22CartanMap u0 := by
        have : u - u0 = ⟨X.cd - u0.lam0, 0, 0, X.cK - u0.delta⟩ := by ext <;> simp [u]
        exact sub_eq_zero.mp (by rw [← map_sub, psl22CartanMap_eq_zero_iff, this]; exact ⟨rfl, rfl⟩)
      let XNeg : AffineA11Alg :=
        ⟨X.loop.filter (· < 0) + Finsupp.single 0 n0, 0, 0⟩
      let XPos : AffineA11Alg :=
        ⟨X.loop.filter (0 < ·) + Finsupp.single 0 p0, 0, 0⟩
      have hXNeg : XNeg ∈ a11NNeg := ⟨rfl, rfl, fun n hn ↦ by
        simp [XNeg, not_lt.mpr hn.le, show ¬(0 : ℤ) = n by omega],
        by simpa [XNeg] using hn0⟩
      have hXPos : XPos ∈ a11NPos := ⟨rfl, rfl, fun n hn ↦ by
        simp [XPos, not_lt.mpr hn.le, show ¬(0 : ℤ) = n by omega],
        by simpa [XPos] using hp0⟩
      have hsum : X = XNeg + (affCartanMap u + XPos) := by
        ext n
        · simp only [add_loop, Finsupp.add_apply, XNeg, XPos, affCartanMap_apply,
            Finsupp.filter_apply]
          rcases lt_trichotomy n 0 with hlt | rfl | hgt
          · simp [hlt, not_lt.mpr hlt.le, show ¬(0 : ℤ) = n by omega]
          · simp [hu_map, hdec0, add_assoc]
          · simp [hgt, not_lt.mpr hgt.le, show ¬(0 : ℤ) = n by omega]
        · simp [XNeg, XPos, affCartanMap_apply, u]
        · simp [XNeg, XPos, affCartanMap_apply, u]
      rw [hsum]
      exact Submodule.add_mem_sup hXNeg
        (Submodule.add_mem_sup (show affCartanMap u ∈ a11H from ⟨u, rfl⟩) hXPos)
  gradingElem := ⟨a11GradingElem, a11GradingElem_mem_a11H⟩
  nNeg_graded_by_elem := fun X hX ↦ by
    let emb : (ℤ →₀ psl22) →ₗ[ℂ] AffineA11Alg := Finsupp.lsum ℂ loopGen
    have hX_eq : X = emb (filterNonpos X.loop) := by
      rw [filterNonpos_eq_self hX.2.2.1]
      refine AffineA11Alg.ext ?_ ?_ ?_
      · have : ∀ f : ℤ →₀ psl22, (emb f).loop = f := fun f ↦ by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
          | single m q => dsimp only [emb]; rw [Finsupp.lsum_single, loopGen_apply]
        exact (this X.loop).symm
      · have : ∀ f : ℤ →₀ psl22, (emb f).cK = 0 := fun f ↦ by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
          | single m q => dsimp only [emb]; rw [Finsupp.lsum_single, loopGen_apply]
        rw [hX.1, this]
      · have : ∀ f : ℤ →₀ psl22, (emb f).cd = 0 := fun f ↦ by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
          | single m q => dsimp only [emb]; rw [Finsupp.lsum_single, loopGen_apply]
        rw [hX.2.1, this]
    rw [hX_eq]
    have hzero_mem : emb (Finsupp.single 0 (X.loop 0)) ∈ ⨆ k : ℕ+,
        Module.End.eigenspace (bracket affineA11Grading a11GradingElem) (-((k : ℕ) : ℂ)) := by
      simpa [emb] using loopGen_zero_negRoots_mem_iSup hX.2.2.2
    have hstrict : filterNonpos X.loop - Finsupp.single 0 (X.loop 0) =
        X.loop.filter (· < 0) := by
      ext n
      rw [filterNonpos_eq_self hX.2.2.1, Finsupp.sub_apply, Finsupp.filter_apply,
        Finsupp.single_apply]
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · simp [hlt, show ¬(0 : ℤ) = n by omega]
      · simp
      · simp [not_lt.mpr hgt.le, show ¬(0 : ℤ) = n by omega, hX.2.2.1 n hgt]
    have hsplit : filterNonpos X.loop =
        X.loop.filter (· < 0) + Finsupp.single 0 (X.loop 0) :=
      eq_add_of_sub_eq hstrict
    rw [hsplit, map_add]
    refine add_mem ?_ hzero_mem
    have hfilt_mem : ∀ f : ℤ →₀ psl22, emb (f.filter (· < 0)) ∈ ⨆ k : ℕ+,
        Module.End.eigenspace (bracket affineA11Grading a11GradingElem) (-((k : ℕ) : ℂ)) := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero =>
        have hz : (0 : ℤ →₀ psl22).filter (· < 0) = 0 := by ext; simp [Finsupp.filter_apply]
        rw [hz, map_zero]; exact zero_mem _
      | add g₁ g₂ h₁ h₂ =>
        have hadd : (g₁ + g₂).filter (· < 0) = g₁.filter (· < 0) + g₂.filter (· < 0) := by
          ext k; simp only [Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
        rw [hadd, map_add]; exact add_mem h₁ h₂
      | single m q =>
        by_cases hm : m < 0
        · have hs : (Finsupp.single m q).filter (· < 0) = Finsupp.single m q := by
            ext k; simp only [Finsupp.filter_apply, Finsupp.single_apply]
            split_ifs with h1 h2 <;> first | rfl | omega
          rw [hs]; simpa [emb] using loopGen_neg_mode_mem_iSup hm q
        · have hs : (Finsupp.single m q).filter (· < 0) = 0 := by
            ext k; simp only [Finsupp.filter_apply, Finsupp.single_apply, Finsupp.zero_apply]
            split_ifs with h1 h2 <;> first | rfl | omega
          rw [hs, map_zero]; exact zero_mem _
    exact hfilt_mem X.loop

@[simp, grind =] theorem a11Triangular_H : a11Triangular.H = a11H := (rfl)

@[simp, grind =] theorem a11Triangular_nNeg : a11Triangular.nNeg = a11NNeg := (rfl)

@[simp, grind =] theorem a11Triangular_nPos : a11Triangular.nPos = a11NPos := (rfl)

@[simp, grind =] theorem a11Triangular_gradingElem :
    (a11Triangular.gradingElem : AffineA11Alg) = a11GradingElem := (rfl)

/-- Canonical linear equivalence `Cartan ≃ₗ[ℂ] ↥a11Triangular.H`. -/
noncomputable def affCartanEquiv : Cartan ≃ₗ[ℂ] ↥a11Triangular.H :=
  LinearEquiv.ofInjective affCartanMap affCartanMap_injective

@[simp, grind =] theorem coe_affCartanEquiv (u : Cartan) :
    (affCartanEquiv u : AffineA11Alg) = affCartanMap u := (rfl)

theorem a11Triangular_gradingElem_eq :
    a11Triangular.gradingElem = affCartanEquiv a11GradingCartan :=
  Subtype.ext rfl

/-! ### 3. Highest-Weight Modules, `(±)` Characters, and Weyl--Kac Denominators -/

/-- Linear weight functional on `a11Triangular.H` paired with `lam : Cartan` via `bilinearForm`. -/
noncomputable def a11Weight (lam : Cartan) : ↥a11Triangular.H →ₗ[ℂ] ℂ :=
  (bilinearForm lam).comp affCartanEquiv.symm.toLinearMap

@[simp, grind =] theorem a11Weight_apply_affCartanEquiv (lam u : Cartan) :
    a11Weight lam (affCartanEquiv u) = bilinearForm lam u := by
  simp [a11Weight]

@[simp, grind =] theorem a11Weight_zero : a11Weight 0 = 0 := by
  ext h; simp [a11Weight]

@[simp] theorem a11Weight_inj {lam₁ lam₂ : Cartan} :
    a11Weight lam₁ = a11Weight lam₂ ↔ lam₁ = lam₂ := by
  constructor
  · intro heq
    refine sub_eq_zero.mp (bilinearForm_nondegenerate fun v ↦ ?_)
    have hv := DFunLike.congr_fun heq (affCartanEquiv v)
    simp only [a11Weight_apply_affCartanEquiv] at hv
    simp [map_sub, LinearMap.sub_apply, hv]
  · rintro rfl; rfl

/-- Irreducible highest-weight $\widehat{A}(1,1)$-module $L(\lambda; p_0)$. -/
noncomputable abbrev A11Irred (lam : Cartan) (p₀ : ZMod 2) :=
  SuperIrreducibleQuotient a11Triangular (a11Weight lam) p₀

/-- Canonical `ZMod 2`-grading on `A11Irred lam p₀`. -/
@[expose] noncomputable def a11IrredGrading (lam : Cartan) (p₀ : ZMod 2) :
    ZMod 2 → Submodule ℂ (A11Irred lam p₀) :=
  superIrreducibleGrading a11Triangular (a11Weight lam) p₀

theorem a11IrredGrading_def (lam : Cartan) (p₀ : ZMod 2) :
    a11IrredGrading lam p₀ = superIrreducibleGrading a11Triangular (a11Weight lam) p₀ := (rfl)

noncomputable instance instDecompositionA11IrredGrading (lam : Cartan) (p₀ : ZMod 2) :
    DirectSum.Decomposition (a11IrredGrading lam p₀) :=
  instDecompositionSuperIrreducibleGrading a11Triangular (a11Weight lam) p₀

noncomputable instance instLieSupermoduleA11IrredGrading (lam : Cartan) (p₀ : ZMod 2) :
    GradedLieSupermodule ℂ affineA11Grading (a11IrredGrading lam p₀) :=
  instLieSupermoduleSuperIrreducibleGrading a11Triangular (a11Weight lam) p₀

instance instIsIrreducibleA11IrredGrading (lam : Cartan) (p₀ : ZMod 2) :
    GradedLieSupermodule.IsIrreducible ℂ affineA11Grading (a11IrredGrading lam p₀) :=
  instIsIrreducibleSuperIrreducibleQuotient a11Triangular (a11Weight lam) p₀

/-- Classification of irreducible highest-weight $\widehat{A}(1,1)$-modules up to even
isomorphism. -/
theorem nonempty_a11Irred_equiv_iff (lam₁ lam₂ : Cartan) (p₁ p₂ : ZMod 2) :
    Nonempty (LieSupermoduleEquiv affineA11Grading
      (a11IrredGrading lam₁ p₁) (a11IrredGrading lam₂ p₂)) ↔
      lam₁ = lam₂ ∧ p₁ = p₂ :=
  (nonempty_lieSupermoduleEquiv_iff_eq a11Triangular
    (a11Weight lam₁) (a11Weight lam₂) p₁ p₂).trans (by rw [a11Weight_inj])

/-- Canonical parity-shift isomorphism `L(λ; p₀ + 1) ≃ Π L(λ; p₀)` for $\widehat{A}(1,1)$. -/
noncomputable def a11IrredParityShiftEquiv (lam : Cartan) (p₀ : ZMod 2) :
    LieSupermoduleEquiv affineA11Grading
      (a11IrredGrading lam (p₀ + 1)) (parityShift (a11IrredGrading lam p₀)) :=
  superIrreducibleParityShiftEquiv a11Triangular (a11Weight lam) p₀

/-- Exponential Cartan weight valuation `μ ↦ exp(μ(affCartanEquiv u))` on `a11Triangular.H`. -/
noncomputable def a11WeightVal (u : Cartan) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) : ℂ :=
  cexp (mu (affCartanEquiv u))

@[simp, grind =] theorem a11WeightVal_zero (u : Cartan) : a11WeightVal u 0 = 1 := by
  simp [a11WeightVal]

@[simp, grind =] theorem a11WeightVal_a11Weight (u lam : Cartan) :
    a11WeightVal u (a11Weight lam) = cexp (bilinearForm lam u) := by
  simp [a11WeightVal]

/-- Untwisted `(±)` character (`sign = true` for `ch^{(+)}`, `sign = false` for `ch^{(-)}`) of a
graded `AffineA11Alg`-module `(M, ℳ)` evaluated at `u : Cartan`. -/
noncomputable def a11Char (sign : Bool) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] (u : Cartan) : ℂ :=
  signedCharacter a11Triangular ℳ sign (a11WeightVal u)

theorem a11Char_def (sign : Bool) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] (u : Cartan) :
    a11Char sign ℳ u = signedCharacter a11Triangular ℳ sign (a11WeightVal u) := (rfl)

/-- $w_0$-twisted `(±)` character `ch^{(±)tw}_M(u) = ch^{(±)}_M(w₀(u))`. -/
noncomputable def a11CharTw (sign : Bool) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] (u : Cartan) : ℂ :=
  a11Char sign ℳ (w0 u)

theorem a11CharTw_def (sign : Bool) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] (u : Cartan) :
    a11CharTw sign ℳ u = a11Char sign ℳ (w0 u) := (rfl)

/-- Trivial highest-weight $\widehat{A}(1,1)$-module `L(0; p₀)` has character `±1`. -/
theorem a11Char_irred_zero (sign : Bool) (p₀ : ZMod 2) (u : Cartan) :
    a11Char sign (a11IrredGrading 0 p₀) u = if sign ∨ p₀ = 0 then 1 else -1 := by
  have haux : ∀ (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ), mu = 0 →
      signedCharacter a11Triangular (superIrreducibleGrading a11Triangular mu p₀) sign
        (a11WeightVal u) = if sign ∨ p₀ = 0 then 1 else -1 := by
    intro mu hmu; subst hmu
    rw [signedCharacter_superIrreducible_zero, a11WeightVal_zero, mul_one]
  exact haux (a11Weight 0) a11Weight_zero

/-- Untwisted `(±)` Weyl--Kac denominator $\widehat{R}^{(\pm)}(\tau, z_1, z_2)$ of
$\widehat{A}(1,1) = \widehat{\mathfrak{psl}}(2\mid 2)$ (Cartan rank $2$, with net imaginary-root
factor $\prod_{n \ge 1}(1 - q^n)^2$):
- `sign = true` (`(+)`): $e^{\pi i \tau / 6} \eta(\tau)^4 \vartheta_{11}(\tau, z_1 + z_2)
  \vartheta_{11}(\tau, z_1 - z_2) / (\vartheta_{10}(\tau, z_1)^2 \vartheta_{10}(\tau, z_2)^2)$
- `sign = false` (`(-)`): $e^{\pi i \tau / 6} \eta(\tau)^4 \vartheta_{11}(\tau, z_1 + z_2)
  \vartheta_{11}(\tau, z_1 - z_2) / (\vartheta_{11}(\tau, z_1)^2 \vartheta_{11}(\tau, z_2)^2)$. -/
def a11Denom (sign : Bool) (τ z₁ z₂ : ℂ) : ℂ :=
  if sign then
    cexp (π * I * τ / 6) * η τ ^ 4 * jacobiTheta11 τ (z₁ + z₂) * jacobiTheta11 τ (z₁ - z₂) /
      (jacobiTheta10 τ z₁ ^ 2 * jacobiTheta10 τ z₂ ^ 2)
  else
    cexp (π * I * τ / 6) * η τ ^ 4 * jacobiTheta11 τ (z₁ + z₂) * jacobiTheta11 τ (z₁ - z₂) /
      (jacobiTheta11 τ z₁ ^ 2 * jacobiTheta11 τ z₂ ^ 2)

theorem a11Denom_def (sign : Bool) (τ z₁ z₂ : ℂ) :
    a11Denom sign τ z₁ z₂ =
      if sign then
        cexp (π * I * τ / 6) * η τ ^ 4 * jacobiTheta11 τ (z₁ + z₂) * jacobiTheta11 τ (z₁ - z₂) /
          (jacobiTheta10 τ z₁ ^ 2 * jacobiTheta10 τ z₂ ^ 2)
      else
        cexp (π * I * τ / 6) * η τ ^ 4 * jacobiTheta11 τ (z₁ + z₂) * jacobiTheta11 τ (z₁ - z₂) /
          (jacobiTheta11 τ z₁ ^ 2 * jacobiTheta11 τ z₂ ^ 2) := (rfl)

/-- $w_0$-twisted `(±)` Weyl--Kac denominator
$\widehat{R}^{(\pm)\mathrm{tw}}(\tau, z_1, z_2) =
\widehat{R}^{(\pm)}(\tau, -z_2 - \tau/2, -z_1 - \tau/2)$. -/
def a11DenomTw (sign : Bool) (τ z₁ z₂ : ℂ) : ℂ :=
  a11Denom sign τ (-z₂ - τ / 2) (-z₁ - τ / 2)

theorem a11DenomTw_def (sign : Bool) (τ z₁ z₂ : ℂ) :
    a11DenomTw sign τ z₁ z₂ = a11Denom sign τ (-z₂ - τ / 2) (-z₁ - τ / 2) := (rfl)

/-- Open Weyl--Kac convergence chamber `{(τ, z₁, z₂) | 0 < Im z₁ ∧ Im(z₁ + z₂) < 0 ∧
Im(z₁ - z₂) < Im τ}` on which $|e^{-\alpha_i(\mathrm{coord}(\tau, z_1, z_2, t))}| < 1$ for all
simple roots $\alpha_0, \alpha_1, \alpha_2, \alpha_3$. -/
def InWeylKacCone (τ z₁ z₂ : ℂ) : Prop :=
  0 < z₁.im ∧ z₁.im + z₂.im < 0 ∧ z₁.im - z₂.im < τ.im

theorem inWeylKacCone_iff (τ z₁ z₂ : ℂ) :
    InWeylKacCone τ z₁ z₂ ↔ 0 < z₁.im ∧ z₁.im + z₂.im < 0 ∧ z₁.im - z₂.im < τ.im := Iff.rfl

theorem InWeylKacCone.im_tau_pos {τ z₁ z₂ : ℂ} (h : InWeylKacCone τ z₁ z₂) : 0 < τ.im := by
  obtain ⟨h1, h2, h3⟩ := h; linarith

/-- $w_0$-twisted Weyl--Kac convergence chamber `InWeylKacCone τ (-z₂ - τ / 2) (-z₁ - τ / 2)`. -/
def InTwistedWeylKacCone (τ z₁ z₂ : ℂ) : Prop :=
  InWeylKacCone τ (-z₂ - τ / 2) (-z₁ - τ / 2)

theorem inTwistedWeylKacCone_iff (τ z₁ z₂ : ℂ) :
    InTwistedWeylKacCone τ z₁ z₂ ↔ InWeylKacCone τ (-z₂ - τ / 2) (-z₁ - τ / 2) := Iff.rfl

end PaperLib.Algebra.Lie.AffineA11
