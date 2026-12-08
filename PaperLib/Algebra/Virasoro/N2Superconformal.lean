module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Virasoro.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The $N = 2$ Superconformal Lie Superalgebra, Spectral Flow, and Unitary Primaries

Constructs the twisted $N = 2$ superconformal Lie superalgebra `LieSuperalgebra.N2Superconformal`
over a commutative `ℚ`-algebra `K` (`ν = 1 / 2` Neveu--Schwarz, `ν = 0` Ramond), its
`ZMod 2`-grading, Virasoro embedding, Schwimmer--Seiberg spectral flow, and NS unitarity theory.
-/

public section
namespace LieSuperalgebra

/-- The twisted $N = 2$ superconformal Lie superalgebra over `K` with twist parameter `ν : ℚ`. -/
@[ext]
structure N2Superconformal (K : Type*) [CommRing K] (ν : ℚ) where
  /-- Virasoro mode coefficients (`L_n`, `n ∈ ℤ`). -/
  lMode : ℤ →₀ K
  /-- `U(1)` current mode coefficients (`J_n`, `n ∈ ℤ`). -/
  jMode : ℤ →₀ K
  /-- Positive-charge supercurrent mode coefficients (`G^+_{n + ν}`, `n ∈ ℤ`). -/
  gPlusMode : ℤ →₀ K
  /-- Negative-charge supercurrent mode coefficients (`G^-_{n - ν}`, `n ∈ ℤ`). -/
  gMinusMode : ℤ →₀ K
  /-- Coefficient of the central element `C`. -/
  central : K

namespace N2Superconformal

/-! ### 1. Carrier, Module Structure, Generators, Basis, and `ZMod 2`-Grading -/
section LinearStructure
variable {K : Type*} [CommRing K] {ν : ℚ}

/-- Componentwise additive commutative group structure on `N2Superconformal K ν`. -/
noncomputable instance instAddCommGroup : AddCommGroup (N2Superconformal K ν) where
  zero := ⟨0, 0, 0, 0, 0⟩; neg x := ⟨-x.1, -x.2, -x.3, -x.4, -x.5⟩
  add x y := ⟨x.1 + y.1, x.2 + y.2, x.3 + y.3, x.4 + y.4, x.5 + y.5⟩
  sub x y := ⟨x.1 - y.1, x.2 - y.2, x.3 - y.3, x.4 - y.4, x.5 - y.5⟩
  nsmul n x := ⟨n • x.1, n • x.2, n • x.3, n • x.4, n • x.5⟩
  zsmul z x := ⟨z • x.1, z • x.2, z • x.3, z • x.4, z • x.5⟩
  add_assoc _ _ _ := by ext : 1 <;> exact add_assoc _ _ _
  zero_add _ := by ext : 1 <;> exact zero_add _
  add_zero _ := by ext : 1 <;> exact add_zero _
  nsmul_zero _ := by ext : 1 <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext : 1 <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext : 1 <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext : 1 <;> exact neg_add_cancel _
  add_comm _ _ := by ext : 1 <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext : 1 <;> exact sub_eq_add_neg _ _
/-- Inhabited instance on `N2Superconformal K ν`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (N2Superconformal K ν) := ⟨0⟩
/-- Componentwise `K`-module structure on `N2Superconformal K ν`. -/
noncomputable instance instModule : Module K (N2Superconformal K ν) where
  smul r x := ⟨r • x.1, r • x.2, r • x.3, r • x.4, r • x.5⟩
  one_smul _ := by ext : 1 <;> exact one_smul _ _
  mul_smul _ _ _ := by ext : 1 <;> exact mul_smul _ _ _
  smul_zero _ := by ext : 1 <;> exact smul_zero _
  smul_add _ _ _ := by ext : 1 <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext : 1 <;> exact add_smul _ _ _
  zero_smul _ := by ext : 1 <;> exact zero_smul K _

section Proj
variable {r : K} {x y : N2Superconformal K ν}
@[simp, grind =] theorem zero_lMode : (0 : N2Superconformal K ν).lMode = 0 := by rfl
@[simp, grind =] theorem zero_jMode : (0 : N2Superconformal K ν).jMode = 0 := by rfl
@[simp, grind =] theorem zero_gPlusMode : (0 : N2Superconformal K ν).gPlusMode = 0 := by rfl
@[simp, grind =] theorem zero_gMinusMode : (0 : N2Superconformal K ν).gMinusMode = 0 := by rfl
@[simp, grind =] theorem zero_central : (0 : N2Superconformal K ν).central = 0 := by rfl
@[simp, grind =] theorem add_lMode : (x + y).lMode = x.lMode + y.lMode := by rfl
@[simp, grind =] theorem add_jMode : (x + y).jMode = x.jMode + y.jMode := by rfl
@[simp, grind =] theorem add_gPlusMode :
    (x + y).gPlusMode = x.gPlusMode + y.gPlusMode := by rfl
@[simp, grind =] theorem add_gMinusMode : (x + y).gMinusMode = x.gMinusMode + y.gMinusMode := by rfl
@[simp, grind =] theorem add_central : (x + y).central = x.central + y.central := by rfl
@[simp, grind =] theorem neg_lMode : (-x).lMode = -x.lMode := by rfl
@[simp, grind =] theorem neg_jMode : (-x).jMode = -x.jMode := by rfl
@[simp, grind =] theorem neg_gPlusMode : (-x).gPlusMode = -x.gPlusMode := by rfl
@[simp, grind =] theorem neg_gMinusMode : (-x).gMinusMode = -x.gMinusMode := by rfl
@[simp, grind =] theorem neg_central : (-x).central = -x.central := by rfl
@[simp, grind =] theorem sub_lMode : (x - y).lMode = x.lMode - y.lMode := by rfl
@[simp, grind =] theorem sub_jMode : (x - y).jMode = x.jMode - y.jMode := by rfl
@[simp, grind =] theorem sub_gPlusMode : (x - y).gPlusMode = x.gPlusMode - y.gPlusMode := by rfl
@[simp, grind =] theorem sub_gMinusMode :
    (x - y).gMinusMode = x.gMinusMode - y.gMinusMode := by rfl
@[simp, grind =] theorem sub_central : (x - y).central = x.central - y.central := by rfl
@[simp, grind =] theorem smul_lMode : (r • x).lMode = r • x.lMode := by rfl
@[simp, grind =] theorem smul_jMode : (r • x).jMode = r • x.jMode := by rfl
@[simp, grind =] theorem smul_gPlusMode : (r • x).gPlusMode = r • x.gPlusMode := by rfl
@[simp, grind =] theorem smul_gMinusMode : (r • x).gMinusMode = r • x.gMinusMode := by rfl
@[simp, grind =] theorem smul_central : (r • x).central = r • x.central := by rfl
private lemma ite_lMode {p : Prop} [Decidable p] (a : N2Superconformal K ν) :
    (if p then a else 0).lMode = if p then a.lMode else 0 := by split_ifs <;> rfl
private lemma ite_jMode {p : Prop} [Decidable p] (a : N2Superconformal K ν) :
    (if p then a else 0).jMode = if p then a.jMode else 0 := by split_ifs <;> rfl
private lemma ite_gPlusMode {p : Prop} [Decidable p] (a : N2Superconformal K ν) :
    (if p then a else 0).gPlusMode = if p then a.gPlusMode else 0 := by split_ifs <;> rfl
private lemma ite_gMinusMode {p : Prop} [Decidable p] (a : N2Superconformal K ν) :
    (if p then a else 0).gMinusMode = if p then a.gMinusMode else 0 := by split_ifs <;> rfl
private lemma ite_central {p : Prop} [Decidable p] (a : N2Superconformal K ν) :
    (if p then a else 0).central = if p then a.central else 0 := by split_ifs <;> rfl
end Proj

variable (K ν)
/-- The `n`-th Virasoro mode generator `L_n` (`n ∈ ℤ`). -/
noncomputable def L (n : ℤ) : N2Superconformal K ν := ⟨Finsupp.single n 1, 0, 0, 0, 0⟩
theorem L_def (n : ℤ) : L K ν n = ⟨Finsupp.single n 1, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem L_lMode (n : ℤ) : (L K ν n).lMode = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem L_jMode (n : ℤ) : (L K ν n).jMode = 0 := by rfl
@[simp, grind =] theorem L_gPlusMode (n : ℤ) : (L K ν n).gPlusMode = 0 := by rfl
@[simp, grind =] theorem L_gMinusMode (n : ℤ) : (L K ν n).gMinusMode = 0 := by rfl
@[simp, grind =] theorem L_central (n : ℤ) : (L K ν n).central = 0 := by rfl
/-- The `n`-th $U(1)$ current mode generator `J_n` (`n ∈ ℤ`). -/
noncomputable def J (n : ℤ) : N2Superconformal K ν := ⟨0, Finsupp.single n 1, 0, 0, 0⟩
theorem J_def (n : ℤ) : J K ν n = ⟨0, Finsupp.single n 1, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem J_lMode (n : ℤ) : (J K ν n).lMode = 0 := by rfl
@[simp, grind =] theorem J_jMode (n : ℤ) : (J K ν n).jMode = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem J_gPlusMode (n : ℤ) : (J K ν n).gPlusMode = 0 := by rfl
@[simp, grind =] theorem J_gMinusMode (n : ℤ) : (J K ν n).gMinusMode = 0 := by rfl
@[simp, grind =] theorem J_central (n : ℤ) : (J K ν n).central = 0 := by rfl
/-- The positive-charge supercurrent mode generator `G^+_{n + ν}` (`n ∈ ℤ`). -/
noncomputable def gPlus (n : ℤ) : N2Superconformal K ν := ⟨0, 0, Finsupp.single n 1, 0, 0⟩
theorem gPlus_def (n : ℤ) : gPlus K ν n = ⟨0, 0, Finsupp.single n 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem gPlus_lMode (n : ℤ) : (gPlus K ν n).lMode = 0 := by rfl
@[simp, grind =] theorem gPlus_jMode (n : ℤ) : (gPlus K ν n).jMode = 0 := by rfl
@[simp, grind =] theorem gPlus_gPlusMode (n : ℤ) :
    (gPlus K ν n).gPlusMode = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem gPlus_gMinusMode (n : ℤ) : (gPlus K ν n).gMinusMode = 0 := by rfl
@[simp, grind =] theorem gPlus_central (n : ℤ) : (gPlus K ν n).central = 0 := by rfl
/-- The negative-charge supercurrent mode generator `G^-_{n - ν}` (`n ∈ ℤ`). -/
noncomputable def gMinus (n : ℤ) : N2Superconformal K ν := ⟨0, 0, 0, Finsupp.single n 1, 0⟩
theorem gMinus_def (n : ℤ) : gMinus K ν n = ⟨0, 0, 0, Finsupp.single n 1, 0⟩ := by rfl
@[simp, grind =] theorem gMinus_lMode (n : ℤ) : (gMinus K ν n).lMode = 0 := by rfl
@[simp, grind =] theorem gMinus_jMode (n : ℤ) : (gMinus K ν n).jMode = 0 := by rfl
@[simp, grind =] theorem gMinus_gPlusMode (n : ℤ) : (gMinus K ν n).gPlusMode = 0 := by rfl
@[simp, grind =] theorem gMinus_gMinusMode (n : ℤ) :
    (gMinus K ν n).gMinusMode = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem gMinus_central (n : ℤ) : (gMinus K ν n).central = 0 := by rfl
/-- The canonical central element `C` of `N2Superconformal K ν`. -/
noncomputable def C : N2Superconformal K ν := ⟨0, 0, 0, 0, 1⟩
theorem C_def : C K ν = ⟨0, 0, 0, 0, 1⟩ := by rfl
@[simp, grind =] theorem C_lMode : (C K ν).lMode = 0 := by rfl
@[simp, grind =] theorem C_jMode : (C K ν).jMode = 0 := by rfl
@[simp, grind =] theorem C_gPlusMode : (C K ν).gPlusMode = 0 := by rfl
@[simp, grind =] theorem C_gMinusMode : (C K ν).gMinusMode = 0 := by rfl
@[simp, grind =] theorem C_central : (C K ν).central = 1 := by rfl

private def fin4SumEquiv : ((ℤ ⊕ ℤ) ⊕ (ℤ ⊕ ℤ)) ⊕ Unit ≃ (Fin 4 × ℤ) ⊕ Unit where
  toFun | .inl (.inl (.inl n)) => .inl (0, n) | .inl (.inl (.inr n)) => .inl (1, n)
        | .inl (.inr (.inl n)) => .inl (2, n) | .inl (.inr (.inr n)) => .inl (3, n)
        | .inr u => .inr u
  invFun | .inl (0, n) => .inl (.inl (.inl n)) | .inl (1, n) => .inl (.inl (.inr n))
         | .inl (2, n) => .inl (.inr (.inl n)) | .inl (3, n) => .inl (.inr (.inr n))
         | .inr u => .inr u
  left_inv := by rintro (((_ | _) | (_ | _)) | _) <;> rfl
  right_inv := by rintro (⟨i, _⟩ | ⟨⟩); · { fin_cases i <;> rfl }; · rfl
private def tupleEquiv :
    ((((ℤ →₀ K) × (ℤ →₀ K)) × ((ℤ →₀ K) × (ℤ →₀ K))) × K) ≃ₗ[K] N2Superconformal K ν where
  toFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2⟩
  invFun x := (((x.1, x.2), (x.3, x.4)), x.5); left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Canonical `K`-basis of `N2Superconformal K ν` indexed by `(Fin 4 × ℤ) ⊕ Unit`. -/
noncomputable def basis : Module.Basis ((Fin 4 × ℤ) ⊕ Unit) K (N2Superconformal K ν) :=
  let bℤ := Finsupp.basisSingleOne (R := K) (ι := ℤ)
  ((((bℤ.prod bℤ).prod (bℤ.prod bℤ)).prod (Module.Basis.singleton Unit K)).reindex
    fin4SumEquiv).map (tupleEquiv K ν)
@[simp, grind =] theorem basis_L (n : ℤ) : basis K ν (.inl (0, n)) = L K ν n := by
  simp [basis, tupleEquiv, fin4SumEquiv, L_def]
@[simp, grind =] theorem basis_J (n : ℤ) : basis K ν (.inl (1, n)) = J K ν n := by
  simp [basis, tupleEquiv, fin4SumEquiv, J_def]
@[simp, grind =] theorem basis_gPlus (n : ℤ) : basis K ν (.inl (2, n)) = gPlus K ν n := by
  simp [basis, tupleEquiv, fin4SumEquiv, gPlus_def]
@[simp, grind =] theorem basis_gMinus (n : ℤ) : basis K ν (.inl (3, n)) = gMinus K ν n := by
  simp [basis, tupleEquiv, fin4SumEquiv, gMinus_def]
@[simp, grind =] theorem basis_C : basis K ν (.inr ()) = C K ν := by
  simp [basis, tupleEquiv, fin4SumEquiv, C_def]
@[simp, grind =] theorem basis_repr_L (x : N2Superconformal K ν) (n : ℤ) :
    (basis K ν).repr x (.inl (0, n)) = x.lMode n := by simp [basis, tupleEquiv, fin4SumEquiv]
@[simp, grind =] theorem basis_repr_J (x : N2Superconformal K ν) (n : ℤ) :
    (basis K ν).repr x (.inl (1, n)) = x.jMode n := by simp [basis, tupleEquiv, fin4SumEquiv]
@[simp, grind =] theorem basis_repr_gPlus (x : N2Superconformal K ν) (n : ℤ) :
    (basis K ν).repr x (.inl (2, n)) = x.gPlusMode n := by simp [basis, tupleEquiv, fin4SumEquiv]
@[simp, grind =] theorem basis_repr_gMinus (x : N2Superconformal K ν) (n : ℤ) :
    (basis K ν).repr x (.inl (3, n)) = x.gMinusMode n := by simp [basis, tupleEquiv, fin4SumEquiv]
@[simp, grind =] theorem basis_repr_C (x : N2Superconformal K ν) :
    (basis K ν).repr x (.inr ()) = x.central := by simp [basis, tupleEquiv, fin4SumEquiv]
/-- `N2Superconformal K ν` is a free `K`-module. -/
instance instModuleFree : Module.Free K (N2Superconformal K ν) := Module.Free.of_basis (basis K ν)
/-- `N2Superconformal K ν` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (N2Superconformal K ν) :=
  ⟨⟨C K ν, 0, fun h ↦ one_ne_zero (congrArg N2Superconformal.central h)⟩⟩
variable {K ν}
/-- Two `K`-linear maps out of `N2Superconformal K ν` agree if they agree on all generators. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : N2Superconformal K ν →ₗ[K] M} (hL : ∀ n : ℤ, f (L K ν n) = g (L K ν n))
    (hJ : ∀ n : ℤ, f (J K ν n) = g (J K ν n)) (hGp : ∀ n : ℤ, f (gPlus K ν n) = g (gPlus K ν n))
    (hGm : ∀ n : ℤ, f (gMinus K ν n) = g (gMinus K ν n)) (hC : f (C K ν) = g (C K ν)) :
    f = g := by
  apply (basis K ν).ext; rintro (⟨i, n⟩ | u) <;> try exact (by cases u; simpa using hC)
  fin_cases i <;> simp [hL, hJ, hGp, hGm]
end LinearStructure

section Grading
variable (K : Type*) [CommRing K] (ν : ℚ)
/-- The canonical `ZMod 2`-grading on `N2Superconformal K ν`. -/
noncomputable def grading (i : ZMod 2) : Submodule K (N2Superconformal K ν) :=
  if i = 0 then
    { carrier := {x | x.gPlusMode = 0 ∧ x.gMinusMode = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  else
    { carrier := {x | x.lMode = 0 ∧ x.jMode = 0 ∧ x.central = 0}, zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun hx hy ↦
        ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
      smul_mem' := fun _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩ }
@[simp, grind =] theorem mem_grading_zero_iff {x : N2Superconformal K ν} :
    x ∈ grading K ν 0 ↔ x.gPlusMode = 0 ∧ x.gMinusMode = 0 := by
  change x ∈ (if (0 : ZMod 2) = 0 then _ else _) ↔ _; simp
@[simp, grind =] theorem mem_grading_one_iff {x : N2Superconformal K ν} :
    x ∈ grading K ν 1 ↔ x.lMode = 0 ∧ x.jMode = 0 ∧ x.central = 0 := by
  change x ∈ (if (1 : ZMod 2) = 0 then _ else _) ↔ _; simp
theorem L_mem_grading_zero (n : ℤ) : L K ν n ∈ grading K ν 0 := by simp
theorem J_mem_grading_zero (n : ℤ) : J K ν n ∈ grading K ν 0 := by simp
theorem C_mem_grading_zero : C K ν ∈ grading K ν 0 := by simp
theorem gPlus_mem_grading_one (n : ℤ) : gPlus K ν n ∈ grading K ν 1 := by simp
theorem gMinus_mem_grading_one (n : ℤ) : gMinus K ν n ∈ grading K ν 1 := by simp

/-- Internal `ZMod 2` direct-sum decomposition of `N2Superconformal K ν`. -/
noncomputable instance instDecompositionGrading : DirectSum.Decomposition (grading K ν) :=
  let p0 : N2Superconformal K ν →ₗ[K] ↥(grading K ν 0) :=
    ⟨⟨fun x ↦ ⟨⟨x.1, x.2, 0, 0, x.5⟩, by simp⟩, fun _ _ ↦ Subtype.ext (by ext : 1 <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext : 1 <;> simp)⟩
  let p1 : N2Superconformal K ν →ₗ[K] ↥(grading K ν 1) :=
    ⟨⟨fun x ↦ ⟨⟨0, 0, x.3, x.4, 0⟩, by simp⟩, fun _ _ ↦ Subtype.ext (by ext : 1 <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext : 1 <;> simp)⟩
  DirectSum.Decomposition.ofLinearMap (grading K ν)
    ((DirectSum.lof K _ _ 0).comp p0 + (DirectSum.lof K _ _ 1).comp p1)
    (LinearMap.ext fun x ↦ by ext : 1 <;> simp [p0, p1])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hy := (mem_grading_zero_iff K ν).mp y.2
        simp [show p0 y.1 = y from Subtype.ext (by ext : 1 <;> simp [p0, hy.1, hy.2]),
          show p1 y.1 = 0 from Subtype.ext (by ext : 1 <;> simp [p1, hy.1, hy.2])]
      · have hy := (mem_grading_one_iff K ν).mp y.2
        simp [show p0 y.1 = 0 from Subtype.ext (by ext : 1 <;> simp [p0, hy.1, hy.2.1, hy.2.2]),
          show p1 y.1 = y from Subtype.ext (by ext : 1 <;> simp [p1, hy.1, hy.2.1, hy.2.2])])

private lemma proj_split (x : N2Superconformal K ν) (i : ZMod 2) :
    Superalgebra.proj (grading K ν) i x =
      Superalgebra.proj (grading K ν) i ⟨x.1, x.2, 0, 0, x.5⟩ +
        Superalgebra.proj (grading K ν) i ⟨0, 0, x.3, x.4, 0⟩ := by
  rw [← map_add]; congr 1; ext : 1 <;> simp
@[simp, grind =] theorem proj_grading_zero (x : N2Superconformal K ν) :
    Superalgebra.proj (grading K ν) 0 x = ⟨x.lMode, x.jMode, 0, 0, x.central⟩ := by
  rw [proj_split, Superalgebra.proj_of_mem_same _ (by simp),
    Superalgebra.proj_of_mem_ne _ (by simp : (⟨0, 0, x.3, x.4, 0⟩ : _) ∈ grading K ν 1)
      (by decide), add_zero]
@[simp, grind =] theorem proj_grading_one (x : N2Superconformal K ν) :
    Superalgebra.proj (grading K ν) 1 x = ⟨0, 0, x.gPlusMode, x.gMinusMode, 0⟩ := by
  rw [proj_split, Superalgebra.proj_of_mem_ne _
      (by simp : (⟨x.1, x.2, 0, 0, x.5⟩ : _) ∈ grading K ν 0) (by decide),
    Superalgebra.proj_of_mem_same _ (by simp), zero_add]

private lemma sum_smul_eq_of_single (f : ℤ →₀ K) (g : ℤ → N2Superconformal K ν)
    (φ : (ℤ →₀ K) →ₗ[K] N2Superconformal K ν) (hφ : ∀ n, φ (Finsupp.single n 1) = g n) :
    f.sum (fun n r ↦ r • g n) = φ f := by
  calc f.sum (fun n r ↦ r • g n)
      = ∑ n ∈ f.support, φ (Finsupp.single n (f n)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only
        rw [← hφ n, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    _ = φ (∑ n ∈ f.support, Finsupp.single n (f n)) := (map_sum φ _ _).symm
    _ = φ f := congrArg φ (Finsupp.sum_single f)

/-- Every element of `N2Superconformal K ν` decomposes as a finite `K`-linear combination of the
generators `L_n`, `J_n`, `G^+_{n + ν}`, `G^-_{n - ν}`, and `C`. -/
theorem eq_sum_generators (x : N2Superconformal K ν) :
    x = x.lMode.sum (fun n r ↦ r • L K ν n) + x.jMode.sum (fun n r ↦ r • J K ν n) +
      x.gPlusMode.sum (fun n r ↦ r • gPlus K ν n) +
      x.gMinusMode.sum (fun n r ↦ r • gMinus K ν n) + x.central • C K ν := by
  let φL : (ℤ →₀ K) →ₗ[K] N2Superconformal K ν :=
    { toFun := fun f ↦ ⟨f, 0, 0, 0, 0⟩
      map_add' := fun _ _ ↦ N2Superconformal.ext rfl (by simp) (by simp) (by simp) (by simp)
      map_smul' := fun _ _ ↦ N2Superconformal.ext rfl (by simp) (by simp) (by simp) (by simp) }
  let φJ : (ℤ →₀ K) →ₗ[K] N2Superconformal K ν :=
    { toFun := fun f ↦ ⟨0, f, 0, 0, 0⟩
      map_add' := fun _ _ ↦ N2Superconformal.ext (by simp) rfl (by simp) (by simp) (by simp)
      map_smul' := fun _ _ ↦ N2Superconformal.ext (by simp) rfl (by simp) (by simp) (by simp) }
  let φGp : (ℤ →₀ K) →ₗ[K] N2Superconformal K ν :=
    { toFun := fun f ↦ ⟨0, 0, f, 0, 0⟩
      map_add' := fun _ _ ↦ N2Superconformal.ext (by simp) (by simp) rfl (by simp) (by simp)
      map_smul' := fun _ _ ↦ N2Superconformal.ext (by simp) (by simp) rfl (by simp) (by simp) }
  let φGm : (ℤ →₀ K) →ₗ[K] N2Superconformal K ν :=
    { toFun := fun f ↦ ⟨0, 0, 0, f, 0⟩
      map_add' := fun _ _ ↦ N2Superconformal.ext (by simp) (by simp) (by simp) rfl (by simp)
      map_smul' := fun _ _ ↦ N2Superconformal.ext (by simp) (by simp) (by simp) rfl (by simp) }
  rw [sum_smul_eq_of_single K ν x.lMode (L K ν) φL (fun _ ↦ rfl),
    sum_smul_eq_of_single K ν x.jMode (J K ν) φJ (fun _ ↦ rfl),
    sum_smul_eq_of_single K ν x.gPlusMode (gPlus K ν) φGp (fun _ ↦ rfl),
    sum_smul_eq_of_single K ν x.gMinusMode (gMinus K ν) φGm (fun _ ↦ rfl)]
  exact N2Superconformal.ext (by simp [φL, φJ, φGp, φGm]) (by simp [φL, φJ, φGp, φGm])
    (by simp [φL, φJ, φGp, φGm]) (by simp [φL, φJ, φGp, φGm]) (by simp [φL, φJ, φGp, φGm])


private lemma sum_smul_mem_span
    {S : Set (N2Superconformal K ν)} {f : ℤ →₀ K} {g : ℤ → N2Superconformal K ν}
    (hg : ∀ n, g n ∈ S) : f.sum (fun n r ↦ r • g n) ∈ Submodule.span K S :=
  Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hg n))
/-- The even piece `grading K ν 0` is the `K`-linear span of `{L_n} ∪ {J_n} ∪ {C}`. -/
theorem grading_zero_eq_span :
    grading K ν 0 = Submodule.span K (Set.range (L K ν) ∪ Set.range (J K ν) ∪ {C K ν}) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases (mem_grading_zero_iff K ν).mp hx with ⟨h1, h2⟩
    rw [eq_sum_generators K ν x, h1, h2, Finsupp.sum_zero_index, Finsupp.sum_zero_index,
      add_zero, add_zero]
    exact add_mem
      (add_mem (sum_smul_mem_span K ν (by simp)) (sum_smul_mem_span K ν (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro _ ((⟨n, rfl⟩ | ⟨n, rfl⟩) | rfl) <;> simp
/-- The odd piece `grading K ν 1` is the `K`-linear span of `{G^+_{n + ν}} ∪ {G^-_{n - ν}}`. -/
theorem grading_one_eq_span :
    grading K ν 1 = Submodule.span K (Set.range (gPlus K ν) ∪ Set.range (gMinus K ν)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases (mem_grading_one_iff K ν).mp hx with ⟨h1, h2, h3⟩
    rw [eq_sum_generators K ν x, h1, h2, h3, Finsupp.sum_zero_index, Finsupp.sum_zero_index,
      zero_smul, add_zero, zero_add, zero_add]
    exact add_mem (sum_smul_mem_span K ν (by simp)) (sum_smul_mem_span K ν (by simp))
  · rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> simp
end Grading

/-! ### 2. Lie Superalgebra Structure and Virasoro Embedding -/
section LieSuperalgebraStructure
private noncomputable def gen (K : Type*) [CommRing K] (ν : ℚ) (i : Fin 4) (n : ℤ) :
    N2Superconformal K ν :=
  match i.1 with | 0 => L K ν n | 1 => J K ν n | 2 => gPlus K ν n | _ => gMinus K ν n
private def genParity (i : Fin 4) : ZMod 2 := if i.1 < 2 then 0 else 1
private lemma basis_inl_eq (K : Type*) [CommRing K] (ν : ℚ) (i : Fin 4) (n : ℤ) :
    basis K ν (.inl (i, n)) = gen K ν i n := by fin_cases i <;> simp [gen]
private lemma gen_mem_grading (K : Type*) [CommRing K] (ν : ℚ) (i : Fin 4) (n : ℤ) :
    gen K ν i n ∈ grading K ν (genParity i) := by fin_cases i <;> simp [gen, genParity]

private lemma on_grading_generators {K : Type*} [CommRing K] {ν : ℚ}
    {P : N2Superconformal K ν → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) x, P x → P (r • x)) {i : ZMod 2} (hC : i = 0 → P (C K ν))
    (hgen : ∀ a : Fin 4, genParity a = i → ∀ n : ℤ, P (gen K ν a n))
    {x : N2Superconformal K ν} (hx : x ∈ grading K ν i) : P x := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [grading_zero_eq_span] at hx; refine Submodule.span_induction ?_ h0
      (fun _ _ _ _ ↦ hadd _ _) (fun r _ _ ↦ hsmul r _) hx
    rintro _ ((⟨n, rfl⟩ | ⟨n, rfl⟩) | rfl); exacts [hgen 0 rfl n, hgen 1 rfl n, hC rfl]
  · rw [grading_one_eq_span] at hx; refine Submodule.span_induction ?_ h0
      (fun _ _ _ _ ↦ hadd _ _) (fun r _ _ ↦ hsmul r _) hx
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩); exacts [hgen 2 rfl n, hgen 3 rfl n]

private lemma grading_bilinear_eq {K M : Type*} [CommRing K] [AddCommMonoid M] [Module K M]
    {ν : ℚ} (φ ψ : N2Superconformal K ν →ₗ[K] N2Superconformal K ν →ₗ[K] M)
    {i j : ZMod 2} (hCL : i = 0 → ∀ y, φ (C K ν) y = ψ (C K ν) y)
    (hCR : j = 0 → ∀ x, φ x (C K ν) = ψ x (C K ν))
    (hgen : ∀ a b : Fin 4, genParity a = i → genParity b = j →
      ∀ m n : ℤ, φ (gen K ν a m) (gen K ν b n) = ψ (gen K ν a m) (gen K ν b n))
    {x y : N2Superconformal K ν} (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j) :
    φ x y = ψ x y :=
  on_grading_generators (P := fun u ↦ φ u y = ψ u y) (by simp)
    (fun _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ h ↦ by simp [h]) (fun hi ↦ hCL hi y)
    (fun a ha m ↦ on_grading_generators (P := fun v ↦ φ (gen K ν a m) v = ψ (gen K ν a m) v)
      (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ h ↦ by simp [h])
      (fun hj ↦ hCR hj _) (fun b hb n ↦ hgen a b ha hb m n) hy) hx

variable (K : Type*) [CommRing K] [Algebra ℚ K] (ν : ℚ)

private noncomputable def modeBracket (i : Fin 4) (m : ℤ) (j : Fin 4) (n : ℤ) :
    N2Superconformal K ν :=
  match i.1, j.1 with
  | 0, 0 => (m - n) • L K ν (m + n) +
      if m + n = 0 then algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 12) • C K ν else 0
  | 0, 1 => (-n) • J K ν (m + n) | 1, 0 => m • J K ν (m + n)
  | 1, 1 => if m + n = 0 then algebraMap ℚ K ((m : ℚ) / 3) • C K ν else 0
  | 0, 2 => algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) + ν)) • gPlus K ν (m + n)
  | 2, 0 => -(algebraMap ℚ K ((n : ℚ) / 2 - ((m : ℚ) + ν)) • gPlus K ν (n + m))
  | 0, 3 => algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) - ν)) • gMinus K ν (m + n)
  | 3, 0 => -(algebraMap ℚ K ((n : ℚ) / 2 - ((m : ℚ) - ν)) • gMinus K ν (n + m))
  | 1, 2 => gPlus K ν (m + n) | 2, 1 => -gPlus K ν (n + m)
  | 1, 3 => -gMinus K ν (m + n) | 3, 1 => gMinus K ν (n + m)
  | 2, 3 => (2 : ℤ) • L K ν (m + n) +
      algebraMap ℚ K (((m : ℚ) + ν) - ((n : ℚ) - ν)) • J K ν (m + n) +
      if m + n = 0 then algebraMap ℚ K ((((m : ℚ) + ν) ^ 2 - 1 / 4) / 3) • C K ν else 0
  | 3, 2 => (2 : ℤ) • L K ν (n + m) +
      algebraMap ℚ K (((n : ℚ) + ν) - ((m : ℚ) - ν)) • J K ν (n + m) +
      if n + m = 0 then algebraMap ℚ K ((((n : ℚ) + ν) ^ 2 - 1 / 4) / 3) • C K ν else 0
  | _, _ => 0

/-- The $N = 2$ superconformal bracket as a `K`-bilinear map on `N2Superconformal K ν`. -/
noncomputable def superbracket :
    N2Superconformal K ν →ₗ[K] N2Superconformal K ν →ₗ[K] N2Superconformal K ν :=
  (basis K ν).constr K fun a ↦ (basis K ν).constr K fun b ↦
    match a, b with | .inl (i, m), .inl (j, n) => modeBracket K ν i m j n | _, _ => 0

private lemma superbracket_basis (a b : (Fin 4 × ℤ) ⊕ Unit) :
    superbracket K ν (basis K ν a) (basis K ν b) =
      match a, b with | .inl (i, m), .inl (j, n) => modeBracket K ν i m j n | _, _ => 0 := by
  simp [superbracket]
private lemma sb_gen (i j : Fin 4) (m n : ℤ) :
    superbracket K ν (gen K ν i m) (gen K ν j n) = modeBracket K ν i m j n := by
  rw [← basis_inl_eq, ← basis_inl_eq, superbracket_basis]
private lemma superbracket_C_left (x : N2Superconformal K ν) : superbracket K ν (C K ν) x = 0 :=
  LinearMap.congr_fun (show superbracket K ν (C K ν) = 0 by
    rw [← basis_C K ν]; exact (basis K ν).ext fun _ ↦ by rw [superbracket_basis]; rfl) x
private lemma superbracket_C_right (x : N2Superconformal K ν) : superbracket K ν x (C K ν) = 0 :=
  LinearMap.congr_fun (show (superbracket K ν).flip (C K ν) = 0 by
    rw [← basis_C K ν]; refine (basis K ν).ext fun a ↦ ?_
    rw [LinearMap.flip_apply, superbracket_basis, LinearMap.zero_apply]
    rcases a with _ | ⟨⟩ <;> rfl) x
private lemma zsmul_rat (z : ℤ) (x : N2Superconformal K ν) :
    z • x = algebraMap ℚ K (z : ℚ) • x := by
  rw [← Int.cast_smul_eq_zsmul K, ← map_intCast (algebraMap ℚ K)]

private lemma sb_L_L (m n : ℤ) : superbracket K ν (L K ν m) (L K ν n) = (m - n) • L K ν (m + n) +
    if m + n = 0 then algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 12) • C K ν else 0 := sb_gen K ν 0 0 m n
private lemma sb_L_J (m n : ℤ) :
    superbracket K ν (L K ν m) (J K ν n) = (-n) • J K ν (m + n) := sb_gen K ν 0 1 m n
private lemma sb_J_L (m n : ℤ) :
    superbracket K ν (J K ν m) (L K ν n) = m • J K ν (m + n) := sb_gen K ν 1 0 m n
private lemma sb_J_J (m n : ℤ) : superbracket K ν (J K ν m) (J K ν n) =
    if m + n = 0 then algebraMap ℚ K ((m : ℚ) / 3) • C K ν else 0 := sb_gen K ν 1 1 m n
private lemma sb_L_gp (m n : ℤ) : superbracket K ν (L K ν m) (gPlus K ν n) =
    algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) + ν)) • gPlus K ν (m + n) := sb_gen K ν 0 2 m n
private lemma sb_gp_L (n m : ℤ) : superbracket K ν (gPlus K ν n) (L K ν m) =
    -(algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) + ν)) • gPlus K ν (m + n)) := sb_gen K ν 2 0 n m
private lemma sb_L_gm (m n : ℤ) : superbracket K ν (L K ν m) (gMinus K ν n) =
    algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) - ν)) • gMinus K ν (m + n) := sb_gen K ν 0 3 m n
private lemma sb_gm_L (n m : ℤ) : superbracket K ν (gMinus K ν n) (L K ν m) =
    -(algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) - ν)) • gMinus K ν (m + n)) := sb_gen K ν 3 0 n m
private lemma sb_J_gp (m n : ℤ) :
    superbracket K ν (J K ν m) (gPlus K ν n) = gPlus K ν (m + n) := sb_gen K ν 1 2 m n
private lemma sb_gp_J (n m : ℤ) :
    superbracket K ν (gPlus K ν n) (J K ν m) = -gPlus K ν (m + n) := sb_gen K ν 2 1 n m
private lemma sb_J_gm (m n : ℤ) :
    superbracket K ν (J K ν m) (gMinus K ν n) = -gMinus K ν (m + n) := sb_gen K ν 1 3 m n
private lemma sb_gm_J (n m : ℤ) :
    superbracket K ν (gMinus K ν n) (J K ν m) = gMinus K ν (m + n) := sb_gen K ν 3 1 n m
private lemma sb_gp_gp (m n : ℤ) :
    superbracket K ν (gPlus K ν m) (gPlus K ν n) = 0 := sb_gen K ν 2 2 m n
private lemma sb_gm_gm (m n : ℤ) :
    superbracket K ν (gMinus K ν m) (gMinus K ν n) = 0 := sb_gen K ν 3 3 m n
private lemma sb_gp_gm (m n : ℤ) : superbracket K ν (gPlus K ν m) (gMinus K ν n) =
    (2 : ℤ) • L K ν (m + n) + algebraMap ℚ K (((m : ℚ) + ν) - ((n : ℚ) - ν)) • J K ν (m + n) +
      if m + n = 0 then algebraMap ℚ K ((((m : ℚ) + ν) ^ 2 - 1 / 4) / 3) • C K ν else 0 :=
  sb_gen K ν 2 3 m n

private lemma superbracket_mem_grading {i j : ZMod 2} {x y : N2Superconformal K ν}
    (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j) :
    superbracket K ν x y ∈ grading K ν (i + j) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine on_grading_generators (P := fun u ↦ superbracket K ν u y ∈ grading K ν (i + j))
    (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply]; exact add_mem h1 h2)
    (fun _ _ h ↦ by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h)
    (fun _ ↦ by rw [superbracket_C_left]; exact zero_mem _) (fun a ha m ↦ ?_) hx
  refine on_grading_generators (P := fun v ↦ superbracket K ν (gen K ν a m) v ∈ grading K ν (i + j))
    (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add]; exact add_mem h1 h2)
    (fun _ _ h ↦ by simp only [map_smul]; exact Submodule.smul_mem _ _ h)
    (fun _ ↦ by rw [superbracket_C_right]; exact zero_mem _) (fun b hb n ↦ ?_) hy
  subst ha hb; rw [sb_gen]; fin_cases a <;> fin_cases b <;> dsimp [modeBracket, genParity] <;>
    simp only [h11, zsmul_rat] <;> (try split_ifs) <;> simp

private lemma superbracket_skew {i j : ZMod 2} {x y : N2Superconformal K ν}
    (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j) :
    superbracket K ν x y = -(Superalgebra.koszulSign i j • superbracket K ν y x) := by
  refine grading_bilinear_eq (superbracket K ν)
    (-(Superalgebra.koszulSign i j • (superbracket K ν).flip))
    (fun _ _ ↦ by simp [superbracket_C_left, superbracket_C_right])
    (fun _ _ ↦ by simp [superbracket_C_left, superbracket_C_right]) (fun a b ha hb m n ↦ ?_) hx hy
  subst ha hb; simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.flip_apply, sb_gen]
  have hC (f : ℚ → ℚ) (hf : ∀ q : ℚ, f (-q) = -f q) :
      (if m + n = 0 then algebraMap ℚ K (f m) • C K ν else 0) =
        -(if n + m = 0 then algebraMap ℚ K (f n) • C K ν else 0) := by
    by_cases h1 : m + n = 0
    · have h2 : n + m = 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [show n = -m by omega, Int.cast_neg, hf, map_neg, neg_smul, neg_neg]
    · have h2 : n + m ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, neg_zero]
  fin_cases a <;> fin_cases b <;> dsimp [modeBracket, genParity] <;>
    simp only [Superalgebra.koszulSign_zero_left, Superalgebra.koszulSign_zero_right,
      Superalgebra.koszulSign_one_one, one_smul, Units.neg_smul, neg_neg, neg_zero]
  · rw [neg_add]; congr 1
    · rw [add_comm m n, ← neg_smul, neg_sub]
    · exact hC (fun q ↦ (q ^ 3 - q) / 12) (fun q ↦ by ring)
  · rw [add_comm m n, neg_smul]
  · rw [add_comm m n, neg_smul, neg_neg]
  · exact hC (fun q ↦ q / 3) (fun q ↦ by ring)

private lemma jacobi_swap_left {i j : ZMod 2} {x y z : N2Superconformal K ν}
    (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j)
    (h : superbracket K ν x (superbracket K ν y z) =
      superbracket K ν (superbracket K ν x y) z +
        Superalgebra.koszulSign i j • superbracket K ν y (superbracket K ν x z)) :
    superbracket K ν y (superbracket K ν x z) =
      superbracket K ν (superbracket K ν y x) z +
        Superalgebra.koszulSign j i • superbracket K ν x (superbracket K ν y z) := by
  have sl (u : ℤˣ) (a b : N2Superconformal K ν) :
      superbracket K ν (u • a) b = u • superbracket K ν a b := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h1 := congrArg (fun w ↦ Superalgebra.koszulSign i j • w) h
  simp only [smul_add, smul_smul, Superalgebra.koszulSign_mul_self, one_smul] at h1
  rw [superbracket_skew K ν hy hx, map_neg, LinearMap.neg_apply, sl,
    Superalgebra.koszulSign_comm j i, h1]
  rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hs | hs <;> simp [hs]

private lemma jacobi_cycle {i j k : ZMod 2} {x y z : N2Superconformal K ν}
    (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j) (hz : z ∈ grading K ν k)
    (h : superbracket K ν x (superbracket K ν y z) =
      superbracket K ν (superbracket K ν x y) z +
        Superalgebra.koszulSign i j • superbracket K ν y (superbracket K ν x z)) :
    superbracket K ν y (superbracket K ν z x) =
      superbracket K ν (superbracket K ν y z) x +
        Superalgebra.koszulSign j k • superbracket K ν z (superbracket K ν y x) := by
  have sr (u : ℤˣ) (a b : N2Superconformal K ν) :
      superbracket K ν a (u • b) = u • superbracket K ν a b := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hs : ∀ a b c : ZMod 2, let s := Superalgebra.koszulSign a b * Superalgebra.koszulSign a c
      (-s) * Superalgebra.koszulSign a (b + c) = -1 ∧
      (-s) * (Superalgebra.koszulSign (a + b) c * Superalgebra.koszulSign a b) =
        -(Superalgebra.koszulSign b c) ∧
      (-s) * (Superalgebra.koszulSign a b * Superalgebra.koszulSign a c) = -1 := by decide
  rw [superbracket_skew K ν hx (superbracket_mem_grading K ν hy hz),
    superbracket_skew K ν (superbracket_mem_grading K ν hx hy) hz, superbracket_skew K ν hx hy,
    map_neg, sr, smul_neg, neg_neg, smul_smul, superbracket_skew K ν hx hz, map_neg, sr, smul_neg,
    smul_smul] at h
  have h4 := congrArg (fun w ↦ (-(Superalgebra.koszulSign i j * Superalgebra.koszulSign i k)) • w) h
  simp only [smul_neg, smul_add, smul_smul, (hs i j k).1, (hs i j k).2.1, (hs i j k).2.2,
    Units.neg_smul, one_smul, neg_neg] at h4; rw [h4]; abel

private lemma sb_ite_C_L (p : Prop) [Decidable p] (q : ℚ) (w : N2Superconformal K ν) :
    superbracket K ν (if p then algebraMap ℚ K q • C K ν else 0) w = 0 := by
  split_ifs <;> simp [superbracket_C_left]
private lemma sb_ite_C_R (p : Prop) [Decidable p] (q : ℚ) (w : N2Superconformal K ν) :
    superbracket K ν w (if p then algebraMap ℚ K q • C K ν else 0) = 0 := by
  split_ifs <;> simp [superbracket_C_right]
private lemma smul_ite_C (a : ℚ) (p : Prop) [Decidable p] (q : ℚ) :
    algebraMap ℚ K a • (if p then algebraMap ℚ K q • C K ν else 0) =
      if p then algebraMap ℚ K (a * q) • C K ν else 0 := by
  split_ifs <;> simp [smul_smul, ← map_mul]
private lemma ite_C_add (p : Prop) [Decidable p] (a b : ℚ) :
    (if p then algebraMap ℚ K a • C K ν else 0) +
        (if p then algebraMap ℚ K b • C K ν else 0) =
      if p then algebraMap ℚ K (a + b) • C K ν else 0 := by
  split_ifs <;> simp [← add_smul, ← map_add]
private lemma ite_C_congr {p : Prop} [Decidable p] {a b : ℚ} (h : p → a = b) :
    (if p then algebraMap ℚ K a • C K ν else 0) =
      if p then algebraMap ℚ K b • C K ν else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; rw [h hp]
  · simp only [hp, ↓reduceIte]

private lemma jacobi_L_L_eigen (X : ℤ → N2Superconformal K ν) (α β : ℚ)
    (hL : ∀ a b : ℤ,
      superbracket K ν (L K ν a) (X b) = algebraMap ℚ K (α * a - b - β) • X (a + b))
    (m n l : ℤ) :
    superbracket K ν (L K ν m) (superbracket K ν (L K ν n) (X l)) =
      superbracket K ν (superbracket K ν (L K ν m) (L K ν n)) (X l) +
        superbracket K ν (L K ν n) (superbracket K ν (L K ν m) (X l)) := by
  rw [hL n l, hL m l, sb_L_L, map_add, LinearMap.add_apply, sb_ite_C_L, add_zero, zsmul_rat]
  simp only [map_smul, LinearMap.smul_apply, hL m (n + l), hL (m + n) l, hL n (m + l), smul_smul,
    show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega]
  simp only [← map_mul, ← add_smul, ← map_add]; congr 2; push_cast; ring

private lemma jacobi_L_J_eigen (X : ℤ → N2Superconformal K ν) (α β s : ℚ)
    (hL : ∀ a b : ℤ,
      superbracket K ν (L K ν a) (X b) = algebraMap ℚ K (α * a - b - β) • X (a + b))
    (hJ : ∀ a b : ℤ, superbracket K ν (J K ν a) (X b) = algebraMap ℚ K s • X (a + b))
    (m n l : ℤ) :
    superbracket K ν (L K ν m) (superbracket K ν (J K ν n) (X l)) =
      superbracket K ν (superbracket K ν (L K ν m) (J K ν n)) (X l) +
        superbracket K ν (J K ν n) (superbracket K ν (L K ν m) (X l)) := by
  rw [hJ n l, hL m l, sb_L_J, zsmul_rat]
  simp only [map_smul, LinearMap.smul_apply, hL m (n + l), hJ (m + n) l, hJ n (m + l), smul_smul,
    show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega]
  simp only [← map_mul, ← add_smul, ← map_add]; congr 2; push_cast; ring

private lemma jacobi_gen_ordered (i j k : Fin 4) (hij : i ≤ j) (hjk : j ≤ k) (m n l : ℤ) :
    superbracket K ν (gen K ν i m) (superbracket K ν (gen K ν j n) (gen K ν k l)) =
      superbracket K ν (superbracket K ν (gen K ν i m) (gen K ν j n)) (gen K ν k l) +
        Superalgebra.koszulSign (genParity i) (genParity j) •
          superbracket K ν (gen K ν j n) (superbracket K ν (gen K ν i m) (gen K ν k l)) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    fin_cases k <;> (try exact absurd hjk (by decide)) <;> dsimp [gen, genParity] <;>
    simp only [Superalgebra.koszulSign_zero_left, Superalgebra.koszulSign_one_one, one_smul] <;>
    (try (simp [sb_L_gp, sb_L_gm, sb_J_J, sb_J_gp, sb_J_gm, sb_gp_gp, sb_gm_gm, sb_ite_C_L,
      sb_ite_C_R, show n + (m + l) = m + (n + l) by omega]; done))
  · simp only [sb_L_L, LinearMap.map_add, LinearMap.add_apply, sb_ite_C_L, sb_ite_C_R, add_zero,
      zsmul_rat, LinearMap.map_smul, LinearMap.smul_apply, smul_add, smul_ite_C,
      show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega]
    rw [add_add_add_comm]
    congr 1
    · simp only [smul_smul, ← map_mul, ← add_smul, ← map_add]; congr 2; push_cast; ring
    · rw [ite_C_add]; refine ite_C_congr K ν fun hsum ↦ ?_
      have hl : (l : ℚ) = -m - n := by exact_mod_cast (show l = -m - n by omega)
      push_cast; rw [hl]; ring
  · exact jacobi_L_L_eigen K ν (J K ν) 0 0
      (fun a b ↦ by rw [sb_L_J, zsmul_rat]; congr 2; push_cast; ring) m n l
  · exact jacobi_L_L_eigen K ν (gPlus K ν) (1 / 2) ν (fun a b ↦ by rw [sb_L_gp]; congr 2; ring)
      m n l
  · exact jacobi_L_L_eigen K ν (gMinus K ν) (1 / 2) (-ν)
      (fun a b ↦ by rw [sb_L_gm]; congr 2; ring) m n l
  · simp only [sb_J_J, sb_L_J, sb_ite_C_R, zsmul_rat, LinearMap.map_smul, LinearMap.smul_apply,
      smul_ite_C, show m + n + l = n + (m + l) by omega, ite_C_add]
    symm; trans (if n + (m + l) = 0 then algebraMap ℚ K 0 • C K ν else 0)
    · refine ite_C_congr K ν fun hsum ↦ ?_
      have hm : (m : ℚ) = -n - l := by exact_mod_cast (show m = -n - l by omega)
      push_cast; rw [hm]; ring
    · simp only [map_zero, zero_smul, ite_self]
  · exact jacobi_L_J_eigen K ν (gPlus K ν) (1 / 2) ν 1
      (fun a b ↦ by rw [sb_L_gp]; congr 2; ring) (fun a b ↦ by rw [sb_J_gp, map_one, one_smul])
      m n l
  · exact jacobi_L_J_eigen K ν (gMinus K ν) (1 / 2) (-ν) (-1)
      (fun a b ↦ by rw [sb_L_gm]; congr 2; ring)
      (fun a b ↦ by rw [sb_J_gm, map_neg, map_one, neg_one_smul]) m n l
  · simp only [sb_gp_gm, sb_L_gp, sb_L_gm, LinearMap.map_add, sb_ite_C_R, add_zero, zsmul_rat,
      LinearMap.map_smul, LinearMap.smul_apply, sb_L_L, sb_L_J,
      show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega]
    refine N2Superconformal.ext ?_ ?_
      (by simp only [add_gPlusMode, smul_gPlusMode, L_gPlusMode, J_gPlusMode, C_gPlusMode,
        ite_gPlusMode, smul_zero, ite_self, add_zero])
      (by simp only [add_gMinusMode, smul_gMinusMode, L_gMinusMode, J_gMinusMode, C_gMinusMode,
        ite_gMinusMode, smul_zero, ite_self, add_zero]) ?_
    · simp only [add_lMode, smul_lMode, L_lMode, J_lMode, C_lMode, ite_lMode,
        smul_zero, ite_self, add_zero, smul_smul, ← map_mul, ← add_smul, ← map_add]
      congr 2; push_cast; ring
    · simp only [add_jMode, smul_jMode, L_jMode, J_jMode, C_jMode, ite_jMode,
        smul_zero, ite_self, add_zero, zero_add, smul_smul, ← map_mul, ← add_smul, ← map_add]
      congr 2; push_cast; ring
    · simp only [add_central, smul_central, L_central, J_central, C_central,
        ite_central, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
      by_cases hsum : m + n + l = 0
      · have hl : (l : ℚ) = -m - n := by exact_mod_cast (show l = -m - n by omega)
        simp only [hsum, ↓reduceIte, ← map_mul, ← map_add]
        congr 1; push_cast; rw [hl]; ring
      · simp only [hsum, ↓reduceIte, mul_zero, add_zero]
  · simp only [sb_gp_gm, sb_J_gp, sb_J_gm, sb_J_L, sb_J_J, LinearMap.map_add,
      LinearMap.map_smul, LinearMap.map_neg, sb_ite_C_R, add_zero, zsmul_rat,
      show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega]
    refine N2Superconformal.ext ?_ ?_
      (by simp only [add_gPlusMode, neg_gPlusMode, smul_gPlusMode, L_gPlusMode, J_gPlusMode,
        C_gPlusMode, ite_gPlusMode, smul_zero, ite_self, neg_zero, add_zero])
      (by simp only [add_gMinusMode, neg_gMinusMode, smul_gMinusMode, L_gMinusMode, J_gMinusMode,
        C_gMinusMode, ite_gMinusMode, smul_zero, ite_self, neg_zero, add_zero])
      ?_
    · simp only [add_lMode, neg_lMode, smul_lMode, L_lMode, J_lMode, C_lMode,
        ite_lMode, smul_zero, ite_self, neg_zero, add_zero, neg_add,
        ← neg_smul, ← add_smul, ← map_neg, ← map_add]
      have h0 : algebraMap ℚ K (((2 : ℤ) : ℚ) + -((2 : ℤ) : ℚ)) = 0 := by norm_num
      rw [h0, zero_smul]
    · simp only [add_jMode, neg_jMode, smul_jMode, L_jMode, J_jMode, C_jMode,
        ite_jMode, smul_zero, ite_self, neg_zero, add_zero, zero_add, neg_add, smul_smul,
        ← neg_smul, ← map_neg, ← map_mul, ← add_smul, ← map_add]
      congr 2; push_cast; ring
    · simp only [add_central, neg_central, smul_central, L_central, J_central, C_central,
        ite_central, smul_eq_mul, mul_zero, mul_one, neg_zero, zero_add, add_zero, neg_add]
      by_cases hsum : m + n + l = 0
      · have hl : (l : ℚ) = -m - n := by exact_mod_cast (show l = -m - n by omega)
        simp only [hsum, ↓reduceIte, ← map_mul, ← map_neg, ← map_add]
        congr 1; push_cast; rw [hl]; ring
      · simp only [hsum, ↓reduceIte, mul_zero, neg_zero, add_zero]
  · simp only [sb_gp_gm, sb_gp_gp, map_zero, LinearMap.zero_apply, zero_add, LinearMap.map_add,
      sb_ite_C_R, add_zero, zsmul_rat, LinearMap.map_smul, sb_gp_L, sb_gp_J,
      show n + l + m = m + n + l by omega, show m + l + n = m + n + l by omega,
      Units.neg_smul, one_smul, neg_add, smul_neg, neg_neg]
    simp only [smul_smul, ← map_mul, ← neg_smul, ← map_neg, ← add_smul, ← map_add]
    congr 2; push_cast; ring
  · simp only [sb_gm_gm, map_zero, sb_gp_gm, LinearMap.map_add, LinearMap.add_apply,
      sb_ite_C_L, sb_ite_C_R, add_zero, zsmul_rat, LinearMap.map_smul, LinearMap.smul_apply,
      sb_L_gm, sb_J_gm, sb_gm_L, sb_gm_J, Units.neg_smul, one_smul,
      show m + l + n = m + n + l by omega, neg_add, smul_neg, neg_neg]
    simp only [smul_smul, ← map_mul, ← neg_smul, ← map_neg, ← add_smul, ← map_add]
    symm; calc _ = algebraMap ℚ K 0 • gMinus K ν (m + n + l) := by congr 2; push_cast; ring
      _ = 0 := by rw [map_zero, zero_smul]

private lemma superbracket_jacobi {i j : ZMod 2} {x y : N2Superconformal K ν}
    (z : N2Superconformal K ν) (hx : x ∈ grading K ν i) (hy : y ∈ grading K ν j) :
    superbracket K ν x (superbracket K ν y z) =
      superbracket K ν (superbracket K ν x y) z +
        Superalgebra.koszulSign i j • superbracket K ν y (superbracket K ν x z) := by
  have hle (a b c : Fin 4) (hab : a ≤ b) (m n l : ℤ) :
      superbracket K ν (gen K ν a m) (superbracket K ν (gen K ν b n) (gen K ν c l)) =
        superbracket K ν (superbracket K ν (gen K ν a m) (gen K ν b n)) (gen K ν c l) +
          Superalgebra.koszulSign (genParity a) (genParity b) •
            superbracket K ν (gen K ν b n) (superbracket K ν (gen K ν a m) (gen K ν c l)) := by
    by_cases hbc : b ≤ c; · exact jacobi_gen_ordered K ν a b c hab hbc m n l
    · by_cases hac : a ≤ c
      · exact jacobi_swap_left K ν (gen_mem_grading K ν b n) (gen_mem_grading K ν a m) <|
          jacobi_cycle K ν (gen_mem_grading K ν c l) (gen_mem_grading K ν b n)
            (gen_mem_grading K ν a m) <| jacobi_cycle K ν (gen_mem_grading K ν a m)
              (gen_mem_grading K ν c l) (gen_mem_grading K ν b n)
              (jacobi_gen_ordered K ν a c b hac (le_of_not_ge hbc) m l n)
      · exact jacobi_cycle K ν (gen_mem_grading K ν c l) (gen_mem_grading K ν a m)
          (gen_mem_grading K ν b n) (jacobi_gen_ordered K ν c a b (le_of_not_ge hac) hab l m n)
  have hz (c : Fin 4) (l : ℤ) :
      superbracket K ν x (superbracket K ν y (gen K ν c l)) =
        superbracket K ν (superbracket K ν x y) (gen K ν c l) +
          Superalgebra.koszulSign i j • superbracket K ν y (superbracket K ν x (gen K ν c l)) := by
    let φ := LinearMap.mk₂ K (fun u v ↦ superbracket K ν u (superbracket K ν v (gen K ν c l)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    let ψ := LinearMap.mk₂ K (fun u v ↦ superbracket K ν (superbracket K ν u v) (gen K ν c l) +
        Superalgebra.koszulSign i j • superbracket K ν v (superbracket K ν u (gen K ν c l)))
      (fun _ _ _ ↦ by simp [smul_add]; abel) (fun r _ _ ↦ by simp [smul_add, smul_comm _ r])
      (fun _ _ _ ↦ by simp [smul_add]; abel) (fun r _ _ ↦ by simp [smul_add, smul_comm _ r])
    refine grading_bilinear_eq φ ψ (fun _ _ ↦ by simp [φ, ψ, superbracket_C_left])
      (fun _ _ ↦ by simp [φ, ψ, superbracket_C_left, superbracket_C_right])
      (fun a b ha hb m n ↦ ?_) hx hy
    subst ha hb; exact if hab : a ≤ b then hle a b c hab m n l else
      jacobi_swap_left K ν (gen_mem_grading K ν b n) (gen_mem_grading K ν a m)
        (hle b a c (le_of_not_ge hab) n m l)
  exact LinearMap.congr_fun (linearMap_ext (hz 0) (hz 1) (hz 2) (hz 3)
    (by simp [superbracket_C_right]) :
    (superbracket K ν x).comp (superbracket K ν y) = superbracket K ν (superbracket K ν x y) +
      Superalgebra.koszulSign i j • ((superbracket K ν y).comp (superbracket K ν x))) z

/-- The canonical Lie superalgebra structure on `(N2Superconformal K ν, grading K ν)` over any
commutative `ℚ`-algebra `K`. -/
noncomputable instance instLieSuperalgebra : LieSuperalgebra K (grading K ν) where
  bracket := superbracket K ν
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ by exact superbracket_mem_grading K ν hx hy
  bracket_skew := fun {_ _ _ _} hx hy ↦ by exact superbracket_skew K ν hx hy
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ by exact superbracket_jacobi K ν z hx hy

theorem bracket_def : LieSuperalgebra.bracket (grading K ν) = superbracket K ν := by rfl
@[simp, grind =] theorem bracket_L_L (m n : ℤ) :
    bracket (grading K ν) (L K ν m) (L K ν n) = (m - n) • L K ν (m + n) +
      if m + n = 0 then algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 12) • C K ν else 0 := sb_gen K ν 0 0 m n
@[simp, grind =] theorem bracket_L_J (m n : ℤ) :
    bracket (grading K ν) (L K ν m) (J K ν n) = (-n) • J K ν (m + n) := sb_gen K ν 0 1 m n
@[simp, grind =] theorem bracket_J_L (m n : ℤ) :
    bracket (grading K ν) (J K ν m) (L K ν n) = m • J K ν (m + n) := sb_gen K ν 1 0 m n
@[simp, grind =] theorem bracket_J_J (m n : ℤ) :
    bracket (grading K ν) (J K ν m) (J K ν n) =
      if m + n = 0 then algebraMap ℚ K ((m : ℚ) / 3) • C K ν else 0 := sb_gen K ν 1 1 m n
@[simp, grind =] theorem bracket_L_gPlus (m n : ℤ) :
    bracket (grading K ν) (L K ν m) (gPlus K ν n) =
      algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) + ν)) • gPlus K ν (m + n) := sb_gen K ν 0 2 m n
@[simp, grind =] theorem bracket_gPlus_L (n m : ℤ) :
    bracket (grading K ν) (gPlus K ν n) (L K ν m) =
      -(algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) + ν)) • gPlus K ν (m + n)) := sb_gen K ν 2 0 n m
@[simp, grind =] theorem bracket_L_gMinus (m n : ℤ) :
    bracket (grading K ν) (L K ν m) (gMinus K ν n) =
      algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) - ν)) • gMinus K ν (m + n) := sb_gen K ν 0 3 m n
@[simp, grind =] theorem bracket_gMinus_L (n m : ℤ) :
    bracket (grading K ν) (gMinus K ν n) (L K ν m) =
      -(algebraMap ℚ K ((m : ℚ) / 2 - ((n : ℚ) - ν)) • gMinus K ν (m + n)) := sb_gen K ν 3 0 n m
@[simp, grind =] theorem bracket_J_gPlus (m n : ℤ) :
    bracket (grading K ν) (J K ν m) (gPlus K ν n) = gPlus K ν (m + n) := sb_gen K ν 1 2 m n
@[simp, grind =] theorem bracket_gPlus_J (n m : ℤ) :
    bracket (grading K ν) (gPlus K ν n) (J K ν m) = -gPlus K ν (m + n) := sb_gen K ν 2 1 n m
@[simp, grind =] theorem bracket_J_gMinus (m n : ℤ) :
    bracket (grading K ν) (J K ν m) (gMinus K ν n) = -gMinus K ν (m + n) := sb_gen K ν 1 3 m n
@[simp, grind =] theorem bracket_gMinus_J (n m : ℤ) :
    bracket (grading K ν) (gMinus K ν n) (J K ν m) = gMinus K ν (m + n) := sb_gen K ν 3 1 n m
@[simp, grind =] theorem bracket_gPlus_gPlus (m n : ℤ) :
    bracket (grading K ν) (gPlus K ν m) (gPlus K ν n) = 0 := sb_gen K ν 2 2 m n
@[simp, grind =] theorem bracket_gMinus_gMinus (m n : ℤ) :
    bracket (grading K ν) (gMinus K ν m) (gMinus K ν n) = 0 := sb_gen K ν 3 3 m n
@[simp, grind =] theorem bracket_gPlus_gMinus (m n : ℤ) :
    bracket (grading K ν) (gPlus K ν m) (gMinus K ν n) =
      (2 : ℤ) • L K ν (m + n) + algebraMap ℚ K (((m : ℚ) + ν) - ((n : ℚ) - ν)) • J K ν (m + n) +
        if m + n = 0 then algebraMap ℚ K ((((m : ℚ) + ν) ^ 2 - 1 / 4) / 3) • C K ν else 0 :=
  sb_gen K ν 2 3 m n
@[simp, grind =] theorem bracket_gMinus_gPlus (n m : ℤ) :
    bracket (grading K ν) (gMinus K ν n) (gPlus K ν m) =
      (2 : ℤ) • L K ν (m + n) + algebraMap ℚ K (((m : ℚ) + ν) - ((n : ℚ) - ν)) • J K ν (m + n) +
        if m + n = 0 then algebraMap ℚ K ((((m : ℚ) + ν) ^ 2 - 1 / 4) / 3) • C K ν else 0 :=
  sb_gen K ν 3 2 n m
@[simp, grind =] theorem bracket_C_left (x : N2Superconformal K ν) :
    bracket (grading K ν) (C K ν) x = 0 := superbracket_C_left K ν x
@[simp, grind =] theorem bracket_C_right (x : N2Superconformal K ν) :
    bracket (grading K ν) x (C K ν) = 0 := superbracket_C_right K ν x

private lemma even_bracket_self (x : ↥(grading K ν 0)) :
    bracket (grading K ν) (x : N2Superconformal K ν) x = 0 := by
  have : Invertible (2 : K) := ⟨algebraMap ℚ K (1 / 2),
    by rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num,
    by rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num⟩
  exact LieSuperalgebra.bracket_self_eq_zero_of_mem_zero (grading K ν) x.2

/-- The even subalgebra `↥(grading K ν 0)` of `N2Superconformal K ν` is a `LieRing`. -/
noncomputable instance instLieRingEven : LieRing ↥(grading K ν 0) where
  bracket x y := ⟨bracket (grading K ν) x.1 y.1,
    by simpa using LieSuperalgebra.bracket_mem_grading x.2 y.2⟩
  add_lie _ _ _ := Subtype.ext (by simp); lie_add _ _ _ := Subtype.ext (by simp)
  lie_self x := Subtype.ext (by exact even_bracket_self K ν x)
  leibniz_lie x y z := Subtype.ext <| by
    simpa using LieSuperalgebra.bracket_jacobi (z : N2Superconformal K ν) x.2 y.2
/-- The even subalgebra `↥(grading K ν 0)` of `N2Superconformal K ν` is a `K`-Lie algebra. -/
noncomputable instance instLieAlgebraEven : LieAlgebra K ↥(grading K ν 0) where
  lie_smul r x y := Subtype.ext (map_smul (bracket (grading K ν) x.1) r y.1)
@[simp, grind =] theorem coe_even_bracket (x y : ↥(grading K ν 0)) :
    ((⁅x, y⁆ : ↥(grading K ν 0)) : N2Superconformal K ν) =
      bracket (grading K ν) x.1 y.1 := by rfl

private noncomputable def virasoroToEvenLM : LieAlgebra.Virasoro K →ₗ[K] ↥(grading K ν 0) where
  toFun x := ⟨⟨-x.mode, 0, 0, 0, x.central⟩, (mem_grading_zero_iff K ν).mpr ⟨rfl, rfl⟩⟩
  map_add' x y := Subtype.ext (N2Superconformal.ext
    (by
      rw [Submodule.coe_add, add_lMode]
      dsimp only
      rw [LieAlgebra.Virasoro.add_mode, neg_add_rev, add_comm])
    (by rw [Submodule.coe_add, add_jMode]; exact (add_zero (0 : ℤ →₀ K)).symm)
    (by rw [Submodule.coe_add, add_gPlusMode]; exact (add_zero (0 : ℤ →₀ K)).symm)
    (by rw [Submodule.coe_add, add_gMinusMode]; exact (add_zero (0 : ℤ →₀ K)).symm)
    (by rw [Submodule.coe_add, add_central]; exact LieAlgebra.Virasoro.add_central x y))
  map_smul' r x := Subtype.ext (N2Superconformal.ext
    (by
      rw [SetLike.val_smul, smul_lMode]
      dsimp only
      rw [LieAlgebra.Virasoro.smul_mode, smul_neg, RingHom.id_apply])
    (by rw [SetLike.val_smul, smul_jMode]; simp only [RingHom.id_apply, smul_zero])
    (by rw [SetLike.val_smul, smul_gPlusMode]; simp only [RingHom.id_apply, smul_zero])
    (by rw [SetLike.val_smul, smul_gMinusMode]; simp only [RingHom.id_apply, smul_zero])
    (by
      rw [SetLike.val_smul, smul_central]
      simp only [RingHom.id_apply]
      exact LieAlgebra.Virasoro.smul_central r x))

/-- Canonical Lie algebra embedding of `LieAlgebra.Virasoro K` into `↥(grading K ν 0)`. -/
noncomputable def virasoroToEven : LieAlgebra.Virasoro K →ₗ⁅K⁆ ↥(grading K ν 0) where
  toLinearMap := virasoroToEvenLM K ν
  map_lie' {x y} := by
    let f := virasoroToEvenLM K ν
    let lhs := LinearMap.mk₂ K (fun u v : LieAlgebra.Virasoro K ↦ f ⁅u, v⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
    let rhs := LinearMap.mk₂ K (fun u v : LieAlgebra.Virasoro K ↦ ⁅f u, f v⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
    suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h x) y
    have hL (n : ℤ) : (f (LieAlgebra.Virasoro.d K n) : N2Superconformal K ν) = -L K ν n :=
      N2Superconformal.ext (by simp [f, virasoroToEvenLM]) (by simp [f, virasoroToEvenLM])
        (by simp [f, virasoroToEvenLM]) (by simp [f, virasoroToEvenLM])
        (by simp [f, virasoroToEvenLM])
    have hc : (f (LieAlgebra.Virasoro.c K) : N2Superconformal K ν) = C K ν :=
      N2Superconformal.ext (by simp [f, virasoroToEvenLM]) (by simp [f, virasoroToEvenLM])
        (by simp [f, virasoroToEvenLM]) (by simp [f, virasoroToEvenLM])
        (by simp [f, virasoroToEvenLM])
    refine LieAlgebra.Virasoro.linearMap_ext_d_c (K := K) (fun m ↦
      LieAlgebra.Virasoro.linearMap_ext_d_c (K := K) (fun n ↦ Subtype.ext ?_)
        (Subtype.ext (by simp [lhs, rhs, hc])))
      (LieAlgebra.Virasoro.linearMap_ext_d_c (K := K)
        (fun _ ↦ Subtype.ext (by simp [lhs, rhs, hc])) (Subtype.ext (by simp [lhs, rhs])))
    simp only [lhs, rhs, LinearMap.mk₂_apply, coe_even_bracket, hL, LieAlgebra.Virasoro.lie_d,
      map_add, ← Int.cast_smul_eq_zsmul K, map_smul, Submodule.coe_add, SetLike.val_smul,
      map_neg, LinearMap.neg_apply, neg_neg, bracket_L_L, smul_neg, ← neg_smul, Int.cast_sub,
      neg_sub]
    by_cases hmn : m + n = 0 <;> simp [hmn, hc, LieAlgebra.Virasoro.centralCoeff_def]

@[simp, grind =] theorem coe_virasoroToEven_L (n : ℤ) :
    (virasoroToEven K ν (LieAlgebra.Virasoro.L K n) : N2Superconformal K ν) = L K ν n := by
  ext m <;> simp [virasoroToEven, virasoroToEvenLM]
@[simp, grind =] theorem coe_virasoroToEven_d (n : ℤ) :
    (virasoroToEven K ν (LieAlgebra.Virasoro.d K n) : N2Superconformal K ν) = -L K ν n := by
  ext m <;> simp [virasoroToEven, virasoroToEvenLM]
@[simp, grind =] theorem coe_virasoroToEven_c :
    (virasoroToEven K ν (LieAlgebra.Virasoro.c K) : N2Superconformal K ν) = C K ν := by
  ext m <;> simp [virasoroToEven, virasoroToEvenLM]
/-- `virasoroToEven K ν` is injective. -/
theorem virasoroToEven_injective : Function.Injective (virasoroToEven K ν) := by
  intro x y hxy; have hv := congrArg Subtype.val hxy; ext n
  · simpa [virasoroToEven, virasoroToEvenLM] using
      congrArg (fun z : N2Superconformal K ν ↦ z.lMode n) hv
  · simpa [virasoroToEven, virasoroToEvenLM] using congrArg N2Superconformal.central hv
end LieSuperalgebraStructure

/-! ### 3. Schwimmer--Seiberg Spectral Flow Equivalence -/
section SpectralFlow
variable (K : Type*) [CommRing K]

/-- Componentwise `K`-linear equivalence for equal twist parameters `ν₁ = ν₂`. -/
noncomputable def reindexLinearEquiv {ν₁ ν₂ : ℚ} (_h : ν₁ = ν₂) :
    N2Superconformal K ν₁ ≃ₗ[K] N2Superconformal K ν₂ where
  toFun x := ⟨x.1, x.2, x.3, x.4, x.5⟩; invFun y := ⟨y.1, y.2, y.3, y.4, y.5⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem reindexLinearEquiv_apply {ν₁ ν₂ : ℚ} (h : ν₁ = ν₂)
    (x : N2Superconformal K ν₁) :
    reindexLinearEquiv K h x = ⟨x.1, x.2, x.3, x.4, x.5⟩ := by rfl
@[simp, grind =] theorem reindexLinearEquiv_symm_apply {ν₁ ν₂ : ℚ} (h : ν₁ = ν₂)
    (y : N2Superconformal K ν₂) :
    (reindexLinearEquiv K h).symm y = ⟨y.1, y.2, y.3, y.4, y.5⟩ := by rfl

variable [Algebra ℚ K]

private lemma sf_cancel (ν₁ ν₂ η : ℚ) (x : N2Superconformal K ν₁) :
    let y : N2Superconformal K ν₂ := ⟨x.1, x.2 + algebraMap ℚ K η • x.1, x.3, x.4,
      x.5 + algebraMap ℚ K (η ^ 2 / 6) * x.1 0 + algebraMap ℚ K (η / 3) * x.2 0⟩
    ⟨y.1, y.2 + algebraMap ℚ K (-η) • y.1, y.3, y.4,
      y.5 + algebraMap ℚ K ((-η) ^ 2 / 6) * y.1 0 + algebraMap ℚ K ((-η) / 3) * y.2 0⟩ = x := by
  have hq : algebraMap ℚ K (η ^ 2 / 6) + algebraMap ℚ K ((-η) ^ 2 / 6) +
      algebraMap ℚ K ((-η) / 3) * algebraMap ℚ K η = 0 := by
    rw [← map_mul, ← map_add, ← map_add,
      show η ^ 2 / 6 + (-η) ^ 2 / 6 + (-η) / 3 * η = 0 by ring, map_zero]
  have hj : algebraMap ℚ K (η / 3) + algebraMap ℚ K ((-η) / 3) = 0 := by
    rw [← map_add, show η / 3 + (-η) / 3 = 0 by ring, map_zero]
  refine N2Superconformal.ext rfl (Finsupp.ext fun _ ↦ by simp [map_neg]) rfl rfl ?_
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination x.lMode 0 * hq + x.jMode 0 * hj

/-- Schwimmer--Seiberg spectral flow `K`-linear equivalence
`N2Superconformal K ν ≃ₗ[K] N2Superconformal K (ν + η)`. -/
noncomputable def spectralFlowLinearEquiv (ν η : ℚ) :
    N2Superconformal K ν ≃ₗ[K] N2Superconformal K (ν + η) where
  toFun x := ⟨x.1, x.2 + algebraMap ℚ K η • x.1, x.3, x.4,
    x.5 + algebraMap ℚ K (η ^ 2 / 6) * x.1 0 + algebraMap ℚ K (η / 3) * x.2 0⟩
  invFun y := ⟨y.1, y.2 + algebraMap ℚ K (-η) • y.1, y.3, y.4,
    y.5 + algebraMap ℚ K ((-η) ^ 2 / 6) * y.1 0 + algebraMap ℚ K ((-η) / 3) * y.2 0⟩
  left_inv x := sf_cancel K ν (ν + η) η x
  right_inv y := by simpa using sf_cancel K (ν + η) ν (-η) y
  map_add' _ _ := N2Superconformal.ext rfl (Finsupp.ext fun _ ↦ by simp [smul_add]; abel)
    rfl rfl (by simp; ring)
  map_smul' _ _ := N2Superconformal.ext rfl (Finsupp.ext fun _ ↦ by simp) rfl rfl (by simp; ring)

section SFProj
variable (ν η : ℚ) (x : N2Superconformal K ν) (n : ℤ)
@[simp, grind =] theorem spectralFlowLinearEquiv_lMode :
    (spectralFlowLinearEquiv K ν η x).lMode = x.lMode := by rfl
@[simp, grind =] theorem spectralFlowLinearEquiv_jMode :
    (spectralFlowLinearEquiv K ν η x).jMode = x.jMode + algebraMap ℚ K η • x.lMode := by rfl
@[simp, grind =] theorem spectralFlowLinearEquiv_gPlusMode :
    (spectralFlowLinearEquiv K ν η x).gPlusMode = x.gPlusMode := by rfl
@[simp, grind =] theorem spectralFlowLinearEquiv_gMinusMode :
    (spectralFlowLinearEquiv K ν η x).gMinusMode = x.gMinusMode := by rfl
@[simp, grind =] theorem spectralFlowLinearEquiv_central :
    (spectralFlowLinearEquiv K ν η x).central = x.central +
      algebraMap ℚ K (η ^ 2 / 6) * x.lMode 0 + algebraMap ℚ K (η / 3) * x.jMode 0 := by rfl
@[simp, grind =] theorem spectralFlowLinearEquiv_L :
    spectralFlowLinearEquiv K ν η (L K ν n) = L K (ν + η) n + algebraMap ℚ K η • J K (ν + η) n +
      if n = 0 then algebraMap ℚ K (η ^ 2 / 6) • C K (ν + η) else 0 := by
  ext m <;> split_ifs <;> simp [*]
@[simp, grind =] theorem spectralFlowLinearEquiv_J :
    spectralFlowLinearEquiv K ν η (J K ν n) =
      J K (ν + η) n + if n = 0 then algebraMap ℚ K (η / 3) • C K (ν + η) else 0 := by
  ext m <;> split_ifs <;> simp [*]
@[simp, grind =] theorem spectralFlowLinearEquiv_gPlus :
    spectralFlowLinearEquiv K ν η (gPlus K ν n) = gPlus K (ν + η) n := by ext m <;> simp
@[simp, grind =] theorem spectralFlowLinearEquiv_gMinus :
    spectralFlowLinearEquiv K ν η (gMinus K ν n) = gMinus K (ν + η) n := by ext m <;> simp
@[simp, grind =] theorem spectralFlowLinearEquiv_C :
    spectralFlowLinearEquiv K ν η (C K ν) = C K (ν + η) := by ext m <;> simp
end SFProj

/-- `spectralFlowLinearEquiv K ν η` preserves every `ZMod 2`-graded piece. -/
theorem spectralFlowLinearEquiv_mem_grading (ν η : ℚ) (i : ZMod 2) (x : N2Superconformal K ν) :
    spectralFlowLinearEquiv K ν η x ∈ grading K (ν + η) i ↔ x ∈ grading K ν i := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl; · simp
  · simp only [mem_grading_one_iff, spectralFlowLinearEquiv_lMode, spectralFlowLinearEquiv_jMode,
      spectralFlowLinearEquiv_central]
    refine ⟨fun ⟨hl, hj, hc⟩ ↦ ?_, fun ⟨hl, hj, hc⟩ ↦ by simp [hl, hj, hc]⟩
    have hj' : x.jMode = 0 := by simpa [hl] using hj
    exact ⟨hl, hj', by simpa [hl, hj'] using hc⟩
/-- `spectralFlowLinearEquiv K ν 0` is the canonical reindexing equivalence for `ν + 0 = ν`. -/
theorem spectralFlowLinearEquiv_zero (ν : ℚ) :
    spectralFlowLinearEquiv K ν 0 = reindexLinearEquiv K (add_zero ν).symm := by ext x <;> simp
/-- Composition of spectral flows along `η₁` and `η₂` equals the spectral flow along `η₁ + η₂`. -/
theorem spectralFlowLinearEquiv_trans (ν η₁ η₂ : ℚ) :
    (spectralFlowLinearEquiv K ν η₁).trans (spectralFlowLinearEquiv K (ν + η₁) η₂) =
      (spectralFlowLinearEquiv K ν (η₁ + η₂)).trans
        (reindexLinearEquiv K (add_assoc ν η₁ η₂).symm) := by
  refine LinearEquiv.ext fun x ↦ N2Superconformal.ext (by simp)
    (by simp [add_assoc, map_add, add_smul]) (by simp) (by simp) ?_
  simp only [LinearEquiv.trans_apply, spectralFlowLinearEquiv_central,
    spectralFlowLinearEquiv_lMode, spectralFlowLinearEquiv_jMode, reindexLinearEquiv_apply,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (η₁ + η₂) ^ 2 / 6 = η₁ ^ 2 / 6 + η₂ ^ 2 / 6 + η₂ / 3 * η₁ by ring,
    show (η₁ + η₂) / 3 = η₁ / 3 + η₂ / 3 by ring, map_add, map_add, map_add, map_mul]; ring

private lemma sf_ite_C (ν η : ℚ) (p : Prop) [Decidable p] (q : ℚ) :
    spectralFlowLinearEquiv K ν η (if p then algebraMap ℚ K q • C K ν else 0) =
      if p then algebraMap ℚ K q • C K (ν + η) else 0 := by split_ifs <;> simp
private lemma sf_br_ite_C_L (ν : ℚ) (p : Prop) [Decidable p] (q : ℚ) (w : N2Superconformal K ν) :
    bracket (grading K ν) (if p then algebraMap ℚ K q • C K ν else 0) w = 0 := by
  split_ifs <;> simp
private lemma sf_br_ite_C_R (ν : ℚ) (p : Prop) [Decidable p] (q : ℚ) (w : N2Superconformal K ν) :
    bracket (grading K ν) w (if p then algebraMap ℚ K q • C K ν else 0) = 0 := by
  split_ifs <;> simp

private lemma sf_br_swap (ν η : ℚ) {a b : ZMod 2} {x y : N2Superconformal K ν}
    (hx : x ∈ grading K ν a) (hy : y ∈ grading K ν b)
    (h : spectralFlowLinearEquiv K ν η (bracket (grading K ν) x y) =
      bracket (grading K (ν + η))
        (spectralFlowLinearEquiv K ν η x) (spectralFlowLinearEquiv K ν η y)) :
    spectralFlowLinearEquiv K ν η (bracket (grading K ν) y x) =
      bracket (grading K (ν + η))
        (spectralFlowLinearEquiv K ν η y) (spectralFlowLinearEquiv K ν η x) := by
  have h1 := (spectralFlowLinearEquiv_mem_grading K ν η a x).mpr hx
  have h2 := (spectralFlowLinearEquiv_mem_grading K ν η b y).mpr hy
  rw [LieSuperalgebra.bracket_skew hy hx, LieSuperalgebra.bracket_skew h2 h1, map_neg]
  rcases Int.units_eq_one_or (Superalgebra.koszulSign b a) with hs | hs <;> simp [hs, h]

private lemma sf_gen_ordered (ν η : ℚ) (i j : Fin 4) (hij : i ≤ j) (m n : ℤ) :
    spectralFlowLinearEquiv K ν η (bracket (grading K ν) (gen K ν i m) (gen K ν j n)) =
      bracket (grading K (ν + η)) (spectralFlowLinearEquiv K ν η (gen K ν i m))
        (spectralFlowLinearEquiv K ν η (gen K ν j n)) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    dsimp [gen] <;> (try (simp [sf_ite_C, sf_br_ite_C_L, sf_br_ite_C_R]; done))
  · simp only [bracket_L_L, spectralFlowLinearEquiv_L, sf_ite_C, LinearEquiv.map_add,
      zsmul_rat, LinearEquiv.map_smul, LinearMap.map_add, LinearMap.add_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_add, bracket_L_J, bracket_J_L,
      bracket_J_J, sf_br_ite_C_L, sf_br_ite_C_R, add_zero, zero_add]
    refine N2Superconformal.ext
      (by simp only [add_lMode, smul_lMode, L_lMode, J_lMode, C_lMode,
        ite_lMode, smul_zero, ite_self, add_zero])
      ?_
      (by simp only [add_gPlusMode, smul_gPlusMode, L_gPlusMode, J_gPlusMode, C_gPlusMode,
        ite_gPlusMode, smul_zero, ite_self, add_zero])
      (by simp only [add_gMinusMode, smul_gMinusMode, L_gMinusMode, J_gMinusMode, C_gMinusMode,
        ite_gMinusMode, smul_zero, ite_self, add_zero])
      ?_
    · simp only [add_jMode, smul_jMode, L_jMode, J_jMode, C_jMode, ite_jMode,
        smul_zero, ite_self, add_zero, zero_add, smul_smul, ← map_mul, ← add_smul, ← map_add]
      congr 2; push_cast; ring
    · simp only [add_central, smul_central, L_central, J_central, C_central, zero_central,
        ite_central, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
      by_cases hmn : m + n = 0
      · have hn : n = -m := by omega
        simp only [hmn, ↓reduceIte, ← map_mul, ← map_add]
        congr 1; rw [hn]; push_cast; ring
      · simp only [hmn, ↓reduceIte, mul_zero, add_zero]
  · simp only [bracket_L_J, spectralFlowLinearEquiv_L, spectralFlowLinearEquiv_J,
      LinearEquiv.map_smul, LinearMap.map_add, LinearMap.add_apply,
      LinearMap.map_smul, LinearMap.smul_apply, zsmul_rat, smul_add, bracket_J_J,
      sf_br_ite_C_L, sf_br_ite_C_R, add_zero, zero_add]
    refine N2Superconformal.ext
      (by simp only [add_lMode, smul_lMode, J_lMode, C_lMode,
        ite_lMode, smul_zero, ite_self, add_zero])
      (by simp only [add_jMode, smul_jMode, J_jMode, C_jMode,
        ite_jMode, smul_zero, ite_self, add_zero])
      (by simp only [add_gPlusMode, smul_gPlusMode, J_gPlusMode, C_gPlusMode,
        ite_gPlusMode, smul_zero, ite_self, add_zero])
      (by simp only [add_gMinusMode, smul_gMinusMode, J_gMinusMode, C_gMinusMode,
        ite_gMinusMode, smul_zero, ite_self, add_zero])
      ?_
    simp only [add_central, smul_central, J_central, C_central, zero_central,
      ite_central, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    by_cases hmn : m + n = 0
    · have hn : n = -m := by omega
      simp only [hmn, ↓reduceIte, ← map_mul]
      congr 1; rw [hn]; push_cast; ring
    · simp only [hmn, ↓reduceIte, mul_zero]
  · simp only [bracket_L_gPlus, spectralFlowLinearEquiv_L, spectralFlowLinearEquiv_gPlus,
      LinearEquiv.map_smul, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul,
      LinearMap.smul_apply, bracket_J_gPlus, sf_br_ite_C_L, add_zero]
    simp only [← add_smul, ← map_add]; congr 2; ring
  · simp only [bracket_L_gMinus, spectralFlowLinearEquiv_L, spectralFlowLinearEquiv_gMinus,
      LinearEquiv.map_smul, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul,
      LinearMap.smul_apply, bracket_J_gMinus, sf_br_ite_C_L, add_zero, smul_neg]
    simp only [← neg_smul, ← map_neg, ← add_smul, ← map_add]; congr 2; ring
  · simp only [bracket_gPlus_gMinus, LinearEquiv.map_add, LinearEquiv.map_smul,
      spectralFlowLinearEquiv_L, spectralFlowLinearEquiv_J, spectralFlowLinearEquiv_gPlus,
      spectralFlowLinearEquiv_gMinus, sf_ite_C, zsmul_rat]
    refine N2Superconformal.ext
      (by simp only [add_lMode, smul_lMode, L_lMode, J_lMode, C_lMode,
        ite_lMode, smul_zero, ite_self, add_zero])
      ?_
      (by simp only [add_gPlusMode, smul_gPlusMode, L_gPlusMode, J_gPlusMode, C_gPlusMode,
        ite_gPlusMode, smul_zero, ite_self, add_zero])
      (by simp only [add_gMinusMode, smul_gMinusMode, L_gMinusMode, J_gMinusMode, C_gMinusMode,
        ite_gMinusMode, smul_zero, ite_self, add_zero])
      ?_
    · simp only [add_jMode, smul_jMode, L_jMode, J_jMode, C_jMode, ite_jMode,
        smul_zero, ite_self, add_zero, zero_add, smul_smul, ← map_mul, ← add_smul, ← map_add]
      congr 2; ring
    · simp only [add_central, smul_central, L_central, J_central, C_central,
        ite_central, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
      by_cases hmn : m + n = 0
      · have hn : n = -m := by omega
        simp only [hmn, ↓reduceIte, ← map_mul, ← map_add]
        congr 1; rw [hn]; push_cast; ring
      · simp only [hmn, ↓reduceIte, mul_zero, add_zero]

/-- `spectralFlowLinearEquiv K ν η` preserves the $N = 2$ superbracket identically. -/
theorem spectralFlowLinearEquiv_bracket (ν η : ℚ) (x y : N2Superconformal K ν) :
    spectralFlowLinearEquiv K ν η (bracket (grading K ν) x y) =
      bracket (grading K (ν + η))
        (spectralFlowLinearEquiv K ν η x) (spectralFlowLinearEquiv K ν η y) := by
  let f := (spectralFlowLinearEquiv K ν η).toLinearMap
  have hgen (a b : Fin 4) (m n : ℤ) :
      f (bracket (grading K ν) (gen K ν a m) (gen K ν b n)) =
        bracket (grading K (ν + η)) (f (gen K ν a m)) (f (gen K ν b n)) :=
    if hij : a ≤ b then sf_gen_ordered K ν η a b hij m n else
      sf_br_swap K ν η (gen_mem_grading K ν b n) (gen_mem_grading K ν a m)
        (sf_gen_ordered K ν η b a (le_of_not_ge hij) n m)
  let lhs := LinearMap.mk₂ K (fun u v ↦ f (bracket (grading K ν) u v)) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs := LinearMap.mk₂ K (fun u v ↦ bracket (grading K (ν + η)) (f u) (f v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  have hb (a : Fin 4) (m : ℤ) : lhs (gen K ν a m) = rhs (gen K ν a m) :=
    linearMap_ext (hgen a 0 m) (hgen a 1 m) (hgen a 2 m) (hgen a 3 m) (by simp [lhs, rhs, f])
  refine linearMap_ext (hb 0) (hb 1) (hb 2) (hb 3) <| by
    apply linearMap_ext <;> simp [lhs, rhs, f]
end SpectralFlow

/-! ### 4. Unitary Representations and Chiral/Anti-Chiral Primaries (NS Sector `ν = 1 / 2`) -/
section UnitaryNS
/-- A unitary representation of the Neveu--Schwarz (`ν = 1 / 2`) $N = 2$ superconformal Lie
superalgebra on an `RCLike`-inner-product space `V` at real central charge `c`. -/
@[ext]
structure NSUnitaryRepresentation (𝕜 : Type*) (V : Type*) [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] where
  /-- Underlying `𝕜`-linear representation of `N2Superconformal 𝕜 (1 / 2)` on `V`. -/
  toLinearMap : N2Superconformal 𝕜 (1 / 2) →ₗ[𝕜] Module.End 𝕜 V
  /-- Real central charge `c`. -/
  c : ℝ
  /-- Central element `C` acts as scalar multiplication by `c`. -/
  map_C : toLinearMap (C 𝕜 (1 / 2)) = algebraMap ℝ 𝕜 c • LinearMap.id
  /-- Superbracket compatibility on homogeneous elements of `N2Superconformal 𝕜 (1 / 2)`. -/
  map_bracket : ∀ {i j : ZMod 2} {x y : N2Superconformal 𝕜 (1 / 2)},
    x ∈ grading 𝕜 (1 / 2) i → y ∈ grading 𝕜 (1 / 2) j →
    toLinearMap (bracket (grading 𝕜 (1 / 2)) x y) =
      toLinearMap x ∘ₗ toLinearMap y -
        Superalgebra.koszulSign i j • (toLinearMap y ∘ₗ toLinearMap x)
  /-- `L 0` is symmetric with respect to the inner product on `V`. -/
  L_zero_isSymmetric : (toLinearMap (L 𝕜 (1 / 2) 0)).IsSymmetric
  /-- `J 0` is symmetric with respect to the inner product on `V`. -/
  J_zero_isSymmetric : (toLinearMap (J 𝕜 (1 / 2) 0)).IsSymmetric
  /-- Formal adjointness `(G^+_{n + 1/2})† = G^-_{-n - 1/2}`. -/
  gPlus_adjoint : ∀ (n : ℤ) (x y : V),
    inner 𝕜 (toLinearMap (gPlus 𝕜 (1 / 2) n) x) y =
      inner 𝕜 x (toLinearMap (gMinus 𝕜 (1 / 2) (-n)) y)

namespace NSUnitaryRepresentation
section
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (rep : NSUnitaryRepresentation 𝕜 V)

/-- Virasoro mode operator `L_n` in an NS unitary representation. -/
noncomputable def L (n : ℤ) : Module.End 𝕜 V := rep.toLinearMap (N2Superconformal.L 𝕜 (1 / 2) n)
theorem L_def (n : ℤ) : rep.L n = rep.toLinearMap (N2Superconformal.L 𝕜 (1 / 2) n) := by rfl
/-- $U(1)$ current mode operator `J_n` in an NS unitary representation. -/
noncomputable def J (n : ℤ) : Module.End 𝕜 V := rep.toLinearMap (N2Superconformal.J 𝕜 (1 / 2) n)
theorem J_def (n : ℤ) : rep.J n = rep.toLinearMap (N2Superconformal.J 𝕜 (1 / 2) n) := by rfl
/-- Positive-charge supercurrent mode operator `G^+_{n + 1/2}` in an NS unitary representation. -/
noncomputable def gPlus (n : ℤ) : Module.End 𝕜 V :=
  rep.toLinearMap (N2Superconformal.gPlus 𝕜 (1 / 2) n)
theorem gPlus_def (n : ℤ) :
    rep.gPlus n = rep.toLinearMap (N2Superconformal.gPlus 𝕜 (1 / 2) n) := by rfl
/-- Negative-charge supercurrent mode operator `G^-_{n - 1/2}` in an NS unitary representation. -/
noncomputable def gMinus (n : ℤ) : Module.End 𝕜 V :=
  rep.toLinearMap (N2Superconformal.gMinus 𝕜 (1 / 2) n)
theorem gMinus_def (n : ℤ) :
    rep.gMinus n = rep.toLinearMap (N2Superconformal.gMinus 𝕜 (1 / 2) n) := by rfl

/-- Neveu--Schwarz (`ν = 1 / 2`) supercurrent anticommutator `{G^+_{m + 1/2}, G^-_{n - 1/2}}`. -/
theorem anticomm_gPlus_gMinus (m n : ℤ) :
    rep.gPlus m ∘ₗ rep.gMinus n + rep.gMinus n ∘ₗ rep.gPlus m =
      (2 : 𝕜) • rep.L (m + n) +
        algebraMap ℚ 𝕜 (((m : ℚ) + 1 / 2) - ((n : ℚ) - 1 / 2)) • rep.J (m + n) +
        if m + n = 0 then
          algebraMap ℝ 𝕜 (algebraMap ℚ ℝ ((((m : ℚ) + 1 / 2) ^ 2 - 1 / 4) / 3) * rep.c) •
            LinearMap.id
        else 0 := by
  have hbr := rep.map_bracket (gPlus_mem_grading_one 𝕜 (1 / 2) m)
    (gMinus_mem_grading_one 𝕜 (1 / 2) n)
  rw [bracket_gPlus_gMinus] at hbr
  simp only [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add] at hbr
  rw [L_def, J_def, gPlus_def, gMinus_def, ← hbr]
  simp only [map_add, map_smul, ← Int.cast_smul_eq_zsmul 𝕜, Int.cast_ofNat]
  congr 1; split_ifs with h
  · rw [map_smul, rep.map_C, smul_smul, IsScalarTower.algebraMap_apply ℚ ℝ 𝕜, ← map_mul]
  · simp

/-- In the NS sector, `{G^+_{1/2}, G^-_{-1/2}} = 2 L_0 + J_0`. -/
@[simp] theorem gPlus_zero_anticomm_gMinus_zero :
    rep.gPlus 0 ∘ₗ rep.gMinus 0 + rep.gMinus 0 ∘ₗ rep.gPlus 0 = (2 : 𝕜) • rep.L 0 + rep.J 0 := by
  have h := rep.anticomm_gPlus_gMinus 0 0; norm_num at h; exact h
/-- In the NS sector, `{G^+_{-1/2}, G^-_{1/2}} = 2 L_0 - J_0`. -/
@[simp] theorem gPlus_neg_one_anticomm_gMinus_one :
    rep.gPlus (-1) ∘ₗ rep.gMinus 1 + rep.gMinus 1 ∘ₗ rep.gPlus (-1) =
      (2 : 𝕜) • rep.L 0 - rep.J 0 := by
  have h := rep.anticomm_gPlus_gMinus (-1) 1; norm_num at h; simpa [sub_eq_add_neg] using h

/-- An NS primary state `v : V` of weight `Δ : ℝ` and charge `Q : ℝ`: an `(L_0, J_0)`-eigenvector
annihilated by all positive modes `L_n` (`n ≥ 1`), `J_n` (`n ≥ 1`), `G^+_{n + 1/2}` (`n ≥ 0`), and
`G^-_{n - 1/2}` (`n ≥ 1`). -/
def IsNSPrimary (v : V) (Δ Q : ℝ) : Prop :=
  rep.L 0 v = algebraMap ℝ 𝕜 Δ • v ∧ rep.J 0 v = algebraMap ℝ 𝕜 Q • v ∧
    (∀ n : ℤ, 1 ≤ n → rep.L n v = 0) ∧ (∀ n : ℤ, 1 ≤ n → rep.J n v = 0) ∧
    (∀ n : ℤ, 0 ≤ n → rep.gPlus n v = 0) ∧ (∀ n : ℤ, 1 ≤ n → rep.gMinus n v = 0)
theorem isNSPrimary_def (v : V) (Δ Q : ℝ) :
    rep.IsNSPrimary v Δ Q = (rep.L 0 v = algebraMap ℝ 𝕜 Δ • v ∧ rep.J 0 v = algebraMap ℝ 𝕜 Q • v ∧
      (∀ n : ℤ, 1 ≤ n → rep.L n v = 0) ∧ (∀ n : ℤ, 1 ≤ n → rep.J n v = 0) ∧
      (∀ n : ℤ, 0 ≤ n → rep.gPlus n v = 0) ∧ (∀ n : ℤ, 1 ≤ n → rep.gMinus n v = 0)) := by rfl

private lemma comm_J_gPlus (m n : ℤ) :
    rep.J m ∘ₗ rep.gPlus n - rep.gPlus n ∘ₗ rep.J m = rep.gPlus (m + n) := by
  have hbr := rep.map_bracket (J_mem_grading_zero 𝕜 (1 / 2) m) (gPlus_mem_grading_one 𝕜 (1 / 2) n)
  rw [bracket_J_gPlus] at hbr
  simp only [Superalgebra.koszulSign_zero_left, one_smul] at hbr
  rw [J_def, gPlus_def, gPlus_def, ← hbr]

private lemma comm_J_gMinus (m n : ℤ) :
    rep.J m ∘ₗ rep.gMinus n - rep.gMinus n ∘ₗ rep.J m = -rep.gMinus (m + n) := by
  have hbr := rep.map_bracket (J_mem_grading_zero 𝕜 (1 / 2) m) (gMinus_mem_grading_one 𝕜 (1 / 2) n)
  rw [bracket_J_gMinus] at hbr
  simp only [Superalgebra.koszulSign_zero_left, one_smul, map_neg] at hbr
  rw [J_def, gMinus_def, gMinus_def, ← hbr]

/-- A state `v : V` is NS primary of weight `Δ` and charge `Q` if and only if it is an
`(L_0, J_0)`-eigenvector annihilated by the three generating positive modes `J_1`, `G^+_{1/2}`,
and `G^-_{1/2}`. -/
theorem isNSPrimary_iff_generators {v : V} {Δ Q : ℝ} :
    rep.IsNSPrimary v Δ Q ↔
      rep.L 0 v = algebraMap ℝ 𝕜 Δ • v ∧ rep.J 0 v = algebraMap ℝ 𝕜 Q • v ∧
        rep.J 1 v = 0 ∧ rep.gPlus 0 v = 0 ∧ rep.gMinus 1 v = 0 := by
  constructor
  · rintro ⟨hL0, hJ0, _, hJ, hGp, hGm⟩
    exact ⟨hL0, hJ0, hJ 1 le_rfl, hGp 0 le_rfl, hGm 1 le_rfl⟩
  · rintro ⟨hL0, hJ0, hJ1, hGp0, hGm1⟩
    have hGp_nat : ∀ k : ℕ, rep.gPlus k v = 0 := by
      intro k; induction k with
      | zero => simpa using hGp0
      | succ k ih =>
        have hc := LinearMap.congr_fun (comm_J_gPlus rep 1 k) v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, ih, hJ1, map_zero, sub_self] at hc
        simpa [add_comm] using hc.symm
    have hGp : ∀ n : ℤ, 0 ≤ n → rep.gPlus n v = 0 := fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact hGp_nat k
    have hGm_nat : ∀ k : ℕ, rep.gMinus (k + 1) v = 0 := by
      intro k; induction k with
      | zero => simpa using hGm1
      | succ k ih =>
        have hc := LinearMap.congr_fun (comm_J_gMinus rep 1 (k + 1)) v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
          ih, hJ1, map_zero, sub_self, zero_eq_neg] at hc
        simpa [add_comm, add_left_comm] using hc
    have hGm : ∀ n : ℤ, 1 ≤ n → rep.gMinus n v = 0 := fun n hn ↦ by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
      rw [show n = (k : ℤ) + 1 by omega]; exact hGm_nat k
    have hLJ_ge2 : ∀ n : ℤ, 2 ≤ n → rep.L n v = 0 ∧ rep.J n v = 0 := fun n hn ↦ by
      have hne0 : n ≠ 0 := by omega
      have ha1 := LinearMap.congr_fun (rep.anticomm_gPlus_gMinus (n - 1) 1) v
      have ha2 := LinearMap.congr_fun (rep.anticomm_gPlus_gMinus 0 n) v
      have hsub1 : (n - 1) + 1 = n := by omega
      simp only [hsub1, zero_add, hne0, ↓reduceIte, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, hGp (n - 1) (by omega), hGm 1 le_rfl, hGp 0 le_rfl,
        hGm n (by omega), map_zero, add_zero] at ha1 ha2
      rw [show (((n - 1 : ℤ) : ℚ) + 1 / 2 - ((1 : ℤ) - 1 / 2)) = (n : ℚ) - 1 by push_cast; ring]
        at ha1
      rw [show (((0 : ℤ) : ℚ) + 1 / 2 - ((n : ℤ) - 1 / 2)) = -((n : ℚ) - 1) by push_cast; ring,
        map_neg, neg_smul] at ha2
      have h4L : (4 : 𝕜) • rep.L n v = 0 := by
        have hsum := congrArg₂ (· + ·) ha1.symm ha2.symm
        simp only [add_zero] at hsum
        rw [show (2 : 𝕜) • rep.L n v + algebraMap ℚ 𝕜 ((n : ℚ) - 1) • rep.J n v +
            ((2 : 𝕜) • rep.L n v + -(algebraMap ℚ 𝕜 ((n : ℚ) - 1) • rep.J n v)) =
            (4 : 𝕜) • rep.L n v by rw [show (4 : 𝕜) = 2 + 2 by norm_num, add_smul]; abel] at hsum
        exact hsum
      have hL : rep.L n v = 0 := (smul_eq_zero.mp h4L).resolve_left (by norm_num)
      rw [hL, smul_zero, zero_add] at ha1
      have hqne : ((n : ℚ) - 1) ≠ 0 := by
        have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        linarith
      have hJ : rep.J n v = 0 := (smul_eq_zero.mp ha1.symm).resolve_left
        (by rw [map_eq_zero_iff _ (RingHom.injective (algebraMap ℚ 𝕜))]; exact hqne)
      exact ⟨hL, hJ⟩
    have hL1 : rep.L 1 v = 0 := by
      have ha := LinearMap.congr_fun (rep.anticomm_gPlus_gMinus 0 1) v
      simp only [zero_add, one_ne_zero, ↓reduceIte, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, hGp0, hGm1, map_zero, add_zero] at ha
      norm_num at ha
      exact (smul_eq_zero.mp ha.symm).resolve_left (by norm_num)
    refine ⟨hL0, hJ0, fun n hn ↦ ?_, fun n hn ↦ ?_, hGp, hGm⟩
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · exact hL1
      · exact (hLJ_ge2 n (by omega)).1
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · exact hJ1
      · exact (hLJ_ge2 n (by omega)).2

/-- A state `v : V` is chiral primary if it is NS primary and satisfies `G^+_{-1/2} v = 0`. -/
def IsChiralPrimary (v : V) (Δ Q : ℝ) : Prop := rep.IsNSPrimary v Δ Q ∧ rep.gPlus (-1) v = 0
@[simp, grind =] theorem isChiralPrimary_iff {v : V} {Δ Q : ℝ} :
    rep.IsChiralPrimary v Δ Q ↔ rep.IsNSPrimary v Δ Q ∧ rep.gPlus (-1) v = 0 := by rfl
/-- A state `v : V` is anti-chiral primary if it is NS primary and `G^-_{-1/2} v = 0`. -/
def IsAntiChiralPrimary (v : V) (Δ Q : ℝ) : Prop := rep.IsNSPrimary v Δ Q ∧ rep.gMinus 0 v = 0
@[simp, grind =] theorem isAntiChiralPrimary_iff {v : V} {Δ Q : ℝ} :
    rep.IsAntiChiralPrimary v Δ Q ↔ rep.IsNSPrimary v Δ Q ∧ rep.gMinus 0 v = 0 := by rfl

private lemma norm_sq_of_inner_smul_left {w v : V} {r : ℝ}
    (h : inner 𝕜 w w = inner 𝕜 (algebraMap ℝ 𝕜 r • v) v) : ‖w‖ ^ 2 = r * ‖v‖ ^ 2 := by
  rw [inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal] at h
  have hre := congrArg RCLike.re h
  rwa [inner_self_eq_norm_sq, RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hre

private lemma norm_sq_gMinus_neg {v : V} {Δ Q : ℝ} (hp : rep.IsNSPrimary v Δ Q) (k : ℕ) :
    ‖rep.gMinus (-k) v‖ ^ 2 =
      (2 * Δ + (2 * (k : ℝ) + 1) * Q + (((k : ℝ) ^ 2 + k) / 3) * rep.c) * ‖v‖ ^ 2 := by
  have hanti := LinearMap.congr_fun (rep.anticomm_gPlus_gMinus k (-k)) v
  simp only [add_neg_cancel, ↓reduceIte, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, hp.2.2.2.2.1 k (Int.natCast_nonneg k), map_zero,
    add_zero, hp.1, hp.2.1, Int.cast_neg, Int.cast_natCast] at hanti
  rw [show ((k : ℚ) + 1 / 2 - (-(k : ℚ) - 1 / 2)) = 2 * k + 1 by ring,
    show (((k : ℚ) + 1 / 2) ^ 2 - 1 / 4) / 3 = ((k : ℚ) ^ 2 + k) / 3 by ring] at hanti
  refine norm_sq_of_inner_smul_left (𝕜 := 𝕜) ?_
  rw [show inner 𝕜 (rep.gMinus (-k) v) (rep.gMinus (-k) v) =
      inner 𝕜 (rep.gPlus k (rep.gMinus (-k) v)) v by
    simpa [gPlus_def, gMinus_def] using (rep.gPlus_adjoint k (rep.gMinus (-k) v) v).symm,
    hanti, IsScalarTower.algebraMap_apply ℚ ℝ 𝕜,
    show algebraMap ℚ ℝ (2 * (k : ℚ) + 1) = 2 * (k : ℝ) + 1 by simp,
    show algebraMap ℚ ℝ (((k : ℚ) ^ 2 + k) / 3) = ((k : ℝ) ^ 2 + k) / 3 by simp]
  simp only [← map_ofNat (algebraMap ℝ 𝕜) 2, smul_smul, ← map_mul, ← add_smul, ← map_add]

/-- Norm-squared identity `‖G^-_{-1/2} v‖^2 = (2 * Δ + Q) * ‖v‖^2` for an NS primary state `v`. -/
theorem norm_sq_gMinus_zero_of_isNSPrimary {v : V} {Δ Q : ℝ} (hp : rep.IsNSPrimary v Δ Q) :
    ‖rep.gMinus 0 v‖ ^ 2 = (2 * Δ + Q) * ‖v‖ ^ 2 := by simpa using norm_sq_gMinus_neg rep hp 0
/-- Norm-squared identity `‖G^+_{-1/2} v‖^2 = (2 * Δ - Q) * ‖v‖^2` for an NS primary `v`. -/
theorem norm_sq_gPlus_neg_one_of_isNSPrimary {v : V} {Δ Q : ℝ} (hp : rep.IsNSPrimary v Δ Q) :
    ‖rep.gPlus (-1) v‖ ^ 2 = (2 * Δ - Q) * ‖v‖ ^ 2 := by
  have hanti := LinearMap.congr_fun rep.gPlus_neg_one_anticomm_gMinus_one v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    hp.2.2.2.2.2 1 le_rfl, map_zero, zero_add, hp.1, hp.2.1] at hanti
  refine norm_sq_of_inner_smul_left (𝕜 := 𝕜) ?_
  calc inner 𝕜 (rep.gPlus (-1) v) (rep.gPlus (-1) v)
      = inner 𝕜 v (rep.gMinus 1 (rep.gPlus (-1) v)) := by
        simpa [gPlus_def, gMinus_def] using rep.gPlus_adjoint (-1) v (rep.gPlus (-1) v)
    _ = inner 𝕜 v (algebraMap ℝ 𝕜 (2 * Δ - Q) • v) := by
        rw [hanti, ← map_ofNat (algebraMap ℝ 𝕜) 2, smul_smul, ← map_mul, ← sub_smul, ← map_sub]
    _ = inner 𝕜 (algebraMap ℝ 𝕜 (2 * Δ - Q) • v) v := by
        rw [inner_smul_right, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]

private lemma nonneg_of_norm_sq {v w : V} {r : ℝ} (hv : v ≠ 0) (hw : ‖w‖ ^ 2 = r * ‖v‖ ^ 2) :
    0 ≤ r := nonneg_of_mul_nonneg_left (by rw [← hw]; positivity) (pow_pos (norm_pos_iff.mpr hv) 2)
private lemma eq_zero_iff_of_norm_sq {v w : V} {r : ℝ} (hv : v ≠ 0) (hw : ‖w‖ ^ 2 = r * ‖v‖ ^ 2) :
    w = 0 ↔ r = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, hw, mul_eq_zero]
  simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]

/-- Unitarity inequality `2 * Δ - Q ≥ 0` for any nonzero NS primary state `v`. -/
theorem two_mul_weight_sub_charge_nonneg_of_isNSPrimary {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : 0 ≤ 2 * Δ - Q :=
  nonneg_of_norm_sq hv (norm_sq_gPlus_neg_one_of_isNSPrimary rep hp)
/-- Unitarity inequality `2 * Δ + Q ≥ 0` for any nonzero NS primary state `v`. -/
theorem two_mul_weight_add_charge_nonneg_of_isNSPrimary {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : 0 ≤ 2 * Δ + Q :=
  nonneg_of_norm_sq hv (norm_sq_gMinus_zero_of_isNSPrimary rep hp)
/-- The $N = 2$ NS unitarity bound `|Q| / 2 ≤ Δ` for any nonzero NS primary state `v`. -/
theorem abs_charge_div_two_le_weight_of_isNSPrimary {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : |Q| / 2 ≤ Δ := by
  have h1 := two_mul_weight_sub_charge_nonneg_of_isNSPrimary rep hv hp
  have h2 := two_mul_weight_add_charge_nonneg_of_isNSPrimary rep hv hp
  linarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -((2 : ℝ) * Δ) ≤ Q ∧ Q ≤ 2 * Δ)]

/-- A nonzero NS primary state `v` satisfies `G^+_{-1/2} v = 0` iff `Δ = Q / 2`. -/
theorem gPlus_neg_one_eq_zero_iff_weight_eq_half_charge {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : rep.gPlus (-1) v = 0 ↔ Δ = Q / 2 := by
  rw [eq_zero_iff_of_norm_sq hv (norm_sq_gPlus_neg_one_of_isNSPrimary rep hp)]
  constructor <;> (intro _; linarith)
/-- A nonzero NS primary state `v` is chiral primary iff `Δ = Q / 2`. -/
theorem isChiralPrimary_iff_weight_eq_half_charge {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : rep.IsChiralPrimary v Δ Q ↔ Δ = Q / 2 := by
  rw [isChiralPrimary_iff, and_iff_right hp,
    gPlus_neg_one_eq_zero_iff_weight_eq_half_charge rep hv hp]
/-- A nonzero NS primary state `v` satisfies `G^-_{-1/2} v = 0` iff `Δ = -Q / 2`. -/
theorem gMinus_zero_eq_zero_iff_weight_eq_neg_half_charge {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : rep.gMinus 0 v = 0 ↔ Δ = -Q / 2 := by
  rw [eq_zero_iff_of_norm_sq hv (norm_sq_gMinus_zero_of_isNSPrimary rep hp)]
  constructor <;> (intro _; linarith)
/-- A nonzero NS primary state `v` is anti-chiral primary iff `Δ = -Q / 2`. -/
theorem isAntiChiralPrimary_iff_weight_eq_neg_half_charge {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : rep.IsAntiChiralPrimary v Δ Q ↔ Δ = -Q / 2 := by
  rw [isAntiChiralPrimary_iff, and_iff_right hp,
    gMinus_zero_eq_zero_iff_weight_eq_neg_half_charge rep hv hp]
/-- For a nonzero chiral primary state `v`, `G^-_{-1/2} v = 0` if and only if `Q = 0`. -/
theorem chiralPrimary_gMinus_neg_half_eq_zero_iff {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hch : rep.IsChiralPrimary v Δ Q) : rep.gMinus 0 v = 0 ↔ Q = 0 := by
  have hΔ := (isChiralPrimary_iff_weight_eq_half_charge rep hv hch.1).mp hch
  rw [gMinus_zero_eq_zero_iff_weight_eq_neg_half_charge rep hv hch.1, hΔ]
  constructor <;> (intro _; linarith)
/-- Every nonzero chiral primary state has nonnegative charge, and `G^-_{-1/2} v ≠ 0` iff
`0 < Q`. -/
theorem chiralPrimary_gMinus_neg_half_ne_zero_iff {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hch : rep.IsChiralPrimary v Δ Q) : rep.gMinus 0 v ≠ 0 ↔ 0 < Q := by
  have hΔ := (isChiralPrimary_iff_weight_eq_half_charge rep hv hch.1).mp hch
  have hadd := two_mul_weight_add_charge_nonneg_of_isNSPrimary rep hv hch.1
  rw [ne_eq, chiralPrimary_gMinus_neg_half_eq_zero_iff rep hv hch]
  exact ⟨fun hne ↦ lt_of_le_of_ne (by linarith) (Ne.symm hne), fun hpos heq ↦ by linarith⟩

/-- In any NS unitary representation with a nonzero NS primary state, `0 ≤ rep.c`. -/
theorem central_nonneg_of_isNSPrimary {v : V} {Δ Q : ℝ} (hv : v ≠ 0)
    (hp : rep.IsNSPrimary v Δ Q) : 0 ≤ rep.c := by
  by_contra hc; have hkpos : 0 < (-rep.c) := neg_pos.mpr (lt_of_not_ge hc)
  obtain ⟨k, hk⟩ := exists_nat_gt ((12 * (|Δ| + |Q| + 1)) / (-rep.c))
  have hk1 : 12 * (|Δ| + |Q| + 1) < (k : ℝ) * (-rep.c) := (div_lt_iff₀ hkpos).mp hk
  have hm := nonneg_of_norm_sq hv (norm_sq_gMinus_neg rep hp k)
  have hk0 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun hz ↦ by
    have : 0 < (12 * (|Δ| + |Q| + 1)) / (-rep.c) := div_pos (by positivity) hkpos
    simp [hz] at hk; linarith)
  have h1 : 2 * Δ ≤ 2 * |Δ| := by linarith [le_abs_self Δ]
  have h2 : (2 * (k : ℝ) + 1) * Q ≤ (2 * (k : ℝ) + 1) * |Q| :=
    mul_le_mul_of_nonneg_left (le_abs_self Q) (by positivity)
  have hquad : (4 * (k : ℝ)) * (|Δ| + |Q| + 1) < (((k : ℝ) ^ 2 + k) / 3) * (-rep.c) := by
    nlinarith [mul_lt_mul_of_pos_left hk1 (by linarith : 0 < (k : ℝ) / 3)]
  nlinarith [abs_nonneg Δ, abs_nonneg Q]
end
end NSUnitaryRepresentation

/-- Concrete 1-dimensional vacuum representation `(V = 𝕜, c = 0)`. -/
noncomputable def vacuumNSUnitaryRepresentation (𝕜 : Type*) [RCLike 𝕜] :
    NSUnitaryRepresentation 𝕜 𝕜 where
  toLinearMap := 0; c := 0; map_C := by simp
  map_bracket _ _ := by simp
  L_zero_isSymmetric := LinearMap.IsSymmetric.zero; J_zero_isSymmetric := LinearMap.IsSymmetric.zero
  gPlus_adjoint _ _ _ := by simp
@[simp] theorem vacuumNSUnitaryRepresentation_toLinearMap (𝕜 : Type*) [RCLike 𝕜] :
    (vacuumNSUnitaryRepresentation 𝕜).toLinearMap = 0 := by rfl
@[simp] theorem vacuumNSUnitaryRepresentation_c (𝕜 : Type*) [RCLike 𝕜] :
    (vacuumNSUnitaryRepresentation 𝕜).c = 0 := by rfl
/-- The unit vector `1 : 𝕜` in `vacuumNSUnitaryRepresentation 𝕜` is an NS primary state with
`Δ = 0`, `Q = 0`. -/
theorem isNSPrimary_vacuumNSUnitaryRepresentation_one (𝕜 : Type*) [RCLike 𝕜] :
    (vacuumNSUnitaryRepresentation 𝕜).IsNSPrimary (1 : 𝕜) 0 0 :=
  ⟨by simp [NSUnitaryRepresentation.L_def], by simp [NSUnitaryRepresentation.J_def],
    fun _ _ ↦ by simp [NSUnitaryRepresentation.L_def],
    fun _ _ ↦ by simp [NSUnitaryRepresentation.J_def],
    fun _ _ ↦ by simp [NSUnitaryRepresentation.gPlus_def],
    fun _ _ ↦ by simp [NSUnitaryRepresentation.gMinus_def]⟩
/-- The unit vector `1 : 𝕜` in `vacuumNSUnitaryRepresentation 𝕜` is chiral and anti-chiral primary.
-/
theorem isChiralPrimary_vacuumNSUnitaryRepresentation_one (𝕜 : Type*) [RCLike 𝕜] :
    (vacuumNSUnitaryRepresentation 𝕜).IsChiralPrimary (1 : 𝕜) 0 0 ∧
      (vacuumNSUnitaryRepresentation 𝕜).IsAntiChiralPrimary (1 : 𝕜) 0 0 :=
  ⟨⟨isNSPrimary_vacuumNSUnitaryRepresentation_one 𝕜, by simp [NSUnitaryRepresentation.gPlus_def]⟩,
    ⟨isNSPrimary_vacuumNSUnitaryRepresentation_one 𝕜,
      by simp [NSUnitaryRepresentation.gMinus_def]⟩⟩
end UnitaryNS

end N2Superconformal

end LieSuperalgebra
