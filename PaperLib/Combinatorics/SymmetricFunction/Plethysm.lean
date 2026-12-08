module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Graded Completion of Symmetric Functions and the Adjoint Operator $H^\perp$

This module constructs the graded completion
`TauCeti.SymmetricFunction.CompletedSymmetricFunction R`
($\widehat{\Lambda}_R = \prod_{n \ge 0} \Lambda_R^n$) of the ring of symmetric functions,
defines the canonical embedding $\iota : \Lambda_R \hookrightarrow \widehat{\Lambda}_R$
(`ofSymmetricFunction`), the total homogeneous symmetric series `totalH` ($H = \sum_n h_n$) and
its positive-degree tail `totalHPos`, the completed antipode `antipodeCompleted`, the extended
Hall pairing `hallInnerCompleted` and tensor-square Hopf pairing `biHallInner`, and the
Hall-adjoint operator `adjMulTotalH` ($H^\perp$) satisfying $\Delta(H^\perp f) =$
$(\mathrm{id} \otimes H^\perp)(\Delta f) = (H^\perp \otimes \mathrm{id})(\Delta f)$.

## Main declarations

- `TauCeti.SymmetricFunction.CompletedSymmetricFunction`,
  `TauCeti.SymmetricFunction.ofSymmetricFunction`,
  `TauCeti.SymmetricFunction.totalH`, `TauCeti.SymmetricFunction.totalHPos`,
  `TauCeti.SymmetricFunction.antipodeCompleted`, `TauCeti.SymmetricFunction.hallInnerCompleted`,
  `TauCeti.SymmetricFunction.biHallInner`, `TauCeti.SymmetricFunction.adjMulTotalH`
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum Finset MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

/-! ## Graded completion $\widehat{\Lambda}_R$ of symmetric functions -/

/-- **Completed symmetric functions** $\widehat{\Lambda}_R = \prod_{n \ge 0} \Lambda_R^n$ over a
commutative semiring $R$, equipped with Cauchy-convolution multiplication across degrees. -/
@[ext]
structure CompletedSymmetricFunction (R : Type*) [CommSemiring R] where
  /-- The homogeneous component in degree `n`. -/
  coeff : ∀ n : ℕ, stableSymmetricSubmodule R n

namespace CompletedSymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Zero element of `CompletedSymmetricFunction R`. -/
noncomputable instance instZero : Zero (CompletedSymmetricFunction R) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Degreewise addition on `CompletedSymmetricFunction R`. -/
noncomputable instance instAdd : Add (CompletedSymmetricFunction R) :=
  ⟨fun F G ↦ ⟨fun n ↦ F.coeff n + G.coeff n⟩⟩

/-- Degreewise `R`-scalar multiplication on `CompletedSymmetricFunction R`. -/
noncomputable instance instSMul : SMul R (CompletedSymmetricFunction R) :=
  ⟨fun c F ↦ ⟨fun n ↦ c • F.coeff n⟩⟩

@[simp, grind =] theorem zero_coeff (n : ℕ) :
    (0 : CompletedSymmetricFunction R).coeff n = 0 := (rfl)

@[simp, grind =] theorem add_coeff (F G : CompletedSymmetricFunction R) (n : ℕ) :
    (F + G).coeff n = F.coeff n + G.coeff n := (rfl)

@[simp, grind =] theorem smul_coeff (c : R) (F : CompletedSymmetricFunction R) (n : ℕ) :
    (c • F).coeff n = c • F.coeff n := (rfl)

/-- Additive commutative monoid structure on `CompletedSymmetricFunction R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (CompletedSymmetricFunction R) where
  add_assoc F G H := CompletedSymmetricFunction.ext <| funext fun n ↦
    add_assoc (F.coeff n) (G.coeff n) (H.coeff n)
  zero_add F := CompletedSymmetricFunction.ext <| funext fun n ↦ zero_add (F.coeff n)
  add_zero F := CompletedSymmetricFunction.ext <| funext fun n ↦ add_zero (F.coeff n)
  add_comm F G := CompletedSymmetricFunction.ext <| funext fun n ↦ add_comm (F.coeff n) (G.coeff n)
  nsmul k F := ⟨fun n ↦ k • F.coeff n⟩
  nsmul_zero F := CompletedSymmetricFunction.ext <| funext fun n ↦ zero_nsmul (F.coeff n)
  nsmul_succ k F := CompletedSymmetricFunction.ext <| funext fun n ↦ succ_nsmul (F.coeff n) k

@[simp, grind =] theorem sum_coeff {ι : Type*} (s : Finset ι)
    (f : ι → CompletedSymmetricFunction R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => rw [Finset.sum_cons, add_coeff, ih, Finset.sum_cons]

/-- Multiplicative identity of `CompletedSymmetricFunction R` (`1` in degree `0`, `0` above). -/
noncomputable instance instOne : One (CompletedSymmetricFunction R) where
  one := ⟨fun n ↦ if h : n = 0 then h ▸ stableSymmetricOne R else 0⟩

theorem one_coeff (n : ℕ) :
    (1 : CompletedSymmetricFunction R).coeff n =
      if h : n = 0 then h ▸ stableSymmetricOne R else 0 := (rfl)

@[simp, grind =] theorem one_coeff_zero :
    (1 : CompletedSymmetricFunction R).coeff 0 = stableSymmetricOne R := by
  rw [one_coeff, dite_eq_left rfl]

@[simp, grind =] theorem one_coeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (1 : CompletedSymmetricFunction R).coeff n = 0 := by
  rw [one_coeff, dite_eq_right hn]

/-- Cauchy-convolution multiplication on `CompletedSymmetricFunction R`. -/
noncomputable instance instMul : Mul (CompletedSymmetricFunction R) where
  mul F G := ⟨fun n ↦ ∑ p ∈ (Finset.antidiagonal n).attach,
    (mem_antidiagonal.mp p.2) ▸ stableSymmetricMul R p.1.1 p.1.2 (F.coeff p.1.1) (G.coeff p.1.2)⟩

theorem mul_coeff (F G : CompletedSymmetricFunction R) (n : ℕ) :
    (F * G).coeff n = ∑ p ∈ (Finset.antidiagonal n).attach,
      (mem_antidiagonal.mp p.2) ▸
        stableSymmetricMul R p.1.1 p.1.2 (F.coeff p.1.1) (G.coeff p.1.2) := (rfl)

@[simp, grind =] theorem coe_stableSymmetricProj_mul_coeff (F G : CompletedSymmetricFunction R)
    (n d : ℕ) :
    (stableSymmetricProj R n d ((F * G).coeff n) : MvPolynomial (Fin d) R) =
      ∑ p ∈ Finset.antidiagonal n,
        (stableSymmetricProj R p.1 d (F.coeff p.1) : MvPolynomial (Fin d) R) *
          stableSymmetricProj R p.2 d (G.coeff p.2) := by
  rw [mul_coeff, map_sum, Submodule.coe_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hp⟩ _ ↦ ?_
  have hab : a + b = n := mem_antidiagonal.mp hp
  subst hab
  exact coe_stableSymmetricProj_stableSymmetricMul d (F.coeff a) (G.coeff b)

@[simp] theorem coe_stableSymmetricProj_one_coeff (n d : ℕ) :
    (stableSymmetricProj R n d ((1 : CompletedSymmetricFunction R).coeff n) :
        MvPolynomial (Fin d) R) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- Extensionality of `CompletedSymmetricFunction R` via finite-alphabet projections. -/
theorem ext_proj {F G : CompletedSymmetricFunction R}
    (h : ∀ n d, (stableSymmetricProj R n d (F.coeff n) : MvPolynomial (Fin d) R) =
      stableSymmetricProj R n d (G.coeff n)) : F = G :=
  CompletedSymmetricFunction.ext <| funext fun n ↦
    stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (h n d)

/-- Commutative semiring structure on `CompletedSymmetricFunction R`. -/
noncomputable instance instCommSemiring : CommSemiring (CompletedSymmetricFunction R) where
  mul_assoc F G H := ext_proj fun n d ↦ by
    simp only [coe_stableSymmetricProj_mul_coeff, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n fun a b c ↦
      (stableSymmetricProj R a d (F.coeff a) : MvPolynomial (Fin d) R) *
        (stableSymmetricProj R b d (G.coeff b) * stableSymmetricProj R c d (H.coeff c))
  one_mul F := ext_proj fun n d ↦ by
    rw [coe_stableSymmetricProj_mul_coeff]
    rcases n with _ | m
    · simp
    · rw [Finset.Nat.sum_antidiagonal_succ]; simp
  mul_one F := ext_proj fun n d ↦ by
    rw [coe_stableSymmetricProj_mul_coeff]
    rcases n with _ | m
    · simp
    · rw [Finset.Nat.sum_antidiagonal_succ']; simp
  zero_mul F := ext_proj fun n d ↦ by simp
  mul_zero F := ext_proj fun n d ↦ by simp
  left_distrib F G H := ext_proj fun n d ↦ by
    simp [coe_stableSymmetricProj_mul_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib F G H := ext_proj fun n d ↦ by
    simp [coe_stableSymmetricProj_mul_coeff, add_mul, Finset.sum_add_distrib]
  mul_comm F G := ext_proj fun n d ↦ by
    rw [coe_stableSymmetricProj_mul_coeff, coe_stableSymmetricProj_mul_coeff,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  natCast k := ⟨fun n ↦ if h : n = 0 then h ▸ (k • stableSymmetricOne R) else 0⟩
  natCast_zero := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  natCast_succ k := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [succ_nsmul]
    · simp [hn]

/-- Module structure over `R` on `CompletedSymmetricFunction R`. -/
noncomputable instance instModule : Module R (CompletedSymmetricFunction R) where
  one_smul F := CompletedSymmetricFunction.ext <| funext fun n ↦ one_smul R (F.coeff n)
  mul_smul r s F := CompletedSymmetricFunction.ext <| funext fun n ↦ mul_smul r s (F.coeff n)
  smul_zero r := CompletedSymmetricFunction.ext <| funext fun _ ↦ smul_zero r
  smul_add r F G := CompletedSymmetricFunction.ext <| funext fun n ↦
    smul_add r (F.coeff n) (G.coeff n)
  add_smul r s F := CompletedSymmetricFunction.ext <| funext fun n ↦ add_smul r s (F.coeff n)
  zero_smul F := CompletedSymmetricFunction.ext <| funext fun n ↦ zero_smul R (F.coeff n)

/-- `R`-algebra structure on `CompletedSymmetricFunction R`. -/
noncomputable instance instAlgebra : Algebra R (CompletedSymmetricFunction R) :=
  Algebra.ofModule
    (fun r F G ↦ ext_proj fun n d ↦ by
      rw [coe_stableSymmetricProj_mul_coeff, smul_coeff, map_smul, Submodule.coe_smul,
        coe_stableSymmetricProj_mul_coeff, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_coeff, map_smul, Submodule.coe_smul, smul_mul_assoc])
    (fun r F G ↦ ext_proj fun n d ↦ by
      rw [coe_stableSymmetricProj_mul_coeff, smul_coeff, map_smul, Submodule.coe_smul,
        coe_stableSymmetricProj_mul_coeff, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_coeff, map_smul, Submodule.coe_smul, mul_smul_comm])

@[simp, grind =] theorem algebraMap_coeff_zero (r : R) :
    (algebraMap R (CompletedSymmetricFunction R) r).coeff 0 = r • stableSymmetricOne R := by
  rw [Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff_zero]

@[simp, grind =] theorem algebraMap_coeff_of_ne_zero (r : R) {n : ℕ} (hn : n ≠ 0) :
    (algebraMap R (CompletedSymmetricFunction R) r).coeff n = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff_of_ne_zero hn, smul_zero]

@[simp, grind =] theorem natCast_coeff_zero (m : ℕ) :
    (m : CompletedSymmetricFunction R).coeff 0 = m • stableSymmetricOne R := by
  rw [← map_natCast (algebraMap R (CompletedSymmetricFunction R)) m, algebraMap_coeff_zero,
    Nat.cast_smul_eq_nsmul]

@[simp, grind =] theorem natCast_coeff_of_ne_zero (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (m : CompletedSymmetricFunction R).coeff n = 0 := by
  rw [← map_natCast (algebraMap R (CompletedSymmetricFunction R)) m,
    algebraMap_coeff_of_ne_zero _ hn]

@[simp, grind =] theorem mul_coeff_zero (F G : CompletedSymmetricFunction R) :
    (F * G).coeff 0 = stableSymmetricMul R 0 0 (F.coeff 0) (G.coeff 0) := by
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [coe_stableSymmetricProj_mul_coeff, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  exact (coe_stableSymmetricProj_stableSymmetricMul d (F.coeff 0) (G.coeff 0)).symm

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Degreewise negation on `CompletedSymmetricFunction R`. -/
noncomputable instance instNeg : Neg (CompletedSymmetricFunction R) :=
  ⟨fun F ↦ ⟨fun n ↦ -F.coeff n⟩⟩

/-- Degreewise subtraction on `CompletedSymmetricFunction R`. -/
noncomputable instance instSub : Sub (CompletedSymmetricFunction R) :=
  ⟨fun F G ↦ ⟨fun n ↦ F.coeff n - G.coeff n⟩⟩

@[simp, grind =] theorem neg_coeff (F : CompletedSymmetricFunction R) (n : ℕ) :
    (-F).coeff n = -F.coeff n := (rfl)

@[simp, grind =] theorem sub_coeff (F G : CompletedSymmetricFunction R) (n : ℕ) :
    (F - G).coeff n = F.coeff n - G.coeff n := (rfl)

/-- Additive commutative group structure on `CompletedSymmetricFunction R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (CompletedSymmetricFunction R) :=
  { instAddCommMonoid with
    neg := Neg.neg
    sub := Sub.sub
    sub_eq_add_neg := fun F G ↦ CompletedSymmetricFunction.ext <| funext fun n ↦
      sub_eq_add_neg (F.coeff n) (G.coeff n)
    zsmul := fun z F ↦ ⟨fun n ↦ z • F.coeff n⟩
    zsmul_zero' := fun F ↦ CompletedSymmetricFunction.ext <| funext fun n ↦ zero_zsmul (F.coeff n)
    zsmul_succ' := fun k F ↦ CompletedSymmetricFunction.ext <| funext fun n ↦
      SubNegMonoid.zsmul_succ' k (F.coeff n)
    zsmul_neg' := fun k F ↦ CompletedSymmetricFunction.ext <| funext fun n ↦
      SubNegMonoid.zsmul_neg' k (F.coeff n)
    neg_add_cancel := fun F ↦ CompletedSymmetricFunction.ext <| funext fun n ↦
      neg_add_cancel (F.coeff n) }

/-- Commutative ring structure on `CompletedSymmetricFunction R`. -/
noncomputable instance instCommRing : CommRing (CompletedSymmetricFunction R) :=
  { instCommSemiring, instAddCommGroup with
    intCast := fun z ↦ ⟨fun n ↦ if h : n = 0 then h ▸ (z • stableSymmetricOne R) else 0⟩
    intCast_ofNat := fun k ↦ CompletedSymmetricFunction.ext <| funext fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [natCast_zsmul]
      · simp [hn]
    intCast_negSucc := fun k ↦ CompletedSymmetricFunction.ext <| funext fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · change Int.negSucc k • stableSymmetricOne R =
          -((k + 1 : ℕ) : CompletedSymmetricFunction R).coeff 0
        rw [natCast_coeff_zero, negSucc_zsmul]
      · simp [hn] }

end CommRing

end CompletedSymmetricFunction

section CompletionBasics

variable (R : Type*) [CommSemiring R]

private noncomputable def ofSymmetricFunctionFun (f : SymmetricFunction R) :
    CompletedSymmetricFunction R :=
  ⟨fun n ↦ f n⟩

private theorem ofSymmetricFunctionFun_add (f g : SymmetricFunction R) :
    ofSymmetricFunctionFun R (f + g) =
      ofSymmetricFunctionFun R f + ofSymmetricFunctionFun R g :=
  CompletedSymmetricFunction.ext <| funext fun _ ↦ rfl

private theorem ofSymmetricFunctionFun_zero :
    ofSymmetricFunctionFun R 0 = 0 :=
  CompletedSymmetricFunction.ext <| funext fun _ ↦ rfl

/-- **Canonical algebra embedding** $\Lambda_R \hookrightarrow \widehat{\Lambda}_R$ reading each
homogeneous component `f n`. -/
noncomputable def ofSymmetricFunction : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R where
  toFun := ofSymmetricFunctionFun R
  map_one' := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    change ((1 : SymmetricFunction R) n) = (1 : CompletedSymmetricFunction R).coeff n
    rw [← of_stableSymmetricOne]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DirectSum.of_eq_same, CompletedSymmetricFunction.one_coeff_zero]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, CompletedSymmetricFunction.one_coeff_of_ne_zero hn]
  map_mul' f g := by
    induction f using DirectSum.induction_on with
    | zero => rw [zero_mul, ofSymmetricFunctionFun_zero, zero_mul]
    | add x y hx hy =>
      rw [add_mul, ofSymmetricFunctionFun_add, ofSymmetricFunctionFun_add, hx, hy, add_mul]
    | of a fa =>
      induction g using DirectSum.induction_on with
      | zero => rw [mul_zero, ofSymmetricFunctionFun_zero, mul_zero]
      | add x y hx hy =>
        rw [mul_add, ofSymmetricFunctionFun_add, ofSymmetricFunctionFun_add, hx, hy, mul_add]
      | of b gb =>
        refine CompletedSymmetricFunction.ext_proj fun n d ↦ ?_
        rw [DirectSum.of_mul_of, CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
        change (stableSymmetricProj R n d
            ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (a + b)
              (stableSymmetricMul R a b fa gb)) n) : MvPolynomial (Fin d) R) =
          ∑ p ∈ Finset.antidiagonal n,
            (stableSymmetricProj R p.1 d
              ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) a fa) p.1) :
                MvPolynomial (Fin d) R) *
              (stableSymmetricProj R p.2 d
                ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) b gb) p.2) :
                  MvPolynomial (Fin d) R)
        rcases eq_or_ne n (a + b) with rfl | hne
        · rw [DirectSum.of_eq_same, Finset.sum_eq_single (a, b)]
          · rw [DirectSum.of_eq_same, DirectSum.of_eq_same,
              coe_stableSymmetricProj_stableSymmetricMul]
          · rintro ⟨i, j⟩ hij hne_pair
            have hij' : i + j = a + b := mem_antidiagonal.mp hij
            by_cases hia : i = a
            · subst hia
              have hjb : j = b := Nat.add_left_cancel hij'
              subst hjb
              exact absurd rfl hne_pair
            · rw [DirectSum.of_eq_of_ne _ _ _ hia, map_zero, Submodule.coe_zero, zero_mul]
          · intro hab
            exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hab
        · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero, Submodule.coe_zero, eq_comm]
          refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
          have hij' : i + j = n := mem_antidiagonal.mp hij
          have hia : i ≠ a ∨ j ≠ b := by omega
          rcases hia with hia | hjb
          · rw [DirectSum.of_eq_of_ne _ _ _ hia, map_zero, Submodule.coe_zero, zero_mul]
          · rw [DirectSum.of_eq_of_ne _ _ _ hjb, map_zero, Submodule.coe_zero, mul_zero]
  map_zero' := ofSymmetricFunctionFun_zero R
  map_add' := ofSymmetricFunctionFun_add R
  commutes' r := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    change (algebraMap R (SymmetricFunction R) r) n =
      (algebraMap R (CompletedSymmetricFunction R) r).coeff n
    rw [Algebra.algebraMap_eq_smul_one, ← of_stableSymmetricOne, ← DirectSum.of_smul]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DirectSum.of_eq_same, CompletedSymmetricFunction.algebraMap_coeff_zero]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn,
        CompletedSymmetricFunction.algebraMap_coeff_of_ne_zero r hn]

/-- Definitional expansion of `ofSymmetricFunction` in degree `n`. -/
@[simp, grind =] theorem ofSymmetricFunction_coeff
    (f : SymmetricFunction R) (n : ℕ) :
    (ofSymmetricFunction R f).coeff n = f n := (rfl)

/-- `ofSymmetricFunction R` is injective. -/
theorem ofSymmetricFunction_injective : Function.Injective (ofSymmetricFunction R) := by
  intro f g h
  exact DirectSum.ext fun n ↦ congrArg (fun F ↦ F.coeff n) h

/-- **Total complete homogeneous series** $H = \sum_{n \ge 0} h_n \in \widehat{\Lambda}_R$. -/
noncomputable def totalH : CompletedSymmetricFunction R :=
  ⟨fun n ↦ stableHsymm R n⟩

/-- Definitional expansion of `totalH`. -/
theorem totalH_def : totalH R = ⟨fun n ↦ stableHsymm R n⟩ := (rfl)

@[simp, grind =] theorem totalH_coeff (n : ℕ) :
    (totalH R).coeff n = stableHsymm R n := (rfl)

/-- **Positive-degree complete homogeneous series** $H_+ = \sum_{n \ge 1} h_n \in
\widehat{\Lambda}_R$. -/
noncomputable def totalHPos : CompletedSymmetricFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else stableHsymm R n⟩

/-- Definitional expansion of `totalHPos`. -/
theorem totalHPos_def :
    totalHPos R = ⟨fun n ↦ if n = 0 then 0 else stableHsymm R n⟩ := (rfl)

theorem totalHPos_coeff (n : ℕ) :
    (totalHPos R).coeff n = if n = 0 then 0 else stableHsymm R n := (rfl)

@[simp, grind =] theorem totalHPos_coeff_zero :
    (totalHPos R).coeff 0 = 0 := by rw [totalHPos_coeff, ite_eq_left rfl]

@[simp, grind =] theorem totalHPos_coeff_of_ne_zero {n : ℕ}
    (hn : n ≠ 0) : (totalHPos R).coeff n = stableHsymm R n := by
  rw [totalHPos_coeff, ite_eq_right hn]

/-- Decomposition $H = 1 + H_+$ in $\widehat{\Lambda}_R$. -/
theorem totalH_eq_one_add_totalHPos : totalH R = 1 + totalHPos R :=
  CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

end CompletionBasics

section AntipodeAndHallCompleted

variable (R : Type*) [CommRing R]

private noncomputable def antipodeCompletedHom :
    CompletedSymmetricFunction R →ₐ[R] CompletedSymmetricFunction R where
  toFun F := ⟨fun n ↦ (-1 : R) ^ n • stableOmega R n (F.coeff n)⟩
  map_one' := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  map_mul' F G := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    have hsum : (F * G).coeff n =
        ∑ p ∈ Finset.antidiagonal n,
          ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) p.1 (F.coeff p.1) *
            DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) p.2 (G.coeff p.2)) n) := by
      refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
      rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
      have hab : a + b = n := mem_antidiagonal.mp hp
      subst hab
      rw [DirectSum.of_mul_of, DirectSum.of_eq_same, gMul_mul_stableSymmetricSubmodule,
        coe_stableSymmetricProj_stableSymmetricMul]
    have hFG : (-1 : R) ^ n • stableOmega R n ((F * G).coeff n) =
        ∑ p ∈ Finset.antidiagonal n,
          ((antipodeAlgEquiv R
              (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) p.1 (F.coeff p.1)) *
            antipodeAlgEquiv R
              (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) p.2 (G.coeff p.2))) n) := by
      rw [hsum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
      have hab : a + b = n := mem_antidiagonal.mp hp
      subst hab
      rw [← map_mul (antipodeAlgEquiv R), ← antipode_eq_antipodeAlgEquiv, antipode_apply_degree]
    dsimp only
    rw [hFG]
    refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
    have hab : a + b = n := mem_antidiagonal.mp hp
    subst hab
    rw [← antipode_eq_antipodeAlgEquiv, ← antipode_eq_antipodeAlgEquiv, antipode_of, antipode_of,
      DirectSum.of_mul_of, DirectSum.of_eq_same, gMul_mul_stableSymmetricSubmodule,
      coe_stableSymmetricProj_stableSymmetricMul]
  map_zero' := CompletedSymmetricFunction.ext <| funext fun n ↦ by simp
  map_add' F G := CompletedSymmetricFunction.ext <| funext fun n ↦ by simp [smul_add]
  commutes' r := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

private theorem antipodeCompletedHom_involutive (F : CompletedSymmetricFunction R) :
    antipodeCompletedHom R (antipodeCompletedHom R F) = F :=
  CompletedSymmetricFunction.ext <| funext fun n ↦ by
    change (-1 : R) ^ n • stableOmega R n ((-1 : R) ^ n • stableOmega R n (F.coeff n)) = F.coeff n
    rw [map_smul, stableOmega_stableOmega, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_smul]

/-- **Completed Hopf antipode** $\widehat{S} : \widehat{\Lambda}_R \simeq_{\mathrm{Alg}}
\widehat{\Lambda}_R$ acting in degree $n$ by $(-1)^n \omega_n$. -/
noncomputable def antipodeCompleted :
    CompletedSymmetricFunction R ≃ₐ[R] CompletedSymmetricFunction R :=
  AlgEquiv.ofAlgHom (antipodeCompletedHom R) (antipodeCompletedHom R)
    (AlgHom.ext <| antipodeCompletedHom_involutive R)
    (AlgHom.ext <| antipodeCompletedHom_involutive R)

@[simp, grind =] theorem antipodeCompleted_coeff
    (F : CompletedSymmetricFunction R) (n : ℕ) :
    (antipodeCompleted R F).coeff n = (-1 : R) ^ n • stableOmega R n (F.coeff n) := (rfl)

@[simp, grind =] theorem antipodeCompleted_antipodeCompleted
    (F : CompletedSymmetricFunction R) :
    antipodeCompleted R (antipodeCompleted R F) = F :=
  antipodeCompletedHom_involutive R F

/-- `antipodeCompleted` extends `antipodeAlgEquiv` along `ofSymmetricFunction`. -/
@[simp, grind =] theorem antipodeCompleted_ofSymmetricFunction
    (f : SymmetricFunction R) :
    antipodeCompleted R (ofSymmetricFunction R f) =
      ofSymmetricFunction R (antipodeAlgEquiv R f) :=
  CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rw [antipodeCompleted_coeff, ofSymmetricFunction_coeff, ofSymmetricFunction_coeff,
      ← antipode_eq_antipodeAlgEquiv, antipode_apply_degree]

/-- **Reciprocal series identity** $H \cdot \widehat{S}(H) = 1$ in $\widehat{\Lambda}_R$. -/
theorem totalH_mul_antipodeCompleted_totalH :
    totalH R * antipodeCompleted R (totalH R) = 1 := by
  refine CompletedSymmetricFunction.ext <| funext fun n ↦ ?_
  have hrel := congrArg (fun x : SymmetricFunction R ↦ x n)
    (sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R n)
  have hlhs : (totalH R * antipodeCompleted R (totalH R)).coeff n =
      ((∑ i ∈ Finset.range (n + 1),
        (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) i (stableHsymm R i) :
          SymmetricFunction R) *
          ((-1 : SymmetricFunction R) ^ (n - i) *
            DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (n - i)
              (stableEsymm R (n - i)))) n) := by
    refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      ← homogeneousComponent_specialization, map_sum, map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (stableSymmetricProj R i d ((totalH R).coeff i) : MvPolynomial (Fin d) R) *
          stableSymmetricProj R j d ((antipodeCompleted R (totalH R)).coeff j))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsm : (-1 : SymmetricFunction R) ^ (n - i) *
        DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (n - i) (stableEsymm R (n - i)) =
        DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (n - i)
          ((-1 : R) ^ (n - i) • stableEsymm R (n - i)) := by
      rw [DirectSum.of_smul, Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hsm, map_mul, specialization_of, specialization_of, map_smul, Submodule.coe_smul,
      totalH_coeff, antipodeCompleted_coeff, totalH_coeff, stableOmega_stableHsymm,
      map_smul, Submodule.coe_smul]
    have hhom : MvPolynomial.IsHomogeneous
        ((stableSymmetricProj R i d (stableHsymm R i) : MvPolynomial (Fin d) R) *
          (-1 : R) ^ (n - i) •
            (stableSymmetricProj R (n - i) d (stableEsymm R (n - i)) : MvPolynomial (Fin d) R))
        n := by
      have hsc : (-1 : R) ^ (n - i) •
          (stableSymmetricProj R (n - i) d (stableEsymm R (n - i)) : MvPolynomial (Fin d) R) =
          MvPolynomial.C ((-1 : R) ^ (n - i)) *
            (stableSymmetricProj R (n - i) d (stableEsymm R (n - i)) : MvPolynomial (Fin d) R) := by
        rw [Algebra.smul_def]; rfl
      have h1 : MvPolynomial.IsHomogeneous
          (stableSymmetricProj R i d (stableHsymm R i) : MvPolynomial (Fin d) R) i :=
        (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2
      have h2 : MvPolynomial.IsHomogeneous
          (stableSymmetricProj R (n - i) d (stableEsymm R (n - i)) : MvPolynomial (Fin d) R)
          (n - i) :=
        (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2
      have h3 : MvPolynomial.IsHomogeneous
          ((stableSymmetricProj R i d (stableHsymm R i) : MvPolynomial (Fin d) R) *
            (MvPolynomial.C ((-1 : R) ^ (n - i)) *
              (stableSymmetricProj R (n - i) d (stableEsymm R (n - i)) : MvPolynomial (Fin d) R)))
          (i + (0 + (n - i))) :=
        h1.mul ((MvPolynomial.isHomogeneous_C _ _).mul h2)
      have heq_deg : i + (0 + (n - i)) = n := by omega
      rw [hsc]
      exact (congrArg (MvPolynomial.IsHomogeneous _) heq_deg).mp h3
    rw [homogeneousComponent_of_mem hhom, ite_eq_left rfl]
  rw [hlhs, hrel]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left rfl, ← of_stableSymmetricOne, DirectSum.of_eq_same,
      CompletedSymmetricFunction.one_coeff_zero]
  · rw [ite_eq_right hn, DirectSum.zero_apply,
      CompletedSymmetricFunction.one_coeff_of_ne_zero hn]

variable {R}

/-- **Completed Hall pairing** $\langle f, G \rangle = \sum_{n \ge 0} \langle f_n, G_n \rangle_n$
between $\Lambda_R$ and $\widehat{\Lambda}_R$, assembled from `stableHallInner R n` via
`DirectSum.toModule`. -/
noncomputable def hallInnerCompleted (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) : R :=
  DirectSum.toModule R ℕ R (fun n ↦ (stableHallInner R n).flip (G.coeff n)) f

/-- Definitional expansion of `hallInnerCompleted`. -/
theorem hallInnerCompleted_def (f : SymmetricFunction R) (G : CompletedSymmetricFunction R) :
    hallInnerCompleted f G =
      DirectSum.toModule R ℕ R (fun n ↦ (stableHallInner R n).flip (G.coeff n)) f := (rfl)

@[simp, grind =] theorem hallInnerCompleted_of (n : ℕ) (f : stableSymmetricSubmodule R n)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (DirectSum.of _ n f) G = stableHallInner R n f (G.coeff n) := by
  change DirectSum.toModule R ℕ R (fun m ↦ (stableHallInner R m).flip (G.coeff m))
    (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n f) = _
  rw [DirectSum.toModule_lof]
  rfl

@[simp, grind =] theorem hallInnerCompleted_zero_left (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (0 : SymmetricFunction R) G = 0 :=
  map_zero _

@[simp, grind =] theorem hallInnerCompleted_add_left (f₁ f₂ : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (f₁ + f₂) G = hallInnerCompleted f₁ G + hallInnerCompleted f₂ G :=
  map_add _ f₁ f₂

@[simp, grind =] theorem hallInnerCompleted_smul_left (c : R) (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (c • f) G = c * hallInnerCompleted f G := by
  rw [hallInnerCompleted_def, map_smul, smul_eq_mul, ← hallInnerCompleted_def]

/-- For any superset `S` containing the nonzero degrees of `f`, `hallInnerCompleted f G` sums over
`S`. -/
theorem hallInnerCompleted_eq_sum_of_subset (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) (S : Finset ℕ) (hS : ∀ n, f n ≠ 0 → n ∈ S) :
    hallInnerCompleted f G = ∑ n ∈ S, stableHallInner R n (f n) (G.coeff n) := by
  have hsum_apply : ∀ (T : Finset ℕ) (m : ℕ),
      (∑ n ∈ T, DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (f n)) m =
        ∑ n ∈ T, (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (f n)) m := by
    intro T m
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]
  have hf : f = ∑ n ∈ S, DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) n (f n) := by
    refine DirectSum.ext fun m ↦ ?_
    rw [hsum_apply]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m]
      · rw [DirectSum.of_eq_same]
      · intro k _ hkm; exact DirectSum.of_eq_of_ne _ _ _ hkm.symm
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · by_contra hne; exact hm (hS m hne)
      · intro k hk
        exact DirectSum.of_eq_of_ne _ _ _ (fun hkm ↦ hm (hkm ▸ hk))
  conv_lhs => rw [hf, hallInnerCompleted_def, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hallInnerCompleted_of n (f n) G

@[simp, grind =] theorem hallInnerCompleted_zero_right (f : SymmetricFunction R) :
    hallInnerCompleted f (0 : CompletedSymmetricFunction R) = 0 := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of _ _ => simp
  | add _ _ hx hy => rw [hallInnerCompleted_add_left, hx, hy, add_zero]

@[simp, grind =] theorem hallInnerCompleted_add_right (f : SymmetricFunction R)
    (G₁ G₂ : CompletedSymmetricFunction R) :
    hallInnerCompleted f (G₁ + G₂) = hallInnerCompleted f G₁ + hallInnerCompleted f G₂ := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of _ _ => simp
  | add _ _ hx hy =>
    rw [hallInnerCompleted_add_left, hallInnerCompleted_add_left, hallInnerCompleted_add_left,
      hx, hy]
    abel

@[simp, grind =] theorem hallInnerCompleted_smul_right (f : SymmetricFunction R) (c : R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted f (c • G) = c * hallInnerCompleted f G := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of _ _ => simp [smul_eq_mul]
  | add _ _ hx hy =>
    rw [hallInnerCompleted_add_left, hallInnerCompleted_add_left, hx, hy, mul_add]

@[simp, grind =] theorem hallInnerCompleted_neg_left (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (-f) G = -hallInnerCompleted f G := by
  simpa using hallInnerCompleted_smul_left (-1 : R) f G

@[simp, grind =] theorem hallInnerCompleted_neg_right (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted f (-G) = -hallInnerCompleted f G := by
  have h := hallInnerCompleted_smul_right f (-1 : R) G
  rwa [neg_one_smul, neg_one_mul] at h

@[simp, grind =] theorem hallInnerCompleted_sub_left (f₁ f₂ : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (f₁ - f₂) G = hallInnerCompleted f₁ G - hallInnerCompleted f₂ G := by
  rw [sub_eq_add_neg, hallInnerCompleted_add_left, hallInnerCompleted_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem hallInnerCompleted_sub_right (f : SymmetricFunction R)
    (G₁ G₂ : CompletedSymmetricFunction R) :
    hallInnerCompleted f (G₁ - G₂) = hallInnerCompleted f G₁ - hallInnerCompleted f G₂ := by
  rw [sub_eq_add_neg, hallInnerCompleted_add_right, hallInnerCompleted_neg_right, sub_eq_add_neg]

theorem hallInnerCompleted_sum_left {ι : Type*} (s : Finset ι) (f : ι → SymmetricFunction R)
    (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (∑ i ∈ s, f i) G = ∑ i ∈ s, hallInnerCompleted (f i) G := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, hallInnerCompleted_add_left, ih, Finset.sum_cons]

theorem hallInnerCompleted_sum_right {ι : Type*} (f : SymmetricFunction R) (s : Finset ι)
    (G : ι → CompletedSymmetricFunction R) :
    hallInnerCompleted f (∑ i ∈ s, G i) = ∑ i ∈ s, hallInnerCompleted f (G i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, hallInnerCompleted_add_right, ih, Finset.sum_cons]

/-- `hallInnerCompleted` agrees with `hallInner` on `ofSymmetricFunction`. -/
@[simp, grind =] theorem hallInnerCompleted_ofSymmetricFunction (f g : SymmetricFunction R) :
    hallInnerCompleted f (ofSymmetricFunction R g) = hallInner R f g := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of n fn => rw [hallInnerCompleted_of, ofSymmetricFunction_coeff, hallInner_of_left]
  | add _ _ hx hy => rw [hallInnerCompleted_add_left, map_add, LinearMap.add_apply, hx, hy]

/-- **Right nondegeneracy of `hallInnerCompleted`**: $G = 0 \iff \forall f, \langle f, G \rangle =
0$. -/
theorem nondegenerate_hallInnerCompleted {G : CompletedSymmetricFunction R} :
    (∀ f : SymmetricFunction R, hallInnerCompleted f G = 0) ↔ G = 0 := by
  refine ⟨fun h ↦ CompletedSymmetricFunction.ext <| funext fun n ↦ ?_, fun h f ↦ by simp [h]⟩
  exact nondegenerate_stableHallInner.2 (G.coeff n) fun fn ↦ by
    simpa only [hallInnerCompleted_of] using h (DirectSum.of _ n fn)

/-- `antipodeCompleted` is an isometry against `antipodeAlgEquiv` under `hallInnerCompleted`. -/
theorem hallInnerCompleted_antipode (f : SymmetricFunction R) (G : CompletedSymmetricFunction R) :
    hallInnerCompleted (antipodeAlgEquiv R f) (antipodeCompleted R G) = hallInnerCompleted f G := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, hallInnerCompleted_add_left, hallInnerCompleted_add_left, hx, hy]
  | of n fn =>
    rw [← antipode_eq_antipodeAlgEquiv, antipode_of, hallInnerCompleted_of, hallInnerCompleted_of,
      antipodeCompleted_coeff, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, stableHallInner_stableOmega]

end AntipodeAndHallCompleted

/-! ## Hopf pairing and the adjoint operator $H^\perp$ (`adjMulTotalH`) -/

section AdjMulTotalH

variable (R : Type*) [CommRing R]

/-- Tensor-square Hall inner product on `BiSym R = SymmetricFunction R ⊗[R] SymmetricFunction R`. -/
noncomputable def biHallInner : LinearMap.BilinForm R (BiSym R) :=
  (TensorProduct.map₂ (hallInner R) (hallInner R)).compr₂ (LinearMap.mul' R R)

@[simp, grind =] theorem biHallInner_tmul
    (f₁ f₂ g₁ g₂ : SymmetricFunction R) :
    biHallInner R (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂) =
      hallInner R f₁ g₁ * hallInner R f₂ g₂ := (rfl)

private theorem biHallInner_biSchur_right {a b : ℕ}
    (u : BiSym R) (lam : a.Partition) (mu : b.Partition) :
    biHallInner R u (biSchur R lam mu) = biSchurCoeff R lam mu u := by
  refine TensorProduct.inductionOn u (fun x y ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
  · rw [biSchur_def, biHallInner_tmul, biSchurCoeff_tmul, hallInner_of_right, hallInner_of_right,
      stableHallInner_stableSchur_right, stableHallInner_stableSchur_right]
  · rw [map_add, LinearMap.add_apply, map_add, hu₁, hu₂]

/-- Nondegeneracy of `biHallInner R` on the left. -/
theorem separatingLeft_biHallInner : LinearMap.SeparatingLeft (biHallInner R) := by
  intro u hu
  refine ext_biSchurCoeff fun lam mu ↦ ?_
  rw [map_zero, ← biHallInner_biSchur_right]
  exact hu (biSchur R lam mu)

private theorem of_stableSchur_shapePartition_ofPartition {a : ℕ}
    (nu : a.Partition) :
    (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (ofPartition nu).card
      (stableSchur R (shapePartition (ofPartition nu))) : SymmetricFunction R) =
      DirectSum.of _ a (stableSchur R nu) :=
  ext_specialization fun d ↦ by
    rw [specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
      coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename, schurPoly_eq_rename,
      ofPartition_shapePartition]

private theorem biHallInner_comul_stableSchur {n a b : ℕ}
    (lam : n.Partition) (nu : a.Partition) (kap : b.Partition) :
    biHallInner R (Coalgebra.comul (DirectSum.of _ n (stableSchur R lam)))
        (DirectSum.of _ a (stableSchur R nu) ⊗ₜ[R] DirectSum.of _ b (stableSchur R kap)) =
      hallInner R (DirectSum.of _ n (stableSchur R lam))
        (DirectSum.of _ a (stableSchur R nu) * DirectSum.of _ b (stableSchur R kap)) := by
  rw [comul_of_stableSchur, map_sum, LinearMap.sum_apply]
  have hlhs : ∑ mu ∈ (ofPartition lam).subdiagrams,
      biHallInner R
        ((DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ ((ofPartition lam).card - mu.card)
            (stableSkewSchur R mu (ofPartition lam)))
        (DirectSum.of _ a (stableSchur R nu) ⊗ₜ[R] DirectSum.of _ b (stableSchur R kap)) =
      hallInner R (DirectSum.of _ ((ofPartition lam).card - (ofPartition nu).card)
        (stableSkewSchur R (ofPartition nu) (ofPartition lam)))
        (DirectSum.of _ b (stableSchur R kap)) := by
    by_cases hsub : ofPartition nu ≤ ofPartition lam
    · rw [Finset.sum_eq_single (ofPartition nu)]
      · rw [biHallInner_tmul, of_stableSchur_shapePartition_ofPartition, hallInner_of_same,
          stableHallInner_stableSchur, ite_eq_left rfl, one_mul]
      · intro mu _ hmu_ne
        rw [biHallInner_tmul]
        have h0 : hallInner R (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)))
            (DirectSum.of _ a (stableSchur R nu)) = 0 := by
          rcases eq_or_ne mu.card a with hca | hca
          · subst hca
            rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right]
            intro heq
            exact hmu_ne ((ofPartition_shapePartition mu).symm.trans (congrArg ofPartition heq))
          · exact hallInner_of_ne hca _ _
        rw [h0, zero_mul]
      · intro hnot
        exact absurd (YoungDiagram.mem_subdiagrams.mpr hsub) hnot
    · rw [of_stableSkewSchur_eq_zero_of_not_le hsub, map_zero, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun mu hmu ↦ ?_
      rw [biHallInner_tmul]
      have hmu_le : mu ≤ ofPartition lam := YoungDiagram.mem_subdiagrams.mp hmu
      have h0 : hallInner R (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)))
          (DirectSum.of _ a (stableSchur R nu)) = 0 := by
        rcases eq_or_ne mu.card a with hca | hca
        · subst hca
          rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right]
          intro heq
          have hmu_eq : mu = ofPartition nu :=
            (ofPartition_shapePartition mu).symm.trans (congrArg ofPartition heq)
          exact hsub (hmu_eq ▸ hmu_le)
        · exact hallInner_of_ne hca _ _
      rw [h0, zero_mul]
  rw [hlhs]
  by_cases hsub : ofPartition nu ≤ ofPartition lam
  · rw [hallInner_of_stableSkewSchur_left hsub, of_stableSchur_shapePartition_ofPartition,
      of_stableSchur_shapePartition_ofPartition]
  · rw [of_stableSkewSchur_eq_zero_of_not_le hsub, map_zero, LinearMap.zero_apply, eq_comm]
    rcases eq_or_ne n (a + b) with rfl | hne
    · rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule, hallInner_of_same]
      have hmul_lr : stableSymmetricMul R a b (stableSchur R nu) (stableSchur R kap) =
          ∑ rho : (a + b).Partition,
            (Nat.card (LRTableau (ofPartition nu) (ofPartition rho) (ofPartition kap)) : R) •
              stableSchur R rho := by
        refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
        rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
          coe_stableSymmetricProj_stableSchur, map_sum, Submodule.coe_sum]
        have hlr := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
          (N := d) (R := R) (ofPartition nu) (ofPartition kap)
        rw [card_ofPartition, card_ofPartition] at hlr
        rw [schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename,
          rename_diagramSchurPoly, hlr]
        refine Finset.sum_congr rfl fun rho _ ↦ ?_
        rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableSchur,
          schurPoly_eq_rename, rename_diagramSchurPoly, Nat.cast_smul_eq_nsmul]
      rw [hmul_lr, map_sum]
      refine Finset.sum_eq_zero fun rho _ ↦ ?_
      rw [map_smul, stableHallInner_stableSchur]
      by_cases hlr_eq : lam = rho
      · subst hlr_eq
        have hempty : IsEmpty (LRTableau (ofPartition nu) (ofPartition lam) (ofPartition kap)) :=
          isEmpty_lrTableau_of_not_le hsub
        rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zero_smul]
      · rw [ite_eq_right hlr_eq, smul_zero]
    · rw [DirectSum.of_mul_of, hallInner_of_ne hne]

/-- **Hopf pairing property** of the Hall inner product:
$\langle \Delta(f), g \otimes h \rangle = \langle f, g \cdot h \rangle$ for all
$f, g, h \in \Lambda_R$. -/
theorem biHallInner_comul_tmul (f g h : SymmetricFunction R) :
    biHallInner R (Coalgebra.comul f) (g ⊗ₜ[R] h) = hallInner R f (g * h) := by
  have h1 : ∀ {n a b : ℕ} (lam : n.Partition) (nu : a.Partition)
      (gb : stableSymmetricSubmodule R b),
      biHallInner R (Coalgebra.comul (DirectSum.of _ n (stableSchur R lam)))
          (DirectSum.of _ a (stableSchur R nu) ⊗ₜ[R] DirectSum.of _ b gb) =
        hallInner R (DirectSum.of _ n (stableSchur R lam))
          (DirectSum.of _ a (stableSchur R nu) * DirectSum.of _ b gb) := by
    intro n a b lam nu gb
    have hgb : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) b gb =
        ∑ kap : b.Partition,
          (stableSchurBasis R b).repr gb kap • DirectSum.of _ b (stableSchur R kap) := by
      conv_lhs => rw [← (stableSchurBasis R b).sum_repr gb]
      rw [← DirectSum.lof_eq_of R, map_sum]
      exact Finset.sum_congr rfl fun kap _ ↦ by
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
    rw [hgb, TensorProduct.tmul_sum, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun kap _ ↦ ?_
    rw [TensorProduct.tmul_smul, map_smul, mul_smul_comm, map_smul,
      biHallInner_comul_stableSchur]
  have h2 : ∀ {n a b : ℕ} (lam : n.Partition) (fa : stableSymmetricSubmodule R a)
      (gb : stableSymmetricSubmodule R b),
      biHallInner R (Coalgebra.comul (DirectSum.of _ n (stableSchur R lam)))
          (DirectSum.of _ a fa ⊗ₜ[R] DirectSum.of _ b gb) =
        hallInner R (DirectSum.of _ n (stableSchur R lam))
          (DirectSum.of _ a fa * DirectSum.of _ b gb) := by
    intro n a b lam fa gb
    have hfa : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) a fa =
        ∑ nu : a.Partition,
          (stableSchurBasis R a).repr fa nu • DirectSum.of _ a (stableSchur R nu) := by
      conv_lhs => rw [← (stableSchurBasis R a).sum_repr fa]
      rw [← DirectSum.lof_eq_of R, map_sum]
      exact Finset.sum_congr rfl fun nu _ ↦ by
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
    have hsm_tmul : ∀ (r : R) (u : BiSym R) (v w : SymmetricFunction R),
        biHallInner R u ((r • v) ⊗ₜ[R] w) = r * biHallInner R u (v ⊗ₜ[R] w) := fun r u v w ↦ by
      have ht : (r • v) ⊗ₜ[R] w = r • (v ⊗ₜ[R] w) := TensorProduct.smul_tmul' r v w
      rw [ht, map_smul, smul_eq_mul]
    rw [hfa, TensorProduct.sum_tmul, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [hsm_tmul, smul_mul_assoc, map_smul, smul_eq_mul, h1]
  have h3 : ∀ {a b : ℕ} (fa : stableSymmetricSubmodule R a) (gb : stableSymmetricSubmodule R b),
      biHallInner R (Coalgebra.comul f) (DirectSum.of _ a fa ⊗ₜ[R] DirectSum.of _ b gb) =
        hallInner R f (DirectSum.of _ a fa * DirectSum.of _ b gb) := by
    intro a b fa gb
    induction f using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [Coalgebra.comul.map_add, LinearMap.map_add₂, LinearMap.map_add₂, hx, hy]
    | of n fn =>
      have hfn : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n fn =
          ∑ lam : n.Partition,
            (stableSchurBasis R n).repr fn lam • DirectSum.of _ n (stableSchur R lam) := by
        conv_lhs => rw [← (stableSchurBasis R n).sum_repr fn]
        rw [← DirectSum.lof_eq_of R, map_sum]
        exact Finset.sum_congr rfl fun lam _ ↦ by
          rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
      rw [hfn, map_sum, LinearMap.map_sum₂, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [map_smul, LinearMap.map_smul₂, map_smul, LinearMap.smul_apply, h2]
  induction g using DirectSum.induction_on with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ =>
    rw [add_tmul, map_add, add_mul, map_add, hg₁, hg₂]
  | of a fa =>
    induction h using DirectSum.induction_on with
    | zero => simp
    | add h₁ h₂ hh₁ hh₂ =>
      rw [tmul_add, map_add, mul_add, map_add, hh₁, hh₂]
    | of b gb => exact h3 fa gb

/-- Degree-$n$ building block of `adjMulTotalH`: sends $f_n \in \Lambda_R^n$ to
$\sum_{m=0}^n \sum_{\mu \vdash m} \langle f_n, (s_\mu \cdot h_{n-m})_n \rangle_n\, s_\mu$. -/
noncomputable def adjMulTotalHHomog (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] SymmetricFunction R :=
  ∑ m ∈ Finset.range (n + 1),
    (DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) m).comp
      (∑ mu : m.Partition,
        ((hallInner R).flip
          (DirectSum.of _ m (stableSchur R mu) *
            DirectSum.of _ (n - m) (stableHsymm R (n - m))) ∘ₗ
          DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n).smulRight
          (stableSchur R mu))

theorem adjMulTotalHHomog_apply (n : ℕ)
    (fn : stableSymmetricSubmodule R n) :
    adjMulTotalHHomog R n fn = ∑ m ∈ Finset.range (n + 1),
      DirectSum.of _ m
        (∑ mu : m.Partition,
          hallInner R (DirectSum.of _ n fn)
            (DirectSum.of _ m (stableSchur R mu) *
              DirectSum.of _ (n - m) (stableHsymm R (n - m))) •
            stableSchur R mu) := by
  unfold adjMulTotalHHomog
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun mu _ ↦ ?_)
  rw [LinearMap.smulRight_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
  rfl

/-- **Adjoint $H^\perp$ of multiplication by `totalH R`** on $\Lambda_R$, uniquely characterized by
$\langle H^\perp f, g \rangle = \langle f, g \cdot H \rangle$ for all $g \in \Lambda_R$. -/
noncomputable def adjMulTotalH : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  DirectSum.toModule R ℕ (SymmetricFunction R) (adjMulTotalHHomog R)

/-- Definitional expansion of `adjMulTotalH`. -/
theorem adjMulTotalH_def :
    adjMulTotalH R = DirectSum.toModule R ℕ (SymmetricFunction R) (adjMulTotalHHomog R) := (rfl)

@[simp, grind =] theorem adjMulTotalH_of (n : ℕ)
    (fn : stableSymmetricSubmodule R n) :
    adjMulTotalH R (DirectSum.of _ n fn) = adjMulTotalHHomog R n fn := by
  let ψ : ∀ i, stableSymmetricSubmodule R i →ₗ[R] SymmetricFunction R := adjMulTotalHHomog R
  change DirectSum.toModule R ℕ (SymmetricFunction R) ψ (DirectSum.of _ n fn) = ψ n fn
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R (φ := ψ) n fn

/-- **Defining Hall-adjointness of `adjMulTotalH`**:
$\langle H^\perp f, g \rangle = \langle f, \iota(g) \cdot H \rangle$ for all
$f, g \in \Lambda_R$. -/
@[simp, grind =] theorem hallInner_adjMulTotalH
    (f g : SymmetricFunction R) :
    hallInner R (adjMulTotalH R f) g =
      hallInnerCompleted f (ofSymmetricFunction R g * totalH R) := by
  have hbase : ∀ {n m : ℕ} (fn : stableSymmetricSubmodule R n) (nu : m.Partition),
      hallInner R (adjMulTotalH R (DirectSum.of _ n fn)) (DirectSum.of _ m (stableSchur R nu)) =
        hallInnerCompleted (DirectSum.of _ n fn)
          (ofSymmetricFunction R (DirectSum.of _ m (stableSchur R nu)) * totalH R) := by
    intro n m fn nu
    rw [adjMulTotalH_of, hallInnerCompleted_of, adjMulTotalHHomog_apply, LinearMap.map_sum₂]
    by_cases hmn : m ≤ n
    · rw [Finset.sum_eq_single m]
      · rw [hallInner_of_same, LinearMap.map_sum₂, Finset.sum_eq_single nu]
        · rw [LinearMap.map_smul₂, stableHallInner_stableSchur, ite_eq_left rfl, smul_eq_mul,
            mul_one, hallInner_of_left]
          congr 1
          set prod_nu : SymmetricFunction R :=
            DirectSum.of _ m (stableSchur R nu) * DirectSum.of _ (n - m) (stableHsymm R (n - m))
          rw [← ofSymmetricFunction_coeff R prod_nu n]
          dsimp only [prod_nu]
          rw [map_mul]
          refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
          rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
            CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
          have hab' : a + b = n := mem_antidiagonal.mp hab
          by_cases ham : a = m
          · subst ham
            have hbn : b = n - a := by omega
            subst hbn
            rw [ofSymmetricFunction_coeff, DirectSum.of_eq_same, ofSymmetricFunction_coeff,
              DirectSum.of_eq_same, totalH_coeff]
          · change (stableSymmetricProj R a d
                ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) m (stableSchur R nu)) a) :
                  MvPolynomial (Fin d) R) * _ =
              (stableSymmetricProj R a d
                ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) m (stableSchur R nu)) a) :
                  MvPolynomial (Fin d) R) * _
            rw [DirectSum.of_eq_of_ne _ _ _ ham, map_zero, Submodule.coe_zero, zero_mul, zero_mul]
        · intro mu _ hmu
          rw [LinearMap.map_smul₂, stableHallInner_stableSchur, ite_eq_right hmu, smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ nu) hnot
      · intro k _ hkm; exact hallInner_of_ne hkm _ _
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hnot
    · have hgt : n < m := Nat.lt_of_not_ge hmn
      have hl0 : ∑ k ∈ Finset.range (n + 1),
          hallInner R
            (DirectSum.of _ k
              (∑ mu : k.Partition,
                hallInner R (DirectSum.of _ n fn)
                  (DirectSum.of _ k (stableSchur R mu) *
                    DirectSum.of _ (n - k) (stableHsymm R (n - k))) •
                  stableSchur R mu))
            (DirectSum.of _ m (stableSchur R nu)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          hallInner_of_ne (by have := Finset.mem_range.mp hk; omega) _ _
      have hr0 : (ofSymmetricFunction R (DirectSum.of _ m (stableSchur R nu)) *
          totalH R).coeff n = 0 := by
        refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
        rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero,
          Submodule.coe_zero]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        have hab' : a + b = n := mem_antidiagonal.mp hab
        have ham : a ≠ m := by omega
        rw [ofSymmetricFunction_coeff]
        change (stableSymmetricProj R a d
            ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) m (stableSchur R nu)) a) :
              MvPolynomial (Fin d) R) * _ = 0
        rw [DirectSum.of_eq_of_ne _ _ _ ham, map_zero, Submodule.coe_zero, zero_mul]
      rw [hl0, hr0, LinearMap.map_zero]
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [(adjMulTotalH R).map_add, LinearMap.map_add₂, hallInnerCompleted_add_left, hf₁, hf₂]
  | of n fn =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ =>
      have hg_map : ofSymmetricFunction R (g₁ + g₂) =
          ofSymmetricFunction R g₁ + ofSymmetricFunction R g₂ := map_add (ofSymmetricFunction R) _ _
      rw [LinearMap.map_add, hg_map, add_mul, hallInnerCompleted_add_right, hg₁, hg₂]
    | of m gm =>
      have hgm : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) m gm =
          ∑ nu : m.Partition,
            (stableSchurBasis R m).repr gm nu • DirectSum.of _ m (stableSchur R nu) := by
        conv_lhs => rw [← (stableSchurBasis R m).sum_repr gm]
        rw [← DirectSum.lof_eq_of R, map_sum]
        exact Finset.sum_congr rfl fun nu _ ↦ by
          rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
      rw [hgm, map_sum, map_sum, Finset.sum_mul, hallInnerCompleted_sum_right]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [map_smul, map_smul, smul_mul_assoc, hallInnerCompleted_smul_right, smul_eq_mul, hbase]

/-- Uniqueness characterization of `adjMulTotalH`: an element $u \in \Lambda_R$ equals
$H^\perp f$ iff $\langle u, g \rangle = \langle f, \iota(g) \cdot H \rangle$ for all $g$. -/
theorem eq_adjMulTotalH_iff {f u : SymmetricFunction R} :
    u = adjMulTotalH R f ↔
      ∀ g : SymmetricFunction R,
        hallInner R u g = hallInnerCompleted f (ofSymmetricFunction R g * totalH R) := by
  refine ⟨fun h g ↦ h ▸ hallInner_adjMulTotalH R f g, fun h ↦ ?_⟩
  rw [← sub_eq_zero]
  refine (nondegenerate_hallInner (R := R)).1 _ fun g ↦ ?_
  rw [map_sub, LinearMap.sub_apply, h g, hallInner_adjMulTotalH, sub_self]

/-- **Degree non-increase of `adjMulTotalH`**: if $f$ vanishes above degree $D$, then $H^\perp f$
also vanishes above degree $D$. -/
theorem adjMulTotalH_eq_zero_of_lt {f : SymmetricFunction R} {D m : ℕ}
    (hf : ∀ k, D < k → f k = 0) (hm : D < m) :
    (adjMulTotalH R f) m = 0 := by
  refine (nondegenerate_stableHallInner (R := R) (n := m)).1 _ fun gm ↦ ?_
  rw [← hallInner_of_right, hallInner_adjMulTotalH,
    hallInnerCompleted_eq_sum_of_subset f _ (Finset.range (D + 1)) (fun k hk ↦ by
      rw [Finset.mem_range]
      by_contra hle
      exact hk (hf k (by omega)))]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h0 : (ofSymmetricFunction R (DirectSum.of _ m gm) * totalH R).coeff k = 0 := by
    refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab' : a + b = k := mem_antidiagonal.mp hab
    have ham : a ≠ m := by omega
    rw [ofSymmetricFunction_coeff]
    change (stableSymmetricProj R a d
        ((DirectSum.of (fun j ↦ stableSymmetricSubmodule R j) m gm) a) :
          MvPolynomial (Fin d) R) * _ = 0
    rw [DirectSum.of_eq_of_ne _ _ _ ham, map_zero, Submodule.coe_zero, zero_mul]
  rw [h0, map_zero]

private theorem hallInnerCompleted_mul_totalH_eq_biHallInner
    (f g h : SymmetricFunction R) :
    hallInnerCompleted f (ofSymmetricFunction R (g * h) * totalH R) =
      biHallInner R (LinearMap.lTensor (SymmetricFunction R) (adjMulTotalH R) (Coalgebra.comul f))
        (g ⊗ₜ[R] h) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [hallInnerCompleted_add_left, map_add, map_add, map_add, LinearMap.add_apply, hf₁, hf₂]
  | of n fn =>
    rw [hallInnerCompleted_of]
    set HN : SymmetricFunction R :=
      ∑ r ∈ Finset.range (n + 1), DirectSum.of _ r (stableHsymm R r)
    have hHN_le : ∀ {b : ℕ}, b ≤ n → HN b = stableHsymm R b := by
      intro b hbn
      have hsum_app : ∀ T : Finset ℕ,
          (∑ r ∈ T, DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) r (stableHsymm R r)) b =
            ∑ r ∈ T,
              (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) r (stableHsymm R r)) b := by
        intro T; classical
        induction T using Finset.induction_on with
        | empty => rfl
        | insert x T hx ih =>
          rw [Finset.sum_insert hx, DirectSum.add_apply, ih, Finset.sum_insert hx]
      rw [hsum_app, Finset.sum_eq_single b]
      · exact DirectSum.of_eq_same _ _
      · intro r _ hrb; exact DirectSum.of_eq_of_ne _ _ _ hrb.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hbn)) hnot
    have hmul_HN : ∀ (w : SymmetricFunction R) {k : ℕ}, k ≤ n →
        (ofSymmetricFunction R w * totalH R).coeff k = (w * HN) k := by
      intro w k hkn
      rw [← ofSymmetricFunction_coeff R (w * HN) k, map_mul]
      refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
      rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
        CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hab' : a + b = k := mem_antidiagonal.mp hab
      have hbn : b ≤ n := by omega
      change _ * (stableSymmetricProj R b d ((totalH R).coeff b) : MvPolynomial (Fin d) R) =
        _ * (stableSymmetricProj R b d (HN b) : MvPolynomial (Fin d) R)
      rw [totalH_coeff, hHN_le hbn]
    have htrunc_right : ∀ u : SymmetricFunction R,
        (∀ k, n < k → u k = 0) →
        hallInner R (adjMulTotalH R u) h = hallInner R u (h * HN) := by
      intro u hu
      rw [hallInner_adjMulTotalH,
        hallInnerCompleted_eq_sum_of_subset u _ (Finset.range (n + 1)) (fun k hk ↦ by
          rw [Finset.mem_range]; by_contra hle; exact hk (hu k (by omega)))]
      have hu_sum : u = ∑ k ∈ Finset.range (n + 1), DirectSum.of _ k (u k) := by
        refine DirectSum.ext fun m ↦ ?_
        have hsum_app : ∀ T : Finset ℕ,
            (∑ k ∈ T, DirectSum.of (fun r ↦ stableSymmetricSubmodule R r) k (u k)) m =
              ∑ k ∈ T, (DirectSum.of (fun r ↦ stableSymmetricSubmodule R r) k (u k)) m := by
          intro T; classical
          induction T using Finset.induction_on with
          | empty => rfl
          | insert x T hx ih =>
            rw [Finset.sum_insert hx, DirectSum.add_apply, ih, Finset.sum_insert hx]
        rw [hsum_app]
        by_cases hm : m ≤ n
        · rw [Finset.sum_eq_single m]
          · rw [DirectSum.of_eq_same]
          · intro k _ hkm; rw [DirectSum.of_eq_of_ne _ _ _ hkm.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
        · rw [Finset.sum_eq_zero]
          · exact hu m (by omega)
          · intro k hk
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hmk : m ≠ k := by omega
            exact DirectSum.of_eq_of_ne _ _ _ hmk
      have h2 : hallInner R u (h * HN) =
          ∑ k ∈ Finset.range (n + 1), stableHallInner R k (u k) ((h * HN) k) := by
        conv_lhs => rw [hu_sum, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ hallInner_of_left _ _
      rw [h2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hmul_HN h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hmul_HN (g * h) le_rfl, ← hallInner_of_left, mul_assoc, ← biHallInner_comul_tmul]
    have hfn : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n fn =
        ∑ lam : n.Partition,
          (stableSchurBasis R n).repr fn lam • DirectSum.of _ n (stableSchur R lam) := by
      conv_lhs => rw [← (stableSchurBasis R n).sum_repr fn]
      rw [← DirectSum.lof_eq_of R, map_sum]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
    rw [hfn, map_sum, LinearMap.map_sum₂, map_sum, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, LinearMap.map_smul₂, map_smul, LinearMap.map_smul₂]
    congr 1
    rw [comul_of_stableSchur, LinearMap.map_sum₂, map_sum, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [LinearMap.lTensor_tmul, biHallInner_tmul, biHallInner_tmul]
    congr 1
    refine (htrunc_right _ fun k hk ↦ ?_).symm
    have hle : (ofPartition lam).card - mu.card ≤ n := by
      rw [card_ofPartition]; omega
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- **Left-tensor coproduct identity for `adjMulTotalH`**:
$\Delta(H^\perp f) = (\mathrm{id} \otimes H^\perp)(\Delta f)$. -/
theorem comul_adjMulTotalH_lTensor (f : SymmetricFunction R) :
    Coalgebra.comul (R := R) (adjMulTotalH R f) =
      LinearMap.lTensor (SymmetricFunction R) (adjMulTotalH R) (Coalgebra.comul (R := R) f) := by
  rw [← sub_eq_zero]
  refine separatingLeft_biHallInner R _ fun w ↦ ?_
  refine TensorProduct.inductionOn w (fun g h ↦ ?_) (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
  · rw [map_sub, LinearMap.sub_apply, biHallInner_comul_tmul, hallInner_adjMulTotalH,
      hallInnerCompleted_mul_totalH_eq_biHallInner, sub_self]
  · rw [map_add, hw₁, hw₂, add_zero]

/-- **Right-tensor coproduct identity for `adjMulTotalH`**:
$\Delta(H^\perp f) = (H^\perp \otimes \mathrm{id})(\Delta f)$. -/
theorem comul_adjMulTotalH (f : SymmetricFunction R) :
    Coalgebra.comul (R := R) (adjMulTotalH R f) =
      LinearMap.rTensor (SymmetricFunction R) (adjMulTotalH R) (Coalgebra.comul (R := R) f) := by
  have hcomm := Coalgebra.IsCocomm.comm_comp_comul (R := R) (A := SymmetricFunction R)
  have h1 := congrArg (TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R))
    (comul_adjMulTotalH_lTensor R f)
  have hswap1 : (TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R))
      (Coalgebra.comul (R := R) (adjMulTotalH R f)) =
      Coalgebra.comul (R := R) (adjMulTotalH R f) :=
    LinearMap.congr_fun hcomm (adjMulTotalH R f)
  have hswap2 : ∀ z : BiSym R,
      (TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R))
        (LinearMap.lTensor (SymmetricFunction R) (adjMulTotalH R) z) =
      LinearMap.rTensor (SymmetricFunction R) (adjMulTotalH R)
        ((TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)) z) := fun z ↦ by
    refine TensorProduct.inductionOn z (fun _ _ ↦ rfl) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  have hswap3 : LinearMap.rTensor (SymmetricFunction R) (adjMulTotalH R)
      ((TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R))
        (Coalgebra.comul (R := R) f)) =
      LinearMap.rTensor (SymmetricFunction R) (adjMulTotalH R) (Coalgebra.comul (R := R) f) :=
    congrArg _ (LinearMap.congr_fun hcomm f)
  rwa [hswap1, hswap2, hswap3] at h1

end AdjMulTotalH

end TauCeti.SymmetricFunction
