module

public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

/-!
# Block Embeddings, Outer Induction, and the Stable Frobenius Characteristic

Block embeddings `Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ↪ Equiv.Perm (Fin (a + b))` induce an
outer induction product on class functions and an outer tensor induction construction on
finite-dimensional representations of symmetric groups. Under the finite-variable and stable
Frobenius characteristic maps, this induction product corresponds to the multiplication of
symmetric polynomials and symmetric functions.

## Main declarations

- `Equiv.Perm.finBlockSubgroup`, `Equiv.Perm.finSumPermRangeEquiv`: the block subgroup
  $H_{a,b} \le S_{a+b}$ and its canonical group isomorphism with $S_a \times S_b$.
- `TauCeti.ClassFunction.externalProd`, `TauCeti.ClassFunction.outerIndProd`: the external product
  $f \boxtimes g$ and outer induction product $f \circledast g$ of class functions over any
  commutative ring.
- `FDRep.outerTensorInd`, `FDRep.ofFDRep_outerTensorInd`,
  `FDRep.finrank_hom_externalTensor_res_finSumPermHom`: outer tensor induction $V \circledast W$ of
  finite-dimensional symmetric-group representations, character compatibility, and Frobenius
  reciprocity along `Equiv.Perm.finSumPermHom`.
- `TauCeti.frobeniusCharacteristicPoly`, `TauCeti.stableFrobeniusCharacteristicHomogeneous`,
  `PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic`: the cycle-type
  polynomial map in any finite alphabet, the degree-$n$ linear equivalence
  $\mathrm{CF}_{\mathbb{C}}(S_n) \simeq \Lambda_{\mathbb{C}}^n$, and the stable Frobenius
  characteristic into $\Lambda_{\mathbb{C}}$.
- `TauCeti.frobeniusCharacteristicPoly_outerIndProd`,
  `TauCeti.stableFrobeniusCharacteristic_outerIndProd`: multiplicativity of the finite-alphabet and
  stable Frobenius characteristics under outer induction.
-/

public section

open CategoryTheory MvPolynomial

/-! ### Block embeddings and the block subgroup -/

namespace Equiv.Perm

/-- The block-concatenation homomorphism `Equiv.Perm.finSumPermHom a b` is injective. -/
theorem finSumPermHom_injective_outer_induction (a b : ℕ) : Function.Injective (finSumPermHom a b)
    := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
  · exact Fin.castAdd_injective a b (by simpa using Equiv.Perm.ext_iff.mp h (Fin.castAdd b i))
  · exact Fin.natAdd_injective b a (by simpa using Equiv.Perm.ext_iff.mp h (Fin.natAdd a j))

/-- The **block subgroup** $H_{a,b} \le S_{a+b}$, equal to `(Equiv.Perm.finSumPermHom a b).range`.
-/
def finBlockSubgroup (a b : ℕ) : Subgroup (Perm (Fin (a + b))) :=
  (finSumPermHom a b).range

/-- Defining equation for `Equiv.Perm.finBlockSubgroup` as `(finSumPermHom a b).range`. -/
theorem finBlockSubgroup_def (a b : ℕ) :
    finBlockSubgroup a b = (finSumPermHom a b).range := (rfl)

/-- A permutation of `Fin (a + b)` belongs to `finBlockSubgroup a b` iff it has the block form
`finSumPerm p.1 p.2`. -/
@[simp, grind =]
theorem mem_finBlockSubgroup_iff {a b : ℕ} {π : Perm (Fin (a + b))} :
    π ∈ finBlockSubgroup a b ↔ ∃ p : Perm (Fin a) × Perm (Fin b), finSumPerm p.1 p.2 = π := by
  simp [finBlockSubgroup_def, MonoidHom.mem_range]

/-- Every block permutation `Equiv.Perm.finSumPerm σ τ` belongs to `Equiv.Perm.finBlockSubgroup`. -/
theorem finSumPerm_mem_finBlockSubgroup {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) :
    finSumPerm σ τ ∈ finBlockSubgroup a b :=
  mem_finBlockSubgroup_iff.mpr ⟨(σ, τ), rfl⟩

/-- The canonical multiplicative isomorphism $S_a \times S_b \simeq H_{a,b}$ induced by
`Equiv.Perm.finSumPermHom a b`. -/
noncomputable def finSumPermRangeEquiv (a b : ℕ) :
    Perm (Fin a) × Perm (Fin b) ≃* finBlockSubgroup a b :=
  MonoidHom.ofInjective (finSumPermHom_injective_outer_induction a b)

/-- Defining equation for `Equiv.Perm.finSumPermRangeEquiv` via `MonoidHom.ofInjective`. -/
theorem finSumPermRangeEquiv_def (a b : ℕ) :
    finSumPermRangeEquiv a b =
      (MonoidHom.ofInjective (finSumPermHom_injective_outer_induction a b)).trans
        (MulEquiv.subgroupCongr (finBlockSubgroup_def a b).symm) := (rfl)

/-- Coercing `finSumPermRangeEquiv a b p` to `Perm (Fin (a + b))` yields `finSumPerm p.1 p.2`. -/
@[simp, grind =]
theorem coe_finSumPermRangeEquiv_apply (a b : ℕ) (p : Perm (Fin a) × Perm (Fin b)) :
    (finSumPermRangeEquiv a b p : Perm (Fin (a + b))) = finSumPerm p.1 p.2 :=
  (MonoidHom.ofInjective_apply (finSumPermHom_injective_outer_induction a b)).trans
    (finSumPermHom_apply p)

/-- Explicit subtype formula for `finSumPermRangeEquiv a b p`. -/
theorem finSumPermRangeEquiv_apply (a b : ℕ) (p : Perm (Fin a) × Perm (Fin b)) :
    finSumPermRangeEquiv a b p =
      ⟨finSumPerm p.1 p.2, finSumPerm_mem_finBlockSubgroup p.1 p.2⟩ :=
  Subtype.ext (coe_finSumPermRangeEquiv_apply a b p)

/-- The inverse `(finSumPermRangeEquiv a b).symm` sends `⟨finSumPerm σ τ, h⟩` back to `(σ, τ)`. -/
@[simp, grind =]
theorem finSumPermRangeEquiv_symm_apply_finSumPerm (a b : ℕ)
    (σ : Perm (Fin a)) (τ : Perm (Fin b)) (h : finSumPerm σ τ ∈ finBlockSubgroup a b) :
    (finSumPermRangeEquiv a b).symm ⟨finSumPerm σ τ, h⟩ = (σ, τ) := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (coe_finSumPermRangeEquiv_apply a b (σ, τ)).symm

/-- Applying `finSumPerm` to the components of `(finSumPermRangeEquiv a b).symm h` recovers `h`. -/
@[simp, grind =]
theorem coe_finSumPermRangeEquiv_symm_apply (a b : ℕ) (h : finBlockSubgroup a b) :
    finSumPerm ((finSumPermRangeEquiv a b).symm h).1 ((finSumPermRangeEquiv a b).symm h).2 =
      (h : Perm (Fin (a + b))) := by
  rw [← coe_finSumPermRangeEquiv_apply, MulEquiv.apply_symm_apply]

/-- The cardinality of the block subgroup $H_{a,b} \le S_{a+b}$ is $a!\, b!$. -/
@[grind =]
theorem natCard_finBlockSubgroup (a b : ℕ) :
    Nat.card (finBlockSubgroup a b) = a.factorial * b.factorial := by
  rw [← Nat.card_congr (finSumPermRangeEquiv a b).toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin]

end Equiv.Perm

/-! ### External product and outer induction product of class functions -/

namespace TauCeti.ClassFunction

section CommRing

variable {k G H : Type*} [CommRing k] [Group G] [Group H]

/-- The **external product** $f \boxtimes g \in \mathrm{CF}_k(G \times H)$ sending $(x, y)$ to
$f(x)\, g(y)$. -/
def externalProd (f : ClassFunction k G) (g : ClassFunction k H) : ClassFunction k (G × H) where
  val p := f.1 p.1 * g.1 p.2
  property := mem_iff.mpr fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    simp only [Prod.mk_mul_mk, Prod.inv_mk, mem_iff.mp f.2 x₁ x₂, mem_iff.mp g.2 y₁ y₂]

/-- Defining equation for the underlying function of `TauCeti.ClassFunction.externalProd`. -/
theorem externalProd_def (f : ClassFunction k G) (g : ClassFunction k H) :
    (externalProd f g).1 = fun p ↦ f.1 p.1 * g.1 p.2 := (rfl)

/-- Evaluating `externalProd f g` at `p = (x, y)` yields `f.1 x * g.1 y`. -/
@[simp, grind =]
theorem externalProd_apply (f : ClassFunction k G) (g : ClassFunction k H) (p : G × H) :
    (externalProd f g).1 p = f.1 p.1 * g.1 p.2 := (rfl)

/-- Scalar extension along a ring homomorphism commutes with `TauCeti.ClassFunction.externalProd`.
-/
@[simp]
theorem map_externalProd {k' : Type*} [CommRing k'] (φ : k →+* k')
    (f : ClassFunction k G) (g : ClassFunction k H) :
    map φ (externalProd f g) = externalProd (map φ f) (map φ g) := by ext; simp

/-- The **outer induction product** $f \circledast g \in \mathrm{CF}_k(S_{a+b})$ obtained by
transporting $f \boxtimes g$ along `Equiv.Perm.finSumPermRangeEquiv` and inducing to $S_{a+b}$. -/
noncomputable def outerIndProd {a b : ℕ}
    (f : ClassFunction k (Equiv.Perm (Fin a))) (g : ClassFunction k (Equiv.Perm (Fin b))) :
    ClassFunction k (Equiv.Perm (Fin (a + b))) :=
  Subgroup.indClassFunction (Equiv.Perm.finBlockSubgroup a b)
    (comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (externalProd f g))

/-- Defining equation for `TauCeti.ClassFunction.outerIndProd` via `Subgroup.indClassFunction`. -/
theorem outerIndProd_def {a b : ℕ}
    (f : ClassFunction k (Equiv.Perm (Fin a))) (g : ClassFunction k (Equiv.Perm (Fin b))) :
    outerIndProd f g =
      Subgroup.indClassFunction (Equiv.Perm.finBlockSubgroup a b)
        (comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (externalProd f g)) := (rfl)

/-- Pointwise evaluation formula for `TauCeti.ClassFunction.outerIndProd` via
`Subgroup.indClassFun`. -/
@[simp, grind =]
theorem outerIndProd_apply {a b : ℕ}
    (f : ClassFunction k (Equiv.Perm (Fin a))) (g : ClassFunction k (Equiv.Perm (Fin b)))
    (π : Equiv.Perm (Fin (a + b))) :
    (outerIndProd f g).1 π =
      Subgroup.indClassFun (Equiv.Perm.finBlockSubgroup a b)
        (comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (externalProd f g)).1 π := by
  rw [outerIndProd_def, Subgroup.indClassFunction_apply]

/-- Scalar extension along a ring homomorphism commutes with `TauCeti.ClassFunction.outerIndProd`.
-/
@[simp]
theorem map_outerIndProd {k' : Type*} [CommRing k'] (φ : k →+* k') {a b : ℕ}
    (f : ClassFunction k (Equiv.Perm (Fin a))) (g : ClassFunction k (Equiv.Perm (Fin b))) :
    map φ (outerIndProd f g) = outerIndProd (map φ f) (map φ g) := by
  ext π
  rw [map_apply, outerIndProd_apply, outerIndProd_apply]
  have hcomp :
      ((comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
          (externalProd (map φ f) (map φ g))).1 :
        Equiv.Perm.finBlockSubgroup a b → k') =
        φ.toAddMonoidHom ∘
          (comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
            (externalProd f g)).1 := funext fun _ ↦ by simp
  rw [hcomp, Subgroup.indClassFun_comp]
  rfl

end CommRing

end TauCeti.ClassFunction

/-! ### Outer tensor induction on finite-dimensional representations -/

namespace FDRep

open TauCeti

section Field

variable {k : Type*} [Field k]

/-- **Outer tensor induction** $V \circledast W$ of finite-dimensional representations
$V \in \mathrm{FDRep}_k(S_a)$ and $W \in \mathrm{FDRep}_k(S_b)$ over a field $k$. -/
noncomputable def outerTensorInd {a b : ℕ}
    (V : FDRep k (Equiv.Perm (Fin a))) (W : FDRep k (Equiv.Perm (Fin b))) :
    FDRep k (Equiv.Perm (Fin (a + b))) :=
  indFDRep (FDRep.of
    ((Representation.externalTensor V.ρ W.ρ).comp
      (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom))

/-- Defining equation for `FDRep.outerTensorInd` via `indFDRep` and
`Representation.externalTensor`. -/
theorem outerTensorInd_def {a b : ℕ}
    (V : FDRep k (Equiv.Perm (Fin a))) (W : FDRep k (Equiv.Perm (Fin b))) :
    outerTensorInd V W =
      indFDRep (FDRep.of
        ((Representation.externalTensor V.ρ W.ρ).comp
          (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom)) := (rfl)

/-- Over any field $k$, the character class function of `FDRep.outerTensorInd V W` equals the outer
induction product of the character class functions of `V` and `W`. -/
@[simp, grind =]
theorem ofFDRep_outerTensorInd {a b : ℕ}
    (V : FDRep k (Equiv.Perm (Fin a))) (W : FDRep k (Equiv.Perm (Fin b))) :
    ClassFunction.ofFDRep (outerTensorInd V W) =
      ClassFunction.outerIndProd (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep W) := by
  rw [outerTensorInd_def, ClassFunction.outerIndProd_def, ← Subgroup.indClassFunction_ofFDRep]
  congr 1
  ext h
  rw [ClassFunction.ofFDRep_apply, FDRep.character_of]
  change (Representation.externalTensor V.ρ W.ρ).character
      ((Equiv.Perm.finSumPermRangeEquiv a b).symm h) = _
  rw [Representation.char_externalTensor]
  simp

/-- Pointwise character formula for `FDRep.outerTensorInd` over an arbitrary field $k$. -/
theorem character_outerTensorInd {a b : ℕ}
    (V : FDRep k (Equiv.Perm (Fin a))) (W : FDRep k (Equiv.Perm (Fin b)))
    (π : Equiv.Perm (Fin (a + b))) :
    (outerTensorInd V W).character π =
      (ClassFunction.outerIndProd (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep W)).1 π := by
  rw [← ClassFunction.ofFDRep_apply, ofFDRep_outerTensorInd]

/-- Frobenius reciprocity across `Equiv.Perm.finSumPermHom a b` identifies
$\dim_k \mathrm{Hom}_{k[S_a \times S_b]}(V \boxtimes W, \mathrm{Res}\, U)$ with
$\dim_k \mathrm{Hom}_{k[S_{a+b}]}(V \circledast W, U)$ over any field $k$. -/
theorem finrank_hom_externalTensor_res_finSumPermHom {a b : ℕ}
    (V : FDRep k (Equiv.Perm (Fin a))) (W : FDRep k (Equiv.Perm (Fin b)))
    (U : FDRep k (Equiv.Perm (Fin (a + b)))) :
    Module.finrank k
        (FDRep.of (Representation.externalTensor V.ρ W.ρ) ⟶
          (Action.res (FGModuleCat k) (Equiv.Perm.finSumPermHom a b)).obj U) =
      Module.finrank k (outerTensorInd V W ⟶ U) := by
  set e := Equiv.Perm.finSumPermRangeEquiv a b
  have hhom : Equiv.Perm.finSumPermHom a b =
      (Equiv.Perm.finBlockSubgroup a b).subtype.comp e.toMonoidHom := by ext; simp [e]
  have h1 : FDRep.of (Representation.externalTensor V.ρ W.ρ) =
      (Action.res (FGModuleCat k) e.toMonoidHom).obj
        (FDRep.of ((Representation.externalTensor V.ρ W.ρ).comp e.symm.toMonoidHom)) := by
    have hcomp : ((Representation.externalTensor V.ρ W.ρ).comp e.symm.toMonoidHom).comp
        e.toMonoidHom = Representation.externalTensor V.ρ W.ρ := by ext p : 1; simp
    change FDRep.of (Representation.externalTensor V.ρ W.ρ) =
      FDRep.of (((Representation.externalTensor V.ρ W.ρ).comp e.symm.toMonoidHom).comp
        e.toMonoidHom)
    rw [hcomp]
  have h2 : (Action.res (FGModuleCat k) (Equiv.Perm.finSumPermHom a b)).obj U =
      (Action.res (FGModuleCat k) e.toMonoidHom).obj
        (Subgroup.resFDRep (Equiv.Perm.finBlockSubgroup a b) U) := by
    rw [hhom, MonoidHom.actionRes_comp]; rfl
  rw [h1, h2, MonoidHom.finrank_hom_actionRes_of_surjective e.toMonoidHom e.surjective,
    outerTensorInd_def, FDRep.finrank_hom_indFDRep]

end Field

end FDRep

/-! ### Finite-alphabet and stable Frobenius characteristics -/

namespace TauCeti

/-- The **finite-alphabet cycle-type Frobenius characteristic** $\mathrm{ch}_X :
\mathrm{CF}_{\mathbb{C}}(S_n) \to \mathbb{C}[X]$, valid for *every* finite alphabet `X`. -/
noncomputable def frobeniusCharacteristicPoly (X : Type*) [Fintype X] {n : ℕ} :
    ClassFunction ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ] MvPolynomial X ℂ :=
  (n.factorial : ℂ)⁻¹ • (Fintype.linearCombination ℂ fun π : Equiv.Perm (Fin n) ↦
    psumPart X ℂ π.partition) ∘ₗ (ClassFunction ℂ (Equiv.Perm (Fin n))).subtype

/-- Defining equation for `TauCeti.frobeniusCharacteristicPoly` as a scaled
`Fintype.linearCombination`. -/
theorem frobeniusCharacteristicPoly_def (X : Type*) [Fintype X] {n : ℕ} :
    frobeniusCharacteristicPoly X (n := n) =
      (n.factorial : ℂ)⁻¹ • (Fintype.linearCombination ℂ fun π : Equiv.Perm (Fin n) ↦
        psumPart X ℂ π.partition) ∘ₗ (ClassFunction ℂ (Equiv.Perm (Fin n))).subtype := (rfl)

/-- Explicit cycle-type sum formula for `TauCeti.frobeniusCharacteristicPoly`. -/
@[grind =]
theorem frobeniusCharacteristicPoly_apply (X : Type*) [Fintype X] {n : ℕ}
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharacteristicPoly X f =
      (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), f.1 π • psumPart X ℂ π.partition := by
  simp [frobeniusCharacteristicPoly_def, Fintype.linearCombination_apply]

/-- When $|X| \ge n$, `TauCeti.frobeniusCharacteristicPoly` agrees with
`TauCeti.frobeniusCharacteristic`. -/
theorem frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (X : Type*) [Fintype X] {n : ℕ}
    (h : n ≤ Fintype.card X) (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharacteristicPoly X f =
      (frobeniusCharacteristic X n h f : MvPolynomial X ℂ) := by
  rw [frobeniusCharacteristicPoly_apply, frobeniusCharacteristic_eq_sum_psumPart X h f]

/-- In any finite alphabet `X`, `TauCeti.frobeniusCharacteristicPoly` sends the complex Specht
character of $\lambda \vdash n$ to $s_\lambda(X)$. -/
@[simp, grind =]
theorem frobeniusCharacteristicPoly_spechtCharacter (X : Type*) [Fintype X] {n : ℕ}
    (lam : n.Partition) :
    frobeniusCharacteristicPoly X (ClassFunction.ofCharacter (spechtModuleℂ lam).ρ) =
      schurPoly X ℂ lam := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [frobeniusCharacteristicPoly_apply, ClassFunction.ofCharacter_apply,
    FDRep.character_ρ, character_spechtModuleℂ_intCast, Int.cast_smul_eq_zsmul,
    sum_spechtChar_smul_psumPart, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hfac, one_smul]

/-- For every finite alphabet `X`, `TauCeti.frobeniusCharacteristicPoly X f` is symmetric and
homogeneous of degree $n$. -/
theorem frobeniusCharacteristicPoly_mem_symmetricHomogeneousSubmodule (X : Type*) [Fintype X]
    {n : ℕ} (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharacteristicPoly X f ∈ symmetricHomogeneousSubmodule X ℂ n := by
  rw [frobeniusCharacteristicPoly_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ ↦ Submodule.smul_mem _ _ ?_)
  simpa [Fintype.card_fin] using psumPart_mem_symmetricHomogeneousSubmodule (σ := X) ℂ π.partition

private theorem aeval_snoc_zero_psumPart_fin {R : Type*} [CommSemiring R] {n : ℕ}
    (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (psumPart (Fin (d + 1)) R μ) =
      psumPart (Fin d) R μ := by
  rw [psumPart, psumPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun k hk ↦ aeval_snoc_zero_psum d (μ.parts_pos hk).ne')

/-- Specializing $x_d \mapsto 0$ carries `frobeniusCharacteristicPoly (Fin (d + 1)) f` to
`frobeniusCharacteristicPoly (Fin d) f`. -/
theorem aeval_snoc_zero_frobeniusCharacteristicPoly {n : ℕ} (d : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) ℂ) 0)
        (frobeniusCharacteristicPoly (Fin (d + 1)) f) =
      frobeniusCharacteristicPoly (Fin d) f := by
  rw [frobeniusCharacteristicPoly_apply, frobeniusCharacteristicPoly_apply,
    AlgHom.map_smul_of_tower, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ by
    rw [AlgHom.map_smul_of_tower, aeval_snoc_zero_psumPart_fin])

private noncomputable def stableFrobeniusCharacteristicLinearMap (n : ℕ) :
    ClassFunction ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ] stableSymmetricSubmodule ℂ n where
  toFun f :=
    ⟨fun d ↦ ⟨frobeniusCharacteristicPoly (Fin d) f,
        frobeniusCharacteristicPoly_mem_symmetricHomogeneousSubmodule (Fin d) f⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_frobeniusCharacteristicPoly d f⟩
  map_add' _ _ := stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp only [stableSymmetricProj_mk, Submodule.coe_add, map_add]
  map_smul' _ _ := stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp only [stableSymmetricProj_mk, Submodule.coe_smul, map_smul, RingHom.id_apply]

private theorem coe_stableSymmetricProj_stableFrobeniusCharacteristicLinearMap (n d : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    (stableSymmetricProj ℂ n d (stableFrobeniusCharacteristicLinearMap n f) :
      MvPolynomial (Fin d) ℂ) =
      frobeniusCharacteristicPoly (Fin d) f := by
  rw [stableSymmetricProj_apply]; rfl

/-- The **homogeneous stable Frobenius characteristic** $\mathrm{ch} : \mathrm{CF}_{\mathbb{C}}(S_n)
\xrightarrow{\sim} \Lambda_{\mathbb{C}}^n$ onto `TauCeti.stableSymmetricSubmodule ℂ n`. -/
noncomputable def stableFrobeniusCharacteristicHomogeneous (n : ℕ) :
    ClassFunction ℂ (Equiv.Perm (Fin n)) ≃ₗ[ℂ] stableSymmetricSubmodule ℂ n :=
  LinearEquiv.ofBijective (stableFrobeniusCharacteristicLinearMap n) (by
    have hcomp : (stableSymmetricProjEquiv ℂ (le_rfl : n ≤ n)) ∘
        stableFrobeniusCharacteristicLinearMap n = frobeniusCharacteristic (Fin n) n (by simp) := by
      ext f : 1; apply Subtype.ext
      rw [Function.comp_apply, stableSymmetricProjEquiv_apply,
        coe_stableSymmetricProj_stableFrobeniusCharacteristicLinearMap]
      exact frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin n) (by simp) f
    exact (Function.Bijective.of_comp_iff'
      (stableSymmetricProjEquiv ℂ (le_rfl : n ≤ n)).bijective _).mp
      (hcomp ▸ (frobeniusCharacteristic (Fin n) n (by simp)).bijective))

/-- Defining equation for `TauCeti.stableFrobeniusCharacteristicHomogeneous` as a compatible family
of finite-alphabet symmetric polynomials. -/
theorem stableFrobeniusCharacteristicHomogeneous_def (n : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    stableFrobeniusCharacteristicHomogeneous n f =
      ⟨fun d ↦ ⟨frobeniusCharacteristicPoly (Fin d) f,
          frobeniusCharacteristicPoly_mem_symmetricHomogeneousSubmodule (Fin d) f⟩,
        mem_stableSymmetricSubmodule.mpr fun d ↦
          aeval_snoc_zero_frobeniusCharacteristicPoly d f⟩ := (rfl)

/-- Projecting `stableFrobeniusCharacteristicHomogeneous n f` to `d` variables yields
`frobeniusCharacteristicPoly (Fin d) f`. -/
@[simp, grind =]
theorem coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous (n d : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    (stableSymmetricProj ℂ n d (stableFrobeniusCharacteristicHomogeneous n f) :
      MvPolynomial (Fin d) ℂ) =
      frobeniusCharacteristicPoly (Fin d) f :=
  coe_stableSymmetricProj_stableFrobeniusCharacteristicLinearMap n d f

/-- The homogeneous stable Frobenius characteristic maps $\chi^\lambda$ to `stableSchur ℂ lam`. -/
@[simp, grind =]
theorem stableFrobeniusCharacteristicHomogeneous_spechtCharacter {n : ℕ} (lam : n.Partition) :
    stableFrobeniusCharacteristicHomogeneous n
        (ClassFunction.ofCharacter (spechtModuleℂ lam).ρ) =
      stableSchur ℂ lam :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous,
      frobeniusCharacteristicPoly_spechtCharacter, coe_stableSymmetricProj_stableSchur]

/-- The inverse of `stableFrobeniusCharacteristicHomogeneous n` maps `stableSchur ℂ lam` to the
complex Specht character of `lam`. -/
@[simp, grind =]
theorem stableFrobeniusCharacteristicHomogeneous_symm_stableSchur {n : ℕ} (lam : n.Partition) :
    (stableFrobeniusCharacteristicHomogeneous n).symm (stableSchur ℂ lam) =
      ClassFunction.ofCharacter (spechtModuleℂ lam).ρ := by
  rw [LinearEquiv.symm_apply_eq, stableFrobeniusCharacteristicHomogeneous_spechtCharacter]

end TauCeti

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti

/-- The **stable Frobenius characteristic** $\mathrm{ch} : \mathrm{CF}_{\mathbb{C}}(S_n) \to
\Lambda_{\mathbb{C}}$, embedding `TauCeti.stableFrobeniusCharacteristicHomogeneous n` in degree $n$.
-/
noncomputable def stableFrobeniusCharacteristic (n : ℕ) :
    ClassFunction ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ] SymmetricFunction ℂ :=
  DirectSum.lof ℂ ℕ (fun m ↦ stableSymmetricSubmodule ℂ m) n ∘ₗ
    (stableFrobeniusCharacteristicHomogeneous n).toLinearMap

/-- Pointwise formula expressing `stableFrobeniusCharacteristic n f` via `DirectSum.of`. -/
theorem stableFrobeniusCharacteristic_apply (n : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    stableFrobeniusCharacteristic n f =
      DirectSum.of (fun m ↦ stableSymmetricSubmodule ℂ m) n
        (stableFrobeniusCharacteristicHomogeneous n f) := by
  simp [stableFrobeniusCharacteristic, DirectSum.lof_eq_of]

/-- The stable Frobenius characteristic maps $\chi^\lambda$ to the degree-$n$ Schur function
$s_\lambda \in \Lambda_{\mathbb{C}}$. -/
@[simp, grind =]
theorem stableFrobeniusCharacteristic_spechtCharacter {n : ℕ} (lam : n.Partition) :
    stableFrobeniusCharacteristic n (ClassFunction.ofCharacter (spechtModuleℂ lam).ρ) =
      DirectSum.of (fun m ↦ stableSymmetricSubmodule ℂ m) n (stableSchur ℂ lam) := by
  simp [stableFrobeniusCharacteristic_apply]

end PaperLib.RepresentationTheory.Symmetric

namespace TauCeti

open PaperLib.RepresentationTheory.Symmetric

/-- Defining equation for `PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic`
via `DirectSum.lof`. -/
theorem stableFrobeniusCharacteristic_def (n : ℕ) :
    stableFrobeniusCharacteristic n =
      DirectSum.lof ℂ ℕ (fun m ↦ stableSymmetricSubmodule ℂ m) n ∘ₗ
        (stableFrobeniusCharacteristicHomogeneous n).toLinearMap := (rfl)

/-- Specializing `PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic n f` to
$d$ variables yields `TauCeti.frobeniusCharacteristicPoly (Fin d) f` for every $d \in \mathbb{N}$.
-/
@[simp, grind =]
theorem specialization_stableFrobeniusCharacteristic (n d : ℕ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    SymmetricFunction.specialization ℂ d (stableFrobeniusCharacteristic n f) =
      frobeniusCharacteristicPoly (Fin d) f := by
  simp [stableFrobeniusCharacteristic_apply]

/-- When $n \le d$, specializing
`PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic n f` to $d$ variables agrees
with `TauCeti.frobeniusCharacteristic (Fin d) n`. -/
theorem specialization_stableFrobeniusCharacteristic_of_le {n d : ℕ} (hd : n ≤ d)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    SymmetricFunction.specialization ℂ d (stableFrobeniusCharacteristic n f) =
      (frobeniusCharacteristic (Fin d) n (by simpa using hd) f : MvPolynomial (Fin d) ℂ) := by
  rw [specialization_stableFrobeniusCharacteristic,
    frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin d) (by simpa using hd) f]

/-! ### Multiplicativity of the Frobenius characteristic under outer induction -/

private theorem psumPart_partition_conj_fin {X : Type*} [Fintype X] {n : ℕ}
    (x h : Equiv.Perm (Fin n)) :
    psumPart X ℂ (x * h * x⁻¹).partition = psumPart X ℂ h.partition := by
  rw [psumPart, psumPart, Equiv.Perm.parts_partition_conj]

/-- **Multiplicativity of the finite-alphabet Frobenius characteristic**: for *every* finite
alphabet `X` and all $f \in \mathrm{CF}_{\mathbb{C}}(S_a)$ and $g \in
\mathrm{CF}_{\mathbb{C}}(S_b)$, $\mathrm{ch}_X(f \circledast g) = \mathrm{ch}_X(f) \cdot
\mathrm{ch}_X(g)$. -/
theorem frobeniusCharacteristicPoly_outerIndProd (X : Type*) [Fintype X] {a b : ℕ}
    (f : ClassFunction ℂ (Equiv.Perm (Fin a))) (g : ClassFunction ℂ (Equiv.Perm (Fin b))) :
    frobeniusCharacteristicPoly X (ClassFunction.outerIndProd f g) =
      frobeniusCharacteristicPoly X f * frobeniusCharacteristicPoly X g := by
  classical
  set S := Equiv.Perm.finBlockSubgroup a b
  set φ := ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
    (ClassFunction.externalProd f g)
  have hS_unit : IsUnit (Nat.card S : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by
    rw [Equiv.Perm.natCard_finBlockSubgroup]
    exact mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero))
  have hN_ne : ((a + b).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
  rw [frobeniusCharacteristicPoly_apply, frobeniusCharacteristicPoly_apply,
    frobeniusCharacteristicPoly_apply]
  have hind (π : Equiv.Perm (Fin (a + b))) :
      (ClassFunction.outerIndProd f g).1 π = ((a.factorial * b.factorial : ℕ) : ℂ)⁻¹ *
        ∑ x : Equiv.Perm (Fin (a + b)),
          if h : x⁻¹ * π * x ∈ S then φ.1 ⟨x⁻¹ * π * x, h⟩ else 0 := by
    rw [ClassFunction.outerIndProd_apply, Subgroup.indClassFun_eq_natCard_inv_mul_sum S hS_unit φ.2,
      Equiv.Perm.natCard_finBlockSubgroup]
  simp_rw [hind]
  have hinner (x : Equiv.Perm (Fin (a + b))) :
      (∑ π : Equiv.Perm (Fin (a + b)),
          (if h : x⁻¹ * π * x ∈ S then φ.1 ⟨x⁻¹ * π * x, h⟩ else 0) • psumPart X ℂ π.partition) =
        ∑ s : S, φ.1 s • psumPart X ℂ (s : Equiv.Perm (Fin (a + b))).partition := by
    have h1 : (∑ π : Equiv.Perm (Fin (a + b)),
        (if h : x⁻¹ * π * x ∈ S then φ.1 ⟨x⁻¹ * π * x, h⟩ else 0) • psumPart X ℂ π.partition) =
      ∑ y : Equiv.Perm (Fin (a + b)),
        (if h : y ∈ S then φ.1 ⟨y, h⟩ else 0) • psumPart X ℂ (x * y * x⁻¹).partition := by
      refine (Fintype.sum_equiv ((Equiv.mulRight x⁻¹).trans (Equiv.mulLeft x)) _ _ ?_).symm
      intro y
      have heval : ((Equiv.mulRight x⁻¹).trans (Equiv.mulLeft x)) y = x * y * x⁻¹ := by
        simp [mul_assoc]
      have hconj : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      rw [heval]; simp only [hconj]
    rw [h1]
    simp_rw [psumPart_partition_conj_fin]
    exact Finset.sum_congr_set (S : Set (Equiv.Perm (Fin (a + b)))) _ _
      (fun y hy ↦ by simp only [SetLike.mem_coe] at hy; rw [dite_eq_left hy])
      (fun y hy ↦ by simp only [SetLike.mem_coe] at hy; rw [dite_eq_right hy, zero_smul])
  have hcard : Fintype.card (Equiv.Perm (Fin (a + b))) = (a + b).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum : (∑ π : Equiv.Perm (Fin (a + b)),
      (((a.factorial * b.factorial : ℕ) : ℂ)⁻¹ * ∑ x : Equiv.Perm (Fin (a + b)),
          if h : x⁻¹ * π * x ∈ S then φ.1 ⟨x⁻¹ * π * x, h⟩ else 0) • psumPart X ℂ π.partition) =
    ((a + b).factorial : ℂ) • ((a.factorial * b.factorial : ℕ) : ℂ)⁻¹ •
      ∑ s : S, φ.1 s • psumPart X ℂ (s : Equiv.Perm (Fin (a + b))).partition := by
    simp_rw [mul_smul, ← Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_comm]
  rw [hsum, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hprod : (∑ s : S, φ.1 s • psumPart X ℂ (s : Equiv.Perm (Fin (a + b))).partition) =
      (∑ σ : Equiv.Perm (Fin a), f.1 σ • psumPart X ℂ σ.partition) *
        (∑ τ : Equiv.Perm (Fin b), g.1 τ • psumPart X ℂ τ.partition) := by
    rw [← Fintype.sum_equiv (Equiv.Perm.finSumPermRangeEquiv a b).toEquiv
      (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ↦
        (f.1 p.1 * g.1 p.2) • (psumPart X ℂ p.1.partition * psumPart X ℂ p.2.partition))
      (fun s : S ↦ φ.1 s • psumPart X ℂ (s : Equiv.Perm (Fin (a + b))).partition)
      (fun p ↦ by simp [φ, S, psumPart_partition_finSumPerm])]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
  rw [hprod, Nat.cast_mul, mul_inv, smul_mul_smul_comm]

/-- **Unconditional multiplicativity of the stable Frobenius characteristic**: for all $a, b \in
\mathbb{N}$, $\mathrm{ch}(f \circledast g) = \mathrm{ch}(f) \cdot \mathrm{ch}(g)$ in
$\Lambda_{\mathbb{C}}$. -/
theorem stableFrobeniusCharacteristic_outerIndProd {a b : ℕ}
    (f : ClassFunction ℂ (Equiv.Perm (Fin a))) (g : ClassFunction ℂ (Equiv.Perm (Fin b))) :
    stableFrobeniusCharacteristic (a + b) (ClassFunction.outerIndProd f g) =
      stableFrobeniusCharacteristic a f * stableFrobeniusCharacteristic b g :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, specialization_stableFrobeniusCharacteristic,
      specialization_stableFrobeniusCharacteristic, specialization_stableFrobeniusCharacteristic,
      frobeniusCharacteristicPoly_outerIndProd]

end TauCeti
