module

public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

/-!
# Bi-Alphabet Symmetric Functions, Plethystic Difference, and Bi-Schur Positivity

Over a commutative ring `R`, the tensor square
`BiSym R := SymmetricFunction R ⊗[R] SymmetricFunction R`
models symmetric functions in two independent alphabets $X$ and $Y$. Using the Hopf algebra
structure on `TauCeti.SymmetricFunction R`, this module develops the canonical alphabet embeddings
and plethystic substitutions $f[X]$, $f[Y]$, $f[X+Y]$, $f[2X+Y]$, and $Y \mapsto X$, general
plethystic addition and subtraction (`plethysmAdd`, `plethysmSub`) into any commutative
`R`-algebra, the polynomial-ring specializations $h_n[(t-1)X]$ and $h_n[(t-1)X - Y]$, the formal
generating series $H(z)$, $E(z)$, and $E(-z)$, and the tensor-product bi-Schur basis and
bi-Schur positivity cone on `BiSym R`.

## Main declarations

- `TauCeti.SymmetricFunction.BiSym`, `TauCeti.SymmetricFunction.inlX`,
  `TauCeti.SymmetricFunction.inrY`, `TauCeti.SymmetricFunction.addXY`,
  `TauCeti.SymmetricFunction.twoXAddY`, `TauCeti.SymmetricFunction.evalYEqX`
- `TauCeti.SymmetricFunction.plethysmAdd`, `TauCeti.SymmetricFunction.plethysmSub`,
  `TauCeti.SymmetricFunction.plethysmAdd_plethysmSub_cancel`,
  `TauCeti.SymmetricFunction.plethysmSub_plethysmAdd_cancel`
- `TauCeti.SymmetricFunction.scaleAlgHom`, `TauCeti.SymmetricFunction.scaleX`,
  `TauCeti.SymmetricFunction.hSubOneX`, `TauCeti.SymmetricFunction.hSubOneXSubY`,
  `TauCeti.SymmetricFunction.hSubOneX_eq_sum`, `TauCeti.SymmetricFunction.sum_hX_mul_hSubOneX`,
  `TauCeti.SymmetricFunction.sum_hXY_mul_hSubOneXSubY`
- `TauCeti.SymmetricFunction.seriesH`, `TauCeti.SymmetricFunction.seriesE`,
  `TauCeti.SymmetricFunction.seriesNegE`, `TauCeti.SymmetricFunction.seriesH_plethysmAdd`,
  `TauCeti.SymmetricFunction.seriesE_plethysmAdd`,
  `TauCeti.SymmetricFunction.seriesNegE_plethysmAdd`,
  `TauCeti.SymmetricFunction.seriesH_mul_seriesNegE`,
  `TauCeti.SymmetricFunction.seriesNegE_twoXAddY`
- `TauCeti.SymmetricFunction.Bipartition`, `TauCeti.SymmetricFunction.biSchur`,
  `TauCeti.SymmetricFunction.biSchurBasis`,
  `TauCeti.SymmetricFunction.biSchurCoeff`, `TauCeti.SymmetricFunction.IsBiSchurPositive`,
  `TauCeti.SymmetricFunction.isBiSchurPositive_addXY_of_stableSchur`
-/

public section

namespace TauCeti
open DirectSum Finset MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

namespace SymmetricFunction

/-! ### 1. Bi-alphabet symmetric functions and canonical algebra homomorphisms -/

section BiAlphabetRing
variable (R : Type*) [CommRing R]

/-- **The bi-alphabet symmetric function algebra** $\Lambda_R \otimes_R \Lambda_R$, modeling
symmetric functions $f[X, Y]$ in two independent alphabets $X$ and $Y$. -/
abbrev BiSym := SymmetricFunction R ⊗[R] SymmetricFunction R

/-- First-alphabet embedding $f \mapsto f[X] = f \otimes 1$ into `BiSym R`. -/
noncomputable def inlX : SymmetricFunction R →ₐ[R] BiSym R :=
  Algebra.TensorProduct.includeLeft

/-- Definitional expansion of `inlX`. -/
theorem inlX_def : inlX R = Algebra.TensorProduct.includeLeft := (rfl)

/-- Second-alphabet embedding $f \mapsto f[Y] = 1 \otimes f$ into `BiSym R`. -/
noncomputable def inrY : SymmetricFunction R →ₐ[R] BiSym R :=
  Algebra.TensorProduct.includeRight

/-- Definitional expansion of `inrY`. -/
theorem inrY_def : inrY R = Algebra.TensorProduct.includeRight := (rfl)

/-- Alphabet-sum substitution $f \mapsto f[X + Y] = \Delta(f)$ into `BiSym R`. -/
noncomputable def addXY : SymmetricFunction R →ₐ[R] BiSym R :=
  Bialgebra.comulAlgHom R (SymmetricFunction R)

/-- Definitional expansion of `addXY` as the bialgebra comultiplication. -/
theorem addXY_def : addXY R = Bialgebra.comulAlgHom R (SymmetricFunction R) := (rfl)

/-- Iterated alphabet substitution $f \mapsto f[2X + Y]$ into `BiSym R`, obtained by applying
$f \mapsto f[X]$ on the left tensor factor of $\Delta(f)$ and $g \mapsto g[X + Y]$ on the right. -/
noncomputable def twoXAddY : SymmetricFunction R →ₐ[R] BiSym R :=
  (Algebra.TensorProduct.productMap (inlX R) (addXY R)).comp
    (Bialgebra.comulAlgHom R (SymmetricFunction R))

/-- Definitional expansion of `twoXAddY`. -/
theorem twoXAddY_def :
    twoXAddY R = (Algebra.TensorProduct.productMap (inlX R) (addXY R)).comp
      (Bialgebra.comulAlgHom R (SymmetricFunction R)) := (rfl)

/-- Alphabet-coalescing specialization $Y \mapsto X$ (`f ⊗ g ↦ f * g`) from `BiSym R` to
`SymmetricFunction R`. -/
noncomputable def evalYEqX : BiSym R →ₐ[R] SymmetricFunction R :=
  Algebra.TensorProduct.lmul' R

/-- Definitional expansion of `evalYEqX` as `Algebra.TensorProduct.lmul' R`. -/
theorem evalYEqX_def : evalYEqX R = Algebra.TensorProduct.lmul' R := (rfl)

variable {R}

/-- Explicit tensor form of `inlX`: `inlX R f = f ⊗ₜ[R] 1`. -/
theorem inlX_apply (f : SymmetricFunction R) : inlX R f = f ⊗ₜ[R] 1 := (rfl)

/-- Explicit tensor form of `inrY`: `inrY R f = 1 ⊗ₜ[R] f`. -/
theorem inrY_apply (f : SymmetricFunction R) : inrY R f = 1 ⊗ₜ[R] f := (rfl)

/-- Product of first- and second-alphabet embeddings: `inlX R f * inrY R g = f ⊗ₜ[R] g`. -/
theorem inlX_mul_inrY (f g : SymmetricFunction R) : inlX R f * inrY R g = f ⊗ₜ[R] g := by
  rw [inlX_apply, inrY_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Commuted product of embeddings: `inrY R g * inlX R f = f ⊗ₜ[R] g`. -/
theorem inrY_mul_inlX (g f : SymmetricFunction R) : inrY R g * inlX R f = f ⊗ₜ[R] g := by
  rw [mul_comm, inlX_mul_inrY]

/-- `addXY` on $h_n$: $h_n[X + Y] = \sum_{i + j = n} h_i[X] \otimes h_j[Y]$. -/
@[simp, grind =] theorem addXY_of_stableHsymm (n : ℕ) :
    addXY R (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (DirectSum.of _ p.1 (stableHsymm R p.1) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ p.2 (stableHsymm R p.2) := by
  rw [addXY_def, Bialgebra.comulAlgHom_apply, comul_of_stableHsymm]

/-- `addXY` on $e_n$: $e_n[X + Y] = \sum_{i + j = n} e_i[X] \otimes e_j[Y]$. -/
@[simp, grind =] theorem addXY_of_stableEsymm (n : ℕ) :
    addXY R (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (DirectSum.of _ p.1 (stableEsymm R p.1) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ p.2 (stableEsymm R p.2) := by
  rw [addXY_def, Bialgebra.comulAlgHom_apply, comul_of_stableEsymm]

/-- `addXY` on $s_\lambda$:
$s_\lambda[X + Y] = \sum_{\mu \subseteq \lambda} s_\mu \otimes s_{\lambda/\mu}$. -/
@[simp, grind =] theorem addXY_of_stableSchur {n : ℕ} (lam : n.Partition) :
    addXY R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams,
        (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ ((ofPartition lam).card - mu.card)
            (stableSkewSchur R mu (ofPartition lam)) := by
  rw [addXY_def, Bialgebra.comulAlgHom_apply, comul_of_stableSchur]

/-- `addXY` on power sums $p_n$ ($n \ne 0$): $p_n[X + Y] = p_n \otimes 1 + 1 \otimes p_n$. -/
@[simp, grind =] theorem addXY_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    addXY R (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum R hn) ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] DirectSum.of _ n (stablePsum R hn) := by
  rw [addXY_def, Bialgebra.comulAlgHom_apply, comul_of_stablePsum]

/-- `twoXAddY` on $h_n$:
$h_n[2X + Y] = \sum_{i + j = n} h_i[X] \cdot (\sum_{a + b = j} h_a[X] \otimes h_b[Y])$. -/
@[simp, grind =] theorem twoXAddY_of_stableHsymm (n : ℕ) :
    twoXAddY R (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        inlX R (DirectSum.of _ p.1 (stableHsymm R p.1)) *
          ∑ q ∈ Finset.antidiagonal p.2,
            (DirectSum.of _ q.1 (stableHsymm R q.1) : SymmetricFunction R) ⊗ₜ[R]
              DirectSum.of _ q.2 (stableHsymm R q.2) := by
  rw [twoXAddY_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableHsymm, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Algebra.TensorProduct.productMap_apply_tmul, addXY_of_stableHsymm]

/-- `twoXAddY` on $e_n$:
$e_n[2X + Y] = \sum_{i + j = n} e_i[X] \cdot (\sum_{a + b = j} e_a[X] \otimes e_b[Y])$. -/
@[simp, grind =] theorem twoXAddY_of_stableEsymm (n : ℕ) :
    twoXAddY R (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        inlX R (DirectSum.of _ p.1 (stableEsymm R p.1)) *
          ∑ q ∈ Finset.antidiagonal p.2,
            (DirectSum.of _ q.1 (stableEsymm R q.1) : SymmetricFunction R) ⊗ₜ[R]
              DirectSum.of _ q.2 (stableEsymm R q.2) := by
  rw [twoXAddY_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableEsymm, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Algebra.TensorProduct.productMap_apply_tmul, addXY_of_stableEsymm]

/-- `twoXAddY` on $s_\lambda$: expands $s_\lambda[2X + Y]$ over $\mu \subseteq \lambda$. -/
@[simp, grind =] theorem twoXAddY_of_stableSchur {n : ℕ} (lam : n.Partition) :
    twoXAddY R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams,
        inlX R (DirectSum.of _ mu.card (stableSchur R (shapePartition mu))) *
          addXY R (DirectSum.of _ ((ofPartition lam).card - mu.card)
            (stableSkewSchur R mu (ofPartition lam))) := by
  rw [twoXAddY_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableSchur, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- `twoXAddY` on power sums $p_n$ ($n \ne 0$): $p_n[2X + Y] = 2 p_n[X] + p_n[Y]$. -/
@[simp, grind =] theorem twoXAddY_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    twoXAddY R (DirectSum.of _ n (stablePsum R hn)) =
      2 • inlX R (DirectSum.of _ n (stablePsum R hn)) +
        inrY R (DirectSum.of _ n (stablePsum R hn)) := by
  rw [twoXAddY_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stablePsum, map_add,
    Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    map_one, map_one, mul_one, one_mul, addXY_of_stablePsum, ← inlX_apply, ← inrY_apply,
    ← add_assoc, two_smul]

/-- `evalYEqX` multiplies pure tensors: `evalYEqX R (f ⊗ₜ g) = f * g`. -/
@[simp, grind =] theorem evalYEqX_tmul (f g : SymmetricFunction R) :
    evalYEqX R (f ⊗ₜ[R] g) = f * g := (rfl)

/-- Specializing $Y \mapsto X$ fixes `inlX`: `evalYEqX R (inlX R f) = f`. -/
@[simp, grind =] theorem evalYEqX_inlX (f : SymmetricFunction R) :
    evalYEqX R (inlX R f) = f := by rw [inlX_apply, evalYEqX_tmul, mul_one]

/-- Specializing $Y \mapsto X$ sends `inrY` to the identity: `evalYEqX R (inrY R f) = f`. -/
@[simp, grind =] theorem evalYEqX_inrY (f : SymmetricFunction R) :
    evalYEqX R (inrY R f) = f := by rw [inrY_apply, evalYEqX_tmul, one_mul]

@[simp, grind =] theorem evalYEqX_comp_inlX :
    (evalYEqX R).comp (inlX R) = AlgHom.id R (SymmetricFunction R) := AlgHom.ext evalYEqX_inlX

@[simp, grind =] theorem evalYEqX_comp_inrY :
    (evalYEqX R).comp (inrY R) = AlgHom.id R (SymmetricFunction R) := AlgHom.ext evalYEqX_inrY
end BiAlphabetRing

/-! ### 2. General plethystic addition and subtraction, and polynomial-ring specializations -/

section PlethysmAddSub
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Plethystic addition** of two $R$-algebra homomorphisms $\varphi, \psi : \Lambda_R \to A$,
defined by convolution $(\varphi \boxplus \psi)(f) = \mu_A((\varphi \otimes \psi)(\Delta f))$. -/
noncomputable def plethysmAdd (φ ψ : SymmetricFunction R →ₐ[R] A) : SymmetricFunction R →ₐ[R] A :=
  (Algebra.TensorProduct.productMap φ ψ).comp (Bialgebra.comulAlgHom R (SymmetricFunction R))

/-- Definitional expansion of `plethysmAdd`. -/
theorem plethysmAdd_def (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd φ ψ =
      (Algebra.TensorProduct.productMap φ ψ).comp
        (Bialgebra.comulAlgHom R (SymmetricFunction R)) := (rfl)

/-- **Plethystic subtraction** of two $R$-algebra homomorphisms $\varphi, \psi : \Lambda_R \to A$,
defined by precomposing $\psi$ with the Hopf antipode $S$:
$(\varphi \boxminus \psi) := \varphi \boxplus (\psi \circ S)$. -/
noncomputable def plethysmSub (φ ψ : SymmetricFunction R →ₐ[R] A) : SymmetricFunction R →ₐ[R] A :=
  plethysmAdd φ (ψ.comp (antipodeAlgEquiv R).toAlgHom)

/-- Definitional expansion of `plethysmSub`. -/
theorem plethysmSub_def (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmSub φ ψ = plethysmAdd φ (ψ.comp (antipodeAlgEquiv R).toAlgHom) := (rfl)

/-- Plethystic sum on $h_n$:
$(\varphi \boxplus \psi)(h_n) = \sum_{i + j = n} \varphi(h_i)\psi(h_j)$. -/
@[simp, grind =] theorem plethysmAdd_of_stableHsymm (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmAdd φ ψ (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        φ (DirectSum.of _ p.1 (stableHsymm R p.1)) *
          ψ (DirectSum.of _ p.2 (stableHsymm R p.2)) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableHsymm,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- Range-sum form of `plethysmAdd_of_stableHsymm`. -/
theorem plethysmAdd_of_stableHsymm_eq_sum_range (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmAdd φ ψ (DirectSum.of _ n (stableHsymm R n)) =
      ∑ i ∈ Finset.range (n + 1),
        φ (DirectSum.of _ i (stableHsymm R i)) *
          ψ (DirectSum.of _ (n - i) (stableHsymm R (n - i))) := by
  rw [plethysmAdd_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Plethystic sum on $e_n$:
$(\varphi \boxplus \psi)(e_n) = \sum_{i + j = n} \varphi(e_i)\psi(e_j)$. -/
@[simp, grind =] theorem plethysmAdd_of_stableEsymm (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmAdd φ ψ (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        φ (DirectSum.of _ p.1 (stableEsymm R p.1)) *
          ψ (DirectSum.of _ p.2 (stableEsymm R p.2)) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableEsymm,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- Range-sum form of `plethysmAdd_of_stableEsymm`. -/
theorem plethysmAdd_of_stableEsymm_eq_sum_range (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmAdd φ ψ (DirectSum.of _ n (stableEsymm R n)) =
      ∑ i ∈ Finset.range (n + 1),
        φ (DirectSum.of _ i (stableEsymm R i)) *
          ψ (DirectSum.of _ (n - i) (stableEsymm R (n - i))) := by
  rw [plethysmAdd_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Plethystic sum on $s_\lambda$:
$(\varphi \boxplus \psi)(s_\lambda) = \sum_{\mu \subseteq \lambda}
\varphi(s_\mu)\psi(s_{\lambda/\mu})$. -/
@[simp, grind =] theorem plethysmAdd_of_stableSchur (φ ψ : SymmetricFunction R →ₐ[R] A) {n : ℕ}
    (lam : n.Partition) :
    plethysmAdd φ ψ (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams,
        φ (DirectSum.of _ mu.card (stableSchur R (shapePartition mu))) *
          ψ (DirectSum.of _ ((ofPartition lam).card - mu.card)
            (stableSkewSchur R mu (ofPartition lam))) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableSchur,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- Plethystic sum on $p_n$ ($n \ne 0$):
$(\varphi \boxplus \psi)(p_n) = \varphi(p_n) + \psi(p_n)$. -/
@[simp, grind =] theorem plethysmAdd_of_stablePsum (φ ψ : SymmetricFunction R →ₐ[R] A) {n : ℕ}
    (hn : n ≠ 0) :
    plethysmAdd φ ψ (DirectSum.of _ n (stablePsum R hn)) =
      φ (DirectSum.of _ n (stablePsum R hn)) + ψ (DirectSum.of _ n (stablePsum R hn)) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stablePsum,
    map_add, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, mul_one, one_mul]

/-- **Plethystic difference on $h_n$**:
$(\varphi \boxminus \psi)(h_n) = \sum_{i + j = n} (-1)^j \varphi(h_i)\psi(e_j)$. -/
@[simp, grind =] theorem plethysmSub_of_stableHsymm (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmSub φ ψ (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (-1 : R) ^ p.2 •
          (φ (DirectSum.of _ p.1 (stableHsymm R p.1)) *
            ψ (DirectSum.of _ p.2 (stableEsymm R p.2))) := by
  rw [plethysmSub_def, plethysmAdd_of_stableHsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← antipode_eq_antipodeAlgEquiv,
    antipode_of_stableHsymm, map_mul, map_pow, map_neg, map_one, Algebra.smul_def, map_pow,
    map_neg, map_one]; ring

/-- Range-sum form of `plethysmSub_of_stableHsymm`. -/
theorem plethysmSub_of_stableHsymm_eq_sum_range (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmSub φ ψ (DirectSum.of _ n (stableHsymm R n)) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - i) •
          (φ (DirectSum.of _ i (stableHsymm R i)) *
            ψ (DirectSum.of _ (n - i) (stableEsymm R (n - i)))) := by
  rw [plethysmSub_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Plethystic difference on $e_n$:
$(\varphi \boxminus \psi)(e_n) = \sum_{i + j = n} (-1)^j \varphi(e_i)\psi(h_j)$. -/
@[simp, grind =] theorem plethysmSub_of_stableEsymm (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    plethysmSub φ ψ (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (-1 : R) ^ p.2 •
          (φ (DirectSum.of _ p.1 (stableEsymm R p.1)) *
            ψ (DirectSum.of _ p.2 (stableHsymm R p.2))) := by
  rw [plethysmSub_def, plethysmAdd_of_stableEsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← antipode_eq_antipodeAlgEquiv,
    antipode_of_stableEsymm, map_mul, map_pow, map_neg, map_one, Algebra.smul_def, map_pow,
    map_neg, map_one]; ring

/-- Plethystic difference on $p_n$ ($n \ne 0$):
$(\varphi \boxminus \psi)(p_n) = \varphi(p_n) - \psi(p_n)$. -/
@[simp, grind =] theorem plethysmSub_of_stablePsum (φ ψ : SymmetricFunction R →ₐ[R] A) {n : ℕ}
    (hn : n ≠ 0) :
    plethysmSub φ ψ (DirectSum.of _ n (stablePsum R hn)) =
      φ (DirectSum.of _ n (stablePsum R hn)) - ψ (DirectSum.of _ n (stablePsum R hn)) := by
  rw [plethysmSub_def, plethysmAdd_of_stablePsum, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← antipode_eq_antipodeAlgEquiv, antipode_of_stablePsum, map_neg, sub_eq_add_neg]

/-- Plethystic addition is commutative (cocommutativity of $\Lambda_R$ and commutativity of $A$). -/
theorem plethysmAdd_comm (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd φ ψ = plethysmAdd ψ φ :=
  algHom_ext fun r ↦ by
    rw [plethysmAdd_of_stableEsymm, plethysmAdd_of_stableEsymm, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Plethystic addition is associative (coassociativity of $\Delta$). -/
theorem plethysmAdd_assoc (φ ψ χ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd (plethysmAdd φ ψ) χ = plethysmAdd φ (plethysmAdd ψ χ) :=
  algHom_ext fun r ↦ by
    simp only [plethysmAdd_of_stableEsymm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst (r + 1) fun a b c ↦
      φ (DirectSum.of _ a (stableEsymm R a)) *
        (ψ (DirectSum.of _ b (stableEsymm R b)) * χ (DirectSum.of _ c (stableEsymm R c)))

private theorem plethysmAdd_antipode_self (ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmSub ψ ψ =
      (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R (SymmetricFunction R)) :=
  algHom_ext fun r ↦ by
    rw [plethysmSub_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_of_ne_zero R (Nat.succ_ne_zero r),
      map_zero]
    have hterm (i : ℕ) :
        (-1 : R) ^ (r + 1 - i) •
            (ψ (DirectSum.of _ i (stableEsymm R i)) *
              ψ (DirectSum.of _ (r + 1 - i) (stableHsymm R (r + 1 - i)))) =
          ψ (DirectSum.of _ i (stableEsymm R i) *
            ((-1 : SymmetricFunction R) ^ (r + 1 - i) *
              DirectSum.of _ (r + 1 - i) (stableHsymm R (r + 1 - i)))) := by
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
      have hsmul (k : ℕ) (x : A) : (-1 : R) ^ k • x = (-1 : A) ^ k * x := by
        rw [Algebra.smul_def, map_pow, map_neg, map_one]
      rw [hsmul, mul_left_comm]
    simp_rw [hterm, ← map_sum, sum_range_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm,
      ite_eq_right (Nat.succ_ne_zero r), map_zero]

private theorem plethysmAdd_counit_right (φ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd φ ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R (SymmetricFunction R))) = φ :=
  algHom_ext fun r ↦ by
    rw [plethysmAdd_of_stableEsymm, Finset.Nat.sum_antidiagonal_succ']
    simp [counit_of_ne_zero R (Nat.succ_ne_zero _)]

/-- **Plethystic cancellation** $(\varphi \boxminus \psi) \boxplus \psi = \varphi$. -/
@[simp, grind =] theorem plethysmAdd_plethysmSub_cancel (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd (plethysmSub φ ψ) ψ = φ := by
  rw [plethysmSub_def, plethysmAdd_assoc, plethysmAdd_comm (ψ.comp _), ← plethysmSub_def,
    plethysmAdd_antipode_self, plethysmAdd_counit_right]

/-- **Plethystic cancellation** $\psi \boxplus (\varphi \boxminus \psi) = \varphi$. -/
@[simp, grind =] theorem plethysmAdd_right_plethysmSub_cancel (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmAdd ψ (plethysmSub φ ψ) = φ := by
  rw [plethysmAdd_comm, plethysmAdd_plethysmSub_cancel]

/-- **Plethystic cancellation** $(\varphi \boxplus \psi) \boxminus \psi = \varphi$. -/
@[simp, grind =] theorem plethysmSub_plethysmAdd_cancel (φ ψ : SymmetricFunction R →ₐ[R] A) :
    plethysmSub (plethysmAdd φ ψ) ψ = φ := by
  rw [plethysmSub_def, plethysmAdd_assoc, ← plethysmSub_def, plethysmAdd_antipode_self,
    plethysmAdd_counit_right]
end PlethysmAddSub

/-- `addXY R` is the plethystic sum `plethysmAdd (inlX R) (inrY R)`. -/
theorem addXY_eq_plethysmAdd (R : Type*) [CommRing R] :
    addXY R = plethysmAdd (inlX R) (inrY R) :=
  algHom_ext fun r ↦ by
    rw [addXY_of_stableEsymm, plethysmAdd_of_stableEsymm]
    exact Finset.sum_congr rfl fun _ _ ↦ (inlX_mul_inrY _ _).symm

/-- `twoXAddY R` is the plethystic sum `plethysmAdd (inlX R) (addXY R)`. -/
theorem twoXAddY_eq_plethysmAdd (R : Type*) [CommRing R] :
    twoXAddY R = plethysmAdd (inlX R) (addXY R) := (rfl)

/-- Subtracting $X$ plethystically from $2X + Y$ recovers $X + Y$. -/
@[simp, grind =] theorem plethysmSub_twoXAddY_inlX (R : Type*) [CommRing R] :
    plethysmSub (twoXAddY R) (inlX R) = addXY R := by
  rw [twoXAddY_eq_plethysmAdd, plethysmAdd_comm, plethysmSub_plethysmAdd_cancel]

/-- Subtracting $Y$ plethystically from $X + Y$ recovers $X$. -/
@[simp, grind =] theorem plethysmSub_addXY_inrY (R : Type*) [CommRing R] :
    plethysmSub (addXY R) (inrY R) = inlX R := by
  rw [addXY_eq_plethysmAdd, plethysmSub_plethysmAdd_cancel]

section ScaleAndPolynomialPlethysm
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private noncomputable def scaleComponent (φ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] Polynomial A :=
  (Polynomial.monomial n).restrictScalars R ∘ₗ φ.toLinearMap ∘ₗ
    DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n

private theorem scaleComponent_gOne (φ : SymmetricFunction R →ₐ[R] A) :
    scaleComponent φ 0 (GradedMonoid.GOne.one (A := fun k ↦ stableSymmetricSubmodule R k)) = 1 := by
  change Polynomial.monomial 0 (φ (DirectSum.of _ 0 (stableSymmetricOne R))) = 1
  rw [of_stableSymmetricOne, map_one, Polynomial.monomial_zero_left, map_one]

private theorem scaleComponent_gMul (φ : SymmetricFunction R →ₐ[R] A) {i j : ℕ}
    (f : stableSymmetricSubmodule R i) (g : stableSymmetricSubmodule R j) :
    scaleComponent φ (i + j)
        (GradedMonoid.GMul.mul (A := fun k ↦ stableSymmetricSubmodule R k) f g) =
      scaleComponent φ i f * scaleComponent φ j g := by
  change Polynomial.monomial (i + j)
      (φ (DirectSum.of _ (i + j)
        (GradedMonoid.GMul.mul (A := fun k ↦ stableSymmetricSubmodule R k) f g))) =
    Polynomial.monomial i (φ (DirectSum.of _ i f)) *
      Polynomial.monomial j (φ (DirectSum.of _ j g))
  rw [← DirectSum.of_mul_of, map_mul, Polynomial.monomial_mul_monomial]

/-- Graded $R$-algebra homomorphism $\Lambda_R \to A[t]$ sending a homogeneous symmetric function
$f \in \Lambda_R^n$ to $\varphi(f) t^n$. -/
noncomputable def scaleAlgHom (φ : SymmetricFunction R →ₐ[R] A) :
    SymmetricFunction R →ₐ[R] Polynomial A :=
  DirectSum.toAlgebra R _ (scaleComponent φ) (scaleComponent_gOne φ)
    fun {_ _} f g ↦ scaleComponent_gMul φ f g

@[simp, grind =] theorem scaleAlgHom_of (φ : SymmetricFunction R →ₐ[R] A) (n : ℕ)
    (f : stableSymmetricSubmodule R n) :
    scaleAlgHom φ (DirectSum.of _ n f) = Polynomial.monomial n (φ (DirectSum.of _ n f)) := by
  rw [scaleAlgHom, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i ↦ (scaleComponent φ i).toAddMonoidHom) _ _ n f

variable (R)
/-- Graded $t$-scaling $f \mapsto f[tX]$ in `(BiSym R)[t]`, sending $f \in \Lambda_R^n$ to
$t^n f[X]$. -/
noncomputable def scaleX : SymmetricFunction R →ₐ[R] Polynomial (BiSym R) :=
  scaleAlgHom (inlX R)

/-- Definitional expansion of `scaleX`. -/
theorem scaleX_def : scaleX R = scaleAlgHom (inlX R) := (rfl)

/-- **Polynomial plethysm $h_n[(t - 1)X]$** in `(BiSym R)[t]`. -/
noncomputable def hSubOneX (n : ℕ) : Polynomial (BiSym R) :=
  plethysmSub (scaleX R) (Polynomial.CAlgHom.comp (inlX R)) (DirectSum.of _ n (stableHsymm R n))

/-- Definitional expansion of `hSubOneX`. -/
theorem hSubOneX_def (n : ℕ) :
    hSubOneX R n =
      plethysmSub (scaleX R) (Polynomial.CAlgHom.comp (inlX R))
        (DirectSum.of _ n (stableHsymm R n)) := (rfl)

/-- **Polynomial plethysm $h_n[(t - 1)X - Y]$** in `(BiSym R)[t]`. -/
noncomputable def hSubOneXSubY (n : ℕ) : Polynomial (BiSym R) :=
  plethysmSub (scaleX R) (Polynomial.CAlgHom.comp (addXY R)) (DirectSum.of _ n (stableHsymm R n))

/-- Definitional expansion of `hSubOneXSubY`. -/
theorem hSubOneXSubY_def (n : ℕ) :
    hSubOneXSubY R n =
      plethysmSub (scaleX R) (Polynomial.CAlgHom.comp (addXY R))
        (DirectSum.of _ n (stableHsymm R n)) := (rfl)

variable {R}
/-- `scaleX` sends any degree-$n$ homogeneous symmetric function $f$ to $t^n f[X]$. -/
@[simp, grind =] theorem scaleX_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    scaleX R (DirectSum.of _ n f) = Polynomial.monomial n (inlX R (DirectSum.of _ n f)) :=
  scaleAlgHom_of (inlX R) n f

/-- `scaleX` on $h_n$: `scaleX R (h_n) = t^n h_n[X]`. -/
theorem scaleX_of_stableHsymm (n : ℕ) :
    scaleX R (DirectSum.of _ n (stableHsymm R n)) =
      Polynomial.monomial n (inlX R (DirectSum.of _ n (stableHsymm R n))) :=
  scaleX_of n _

/-- **Explicit expansion of $h_n[(t - 1)X]$**:
$h_n[(t - 1)X] = \sum_{j=0}^n (-1)^{n-j} h_j[X] e_{n-j}[X] t^j$. -/
theorem hSubOneX_eq_sum (n : ℕ) :
    hSubOneX R n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.monomial j
          ((-1 : R) ^ (n - j) •
            (inlX R (DirectSum.of _ j (stableHsymm R j)) *
              inlX R (DirectSum.of _ (n - j) (stableEsymm R (n - j))))) := by
  rw [hSubOneX_def, plethysmSub_of_stableHsymm_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaleX_of, AlgHom.comp_apply, Polynomial.CAlgHom_apply, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, add_zero, Polynomial.smul_monomial]

/-- **Alphabet-splitting convolution $\sum_{k=0}^n h_k[X] h_{n-k}[(t-1)X] = t^n h_n[X]$**. -/
theorem sum_hX_mul_hSubOneX (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (inlX R (DirectSum.of _ k (stableHsymm R k))) * hSubOneX R (n - k) =
      Polynomial.monomial n (inlX R (DirectSum.of _ n (stableHsymm R n))) := by
  have hc := DFunLike.congr_fun
    (plethysmAdd_right_plethysmSub_cancel (scaleX R)
      ((Polynomial.CAlgHom (R := R) (A := BiSym R)).comp (inlX R)))
    (DirectSum.of _ n (stableHsymm R n))
  rw [plethysmAdd_of_stableHsymm_eq_sum_range, scaleX_of] at hc
  exact hc

/-- **Bi-alphabet convolution $\sum_{k=0}^n h_k[X + Y] h_{n-k}[(t-1)X - Y] = t^n h_n[X]$**. -/
theorem sum_hXY_mul_hSubOneXSubY (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (addXY R (DirectSum.of _ k (stableHsymm R k))) * hSubOneXSubY R (n - k) =
      Polynomial.monomial n (inlX R (DirectSum.of _ n (stableHsymm R n))) := by
  have hc := DFunLike.congr_fun
    (plethysmAdd_right_plethysmSub_cancel (scaleX R)
      ((Polynomial.CAlgHom (R := R) (A := BiSym R)).comp (addXY R)))
    (DirectSum.of _ n (stableHsymm R n))
  rw [plethysmAdd_of_stableHsymm_eq_sum_range, scaleX_of] at hc
  exact hc
end ScaleAndPolynomialPlethysm

/-! ### 3. Formal generating power series -/

section GeneratingSeries
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Complete homogeneous generating series $H_\varphi(z) = \sum_{n \ge 0} \varphi(h_n) z^n$. -/
noncomputable def seriesH (φ : SymmetricFunction R →ₐ[R] A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ φ (DirectSum.of _ n (stableHsymm R n))

/-- Formal elementary generating series $E_\varphi(z) = \sum_{n \ge 0} \varphi(e_n) z^n$. -/
noncomputable def seriesE (φ : SymmetricFunction R →ₐ[R] A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ φ (DirectSum.of _ n (stableEsymm R n))

/-- Signed formal elementary generating series
$E_\varphi(-z) = \sum_{n \ge 0} (-1)^n \varphi(e_n) z^n$. -/
noncomputable def seriesNegE (φ : SymmetricFunction R →ₐ[R] A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ (-1 : A) ^ n * φ (DirectSum.of _ n (stableEsymm R n))

@[simp, grind =] theorem coeff_seriesH (φ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    PowerSeries.coeff n (seriesH φ) = φ (DirectSum.of _ n (stableHsymm R n)) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_seriesH (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.constantCoeff (seriesH φ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesH, stableHsymm_zero,
    of_stableSymmetricOne, map_one]

@[simp, grind =] theorem coeff_seriesE (φ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    PowerSeries.coeff n (seriesE φ) = φ (DirectSum.of _ n (stableEsymm R n)) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_seriesE (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.constantCoeff (seriesE φ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesE, stableEsymm_zero,
    of_stableSymmetricOne, map_one]

@[simp, grind =] theorem coeff_seriesNegE (φ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    PowerSeries.coeff n (seriesNegE φ) = (-1 : A) ^ n * φ (DirectSum.of _ n (stableEsymm R n)) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_seriesNegE (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.constantCoeff (seriesNegE φ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesNegE, pow_zero, one_mul,
    stableEsymm_zero, of_stableSymmetricOne, map_one]

/-- Multiplicativity of $H(z)$ under plethystic addition:
$H_{\varphi \boxplus \psi}(z) = H_\varphi(z) H_\psi(z)$. -/
theorem seriesH_plethysmAdd (φ ψ : SymmetricFunction R →ₐ[R] A) :
    seriesH (plethysmAdd φ ψ) = seriesH φ * seriesH ψ :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_seriesH, PowerSeries.coeff_mul, plethysmAdd_of_stableHsymm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_seriesH, coeff_seriesH]

/-- Multiplicativity of $E(z)$ under plethystic addition:
$E_{\varphi \boxplus \psi}(z) = E_\varphi(z) E_\psi(z)$. -/
theorem seriesE_plethysmAdd (φ ψ : SymmetricFunction R →ₐ[R] A) :
    seriesE (plethysmAdd φ ψ) = seriesE φ * seriesE ψ :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_seriesE, PowerSeries.coeff_mul, plethysmAdd_of_stableEsymm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_seriesE, coeff_seriesE]

/-- Multiplicativity of $E(-z)$ under plethystic addition:
$E_{\varphi \boxplus \psi}(-z) = E_\varphi(-z) E_\psi(-z)$. -/
theorem seriesNegE_plethysmAdd (φ ψ : SymmetricFunction R →ₐ[R] A) :
    seriesNegE (plethysmAdd φ ψ) = seriesNegE φ * seriesNegE ψ :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_seriesNegE, PowerSeries.coeff_mul, plethysmAdd_of_stableEsymm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [coeff_seriesNegE, coeff_seriesNegE, ← Finset.mem_antidiagonal.mp hp, pow_add]
    ring

/-- **Fundamental generating-series reciprocity** $H_\varphi(z) E_\varphi(-z) = 1$. -/
@[simp, grind =] theorem seriesH_mul_seriesNegE (φ : SymmetricFunction R →ₐ[R] A) :
    seriesH φ * seriesNegE φ = 1 :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm (i : ℕ) :
        PowerSeries.coeff i (seriesH φ) * PowerSeries.coeff (n - i) (seriesNegE φ) =
          φ (DirectSum.of _ i (stableHsymm R i) *
            ((-1 : SymmetricFunction R) ^ (n - i) *
              DirectSum.of _ (n - i) (stableEsymm R (n - i)))) := by
      rw [coeff_seriesH, coeff_seriesNegE, map_mul, map_mul, map_pow, map_neg, map_one]
    simp_rw [hterm, ← map_sum, sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm]
    split_ifs <;> simp

/-- Commuted generating-series reciprocity $E_\varphi(-z) H_\varphi(z) = 1$. -/
@[simp, grind =] theorem seriesNegE_mul_seriesH (φ : SymmetricFunction R →ₐ[R] A) :
    seriesNegE φ * seriesH φ = 1 := by rw [mul_comm, seriesH_mul_seriesNegE]

/-- `seriesH φ` is a unit in `PowerSeries A` (with inverse `seriesNegE φ`). -/
theorem isUnit_seriesH (φ : SymmetricFunction R →ₐ[R] A) : IsUnit (seriesH φ) :=
  IsUnit.of_mul_eq_one (seriesNegE φ) (seriesH_mul_seriesNegE φ)

/-- `seriesNegE φ` is a unit in `PowerSeries A` (with inverse `seriesH φ`). -/
theorem isUnit_seriesNegE (φ : SymmetricFunction R →ₐ[R] A) : IsUnit (seriesNegE φ) :=
  IsUnit.of_mul_eq_one (seriesH φ) (seriesNegE_mul_seriesH φ)
end GeneratingSeries

/-- Alphabet-sum factorization $H[X + Y](z) = H[X](z) H[Y](z)$ in `(BiSym R)⟦z⟧`. -/
theorem seriesH_addXY (R : Type*) [CommRing R] :
    seriesH (addXY R) = seriesH (inlX R) * seriesH (inrY R) := by
  rw [addXY_eq_plethysmAdd, seriesH_plethysmAdd]

/-- Alphabet-sum factorization $E[X + Y](z) = E[X](z) E[Y](z)$ in `(BiSym R)⟦z⟧`. -/
theorem seriesE_addXY (R : Type*) [CommRing R] :
    seriesE (addXY R) = seriesE (inlX R) * seriesE (inrY R) := by
  rw [addXY_eq_plethysmAdd, seriesE_plethysmAdd]

/-- Signed alphabet-sum factorization $E[X + Y](-z) = E[X](-z) E[Y](-z)$ in `(BiSym R)⟦z⟧`. -/
theorem seriesNegE_addXY (R : Type*) [CommRing R] :
    seriesNegE (addXY R) = seriesNegE (inlX R) * seriesNegE (inrY R) := by
  rw [addXY_eq_plethysmAdd, seriesNegE_plethysmAdd]

/-- Iterated factorization $H[2X + Y](z) = H[X + Y](z) H[X](z)$ in `(BiSym R)⟦z⟧`. -/
theorem seriesH_twoXAddY (R : Type*) [CommRing R] :
    seriesH (twoXAddY R) = seriesH (addXY R) * seriesH (inlX R) := by
  rw [twoXAddY_eq_plethysmAdd, plethysmAdd_comm, seriesH_plethysmAdd]

/-- Iterated signed factorization $E[2X + Y](-z) = E[X + Y](-z) E[X](-z)$ in `(BiSym R)⟦z⟧`. -/
theorem seriesNegE_twoXAddY (R : Type*) [CommRing R] :
    seriesNegE (twoXAddY R) = seriesNegE (addXY R) * seriesNegE (inlX R) := by
  rw [twoXAddY_eq_plethysmAdd, plethysmAdd_comm, seriesNegE_plethysmAdd]

/-! ### 4. Bi-Schur basis, coordinate functionals, and bi-Schur positivity -/

section BiSchurBasis
/-- A bipartition of total weight $n$: a degree split $k \in \{0, \dots, n\}$ together with a
partition of $k$ and a partition of $n - k$. -/
abbrev Bipartition (n : ℕ) := Σ k : Fin (n + 1), k.1.Partition × (n - k.1).Partition

variable (R : Type*) [CommRing R]

/-- **Bi-Schur function**
$s_\lambda[X] s_\mu[Y] := s_\lambda \otimes s_\mu \in \Lambda_R \otimes_R \Lambda_R$. -/
noncomputable def biSchur {a b : ℕ} (lam : a.Partition) (mu : b.Partition) : BiSym R :=
  (DirectSum.of _ a (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
    DirectSum.of _ b (stableSchur R mu)

/-- Definitional expansion of `biSchur`. -/
theorem biSchur_def {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    biSchur R lam mu =
      (DirectSum.of _ a (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ b (stableSchur R mu) := (rfl)

/-- **Bi-Schur basis** of `BiSym R` indexed by pairs of partitions $(\lambda, \mu)$. -/
noncomputable def biSchurBasis :
    Module.Basis ((Σ a : ℕ, a.Partition) × (Σ b : ℕ, b.Partition)) R (BiSym R) :=
  (schurBasis R).tensorProduct (schurBasis R)

/-- **Bi-Schur coordinate functional** extracting the coefficient of $s_\lambda[X] s_\mu[Y]$ in an
element of `BiSym R`. -/
noncomputable def biSchurCoeff {a b : ℕ} (lam : a.Partition) (mu : b.Partition) : BiSym R →ₗ[R] R :=
  Finsupp.lapply (⟨a, lam⟩, ⟨b, mu⟩) ∘ₗ (biSchurBasis R).repr.toLinearMap

/-- Definitional expansion of `biSchurCoeff`. -/
theorem biSchurCoeff_def {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    biSchurCoeff R lam mu =
      Finsupp.lapply (⟨a, lam⟩, ⟨b, mu⟩) ∘ₗ (biSchurBasis R).repr.toLinearMap := (rfl)

variable {R}

/-- Factorization of `biSchur` as a product of single-alphabet Schur embeddings. -/
theorem biSchur_eq_inlX_mul_inrY {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    biSchur R lam mu =
      inlX R (DirectSum.of _ a (stableSchur R lam)) *
        inrY R (DirectSum.of _ b (stableSchur R mu)) :=
  (inlX_mul_inrY _ _).symm

@[simp, grind =] theorem biSchurBasis_apply
    (p : (Σ a : ℕ, a.Partition) × (Σ b : ℕ, b.Partition)) :
    biSchurBasis R p = biSchur R p.1.2 p.2.2 := by
  rw [biSchurBasis, Module.Basis.tensorProduct_apply', schurBasis_apply, schurBasis_apply,
    biSchur_def]

/-- `biSchurCoeff` on a pure tensor $f \otimes g$ factors as the product of the homogeneous Schur
coordinates of $f$ and $g$. -/
@[simp, grind =] theorem biSchurCoeff_tmul {a b : ℕ} (lam : a.Partition) (mu : b.Partition)
    (f g : SymmetricFunction R) :
    biSchurCoeff R lam mu (f ⊗ₜ[R] g) =
      (stableSchurBasis R a).repr (f a) lam * (stableSchurBasis R b).repr (g b) mu := by
  change ((schurBasis R).tensorProduct (schurBasis R)).repr (f ⊗ₜ[R] g) (⟨a, lam⟩, ⟨b, mu⟩) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, schurBasis_repr_apply, schurBasis_repr_apply,
    smul_eq_mul, mul_comm]

/-- **Duality of `biSchurCoeff` and `biSchur`**. -/
@[simp, grind =] theorem biSchurCoeff_biSchur {a b c d : ℕ} (lam : a.Partition) (mu : b.Partition)
    (nu : c.Partition) (kappa : d.Partition) :
    biSchurCoeff R lam mu (biSchur R nu kappa) =
      if (⟨c, nu⟩ : Σ k : ℕ, k.Partition) = ⟨a, lam⟩ ∧
          (⟨d, kappa⟩ : Σ k : ℕ, k.Partition) = ⟨b, mu⟩
        then 1 else 0 := by
  have hbasis : biSchur R nu kappa = biSchurBasis R (⟨c, nu⟩, ⟨d, kappa⟩) :=
    (biSchurBasis_apply (R := R) (⟨c, nu⟩, ⟨d, kappa⟩)).symm
  rw [biSchurCoeff_def, hbasis, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩ rfl rfl

theorem biSchurCoeff_biSchur_self {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    biSchurCoeff R lam mu (biSchur R lam mu) = 1 := by simp

/-- **Extensionality of `BiSym R` by bi-Schur coordinates**. -/
theorem ext_biSchurCoeff {f g : BiSym R}
    (h : ∀ {a b : ℕ} (lam : a.Partition) (mu : b.Partition),
      biSchurCoeff R lam mu f = biSchurCoeff R lam mu g) :
    f = g :=
  (biSchurBasis R).ext_elem fun ⟨⟨_, lam⟩, ⟨_, mu⟩⟩ ↦ h lam mu
end BiSchurBasis

section BiSchurPositivity
/-- **Bi-Schur positivity**: an element $f \in \Lambda_R \otimes_R \Lambda_R$ is bi-Schur positive
if every bi-Schur coordinate $[s_\lambda[X] s_\mu[Y]]\, f$ is non-negative in $R$. -/
def IsBiSchurPositive {R : Type*} [CommRing R] [Preorder R] (f : BiSym R) : Prop :=
  ∀ ⦃a b : ℕ⦄ (lam : a.Partition) (mu : b.Partition), 0 ≤ biSchurCoeff R lam mu f

theorem isBiSchurPositive_iff {R : Type*} [CommRing R] [Preorder R] {f : BiSym R} :
    IsBiSchurPositive f ↔
      ∀ ⦃a b : ℕ⦄ (lam : a.Partition) (mu : b.Partition), 0 ≤ biSchurCoeff R lam mu f :=
  Iff.rfl

theorem IsBiSchurPositive.zero {R : Type*} [CommRing R] [Preorder R] :
    IsBiSchurPositive (0 : BiSym R) := fun _ _ lam mu ↦ by rw [map_zero]
section OrderedRing
variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
theorem IsBiSchurPositive.add {f g : BiSym R} (hf : IsBiSchurPositive f)
    (hg : IsBiSchurPositive g) : IsBiSchurPositive (f + g) := fun _ _ lam mu ↦ by
  rw [map_add]; exact add_nonneg (hf lam mu) (hg lam mu)

theorem IsBiSchurPositive.smul_of_nonneg {c : R} (hc : 0 ≤ c) {f : BiSym R}
    (hf : IsBiSchurPositive f) : IsBiSchurPositive (c • f) := fun _ _ lam mu ↦ by
  rw [map_smul, smul_eq_mul]; exact mul_nonneg hc (hf lam mu)

theorem IsBiSchurPositive.nsmul (n : ℕ) {f : BiSym R} (hf : IsBiSchurPositive f) :
    IsBiSchurPositive (n • f) := fun _ _ lam mu ↦ by
  rw [map_nsmul]; exact nsmul_nonneg (hf lam mu) n

theorem IsBiSchurPositive.sum {ι : Type*} (s : Finset ι) {f : ι → BiSym R}
    (hf : ∀ i ∈ s, IsBiSchurPositive (f i)) : IsBiSchurPositive (∑ i ∈ s, f i) :=
  fun _ _ lam mu ↦ by rw [map_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi lam mu

/-- Every bi-Schur basis element $s_\lambda[X] s_\mu[Y]$ is bi-Schur positive. -/
theorem isBiSchurPositive_biSchur {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    IsBiSchurPositive (biSchur R lam mu) := fun _ _ nu kappa ↦ by
  rw [biSchurCoeff_biSchur]; split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The unit $1 = s_\emptyset[X] s_\emptyset[Y]$ of `BiSym R` is bi-Schur positive. -/
theorem isBiSchurPositive_one : IsBiSchurPositive (1 : BiSym R) := by
  have h1 : (1 : BiSym R) = biSchur R (Nat.Partition.ones 0) (Nat.Partition.ones 0) := by
    rw [biSchur_def, show stableSchur R (Nat.Partition.ones 0) = stableEsymm R 0 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      stableEsymm_zero, of_stableSymmetricOne, Algebra.TensorProduct.one_def]
  rw [h1]; exact isBiSchurPositive_biSchur _ _

/-- **Littlewood–Richardson bi-Schur positivity of $s_\lambda[X + Y]$**: for every partition
$\lambda \vdash n$, `addXY R (s_λ)` is bi-Schur positive. -/
theorem isBiSchurPositive_addXY_of_stableSchur {n : ℕ} (lam : n.Partition) :
    IsBiSchurPositive (addXY R (DirectSum.of _ n (stableSchur R lam))) := by
  rw [addXY_of_stableSchur]
  refine IsBiSchurPositive.sum _ fun mu hmu ↦ ?_
  rw [of_stableSkewSchur_eq_sum_natCard_lrTableau_smul (YoungDiagram.mem_subdiagrams.mp hmu),
    tmul_sum]
  refine IsBiSchurPositive.sum _ fun nu _ ↦ ?_
  rw [tmul_smul, ← biSchur_def]
  exact (isBiSchurPositive_biSchur _ _).smul_of_nonneg (Nat.cast_nonneg _)
end OrderedRing

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses
/-- Nonzero positive witness over $\mathbb{Z}$: $h_1[X + Y] = s_{(1)}[X] + s_{(1)}[Y] \ne 0$ is
bi-Schur positive. -/
theorem isBiSchurPositive_and_ne_zero_addXY_stableHsymm_one :
    IsBiSchurPositive (addXY ℤ (DirectSum.of _ 1 (stableHsymm ℤ 1))) ∧
      addXY ℤ (DirectSum.of _ 1 (stableHsymm ℤ 1)) ≠ 0 := by
  have hEq : DirectSum.of (fun k ↦ stableSymmetricSubmodule ℤ k) 1 (stableHsymm ℤ 1) =
      DirectSum.of _ 1 (stableSchur ℤ (_root_.Nat.Partition.indiscrete 1)) :=
    ext_specialization fun _ ↦ by simp
  refine ⟨hEq ▸ isBiSchurPositive_addXY_of_stableSchur _, fun h0 ↦ ?_⟩
  have hc := congrArg
    (biSchurCoeff ℤ (_root_.Nat.Partition.indiscrete 1) (Nat.Partition.ones 0)) h0
  rw [addXY_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, map_add, map_zero, biSchurCoeff_tmul,
    biSchurCoeff_tmul] at hc
  have h1 : (stableSchurBasis ℤ 1).repr
      ((DirectSum.of _ 1 (stableHsymm ℤ 1) : SymmetricFunction ℤ) 1)
      (_root_.Nat.Partition.indiscrete 1) = 1 := by
    rw [hEq, DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have h00 : (stableSchurBasis ℤ 0).repr
      ((DirectSum.of _ 0 (stableHsymm ℤ 0) : SymmetricFunction ℤ) 0)
      (Nat.Partition.ones 0) = 1 := by
    rw [stableHsymm_zero, ← stableEsymm_zero,
      show stableEsymm ℤ 0 = stableSchur ℤ (Nat.Partition.ones 0) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have hz : (stableSchurBasis ℤ 1).repr
      ((DirectSum.of _ 0 (stableHsymm ℤ 0) : SymmetricFunction ℤ) 1)
      (_root_.Nat.Partition.indiscrete 1) = 0 := by
    rw [DirectSum.of_eq_of_ne _ _ _ (by decide), map_zero, Finsupp.zero_apply]
  rw [hz, zero_mul, zero_add, h1, h00, mul_one] at hc
  exact one_ne_zero hc

/-- Negative witness over $\mathbb{Z}$: the constant term $-e_1[X]$ of $h_1[(t - 1)X]$ is not
bi-Schur positive, showing `IsBiSchurPositive` is a strict cone in `BiSym ℤ`. -/
theorem not_isBiSchurPositive_coeff_zero_hSubOneX_one :
    ¬ IsBiSchurPositive ((hSubOneX ℤ 1).coeff 0) := by
  intro hpos
  have hle := hpos (Nat.Partition.ones 1) (Nat.Partition.ones 0)
  rw [hSubOneX_eq_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_one,
    Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_of_ne _ (by decide), add_zero] at hle
  have h10 : (1 : SymmetricFunction ℤ) =
      DirectSum.of _ 0 (stableSchur ℤ (Nat.Partition.ones 0)) := by
    rw [← of_stableSymmetricOne, ← stableEsymm_zero]
    exact congrArg (DirectSum.of _ 0)
      (stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp))
  have hterm : (-1 : ℤ) ^ (1 - 0) •
      (inlX ℤ (DirectSum.of _ 0 (stableHsymm ℤ 0)) *
        inlX ℤ (DirectSum.of _ (1 - 0) (stableEsymm ℤ (1 - 0)))) =
      -biSchur ℤ (Nat.Partition.ones 1) (Nat.Partition.ones 0) := by
    rw [Nat.sub_zero, pow_one, neg_one_smul, stableHsymm_zero, of_stableSymmetricOne, map_one,
      one_mul, inlX_apply, biSchur_def,
      show stableEsymm ℤ 1 = stableSchur ℤ (Nat.Partition.ones 1) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp), h10]
  rw [hterm, map_neg, biSchurCoeff_biSchur_self] at hle
  omega
end Witnesses
end BiSchurPositivity

end SymmetricFunction
end TauCeti
