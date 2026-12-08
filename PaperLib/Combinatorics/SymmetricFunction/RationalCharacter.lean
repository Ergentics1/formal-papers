module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur
public import PaperLib.Combinatorics.SymmetricFunction.UniversalCharacter

import TauCeti.Combinatorics.Young.BoxShuffle

/-!
# Koike's Universal Rational Character and Block Jacobi–Trudi Formulas

Over any commutative ring `R`, this module constructs Koike's bi-alphabet universal rational
character `univRationalBi` ($\mathrm{rs}_{\lambda, \mu}(X; Y) \in \Lambda_R \otimes_R \Lambda_R$)
and single-alphabet universal rational character `univRational` ($\mathrm{rs}_{\lambda, \mu} \in
\Lambda_R$) attached to a pair of Young diagrams $(\lambda, \mu)$, together with the tuple block
Jacobi–Trudi matrices `univRationalTupleMatrixBi` and `univRationalTupleMatrix` and their
determinants `univRationalTupleBi` and `univRationalTuple` for arbitrary integer tuples
$\alpha \in \mathbb{Z}^n$ and $\beta \in \mathbb{Z}^m$.

Factoring permutations of `Fin (n + m)` into `YoungDiagram.boxShufflePerm` coset representatives
and `Fin n × Fin m` block permutations yields a direct Laplace expansion along the top $n$ rows
indexed by Young diagrams inside the $n \times m$ box, from which we establish:
1. Conjugate involution equivariance under $\omega \otimes \omega$ and $\omega$, together with
   tensor-swap symmetry of `univRationalBi` and `univRationalTupleBi` and commutativity of
   `univRational` and `univRationalTuple`.
2. The bi-alphabet and single-alphabet $h$-block Jacobi–Trudi identities for all $n \ge
   \ell(\lambda)$ and $m \ge \ell(\mu)$, and the dual $e$-block Jacobi–Trudi identities for all
   $n' \ge \lambda_0$ and $m' \ge \mu_0$.
3. Identical vanishing of `univRationalTupleBi` and `univRationalTuple` whenever $\alpha$ has last
   entry $-1$.
4. Contragredient Laurent specialization (`laurentBiSpecialization`) sending $X \mapsto
   (X_0, \dots, X_{d-1})$ and $Y \mapsto (X_0^{-1}, \dots, X_{d-1}^{-1})$: whenever
   $\ell(\lambda) + \ell(\mu) \le d$, `univRationalBi R lam mu` specializes to the extended Schur
   Laurent polynomial `schurLaurent d R (rationalStaircase d lam mu)` attached to the staircase
   $[\lambda, \mu]_i = \lambda_i - \mu_{d - 1 - i}$, together with sharpness when
   $d < \ell(\lambda) + \ell(\mu)$ and non-vanishing over every nontrivial commutative ring.

## Main declarations

- `TauCeti.SymmetricFunction.univRationalBi`, `TauCeti.SymmetricFunction.univRational`,
  `TauCeti.SymmetricFunction.univRational_eq_sum`,
  `TauCeti.SymmetricFunction.univRationalBi_bot_right`,
  `TauCeti.SymmetricFunction.univRationalBi_bot_left`,
  `TauCeti.SymmetricFunction.univRational_bot_right`,
  `TauCeti.SymmetricFunction.univRational_bot_left`,
  `TauCeti.SymmetricFunction.univRational_bot_bot`
- `TauCeti.SymmetricFunction.univRationalTupleMatrixBi`,
  `TauCeti.SymmetricFunction.univRationalTupleBi`,
  `TauCeti.SymmetricFunction.univRationalTupleMatrix`,
  `TauCeti.SymmetricFunction.univRationalTuple`,
  `TauCeti.SymmetricFunction.univRationalTuple_eq_det`,
  `TauCeti.SymmetricFunction.univRationalTuple_eq_det_fin`
- `TauCeti.SymmetricFunction.map_omega_univRationalBi`,
  `TauCeti.SymmetricFunction.omega_univRational`,
  `TauCeti.SymmetricFunction.map_comm_univRationalBi`,
  `TauCeti.SymmetricFunction.map_comm_univRationalTupleBi`,
  `TauCeti.SymmetricFunction.univRational_comm`,
  `TauCeti.SymmetricFunction.univRationalTuple_comm`
- `TauCeti.SymmetricFunction.univRationalBi_eq_univRationalTupleBi`,
  `TauCeti.SymmetricFunction.univRational_eq_univRationalTuple`,
  `TauCeti.SymmetricFunction.univRational_eq_det`,
  `TauCeti.SymmetricFunction.univRationalBi_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.univRational_eq_det_esymmZ`
- `TauCeti.SymmetricFunction.univRationalTupleBi_eq_zero_of_last_eq_neg_one`,
  `TauCeti.SymmetricFunction.univRationalTuple_eq_zero_of_last_eq_neg_one`
- `YoungDiagram.rationalStaircase`,
  `TauCeti.SymmetricFunction.laurentBiSpecialization`,
  `TauCeti.SymmetricFunction.laurentBiSpecialization_univRationalBi`
- `TauCeti.SymmetricFunction.univRationalBi_ne_zero`,
  `TauCeti.SymmetricFunction.univRational_ne_zero`,
  `TauCeti.SymmetricFunction.univRational_ones_one`,
  `TauCeti.SymmetricFunction.laurentBiSpecialization_univRationalBi_ones_one_ne_schurLaurent`
-/

public section

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset Matrix MvPolynomial TensorProduct
open scoped YoungDiagram
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Universal rational characters and tuple block Jacobi–Trudi matrices -/

section Definitions
variable (R : Type*) [CommRing R]

/-- **Bi-alphabet universal rational character**
$\mathrm{rs}_{\lambda, \mu}(X; Y) \in \Lambda_R \otimes_R \Lambda_R$, defined by the alternating
skew-Schur expansion
$\sum_{\nu \subseteq \lambda,\, \nu' \subseteq \mu} (-1)^{|\nu|}\, s_{\lambda / \nu} \otimes
s_{\mu / \nu'}$. -/
noncomputable def univRationalBi (lam mu : YoungDiagram) : BiSym R :=
  ∑ ν ∈ lam.subdiagrams.filter (fun ν ↦ ν.transpose ≤ mu),
    (-1 : R) ^ ν.card •
      ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ (mu.card - ν.transpose.card) (stableSkewSchur R ν.transpose mu))

/-- Definitional expansion of `univRationalBi`. -/
theorem univRationalBi_def (lam mu : YoungDiagram) :
    univRationalBi R lam mu =
      ∑ ν ∈ lam.subdiagrams.filter (fun ν ↦ ν.transpose ≤ mu),
        (-1 : R) ^ ν.card •
          ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) :
              SymmetricFunction R) ⊗ₜ[R]
            DirectSum.of _ (mu.card - ν.transpose.card) (stableSkewSchur R ν.transpose mu)) :=
  (rfl)

/-- **Single-alphabet universal rational character** $\mathrm{rs}_{\lambda, \mu} \in \Lambda_R$,
obtained from `univRationalBi R lam mu` by coalescing the two alphabets via `evalYEqX R`. -/
noncomputable def univRational (lam mu : YoungDiagram) : SymmetricFunction R :=
  evalYEqX R (univRationalBi R lam mu)

/-- Definitional expansion of `univRational`. -/
theorem univRational_def (lam mu : YoungDiagram) :
    univRational R lam mu = evalYEqX R (univRationalBi R lam mu) :=
  (rfl)

/-- **Bi-alphabet tuple block Jacobi–Trudi matrix** of size $(n + m) \times (n + m)$ (indexed by
`Fin n ⊕ Fin m`) over `BiSym R` attached to integer tuples $\alpha \in \mathbb{Z}^n$ and
$\beta \in \mathbb{Z}^m$. -/
noncomputable def univRationalTupleMatrixBi {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) (BiSym R) :=
  Matrix.fromBlocks
    (Matrix.of fun (i : Fin n) (j : Fin n) ↦ inlX R (hsymmZ R (α i - i + j)))
    (Matrix.of fun (i : Fin n) (j : Fin m) ↦ inlX R (hsymmZ R (α i - i - j - 1)))
    (Matrix.of fun (i : Fin m) (j : Fin n) ↦ inrY R (hsymmZ R (β i - i - j - 1)))
    (Matrix.of fun (i : Fin m) (j : Fin m) ↦ inrY R (hsymmZ R (β i - i + j)))

/-- Definitional expansion of `univRationalTupleMatrixBi`. -/
theorem univRationalTupleMatrixBi_def {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTupleMatrixBi R α β =
      Matrix.fromBlocks
        (Matrix.of fun (i : Fin n) (j : Fin n) ↦ inlX R (hsymmZ R (α i - i + j)))
        (Matrix.of fun (i : Fin n) (j : Fin m) ↦ inlX R (hsymmZ R (α i - i - j - 1)))
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦ inrY R (hsymmZ R (β i - i - j - 1)))
        (Matrix.of fun (i : Fin m) (j : Fin m) ↦ inrY R (hsymmZ R (β i - i + j))) :=
  (rfl)

/-- **Bi-alphabet tuple block Jacobi–Trudi determinant**
$\mathrm{rs}^{\mathrm{tup}}_{\alpha, \beta}(X; Y) \in \Lambda_R \otimes_R \Lambda_R$. -/
noncomputable def univRationalTupleBi {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) : BiSym R :=
  (univRationalTupleMatrixBi R α β).det

/-- Definitional expansion of `univRationalTupleBi`. -/
theorem univRationalTupleBi_def {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTupleBi R α β = (univRationalTupleMatrixBi R α β).det :=
  (rfl)

/-- **Single-alphabet tuple block Jacobi–Trudi matrix** of size $(n + m) \times (n + m)$ (indexed by
`Fin n ⊕ Fin m`) over `SymmetricFunction R` attached to $\alpha \in \mathbb{Z}^n$ and
$\beta \in \mathbb{Z}^m$. -/
noncomputable def univRationalTupleMatrix {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) (SymmetricFunction R) :=
  Matrix.fromBlocks
    (Matrix.of fun (i : Fin n) (j : Fin n) ↦ hsymmZ R (α i - i + j))
    (Matrix.of fun (i : Fin n) (j : Fin m) ↦ hsymmZ R (α i - i - j - 1))
    (Matrix.of fun (i : Fin m) (j : Fin n) ↦ hsymmZ R (β i - i - j - 1))
    (Matrix.of fun (i : Fin m) (j : Fin m) ↦ hsymmZ R (β i - i + j))

/-- Definitional expansion of `univRationalTupleMatrix`. -/
theorem univRationalTupleMatrix_def {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTupleMatrix R α β =
      Matrix.fromBlocks
        (Matrix.of fun (i : Fin n) (j : Fin n) ↦ hsymmZ R (α i - i + j))
        (Matrix.of fun (i : Fin n) (j : Fin m) ↦ hsymmZ R (α i - i - j - 1))
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦ hsymmZ R (β i - i - j - 1))
        (Matrix.of fun (i : Fin m) (j : Fin m) ↦ hsymmZ R (β i - i + j)) :=
  (rfl)

/-- **Single-alphabet tuple block Jacobi–Trudi element**
$\mathrm{rs}^{\mathrm{tup}}_{\alpha, \beta} \in \Lambda_R$, defined by specializing
`univRationalTupleBi R α β` along `evalYEqX R`. -/
noncomputable def univRationalTuple {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    SymmetricFunction R :=
  evalYEqX R (univRationalTupleBi R α β)

/-- Definitional expansion of `univRationalTuple`. -/
theorem univRationalTuple_def {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTuple R α β = evalYEqX R (univRationalTupleBi R α β) :=
  (rfl)

variable {R}

private lemma transpose_bot_eq : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext c; simp

private lemma card_bot_eq : (⊥ : YoungDiagram).card = 0 := by
  rw [YoungDiagram.card_eq_sum_range_rowLen ⊥ le_rfl]; simp

/-- Unfiltered `subdiagrams` expansion of `univRationalBi`: summands with $\nu' \not\subseteq \mu$
vanish automatically. -/
theorem univRationalBi_eq_sum_subdiagrams (lam mu : YoungDiagram) :
    univRationalBi R lam mu =
      ∑ ν ∈ lam.subdiagrams,
        (-1 : R) ^ ν.card •
          ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) :
              SymmetricFunction R) ⊗ₜ[R]
            DirectSum.of _ (mu.card - ν.transpose.card) (stableSkewSchur R ν.transpose mu)) := by
  rw [univRationalBi_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ν hν hnot ↦ ?_
  have hle : ¬ ν.transpose ≤ mu := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hν, h⟩)
  rw [of_stableSkewSchur_eq_zero_of_not_le hle, TensorProduct.tmul_zero, smul_zero]

/-- Explicit alternating skew-Schur product expansion of `univRational R lam mu` in $\Lambda_R$. -/
theorem univRational_eq_sum (lam mu : YoungDiagram) :
    univRational R lam mu =
      ∑ ν ∈ lam.subdiagrams.filter (fun ν ↦ ν.transpose ≤ mu),
        (-1 : R) ^ ν.card •
          ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) : SymmetricFunction R) *
            DirectSum.of _ (mu.card - ν.transpose.card) (stableSkewSchur R ν.transpose mu)) := by
  rw [univRational_def, univRationalBi_def, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, evalYEqX_tmul]

/-- When $\mu = \bot$, `univRationalBi R lam ⊥` reduces to $s_\lambda \otimes 1$. -/
@[simp, grind =]
theorem univRationalBi_bot_right (lam : YoungDiagram) :
    univRationalBi R lam ⊥ =
      inlX R (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  have hfilt : lam.subdiagrams.filter (fun ν ↦ ν.transpose ≤ (⊥ : YoungDiagram)) = {⊥} := by
    ext ν
    simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams, le_bot_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · have htr := congrArg YoungDiagram.transpose h
      rwa [ν.transpose_transpose, transpose_bot_eq] at htr
    · subst h; exact ⟨bot_le, transpose_bot_eq⟩
  rw [univRationalBi_def, hfilt, Finset.sum_singleton, transpose_bot_eq]
  simp [card_bot_eq, inlX_apply]

/-- When $\lambda = \bot$, `univRationalBi R ⊥ mu` reduces to $1 \otimes s_\mu$. -/
@[simp, grind =]
theorem univRationalBi_bot_left (mu : YoungDiagram) :
    univRationalBi R ⊥ mu =
      inrY R (DirectSum.of _ mu.card (stableSchur R (shapePartition mu))) := by
  have hfilt : (⊥ : YoungDiagram).subdiagrams.filter (fun ν ↦ ν.transpose ≤ mu) = {⊥} := by
    ext ν
    simp only [Finset.mem_filter, YoungDiagram.subdiagrams_bot, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, by rw [transpose_bot_eq]; exact bot_le⟩⟩
  rw [univRationalBi_def, hfilt, Finset.sum_singleton, transpose_bot_eq]
  simp [card_bot_eq, inrY_apply]

/-- On $(\bot, \bot)$, `univRationalBi R ⊥ ⊥ = 1`. -/
theorem univRationalBi_bot_bot : univRationalBi R ⊥ ⊥ = 1 := by
  have hschur : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (⊥ : YoungDiagram).card
      (stableSchur R (shapePartition ⊥)) = 1 := by
    simpa using (of_stableSkewSchur_bot (R := R) ⊥).symm.trans (of_stableSkewSchur_self ⊥)
  rw [univRationalBi_bot_right, hschur, map_one]

/-- When $\mu = \bot$, `univRational R lam ⊥` equals $s_\lambda$. -/
@[simp, grind =]
theorem univRational_bot_right (lam : YoungDiagram) :
    univRational R lam ⊥ = DirectSum.of _ lam.card (stableSchur R (shapePartition lam)) := by
  rw [univRational_def, univRationalBi_bot_right, evalYEqX_inlX]

/-- When $\lambda = \bot$, `univRational R ⊥ mu` equals $s_\mu$. -/
@[simp, grind =]
theorem univRational_bot_left (mu : YoungDiagram) :
    univRational R ⊥ mu = DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) := by
  rw [univRational_def, univRationalBi_bot_left, evalYEqX_inrY]

/-- On $(\bot, \bot)$, `univRational R ⊥ ⊥ = 1`. -/
theorem univRational_bot_bot : univRational R ⊥ ⊥ = 1 := by
  rw [univRational_def, univRationalBi_bot_bot, map_one]

/-- Top-left `(inl i, inl j)` block entry of `univRationalTupleMatrixBi`. -/
@[simp, grind =] theorem univRationalTupleMatrixBi_inl_inl {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i j : Fin n) :
    univRationalTupleMatrixBi R α β (Sum.inl i) (Sum.inl j) =
      inlX R (hsymmZ R (α i - i + j)) := (rfl)

/-- Top-right `(inl i, inr j)` block entry of `univRationalTupleMatrixBi`. -/
@[simp, grind =] theorem univRationalTupleMatrixBi_inl_inr {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i : Fin n) (j : Fin m) :
    univRationalTupleMatrixBi R α β (Sum.inl i) (Sum.inr j) =
      inlX R (hsymmZ R (α i - i - j - 1)) := (rfl)

/-- Bottom-left `(inr i, inl j)` block entry of `univRationalTupleMatrixBi`. -/
@[simp, grind =] theorem univRationalTupleMatrixBi_inr_inl {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i : Fin m) (j : Fin n) :
    univRationalTupleMatrixBi R α β (Sum.inr i) (Sum.inl j) =
      inrY R (hsymmZ R (β i - i - j - 1)) := (rfl)

/-- Bottom-right `(inr i, inr j)` block entry of `univRationalTupleMatrixBi`. -/
@[simp, grind =] theorem univRationalTupleMatrixBi_inr_inr {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i j : Fin m) :
    univRationalTupleMatrixBi R α β (Sum.inr i) (Sum.inr j) =
      inrY R (hsymmZ R (β i - i + j)) := (rfl)

/-- Top-left `(inl i, inl j)` block entry of `univRationalTupleMatrix`. -/
@[simp, grind =] theorem univRationalTupleMatrix_inl_inl {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i j : Fin n) :
    univRationalTupleMatrix R α β (Sum.inl i) (Sum.inl j) = hsymmZ R (α i - i + j) := (rfl)

/-- Top-right `(inl i, inr j)` block entry of `univRationalTupleMatrix`. -/
@[simp, grind =] theorem univRationalTupleMatrix_inl_inr {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i : Fin n) (j : Fin m) :
    univRationalTupleMatrix R α β (Sum.inl i) (Sum.inr j) = hsymmZ R (α i - i - j - 1) := (rfl)

/-- Bottom-left `(inr i, inl j)` block entry of `univRationalTupleMatrix`. -/
@[simp, grind =] theorem univRationalTupleMatrix_inr_inl {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i : Fin m) (j : Fin n) :
    univRationalTupleMatrix R α β (Sum.inr i) (Sum.inl j) = hsymmZ R (β i - i - j - 1) := (rfl)

/-- Bottom-right `(inr i, inr j)` block entry of `univRationalTupleMatrix`. -/
@[simp, grind =] theorem univRationalTupleMatrix_inr_inr {n m : ℕ} (α : Fin n → ℤ)
    (β : Fin m → ℤ) (i j : Fin m) :
    univRationalTupleMatrix R α β (Sum.inr i) (Sum.inr j) = hsymmZ R (β i - i + j) := (rfl)

/-- Flattened `Fin (n + m)` determinant presentation of `univRationalTupleBi`. -/
theorem univRationalTupleBi_eq_det_fin {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTupleBi R α β =
      ((univRationalTupleMatrixBi R α β).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det :=
  (Matrix.det_submatrix_equiv_self finSumFinEquiv.symm _).symm

/-- Entrywise specialization of `univRationalTupleMatrixBi` under `evalYEqX` yields
`univRationalTupleMatrix`. -/
@[simp, grind =]
theorem map_evalYEqX_univRationalTupleMatrixBi {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    (univRationalTupleMatrixBi R α β).map (evalYEqX R) =
      univRationalTupleMatrix R α β := by
  ext (i | i) (j | j) <;> simp

/-- `univRationalTuple R α β` is the determinant of the single-alphabet block matrix
`univRationalTupleMatrix R α β`. -/
theorem univRationalTuple_eq_det {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTuple R α β = (univRationalTupleMatrix R α β).det := by
  rw [univRationalTuple_def, univRationalTupleBi_def, AlgHom.map_det, AlgHom.mapMatrix_apply,
    map_evalYEqX_univRationalTupleMatrixBi]

/-- Flattened `Fin (n + m)` determinant presentation of `univRationalTuple`. -/
theorem univRationalTuple_eq_det_fin {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTuple R α β =
      ((univRationalTupleMatrix R α β).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det := by
  rw [univRationalTuple_eq_det]
  exact (Matrix.det_submatrix_equiv_self finSumFinEquiv.symm _).symm

end Definitions

/-! ### 2. Conjugate involution $\omega \otimes \omega$, tensor-factor swap, and vanishing row -/

section InvolutionAndSymmetry
variable {R : Type*} [CommRing R]

private lemma omega_evalYEqX (z : BiSym R) :
    omega R (evalYEqX R z) =
      evalYEqX R (Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom z) := by
  have heq : (omega R).toAlgHom.comp (evalYEqX R) =
      (evalYEqX R).comp (Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom) :=
    Algebra.TensorProduct.ext' fun x y ↦ by simp [evalYEqX_tmul]
  exact DFunLike.congr_fun heq z

private lemma evalYEqX_comm (z : BiSym R) :
    evalYEqX R (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R) z) =
      evalYEqX R z := by
  have heq : (evalYEqX R).comp
      (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)).toAlgHom =
      evalYEqX R :=
    Algebra.TensorProduct.ext' fun x y ↦ by simp [evalYEqX_tmul, mul_comm]
  exact DFunLike.congr_fun heq z

/-- **Bi-alphabet conjugate involution**: applying $\omega \otimes \omega$ to
`univRationalBi R lam mu` conjugates both Young diagrams $(\lambda, \mu) \mapsto
(\lambda', \mu')$. -/
theorem map_omega_univRationalBi (lam mu : YoungDiagram) :
    Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom (univRationalBi R lam mu) =
      univRationalBi R lam.transpose mu.transpose := by
  rw [univRationalBi_def, univRationalBi_def, map_sum]
  refine Finset.sum_nbij' YoungDiagram.transpose YoungDiagram.transpose
    (fun ν hν ↦ ?_) (fun κ hκ ↦ ?_)
    (fun ν _ ↦ ν.transpose_transpose) (fun κ _ ↦ κ.transpose_transpose)
    (fun ν _ ↦ ?_)
  · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hν ⊢
    exact ⟨YoungDiagram.transpose_mono hν.1, by simpa using YoungDiagram.transpose_mono hν.2⟩
  · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hκ ⊢
    exact ⟨by simpa using YoungDiagram.transpose_mono hκ.1,
      YoungDiagram.transpose_le_iff.mp (by simpa using hκ.2)⟩
  · rw [map_smul, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      omega_of_stableSkewSchur, omega_of_stableSkewSchur]
    congr 2; exact ν.card_transpose.symm

/-- **Single-alphabet conjugate involution**: $\omega(\mathrm{rs}_{\lambda, \mu}) =
\mathrm{rs}_{\lambda', \mu'}$. -/
@[simp, grind =]
theorem omega_univRational (lam mu : YoungDiagram) :
    omega R (univRational R lam mu) = univRational R lam.transpose mu.transpose := by
  rw [univRational_def, omega_evalYEqX, map_omega_univRationalBi, ← univRational_def]

/-- **Alphabet-swap symmetry of `univRationalBi`**: exchanging the two tensor factors of
`BiSym R` swaps $(\lambda, \mu) \mapsto (\mu, \lambda)$. -/
theorem map_comm_univRationalBi (lam mu : YoungDiagram) :
    Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)
        (univRationalBi R lam mu) =
      univRationalBi R mu lam := by
  rw [univRationalBi_def, univRationalBi_def, map_sum]
  refine Finset.sum_nbij' YoungDiagram.transpose YoungDiagram.transpose
    (fun ν hν ↦ ?_) (fun κ hκ ↦ ?_)
    (fun ν _ ↦ ν.transpose_transpose) (fun κ _ ↦ κ.transpose_transpose)
    (fun ν _ ↦ ?_)
  · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hν ⊢
    exact ⟨hν.2, by simpa using hν.1⟩
  · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hκ ⊢
    exact ⟨by simpa using hκ.2, by rw [κ.transpose_transpose]; exact hκ.1⟩
  · rw [map_smul, Algebra.TensorProduct.comm_tmul, ν.transpose_transpose]
    congr 2; exact ν.card_transpose.symm

/-- **Alphabet-swap symmetry of `univRationalTupleBi`**: exchanging the two tensor factors of
`BiSym R` swaps $(\alpha, \beta) \mapsto (\beta, \alpha)$. -/
theorem map_comm_univRationalTupleBi {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)
        (univRationalTupleBi R α β) =
      univRationalTupleBi R β α := by
  let sw := (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)).toAlgHom
  change sw (univRationalTupleBi R α β) = univRationalTupleBi R β α
  rw [univRationalTupleBi_def, univRationalTupleBi_def, AlgHom.map_det,
    ← Matrix.det_submatrix_equiv_self (Equiv.sumComm (Fin m) (Fin n))
      (sw.mapMatrix (univRationalTupleMatrixBi R α β))]
  congr 1
  ext (i | i) (j | j) <;> simp [sw, inlX_apply, inrY_apply]

/-- **Symmetry of `univRational`**: $\mathrm{rs}_{\lambda, \mu} = \mathrm{rs}_{\mu, \lambda}$ in
$\Lambda_R$. -/
theorem univRational_comm (lam mu : YoungDiagram) :
    univRational R lam mu = univRational R mu lam := by
  rw [univRational_def, ← evalYEqX_comm, map_comm_univRationalBi, ← univRational_def]

/-- **Symmetry of `univRationalTuple`**:
$\mathrm{rs}^{\mathrm{tup}}_{\alpha, \beta} = \mathrm{rs}^{\mathrm{tup}}_{\beta, \alpha}$ in
$\Lambda_R$. -/
theorem univRationalTuple_comm {n m : ℕ} (α : Fin n → ℤ) (β : Fin m → ℤ) :
    univRationalTuple R α β = univRationalTuple R β α := by
  rw [univRationalTuple_def, ← evalYEqX_comm, map_comm_univRationalTupleBi,
    ← univRationalTuple_def]

/-- **Vanishing when the last entry of $\alpha$ is $-1$ (bi-alphabet)**: for
$\alpha : \mathrm{Fin}\;(n + 1) \to \mathbb{Z}$ with $\alpha_{n} = -1$ and any
$\beta : \mathrm{Fin}\;m \to \mathbb{Z}$, row $\mathrm{inl}(n)$ of
`univRationalTupleMatrixBi R α β` is identically zero, hence
`univRationalTupleBi R α β = 0`. -/
theorem univRationalTupleBi_eq_zero_of_last_eq_neg_one {n m : ℕ} {α : Fin (n + 1) → ℤ}
    (hα : α (Fin.last n) = -1) (β : Fin m → ℤ) :
    univRationalTupleBi R α β = 0 := by
  rw [univRationalTupleBi_def]
  refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inl (Fin.last n)) fun col ↦ ?_
  rcases col with j | j
  · simp only [univRationalTupleMatrixBi_inl_inl, hα, Fin.val_last]
    have hj := j.isLt
    rw [hsymmZ_of_neg (by omega), map_zero]
  · simp only [univRationalTupleMatrixBi_inl_inr, hα, Fin.val_last]
    rw [hsymmZ_of_neg (by omega), map_zero]

/-- **Vanishing when the last entry of $\alpha$ is $-1$ (single-alphabet)**: for
$\alpha : \mathrm{Fin}\;(n + 1) \to \mathbb{Z}$ with $\alpha_{n} = -1$ and any
$\beta : \mathrm{Fin}\;m \to \mathbb{Z}$, `univRationalTuple R α β = 0`. -/
theorem univRationalTuple_eq_zero_of_last_eq_neg_one {n m : ℕ} {α : Fin (n + 1) → ℤ}
    (hα : α (Fin.last n) = -1) (β : Fin m → ℤ) :
    univRationalTuple R α β = 0 := by
  rw [univRationalTuple_def, univRationalTupleBi_eq_zero_of_last_eq_neg_one hα β, map_zero]

end InvolutionAndSymmetry

/-! ### 3. Laplace expansion along `boxShufflePerm` and block Jacobi–Trudi identities -/

section BlockJacobiTrudi
variable {R : Type*} [CommRing R]

private lemma units_neg_one_pow_smul {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) (x : M) :
    ((-1 : ℤˣ) ^ k) • x = (-1 : R) ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_comm _ (-1 : ℤˣ), mul_comm _ (-1 : R), mul_smul, mul_smul, ih,
      Units.neg_smul, one_smul, neg_one_smul]

private lemma cancel_sign_smul {M : Type*} [AddCommGroup M] [Module R M] (c k : ℕ) (x : M) :
    (-1 : ℤˣ) ^ c • ((-1 : ℤˣ) ^ k • ((-1 : ℤˣ) ^ c • x)) = (-1 : R) ^ k • x := by
  rw [smul_comm ((-1 : ℤˣ) ^ c), smul_smul ((-1 : ℤˣ) ^ c), Int.units_mul_self, one_smul,
    units_neg_one_pow_smul (R := R)]

private lemma strictMono_add_sub_le {n : ℕ} {g : Fin n → ℕ} (hg : StrictMono g) {i j : Fin n}
    (hij : i ≤ j) : g i + ((j : ℕ) - (i : ℕ)) ≤ g j := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hstep : g ⟨k, by omega⟩ < g ⟨k + 1, hj⟩ := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have ih' : g i + (k - (i : ℕ)) ≤ g ⟨k, by omega⟩ := ih (by omega)
    dsimp only
    omega

private lemma strictMono_val_le {n m : ℕ} (g : Fin n ↪o Fin (n + m)) (q : Fin n) :
    (q : ℕ) ≤ (g q : ℕ) := by
  have h0 : (⟨0, (Nat.zero_le (q : ℕ)).trans_lt q.isLt⟩ : Fin n) ≤ q :=
    Fin.mk_le_mk.mpr (Nat.zero_le (q : ℕ))
  have hle := strictMono_add_sub_le (fun _ _ h ↦ Fin.lt_def.mp (g.strictMono h)) h0
  dsimp only at hle
  omega

private lemma antitone_subsetRowLen {n m : ℕ} (s : {s : Finset (Fin (n + m)) // s.card = n}) :
    Antitone fun p : Fin n ↦
      ((s.1.orderEmbOfFin s.2 (Fin.revPerm p) : Fin (n + m)) : ℕ) - (Fin.revPerm p : ℕ) := by
  intro p₁ p₂ hp
  set g := s.1.orderEmbOfFin s.2
  have hrev : Fin.revPerm p₂ ≤ Fin.revPerm p₁ := by
    simp only [Fin.revPerm_apply, Fin.le_def, Fin.val_rev]
    have := Fin.le_def.mp hp; omega
  have hgap := strictMono_add_sub_le (fun _ _ h ↦ Fin.lt_def.mp (g.strictMono h)) hrev
  have hval := strictMono_val_le g (Fin.revPerm p₂)
  dsimp only
  omega

private noncomputable def diagramOfSubset {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun p : Fin n ↦
      ((s.1.orderEmbOfFin s.2 (Fin.revPerm p) : Fin (n + m)) : ℕ) - (Fin.revPerm p : ℕ))
    (antitone_subsetRowLen s)

private lemma colLen_diagramOfSubset_le {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) :
    (diagramOfSubset s).colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private lemma rowLen_diagramOfSubset_le {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) :
    (diagramOfSubset s).rowLen 0 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (colLen_diagramOfSubset_le s)]; exact Nat.zero_le _
  · let p₀ : Fin n := ⟨0, hn⟩
    have hr : (diagramOfSubset s).rowLen 0 = (diagramOfSubset s).rowLen p₀ := rfl
    rw [hr, diagramOfSubset, YoungDiagram.rowLen_ofRowLensFin]
    have hlt := (s.1.orderEmbOfFin s.2 (Fin.revPerm p₀)).isLt
    simp only [Fin.revPerm_apply, Fin.val_rev, p₀, zero_add] at hlt ⊢
    omega

private lemma boxShufflePerm_diagramOfSubset_castAdd {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) (q : Fin n) :
    (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
        (rowLen_diagramOfSubset_le s) (Fin.castAdd m q) =
      s.1.orderEmbOfFin s.2 q := by
  apply Fin.ext
  have hq := q.isLt
  have hidx : (⟨n - ((q : ℕ) + 1), by omega⟩ : Fin n) = Fin.revPerm q :=
    Fin.ext (Fin.val_rev q).symm
  rw [YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd, YoungDiagram.boxShuffle_def,
    ite_eq_left hq]
  have hrow : (diagramOfSubset s).rowLen (n - ((q : ℕ) + 1)) =
      (diagramOfSubset s).rowLen (Fin.revPerm q) := by
    rw [← hidx]
  rw [hrow, diagramOfSubset, YoungDiagram.rowLen_ofRowLensFin, Fin.revPerm_apply,
    Fin.revPerm_apply, Fin.rev_rev]
  have hle := strictMono_val_le (s.1.orderEmbOfFin s.2) q
  omega

private lemma strictMono_boxShufflePerm_castAdd {n m : ℕ} {ν : YoungDiagram}
    (hn : ν.colLen 0 ≤ n) (hm : ν.rowLen 0 ≤ m) :
    StrictMono fun q : Fin n ↦ ν.boxShufflePerm hn hm (Fin.castAdd m q) := by
  intro q₁ q₂ hlt
  rw [Fin.lt_def, YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShufflePerm_apply_val,
    Fin.val_castAdd, Fin.val_castAdd, YoungDiagram.boxShuffle_def, YoungDiagram.boxShuffle_def,
    ite_eq_left q₁.isLt, ite_eq_left q₂.isLt]
  have hanti := ν.rowLen_anti (n - ((q₂ : ℕ) + 1)) (n - ((q₁ : ℕ) + 1)) (by omega)
  have hlt_val : (q₁ : ℕ) < (q₂ : ℕ) := hlt
  omega

private noncomputable def subsetOfDiagram (n m : ℕ) (ν : YoungDiagram) :
    {s : Finset (Fin (n + m)) // s.card = n} :=
  if h : ν.colLen 0 ≤ n ∧ ν.rowLen 0 ≤ m then
    ⟨Finset.univ.image fun q : Fin n ↦ ν.boxShufflePerm h.1 h.2 (Fin.castAdd m q),
      by
        rw [Finset.card_image_of_injective _ (strictMono_boxShufflePerm_castAdd h.1 h.2).injective,
          Finset.card_univ, Fintype.card_fin]⟩
  else
    ⟨Finset.univ.image (Fin.castAdd m),
      by rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), Finset.card_univ,
          Fintype.card_fin]⟩

private lemma diagramOfSubset_subsetOfDiagram {n m : ℕ} {ν : YoungDiagram}
    (hn : ν.colLen 0 ≤ n) (hm : ν.rowLen 0 ≤ m) :
    diagramOfSubset (subsetOfDiagram n m ν) = ν := by
  have hcond : ν.colLen 0 ≤ n ∧ ν.rowLen 0 ≤ m := ⟨hn, hm⟩
  have hval : (subsetOfDiagram n m ν).1 =
      Finset.univ.image fun q : Fin n ↦ ν.boxShufflePerm hn hm (Fin.castAdd m q) := by
    simp only [subsetOfDiagram, dite_eq_left hcond]
  have huniq := Finset.orderEmbOfFin_unique (subsetOfDiagram n m ν).2
    (fun q : Fin n ↦ by rw [hval]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q))
    (strictMono_boxShufflePerm_castAdd hn hm)
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < n
  · let p : Fin n := ⟨i, hi⟩
    have hp : i = (p : ℕ) := rfl
    rw [hp, diagramOfSubset, YoungDiagram.rowLen_ofRowLensFin,
      ← congrFun huniq (Fin.revPerm p), YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd,
      YoungDiagram.boxShuffle_def, ite_eq_left (Fin.revPerm p).isLt]
    have hrev : n - ((Fin.revPerm p : ℕ) + 1) = (p : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hrev, Nat.add_sub_cancel]
  · rw [diagramOfSubset, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hn.trans (Nat.not_lt.mp hi))]

private lemma subsetOfDiagram_diagramOfSubset {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) :
    subsetOfDiagram n m (diagramOfSubset s) = s := by
  have hcond : (diagramOfSubset s).colLen 0 ≤ n ∧ (diagramOfSubset s).rowLen 0 ≤ m :=
    ⟨colLen_diagramOfSubset_le s, rowLen_diagramOfSubset_le s⟩
  have hval : (subsetOfDiagram n m (diagramOfSubset s)).1 =
      Finset.univ.image fun q : Fin n ↦
        (diagramOfSubset s).boxShufflePerm hcond.1 hcond.2 (Fin.castAdd m q) := by
    simp only [subsetOfDiagram, dite_eq_left hcond]
  ext x
  rw [hval]
  simp only [Finset.mem_image, Finset.mem_univ, true_and,
    boxShufflePerm_diagramOfSubset_castAdd]
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]

private noncomputable def boxShuffleSplitMap (n m : ℕ)
    (x : ({s : Finset (Fin (n + m)) // s.card = n} × Equiv.Perm (Fin n)) × Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) :=
  (diagramOfSubset x.1.1).boxShufflePerm (colLen_diagramOfSubset_le x.1.1)
    (rowLen_diagramOfSubset_le x.1.1) *
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.1.2 x.2)

private lemma boxShuffleSplitMap_castAdd {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) (τ₁ : Equiv.Perm (Fin n))
    (τ₂ : Equiv.Perm (Fin m)) (q : Fin n) :
    boxShuffleSplitMap n m ((s, τ₁), τ₂) (Fin.castAdd m q) =
      (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
        (rowLen_diagramOfSubset_le s) (Fin.castAdd m (τ₁ q)) := by
  have hsymm : finSumFinEquiv.symm (Fin.castAdd m q) = Sum.inl q :=
    finSumFinEquiv.injective (by simp)
  simp [boxShuffleSplitMap, Equiv.Perm.mul_apply, Equiv.permCongr_apply, hsymm]

private lemma boxShuffleSplitMap_natAdd {n m : ℕ}
    (s : {s : Finset (Fin (n + m)) // s.card = n}) (τ₁ : Equiv.Perm (Fin n))
    (τ₂ : Equiv.Perm (Fin m)) (j : Fin m) :
    boxShuffleSplitMap n m ((s, τ₁), τ₂) (Fin.natAdd n j) =
      (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
        (rowLen_diagramOfSubset_le s) (Fin.natAdd n (τ₂ j)) := by
  have hsymm : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j :=
    finSumFinEquiv.injective (by simp)
  simp [boxShuffleSplitMap, Equiv.Perm.mul_apply, Equiv.permCongr_apply, hsymm]

private lemma boxShuffleSplitMap_bijective (n m : ℕ) :
    Function.Bijective (boxShuffleSplitMap n m) := by
  have hinj : Function.Injective (boxShuffleSplitMap n m) := by
    rintro ⟨⟨s₁, τ₁⟩, ρ₁⟩ ⟨⟨s₂, τ₂⟩, ρ₂⟩ h
    have hs : s₁ = s₂ := by
      ext y
      have hmem : ∀ (s : {s : Finset (Fin (n + m)) // s.card = n}) (τ : Equiv.Perm (Fin n))
          (ρ : Equiv.Perm (Fin m)),
          y ∈ s.1 ↔ ∃ q : Fin n, boxShuffleSplitMap n m ((s, τ), ρ) (Fin.castAdd m q) = y := by
        intro s τ ρ
        simp_rw [boxShuffleSplitMap_castAdd, boxShufflePerm_diagramOfSubset_castAdd]
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
        simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨p, hp⟩ ↦ ⟨τ.symm p, by simpa using hp⟩, fun ⟨q, hq⟩ ↦ ⟨τ q, hq⟩⟩
      rw [hmem s₁ τ₁ ρ₁, h, ← hmem s₂ τ₂ ρ₂]
    subst hs
    have hmul : Equiv.Perm.sumCongr τ₁ ρ₁ = Equiv.Perm.sumCongr τ₂ ρ₂ :=
      finSumFinEquiv.permCongr.injective (mul_left_cancel h)
    refine Prod.ext (Prod.ext rfl (Equiv.ext fun q ↦ ?_)) (Equiv.ext fun j ↦ ?_)
    · have hq := congrFun (congrArg DFunLike.coe hmul) (Sum.inl q)
      simpa only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] using hq
    · have hj := congrFun (congrArg DFunLike.coe hmul) (Sum.inr j)
      simpa only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] using hj
  refine (Fintype.bijective_iff_injective_and_card (boxShuffleSplitMap n m)).mpr ⟨hinj, ?_⟩
  have hcard_sub : Fintype.card {s : Finset (Fin (n + m)) // s.card = n} = (n + m).choose n := by
    have heq : Fintype.card {s : Finset (Fin (n + m)) // s.card = n} =
        Fintype.card (Finset.powersetCard n (Finset.univ : Finset (Fin (n + m)))) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ Finset.mem_powersetCard_univ.symm)
    rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_prod, hcard_sub, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
  rwa [Nat.add_sub_cancel_left] at hch

private lemma det_eq_sum_perm_col {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (M : Matrix ι ι S) :
    M.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, M i (σ i) := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv, ← Equiv.prod_comp σ]
  simp

private lemma det_eq_sum_boxShuffle {S : Type*} [CommRing S] (n m : ℕ)
    (A : Matrix (Fin (n + m)) (Fin (n + m)) S) :
    A.det =
      ∑ s : {s : Finset (Fin (n + m)) // s.card = n},
        (-1 : ℤˣ) ^ (diagramOfSubset s).card •
          ((A.submatrix (Fin.castAdd m)
              (fun q ↦ (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
                (rowLen_diagramOfSubset_le s) (Fin.castAdd m q))).det *
            (A.submatrix (Fin.natAdd n)
              (fun j ↦ (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
                (rowLen_diagramOfSubset_le s) (Fin.natAdd n j))).det) := by
  let e := Equiv.ofBijective (boxShuffleSplitMap n m) (boxShuffleSplitMap_bijective n m)
  rw [det_eq_sum_perm_col A, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let B := (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
    (rowLen_diagramOfSubset_le s)
  rw [det_eq_sum_perm_col (A.submatrix (Fin.castAdd m) _),
    det_eq_sum_perm_col (A.submatrix (Fin.natAdd n) _),
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  have hsign : Equiv.Perm.sign (e ((s, τ₁), τ₂)) =
      (-1 : ℤˣ) ^ (diagramOfSubset s).card * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂) := by
    change Equiv.Perm.sign (B * finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)) = _
    rw [map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      YoungDiagram.sign_boxShufflePerm]
  have hprod : (∏ r : Fin (n + m), A r (e ((s, τ₁), τ₂) r)) =
      (∏ i : Fin n, (A.submatrix (Fin.castAdd m) (fun q ↦ B (Fin.castAdd m q))) i (τ₁ i)) *
        (∏ j : Fin m, (A.submatrix (Fin.natAdd n) (fun k ↦ B (Fin.natAdd n k))) j (τ₂ j)) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [finSumFinEquiv_apply_left, Matrix.submatrix_apply, e, Equiv.ofBijective_apply,
        boxShuffleSplitMap_castAdd, B]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [finSumFinEquiv_apply_right, Matrix.submatrix_apply, e, Equiv.ofBijective_apply,
        boxShuffleSplitMap_natAdd, B]
  rw [hsign, hprod, mul_smul, smul_mul_smul_comm]

variable (R) in
private noncomputable def colReversedBlockMatrix (lam mu : YoungDiagram) (n m : ℕ) :
    Matrix (Fin (n + m)) (Fin (n + m)) (BiSym R) :=
  Matrix.of fun r k ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => inlX R (hsymmZ R ((lam.rowLen i : ℤ) + n - 1 - i - k))
    | Sum.inr i => inrY R (hsymmZ R ((mu.rowLen i : ℤ) - i - n + k))

private lemma det_univRationalTupleMatrixBi_eq_colReversed (lam mu : YoungDiagram) (n m : ℕ) :
    univRationalTupleBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
        (fun i : Fin m ↦ (mu.rowLen i : ℤ)) =
      (-1 : ℤˣ) ^ n.choose 2 • (colReversedBlockMatrix R lam mu n m).det := by
  let M₀ := univRationalTupleMatrixBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
    (fun i : Fin m ↦ (mu.rowLen i : ℤ))
  let M₁ := M₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let π : Equiv.Perm (Fin (n + m)) :=
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr Fin.revPerm 1)
  have hπ_sign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ n.choose 2 := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_revPerm,
      Equiv.Perm.sign_one, mul_one]
  have hsub : M₁.submatrix id π = colReversedBlockMatrix R lam mu n m := by
    ext r k
    simp only [M₁, M₀, Matrix.submatrix_apply, id_eq, colReversedBlockMatrix, Matrix.of_apply]
    have hπk : finSumFinEquiv.symm (π k) =
        Equiv.Perm.sumCongr Fin.revPerm 1 (finSumFinEquiv.symm k) := by
      simp [π, Equiv.permCongr_apply]
    rw [hπk]
    obtain ⟨r', hr'⟩ := finSumFinEquiv.surjective r
    subst hr'
    obtain ⟨k', hk'⟩ := finSumFinEquiv.surjective k
    subst hk'
    simp only [Equiv.symm_apply_apply]
    rcases r' with i | i <;> rcases k' with q | j
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, univRationalTupleMatrixBi_inl_inl,
        finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.revPerm_apply, Fin.val_rev]
      have hq := q.isLt
      congr 2; omega
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
        univRationalTupleMatrixBi_inl_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      congr 2; omega
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, univRationalTupleMatrixBi_inr_inl,
        finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.revPerm_apply, Fin.val_rev]
      have hq := q.isLt
      congr 2; omega
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
        univRationalTupleMatrixBi_inr_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      congr 2; omega
  have hdet₁ : M₁.det = univRationalTupleBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
      (fun i : Fin m ↦ (mu.rowLen i : ℤ)) :=
    Matrix.det_submatrix_equiv_self finSumFinEquiv.symm M₀
  have hdet₂ : (colReversedBlockMatrix R lam mu n m).det = (-1 : ℤˣ) ^ n.choose 2 • M₁.det := by
    rw [← hsub, Matrix.det_permute', hπ_sign, Units.smul_def, zsmul_eq_mul]
  rw [hdet₂, ← hdet₁, smul_smul, Int.units_mul_self, one_smul]

/-- **Bi-alphabet block Jacobi–Trudi identity**: for any Young diagrams $\lambda, \mu$ and bounds
$n \ge \ell(\lambda)$, $m \ge \ell(\mu)$, `univRationalBi R lam mu` equals the $(n + m) \times
(n + m)$ block determinant `univRationalTupleBi` at the row-length tuples of $\lambda$ and
$\mu$. -/
theorem univRationalBi_eq_univRationalTupleBi (lam mu : YoungDiagram) {n m : ℕ}
    (hn : lam.colLen 0 ≤ n) (hm : mu.colLen 0 ≤ m) :
    univRationalBi R lam mu =
      univRationalTupleBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
        (fun i : Fin m ↦ (mu.rowLen i : ℤ)) := by
  symm
  rw [det_univRationalTupleMatrixBi_eq_colReversed, det_eq_sum_boxShuffle, Finset.smul_sum]
  let A := colReversedBlockMatrix R lam mu n m
  have hterm : ∀ s : {s : Finset (Fin (n + m)) // s.card = n},
      (-1 : ℤˣ) ^ n.choose 2 •
        ((-1 : ℤˣ) ^ (diagramOfSubset s).card •
          ((A.submatrix (Fin.castAdd m)
              (fun q ↦ (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
                (rowLen_diagramOfSubset_le s) (Fin.castAdd m q))).det *
            (A.submatrix (Fin.natAdd n)
              (fun j ↦ (diagramOfSubset s).boxShufflePerm (colLen_diagramOfSubset_le s)
                (rowLen_diagramOfSubset_le s) (Fin.natAdd n j))).det)) =
      (-1 : R) ^ (diagramOfSubset s).card •
        ((DirectSum.of _ (lam.card - (diagramOfSubset s).card)
            (stableSkewSchur R (diagramOfSubset s) lam) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ (mu.card - (diagramOfSubset s).transpose.card)
            (stableSkewSchur R (diagramOfSubset s).transpose mu)) := by
    intro s
    let ν := diagramOfSubset s
    have hνn : ν.colLen 0 ≤ n := colLen_diagramOfSubset_le s
    have hνm : ν.rowLen 0 ≤ m := rowLen_diagramOfSubset_le s
    let T_minor := A.submatrix (Fin.castAdd m)
      (fun q ↦ ν.boxShufflePerm hνn hνm (Fin.castAdd m q))
    have htop_rev : (T_minor.submatrix id Fin.revPerm).det =
        inlX R (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam)) := by
      rw [of_stableSkewSchur_eq_det_hsymmZ ν lam hνn hn, AlgHom.map_det]
      congr 1; ext i p
      simp only [T_minor, Matrix.submatrix_apply, id_eq, A, colReversedBlockMatrix,
        Matrix.of_apply,
        show finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i from
          finSumFinEquiv.injective (by simp),
        YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd, YoungDiagram.boxShuffle_def,
        ite_eq_left (Fin.revPerm p).isLt, AlgHom.mapMatrix_apply, Matrix.map_apply]
      have hp_rev : n - ((Fin.revPerm p : ℕ) + 1) = (p : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      have hp_val : (Fin.revPerm p : ℕ) = n - ((p : ℕ) + 1) := Fin.val_rev p
      have hpLt := p.isLt
      rw [hp_rev, hp_val]
      congr 2; omega
    have htop : T_minor.det =
        (-1 : ℤˣ) ^ n.choose 2 •
          inlX R (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam)) := by
      have hperm : (T_minor.submatrix id Fin.revPerm).det =
          (-1 : ℤˣ) ^ n.choose 2 • T_minor.det := by
        rw [Matrix.det_permute', Fin.sign_revPerm, Units.smul_def, zsmul_eq_mul]
      rw [← htop_rev, hperm, smul_smul, Int.units_mul_self, one_smul]
    have hbot : (A.submatrix (Fin.natAdd n)
        (fun j ↦ ν.boxShufflePerm hνn hνm (Fin.natAdd n j))).det =
        inrY R (DirectSum.of _ (mu.card - ν.transpose.card)
          (stableSkewSchur R ν.transpose mu)) := by
      rw [of_stableSkewSchur_eq_det_hsymmZ ν.transpose mu (by simpa using hνm) hm, AlgHom.map_det]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, A, colReversedBlockMatrix, Matrix.of_apply,
        show finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i from
          finSumFinEquiv.injective (by simp),
        YoungDiagram.boxShufflePerm_apply_val, Fin.val_natAdd, YoungDiagram.boxShuffle_def,
        ite_eq_right (by omega : ¬ n + (j : ℕ) < n), Nat.add_sub_cancel_left,
        AlgHom.mapMatrix_apply, Matrix.map_apply, YoungDiagram.rowLen_transpose]
      have hcol_le : ν.colLen j ≤ n := (ν.colLen_anti 0 j (Nat.zero_le _)).trans hνn
      congr 2; omega
    rw [show (A.submatrix (Fin.castAdd m) _) = T_minor from rfl, htop, hbot, smul_mul_assoc,
      inlX_mul_inrY, cancel_sign_smul (R := R)]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter
      fun s : {s : Finset (Fin (n + m)) // s.card = n} ↦
        diagramOfSubset s ≤ lam ∧ (diagramOfSubset s).transpose ≤ mu)
    (Finset.filter_subset _ _) ?_]
  · rw [univRationalBi_def]
    refine Finset.sum_nbij' diagramOfSubset (subsetOfDiagram n m)
      (fun s hs ↦ ?_) (fun ν hν ↦ ?_)
      (fun s _ ↦ subsetOfDiagram_diagramOfSubset s)
      (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.mem_subdiagrams]
        at hs ⊢
      exact hs
    · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams, Finset.mem_univ, true_and]
        at hν ⊢
      have hνn : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν.1 0).trans hn
      have hνm : ν.rowLen 0 ≤ m := by
        rw [← ν.colLen_transpose]; exact (YoungDiagram.colLen_le_of_le hν.2 0).trans hm
      rw [diagramOfSubset_subsetOfDiagram hνn hνm]; exact hν
    · simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hν
      exact diagramOfSubset_subsetOfDiagram ((YoungDiagram.colLen_le_of_le hν.1 0).trans hn)
        (by rw [← ν.colLen_transpose]; exact (YoungDiagram.colLen_le_of_le hν.2 0).trans hm)
  · intro s _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    by_cases h1 : diagramOfSubset s ≤ lam
    · have h2 : ¬ (diagramOfSubset s).transpose ≤ mu := fun h2 ↦ hnot ⟨h1, h2⟩
      rw [of_stableSkewSchur_eq_zero_of_not_le h2, TensorProduct.tmul_zero, smul_zero]
    · rw [of_stableSkewSchur_eq_zero_of_not_le h1, TensorProduct.zero_tmul, smul_zero]

/-- **Single-alphabet block Jacobi–Trudi identity (tuple form)**: for $n \ge \ell(\lambda)$ and
$m \ge \ell(\mu)$, `univRational R lam mu` equals `univRationalTuple` at the row-length tuples of
$\lambda$ and $\mu$. -/
theorem univRational_eq_univRationalTuple (lam mu : YoungDiagram) {n m : ℕ}
    (hn : lam.colLen 0 ≤ n) (hm : mu.colLen 0 ≤ m) :
    univRational R lam mu =
      univRationalTuple R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
        (fun i : Fin m ↦ (mu.rowLen i : ℤ)) := by
  rw [univRational_def, univRationalBi_eq_univRationalTupleBi lam mu hn hm, univRationalTuple_def]

/-- **Single-alphabet block Jacobi–Trudi determinant formula**: for $n \ge \ell(\lambda)$ and
$m \ge \ell(\mu)$, `univRational R lam mu` equals the determinant of
`univRationalTupleMatrix` at the row-length tuples of $\lambda$ and $\mu$. -/
theorem univRational_eq_det (lam mu : YoungDiagram) {n m : ℕ}
    (hn : lam.colLen 0 ≤ n) (hm : mu.colLen 0 ≤ m) :
    univRational R lam mu =
      (univRationalTupleMatrix R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
        (fun i : Fin m ↦ (mu.rowLen i : ℤ))).det := by
  rw [univRational_eq_univRationalTuple lam mu hn hm, univRationalTuple_eq_det]

/-- **Dual bi-alphabet $e$-block Jacobi–Trudi identity**: for every $n' \ge \lambda_0$ and
$m' \ge \mu_0$, `univRationalBi R lam mu` equals the $(n' + m') \times (n' + m')$ elementary
symmetric block determinant. -/
theorem univRationalBi_eq_det_esymmZ (lam mu : YoungDiagram) {n' m' : ℕ}
    (hn' : lam.rowLen 0 ≤ n') (hm' : mu.rowLen 0 ≤ m') :
    univRationalBi R lam mu =
      (Matrix.fromBlocks
        (Matrix.of fun (i : Fin n') (j : Fin n') ↦
          inlX R (esymmZ R ((lam.colLen i : ℤ) - i + j)))
        (Matrix.of fun (i : Fin n') (j : Fin m') ↦
          inlX R (esymmZ R ((lam.colLen i : ℤ) - i - j - 1)))
        (Matrix.of fun (i : Fin m') (j : Fin n') ↦
          inrY R (esymmZ R ((mu.colLen i : ℤ) - i - j - 1)))
        (Matrix.of fun (i : Fin m') (j : Fin m') ↦
          inrY R (esymmZ R ((mu.colLen i : ℤ) - i + j)))).det := by
  let ω₂ := Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom
  have hjt := congrArg ω₂ (univRationalBi_eq_univRationalTupleBi (R := R)
    lam.transpose mu.transpose (by simpa using hn') (by simpa using hm'))
  rw [map_omega_univRationalBi, lam.transpose_transpose, mu.transpose_transpose,
    univRationalTupleBi_def, AlgHom.map_det] at hjt
  refine hjt.trans ?_
  congr 1
  ext (i | i) (j | j) <;>
    simp [ω₂, inlX_apply, inrY_apply, Algebra.TensorProduct.map_tmul]

/-- **Dual single-alphabet $e$-block Jacobi–Trudi identity**: for every $n' \ge \lambda_0$ and
$m' \ge \mu_0$, `univRational R lam mu` equals the $(n' + m') \times (n' + m')$ elementary
symmetric block determinant in $\Lambda_R$. -/
theorem univRational_eq_det_esymmZ (lam mu : YoungDiagram) {n' m' : ℕ}
    (hn' : lam.rowLen 0 ≤ n') (hm' : mu.rowLen 0 ≤ m') :
    univRational R lam mu =
      (Matrix.fromBlocks
        (Matrix.of fun (i : Fin n') (j : Fin n') ↦ esymmZ R ((lam.colLen i : ℤ) - i + j))
        (Matrix.of fun (i : Fin n') (j : Fin m') ↦ esymmZ R ((lam.colLen i : ℤ) - i - j - 1))
        (Matrix.of fun (i : Fin m') (j : Fin n') ↦ esymmZ R ((mu.colLen i : ℤ) - i - j - 1))
        (Matrix.of fun (i : Fin m') (j : Fin m') ↦ esymmZ R ((mu.colLen i : ℤ) - i + j))).det := by
  rw [univRational_def, univRationalBi_eq_det_esymmZ lam mu hn' hm', AlgHom.map_det]
  congr 1
  ext (i | i) (j | j) <;> simp

end BlockJacobiTrudi

end TauCeti.SymmetricFunction

/-! ### 4. Contragredient Laurent specialization to `schurLaurent` -/

namespace YoungDiagram

/-- **Rational staircase tuple** $[\lambda, \mu] : \mathrm{Fin}\;d \to \mathbb{Z}$ attached to two
Young diagrams $(\lambda, \mu)$ in rank $d$:
$[\lambda, \mu]_i = \lambda_i - \mu_{d - 1 - i}$ for $0 \le i < d$. -/
def rationalStaircase (d : ℕ) (lam mu : YoungDiagram) (i : Fin d) : ℤ :=
  (lam.rowLen i : ℤ) - (mu.rowLen (d - 1 - (i : ℕ)) : ℤ)

/-- Definitional expansion of `rationalStaircase`. -/
theorem rationalStaircase_def (d : ℕ) (lam mu : YoungDiagram) :
    rationalStaircase d lam mu =
      fun i : Fin d ↦ (lam.rowLen i : ℤ) - (mu.rowLen (d - 1 - (i : ℕ)) : ℤ) :=
  (rfl)

/-- Coordinate evaluation of `rationalStaircase`. -/
@[simp, grind =] theorem rationalStaircase_apply (d : ℕ) (lam mu : YoungDiagram) (i : Fin d) :
    rationalStaircase d lam mu i =
      (lam.rowLen i : ℤ) - (mu.rowLen (d - 1 - (i : ℕ)) : ℤ) := (rfl)

end YoungDiagram

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset Matrix MvPolynomial TensorProduct
open scoped YoungDiagram
open YoungDiagram (ofPartition card_ofPartition rationalStaircase rationalStaircase_def
  rationalStaircase_apply)

section LaurentSpecialization

variable (R : Type*) [CommRing R]

/-- **Contragredient bi-alphabet Laurent specialization**
`BiSym R →ₐ[R] AddMonoidAlgebra R (Fin d →₀ ℤ)`, evaluating the first alphabet at
$(X_0, \dots, X_{d-1})$ via `toLaurentAlgHom.comp (specialization R d)` and the second alphabet at
$(X_0^{-1}, \dots, X_{d-1}^{-1})$ via `invertLaurent.toAlgHom.comp (toLaurentAlgHom.comp
(specialization R d))`. -/
noncomputable def laurentBiSpecialization (d : ℕ) :
    BiSym R →ₐ[R] AddMonoidAlgebra R (Fin d →₀ ℤ) :=
  Algebra.TensorProduct.productMap
    ((toLaurentAlgHom (R := R) (n := d)).comp (specialization R d))
    ((invertLaurent (R := R) (n := d)).toAlgHom.comp
      ((toLaurentAlgHom (R := R) (n := d)).comp (specialization R d)))

/-- Definitional expansion of `laurentBiSpecialization`. -/
theorem laurentBiSpecialization_def (d : ℕ) :
    laurentBiSpecialization R d =
      Algebra.TensorProduct.productMap
        ((toLaurentAlgHom (R := R) (n := d)).comp (specialization R d))
        ((invertLaurent (R := R) (n := d)).toAlgHom.comp
          ((toLaurentAlgHom (R := R) (n := d)).comp (specialization R d))) :=
  (rfl)

variable {R}

/-- Action of `laurentBiSpecialization` on a pure tensor `f ⊗ₜ g`. -/
@[simp, grind =] theorem laurentBiSpecialization_tmul (d : ℕ) (f g : SymmetricFunction R) :
    laurentBiSpecialization R d (f ⊗ₜ[R] g) =
      toLaurentAlgHom (specialization R d f) *
        invertLaurent (toLaurentAlgHom (specialization R d g)) := (rfl)

/-- `laurentBiSpecialization` evaluates `inlX R f` at `(X_0, …, X_{d-1})`. -/
@[simp, grind =] theorem laurentBiSpecialization_inlX (d : ℕ) (f : SymmetricFunction R) :
    laurentBiSpecialization R d (inlX R f) = toLaurentAlgHom (specialization R d f) := by
  rw [inlX_apply, laurentBiSpecialization_tmul, map_one, map_one, map_one, mul_one]

/-- `laurentBiSpecialization` evaluates second-alphabet elements `inrY R g` at
`(X_0⁻¹, …, X_{d-1}⁻¹)`. -/
@[simp, grind =] theorem laurentBiSpecialization_inrY (d : ℕ) (g : SymmetricFunction R) :
    laurentBiSpecialization R d (inrY R g) =
      invertLaurent (toLaurentAlgHom (specialization R d g)) := by
  rw [inrY_apply, laurentBiSpecialization_tmul, map_one, map_one, one_mul]

private lemma invertLaurent_hsymmLaurent_neg_sub {d : ℕ} (hd : 1 ≤ d) (w : ℤ) :
    invertLaurent (hsymmLaurent d R (-w - (d : ℤ))) =
      ((-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) *
          ∏ x : Fin d, laurentVar (R := R) x 1) *
        hsymmLaurent d R w := by
  have hrec := hsymmLaurent_reciprocity (R := R) (n := d) hd w
  rw [Algebra.smul_def, map_pow, map_neg, map_one] at hrec
  have hsign_sq : (-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) * (-1) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod_inv : (∏ x : Fin d, laurentVar (R := R) x 1) *
      (∏ x : Fin d, laurentVar (R := R) x (-1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ laurentVar_mul_neg_self x 1
  have hunit : ((-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) *
        (∏ x : Fin d, laurentVar (R := R) x 1)) *
      ((-1) ^ (d + 1) * (∏ x : Fin d, laurentVar (R := R) x (-1))) = 1 := by
    calc _ = ((-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) * (-1) ^ (d + 1)) *
          ((∏ x : Fin d, laurentVar (R := R) x 1) *
            (∏ x : Fin d, laurentVar (R := R) x (-1))) := by ring
      _ = 1 := by rw [hsign_sq, hprod_inv, mul_one]
  calc invertLaurent (hsymmLaurent d R (-w - (d : ℤ)))
      = (((-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) *
          (∏ x : Fin d, laurentVar (R := R) x 1)) *
        ((-1) ^ (d + 1) * (∏ x : Fin d, laurentVar (R := R) x (-1)))) *
        invertLaurent (hsymmLaurent d R (-w - (d : ℤ))) := by rw [hunit, one_mul]
    _ = ((-1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) ^ (d + 1) *
          (∏ x : Fin d, laurentVar (R := R) x 1)) *
        ((-1) ^ (d + 1) * ((∏ x : Fin d, laurentVar (R := R) x (-1)) *
          invertLaurent (hsymmLaurent d R (-w - (d : ℤ))))) := by ring
    _ = _ := by rw [← hrec]

private lemma laurentBiSpecialization_blockSubmatrix_eq (lam mu : YoungDiagram) {d n m : ℕ}
    (hd_pos : 0 < d) (hnm : n + m = d) (hmn : m + n = d) (hn : lam.colLen 0 ≤ n)
    (hm : mu.colLen 0 ≤ m) :
    let ρ : Fin d ≃ Fin n ⊕ Fin m :=
      (finCongr hnm).symm.trans
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin n)) Fin.revPerm))
    let τ : Equiv.Perm (Fin d) :=
      (finCongr hmn).permCongr (finAddFlip.trans (finCongr (Nat.add_comm n m)))
    let u : AddMonoidAlgebra R (Fin d →₀ ℤ) :=
      (-1) ^ (d + 1) * ∏ x : Fin d, laurentVar (R := R) x 1
    ((((laurentBiSpecialization R d).mapMatrix
        (univRationalTupleMatrixBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
          (fun i : Fin m ↦ (mu.rowLen i : ℤ)))).submatrix ρ ρ).submatrix id τ) =
      Matrix.of fun a b : Fin d ↦
        (if (a : ℕ) < n then (1 : AddMonoidAlgebra R (Fin d →₀ ℤ)) else u) *
          (Matrix.of fun a' b' : Fin d ↦
            hsymmLaurent d R
              ((rationalStaircase d lam mu a' - (m : ℤ)) - (a' : ℤ) + (b' : ℤ))) a b := by
  intro ρ τ u
  have hρ_lt : ∀ {a : Fin d} (ha : (a : ℕ) < n), ρ a = Sum.inl ⟨a, ha⟩ := fun {a} ha ↦ by
    dsimp only [ρ, Equiv.trans_apply]
    rw [show (finCongr hnm).symm a = Fin.castAdd m ⟨a, ha⟩ from Fin.ext rfl,
      finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left _).symm]
    rfl
  have hρ_ge : ∀ {a : Fin d} (ha : n ≤ (a : ℕ)),
      ρ a = Sum.inr (Fin.revPerm ⟨(a : ℕ) - n, by omega⟩) := fun {a} ha ↦ by
    have ha_lt := a.isLt
    dsimp only [ρ, Equiv.trans_apply]
    rw [show (finCongr hnm).symm a = Fin.natAdd n ⟨(a : ℕ) - n, by omega⟩ from
        Fin.ext (by simp; omega),
      finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right _).symm]
    rfl
  have hτ_lt : ∀ {b : Fin d} (hb : (b : ℕ) < m), (τ b : ℕ) = n + (b : ℕ) := fun {b} hb ↦ by
    dsimp only [τ, Equiv.permCongr_apply, Equiv.trans_apply]
    rw [show (finCongr hmn).symm b = Fin.castAdd n ⟨b, hb⟩ from Fin.ext rfl,
      finAddFlip_apply_castAdd]; rfl
  have hτ_ge : ∀ {b : Fin d} (hb : m ≤ (b : ℕ)), (τ b : ℕ) = (b : ℕ) - m := fun {b} hb ↦ by
    have hb_lt := b.isLt
    dsimp only [τ, Equiv.permCongr_apply, Equiv.trans_apply]
    rw [show (finCongr hmn).symm b = Fin.natAdd m ⟨(b : ℕ) - m, by omega⟩ from
        Fin.ext (by simp; omega), finAddFlip_apply_natAdd]; rfl
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  by_cases ha : (a : ℕ) < n
  · have hκa : rationalStaircase d lam mu a = (lam.rowLen a : ℤ) := by
      rw [rationalStaircase_apply,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : mu.colLen 0 ≤ d - 1 - (a : ℕ)),
        Nat.cast_zero, sub_zero]
    rw [ite_eq_left ha, one_mul, hρ_lt ha, hκa]
    by_cases hb : (b : ℕ) < m
    · rw [hρ_ge (by rw [hτ_lt hb]; omega)]
      have hj_val :
          (Fin.revPerm (⟨(τ b : ℕ) - n, by omega⟩ : Fin m) : ℕ) = m - 1 - (b : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev, hτ_lt hb]; omega
      simp only [univRationalTupleMatrixBi_inl_inr, laurentBiSpecialization_inlX,
        specialization_hsymmZ, hj_val]
      have harg : ((lam.rowLen a : ℤ) - (a : ℤ) - ((m - 1 - (b : ℕ) : ℕ) : ℤ) - 1) =
          (lam.rowLen a : ℤ) - (m : ℤ) - (a : ℤ) + (b : ℤ) := by omega
      have hgt : -(d : ℤ) < (lam.rowLen a : ℤ) - (m : ℤ) - (a : ℤ) + (b : ℤ) := by omega
      rw [harg, ← hsymmLaurent_eq_toLaurentAlgHom_hsymmInt hgt]
    · rw [hρ_lt (by rw [hτ_ge (not_lt.mp hb)]; omega)]
      simp only [univRationalTupleMatrixBi_inl_inl, laurentBiSpecialization_inlX,
        specialization_hsymmZ]
      have harg : ((lam.rowLen a : ℤ) - (a : ℤ) + ((τ b : ℕ) : ℤ)) =
          (lam.rowLen a : ℤ) - (m : ℤ) - (a : ℤ) + (b : ℤ) := by
        rw [hτ_ge (not_lt.mp hb)]; omega
      have hgt : -(d : ℤ) < (lam.rowLen a : ℤ) - (m : ℤ) - (a : ℤ) + (b : ℤ) := by omega
      rw [harg, ← hsymmLaurent_eq_toLaurentAlgHom_hsymmInt hgt]
  · have ha' : n ≤ (a : ℕ) := not_lt.mp ha
    have hκa : rationalStaircase d lam mu a = -(mu.rowLen (d - 1 - (a : ℕ)) : ℤ) := by
      rw [rationalStaircase_apply, YoungDiagram.rowLen_eq_zero_of_colLen_le (hn.trans ha'),
        Nat.cast_zero, zero_sub]
    rw [ite_eq_right ha, hρ_ge ha']
    have hr_val : (Fin.revPerm (⟨(a : ℕ) - n, by omega⟩ : Fin m) : ℕ) = d - 1 - (a : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    by_cases hb : (b : ℕ) < m
    · rw [hρ_ge (by rw [hτ_lt hb]; omega)]
      simp only [univRationalTupleMatrixBi_inr_inr, laurentBiSpecialization_inrY,
        specialization_hsymmZ, hr_val]
      have hj_val :
          (Fin.revPerm (⟨(τ b : ℕ) - n, by omega⟩ : Fin m) : ℕ) = m - 1 - (b : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev, hτ_lt hb]; omega
      have hw : ((mu.rowLen (d - 1 - (a : ℕ)) : ℤ) - ((d - 1 - (a : ℕ) : ℕ) : ℤ) +
          ((m - 1 - (b : ℕ) : ℕ) : ℤ)) =
          -(((rationalStaircase d lam mu a - (m : ℤ)) - (a : ℤ) + (b : ℤ))) - (d : ℤ) := by
        rw [hκa]; omega
      have hgt : -(d : ℤ) <
          -(((rationalStaircase d lam mu a - (m : ℤ)) - (a : ℤ) + (b : ℤ))) - (d : ℤ) := by
        rw [← hw]; omega
      rw [hj_val, hw, ← hsymmLaurent_eq_toLaurentAlgHom_hsymmInt hgt,
        invertLaurent_hsymmLaurent_neg_sub hd_pos]
    · rw [hρ_lt (by rw [hτ_ge (not_lt.mp hb)]; omega)]
      simp only [univRationalTupleMatrixBi_inr_inl, laurentBiSpecialization_inrY,
        specialization_hsymmZ, hr_val]
      have hw : ((mu.rowLen (d - 1 - (a : ℕ)) : ℤ) - ((d - 1 - (a : ℕ) : ℕ) : ℤ) -
          ((τ b : ℕ) : ℤ) - 1) =
          -(((rationalStaircase d lam mu a - (m : ℤ)) - (a : ℤ) + (b : ℤ))) - (d : ℤ) := by
        rw [hκa, hτ_ge (not_lt.mp hb)]; omega
      have hgt : -(d : ℤ) <
          -(((rationalStaircase d lam mu a - (m : ℤ)) - (a : ℤ) + (b : ℤ))) - (d : ℤ) := by
        rw [← hw, hτ_ge (not_lt.mp hb)]; omega
      rw [hw, ← hsymmLaurent_eq_toLaurentAlgHom_hsymmInt hgt,
        invertLaurent_hsymmLaurent_neg_sub hd_pos]

/-- **Laurent specialization of the universal rational character**: for every rank
$d \ge \ell(\lambda) + \ell(\mu)$, specializing $X \mapsto (X_0, \dots, X_{d-1})$ and
$Y \mapsto (X_0^{-1}, \dots, X_{d-1}^{-1})$ maps `univRationalBi R lam mu` to the extended Schur
Laurent polynomial `schurLaurent d R (rationalStaircase d lam mu)`. -/
theorem laurentBiSpecialization_univRationalBi (lam mu : YoungDiagram) {d : ℕ}
    (hd : lam.colLen 0 + mu.colLen 0 ≤ d) :
    laurentBiSpecialization R d (univRationalBi R lam mu) =
      schurLaurent d R (rationalStaircase d lam mu) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hlam0 : lam = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), YoungDiagram.rowLen_bot])
    have hmu0 : mu = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), YoungDiagram.rowLen_bot])
    rw [hlam0, hmu0, univRationalBi_bot_bot, map_one, schurLaurent_eq_det_hsymmLaurent]
    exact Matrix.det_isEmpty.symm
  · let n := lam.colLen 0
    let m := d - n
    have hnm : n + m = d := by omega
    have hmn : m + n = d := by omega
    have hn : lam.colLen 0 ≤ n := le_rfl
    have hm : mu.colLen 0 ≤ m := by omega
    rw [univRationalBi_eq_univRationalTupleBi lam mu hn hm, univRationalTupleBi_def,
      AlgHom.map_det]
    let B := (laurentBiSpecialization R d).mapMatrix
      (univRationalTupleMatrixBi R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
        (fun i : Fin m ↦ (mu.rowLen i : ℤ)))
    let e₂ : Fin (n + m) ≃ Fin d := finCongr hnm
    let ρ : Fin d ≃ Fin n ⊕ Fin m := e₂.symm.trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin n)) Fin.revPerm))
    let τ : Equiv.Perm (Fin d) :=
      (finCongr hmn).permCongr (finAddFlip.trans (finCongr (Nat.add_comm n m)))
    let L := AddMonoidAlgebra R (Fin d →₀ ℤ)
    let u : L := (-1 : L) ^ (d + 1) * ∏ x : Fin d, laurentVar (R := R) x 1
    let κ := rationalStaircase d lam mu
    have hB_det : ((B.submatrix ρ ρ).submatrix id τ).det = (-1 : ℤˣ) ^ (m * n) • B.det := by
      rw [Matrix.det_permute', Equiv.Perm.sign_permCongr, TauCeti.sign_finAddFlip_trans_finCongr,
        Matrix.det_submatrix_equiv_self ρ B, Units.smul_def, zsmul_eq_mul]
    have hprod_u : (∏ a : Fin d, if (a : ℕ) < n then (1 : L) else u) = u ^ m := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun a : Fin d ↦ ¬ (a : ℕ) < n)).card = m := by
        have himg : Finset.univ.filter (fun a : Fin d ↦ ¬ (a : ℕ) < n) =
            Finset.univ.image (fun r : Fin m ↦ Fin.cast hnm (Fin.natAdd n r)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun ha ↦ ⟨⟨(a : ℕ) - n, by have := a.isLt; omega⟩, Fin.ext ?_⟩,
            fun ⟨r, hr⟩ ↦ by rw [← hr, Fin.val_cast, Fin.val_natAdd]; omega⟩
          simp only [Fin.val_cast, Fin.val_natAdd]; omega
        rw [himg, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ Fin.ext <| by
          have hv := congrArg Fin.val h
          simp only [Fin.val_cast, Fin.val_natAdd] at hv; omega), Finset.card_univ,
          Fintype.card_fin]
      rw [hcard]
    have hu_pow : u ^ m =
        (-1 : L) ^ ((d + 1) * m) * ∏ x : Fin d, laurentVar (R := R) x (m : ℤ) := by
      simp only [u, mul_pow, ← pow_mul, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun x _ ↦ by rw [laurentVar_pow, mul_one]
    have hschur_shift :
        (Matrix.of fun a b : Fin d ↦ hsymmLaurent d R ((κ a - (m : ℤ)) - (a : ℤ) + (b : ℤ))).det =
          (∏ x : Fin d, laurentVar (R := R) x (-(m : ℤ))) * schurLaurent d R κ := by
      rw [← schurLaurent_eq_det_hsymmLaurent]
      simpa only [sub_eq_add_neg] using schurLaurent_add_const (R := R) κ (-(m : ℤ))
    have hvar_cancel :
        (∏ x : Fin d, laurentVar (R := R) x (m : ℤ)) *
          (∏ x : Fin d, laurentVar (R := R) x (-(m : ℤ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ ↦ laurentVar_mul_neg_self x (m : ℤ)
    have hsign_even : (-1 : L) ^ (m * n) * (-1 : L) ^ ((d + 1) * m) = 1 := by
      have hexp : m * n + (d + 1) * m = 2 * (m * n) + m * (m + 1) := by
        rw [← hnm]; ring
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      exact (Nat.even_mul_succ_self m).neg_one_pow
    have hdet_eval := congrArg Matrix.det
      (laurentBiSpecialization_blockSubmatrix_eq (R := R) lam mu hd_pos hnm hmn hn hm)
    rw [hB_det, Matrix.det_mul_column, hprod_u, hu_pow, hschur_shift] at hdet_eval
    have hB_eq : B.det = (-1 : L) ^ (m * n) * ((-1 : ℤˣ) ^ (m * n) • B.det) := by
      rw [units_neg_one_pow_smul (R := L), smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    change B.det = _
    rw [hB_eq, hdet_eval]
    calc (-1 : L) ^ (m * n) *
          (((-1 : L) ^ ((d + 1) * m) * ∏ x : Fin d, laurentVar (R := R) x (m : ℤ)) *
            ((∏ x : Fin d, laurentVar (R := R) x (-(m : ℤ))) * schurLaurent d R κ))
        = ((-1 : L) ^ (m * n) * (-1 : L) ^ ((d + 1) * m)) *
            ((∏ x : Fin d, laurentVar (R := R) x (m : ℤ)) *
              (∏ x : Fin d, laurentVar (R := R) x (-(m : ℤ)))) *
            schurLaurent d R κ := by ring
      _ = schurLaurent d R κ := by rw [hsign_even, hvar_cancel, one_mul, one_mul]

end LaurentSpecialization

/-! ### 5. Top-degree component, non-vanishing, and sharpness witnesses -/

section NonVanishingAndWitnesses
variable {R : Type*} [CommRing R]

private lemma sum_apply_deg {ι : Type*} (s : Finset ι) (f : ι → SymmetricFunction R) (d : ℕ) :
    (∑ i ∈ s, f i) d = ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]

/-- The top bi-Schur coordinate $[s_\lambda[X]\, s_\mu[Y]]$ of `univRationalBi R lam mu` is `1`. -/
@[simp, grind =]
theorem biSchurCoeff_shapePartition_univRationalBi (lam mu : YoungDiagram) :
    biSchurCoeff R (shapePartition lam) (shapePartition mu) (univRationalBi R lam mu) = 1 := by
  rw [univRationalBi_def, map_sum, Finset.sum_eq_single ⊥]
  · rw [transpose_bot_eq, of_stableSkewSchur_bot, of_stableSkewSchur_bot, card_bot_eq,
      pow_zero, one_smul]
    simp [← stableSchurBasis_apply]
  · intro ν hν hne
    have hle : ν ≤ lam := YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp hν).1
    have hcard_pos : 0 < ν.card := Nat.pos_of_ne_zero fun h0 ↦
      hne (YoungDiagram.ext (Finset.card_eq_zero.mp h0))
    have hcard_le : ν.card ≤ lam.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    have hdeg_ne : lam.card - ν.card ≠ lam.card := by omega
    rw [map_smul, biSchurCoeff_tmul, DirectSum.of_eq_of_ne _ _ _ hdeg_ne.symm, map_zero,
      Finsupp.zero_apply, zero_mul, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr
      ⟨YoungDiagram.bot_mem_subdiagrams lam, by rw [transpose_bot_eq]; exact bot_le⟩) hnot

/-- Over any nontrivial commutative ring $R$, `univRationalBi R lam mu ≠ 0` for all Young diagrams
$\lambda, \mu$. -/
theorem univRationalBi_ne_zero [Nontrivial R] (lam mu : YoungDiagram) :
    univRationalBi R lam mu ≠ 0 := by
  intro h0
  have hc := congrArg (biSchurCoeff R (shapePartition lam) (shapePartition mu)) h0
  rw [biSchurCoeff_shapePartition_univRationalBi, map_zero] at hc
  exact one_ne_zero hc

/-- Every homogeneous component of `univRational R lam mu` in degree $d > |\lambda| + |\mu|$
vanishes. -/
theorem univRational_apply_eq_zero_of_gt (lam mu : YoungDiagram) {d : ℕ}
    (hd : lam.card + mu.card < d) :
    univRational R lam mu d = 0 := by
  rw [univRational_eq_sum, sum_apply_deg]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [DirectSum.smul_apply, DirectSum.of_mul_of,
    DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]

/-- The top-degree ($|\lambda| + |\mu|$) homogeneous component of `univRational R lam mu` equals
that of $s_\lambda \cdot s_\mu$. -/
theorem univRational_apply_card_add_card (lam mu : YoungDiagram) :
    univRational R lam mu (lam.card + mu.card) =
      (((DirectSum.of _ lam.card (stableSchur R (shapePartition lam)) : SymmetricFunction R) *
        DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) : SymmetricFunction R)
          (lam.card + mu.card)) := by
  rw [univRational_eq_sum, sum_apply_deg, Finset.sum_eq_single ⊥]
  · rw [transpose_bot_eq, of_stableSkewSchur_bot, of_stableSkewSchur_bot, card_bot_eq,
      pow_zero, one_smul]
  · intro ν hν hne
    have hle : ν ≤ lam := YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp hν).1
    have hcard_pos : 0 < ν.card := Nat.pos_of_ne_zero fun h0 ↦
      hne (YoungDiagram.ext (Finset.card_eq_zero.mp h0))
    have hcard_le : ν.card ≤ lam.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    rw [DirectSum.smul_apply, DirectSum.of_mul_of,
      DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr
      ⟨YoungDiagram.bot_mem_subdiagrams lam, by rw [transpose_bot_eq]; exact bot_le⟩) hnot

private lemma coeff_diagramSchurPoly_mul_rowLenWeight {N : ℕ} {lam mu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hmu : mu.colLen 0 ≤ N) :
    (diagramSchurPoly N R lam * diagramSchurPoly N R mu).coeff
        (rowLenWeight N lam + rowLenWeight N mu) = 1 := by
  classical
  let w₁ := rowLenWeight N lam
  let w₂ := rowLenWeight N mu
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (w₁, w₂)]
  · rw [coeff_diagramSchurPoly_rowLenWeight hlam, coeff_diagramSchurPoly_rowLenWeight hmu,
      mul_one]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    by_contra hmul_ne
    have hp_ne : (diagramSchurPoly N R lam).coeff p ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hq_ne : (diagramSchurPoly N R mu).coeff q ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hsum_le : ∀ {ξ : YoungDiagram} {u : Fin N →₀ ℕ}, (diagramSchurPoly N R ξ).coeff u ≠ 0 →
        ∀ k : ℕ, ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i ≤
          ∑ i ∈ Finset.range k, ξ.rowLen i := fun {ξ u} hu k ↦ by
      have hnot : ¬ (ξ.rowLens.take k).sum <
          ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i :=
        fun hlt ↦ hu (coeff_diagramSchurPoly_eq_zero_of_sum_lt hlt)
      have htake : (ξ.rowLens.take k).sum = ∑ i ∈ Finset.range k, ξ.rowLen i := by
        rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
          YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
      omega
    have hp_eq : ∀ k : ℕ, ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i =
        ∑ i ∈ Finset.range k, lam.rowLen i := fun k ↦ by
      have h1 := hsum_le hp_ne k
      have h2 := hsum_le hq_ne k
      have htot : (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i) +
          (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val q i) =
          (∑ i ∈ Finset.range k, lam.rowLen i) + (∑ i ∈ Finset.range k, mu.rowLen i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmap := DFunLike.congr_fun (congrArg (Finsupp.mapDomain Fin.val) hpq) i
        rwa [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply,
          congrFun (mapDomain_rowLenWeight hlam) i,
          congrFun (mapDomain_rowLenWeight hmu) i] at hmap
      omega
    have hp_w₁ : p = w₁ := by
      ext j
      have hs1 := hp_eq ((j : ℕ) + 1)
      have hs0 := hp_eq (j : ℕ)
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finsupp.mapDomain_apply_of_injective Fin.val_injective p j] at hs1
      rw [rowLenWeight_apply]; omega
    exact hne (Prod.ext hp_w₁ (by rw [hp_w₁] at hpq; exact add_left_cancel hpq))
  · intro hnot; rw [Finset.mem_antidiagonal] at hnot; exact (hnot rfl).elim

/-- Over any nontrivial commutative ring $R$, `univRational R lam mu ≠ 0` for all Young diagrams
$\lambda, \mu$. -/
theorem univRational_ne_zero [Nontrivial R] (lam mu : YoungDiagram) :
    univRational R lam mu ≠ 0 := by
  intro h0
  let N := max (lam.colLen 0) (mu.colLen 0)
  have hlamN : lam.colLen 0 ≤ N := le_max_left _ _
  have hmuN : mu.colLen 0 ≤ N := le_max_right _ _
  have hdeg := congrArg (fun x : SymmetricFunction R ↦
    (stableSymmetricProj R (lam.card + mu.card) N (x (lam.card + mu.card)) :
      MvPolynomial (Fin N) R)) h0
  rw [DirectSum.zero_apply, map_zero, Submodule.coe_zero, univRational_apply_card_add_card,
    ← homogeneousComponent_specialization, map_mul, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition, schurPoly_fin_shapePartition,
    homogeneousComponent_of_mem (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly),
    ite_eq_left rfl] at hdeg
  have h1 := congrArg (MvPolynomial.lcoeff R (rowLenWeight N lam + rowLenWeight N mu)) hdeg
  rw [MvPolynomial.lcoeff_apply, coeff_diagramSchurPoly_mul_rowLenWeight hlamN hmuN,
    map_zero] at h1
  exact one_ne_zero h1

private lemma det_fin_one_sum_fin_one {S : Type*} [CommRing S]
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) S) :
    M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm M, Matrix.det_fin_two]
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 :=
    finSumFinEquiv.injective (Fin.ext rfl)
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 :=
    finSumFinEquiv.injective (Fin.ext rfl)
  simp only [Matrix.submatrix_apply, h0, h1]

/-- Explicit evaluation on the single-cell diagram $\square = (1)$:
$\mathrm{rs}_{\square, \square} = h_1^2 - 1 \in \Lambda_R$. -/
theorem univRational_ones_one :
    univRational R (ofPartition (Nat.Partition.ones 1))
        (ofPartition (Nat.Partition.ones 1)) =
      hsymmZ R 1 ^ 2 - 1 := by
  let box := ofPartition (Nat.Partition.ones 1)
  have hcol : box.colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts]; simp
  have hrow0 : box.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_ofPartition]; simp
  rw [univRational_eq_det box box hcol hcol, det_fin_one_sum_fin_one]
  simp [box, hrow0, sq]

/-- **Sharpness of the rank bound $\ell(\lambda) + \ell(\mu) \le d$ in
`laurentBiSpecialization_univRationalBi`**: for $\lambda = \mu = \square$ ($\ell(\lambda) +
\ell(\mu) = 2$) at $d = 1$ over any nontrivial commutative ring $R$,
`laurentBiSpecialization R 1 (univRationalBi R □ □) = 0`, whereas
`schurLaurent 1 R (rationalStaircase 1 □ □) = 1 ≠ 0`. -/
theorem laurentBiSpecialization_univRationalBi_ones_one_ne_schurLaurent [Nontrivial R] :
    laurentBiSpecialization R 1
        (univRationalBi R (ofPartition (Nat.Partition.ones 1))
          (ofPartition (Nat.Partition.ones 1))) ≠
      schurLaurent 1 R
        (rationalStaircase 1 (ofPartition (Nat.Partition.ones 1))
          (ofPartition (Nat.Partition.ones 1))) := by
  let box := ofPartition (Nat.Partition.ones 1)
  have hcol : box.colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts]; simp
  have hrow0 : box.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_ofPartition]; simp
  have hlhs : laurentBiSpecialization R 1 (univRationalBi R box box) = 0 := by
    rw [univRationalBi_eq_univRationalTupleBi box box hcol hcol, univRationalTupleBi_def,
      AlgHom.map_det, det_fin_one_sum_fin_one]
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univRationalTupleMatrixBi_inl_inl,
      univRationalTupleMatrixBi_inl_inr, univRationalTupleMatrixBi_inr_inl,
      univRationalTupleMatrixBi_inr_inr, Fin.val_zero, hrow0, Nat.cast_one,
      Nat.cast_zero, sub_zero, add_zero, sub_self, hsymmZ_zero, map_one, one_mul,
      laurentBiSpecialization_inlX, laurentBiSpecialization_inrY, specialization_hsymmZ]
    have hh1 : toLaurentAlgHom (R := R) (TauCeti.hsymmInt (Fin 1) R 1) = laurentVar 0 1 := by
      rw [← hsymmLaurent_eq_toLaurentAlgHom_hsymmInt (by omega), hsymmLaurent_def,
        show (Finset.univ : Finset (Fin 1)) = {0} by ext i; fin_cases i; simp,
        hsymmFinset_singleton]
    rw [hh1, invertLaurent_laurentVar, laurentVar_mul_neg_self, sub_self]
  have hrhs : schurLaurent 1 R (rationalStaircase 1 box box) = 1 := by
    rw [schurLaurent_eq_det_hsymmLaurent, Matrix.det_unique]
    simp [box, hrow0]
  rw [hlhs, hrhs]
  exact zero_ne_one

end NonVanishingAndWitnesses

end TauCeti.SymmetricFunction
