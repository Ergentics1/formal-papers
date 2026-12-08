module

public import PaperLib.Combinatorics.SymmetricFunction.Plethysm
public import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Adams Operations, Base Change, and Plethysm on Symmetric Functions

This module develops Adams operations, functorial base change, and plethystic substitution on
`TauCeti.SymmetricFunction R` and its graded completion
`TauCeti.SymmetricFunction.CompletedSymmetricFunction R`:

1. **Adams operations and plethysm**: the $R$-algebra endomorphisms
   `TauCeti.SymmetricFunction.adamsOp` ($\psi_k$) and
   `TauCeti.SymmetricFunction.adamsOpCompleted` ($\widehat{\psi}_k$), plethysm
   `TauCeti.SymmetricFunction.plethysm` ($f[g]$) and completed plethysm
   `TauCeti.SymmetricFunction.plethysmCompleted` ($f[G]$), together with their comultiplication,
   associativity, antipode, and degree-vanishing laws.
2. **Completed truncation and composition**: `TauCeti.SymmetricFunction.completedTrunc`
   ($G_{\le N}$) and `TauCeti.SymmetricFunction.plethysmCompletedBoth` ($F[G]$ for $G_0 = 0$).
3. **Functorial base change and $\mathbb{Z}$-integrality of plethysm**:
   `TauCeti.SymmetricFunction.symBaseChange` ($\Lambda_R \to+* \Lambda_S$ for $\varphi : R \to+* S$)
   commuting with classical bases, the Hall inner product, Adams operations, and plethysm, and
   `TauCeti.SymmetricFunction.exists_integral_plethysm` showing $f_{\mathbb{Q}}[g_{\mathbb{Q}}] \in
   \Lambda_{\mathbb{Z}}$ for all $f, g \in \Lambda_{\mathbb{Z}}$.

## Main declarations

- `TauCeti.SymmetricFunction.adamsOp`, `TauCeti.SymmetricFunction.adamsOpCompleted`,
  `TauCeti.SymmetricFunction.plethysm`, `TauCeti.SymmetricFunction.plethysmCompleted`,
  `TauCeti.SymmetricFunction.plethysmCompletedBoth`,
  `TauCeti.SymmetricFunction.completedTrunc`: Adams operations, plethystic substitution,
  truncation, and completed composition.
- `TauCeti.SymmetricFunction.symBaseChange`, `TauCeti.SymmetricFunction.hallInner_symBaseChange`,
  `TauCeti.SymmetricFunction.symBaseChange_plethysm`,
  `TauCeti.SymmetricFunction.exists_integral_plethysm`: base-change functoriality and
  $\mathbb{Z}$-integrality of plethysm.
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum Finset MvPolynomial TensorProduct PaperLib.RepresentationTheory.Symmetric

/-! ### 1. Adams operations $\psi_k$ and plethysm $f[g]$ -/

section AdamsOp

variable (R : Type*) [CommRing R]

private noncomputable def adamsPoly (d k : ℕ) :
    MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
  MvPolynomial.aeval fun i : Fin d ↦ (MvPolynomial.X i) ^ k

private theorem adamsPoly_rename (d k : ℕ) (σ : Equiv.Perm (Fin d)) (p : MvPolynomial (Fin d) R) :
    MvPolynomial.rename σ (adamsPoly R d k p) = adamsPoly R d k (MvPolynomial.rename σ p) := by
  have h1 : (MvPolynomial.rename σ).comp (adamsPoly R d k) =
      (adamsPoly R d k).comp (MvPolynomial.rename σ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [adamsPoly]
  exact DFunLike.congr_fun h1 p

private theorem adamsPoly_isHomogeneous (d k m : ℕ) {p : MvPolynomial (Fin d) R}
    (hp : p.IsHomogeneous m) : (adamsPoly R d k p).IsHomogeneous (k * m) := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ (k * m) fun s hs ↦ ?_
  have hdeg : Finsupp.degree s = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  have hmon : adamsPoly R d k (MvPolynomial.monomial s (p.coeff s)) =
      MvPolynomial.monomial (k • s) (p.coeff s) := by
    by_cases hk : k = 0
    · subst hk
      simp only [adamsPoly, MvPolynomial.aeval_monomial, Finsupp.prod, pow_zero, one_pow,
        Finset.prod_const_one, mul_one, zero_smul, MvPolynomial.monomial_zero',
        MvPolynomial.algebraMap_eq]
    · rw [adamsPoly, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod,
        Finsupp.prod, Finsupp.support_smul_eq hk]
      refine congrArg (algebraMap R (MvPolynomial (Fin d) R) (p.coeff s) * ·)
        (Finset.prod_congr rfl fun i _ ↦ ?_)
      rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul, mul_comm k (s i)]
  rw [hmon]
  refine MvPolynomial.isHomogeneous_monomial (p.coeff s) ?_
  rw [map_nsmul, hdeg, smul_eq_mul]

private theorem adamsPoly_snoc_zero (d : ℕ) (k : ℕ+) (p : MvPolynomial (Fin (d + 1)) R) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)
        (adamsPoly R (d + 1) (k : ℕ) p) =
      adamsPoly R d (k : ℕ)
        (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0) p) := by
  have h1 :
      (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)).comp
        (adamsPoly R (d + 1) (k : ℕ)) =
      (adamsPoly R d (k : ℕ)).comp
        (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, adamsPoly, MvPolynomial.aeval_X, map_pow]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [zero_pow k.ne_zero]
    · simp
  exact DFunLike.congr_fun h1 p

/-- Degree-$m$ homogeneous component of the $k$-th Adams operation $\psi_k$. -/
noncomputable def adamsHomogeneousMap (k : ℕ+) (m : ℕ) :
    stableSymmetricSubmodule R m →ₗ[R] stableSymmetricSubmodule R ((k : ℕ) * m) where
  toFun u :=
    ⟨fun d ↦ ⟨adamsPoly R d (k : ℕ) (stableSymmetricProj R m d u : MvPolynomial (Fin d) R),
      mem_symmetricHomogeneousSubmodule.mpr ⟨fun σ ↦ by
        rw [adamsPoly_rename, (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).1 σ],
        adamsPoly_isHomogeneous R d (k : ℕ) m
          (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2⟩⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ by
        rw [adamsPoly_snoc_zero]
        exact congrArg (adamsPoly R d (k : ℕ)) (aeval_snoc_zero_stableSymmetricProj d u)⟩
  map_add' u v := stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (by
    simp only [stableSymmetricProj_mk, Submodule.coe_add, map_add])
  map_smul' c u := stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (by
    simp only [stableSymmetricProj_mk, RingHom.id_apply, Submodule.coe_smul, map_smul])

private theorem specialization_adamsHomogeneousMap (k : ℕ+) (m d : ℕ)
    (u : stableSymmetricSubmodule R m) :
    specialization R d (DirectSum.of _ ((k : ℕ) * m) (adamsHomogeneousMap R k m u)) =
      adamsPoly R d (k : ℕ) (specialization R d (DirectSum.of _ m u)) := by
  rw [specialization_of, specialization_of]
  simp only [adamsHomogeneousMap, LinearMap.coe_mk, AddHom.coe_mk, stableSymmetricProj_mk,
    adamsPoly]

/-- **Adams operation $\psi_k : \Lambda_R \to_{\mathrm{Alg}} \Lambda_R$** for $k \in \mathbb{N}_+$,
acting in each finite alphabet by $f(x_1, \dots, x_d) \mapsto f(x_1^k, \dots, x_d^k)$. -/
noncomputable def adamsOp (k : ℕ+) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  AlgHom.ofLinearMap
    (DirectSum.toModule R ℕ (SymmetricFunction R) fun m ↦
      (DirectSum.lof R ℕ (fun i ↦ stableSymmetricSubmodule R i) ((k : ℕ) * m)).comp
        (adamsHomogeneousMap R k m))
    (ext_specialization fun d ↦ by
      rw [← of_stableSymmetricOne, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
        LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        specialization_adamsHomogeneousMap, specialization_of,
        coe_stableSymmetricProj_stableSymmetricOne, map_one])
    (fun f g ↦ ext_specialization fun d ↦ by
      induction f using DirectSum.induction_on with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [add_mul, map_add, hf₁, hf₂]
      | of m u =>
        induction g using DirectSum.induction_on with
        | zero => simp
        | add g₁ g₂ hg₁ hg₂ => simp only [mul_add, map_add, hg₁, hg₂]
        | of n v =>
          rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
            ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
            ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, DirectSum.toModule_lof,
            DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.comp_apply,
            LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
            map_mul, specialization_adamsHomogeneousMap, specialization_adamsHomogeneousMap,
            specialization_adamsHomogeneousMap, specialization_of, specialization_of,
            specialization_of, coe_stableSymmetricProj_stableSymmetricMul, map_mul])

variable {R}

/-- Specializing `adamsOp R k f` to $d$ variables substitutes $x_i \mapsto x_i^k$. -/
theorem specialization_adamsOp (k : ℕ+) (d : ℕ) (f : SymmetricFunction R) :
    specialization R d (adamsOp R k f) =
      MvPolynomial.aeval (fun i : Fin d ↦ (MvPolynomial.X i) ^ (k : ℕ)) (specialization R d f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
  | of m u =>
    rw [← DirectSum.lof_eq_of R]
    change specialization R d
      ((DirectSum.toModule R ℕ (SymmetricFunction R) fun j ↦
        (DirectSum.lof R ℕ (fun i ↦ stableSymmetricSubmodule R i) ((k : ℕ) * j)).comp
          (adamsHomogeneousMap R k j))
        (DirectSum.lof R ℕ (fun i ↦ stableSymmetricSubmodule R i) m u)) = _
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of,
      specialization_adamsHomogeneousMap]
    rfl

/-- `adamsOp R k` maps homogeneous elements of degree $m$ into degree $k m$. -/
theorem adamsOp_of (k : ℕ+) (m : ℕ) (u : stableSymmetricSubmodule R m) :
    adamsOp R k (DirectSum.of _ m u) =
      DirectSum.of _ ((k : ℕ) * m) (adamsHomogeneousMap R k m u) := by
  rw [← DirectSum.lof_eq_of R]
  change (DirectSum.toModule R ℕ (SymmetricFunction R) fun j ↦
    (DirectSum.lof R ℕ (fun i ↦ stableSymmetricSubmodule R i) ((k : ℕ) * j)).comp
      (adamsHomogeneousMap R k j))
    (DirectSum.lof R ℕ (fun i ↦ stableSymmetricSubmodule R i) m u) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- Homogeneous component of `(adamsOp R k g) n`. -/
theorem adamsOp_apply_degree (k : ℕ+) (g : SymmetricFunction R) (n : ℕ) :
    (adamsOp R k g) n =
      if (k : ℕ) ∣ n then
        (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
          (n / (k : ℕ)) (g (n / (k : ℕ))))) n
      else 0 := by
  induction g using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply]
    split_ifs <;> simp
  | add g₁ g₂ hg₁ hg₂ =>
    rw [map_add, DirectSum.add_apply, hg₁, hg₂]
    split_ifs with h
    · rw [DirectSum.add_apply, map_add, map_add, DirectSum.add_apply]
    · rw [add_zero]
  | of m u =>
    by_cases h : (k : ℕ) ∣ n
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      obtain ⟨q, rfl⟩ := h
      rw [Nat.mul_div_cancel_left q k.pos]
      by_cases hqm : q = m
      · subst hqm; rw [DirectSum.of_eq_same]
      · have hne : (k : ℕ) * q ≠ (k : ℕ) * m :=
          fun heq ↦ hqm (Nat.eq_of_mul_eq_mul_left k.pos heq)
        rw [adamsOp_of, DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ hqm,
          map_zero, map_zero, DirectSum.zero_apply]
    · rw [ite_eq_right h, adamsOp_of]
      refine DirectSum.of_eq_of_ne _ _ _ fun heq ↦ h ⟨m, heq⟩

/-- On power sums, $\psi_k(p_m) = p_{km}$. -/
@[simp, grind =] theorem adamsOp_of_stablePsum (k : ℕ+) {m : ℕ} (hm : m ≠ 0) :
    adamsOp R k (DirectSum.of _ m (stablePsum R hm)) =
      DirectSum.of _ ((k : ℕ) * m) (stablePsum R (mul_ne_zero k.ne_zero hm)) :=
  ext_specialization fun d ↦ by
    rw [specialization_adamsOp, specialization_of, specialization_of,
      coe_stableSymmetricProj_stablePsum, coe_stableSymmetricProj_stablePsum, psum, psum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm (k : ℕ) m]

/-- $\psi_1 = \mathrm{id}$. -/
@[simp, grind =] theorem adamsOp_one : adamsOp R 1 = AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext fun f ↦ ext_specialization fun d ↦ by
    rw [specialization_adamsOp, AlgHom.id_apply]
    simp

/-- Composition law $\psi_{km} = \psi_k \circ \psi_m$. -/
theorem adamsOp_mul (k m : ℕ+) :
    adamsOp R (k * m) = (adamsOp R k).comp (adamsOp R m) :=
  AlgHom.ext fun f ↦ ext_specialization fun d ↦ by
    rw [AlgHom.comp_apply, specialization_adamsOp, specialization_adamsOp, specialization_adamsOp]
    have hcomp :
        ((MvPolynomial.aeval (R := R) fun i : Fin d ↦
            (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ (k : ℕ)).comp
          (MvPolynomial.aeval (R := R) fun i : Fin d ↦
            (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ (m : ℕ))) =
        (MvPolynomial.aeval (R := R) fun i : Fin d ↦
          (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ ((k * m : ℕ+) : ℕ)) :=
      MvPolynomial.algHom_ext fun i ↦ by
        simp [PNat.mul_coe, ← pow_mul]
    exact (DFunLike.congr_fun hcomp (specialization R d f)).symm

end AdamsOp

section Plethysm

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Right plethysm $R$-algebra homomorphism** $f \mapsto f[g]$ for a fixed $g \in \Lambda_R$,
defined on power-sum generators by $p_k \mapsto \psi_k(g)$. -/
@[expose] noncomputable def plethysmRightHom (g : SymmetricFunction R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun k : ℕ+ ↦ adamsOp R k g).comp (psumAlgEquiv R).symm.toAlgHom

/-- **Plethysm $f[g]$** of two symmetric functions $f, g \in \Lambda_R$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def plethysm (f g : SymmetricFunction R) : SymmetricFunction R :=
  plethysmRightHom R g f

variable {R}

@[simp, grind =] theorem plethysmRightHom_apply (g f : SymmetricFunction R) :
    plethysmRightHom R g f = plethysm R f g := rfl

@[simp, grind =] theorem plethysm_of_stablePsum (k : ℕ+) (g : SymmetricFunction R) :
    plethysm R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) g = adamsOp R k g := by
  simp [plethysm, plethysmRightHom]

@[grind =] theorem plethysm_of_stablePsum_of_stablePsum (k m : ℕ+) :
    plethysm R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))
        (DirectSum.of _ (m : ℕ) (stablePsum R m.ne_zero)) =
      DirectSum.of _ (((k * m : ℕ+) : ℕ)) (stablePsum R (k * m).ne_zero) := by
  rw [plethysm_of_stablePsum, adamsOp_of_stablePsum]; rfl

@[simp, grind =] theorem plethysm_one_left (g : SymmetricFunction R) :
    plethysm R 1 g = 1 :=
  map_one (plethysmRightHom R g)

@[simp, grind =] theorem plethysm_zero_left (g : SymmetricFunction R) :
    plethysm R 0 g = 0 :=
  map_zero (plethysmRightHom R g)

theorem plethysm_add_left (f₁ f₂ g : SymmetricFunction R) :
    plethysm R (f₁ + f₂) g = plethysm R f₁ g + plethysm R f₂ g :=
  map_add (plethysmRightHom R g) f₁ f₂

theorem plethysm_mul_left (f₁ f₂ g : SymmetricFunction R) :
    plethysm R (f₁ * f₂) g = plethysm R f₁ g * plethysm R f₂ g :=
  map_mul (plethysmRightHom R g) f₁ f₂

theorem plethysm_smul_left (c : R) (f g : SymmetricFunction R) :
    plethysm R (c • f) g = c • plethysm R f g :=
  map_smul (plethysmRightHom R g) c f

/-- **$p_1$ is the two-sided identity for plethysm**: $f[p_1] = f$ and $p_1[g] = g$. -/
@[simp, grind =] theorem plethysm_p1_right (f : SymmetricFunction R) :
    plethysm R f (DirectSum.of _ 1 (stablePsum R Nat.one_ne_zero)) = f := by
  change plethysmRightHom R (DirectSum.of _ 1 (stablePsum R Nat.one_ne_zero)) f = f
  have hid : plethysmRightHom R (DirectSum.of _ 1 (stablePsum R Nat.one_ne_zero)) =
      AlgHom.id R (SymmetricFunction R) :=
    algHom_ext_psum fun k ↦ ext_specialization fun d ↦ by
      simp [specialization_of, coe_stableSymmetricProj_stablePsum]
  exact DFunLike.congr_fun hid f

@[simp, grind =] theorem plethysm_p1_left (g : SymmetricFunction R) :
    plethysm R (DirectSum.of _ 1 (stablePsum R Nat.one_ne_zero)) g = g := by
  have hp1 : DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) 1 (stablePsum R Nat.one_ne_zero) =
      DirectSum.of _ ((1 : ℕ+) : ℕ) (stablePsum R (1 : ℕ+).ne_zero) := rfl
  rw [hp1, plethysm_of_stablePsum, adamsOp_one, AlgHom.id_apply]

/-- **Inner additivity of plethysm**:
$f[g + h] = \mu_R(((\text{plethysmRightHom } R\ g) \otimes_R
(\text{plethysmRightHom } R\ h))(\Delta f))$. -/
theorem plethysm_add_right (f g h : SymmetricFunction R) :
    plethysm R f (g + h) =
      LinearMap.mul' R (SymmetricFunction R)
        (TensorProduct.map (plethysmRightHom R g).toLinearMap (plethysmRightHom R h).toLinearMap
          (Coalgebra.comul (R := R) f)) := by
  let rhsHom : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (Algebra.TensorProduct.productMap (plethysmRightHom R g) (plethysmRightHom R h)).comp
      (Bialgebra.comulAlgHom R (SymmetricFunction R))
  have heq : plethysmRightHom R (g + h) = rhsHom := algHom_ext_psum fun k ↦ by
    dsimp only [rhsHom]
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stablePsum,
      plethysmRightHom_apply, plethysm_of_stablePsum, map_add, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      plethysmRightHom_apply, plethysmRightHom_apply, plethysmRightHom_apply,
      plethysmRightHom_apply, plethysm_of_stablePsum, plethysm_of_stablePsum,
      plethysm_one_left, plethysm_one_left, mul_one, one_mul]
  rw [← plethysmRightHom_apply, heq]
  dsimp only [rhsHom]
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction (Coalgebra.comul (R := R) f) using TensorProduct.inductionOn with
  | tmul a b =>
    simp [Algebra.TensorProduct.productMap_apply_tmul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- **Associativity of plethysm**: $(f[g])[h] = f[g[h]]$ for all $f, g, h \in \Lambda_R$. -/
theorem plethysm_assoc (f g h : SymmetricFunction R) :
    plethysm R (plethysm R f g) h = plethysm R f (plethysm R g h) := by
  let lhs : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (plethysmRightHom R h).comp (plethysmRightHom R g)
  let rhs : SymmetricFunction R →ₐ[R] SymmetricFunction R := plethysmRightHom R (plethysm R g h)
  have heq : lhs = rhs := algHom_ext_psum fun k ↦ by
    simp only [lhs, rhs, AlgHom.comp_apply, plethysmRightHom_apply, plethysm_of_stablePsum]
    let lhs2 : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
      (plethysmRightHom R h).comp (adamsOp R k)
    let rhs2 : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
      (adamsOp R k).comp (plethysmRightHom R h)
    have heq2 : lhs2 = rhs2 := algHom_ext_psum fun m ↦ by
      simp only [lhs2, rhs2, AlgHom.comp_apply, adamsOp_of_stablePsum, plethysmRightHom_apply]
      have hkm : DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) ((k : ℕ) * (m : ℕ))
          (stablePsum R (mul_ne_zero k.ne_zero m.ne_zero)) =
          DirectSum.of _ (((k * m : ℕ+) : ℕ)) (stablePsum R (k * m).ne_zero) := rfl
      rw [hkm, plethysm_of_stablePsum, plethysm_of_stablePsum, adamsOp_mul, AlgHom.comp_apply]
    exact DFunLike.congr_fun heq2 g
  exact DFunLike.congr_fun heq f

/-- **Antipode equivariance of Adams operations**: $S(\psi_k(g)) = \psi_k(S(g))$. -/
theorem antipodeAlgEquiv_adamsOp (k : ℕ+) (g : SymmetricFunction R) :
    antipodeAlgEquiv R (adamsOp R k g) = adamsOp R k (antipodeAlgEquiv R g) := by
  let lhs : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (antipodeAlgEquiv R).toAlgHom.comp (adamsOp R k)
  let rhs : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (adamsOp R k).comp (antipodeAlgEquiv R).toAlgHom
  have heq : lhs = rhs := algHom_ext_psum fun m ↦ by
    change antipodeAlgEquiv R (adamsOp R k (DirectSum.of _ (m : ℕ) (stablePsum R m.ne_zero))) =
      adamsOp R k (antipodeAlgEquiv R (DirectSum.of _ (m : ℕ) (stablePsum R m.ne_zero)))
    rw [adamsOp_of_stablePsum, ← antipode_eq_antipodeAlgEquiv, ← antipode_eq_antipodeAlgEquiv,
      antipode_of_stablePsum, antipode_of_stablePsum, map_neg, adamsOp_of_stablePsum]
  exact DFunLike.congr_fun heq g

/-- **Antipode equivariance of plethysm**: $S(f[g]) = f[S(g)]$ for all $f, g \in \Lambda_R$. -/
theorem antipodeAlgEquiv_plethysm (f g : SymmetricFunction R) :
    antipodeAlgEquiv R (plethysm R f g) = plethysm R f (antipodeAlgEquiv R g) := by
  let lhs : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (antipodeAlgEquiv R).toAlgHom.comp (plethysmRightHom R g)
  let rhs : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    plethysmRightHom R (antipodeAlgEquiv R g)
  have heq : lhs = rhs := algHom_ext_psum fun k ↦ by
    change antipodeAlgEquiv R
        (plethysmRightHom R g (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))) =
      plethysmRightHom R (antipodeAlgEquiv R g)
        (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))
    rw [plethysmRightHom_apply, plethysmRightHom_apply,
      plethysm_of_stablePsum, plethysm_of_stablePsum, antipodeAlgEquiv_adamsOp]
  exact DFunLike.congr_fun heq f

omit [Algebra ℚ R] in
private theorem mul_apply_eq_zero_of_vanish {A B : SymmetricFunction R} {n m₁ m₂ : ℕ}
    (hA : ∀ p₁ < m₁, A p₁ = 0) (hB : ∀ p₂ < m₂, B p₂ = 0) (hn : n < m₁ + m₂) :
    (A * B) n = 0 := by
  rw [← ofSymmetricFunction_coeff R (A * B) n, map_mul]
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero, Submodule.coe_zero]
  refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp ↦ ?_
  have hp12 : p₁ + p₂ = n := mem_antidiagonal.mp hp
  rw [ofSymmetricFunction_coeff, ofSymmetricFunction_coeff]
  rcases lt_or_ge p₁ m₁ with h1 | h1
  · rw [hA p₁ h1, map_zero, Submodule.coe_zero, zero_mul]
  · rw [hB p₂ (by omega), map_zero, Submodule.coe_zero, mul_zero]

omit [Algebra ℚ R] in
private theorem adamsOp_apply_eq_zero_of_lt {g : SymmetricFunction R} {r : ℕ}
    (hg : ∀ j, j < r → g j = 0) (a : ℕ+) {k : ℕ} (hk : k < r * (a : ℕ)) :
    (adamsOp R a g) k = 0 := by
  rw [adamsOp_apply_degree]
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hqr : q < r := by
      have : q * (a : ℕ) < r * (a : ℕ) := by simpa [mul_comm] using hk
      exact Nat.lt_of_mul_lt_mul_right this
    rw [Nat.mul_div_cancel_left q a.pos, hg q hqr, map_zero, map_zero, DirectSum.zero_apply]
  · rfl

/-- If $g_0 = \dots = g_{r-1} = 0$, then for every homogeneous degree-$m$ element $u$,
$u[g]$ vanishes in all degrees $n < r m$. -/
theorem plethysm_of_eq_zero_of_lt {g : SymmetricFunction R} {r : ℕ}
    (hg : ∀ j, j < r → g j = 0) {m n : ℕ} (u : stableSymmetricSubmodule R m) (hnm : n < r * m) :
    (plethysm R (DirectSum.of _ m u) g) n = 0 := by
  classical
  have hpow_van : ∀ (a : ℕ+) (c k : ℕ), k < r * (c * (a : ℕ)) →
      ((adamsOp R a g) ^ c) k = 0 := by
    intro a c
    induction c with
    | zero => intro k hk; simp at hk
    | succ c ihc =>
      intro k hk
      rw [pow_succ]
      refine mul_apply_eq_zero_of_vanish ihc (fun p₂ hp₂ ↦ adamsOp_apply_eq_zero_of_lt hg a hp₂) ?_
      have : r * ((c + 1) * (a : ℕ)) = r * (c * (a : ℕ)) + r * (a : ℕ) := by ring
      omega
  have hmon_van : ∀ (t : ℕ+ →₀ ℕ) (k : ℕ), k < r * Finsupp.weight PNat.val t →
      (plethysm R (psumAlgEquiv R (MvPolynomial.monomial t 1)) g) k = 0 := by
    intro t
    induction t using Finsupp.induction with
    | zero => intro k hk; simp at hk
    | single_add a b f ha hb ih =>
      intro k hk
      rw [map_add, Finsupp.weight_single, smul_eq_mul] at hk
      rw [← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, map_mul, plethysm_mul_left]
      have hxb : psumAlgEquiv R (MvPolynomial.monomial (Finsupp.single a b) 1) =
          (DirectSum.of _ (a : ℕ) (stablePsum R a.ne_zero)) ^ b := by
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow, psumAlgEquiv_X]
      have hpow_eq : plethysm R ((DirectSum.of _ (a : ℕ) (stablePsum R a.ne_zero)) ^ b) g =
          (adamsOp R a g) ^ b := by
        change plethysmRightHom R g (_ ^ b) = _
        rw [map_pow, plethysmRightHom_apply, plethysm_of_stablePsum]
      rw [hxb, hpow_eq]
      refine mul_apply_eq_zero_of_vanish (hpow_van a b) ih ?_
      have : r * (b * (a : ℕ) + Finsupp.weight PNat.val f) =
          r * (b * (a : ℕ)) + r * Finsupp.weight PNat.val f := by ring
      omega
  set q := (psumAlgEquiv R).symm (DirectSum.of _ m u)
  have hq_hom : q.IsWeightedHomogeneous PNat.val m :=
    isWeightedHomogeneous_psumAlgEquiv_symm_of R u
  have hsum_apply : ∀ (T : Finset (ℕ+ →₀ ℕ)) (F : (ℕ+ →₀ ℕ) → SymmetricFunction R),
      (∑ s ∈ T, F s) n = ∑ s ∈ T, (F s) n := by
    intro T F
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]
  have hfq : DirectSum.of _ m u = psumAlgEquiv R q := ((psumAlgEquiv R).apply_symm_apply _).symm
  rw [hfq, q.as_sum, map_sum]
  change (plethysmRightHom R g
    (∑ x ∈ q.support, (psumAlgEquiv R) (MvPolynomial.monomial x (q.coeff x)))) n = 0
  rw [map_sum, hsum_apply]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsm : Finsupp.weight PNat.val s = m := hq_hom (MvPolynomial.mem_support_iff.mp hs)
  have hsm_mon : MvPolynomial.monomial s (q.coeff s) =
      q.coeff s • MvPolynomial.monomial s 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm_mon, map_smul, plethysmRightHom_apply, plethysm_smul_left, DirectSum.smul_apply,
    hmon_van s n (hsm ▸ hnm), smul_zero]

end Plethysm

/-! ### 2. Completed Adams operations, completed plethysm, and composition -/

section CompletedPlethysm

/-- Finite-degree truncation $G_{\le N} = \sum_{m=0}^N G_m \in \Lambda_R$ of a completed symmetric
function $G \in \widehat{\Lambda}_R$. -/
@[expose] noncomputable def completedTrunc (R : Type*) [CommRing R] (N : ℕ)
    (G : CompletedSymmetricFunction R) : SymmetricFunction R :=
  ∑ m ∈ Finset.range (N + 1), DirectSum.of _ m (G.coeff m)

@[simp, grind =] theorem completedTrunc_apply_of_le {R : Type*} [CommRing R]
    (G : CompletedSymmetricFunction R) {m N : ℕ} (hm : m ≤ N) :
    (completedTrunc R N G) m = G.coeff m := by
  classical
  have hsum : ∀ (T : Finset ℕ),
      (∑ j ∈ T, DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) j (G.coeff j)) m =
        ∑ j ∈ T, (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) j (G.coeff j)) m := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]
  rw [completedTrunc, hsum, Finset.sum_eq_single m]
  · exact DirectSum.of_eq_same _ _
  · intro j _ hjm; exact DirectSum.of_eq_of_ne _ _ _ hjm.symm
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot

theorem completedTrunc_apply_of_lt {R : Type*} [CommRing R]
    (G : CompletedSymmetricFunction R) {m N : ℕ} (hm : N < m) :
    (completedTrunc R N G) m = 0 := by
  classical
  have hsum : ∀ (T : Finset ℕ),
      (∑ j ∈ T, DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) j (G.coeff j)) m =
        ∑ j ∈ T, (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) j (G.coeff j)) m := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]
  rw [completedTrunc, hsum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

theorem completedTrunc_mul_apply_of_le {R : Type*} [CommRing R]
    (F G : CompletedSymmetricFunction R) {n N : ℕ} (hn : n ≤ N) :
    ((F * G).coeff n) = ((completedTrunc R N F) * (completedTrunc R N G)) n := by
  rw [← ofSymmetricFunction_coeff R ((completedTrunc R N F) * (completedTrunc R N G)) n, map_mul]
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
    CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  have hab' : a + b = n := mem_antidiagonal.mp hab
  rw [ofSymmetricFunction_coeff, ofSymmetricFunction_coeff,
    completedTrunc_apply_of_le F (by omega), completedTrunc_apply_of_le G (by omega)]

/-- **Completed Adams operation $\widehat{\psi}_k : \widehat{\Lambda}_R \to_{\mathrm{Alg}}
\widehat{\Lambda}_R$** for $k \in \mathbb{N}_+$, acting in degree $n$ by $\psi_k$ on degree
$n / k$ when $k \mid n$ and $0$ otherwise. -/
@[expose] noncomputable def adamsOpCompleted (R : Type*) [CommRing R] (k : ℕ+) :
    CompletedSymmetricFunction R →ₐ[R] CompletedSymmetricFunction R where
  toFun G := ⟨fun n ↦
    (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
      (n / (k : ℕ)) (G.coeff (n / (k : ℕ))))) n⟩
  map_one' := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    dsimp only
    rcases eq_or_ne n 0 with rfl | hn0
    · have hz : (0 : ℕ) / (k : ℕ) = 0 := Nat.zero_div _
      have h1 : adamsOp R k 1 = 1 := map_one (adamsOp R k)
      have h0 : (adamsOp R k 1) 0 = (1 : SymmetricFunction R) 0 :=
        congrArg (fun f : SymmetricFunction R ↦ f 0) h1
      rw [← of_stableSymmetricOne, DirectSum.of_eq_same] at h0
      rw [hz, CompletedSymmetricFunction.one_coeff_zero]
      exact h0
    · rw [CompletedSymmetricFunction.one_coeff_of_ne_zero hn0, adamsOp_apply_degree]
      split_ifs with hdiv
      · obtain ⟨q, rfl⟩ := hdiv
        have hq : q ≠ 0 := fun hq0 ↦ hn0 (by simp [hq0])
        rw [Nat.mul_div_cancel_left q k.pos, CompletedSymmetricFunction.one_coeff_of_ne_zero hq]
        simp
      · rfl
  map_mul' F G := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    dsimp only
    have hFG : (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
          (n / (k : ℕ)) ((F * G).coeff (n / (k : ℕ))))) n =
        (adamsOp R k ((completedTrunc R n F) * (completedTrunc R n G))) n := by
      rw [adamsOp_apply_degree (g := completedTrunc R n F * completedTrunc R n G)]
      split_ifs with hdiv
      · rw [completedTrunc_mul_apply_of_le F G (Nat.div_le_self n (k : ℕ))]
      · rw [adamsOp_apply_degree, ite_eq_right hdiv]
    rw [hFG, map_mul, ← ofSymmetricFunction_coeff R (adamsOp R k (completedTrunc R n F) *
      adamsOp R k (completedTrunc R n G)) n, map_mul]
    refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨a, b⟩
    have hab' : a + b = n := mem_antidiagonal.mp hp
    have ha_le : a ≤ n := by omega
    have hb_le : b ≤ n := by omega
    have ha_eq : (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
          (a / (k : ℕ)) (F.coeff (a / (k : ℕ))))) a =
        (adamsOp R k (completedTrunc R n F)) a := by
      rw [adamsOp_apply_degree (g := completedTrunc R n F)]
      split_ifs with hdiv
      · rw [completedTrunc_apply_of_le F ((Nat.div_le_self a (k : ℕ)).trans ha_le)]
      · rw [adamsOp_apply_degree, ite_eq_right hdiv]
    have hb_eq : (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
          (b / (k : ℕ)) (G.coeff (b / (k : ℕ))))) b =
        (adamsOp R k (completedTrunc R n G)) b := by
      rw [adamsOp_apply_degree (g := completedTrunc R n G)]
      split_ifs with hdiv
      · rw [completedTrunc_apply_of_le G ((Nat.div_le_self b (k : ℕ)).trans hb_le)]
      · rw [adamsOp_apply_degree, ite_eq_right hdiv]
    rw [ofSymmetricFunction_coeff, ofSymmetricFunction_coeff]
    change (stableSymmetricProj R a d
          ((adamsOp R k (completedTrunc R n F)) a) : MvPolynomial (Fin d) R) *
        (stableSymmetricProj R b d
          ((adamsOp R k (completedTrunc R n G)) b) : MvPolynomial (Fin d) R) =
      (stableSymmetricProj R a d
          ((adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
            (a / (k : ℕ)) (F.coeff (a / (k : ℕ))))) a) : MvPolynomial (Fin d) R) *
        (stableSymmetricProj R b d
          ((adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
            (b / (k : ℕ)) (G.coeff (b / (k : ℕ))))) b) : MvPolynomial (Fin d) R)
    rw [ha_eq, hb_eq]
  map_zero' := CompletedSymmetricFunction.ext <| funext fun n ↦ by simp
  map_add' F G := CompletedSymmetricFunction.ext <| funext fun n ↦ by simp [map_add]
  commutes' c := CompletedSymmetricFunction.ext <| funext fun n ↦ by
    dsimp only
    simp only [Algebra.algebraMap_eq_smul_one, CompletedSymmetricFunction.smul_coeff,
      DirectSum.of_smul, map_smul, DirectSum.smul_apply]
    congr 1
    rcases eq_or_ne n 0 with rfl | hn0
    · have hz : (0 : ℕ) / (k : ℕ) = 0 := Nat.zero_div _
      have h1 : adamsOp R k 1 = 1 := map_one (adamsOp R k)
      have h0 : (adamsOp R k 1) 0 = (1 : SymmetricFunction R) 0 :=
        congrArg (fun f : SymmetricFunction R ↦ f 0) h1
      rw [← of_stableSymmetricOne, DirectSum.of_eq_same] at h0
      rw [hz, CompletedSymmetricFunction.one_coeff_zero]
      exact h0
    · rw [CompletedSymmetricFunction.one_coeff_of_ne_zero hn0, adamsOp_apply_degree]
      split_ifs with hdiv
      · obtain ⟨q, rfl⟩ := hdiv
        have hq : q ≠ 0 := fun hq0 ↦ hn0 (by simp [hq0])
        rw [Nat.mul_div_cancel_left q k.pos, CompletedSymmetricFunction.one_coeff_of_ne_zero hq]
        simp
      · rfl

@[simp, grind =] theorem adamsOpCompleted_coeff {R : Type*} [CommRing R] (k : ℕ+)
    (G : CompletedSymmetricFunction R) (n : ℕ) :
    (adamsOpCompleted R k G).coeff n =
      (adamsOp R k (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
        (n / (k : ℕ)) (G.coeff (n / (k : ℕ))))) n := rfl

@[simp, grind =] theorem adamsOpCompleted_ofSymmetricFunction {R : Type*} [CommRing R] (k : ℕ+)
    (g : SymmetricFunction R) :
    adamsOpCompleted R k (ofSymmetricFunction R g) = ofSymmetricFunction R (adamsOp R k g) :=
  CompletedSymmetricFunction.ext <| funext fun n ↦ by
    rw [adamsOpCompleted_coeff, ofSymmetricFunction_coeff, ofSymmetricFunction_coeff,
      adamsOp_apply_degree k g n]
    split_ifs with hdiv
    · rfl
    · rw [adamsOp_of]
      exact DirectSum.of_eq_of_ne _ _ _ fun heq ↦ hdiv ⟨n / (k : ℕ), heq⟩

section QAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Completed right plethysm $R$-algebra homomorphism**
$f \mapsto f[G] : \Lambda_R \to_{\mathrm{Alg}} \widehat{\Lambda}_R$ for a fixed
$G \in \widehat{\Lambda}_R$. -/
@[expose] noncomputable def plethysmCompletedHom (G : CompletedSymmetricFunction R) :
    SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
  (MvPolynomial.aeval fun k : ℕ+ ↦ adamsOpCompleted R k G).comp (psumAlgEquiv R).symm.toAlgHom

/-- **Completed plethysm $f[G] \in \widehat{\Lambda}_R$** for $f \in \Lambda_R$ and
$G \in \widehat{\Lambda}_R$. -/
@[expose] noncomputable def plethysmCompleted (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) : CompletedSymmetricFunction R :=
  plethysmCompletedHom R G f

variable {R}

@[simp, grind =] theorem plethysmCompletedHom_apply (G : CompletedSymmetricFunction R)
    (f : SymmetricFunction R) :
    plethysmCompletedHom R G f = plethysmCompleted R f G := rfl

@[simp, grind =] theorem plethysmCompleted_one_left (G : CompletedSymmetricFunction R) :
    plethysmCompleted R 1 G = 1 :=
  map_one (plethysmCompletedHom R G)

@[simp, grind =] theorem plethysmCompleted_of_stablePsum (k : ℕ+)
    (G : CompletedSymmetricFunction R) :
    plethysmCompleted R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) G =
      adamsOpCompleted R k G := by
  simp [plethysmCompleted, plethysmCompletedHom]

@[simp, grind =] theorem plethysmCompleted_ofSymmetricFunction (f g : SymmetricFunction R) :
    plethysmCompleted R f (ofSymmetricFunction R g) = ofSymmetricFunction R (plethysm R f g) := by
  let lhs : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
    plethysmCompletedHom R (ofSymmetricFunction R g)
  let rhs : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
    (ofSymmetricFunction R).comp (plethysmRightHom R g)
  have heq : lhs = rhs := algHom_ext_psum fun k ↦ by
    simp only [lhs, rhs, AlgHom.comp_apply, plethysmCompletedHom_apply,
      plethysmCompleted_of_stablePsum, adamsOpCompleted_ofSymmetricFunction,
      plethysmRightHom_apply, plethysm_of_stablePsum]
  exact DFunLike.congr_fun heq f

/-- **Inner additivity of completed plethysm**:
$f[G + H] = \mu_{\widehat{\Lambda}_R}(((\text{plethysmCompletedHom } R\ G) \otimes_R
(\text{plethysmCompletedHom } R\ H))(\Delta f))$. -/
theorem plethysmCompleted_add_right (f : SymmetricFunction R)
    (G H : CompletedSymmetricFunction R) :
    plethysmCompleted R f (G + H) =
      LinearMap.mul' R (CompletedSymmetricFunction R)
        (TensorProduct.map (plethysmCompletedHom R G).toLinearMap
          (plethysmCompletedHom R H).toLinearMap (Coalgebra.comul (R := R) f)) := by
  let rhsHom : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
    (Algebra.TensorProduct.productMap (plethysmCompletedHom R G) (plethysmCompletedHom R H)).comp
      (Bialgebra.comulAlgHom R (SymmetricFunction R))
  have heq : plethysmCompletedHom R (G + H) = rhsHom := algHom_ext_psum fun k ↦ by
    dsimp only [rhsHom]
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stablePsum,
      plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum, map_add, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      plethysmCompletedHom_apply, plethysmCompletedHom_apply, plethysmCompletedHom_apply,
      plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum, plethysmCompleted_of_stablePsum,
      plethysmCompleted_one_left, plethysmCompleted_one_left, mul_one, one_mul]
  rw [← plethysmCompletedHom_apply, heq]
  dsimp only [rhsHom]
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction (Coalgebra.comul (R := R) f) using TensorProduct.inductionOn with
  | tmul a b =>
    simp [Algebra.TensorProduct.productMap_apply_tmul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The degree-$n$ component of $f[G]$ for $n \le N$ equals the degree-$n$ component of
$f[G_{\le N}]$. -/
theorem plethysmCompleted_coeff_eq_trunc (f : SymmetricFunction R)
    (G : CompletedSymmetricFunction R) {n N : ℕ} (hn : n ≤ N) :
    (plethysmCompleted R f G).coeff n = (plethysm R f (completedTrunc R N G)) n := by
  have htrunc_step : ∀ (A B : CompletedSymmetricFunction R),
      (∀ m ≤ N, A.coeff m = B.coeff m) →
      ∀ (k : ℕ+) (m : ℕ), m ≤ N →
      ((A * adamsOpCompleted R k G).coeff m) =
        ((B * adamsOpCompleted R k (ofSymmetricFunction R (completedTrunc R N G))).coeff m) := by
    intro A B hAB k m hm
    refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    have hab' : a + b = m := mem_antidiagonal.mp hab
    have haN : a ≤ N := by omega
    have hbN : b ≤ N := by omega
    have hbk : (adamsOpCompleted R k G).coeff b =
        (adamsOpCompleted R k (ofSymmetricFunction R (completedTrunc R N G))).coeff b := by
      rw [adamsOpCompleted_coeff, adamsOpCompleted_coeff, ofSymmetricFunction_coeff,
        completedTrunc_apply_of_le G ((Nat.div_le_self b (k : ℕ)).trans hbN)]
    rw [hAB a haN, hbk]
  have hq : ∀ (q : MvPolynomial ℕ+ R) (m : ℕ), m ≤ N →
      (plethysmCompleted R (psumAlgEquiv R q) G).coeff m =
        (plethysm R (psumAlgEquiv R q) (completedTrunc R N G)) m := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      intro m _
      have h1 : psumAlgEquiv R (MvPolynomial.C c) = algebraMap R (SymmetricFunction R) c := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rw [h1, plethysmCompleted, AlgHom.commutes, plethysm, AlgHom.commutes,
        ← ofSymmetricFunction_coeff R (algebraMap R (SymmetricFunction R) c) m,
        AlgHom.commutes (ofSymmetricFunction R) c]
    | add p q hp hq =>
      intro m hm
      change (plethysmCompletedHom R G (psumAlgEquiv R (p + q))).coeff m =
        (plethysmRightHom R (completedTrunc R N G) (psumAlgEquiv R (p + q))) m
      rw [map_add, map_add, map_add, CompletedSymmetricFunction.add_coeff, DirectSum.add_apply]
      exact congrArg₂ (· + ·) (hp m hm) (hq m hm)
    | mul_X p k ih =>
      intro m hm
      change (plethysmCompletedHom R G (psumAlgEquiv R (p * MvPolynomial.X k))).coeff m =
        (plethysmRightHom R (completedTrunc R N G) (psumAlgEquiv R (p * MvPolynomial.X k))) m
      rw [map_mul, map_mul, psumAlgEquiv_X, map_mul]
      conv_lhs =>
        rw [plethysmCompletedHom_apply, plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum]
      conv_rhs =>
        rw [plethysmRightHom_apply, plethysmRightHom_apply, plethysm_of_stablePsum]
      rw [← ofSymmetricFunction_coeff, map_mul, ← adamsOpCompleted_ofSymmetricFunction]
      exact htrunc_step _ _ (fun j hj ↦ (ih j hj).trans (ofSymmetricFunction_coeff R _ j).symm)
        k m hm
  obtain ⟨q, rfl⟩ := (psumAlgEquiv R).surjective f
  exact hq q n hn

/-- If $G_0 = 0$, then for every homogeneous degree-$m$ element $u$, $(u[G])_n = 0$ whenever
$n < m$. -/
theorem plethysmCompleted_of_coeff_eq_zero_of_lt {G : CompletedSymmetricFunction R}
    (hG0 : G.coeff 0 = 0) {m n : ℕ} (u : stableSymmetricSubmodule R m) (hnm : n < m) :
    (plethysmCompleted R (DirectSum.of _ m u) G).coeff n = 0 := by
  rw [plethysmCompleted_coeff_eq_trunc (DirectSum.of _ m u) G le_rfl]
  refine plethysm_of_eq_zero_of_lt (r := 1) (fun j hj ↦ ?_) u (by omega)
  have hj0 : j = 0 := by omega
  subst hj0; rw [completedTrunc_apply_of_le G (Nat.zero_le n), hG0]

/-- **Degree-doubling lower bound**: if $G_0 = G_1 = 0$, then for every homogeneous degree-$m$
element $u$, $(u[G])_n = 0$ whenever $n < 2 m$. -/
theorem plethysmCompleted_of_coeff_eq_zero_of_two_mul_lt {G : CompletedSymmetricFunction R}
    (hG0 : G.coeff 0 = 0) (hG1 : G.coeff 1 = 0) {m n : ℕ} (u : stableSymmetricSubmodule R m)
    (hnm : n < 2 * m) :
    (plethysmCompleted R (DirectSum.of _ m u) G).coeff n = 0 := by
  rw [plethysmCompleted_coeff_eq_trunc (DirectSum.of _ m u) G le_rfl]
  refine plethysm_of_eq_zero_of_lt (r := 2) (fun j hj ↦ ?_) u hnm
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [completedTrunc_apply_of_le G (Nat.zero_le n), hG0]
  · have hj1 : j = 1 := by omega
    subst hj1
    rcases eq_or_ne n 0 with rfl | hn0
    · exact completedTrunc_apply_of_lt G (by omega)
    · rw [completedTrunc_apply_of_le G (Nat.one_le_iff_ne_zero.mpr hn0), hG1]

variable (R) in
/-- **Completed composition $F[G] \in \widehat{\Lambda}_R$** for $F, G \in \widehat{\Lambda}_R$
with $G_0 = 0$, defined in degree $N$ by $\sum_{m = 0}^N (F_m[G])_N$. -/
@[expose] noncomputable def plethysmCompletedBoth (F G : CompletedSymmetricFunction R)
    (_hG0 : G.coeff 0 = 0) : CompletedSymmetricFunction R :=
  ⟨fun N ↦ ∑ m ∈ Finset.range (N + 1),
    (plethysmCompleted R (DirectSum.of _ m (F.coeff m)) G).coeff N⟩

theorem plethysmCompletedBoth_coeff (F G : CompletedSymmetricFunction R) (hG0 : G.coeff 0 = 0)
    (N : ℕ) :
    (plethysmCompletedBoth R F G hG0).coeff N =
      ∑ m ∈ Finset.range (N + 1),
        (plethysmCompleted R (DirectSum.of _ m (F.coeff m)) G).coeff N := rfl

end QAlgebra

/-! ### 4. Functorial base change on $\Lambda_R$ and $\mathbb{Z}$-integrality of plethysm -/

section BaseChange

/-- **Functorial base-change ring homomorphism** $\Lambda_R \to+* \Lambda_S$ induced by a ring
homomorphism $\varphi : R \to+* S$ via `hsymmAlgEquiv`. -/
@[expose] noncomputable def symBaseChange {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    SymmetricFunction R →+* SymmetricFunction S :=
  (hsymmAlgEquiv S).toRingHom.comp
    ((MvPolynomial.map φ).comp (hsymmAlgEquiv R).symm.toRingHom)

/-- Definitional expansion of `symBaseChange`. -/
theorem symBaseChange_def {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    symBaseChange φ = (hsymmAlgEquiv S).toRingHom.comp
      ((MvPolynomial.map φ).comp (hsymmAlgEquiv R).symm.toRingHom) := rfl

@[simp] theorem symBaseChange_algebraMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) :
    symBaseChange φ (algebraMap R (SymmetricFunction R) r) =
      algebraMap S (SymmetricFunction S) (φ r) := by
  change hsymmAlgEquiv S (MvPolynomial.map φ ((hsymmAlgEquiv R).symm (algebraMap R _ r))) = _
  rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

@[simp] theorem symBaseChange_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : R)
    (x : SymmetricFunction R) :
    symBaseChange φ (r • x) = φ r • symBaseChange φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, symBaseChange_algebraMap]

@[simp] theorem symBaseChange_of_stableHsymm {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) :
    symBaseChange φ (DirectSum.of _ n (stableHsymm R n)) =
      DirectSum.of _ n (stableHsymm S n) := by
  cases n with
  | zero => rw [stableHsymm_zero, of_stableSymmetricOne, map_one, stableHsymm_zero,
      of_stableSymmetricOne]
  | succ r =>
    change hsymmAlgEquiv S (MvPolynomial.map φ ((hsymmAlgEquiv R).symm
      (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))))) = _
    rw [hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.map_X, hsymmAlgEquiv_apply, hsymmAlgHom_X]

/-- `symBaseChange φ` commutes with finite-variable `specialization` via `MvPolynomial.map φ`. -/
theorem specialization_symBaseChange {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (x : SymmetricFunction R) :
    specialization S d (symBaseChange φ x) = MvPolynomial.map φ (specialization R d x) := by
  obtain ⟨p, rfl⟩ := (hsymmAlgEquiv R).surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, symBaseChange_algebraMap,
      AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp]; congr 1
    rw [hsymmAlgEquiv_apply, hsymmAlgHom_X, symBaseChange_of_stableHsymm,
      specialization_of, specialization_of, coe_stableSymmetricProj_stableHsymm,
      coe_stableSymmetricProj_stableHsymm, MvPolynomial.map_hsymm]

@[simp] theorem symBaseChange_of_stableEsymm {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) :
    symBaseChange φ (DirectSum.of _ n (stableEsymm R n)) =
      DirectSum.of _ n (stableEsymm S n) :=
  ext_specialization fun d ↦ by
    rw [specialization_symBaseChange, specialization_of, specialization_of,
      coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableEsymm,
      MvPolynomial.map_esymm]

@[simp] theorem symBaseChange_of_stableSchur {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (μ : n.Partition) :
    symBaseChange φ (DirectSum.of _ n (stableSchur R μ)) =
      DirectSum.of _ n (stableSchur S μ) :=
  ext_specialization fun d ↦ by
    rw [specialization_symBaseChange, specialization_of, specialization_of,
      coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
      TauCeti.map_schurPoly]

@[simp] theorem symBaseChange_of_stablePsum {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (hn : n ≠ 0) :
    symBaseChange φ (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum S hn) :=
  ext_specialization fun d ↦ by
    rw [specialization_symBaseChange, specialization_of, specialization_of,
      coe_stableSymmetricProj_stablePsum, coe_stableSymmetricProj_stablePsum]
    simp [psum]

@[simp] theorem symBaseChange_of_stablePsumPart {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (μ : n.Partition) :
    symBaseChange φ (DirectSum.of _ n (stablePsumPartBases R μ)) =
      DirectSum.of _ n (stablePsumPartBases S μ) := by
  rw [of_stablePsumPart_bases, of_stablePsumPart_bases, map_multiset_prod, Multiset.map_pmap]
  exact congrArg Multiset.prod (Multiset.pmap_congr μ.parts fun r _ hr _ ↦
    symBaseChange_of_stablePsum φ (Nat.pos_iff_ne_zero.mp hr))

@[simp] theorem symBaseChange_id (R : Type*) [CommRing R] (x : SymmetricFunction R) :
    symBaseChange (RingHom.id R) x = x := by
  change hsymmAlgEquiv R (MvPolynomial.map (RingHom.id R) ((hsymmAlgEquiv R).symm x)) = x
  rw [MvPolynomial.map_id, AlgEquiv.apply_symm_apply]

theorem symBaseChange_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (x : SymmetricFunction R) :
    symBaseChange (ψ.comp φ) x = symBaseChange ψ (symBaseChange φ x) := by
  change hsymmAlgEquiv T (MvPolynomial.map (ψ.comp φ) ((hsymmAlgEquiv R).symm x)) = _
  rw [← MvPolynomial.map_map]
  change _ = hsymmAlgEquiv T (MvPolynomial.map ψ ((hsymmAlgEquiv S).symm
    (hsymmAlgEquiv S (MvPolynomial.map φ ((hsymmAlgEquiv R).symm x)))))
  rw [AlgEquiv.symm_apply_apply]

theorem symBaseChange_injective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) : Function.Injective (symBaseChange φ) :=
  (hsymmAlgEquiv S).injective.comp
    ((MvPolynomial.map_injective φ hφ).comp (hsymmAlgEquiv R).symm.injective)

/-- `symBaseChange φ` preserves homogeneous degrees and acts on degree-$n$ elements via
coefficientwise `φ` in the Schur basis. -/
theorem symBaseChange_of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (u : stableSymmetricSubmodule R n) :
    symBaseChange φ (DirectSum.of _ n u) = DirectSum.of _ n
      (∑ μ : n.Partition, φ ((stableSchurBasis R n).repr u μ) • stableSchur S μ) := by
  classical
  conv_lhs => rw [← (stableSchurBasis R n).sum_repr u, ← DirectSum.lof_eq_of R, map_sum]
  simp_rw [map_sum, map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of, symBaseChange_smul,
    symBaseChange_of_stableSchur, ← DirectSum.of_smul]

/-- Degree-$n$ component formula for `symBaseChange`. -/
theorem symBaseChange_degree {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : SymmetricFunction R) (n : ℕ) :
    (symBaseChange φ x) n =
      ∑ μ : n.Partition, φ ((stableSchurBasis R n).repr (x n) μ) • stableSchur S μ := by
  classical
  have hx : ∀ m : ℕ, (symBaseChange φ (DirectSum.of _ m (x m))) n =
      if m = n then
        ∑ μ : n.Partition, φ ((stableSchurBasis R n).repr (x n) μ) • stableSchur S μ
      else 0 := fun m ↦ by
    rw [symBaseChange_of]
    split_ifs with hmn
    · subst hmn; rw [DirectSum.of_eq_same]
    · exact DirectSum.of_eq_of_ne (β := fun i ↦ stableSymmetricSubmodule S i) m n _ (Ne.symm hmn)
  conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
  rw [DirectSum.sum_apply]
  by_cases hn : n ∈ x.support
  · rw [Finset.sum_eq_single n]
    · rw [hx n, ite_eq_left rfl]
    · intro m _ hmn; rw [hx m, ite_eq_right hmn]
    · intro hnot; exact absurd hn hnot
  · have hxn : x n = 0 := DFinsupp.notMem_support_iff.mp hn
    rw [hxn, map_zero]
    simp only [Finsupp.coe_zero, Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
    rw [hx m, ite_eq_right hmn]

/-- **Functoriality of the Hall inner product under base change**:
$\langle \varphi_*(x), \varphi_*(y) \rangle_S = \varphi(\langle x, y \rangle_R)$. -/
theorem hallInner_symBaseChange {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : SymmetricFunction R) :
    hallInner S (symBaseChange φ x) (symBaseChange φ y) = φ (hallInner R x y) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of m u =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | of n v =>
      rcases eq_or_ne m n with rfl | hmn
      · have hu : DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) m u =
            ∑ μ : m.Partition, ((stableSchurBasis R m).repr u μ) •
              DirectSum.of _ m (stableSchur R μ) := by
          conv_lhs => rw [← (stableSchurBasis R m).sum_repr u, ← DirectSum.lof_eq_of R, map_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by
            rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
        have hv : DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) m v =
            ∑ ν : m.Partition, ((stableSchurBasis R m).repr v ν) •
              DirectSum.of _ m (stableSchur R ν) := by
          conv_lhs => rw [← (stableSchurBasis R m).sum_repr v, ← DirectSum.lof_eq_of R, map_sum]
          exact Finset.sum_congr rfl fun ν _ ↦ by
            rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
        conv_lhs => rw [hu, hv, map_sum, map_sum]
        conv_rhs => rw [hu, hv]
        simp only [symBaseChange_smul, symBaseChange_of_stableSchur, map_sum,
          LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
          hallInner_of_same, stableHallInner_stableSchur]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        split_ifs <;> simp
      · rw [symBaseChange_of, symBaseChange_of, hallInner_of_ne hmn, hallInner_of_ne hmn, map_zero]

/-- `symBaseChange φ` commutes with Adams operations $\psi_k$. -/
theorem symBaseChange_adamsOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ+)
    (f : SymmetricFunction R) :
    symBaseChange φ (adamsOp R k f) = adamsOp S k (symBaseChange φ f) :=
  ext_specialization fun d ↦ by
    rw [specialization_symBaseChange, specialization_adamsOp, specialization_adamsOp,
      specialization_symBaseChange]
    induction (specialization R d f) using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, map_pow, ih]

/-- **Base-change equivariance of plethysm**: for any ring homomorphism $\varphi : R \to+* S$
between commutative $\mathbb{Q}$-algebras, $\varphi_*(u[v]) = \varphi_*(u)[\varphi_*(v)]$. -/
theorem symBaseChange_plethysm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (u v : SymmetricFunction R) :
    symBaseChange φ (plethysm R u v) = plethysm S (symBaseChange φ u) (symBaseChange φ v) := by
  obtain ⟨q, rfl⟩ := (psumAlgEquiv R).surjective u
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, plethysm, AlgHom.commutes,
      symBaseChange_algebraMap, plethysm, AlgHom.commutes]
  | add p q hp hq =>
    rw [map_add, plethysm_add_left, map_add, map_add, plethysm_add_left, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, psumAlgEquiv_X, plethysm_mul_left, plethysm_of_stablePsum, map_mul, map_mul,
      symBaseChange_adamsOp, ih, symBaseChange_of_stablePsum, plethysm_mul_left,
      plethysm_of_stablePsum]

end BaseChange

section IntegralPlethysm

private noncomputable def geomSeries {A : Type*} [CommRing A] (u : A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ u ^ n

private theorem one_sub_C_mul_X_mul_geomSeries {A : Type*} [CommRing A] (u : A) :
    (1 - PowerSeries.C u * PowerSeries.X) * geomSeries u = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.coeff_C_mul,
      ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul' (p := geomSeries u) (n := 1) (d := 0)]
    simp [geomSeries]
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right k.succ_ne_zero, PowerSeries.coeff_C_mul]
    have hx : PowerSeries.coeff (k + 1) (PowerSeries.X * geomSeries u) =
        PowerSeries.coeff k (geomSeries u) := by
      rw [← pow_one PowerSeries.X]
      exact PowerSeries.coeff_X_pow_mul (p := geomSeries u) (n := 1) (d := k)
    rw [hx]
    simp [geomSeries, pow_succ']

private theorem derivative_geomSeries {A : Type*} [CommRing A] (u : A) :
    PowerSeries.derivative (geomSeries u) = PowerSeries.C u * geomSeries u * geomSeries u := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  have hsum : ∑ a ∈ Finset.antidiagonal n,
      (geomSeries u).coeff a.1 * (geomSeries u).coeff a.2 = (n + 1 : A) * u ^ n := by
    have hterm : ∀ a ∈ Finset.antidiagonal n,
        (geomSeries u).coeff a.1 * (geomSeries u).coeff a.2 = u ^ n := fun a ha ↦ by
      simp only [geomSeries, PowerSeries.coeff_mk, ← pow_add, mem_antidiagonal.mp ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hsum]
  simp only [geomSeries, PowerSeries.coeff_mk]
  ring

private theorem derivative_finset_prod {ι A : Type*} [CommRing A] (s : Finset ι)
    (b f : ι → PowerSeries A) (h : ∀ i ∈ s, PowerSeries.derivative (f i) = b i * f i) :
    PowerSeries.derivative (∏ i ∈ s, f i) = (∑ i ∈ s, b i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.derivative.leibniz, smul_eq_mul,
      smul_eq_mul, h a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]
    ring

private theorem mul_hsymm_eq_sum_psum {A : Type*} [CommRing A] (d n : ℕ) :
    ((n + 1 : ℕ) • MvPolynomial.hsymm (Fin d) A (n + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.psum (Fin d) A (k + 1) * MvPolynomial.hsymm (Fin d) A (n - k) := by
  let H : PowerSeries (MvPolynomial (Fin d) A) :=
    PowerSeries.mk fun m ↦ MvPolynomial.hsymm (Fin d) A m
  let P : PowerSeries (MvPolynomial (Fin d) A) :=
    PowerSeries.mk fun k ↦ MvPolynomial.psum (Fin d) A (k + 1)
  have hH : H = ∏ i : Fin d, geomSeries (MvPolynomial.X i) :=
    TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin d) A
  have hder : PowerSeries.derivative H = P * H := by
    rw [hH, derivative_finset_prod Finset.univ
      (fun i ↦ PowerSeries.C (MvPolynomial.X i) * geomSeries (MvPolynomial.X i))
      (fun i ↦ geomSeries (MvPolynomial.X i))
      (fun i _ ↦ by rw [derivative_geomSeries, mul_assoc])]
    congr 1
    refine PowerSeries.ext fun k ↦ ?_
    rw [map_sum, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk, ← pow_succ']
    rfl
  have hc := congrArg (PowerSeries.coeff n) hder
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [H, P, PowerSeries.coeff_mk] at hc
  rw [nsmul_eq_mul, mul_comm ((n + 1 : ℕ) : MvPolynomial (Fin d) A)]
  push_cast at hc ⊢
  rw [hc]

private theorem mul_stableHsymm_eq_sum_stablePsum (R : Type*) [CommRing R] (n : ℕ) :
    ((n + 1 : ℕ) • DirectSum.of (fun i ↦ stableSymmetricSubmodule R i)
        (n + 1) (stableHsymm R (n + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) (k + 1)
            (stablePsum R k.succ_ne_zero) *
          DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) (n - k)
            (stableHsymm R (n - k)) := by
  refine ext_specialization fun d ↦ ?_
  rw [map_nsmul, specialization_of, coe_stableSymmetricProj_stableHsymm,
    mul_hsymm_eq_sum_psum (A := R) d n, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
    coe_stableSymmetricProj_stableHsymm]

private noncomputable def signedBinomSeries {A : Type*} [CommRing A] (c : ℤ) (u : A) :
    PowerSeries A :=
  if 0 ≤ c then (geomSeries u) ^ c.toNat else (1 - PowerSeries.C u * PowerSeries.X) ^ (-c).toNat

private theorem signedBinomSeries_coeff_zero {A : Type*} [CommRing A] (c : ℤ) (u : A) :
    (signedBinomSeries c u).coeff 0 = 1 := by
  rw [signedBinomSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  split_ifs with hc
  · rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [geomSeries]
  · rw [map_pow, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_pow]

private theorem derivative_signedBinomSeries {A : Type*} [CommRing A] (c : ℤ) (u : A) :
    PowerSeries.derivative (signedBinomSeries c u) =
      ((c : A) • (PowerSeries.C u * geomSeries u)) * signedBinomSeries c u := by
  rw [signedBinomSeries]
  split_ifs with hc
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    simp only [Int.toNat_natCast, Int.cast_natCast, Algebra.smul_def, map_natCast]
    cases m with
    | zero => simp
    | succ k =>
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, derivative_geomSeries, pow_succ']
      push_cast
      ring
  · have hneg : 0 ≤ -c := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hneg
    have hcm : c = -(m : ℤ) := by omega
    rw [hcm, neg_neg, Int.toNat_natCast, Int.cast_neg, Int.cast_natCast, neg_smul,
      Algebra.smul_def, map_natCast]
    cases m with
    | zero => simp
    | succ k =>
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
      have h1 : PowerSeries.derivative (1 - PowerSeries.C u * PowerSeries.X) =
          -PowerSeries.C u := by
        simp [PowerSeries.derivative_C, PowerSeries.derivative_X]
      rw [h1, pow_succ']
      have hinv := one_sub_C_mul_X_mul_geomSeries u
      calc ((k + 1 : ℕ) : PowerSeries A) * (1 - PowerSeries.C u * PowerSeries.X) ^ k *
            -PowerSeries.C u
          = -((k + 1 : ℕ) : PowerSeries A) * PowerSeries.C u *
              ((1 - PowerSeries.C u * PowerSeries.X) * geomSeries u) *
              (1 - PowerSeries.C u * PowerSeries.X) ^ k := by rw [hinv]; ring
        _ = -(↑(k + 1) * (PowerSeries.C u * geomSeries u)) *
              ((1 - PowerSeries.C u * PowerSeries.X) *
                (1 - PowerSeries.C u * PowerSeries.X) ^ k) := by rw [neg_mul]; ring

private theorem map_homogeneousComponent_eq {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (p : MvPolynomial σ R) :
    (p.map φ).homogeneousComponent n = (p.homogeneousComponent n).map φ := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem exists_integral_plethysm_hsymm (n : ℕ) (g : SymmetricFunction ℤ) :
    ∃ h : SymmetricFunction ℤ,
      symBaseChange (Int.castRingHom ℚ) h =
        plethysm ℚ (DirectSum.of _ n (stableHsymm ℚ n))
          (symBaseChange (Int.castRingHom ℚ) g) := by
  classical
  let gQ : SymmetricFunction ℚ := symBaseChange (Int.castRingHom ℚ) g
  let u : SymmetricFunction ℚ := plethysm ℚ (DirectSum.of _ n (stableHsymm ℚ n)) gQ
  have hdeg : ∀ (d : ℕ), ∃ Q : MvPolynomial (Fin d) ℤ,
      specialization ℚ d u = Q.map (Int.castRingHom ℚ) := by
    intro d
    let P : MvPolynomial (Fin d) ℤ := specialization ℤ d g
    let Qseries : PowerSeries (MvPolynomial (Fin d) ℤ) :=
      ∏ s ∈ P.support, signedBinomSeries (P.coeff s) (MvPolynomial.monomial s (1 : ℤ))
    let Bseries : PowerSeries (MvPolynomial (Fin d) ℤ) :=
      ∑ s ∈ P.support, (P.coeff s : MvPolynomial (Fin d) ℤ) •
        (PowerSeries.C (MvPolynomial.monomial s (1 : ℤ)) *
          geomSeries (MvPolynomial.monomial s (1 : ℤ)))
    have hQ_der : PowerSeries.derivative Qseries = Bseries * Qseries :=
      derivative_finset_prod P.support _ _ fun s _ ↦ derivative_signedBinomSeries _ _
    let φ : SymmetricFunction ℚ →ₐ[ℚ] MvPolynomial (Fin d) ℚ :=
      (specialization ℚ d).comp (plethysmRightHom ℚ gQ)
    let F : PowerSeries (MvPolynomial (Fin d) ℚ) :=
      PowerSeries.mk fun m ↦ φ (DirectSum.of _ m (stableHsymm ℚ m))
    let mapIntQ : MvPolynomial (Fin d) ℤ →+* MvPolynomial (Fin d) ℚ :=
      MvPolynomial.map (Int.castRingHom ℚ)
    let BQ : PowerSeries (MvPolynomial (Fin d) ℚ) :=
      PowerSeries.map mapIntQ Bseries
    have hB_coeff : ∀ k : ℕ, BQ.coeff k =
        φ (DirectSum.of _ (k + 1) (stablePsum ℚ k.succ_ne_zero)) := fun k ↦ by
      rw [PowerSeries.coeff_map]
      let k1 : ℕ+ := ⟨k + 1, k.succ_pos⟩
      change mapIntQ (Bseries.coeff k) =
        specialization ℚ d (plethysm ℚ (DirectSum.of _ (k1 : ℕ) (stablePsum ℚ k1.ne_zero)) gQ)
      rw [plethysm_of_stablePsum k1 gQ, specialization_adamsOp, specialization_symBaseChange]
      change mapIntQ (Bseries.coeff k) =
        MvPolynomial.aeval (fun i : Fin d ↦ (MvPolynomial.X i) ^ (k + 1))
          (P.map (Int.castRingHom ℚ))
      have hBc : Bseries.coeff k =
          MvPolynomial.aeval
            (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ (k + 1)) P := by
        dsimp only [Bseries]
        rw [map_sum]
        conv_rhs => rw [P.as_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk,
          MvPolynomial.aeval_monomial, smul_eq_mul, MvPolynomial.algebraMap_eq,
          ← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin d) ℤ), Int.cast_id]
        congr 1
        rw [← pow_succ', MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod,
          ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hBc]
      have hcomm :
          mapIntQ.comp
              (MvPolynomial.aeval (R := ℤ)
                fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ (k + 1)).toRingHom =
            (MvPolynomial.aeval (R := ℚ) fun i : Fin d ↦
                (MvPolynomial.X i : MvPolynomial (Fin d) ℚ) ^ (k + 1)).toRingHom.comp
              mapIntQ :=
        MvPolynomial.ringHom_ext (fun z ↦ by simp [mapIntQ]) (fun i ↦ by simp [mapIntQ])
      exact RingHom.congr_fun hcomm P
    have hF_der : PowerSeries.derivative F = BQ * F := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [F, PowerSeries.coeff_mk, hB_coeff]
      have hrec := congrArg φ (mul_stableHsymm_eq_sum_stablePsum ℚ m)
      rw [map_nsmul, map_sum, nsmul_eq_mul] at hrec
      push_cast at hrec ⊢
      rw [mul_comm _ ((m : MvPolynomial (Fin d) ℚ) + 1), hrec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, mul_comm]
    have hQmap_der :
        PowerSeries.derivative (Qseries.map mapIntQ) = BQ * Qseries.map mapIntQ := by
      refine PowerSeries.ext fun m ↦ ?_
      have hc := congrArg (PowerSeries.coeff m) hQ_der
      rw [PowerSeries.coeff_derivative] at hc ⊢
      have hcast : (m : MvPolynomial (Fin d) ℚ) + 1 =
          mapIntQ ((m : MvPolynomial (Fin d) ℤ) + 1) := by
        simp [mapIntQ]
      rw [PowerSeries.coeff_map, hcast, ← map_mul, hc, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, PowerSeries.coeff_map, PowerSeries.coeff_map]
    have hcoeff_eq : ∀ m : ℕ, F.coeff m = (Qseries.map mapIntQ).coeff m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero =>
          have hQ0 : Qseries.coeff 0 = 1 := by
            dsimp only [Qseries]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
            exact Finset.prod_eq_one fun s _ ↦ by
              rw [← PowerSeries.coeff_zero_eq_constantCoeff]
              exact signedBinomSeries_coeff_zero _ _
          rw [PowerSeries.coeff_map, hQ0, map_one]
          simp [F, stableHsymm_zero, of_stableSymmetricOne]
        | succ k =>
          have h1 := congrArg (PowerSeries.coeff k) hF_der
          have h2 := congrArg (PowerSeries.coeff k) hQmap_der
          rw [PowerSeries.coeff_derivative] at h1 h2
          have hmul : (BQ * F).coeff k = (BQ * Qseries.map mapIntQ).coeff k := by
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [ih (k - i) (by omega)]
          have heq := h1.trans (hmul.trans h2.symm)
          have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
          have hcancel : ∀ A B : MvPolynomial (Fin d) ℚ,
              A * ((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) =
                B * ((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) → A = B := by
            intro A B hAB
            ext e
            have he := congrArg (fun p : MvPolynomial (Fin d) ℚ ↦ p.coeff e) hAB
            rw [show A * ((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) =
                MvPolynomial.C ((k + 1 : ℕ) : ℚ) * A by rw [mul_comm]; rfl,
              show B * ((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) =
                MvPolynomial.C ((k + 1 : ℕ) : ℚ) * B by rw [mul_comm]; rfl,
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at he
            exact mul_left_cancel₀ hk0 he
          exact hcancel _ _ (by simpa using heq)
    refine ⟨Qseries.coeff n, ?_⟩
    simpa [F, φ, mapIntQ] using hcoeff_eq n
  have hcomp : ∀ k : ℕ, ∃ w : stableSymmetricSubmodule ℤ k,
      symBaseChange (Int.castRingHom ℚ) (DirectSum.of _ k w) = DirectSum.of _ k (u k) := by
    intro k
    obtain ⟨Qk, hQk⟩ := hdeg k
    let W : MvPolynomial (Fin k) ℤ := Qk.homogeneousComponent k
    have hW_map : W.map (Int.castRingHom ℚ) =
        (stableSymmetricProj ℚ k k (u k) : MvPolynomial (Fin k) ℚ) := by
      have hspec : (specialization ℚ k u).homogeneousComponent k =
          (stableSymmetricProj ℚ k k (u k) : MvPolynomial (Fin k) ℚ) :=
        homogeneousComponent_specialization k k u
      rw [← hspec, hQk, map_homogeneousComponent_eq]
    have hW_symm : W.IsSymmetric := fun σ ↦ by
      refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
      rw [MvPolynomial.map_rename, hW_map]
      exact (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).1 σ
    have hW_hom : W.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k Qk
    let w : stableSymmetricSubmodule ℤ k :=
      (stableSymmetricProjEquiv ℤ (le_refl k)).symm
        ⟨W, mem_symmetricHomogeneousSubmodule.mpr ⟨hW_symm, hW_hom⟩⟩
    refine ⟨w, ?_⟩
    rw [symBaseChange_of]
    set v : stableSymmetricSubmodule ℚ k :=
      ∑ μ : k.Partition, (Int.castRingHom ℚ ((stableSchurBasis ℤ k).repr w μ)) • stableSchur ℚ μ
    congr 1
    refine (stableSymmetricProjEquiv ℚ (le_refl k)).injective (Subtype.ext ?_)
    have hv_spec : (stableSymmetricProjEquiv ℚ (le_refl k) v : MvPolynomial (Fin k) ℚ) =
        (specialization ℚ k (symBaseChange (Int.castRingHom ℚ) (DirectSum.of _ k w))) := by
      rw [symBaseChange_of, specialization_of, stableSymmetricProjEquiv_apply]
    rw [hv_spec, specialization_symBaseChange, specialization_of]
    have hw_eq : (stableSymmetricProj ℤ k k w : MvPolynomial (Fin k) ℤ) = W := by
      have h := congrArg Subtype.val
        ((stableSymmetricProjEquiv ℤ (le_refl k)).apply_symm_apply
          ⟨W, mem_symmetricHomogeneousSubmodule.mpr ⟨hW_symm, hW_hom⟩⟩)
      rw [stableSymmetricProjEquiv_apply] at h
      exact h
    rw [hw_eq, hW_map, stableSymmetricProjEquiv_apply]
  choose w hw using hcomp
  refine ⟨∑ k ∈ u.support, DirectSum.of _ k (w k), ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun k _ ↦ hw k).trans (DirectSum.sum_support_of u)

/-- **$\mathbb{Z}$-integrality of plethysm**: for any $f, g \in \Lambda_{\mathbb{Z}}$, their
rational plethysm $f_{\mathbb{Q}}[g_{\mathbb{Q}}]$ lies in the image of $\Lambda_{\mathbb{Z}}
\hookrightarrow \Lambda_{\mathbb{Q}}$ under `symBaseChange (Int.castRingHom ℚ)`. -/
theorem exists_integral_plethysm (f g : SymmetricFunction ℤ) :
    ∃ h : SymmetricFunction ℤ,
      symBaseChange (Int.castRingHom ℚ) h =
        plethysm ℚ (symBaseChange (Int.castRingHom ℚ) f)
          (symBaseChange (Int.castRingHom ℚ) g) := by
  obtain ⟨p, rfl⟩ := (hsymmAlgEquiv ℤ).surjective f
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap ℤ (SymmetricFunction ℤ) a, ?_⟩
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, symBaseChange_algebraMap]
    exact ((plethysmRightHom ℚ (symBaseChange (Int.castRingHom ℚ) g)).commutes
      ((Int.castRingHom ℚ) a)).symm
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨h₁, hh₁⟩ := hp₁
    obtain ⟨h₂, hh₂⟩ := hp₂
    refine ⟨h₁ + h₂, ?_⟩
    rw [map_add, map_add, map_add, plethysm_add_left, hh₁, hh₂]
  | mul_X p r hp =>
    obtain ⟨h₁, hh₁⟩ := hp
    obtain ⟨h₂, hh₂⟩ := exists_integral_plethysm_hsymm (r + 1) g
    refine ⟨h₁ * h₂, ?_⟩
    rw [map_mul, map_mul, map_mul, hsymmAlgEquiv_apply (R := ℤ) (MvPolynomial.X r),
      hsymmAlgHom_X, symBaseChange_of_stableHsymm, plethysm_mul_left, hh₁, hh₂]

end IntegralPlethysm

end CompletedPlethysm

end TauCeti.SymmetricFunction
