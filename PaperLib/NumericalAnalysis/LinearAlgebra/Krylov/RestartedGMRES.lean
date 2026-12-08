module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Restarted GMRES($m$), Low-Rank Identity Termination, and Perturbation Contraction

Extends `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES` with concrete restarted
GMRES($m$) iterates, abstract minimal-residual sequence predicates, low-rank identity termination,
restarted Elman contraction (including the real symmetric-part eigenvalue bridge),
identity-perturbation contraction bounds for $\|A - I\|_{2 \to 2} \le \delta < 1$, and `Fin 2`
non-vacuity, non-tautology, and sharpness witnesses.

## Main declarations

- **Restarted iterates & predicates**: `Matrix.gmresCycleIterate`, `Matrix.restartedGmresIterate`,
  `Matrix.restartedGmresIterate_eq_gmresIterate_of_lt`,
  `Matrix.restartedGmresIterate_eq_gmresIterate_of_le`,
  `Matrix.restartedGmresIterate_mul_eq_cycle`, `Matrix.restartedGmresIterate_add_mul`,
  `Matrix.IsGMRESSeq`, `Matrix.IsRestartedGMRESSeq`, `Matrix.isGMRESSeq_gmresIterate`,
  `Matrix.isRestartedGMRESSeq_restartedGmresIterate`,
  `Matrix.IsGMRESSeq.norm_residual_eq_gmresIterate`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_add_mul_eq_gmresIterate`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_cycle_le`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le_initial`.
- **Low-rank identity termination**: `Matrix.natDegree_minpoly_le_rank_sub_smul_add_one`,
  `Matrix.natDegree_minpoly_le_rank_sub_one_add_one`, `Matrix.eval_zero_minpoly_ne_zero_of_isUnit`,
  `Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_natDegree_minpoly_le`,
  `Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_rank_sub_one_add_one_le`,
  `Matrix.IsGMRESSeq.sub_toEuclideanLin_eq_zero_of_natDegree_minpoly_le`,
  `Matrix.IsGMRESSeq.sub_toEuclideanLin_eq_zero_of_rank_sub_one_add_one_le`.
- **Elman contraction & symmetric-part bridge**: `Matrix.isStrictlyAccretive_of_re_inner_ge`,
  `Matrix.isUnit_of_re_inner_ge`, `Matrix.IsGMRESSeq.norm_residual_le_of_re_inner_ge`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le_of_re_inner_ge`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le_rpow_of_re_inner_ge`,
  `Matrix.norm_sub_restartedGmresIterate_le_of_re_inner_ge`,
  `Matrix.norm_sub_restartedGmresIterate_le_rpow_of_re_inner_ge`,
  `Matrix.symmPart_minEigenvalue_mul_norm_sq_le`, `Matrix.isUnit_of_posDef_symmPart`,
  `Matrix.IsGMRESSeq.norm_residual_le_of_posDef_symmPart`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le_of_posDef_symmPart`,
  `Matrix.norm_sub_gmresIterate_le_of_posDef_symmPart`,
  `Matrix.norm_sub_restartedGmresIterate_le_of_posDef_symmPart`.
- **Identity-perturbation contraction & witnesses**: `Matrix.sqrt_one_sub_sq_div_sq_eq`,
  `Matrix.two_mul_sqrt_div_one_add_lt_one`, `Matrix.sqrt_one_sub_div_le_two_mul_sqrt_div`,
  `Matrix.one_sub_mul_sq_le_re_inner_of_l2_opNorm_sub_one_le`,
  `Matrix.l2_opNorm_le_one_add_of_sub_one_le`,
  `Matrix.IsGMRESSeq.norm_residual_le_of_l2_opNorm_sub_one_le`,
  `Matrix.IsRestartedGMRESSeq.norm_residual_le_of_l2_opNorm_sub_one_le`,
  `Matrix.norm_sub_gmresIterate_le_of_l2_opNorm_sub_one_le`,
  `Matrix.norm_sub_restartedGmresIterate_le_of_l2_opNorm_sub_one_le`,
  `Matrix.exists_restartedGmres_identity_perturbation_fin_two`,
  `Matrix.exists_isGMRESSeq_and_not_fin_two`,
  `Matrix.exists_l2_opNorm_sub_one_eq_one_not_isUnit_fin_two`.
-/

public section

open Polynomial

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Concrete Restarted GMRES($m$) Iterates -/

section RestartedDefs
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
variable (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)

/-- The $q$-th cycle iterate of restarted GMRES($m$), applying $m$-step GMRES $q$ times. -/
noncomputable def gmresCycleIterate (m q : ℕ) : EuclideanSpace 𝕜 I :=
  (fun x ↦ A.gmresIterate b x m)^[q] x₀

/-- Definitional expansion of `Matrix.gmresCycleIterate`. -/
theorem gmresCycleIterate_def (m q : ℕ) :
    A.gmresCycleIterate b x₀ m q = (fun x ↦ A.gmresIterate b x m)^[q] x₀ := by rfl

/-- Zero cycles of restarted GMRES($m$) leave `x₀` unchanged. -/
@[simp, grind =] theorem gmresCycleIterate_zero (m : ℕ) :
    A.gmresCycleIterate b x₀ m 0 = x₀ := by rfl

/-- Advancing one cycle applies `m` steps of `Matrix.gmresIterate`. -/
@[simp, grind =] theorem gmresCycleIterate_succ (m q : ℕ) :
    A.gmresCycleIterate b x₀ m (q + 1) = A.gmresIterate b (A.gmresCycleIterate b x₀ m q) m :=
  Function.iterate_succ_apply' (fun x ↦ A.gmresIterate b x m) q x₀

/-- One cycle of restarted GMRES($m$) equals `A.gmresIterate b x₀ m`. -/
theorem gmresCycleIterate_one (m : ℕ) : A.gmresCycleIterate b x₀ m 1 = A.gmresIterate b x₀ m := by
  rfl

/-- Degenerate `0`-step cycles leave `x₀` unchanged. -/
@[simp, grind =] theorem gmresCycleIterate_zero_restart (q : ℕ) :
    A.gmresCycleIterate b x₀ 0 q = x₀ := by
  induction q with
  | zero => rfl
  | succ q ih => rw [gmresCycleIterate_succ, ih, gmresIterate_zero]

/-- Cycle additivity for `Matrix.gmresCycleIterate`. -/
theorem gmresCycleIterate_add (m q₁ q₂ : ℕ) :
    A.gmresCycleIterate b x₀ m (q₁ + q₂) =
      A.gmresCycleIterate b (A.gmresCycleIterate b x₀ m q₁) m q₂ := by
  rw [gmresCycleIterate_def, gmresCycleIterate_def, gmresCycleIterate_def, Nat.add_comm,
    Function.iterate_add_apply]

/-- The $k$-th iterate of restarted GMRES($m$) for $A x = b$ from $x_0$: for $m \ge 1$ with
$k = q m + r$ ($0 \le r < m$), run $q$ full $m$-step cycles then $r$ GMRES steps; for $m = 0$,
return $x_0$. -/
noncomputable def restartedGmresIterate (m k : ℕ) : EuclideanSpace 𝕜 I :=
  if m = 0 then x₀ else A.gmresIterate b (A.gmresCycleIterate b x₀ m (k / m)) (k % m)

/-- Definitional expansion of `Matrix.restartedGmresIterate`. -/
theorem restartedGmresIterate_def (m k : ℕ) :
    A.restartedGmresIterate b x₀ m k =
      if m = 0 then x₀ else A.gmresIterate b (A.gmresCycleIterate b x₀ m (k / m)) (k % m) := by rfl

/-- Step `0` of restarted GMRES($m$) equals `x₀`. -/
@[simp, grind =] theorem restartedGmresIterate_zero (m : ℕ) :
    A.restartedGmresIterate b x₀ m 0 = x₀ := by
  rw [restartedGmresIterate_def]; split_ifs <;> simp

/-- Degenerate restart length `m = 0` leaves every iterate at `x₀`. -/
@[simp, grind =] theorem restartedGmresIterate_zero_restart (k : ℕ) :
    A.restartedGmresIterate b x₀ 0 k = x₀ := by
  simp only [restartedGmresIterate_def, ↓reduceIte]

/-- Before the first restart ($k < m$), restarted GMRES($m$) agrees with full GMRES. -/
theorem restartedGmresIterate_eq_gmresIterate_of_lt {m k : ℕ} (hk : k < m) :
    A.restartedGmresIterate b x₀ m k = A.gmresIterate b x₀ k := by
  have hm0 : m ≠ 0 := by omega
  simp only [restartedGmresIterate_def, hm0, ↓reduceIte, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk,
    gmresCycleIterate_zero]

/-- Through the end of the first cycle ($k \le m$), restarted GMRES($m$) agrees with full GMRES. -/
theorem restartedGmresIterate_eq_gmresIterate_of_le {m k : ℕ} (hk : k ≤ m) :
    A.restartedGmresIterate b x₀ m k = A.gmresIterate b x₀ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [Nat.eq_zero_of_le_zero hk, restartedGmresIterate_zero, gmresIterate_zero]
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · exact restartedGmresIterate_eq_gmresIterate_of_lt A b x₀ hlt
    · simp only [restartedGmresIterate_def, hmpos.ne', ↓reduceIte, Nat.div_self hmpos, Nat.mod_self,
        gmresIterate_zero, gmresCycleIterate_one]

/-- At cycle boundaries $k = q m$, `restartedGmresIterate` equals `gmresCycleIterate`. -/
theorem restartedGmresIterate_mul_eq_cycle (m q : ℕ) :
    A.restartedGmresIterate b x₀ m (q * m) = A.gmresCycleIterate b x₀ m q := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · simp only [restartedGmresIterate_def, hmpos.ne', ↓reduceIte, Nat.mul_div_cancel q hmpos,
      Nat.mul_mod_left, gmresIterate_zero]

/-- Within any cycle $q$ ($0 \le r \le m$), step $q m + r$ of restarted GMRES($m$) is the $r$-th
GMRES iterate starting from step $q m$. -/
theorem restartedGmresIterate_add_mul {m : ℕ} (q r : ℕ) (hr : r ≤ m) :
    A.restartedGmresIterate b x₀ m (q * m + r) =
      A.gmresIterate b (A.restartedGmresIterate b x₀ m (q * m)) r := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [Nat.eq_zero_of_le_zero hr]; simp
  · rw [restartedGmresIterate_mul_eq_cycle A b x₀ m q]
    rcases lt_or_eq_of_le hr with hlt | heq
    · have hdiv : (q * m + r) / m = q := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt hlt,
          Nat.zero_add]
      have hmod : (q * m + r) % m = r := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      simp only [restartedGmresIterate_def, hmpos.ne', ↓reduceIte, hdiv, hmod]
    · subst heq
      rw [show q * r + r = (q + 1) * r by ring,
        restartedGmresIterate_mul_eq_cycle A b x₀ r (q + 1), gmresCycleIterate_succ]
end RestartedDefs

/-! ### Abstract Minimal-Residual Sequence Predicates -/

section AbstractGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Predicate characterizing an arbitrary full GMRES iterate sequence `x` for `A x = b` from `x₀`:
`x 0 = x₀`, and each `x k` lies in $x_0 + \mathcal{K}_k(A, b - A x_0)$ minimizing
$\|b - A y\|_2$. -/
def IsGMRESSeq (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (x : ℕ → EuclideanSpace 𝕜 I) : Prop :=
  x 0 = x₀ ∧ ∀ k : ℕ,
    x k - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ∧
    ∀ y : EuclideanSpace 𝕜 I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
      ‖b - A.toEuclideanLin (x k)‖ ≤ ‖b - A.toEuclideanLin y‖

/-- Definitional expansion of `Matrix.IsGMRESSeq`. -/
theorem isGMRESSeq_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (x : ℕ → EuclideanSpace 𝕜 I) :
    A.IsGMRESSeq b x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ,
        x k - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ∧
        ∀ y, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
          ‖b - A.toEuclideanLin (x k)‖ ≤ ‖b - A.toEuclideanLin y‖ := by rfl

/-- Characterization of `Matrix.IsGMRESSeq`. -/
@[simp, grind =] theorem isGMRESSeq_iff {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {x : ℕ → EuclideanSpace 𝕜 I} :
    A.IsGMRESSeq b x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ,
        x k - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ∧
        ∀ y, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
          ‖b - A.toEuclideanLin (x k)‖ ≤ ‖b - A.toEuclideanLin y‖ := by rfl

/-- Predicate characterizing an arbitrary restarted GMRES($m$) sequence `x` for `A x = b` from
`x₀`: `x 0 = x₀`, and for every cycle $q$ and step $r \le m$, `x (q * m + r)` lies in
$x_{q m} + \mathcal{K}_r(A, b - A x_{q m})$ and minimizes $\|b - A y\|_2$ over it. -/
def IsRestartedGMRESSeq (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (x : ℕ → EuclideanSpace 𝕜 I) : Prop :=
  x 0 = x₀ ∧ ∀ q r : ℕ, r ≤ m →
    x (q * m + r) - x (q * m) ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r ∧
    ∀ y, y - x (q * m) ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r →
      ‖b - A.toEuclideanLin (x (q * m + r))‖ ≤ ‖b - A.toEuclideanLin y‖

/-- Definitional expansion of `Matrix.IsRestartedGMRESSeq`. -/
theorem isRestartedGMRESSeq_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (x : ℕ → EuclideanSpace 𝕜 I) :
    A.IsRestartedGMRESSeq b x₀ m x ↔
      x 0 = x₀ ∧ ∀ q r : ℕ, r ≤ m →
        x (q * m + r) - x (q * m) ∈
          Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r ∧
        ∀ y, y - x (q * m) ∈
            Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r →
          ‖b - A.toEuclideanLin (x (q * m + r))‖ ≤ ‖b - A.toEuclideanLin y‖ := by rfl

/-- Characterization of `Matrix.IsRestartedGMRESSeq`. -/
@[simp, grind =] theorem isRestartedGMRESSeq_iff {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {m : ℕ} {x : ℕ → EuclideanSpace 𝕜 I} :
    A.IsRestartedGMRESSeq b x₀ m x ↔
      x 0 = x₀ ∧ ∀ q r : ℕ, r ≤ m →
        x (q * m + r) - x (q * m) ∈
          Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r ∧
        ∀ y, y - x (q * m) ∈
            Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin (x (q * m))) r →
          ‖b - A.toEuclideanLin (x (q * m + r))‖ ≤ ‖b - A.toEuclideanLin y‖ := by rfl

/-- When `IsUnit A`, `A.gmresIterate b x₀` satisfies `IsGMRESSeq`. -/
theorem isGMRESSeq_gmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) :
    A.IsGMRESSeq b x₀ (A.gmresIterate b x₀) :=
  ⟨gmresIterate_zero A b x₀, fun k ↦
    ⟨gmresIterate_sub_mem_krylovSubspace hA b x₀ k,
      fun y hy ↦ (isLeast_norm_sub_gmresIterate hA b x₀ k).2 ⟨y, hy, rfl⟩⟩⟩

/-- When `IsUnit A`, `A.restartedGmresIterate b x₀ m` satisfies `IsRestartedGMRESSeq` for all
`m : ℕ`. -/
theorem isRestartedGMRESSeq_restartedGmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    A.IsRestartedGMRESSeq b x₀ m (A.restartedGmresIterate b x₀ m) := by
  refine ⟨restartedGmresIterate_zero A b x₀ m, fun q r hr ↦ ?_⟩
  rw [restartedGmresIterate_add_mul A b x₀ q r hr]
  exact ⟨gmresIterate_sub_mem_krylovSubspace hA b _ r,
    fun y hy ↦ (isLeast_norm_sub_gmresIterate hA b _ r).2 ⟨y, hy, rfl⟩⟩

/-- Residual norms of any `IsGMRESSeq` are monotonically nonincreasing in `k`. -/
theorem IsGMRESSeq.antitone_norm_residual {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {x : ℕ → EuclideanSpace 𝕜 I} (hx : A.IsGMRESSeq b x₀ x) :
    Antitone (fun k ↦ ‖b - A.toEuclideanLin (x k)‖) := fun _ _ hle ↦
  (hx.2 _).2 _ (Module.End.krylovSubspace_mono _ _ hle (hx.2 _).1)

/-- For invertible `A`, every `IsGMRESSeq` attains the same residual norm as `gmresIterate`. -/
theorem IsGMRESSeq.norm_residual_eq_gmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I} (hx : A.IsGMRESSeq b x₀ x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ = ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ :=
  le_antisymm
    ((hx.2 k).2 (A.gmresIterate b x₀ k) (gmresIterate_sub_mem_krylovSubspace hA b x₀ k))
    ((isLeast_norm_sub_gmresIterate hA b x₀ k).2 ⟨x k, (hx.2 k).1, rfl⟩)

/-- For invertible `A`, within cycle `q` and step `r ≤ m`, any `IsRestartedGMRESSeq` attains the
same residual norm as `r` steps of `gmresIterate` starting from `x (q * m)`. -/
theorem IsRestartedGMRESSeq.norm_residual_add_mul_eq_gmresIterate {A : Matrix I I 𝕜}
    (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsRestartedGMRESSeq b x₀ m x) (q r : ℕ) (hr : r ≤ m) :
    ‖b - A.toEuclideanLin (x (q * m + r))‖ =
      ‖b - A.toEuclideanLin (A.gmresIterate b (x (q * m)) r)‖ :=
  le_antisymm
    ((hx.2 q r hr).2 _ (gmresIterate_sub_mem_krylovSubspace hA b (x (q * m)) r))
    ((isLeast_norm_sub_gmresIterate hA b (x (q * m)) r).2 ⟨x (q * m + r), (hx.2 q r hr).1, rfl⟩)

/-- Cycle-level geometric contraction for any `IsRestartedGMRESSeq` from a uniform `gmresIterate`
contraction factor `ρ ≥ 0`. -/
theorem IsRestartedGMRESSeq.norm_residual_cycle_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsRestartedGMRESSeq b x₀ m x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ z k, ‖b - A.toEuclideanLin (A.gmresIterate b z k)‖ ≤
      ρ ^ k * ‖b - A.toEuclideanLin z‖) (q : ℕ) :
    ‖b - A.toEuclideanLin (x (q * m))‖ ≤ ρ ^ (q * m) * ‖b - A.toEuclideanLin x₀‖ := by
  induction q with
  | zero => simp [hx.1]
  | succ q ih =>
    rw [show (q + 1) * m = q * m + m by ring,
      hx.norm_residual_add_mul_eq_gmresIterate hA q m le_rfl]
    calc ‖b - A.toEuclideanLin (A.gmresIterate b (x (q * m)) m)‖
        ≤ ρ ^ m * ‖b - A.toEuclideanLin (x (q * m))‖ := hstep _ m
      _ ≤ ρ ^ m * (ρ ^ (q * m) * ‖b - A.toEuclideanLin x₀‖) :=
          mul_le_mul_of_nonneg_left ih (pow_nonneg hρ m)
      _ = ρ ^ (q * m + m) * ‖b - A.toEuclideanLin x₀‖ := by rw [← mul_assoc, ← pow_add, add_comm m]

/-- Step-level geometric contraction for any `IsRestartedGMRESSeq` with restart length `m ≥ 1`. -/
theorem IsRestartedGMRESSeq.norm_residual_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} (hm : 1 ≤ m) {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsRestartedGMRESSeq b x₀ m x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ z k, ‖b - A.toEuclideanLin (A.gmresIterate b z k)‖ ≤
      ρ ^ k * ‖b - A.toEuclideanLin z‖) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤ ρ ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  have hr : k % m ≤ m := (Nat.mod_lt k hm).le
  have hqr : k / m * m + k % m = k := by simpa only [mul_comm] using Nat.div_add_mod k m
  rw [← hqr, hx.norm_residual_add_mul_eq_gmresIterate hA (k / m) (k % m) hr]
  calc ‖b - A.toEuclideanLin (A.gmresIterate b (x (k / m * m)) (k % m))‖
      ≤ ρ ^ (k % m) * ‖b - A.toEuclideanLin (x (k / m * m))‖ := hstep _ (k % m)
    _ ≤ ρ ^ (k % m) * (ρ ^ (k / m * m) * ‖b - A.toEuclideanLin x₀‖) :=
        mul_le_mul_of_nonneg_left (hx.norm_residual_cycle_le hA hρ hstep (k / m))
          (pow_nonneg hρ (k % m))
    _ = ρ ^ (k / m * m + k % m) * ‖b - A.toEuclideanLin x₀‖ := by
        rw [← mul_assoc, ← pow_add, add_comm (k % m)]

/-- Residual norm non-increase for any `IsRestartedGMRESSeq` with `1 ≤ m` (no invertibility
hypothesis needed). -/
theorem IsRestartedGMRESSeq.norm_residual_le_initial {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {m : ℕ} (hm : 1 ≤ m) {x : ℕ → EuclideanSpace 𝕜 I} (hx : A.IsRestartedGMRESSeq b x₀ m x)
    (k : ℕ) : ‖b - A.toEuclideanLin (x k)‖ ≤ ‖b - A.toEuclideanLin x₀‖ := by
  have hcyc : ∀ q : ℕ, ‖b - A.toEuclideanLin (x (q * m))‖ ≤ ‖b - A.toEuclideanLin x₀‖ := fun q ↦ by
    induction q with
    | zero => simp [hx.1]
    | succ q ih =>
      rw [show (q + 1) * m = q * m + m by ring]
      exact ((hx.2 q m le_rfl).2 (x (q * m)) (by simp)).trans ih
  have hr : k % m ≤ m := (Nat.mod_lt k hm).le
  have hqr : k / m * m + k % m = k := by simpa only [mul_comm] using Nat.div_add_mod k m
  rw [← hqr]; exact ((hx.2 (k / m) (k % m) hr).2 (x (k / m * m)) (by simp)).trans (hcyc (k / m))
end AbstractGMRES

/-! ### Low-Rank Perturbation Minimal Polynomial and Finite GMRES Termination -/

section LowRankTermination

private lemma aeval_restrict_val {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} {f : Module.End K V} (hf : ∀ x ∈ W, f x ∈ W) (p : K[X]) (w : W) :
    ((aeval (f.restrict hf) p w : W) : V) = aeval f p (w : V) := by
  have hpow : ∀ n : ℕ, (((f.restrict hf ^ n) w : W) : V) = (f ^ n) (w : V) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg f ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, hpow n]

/-- Over any field $K$ and any scalar $c \in K$, the minimal polynomial of $A \in M_{I \times I}(K)$
has degree at most $\mathrm{rank}(A - c I) + 1$. -/
theorem natDegree_minpoly_le_rank_sub_smul_add_one {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] (A : Matrix I I K) (c : K) :
    (minpoly K A).natDegree ≤ (A - c • (1 : Matrix I I K)).rank + 1 := by
  let W : Submodule K (I → K) := LinearMap.range (A - c • (1 : Matrix I I K)).mulVecLin
  have hW : ∀ x ∈ W, A.mulVecLin x ∈ W := by
    rintro _ ⟨v, rfl⟩; refine ⟨A.mulVecLin v, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec]; congr 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  let fW : Module.End K W := A.mulVecLin.restrict hW
  let q : K[X] := fW.charpoly
  have hkill_lin : aeval A.mulVecLin (q * (X - C c)) = 0 := LinearMap.ext fun v ↦ by
    rw [map_mul, mul_apply_eq_comp, LinearMap.zero_apply]
    have hmem : (aeval A.mulVecLin (X - C c)) v ∈ W := ⟨v, by
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, mulVecLin_apply, smul_mulVec, one_mulVec]⟩
    have hval := aeval_restrict_val hW q ⟨(aeval A.mulVecLin (X - C c)) v, hmem⟩
    rw [← hval, LinearMap.aeval_self_charpoly fW, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have hdvd : minpoly K A ∣ q * (X - C c) := by
    rw [← Matrix.minpoly_toLin' A]; exact minpoly.dvd K A.toLin' hkill_lin
  have hmon : (q * (X - C c)).Monic := fW.charpoly_monic.mul (monic_X_sub_C c)
  calc (minpoly K A).natDegree ≤ (q * (X - C c)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
    _ = q.natDegree + (X - C c).natDegree :=
        Polynomial.natDegree_mul fW.charpoly_monic.ne_zero (monic_X_sub_C c).ne_zero
    _ = (A - c • (1 : Matrix I I K)).rank + 1 := by
        rw [fW.charpoly_natDegree, natDegree_X_sub_C]; rfl

/-- Over any field $K$, the minimal polynomial of $A \in M_{I \times I}(K)$ satisfies
$\deg(\mu_A) \le \mathrm{rank}(A - I) + 1$. -/
theorem natDegree_minpoly_le_rank_sub_one_add_one {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] (A : Matrix I I K) : (minpoly K A).natDegree ≤ (A - 1).rank + 1 := by
  simpa using natDegree_minpoly_le_rank_sub_smul_add_one A 1

/-- For an invertible matrix $A \in M_{I \times I}(K)$ over a field $K$, $\mu_A(0) \ne 0$. -/
theorem eval_zero_minpoly_ne_zero_of_isUnit {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {A : Matrix I I K} (hA : IsUnit A) : (minpoly K A).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, ← Matrix.minpoly_toLin' A]
  exact LinearMap.minpoly_coeff_zero_of_injective (mulVec_injective_iff_isUnit.mpr hA)

section GMRESLowRank
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Finite termination of GMRES at `(minpoly 𝕜 A).natDegree`: if `IsUnit A` and
`(minpoly 𝕜 A).natDegree ≤ k`, then `b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0`. -/
theorem sub_toEuclideanLin_gmresIterate_eq_zero_of_natDegree_minpoly_le {A : Matrix I I 𝕜}
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : (minpoly 𝕜 A).natDegree ≤ k) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 := by
  let μ : 𝕜[X] := minpoly 𝕜 A
  have hc0 : μ.eval 0 ≠ 0 := eval_zero_minpoly_ne_zero_of_isUnit hA
  let p : 𝕜[X] := C (μ.eval 0)⁻¹ * μ
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k := Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hk)),
      by simp [p, inv_mul_cancel₀ hc0]⟩
  have hle : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p)
        (b - A.toEuclideanLin x₀)‖ :=
    (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨p, hp_mem, rfl⟩
  rw [aeval_toEuclideanLin_eq, show aeval A p = 0 by simp [p, μ, minpoly.aeval 𝕜 A], map_zero,
    LinearMap.zero_apply, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Finite termination of GMRES for low-rank perturbations of the identity: if `IsUnit A` and
`(A - 1).rank + 1 ≤ k`, then `b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0`. -/
theorem sub_toEuclideanLin_gmresIterate_eq_zero_of_rank_sub_one_add_one_le {A : Matrix I I 𝕜}
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : (A - 1).rank + 1 ≤ k) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 :=
  sub_toEuclideanLin_gmresIterate_eq_zero_of_natDegree_minpoly_le hA b x₀
    ((natDegree_minpoly_le_rank_sub_one_add_one A).trans hk)

/-- Abstract `IsGMRESSeq` finite termination at `(minpoly 𝕜 A).natDegree`. -/
theorem IsGMRESSeq.sub_toEuclideanLin_eq_zero_of_natDegree_minpoly_le {A : Matrix I I 𝕜}
    (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsGMRESSeq b x₀ x) {k : ℕ} (hk : (minpoly 𝕜 A).natDegree ≤ k) :
    b - A.toEuclideanLin (x k) = 0 :=
  norm_eq_zero.mp (by
    rw [hx.norm_residual_eq_gmresIterate hA k,
      sub_toEuclideanLin_gmresIterate_eq_zero_of_natDegree_minpoly_le hA b x₀ hk, norm_zero])

/-- Abstract `IsGMRESSeq` finite termination in at most `(A - 1).rank + 1` steps. -/
theorem IsGMRESSeq.sub_toEuclideanLin_eq_zero_of_rank_sub_one_add_one_le {A : Matrix I I 𝕜}
    (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsGMRESSeq b x₀ x) {k : ℕ} (hk : (A - 1).rank + 1 ≤ k) :
    b - A.toEuclideanLin (x k) = 0 :=
  hx.sub_toEuclideanLin_eq_zero_of_natDegree_minpoly_le hA
    ((natDegree_minpoly_le_rank_sub_one_add_one A).trans hk)
end GMRESLowRank
end LowRankTermination

/-! ### Elman Contraction for Restarted GMRES($m$) and Symmetric-Part Bridge -/

section ElmanRestarted
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Uniform positive coercivity `ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜` (`0 < ν`) implies
`A.IsStrictlyAccretive`. -/
theorem isStrictlyAccretive_of_re_inner_ge {A : Matrix I I 𝕜} {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜) :
    A.IsStrictlyAccretive :=
  isStrictlyAccretive_iff.mpr fun v hv ↦
    (mul_pos hν (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hacc v)

/-- Uniform positive coercivity `ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜` (`0 < ν`) implies
`IsUnit A`. -/
theorem isUnit_of_re_inner_ge {A : Matrix I I 𝕜} {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜) :
    IsUnit A :=
  (isStrictlyAccretive_of_re_inner_ge hν hacc).isUnit

/-- Elman contraction for any abstract full GMRES sequence `IsGMRESSeq`. -/
theorem IsGMRESSeq.norm_residual_le_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜} {ν : ℝ}
    (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    {b x₀ : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I} (hx : A.IsGMRESSeq b x₀ x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  have hA : IsUnit A := isUnit_of_re_inner_ge hν hacc
  rw [hx.norm_residual_eq_gmresIterate hA k]
  exact (le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hA hν hacc b x₀ k).2

/-- **Elman contraction for restarted GMRES($m$) (abstract sequence form)** ($m \ge 1$). -/
theorem IsRestartedGMRESSeq.norm_residual_le_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} (hm : 1 ≤ m) {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsRestartedGMRESSeq b x₀ m x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  have hA : IsUnit A := isUnit_of_re_inner_ge hν hacc
  exact hx.norm_residual_le hA hm (Real.sqrt_nonneg _)
    (fun z j ↦ (le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hA hν hacc b z j).2) k

/-- Real-power `(1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2)` form of Elman's contraction for any
`IsRestartedGMRESSeq`. -/
theorem IsRestartedGMRESSeq.norm_residual_le_rpow_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} (hm : 1 ≤ m) {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsRestartedGMRESSeq b x₀ m x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      (1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) * ‖b - A.toEuclideanLin x₀‖ := by
  have hA : IsUnit A := isUnit_of_re_inner_ge hν hacc
  have hν_le : ν ≤ ‖A‖ :=
    (le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hA hν hacc b x₀ 0).1
  have hA_pos : 0 < ‖A‖ := hν.trans_le hν_le
  have hnn : 0 ≤ 1 - ν ^ 2 / ‖A‖ ^ 2 := by
    rw [sub_nonneg, div_le_one (pow_pos hA_pos 2)]
    exact sq_le_sq.mpr (by rwa [abs_of_pos hν, abs_of_pos hA_pos])
  rw [← show Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k = (1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_eq_div]]
  exact hx.norm_residual_le_of_re_inner_ge hν hacc hm k

/-- **Elman contraction for concrete restarted GMRES($m$)** ($m \ge 1$). -/
theorem norm_sub_restartedGmresIterate_le_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.restartedGmresIterate b x₀ m k)‖ ≤
      Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖ :=
  (isRestartedGMRESSeq_restartedGmresIterate (isUnit_of_re_inner_ge hν hacc) b x₀
    m).norm_residual_le_of_re_inner_ge hν hacc hm k

/-- Real-power `(1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2)` form of Elman's contraction for concrete
restarted GMRES($m$). -/
theorem norm_sub_restartedGmresIterate_le_rpow_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.restartedGmresIterate b x₀ m k)‖ ≤
      (1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) * ‖b - A.toEuclideanLin x₀‖ :=
  (isRestartedGMRESSeq_restartedGmresIterate (isUnit_of_re_inner_ge hν hacc) b x₀
    m).norm_residual_le_rpow_of_re_inner_ge hν hacc hm k
end ElmanRestarted

section RealSymmPartBridge
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_toEuclideanLin_symmPart_real (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    inner ℝ v (A.toEuclideanLin v) = dotProduct v.ofLp (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v.ofLp) := by
  have hre : inner ℝ v (A.toEuclideanLin v) =
      inner ℝ v (((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin v) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using A.re_inner_hermitianPart v
  rw [hre, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, toLpLin_apply]

/-- For a real matrix $A$ with symmetric part $H = \frac{1}{2}(A + A^{\top})$, the Rayleigh
lower bound $\lambda_{\min}(H) \|v\|_2^2 \le \langle v, A v \rangle$ holds for every $v$. -/
theorem symmPart_minEigenvalue_mul_norm_sq_le {A : Matrix I I ℝ}
    (hS : ((1 / 2 : ℝ) • (A + Aᵀ)).IsSymm) (v : EuclideanSpace ℝ I) :
    hS.minEigenvalue * ‖v‖ ^ 2 ≤ inner ℝ v (A.toEuclideanLin v) := by
  rw [inner_toEuclideanLin_symmPart_real, EuclideanSpace.real_norm_sq_eq,
    show ∑ i, v.ofLp i ^ 2 = dotProduct v.ofLp v.ofLp by simp [dotProduct, sq]]
  exact hS.minEigenvalue_mul_dotProduct_le v.ofLp

/-- If $\frac{1}{2}(A + A^{\top})$ is positive definite over $\mathbb{R}$, then `IsUnit A`. -/
theorem isUnit_of_posDef_symmPart {A : Matrix I I ℝ}
    (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) : IsUnit A :=
  (isStrictlyAccretive_iff.mpr fun v hv ↦ by
    rw [RCLike.re_to_real, inner_toEuclideanLin_symmPart_real]
    simpa only [star_trivial] using
      hH.dotProduct_mulVec_pos fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)).isUnit

/-- **Elman's symmetric-part bound for abstract full GMRES** ($H = \frac{1}{2}(A + A^\top) > 0$). -/
theorem IsGMRESSeq.norm_residual_le_of_posDef_symmPart [Nonempty I] {A : Matrix I I ℝ}
    (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) {b x₀ : EuclideanSpace ℝ I}
    {x : ℕ → EuclideanSpace ℝ I} (hx : A.IsGMRESSeq b x₀ x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      Real.sqrt (1 - hH.isHermitian.isSymm.minEigenvalue ^ 2 / ‖A‖ ^ 2) ^ k *
        ‖b - A.toEuclideanLin x₀‖ :=
  hx.norm_residual_le_of_re_inner_ge hH.isSymm_minEigenvalue_pos
    (fun v ↦ symmPart_minEigenvalue_mul_norm_sq_le hH.isHermitian.isSymm v) k

/-- **Elman's symmetric-part bound for abstract restarted GMRES($m$)** ($m \ge 1$). -/
theorem IsRestartedGMRESSeq.norm_residual_le_of_posDef_symmPart [Nonempty I] {A : Matrix I I ℝ}
    (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) {b x₀ : EuclideanSpace ℝ I} {m : ℕ} (hm : 1 ≤ m)
    {x : ℕ → EuclideanSpace ℝ I} (hx : A.IsRestartedGMRESSeq b x₀ m x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      Real.sqrt (1 - hH.isHermitian.isSymm.minEigenvalue ^ 2 / ‖A‖ ^ 2) ^ k *
        ‖b - A.toEuclideanLin x₀‖ :=
  hx.norm_residual_le_of_re_inner_ge hH.isSymm_minEigenvalue_pos
    (fun v ↦ symmPart_minEigenvalue_mul_norm_sq_le hH.isHermitian.isSymm v) hm k

/-- **Elman's symmetric-part bound for concrete full GMRES**. -/
theorem norm_sub_gmresIterate_le_of_posDef_symmPart [Nonempty I] {A : Matrix I I ℝ}
    (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      Real.sqrt (1 - hH.isHermitian.isSymm.minEigenvalue ^ 2 / ‖A‖ ^ 2) ^ k *
        ‖b - A.toEuclideanLin x₀‖ :=
  (isGMRESSeq_gmresIterate (isUnit_of_posDef_symmPart hH) b x₀
    ).norm_residual_le_of_posDef_symmPart hH k

/-- **Elman's symmetric-part bound for concrete restarted GMRES($m$)** ($m \ge 1$). -/
theorem norm_sub_restartedGmresIterate_le_of_posDef_symmPart [Nonempty I] {A : Matrix I I ℝ}
    (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    ‖b - A.toEuclideanLin (A.restartedGmresIterate b x₀ m k)‖ ≤
      Real.sqrt (1 - hH.isHermitian.isSymm.minEigenvalue ^ 2 / ‖A‖ ^ 2) ^ k *
        ‖b - A.toEuclideanLin x₀‖ :=
  (isRestartedGMRESSeq_restartedGmresIterate (isUnit_of_posDef_symmPart hH) b x₀
    m).norm_residual_le_of_posDef_symmPart hH hm k
end RealSymmPartBridge

/-! ### Identity-Perturbation Contraction ($\|A - I\|_{2 \to 2} \le \delta < 1$) -/

section IdentityPerturbation

/-- Contraction-factor identity: for $\delta \ge 0$,
$\sqrt{1 - (1 - \delta)^2 / (1 + \delta)^2} = 2 \sqrt{\delta} / (1 + \delta)$. -/
theorem sqrt_one_sub_sq_div_sq_eq {δ : ℝ} (hδ0 : 0 ≤ δ) :
    Real.sqrt (1 - (1 - δ) ^ 2 / (1 + δ) ^ 2) = 2 * Real.sqrt δ / (1 + δ) := by
  have h1p : 0 < 1 + δ := by linarith
  have hring : 1 - (1 - δ) ^ 2 / (1 + δ) ^ 2 = (2 * Real.sqrt δ / (1 + δ)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hδ0]; field_simp [h1p.ne']; ring
  rw [hring, Real.sqrt_sq (by positivity)]

/-- Strict contraction for $\delta \in [0, 1)$: $2 \sqrt{\delta} / (1 + \delta) < 1$. -/
theorem two_mul_sqrt_div_one_add_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    2 * Real.sqrt δ / (1 + δ) < 1 := by
  rw [div_lt_one (by linarith : 0 < 1 + δ)]
  have hs_lt : Real.sqrt δ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  nlinarith [sq_pos_of_pos (sub_pos.mpr hs_lt), Real.sq_sqrt hδ0]

/-- Monotonicity of the Elman contraction factor: if $0 \le \delta \le 1$, $1 - \delta \le \nu$,
and $0 < \alpha \le 1 + \delta$, then
$\sqrt{1 - \nu^2 / \alpha^2} \le 2 \sqrt{\delta} / (1 + \delta)$. -/
theorem sqrt_one_sub_div_le_two_mul_sqrt_div {δ ν α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hν : 1 - δ ≤ ν) (hα0 : 0 < α) (hα1 : α ≤ 1 + δ) :
    Real.sqrt (1 - ν ^ 2 / α ^ 2) ≤ 2 * Real.sqrt δ / (1 + δ) := by
  rw [← sqrt_one_sub_sq_div_sq_eq hδ0]; apply Real.sqrt_le_sqrt
  have hnum : (1 - δ) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by linarith) hν 2
  have hden : α ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ hα0.le hα1 2
  have hdiv : (1 - δ) ^ 2 / (1 + δ) ^ 2 ≤ ν ^ 2 / α ^ 2 :=
    (div_le_div_of_nonneg_right hnum (sq_nonneg (1 + δ))).trans
      (div_le_div_of_nonneg_left (sq_nonneg ν) (pow_pos hα0 2) hden)
  linarith

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- If $\|A - I\|_{2 \to 2} \le \delta$, then
$(1 - \delta)\|v\|_2^2 \le \mathrm{Re}\langle v, A v \rangle$ for every $v$. -/
theorem one_sub_mul_sq_le_re_inner_of_l2_opNorm_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ}
    (hA : ‖A - 1‖ ≤ δ) (v : EuclideanSpace 𝕜 I) :
    (1 - δ) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
  have hAv : A.toEuclideanLin v = v + (A - 1).toEuclideanLin v := by
    rw [map_sub, toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]; abel
  have hinner : RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 =
      ‖v‖ ^ 2 + RCLike.re ⟪v, (A - 1).toEuclideanLin v⟫_𝕜 := by
    rw [hAv, inner_add_right, map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have herr : -RCLike.re ⟪v, (A - 1).toEuclideanLin v⟫_𝕜 ≤ δ * ‖v‖ ^ 2 := by
    calc -RCLike.re ⟪v, (A - 1).toEuclideanLin v⟫_𝕜
        = RCLike.re (-⟪v, (A - 1).toEuclideanLin v⟫_𝕜) := by rw [map_neg]
      _ ≤ ‖-⟪v, (A - 1).toEuclideanLin v⟫_𝕜‖ := RCLike.re_le_norm _
      _ = ‖⟪v, (A - 1).toEuclideanLin v⟫_𝕜‖ := norm_neg _
      _ ≤ ‖v‖ * ‖(A - 1).toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖A - 1‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((A - 1).l2_opNorm_mulVec v) (norm_nonneg v)
      _ = ‖A - 1‖ * ‖v‖ ^ 2 := by ring
      _ ≤ δ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖v‖)
  linarith

/-- Triangle inequality for identity perturbations: $\|A - I\|_{2 \to 2} \le \delta$ implies
$\|A\|_{2 \to 2} \le 1 + \delta$. -/
theorem l2_opNorm_le_one_add_of_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ} (hA : ‖A - 1‖ ≤ δ) :
    ‖A‖ ≤ 1 + δ := by
  have hone : ‖(1 : Matrix I I 𝕜)‖ ≤ 1 := by
    rw [l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [toEuclideanLin, toLpLin_one]
  calc ‖A‖ = ‖(1 : Matrix I I 𝕜) + (A - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : Matrix I I 𝕜)‖ + ‖A - 1‖ := norm_add_le _ _
    _ ≤ 1 + δ := add_le_add hone hA

private lemma elman_factor_le_two_mul_sqrt_div [Nonempty I] {A : Matrix I I 𝕜} {δ : ℝ}
    (hδ1 : δ < 1) (hA : ‖A - 1‖ ≤ δ) (b x₀ : EuclideanSpace 𝕜 I) :
    Real.sqrt (1 - (1 - δ) ^ 2 / ‖A‖ ^ 2) ≤ 2 * Real.sqrt δ / (1 + δ) := by
  have hν_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hacc := one_sub_mul_sq_le_re_inner_of_l2_opNorm_sub_one_le hA
  have hν_le : 1 - δ ≤ ‖A‖ :=
    (le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge (isUnit_of_re_inner_ge hν_pos hacc)
      hν_pos hacc b x₀ 0).1
  exact sqrt_one_sub_div_le_two_mul_sqrt_div ((norm_nonneg (A - 1)).trans hA) hδ1.le le_rfl
    (hν_pos.trans_le hν_le) (l2_opNorm_le_one_add_of_sub_one_le hA)

/-- **Identity-perturbation contraction for abstract full GMRES** ($\|A - I\| \le \delta < 1$). -/
theorem IsGMRESSeq.norm_residual_le_of_l2_opNorm_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ}
    (hδ1 : δ < 1) (hA : ‖A - 1‖ ≤ δ) {b x₀ : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I}
    (hx : A.IsGMRESSeq b x₀ x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      (2 * Real.sqrt δ / (1 + δ)) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  by_cases hne : Nonempty I
  · exact (hx.norm_residual_le_of_re_inner_ge (sub_pos.mpr hδ1)
      (one_sub_mul_sq_le_re_inner_of_l2_opNorm_sub_one_le hA) k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (elman_factor_le_two_mul_sqrt_div hδ1 hA b x₀) k) (norm_nonneg _))
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (b - A.toEuclideanLin (x k)) 0,
      Subsingleton.elim (b - A.toEuclideanLin x₀) 0, norm_zero, mul_zero]

/-- **Identity-perturbation contraction for abstract restarted GMRES($m$)** ($m \ge 1$). -/
theorem IsRestartedGMRESSeq.norm_residual_le_of_l2_opNorm_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ}
    (hδ1 : δ < 1) (hA : ‖A - 1‖ ≤ δ) {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ} (hm : 1 ≤ m)
    {x : ℕ → EuclideanSpace 𝕜 I} (hx : A.IsRestartedGMRESSeq b x₀ m x) (k : ℕ) :
    ‖b - A.toEuclideanLin (x k)‖ ≤
      (2 * Real.sqrt δ / (1 + δ)) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  by_cases hne : Nonempty I
  · exact (hx.norm_residual_le_of_re_inner_ge (sub_pos.mpr hδ1)
      (one_sub_mul_sq_le_re_inner_of_l2_opNorm_sub_one_le hA) hm k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (elman_factor_le_two_mul_sqrt_div hδ1 hA b x₀) k) (norm_nonneg _))
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (b - A.toEuclideanLin (x k)) 0,
      Subsingleton.elim (b - A.toEuclideanLin x₀) 0, norm_zero, mul_zero]

/-- **Identity-perturbation contraction for concrete full GMRES** ($\|A - I\| \le \delta < 1$). -/
theorem norm_sub_gmresIterate_le_of_l2_opNorm_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ}
    (hδ1 : δ < 1) (hA : ‖A - 1‖ ≤ δ) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      (2 * Real.sqrt δ / (1 + δ)) ^ k * ‖b - A.toEuclideanLin x₀‖ :=
  (isGMRESSeq_gmresIterate (isUnit_of_l2_opNorm_sub_one_lt_one (hA.trans_lt hδ1)) b
    x₀).norm_residual_le_of_l2_opNorm_sub_one_le hδ1 hA k

/-- **Identity-perturbation contraction for concrete restarted GMRES($m$)** ($m \ge 1$). -/
theorem norm_sub_restartedGmresIterate_le_of_l2_opNorm_sub_one_le {A : Matrix I I 𝕜} {δ : ℝ}
    (hδ1 : δ < 1) (hA : ‖A - 1‖ ≤ δ) (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.restartedGmresIterate b x₀ m k)‖ ≤
      (2 * Real.sqrt δ / (1 + δ)) ^ k * ‖b - A.toEuclideanLin x₀‖ :=
  (isRestartedGMRESSeq_restartedGmresIterate
    (isUnit_of_l2_opNorm_sub_one_lt_one (hA.trans_lt hδ1)) b x₀
    m).norm_residual_le_of_l2_opNorm_sub_one_le hδ1 hA hm k
end IdentityPerturbation

/-! ### Concrete `Fin 2` Non-Vacuity, Non-Tautology, and Sharpness Witnesses -/

section FinTwoWitnesses

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: the non-symmetric shear
`A = 1 + Matrix.single 0 1 (1 / 2)` satisfies `‖A - 1‖ = 1 / 2 < 1`, `(A - 1).rank = 1`,
exact GMRES termination in `(A - 1).rank + 1 = 2` steps, and strict contraction
`2 * √(1 / 2) / (3 / 2) < 1` for restarted GMRES($1$). -/
theorem exists_restartedGmres_identity_perturbation_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A ≠ Aᵀ ∧ IsUnit A ∧ ‖A - 1‖ = 1 / 2 ∧ (A - 1).rank = 1 ∧
        b - A.toEuclideanLin (A.gmresIterate b 0 2) = 0 ∧
        2 * Real.sqrt (1 / 2 : ℝ) / (1 + 1 / 2) < 1 ∧
        ∀ k : ℕ, ‖b - A.toEuclideanLin (A.restartedGmresIterate b 0 1 k)‖ ≤
          (2 * Real.sqrt (1 / 2 : ℝ) / (1 + 1 / 2)) ^ k * ‖b‖ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 (1 / 2 : ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 + S
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hAsub : A - 1 = S := add_sub_cancel_left 1 S
  have hnsym : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [A, S, Matrix.single] at h01
  have hnorm : ‖A - 1‖ = 1 / 2 := by
    rw [hAsub]
    refine le_antisymm ?_ (by simpa [S, Matrix.single] using norm_apply_le_l2_opNorm S 0 1)
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖S.toEuclideanLin x‖ ≤ 1 / 2 * ‖x‖
    have hSx : ∀ i : Fin 2, (S.toEuclideanLin x) i = if i = 0 then (1 / 2 : ℝ) * x 1 else 0 := by
      intro i; fin_cases i <;> simp [S, toLpLin_apply, mulVec, dotProduct, Matrix.single]
    have hsq : ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 / 2 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, hSx 0, hSx 1]
      simp only [↓reduceIte, one_ne_zero, zero_pow two_ne_zero, add_zero, mul_pow]
      nlinarith [sq_nonneg (x 0)]
    nlinarith [norm_nonneg (S.toEuclideanLin x), norm_nonneg x]
  have hU : IsUnit A := isUnit_of_l2_opNorm_sub_one_lt_one (by rw [hnorm]; norm_num)
  have hrank : (A - 1).rank = 1 := by
    rw [hAsub]
    have hrange : LinearMap.range S.mulVecLin =
        Submodule.span ℝ ({Pi.single (0 : Fin 2) (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hSv : S.mulVecLin v = ((1 / 2 : ℝ) * v 1) • Pi.single (0 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Matrix.single]
        rw [hSv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(2 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ), ?_⟩
        ext i; fin_cases i <;> simp [S, Matrix.single]
    have hne : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0; simp at h0
    change Module.finrank ℝ (LinearMap.range S.mulVecLin) = 1
    rw [hrange, finrank_span_singleton hne]
  refine ⟨A, b, hnsym, hU, hnorm, hrank,
    sub_toEuclideanLin_gmresIterate_eq_zero_of_rank_sub_one_add_one_le hU b 0 (by omega),
    two_mul_sqrt_div_one_add_lt_one (by norm_num) (by norm_num), fun k ↦ ?_⟩
  simpa using norm_sub_restartedGmresIterate_le_of_l2_opNorm_sub_one_le (A := A) (δ := 1 / 2)
    (by norm_num) hnorm.le b 0 le_rfl k

/-- Non-vacuity and non-tautology separation witness on `Fin 2` for `IsGMRESSeq` and
`IsRestartedGMRESSeq`. -/
theorem exists_isGMRESSeq_and_not_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    (∃ x, A.IsGMRESSeq b 0 x) ∧ (∃ x, ¬ A.IsGMRESSeq b 0 x) ∧
      (∃ x, A.IsRestartedGMRESSeq b 0 1 x) ∧ (∃ x, ¬ A.IsRestartedGMRESSeq b 0 1 x) := by
  dsimp only
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hb0 : b ≠ 0 := fun h ↦ by have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [b] at h0
  exact ⟨⟨(1 : Matrix (Fin 2) (Fin 2) ℝ).gmresIterate b 0, isGMRESSeq_gmresIterate isUnit_one b 0⟩,
    ⟨fun _ ↦ b, fun h ↦ hb0 h.1⟩,
    ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ).restartedGmresIterate b 0 1,
      isRestartedGMRESSeq_restartedGmresIterate isUnit_one b 0 1⟩,
    ⟨fun _ ↦ b, fun h ↦ hb0 h.1⟩⟩

/-- Sharpness witness for `δ < 1`: at the boundary `δ = 1`, `diagonal ![0, 1]` on `Fin 2`
satisfies `‖A - 1‖ = 1` and `¬ IsUnit A`. -/
theorem exists_l2_opNorm_sub_one_eq_one_not_isUnit_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ‖A - 1‖ = 1 ∧ ¬ IsUnit A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1
  refine ⟨A, ?_, fun hU ↦ ?_⟩
  · have hsub : A - 1 = diagonal fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hsub, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) ?_
    exact (by norm_num : (1 : ℝ) ≤ ‖(fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0) 0‖).trans
      (norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0) 0)
  · have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hU
    rw [det_diagonal, Fin.prod_univ_two] at hdet; simp at hdet
end FinTwoWitnesses
end Matrix
