module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalTheta
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Super-Virasoro Vacuum Series and GGKMO Obstruction Series

Under standard Lean axioms, formal power series definitions and identities for the GGKMO extremal
elliptic genus classification:
1. Relocated GGKMO index set `ggkmoExtremalIndices` and super-Virasoro vacuum coefficients
   `superVirasoroFermionCoeff` / `superVirasoroVacuumCoeff` (preserving exact verbatim signatures).
2. Support, stabilization, shift invariance, and elliptic symmetry of the vacuum coefficients.
3. Power series units, definitions of the specialized vacuum and obstruction series `A_N(s)`,
   `A(s)`, `A(-s)`, `P_odd(s)`, `T_{4A}(s)`, `T_{2A}(s)`, `P_1(s)`, `P_3(s)`, `P_{31}(s)`, and
   `P_{40}(s)`, coefficient formulas for `A_N(s)` and `P_odd(s)`, and exact formal power series
   identities for `A(s)`, `A(-s)`, `P_odd(s)`, and `T_{4A}(s)`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

/-! ### 1. GGKMO Index Set and Super-Virasoro Vacuum Coefficients -/

/-- The $9$ exceptional GGKMO indices $\{1, 2, 3, 4, 5, 7, 8, 11, 13\}$. -/
def ggkmoExtremalIndices : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 11, 13}

/-- Explicit definition of `TauCeti.ggkmoExtremalIndices`. -/
theorem ggkmoExtremalIndices_def : ggkmoExtremalIndices = {1, 2, 3, 4, 5, 7, 8, 11, 13} := by rfl

@[simp, grind =] theorem card_ggkmoExtremalIndices : ggkmoExtremalIndices.card = 9 := by decide

/-- Coefficient $[q^n y^d]$ of $(1 - q) \prod_{r=1}^k (1 - q^r y)(1 - q^{r+1} y^{-1})$. -/
def superVirasoroFermionCoeff : ℕ → ℕ → ℤ → ℤ
  | 0, n, d => if d = 0 then (if n = 0 then 1 else if n = 1 then -1 else 0) else 0
  | k + 1, n, d => superVirasoroFermionCoeff k n d -
      (if k + 1 ≤ n then superVirasoroFermionCoeff k (n - (k + 1)) (d - 1) else 0) -
      (if k + 2 ≤ n then superVirasoroFermionCoeff k (n - (k + 2)) (d + 1) else 0) +
      (if 2 * k + 3 ≤ n then superVirasoroFermionCoeff k (n - (2 * k + 3)) d else 0)

@[simp, grind =] theorem superVirasoroFermionCoeff_zero (n : ℕ) (d : ℤ) :
    superVirasoroFermionCoeff 0 n d =
      if d = 0 then (if n = 0 then 1 else if n = 1 then -1 else 0) else 0 := by rfl

@[simp, grind =] theorem superVirasoroFermionCoeff_succ (k n : ℕ) (d : ℤ) :
    superVirasoroFermionCoeff (k + 1) n d = superVirasoroFermionCoeff k n d -
      (if k + 1 ≤ n then superVirasoroFermionCoeff k (n - (k + 1)) (d - 1) else 0) -
      (if k + 2 ≤ n then superVirasoroFermionCoeff k (n - (k + 2)) (d + 1) else 0) +
      (if 2 * k + 3 ≤ n then superVirasoroFermionCoeff k (n - (2 * k + 3)) d else 0) := by rfl

/-- Fourier coefficient $[q^n y^\ell]$ of the $\widetilde{\mathrm{R}}$-sector $\mathcal{N} = (2, 2)$
super-Virasoro vacuum character at central charge $c = 6m$. -/
noncomputable def superVirasoroVacuumCoeff (m n : ℕ) (l : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1),
      (Nat.card (Nat.Partition i) : ℤ) * (Nat.card (Nat.Partition (j - i)) : ℤ)) *
    superVirasoroFermionCoeff (n - j) (n - j) (l + (m : ℤ))

/-- Explicit definition of `TauCeti.superVirasoroVacuumCoeff`. -/
theorem superVirasoroVacuumCoeff_def (m n : ℕ) (l : ℤ) :
    superVirasoroVacuumCoeff m n l =
      ∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1),
          (Nat.card (Nat.Partition i) : ℤ) * (Nat.card (Nat.Partition (j - i)) : ℤ)) *
        superVirasoroFermionCoeff (n - j) (n - j) (l + (m : ℤ)) := by rfl

@[simp, grind =] theorem superVirasoroVacuumCoeff_zero_right (m : ℕ) (l : ℤ) :
    superVirasoroVacuumCoeff m 0 l = if l = -(m : ℤ) then 1 else 0 := by
  simp [superVirasoroVacuumCoeff_def, add_eq_zero_iff_eq_neg]

/-! ### 2. Support, Stabilization, Shift Invariance, and Elliptic Symmetry -/

/-- `superVirasoroFermionCoeff k n d` vanishes whenever `n < |d|`. -/
theorem superVirasoroFermionCoeff_eq_zero_of_lt_natAbs :
    ∀ (k n : ℕ) (d : ℤ), n < d.natAbs → superVirasoroFermionCoeff k n d = 0
  | 0, n, d, h => by
    simp only [superVirasoroFermionCoeff_zero]
    have hd : d ≠ 0 := by omega
    simp [hd]
  | k + 1, n, d, h => by
    rw [superVirasoroFermionCoeff_succ]
    have h0 : superVirasoroFermionCoeff k n d = 0 :=
      superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k n d h
    have h1 :
        (if k + 1 ≤ n then superVirasoroFermionCoeff k (n - (k + 1)) (d - 1) else 0) = 0 := by
      split_ifs with hle
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    have h2 :
        (if k + 2 ≤ n then superVirasoroFermionCoeff k (n - (k + 2)) (d + 1) else 0) = 0 := by
      split_ifs with hle
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    have h3 :
        (if 2 * k + 3 ≤ n then superVirasoroFermionCoeff k (n - (2 * k + 3)) d else 0) = 0 := by
      split_ifs with hle
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    rw [h0, h1, h2, h3]; ring

/-- Stabilization: `superVirasoroFermionCoeff k n d` is independent of `k` once `n ≤ k`. -/
theorem superVirasoroFermionCoeff_eq_of_le {k n : ℕ} (h : n ≤ k) (d : ℤ) :
    superVirasoroFermionCoeff k n d = superVirasoroFermionCoeff n n d := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rw [superVirasoroFermionCoeff_succ]
      have h1 : ¬ k + 1 ≤ n := by omega
      have h2 : ¬ k + 2 ≤ n := by omega
      have h3 : ¬ 2 * k + 3 ≤ n := by omega
      simp only [h1, h2, h3, ↓reduceIte, sub_zero, add_zero]
      exact ih (by omega)

/-- Substitution symmetry $y \mapsto q y^{-1}$ of the fermion factors:
`superVirasoroFermionCoeff k n d = superVirasoroFermionCoeff k (n + d) (-d)`. -/
theorem superVirasoroFermionCoeff_symm :
    ∀ (k n : ℕ) (d : ℤ), 0 ≤ (n : ℤ) + d →
      superVirasoroFermionCoeff k n d =
        superVirasoroFermionCoeff k ((n : ℤ) + d).toNat (-d)
  | 0, n, d, h => by
    simp only [superVirasoroFermionCoeff_zero, neg_eq_zero]
    by_cases hd : d = 0
    · simp [hd]
    · simp [hd]
  | k + 1, n, d, h => by
    set n' : ℕ := ((n : ℤ) + d).toNat
    have hn' : (n' : ℤ) = (n : ℤ) + d := Int.toNat_of_nonneg h
    rw [superVirasoroFermionCoeff_succ, superVirasoroFermionCoeff_succ]
    have t0 : superVirasoroFermionCoeff k n d = superVirasoroFermionCoeff k n' (-d) :=
      superVirasoroFermionCoeff_symm k n d h
    have t1 : (if k + 1 ≤ n then superVirasoroFermionCoeff k (n - (k + 1)) (d - 1) else 0) =
        (if k + 2 ≤ n' then superVirasoroFermionCoeff k (n' - (k + 2)) (-d + 1) else 0) := by
      split_ifs with hle1 hle2
      · have hnonneg : 0 ≤ ((n - (k + 1) : ℕ) : ℤ) + (d - 1) := by omega
        have heq : (((n - (k + 1) : ℕ) : ℤ) + (d - 1)).toNat = n' - (k + 2) := by omega
        rw [superVirasoroFermionCoeff_symm k (n - (k + 1)) (d - 1) hnonneg, heq]
        ring_nf
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · symm; exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    have t2 : (if k + 2 ≤ n then superVirasoroFermionCoeff k (n - (k + 2)) (d + 1) else 0) =
        (if k + 1 ≤ n' then superVirasoroFermionCoeff k (n' - (k + 1)) (-d - 1) else 0) := by
      split_ifs with hle1 hle2
      · have hnonneg : 0 ≤ ((n - (k + 2) : ℕ) : ℤ) + (d + 1) := by omega
        have heq : (((n - (k + 2) : ℕ) : ℤ) + (d + 1)).toNat = n' - (k + 1) := by omega
        rw [superVirasoroFermionCoeff_symm k (n - (k + 2)) (d + 1) hnonneg, heq]
        ring_nf
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · symm; exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    have t3 : (if 2 * k + 3 ≤ n then superVirasoroFermionCoeff k (n - (2 * k + 3)) d else 0) =
        (if 2 * k + 3 ≤ n' then superVirasoroFermionCoeff k (n' - (2 * k + 3)) (-d) else 0) := by
      split_ifs with hle1 hle2
      · have hnonneg : 0 ≤ ((n - (2 * k + 3) : ℕ) : ℤ) + d := by omega
        have heq : (((n - (2 * k + 3) : ℕ) : ℤ) + d).toNat = n' - (2 * k + 3) := by omega
        rw [superVirasoroFermionCoeff_symm k (n - (2 * k + 3)) d hnonneg, heq]
      · exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · symm; exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k _ _ (by omega)
      · rfl
    rw [t0, t1, t2, t3]; ring

/-- `superVirasoroVacuumCoeff m n l` vanishes whenever `n < |l + m|`. -/
theorem superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs {m n : ℕ} {l : ℤ}
    (h : n < (l + (m : ℤ)).natAbs) : superVirasoroVacuumCoeff m n l = 0 := by
  rw [superVirasoroVacuumCoeff_def]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs (n - j) (n - j) (l + m) (by omega), mul_zero]

/-- Shift invariance of `superVirasoroVacuumCoeff`: it depends on `(m, l)` only through `l + m`. -/
theorem superVirasoroVacuumCoeff_eq_zero_left (m n : ℕ) (l : ℤ) :
    superVirasoroVacuumCoeff m n l = superVirasoroVacuumCoeff 0 n (l + (m : ℤ)) := by
  simp [superVirasoroVacuumCoeff_def]

/-- Elliptic symmetry of the super-Virasoro vacuum coefficients matching $c(n, -m - d) =
c(n - d, -m + d)$ for weak Jacobi forms of index $m$. -/
theorem superVirasoroVacuumCoeff_symm (m n : ℕ) {d : ℤ} (hd : d ≤ (n : ℤ)) :
    superVirasoroVacuumCoeff m n (-(m : ℤ) - d) =
      superVirasoroVacuumCoeff m ((n : ℤ) - d).toNat (-(m : ℤ) + d) := by
  set n' : ℕ := ((n : ℤ) - d).toNat
  have hn' : (n' : ℤ) = (n : ℤ) - d := Int.toNat_of_nonneg (by omega)
  rw [superVirasoroVacuumCoeff_def, superVirasoroVacuumCoeff_def]
  have hL : (-(m : ℤ) - d) + (m : ℤ) = -d := by ring
  have hR : (-(m : ℤ) + d) + (m : ℤ) = d := by ring
  rw [hL, hR]
  set M := min n n'
  have hsumL : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.range (M + 1) →
      (∑ i ∈ Finset.range (j + 1),
        (Nat.card (Nat.Partition i) : ℤ) * (Nat.card (Nat.Partition (j - i)) : ℤ)) *
      superVirasoroFermionCoeff (n - j) (n - j) (-d) = 0 := by
    intro j hj hjM
    simp only [Finset.mem_range] at hj hjM
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs _ _ _ (by omega), mul_zero]
  have hsumR : ∀ j ∈ Finset.range (n' + 1), j ∉ Finset.range (M + 1) →
      (∑ i ∈ Finset.range (j + 1),
        (Nat.card (Nat.Partition i) : ℤ) * (Nat.card (Nat.Partition (j - i)) : ℤ)) *
      superVirasoroFermionCoeff (n' - j) (n' - j) d = 0 := by
    intro j hj hjM
    simp only [Finset.mem_range] at hj hjM
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs _ _ _ (by omega), mul_zero]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n n'))) hsumL,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right n n'))) hsumR]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  congr 1
  set K := max (n - j) (n' - j)
  rw [← superVirasoroFermionCoeff_eq_of_le (le_max_left (n - j) (n' - j)),
    ← superVirasoroFermionCoeff_eq_of_le (le_max_right (n - j) (n' - j))]
  have hnonneg : 0 ≤ ((n - j : ℕ) : ℤ) + (-d) := by omega
  have htoNat : (((n - j : ℕ) : ℤ) + (-d)).toNat = n' - j := by omega
  simpa [htoNat] using superVirasoroFermionCoeff_symm K (n - j) (-d) hnonneg

/-! ### 3. Power Series Units, Specialized Vacuum Series, and Obstruction Identities -/

/-- Inverse of $1 - X$ in $\mathbb{Z}\llbracket X \rrbracket$: $\sum_{n \ge 0} X^n$. -/
noncomputable def svInvOneSubX : ℤ⟦X⟧ := PowerSeries.mk fun _ ↦ (1 : ℤ)

@[simp] theorem coeff_svInvOneSubX (n : ℕ) : svInvOneSubX.coeff n = 1 :=
  PowerSeries.coeff_mk n _

theorem one_sub_X_mul_svInvOneSubX : (1 - PowerSeries.X) * svInvOneSubX = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_svInvOneSubX, mul_comm,
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 from (pow_one _).symm,
    PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ m => simp

theorem svInvOneSubX_mul_one_sub_X : svInvOneSubX * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_X_mul_svInvOneSubX]

/-- Inverse of $1 + X$ in $\mathbb{Z}\llbracket X \rrbracket$: $\sum_{n \ge 0} (-1)^n X^n$. -/
noncomputable def svInvOneAddX : ℤ⟦X⟧ := svNegX svInvOneSubX

@[simp] theorem coeff_svInvOneAddX (n : ℕ) : svInvOneAddX.coeff n = (-1 : ℤ) ^ n := by
  simp [svInvOneAddX]

theorem one_add_X_mul_svInvOneAddX : (1 + PowerSeries.X) * svInvOneAddX = 1 := by
  have h : svNegX ((1 - PowerSeries.X) * svInvOneSubX) = svNegX 1 :=
    congrArg svNegX one_sub_X_mul_svInvOneSubX
  rw [svNegX_mul, svNegX_sub, svNegX_one, show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 from
    (pow_one _).symm, svNegX_X_pow] at h
  simpa [svInvOneAddX, sub_neg_eq_add] using h

theorem svInvOneAddX_mul_one_add_X : svInvOneAddX * (1 + PowerSeries.X) = 1 := by
  rw [mul_comm, one_add_X_mul_svInvOneAddX]

/-- Inverse of $1 - X^k$ in $\mathbb{Z}\llbracket X \rrbracket$ for $k \ge 1$. -/
noncomputable def svInvOneSubXPow (k : ℕ) : ℤ⟦X⟧ := svSubPow k svInvOneSubX

theorem svInvOneSubXPow_def (k : ℕ) : svInvOneSubXPow k = svSubPow k svInvOneSubX := rfl

theorem one_sub_X_pow_mul_svInvOneSubXPow {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ k) * svInvOneSubXPow k = 1 := by
  have h := congrArg (svSubPow k) one_sub_X_mul_svInvOneSubX
  rw [svSubPow_mul hk, svSubPow_sub, svSubPow_one k hk,
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 from (pow_one _).symm,
    svSubPow_X_pow hk, mul_one] at h
  exact h

theorem svSubPow_svPhiSeries_mul_svPartSeries {k : ℕ} (hk : 1 ≤ k) :
    svSubPow k svPhiSeries * svSubPow k svPartSeries = 1 := by
  rw [← svSubPow_mul hk, svPhiSeries_mul_svPartSeries, svSubPow_one k hk]

theorem svSubPow_svPartSeries_mul_svPhiSeries {k : ℕ} (hk : 1 ≤ k) :
    svSubPow k svPartSeries * svSubPow k svPhiSeries = 1 := by
  rw [mul_comm, svSubPow_svPhiSeries_mul_svPartSeries hk]

theorem coeff_svPartSeries (n : ℕ) :
    svPartSeries.coeff n = (Nat.card (Nat.Partition n) : ℤ) := by
  rw [svPartSeries_def, Nat.Partition.coeff_partitionSeries, Nat.card_eq_fintype_card]

theorem coeff_svPartSeries_sq (j : ℕ) :
    (svPartSeries ^ 2).coeff j = ∑ i ∈ Finset.range (j + 1),
      (Nat.card (Nat.Partition i) : ℤ) * (Nat.card (Nat.Partition (j - i)) : ℤ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_svPartSeries, coeff_svPartSeries]

/-- Truncated level-$N$ fermion specialization at $y = q^{1/N}$:
$[s^j] = \sum_{n \le j} F_k(n, j - N n)$. -/
noncomputable def svFermionSpecTrunc (N k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (j + 1),
      superVirasoroFermionCoeff k n ((j : ℤ) - (N : ℤ) * (n : ℤ))

@[simp] theorem coeff_svFermionSpecTrunc (N k j : ℕ) :
    (svFermionSpecTrunc N k).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        superVirasoroFermionCoeff k n ((j : ℤ) - (N : ℤ) * (n : ℤ)) :=
  PowerSeries.coeff_mk j _

/-- Stabilized level-$N$ fermion specialization at $y = q^{1/N}$. -/
noncomputable def svFermionSpec (N : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (j + 1),
      superVirasoroFermionCoeff n n ((j : ℤ) - (N : ℤ) * (n : ℤ))

@[simp] theorem coeff_svFermionSpec (N j : ℕ) :
    (svFermionSpec N).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        superVirasoroFermionCoeff n n ((j : ℤ) - (N : ℤ) * (n : ℤ)) :=
  PowerSeries.coeff_mk j _

theorem coeff_svFermionSpec_eq_trunc {N k j : ℕ} (hjk : j ≤ k) :
    (svFermionSpec N).coeff j = (svFermionSpecTrunc N k).coeff j := by
  rw [coeff_svFermionSpec, coeff_svFermionSpecTrunc]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  exact (superVirasoroFermionCoeff_eq_of_le (by omega) _).symm

theorem svFermionSpecTrunc_zero {N : ℕ} (hN : 2 ≤ N) :
    svFermionSpecTrunc N 0 = 1 - (PowerSeries.X : ℤ⟦X⟧) ^ N := by
  ext j
  rw [coeff_svFermionSpecTrunc, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  by_cases hj0 : j = 0
  · subst hj0
    have h0N : ¬ (0 : ℕ) = N := by omega
    simp [superVirasoroFermionCoeff_zero, h0N]
  · by_cases hjN : j = N
    · subst hjN
      simp only [hj0, ↓reduceIte, zero_sub]
      rw [Finset.sum_eq_single 1]
      · simp [superVirasoroFermionCoeff_zero]
      · intro n _ hn1
        simp only [superVirasoroFermionCoeff_zero]
        by_cases hn0 : n = 0
        · subst hn0; simp [hj0]
        · split_ifs <;> simp_all
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · simp only [hj0, hjN, ↓reduceIte, sub_self]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp only [superVirasoroFermionCoeff_zero]
      split_ifs with h1 h2 h3
      · subst h2; omega
      · subst h3; omega
      · rfl
      · rfl

private theorem sum_shift_fermion {N k j a : ℕ} (hN : 2 ≤ N) (b : ℤ)
    (hsa : (a : ℤ) ≤ (N : ℤ) * (a : ℤ) + b) :
    (∑ n ∈ Finset.range (j + 1),
        if a ≤ n then superVirasoroFermionCoeff k (n - a) ((j : ℤ) - (N : ℤ) * (n : ℤ) - b)
        else 0) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ ((N : ℤ) * (a : ℤ) + b).toNat *
        svFermionSpecTrunc N k).coeff j := by
  set s : ℕ := ((N : ℤ) * (a : ℤ) + b).toNat
  have hs : (s : ℤ) = (N : ℤ) * (a : ℤ) + b := Int.toNat_of_nonneg (by omega)
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']
  by_cases hsj : s ≤ j
  · simp only [hsj, ↓reduceIte, coeff_svFermionSpecTrunc]
    symm
    refine Finset.sum_of_injOn (fun m ↦ m + a)
      (fun m₁ _ m₂ _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ ?_)
      (fun n hn hnot ↦ ?_)
      (fun m _ ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_range] at hm ⊢; dsimp only; omega
    · rw [Finset.mem_range] at hn
      split_ifs with ha
      · have hgt : j - s < n - a := by
          by_contra hle; apply hnot
          exact ⟨n - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        have hlt : n - a < ((j : ℤ) - (N : ℤ) * (n : ℤ) - b).natAbs := by
          have hsub : ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) := by omega
          have hgtz : ((j - s : ℕ) : ℤ) < ((n - a : ℕ) : ℤ) := by exact_mod_cast hgt
          have hjs : ((j - s : ℕ) : ℤ) = (j : ℤ) - (s : ℤ) := by omega
          have hneg : (N : ℤ) * (n : ℤ) + b - (j : ℤ) > ((n - a : ℕ) : ℤ) := by nlinarith
          omega
        exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - a) _ hlt
      · rfl
    · have hle : a ≤ m + a := Nat.le_add_left a m
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      congr 1
      have hjs : ((j - s : ℕ) : ℤ) = (j : ℤ) - (s : ℤ) := by omega
      push_cast; linarith
  · simp only [hsj, ↓reduceIte]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with ha
    · have hlt : n - a < ((j : ℤ) - (N : ℤ) * (n : ℤ) - b).natAbs := by
        have hsub : ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) := by omega
        have hneg : (N : ℤ) * (n : ℤ) + b - (j : ℤ) > ((n - a : ℕ) : ℤ) := by nlinarith
        omega
      exact superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - a) _ hlt
    · rfl

theorem svFermionSpecTrunc_succ {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    svFermionSpecTrunc N (k + 1) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (k + 1) + 1)) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (k + 2) - 1)) *
        svFermionSpecTrunc N k := by
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have h1 : ((N : ℤ) * ((k + 1 : ℕ) : ℤ) + 1).toNat = N * (k + 1) + 1 := by omega
  have h2 : ((N : ℤ) * ((k + 2 : ℕ) : ℤ) + (-1)).toNat = N * (k + 2) - 1 := by omega
  have h3 : ((N : ℤ) * ((2 * k + 3 : ℕ) : ℤ) + 0).toNat = N * (2 * k + 3) := by omega
  have hexp : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (k + 1) + 1)) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (k + 2) - 1)) =
      1 - PowerSeries.X ^ (N * (k + 1) + 1) - PowerSeries.X ^ (N * (k + 2) - 1) +
        PowerSeries.X ^ (N * (2 * k + 3)) := by
    have hadd : (N * (k + 1) + 1) + (N * (k + 2) - 1) = N * (2 * k + 3) := by
      have hge : 1 ≤ N * (k + 2) := by nlinarith
      zify [hge]; ring
    rw [sub_mul, one_mul, mul_sub, mul_one, ← pow_add, hadd]; ring
  rw [hexp, add_mul, sub_mul, sub_mul, one_mul]
  ext j
  rw [coeff_svFermionSpecTrunc, map_add, map_sub, map_sub]
  simp only [superVirasoroFermionCoeff_succ]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have s0 : (∑ n ∈ Finset.range (j + 1),
      superVirasoroFermionCoeff k n ((j : ℤ) - (N : ℤ) * (n : ℤ))) =
      (svFermionSpecTrunc N k).coeff j := (coeff_svFermionSpecTrunc N k j).symm
  have s1 := sum_shift_fermion (N := N) (k := k) (j := j) (a := k + 1) hN 1 (by nlinarith)
  have s2 := sum_shift_fermion (N := N) (k := k) (j := j) (a := k + 2) hN (-1)
    (by push_cast; nlinarith)
  have s3 := sum_shift_fermion (N := N) (k := k) (j := j) (a := 2 * k + 3) hN 0 (by nlinarith)
  rw [h1] at s1; rw [h2] at s2; rw [h3] at s3
  have s2' : (∑ n ∈ Finset.range (j + 1),
      if k + 2 ≤ n then
        superVirasoroFermionCoeff k (n - (k + 2)) ((j : ℤ) - (N : ℤ) * (n : ℤ) + 1)
      else 0) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (N * (k + 2) - 1) * svFermionSpecTrunc N k).coeff j := by
    convert s2 using 2 with n
    split_ifs <;> ring_nf
  have s3' : (∑ n ∈ Finset.range (j + 1),
      if 2 * k + 3 ≤ n then
        superVirasoroFermionCoeff k (n - (2 * k + 3)) ((j : ℤ) - (N : ℤ) * (n : ℤ))
      else 0) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (N * (2 * k + 3)) * svFermionSpecTrunc N k).coeff j := by
    convert s3 using 2 with n
    split_ifs <;> ring_nf
  rw [s0, s1, s2', s3']

theorem svFermionSpecTrunc_eq_prod {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    svFermionSpecTrunc N k = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ N) *
      ∏ r ∈ Finset.range k,
        ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (r + 1) + 1)) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (N * (r + 2) - 1))) := by
  induction k with
  | zero => simp [svFermionSpecTrunc_zero hN]
  | succ k ih =>
    rw [svFermionSpecTrunc_succ hN k, ih, Finset.prod_range_succ]; ring

/-- Level-$N$ specialized vacuum series $A_N(s) = P(s^N)^2 F_N(s)$. -/
noncomputable def svSeriesAN (N : ℕ) : ℤ⟦X⟧ :=
  (svSubPow N svPartSeries) ^ 2 * svFermionSpec N

theorem svSeriesAN_def (N : ℕ) :
    svSeriesAN N = (svSubPow N svPartSeries) ^ 2 * svFermionSpec N := rfl

theorem coeff_svSeriesAN {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (svSeriesAN N).coeff j = ∑ n ∈ Finset.range (j + 1),
      superVirasoroVacuumCoeff 0 n ((j : ℤ) - (N : ℤ) * (n : ℤ)) := by
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  set g : ℕ → ℕ → ℤ := fun r s ↦
    (svPartSeries ^ 2).coeff r *
      superVirasoroFermionCoeff s s ((j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ))
  have hg_zero : ∀ r s, j < N * r + s → g r s = 0 := fun r s hgt ↦ by
    dsimp only [g]
    have hlt : s < ((j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ)).natAbs := by
      have hgtz : (j : ℤ) < (N : ℤ) * (r : ℤ) + (s : ℤ) := by exact_mod_cast hgt
      have hpos : (N : ℤ) * ((r + s : ℕ) : ℤ) - (j : ℤ) > (s : ℤ) := by
        push_cast; nlinarith
      omega
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs s s _ hlt, mul_zero]
  have hLHS : (svSeriesAN N).coeff j =
      ∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 1), g r s := by
    rw [svSeriesAN, ← svSubPow_pow (by omega : 1 ≤ N), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_svSubPow, coeff_svFermionSpec]
    have hstep1 : (∑ x ∈ Finset.range (j + 1),
        (if N ∣ x then (svPartSeries ^ 2).coeff (x / N) else 0) *
          ∑ s ∈ Finset.range (j - x + 1),
            superVirasoroFermionCoeff s s (((j - x : ℕ) : ℤ) - (N : ℤ) * (s : ℤ))) =
        ∑ r ∈ Finset.range (j / N + 1),
          ∑ s ∈ Finset.range (j - N * r + 1), g r s := by
      symm
      refine Finset.sum_of_injOn (fun r ↦ N * r)
        (fun r₁ _ r₂ _ h ↦ by dsimp only at h; exact Nat.eq_of_mul_eq_mul_left (by omega) h)
        (fun r hr ↦ ?_) (fun x hx hnot ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hr ⊢
        dsimp only
        have : N * r ≤ j := by
          have := Nat.mul_div_le j N
          nlinarith
        omega
      · rw [Finset.mem_range] at hx
        by_cases hd : N ∣ x
        · exfalso; apply hnot
          obtain ⟨r, rfl⟩ := hd
          refine ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith))
        · simp [hd]
      · rw [Finset.mem_range] at hr
        have hNr : N * r ≤ j := by
          have := Nat.mul_div_le j N
          nlinarith
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left r (by omega : 0 < N),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [g]; congr 2
        have hsub : ((j - N * r : ℕ) : ℤ) = (j : ℤ) - (N : ℤ) * (r : ℤ) := by
          zify [hNr]
        rw [hsub]; push_cast; ring
    rw [hstep1]
    have hinner : ∀ r ∈ Finset.range (j / N + 1),
        ∑ s ∈ Finset.range (j - N * r + 1), g r s = ∑ s ∈ Finset.range (j + 1), g r s := by
      intro r hr
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hsnot ↦ ?_
      rw [Finset.mem_range] at hsnot
      exact hg_zero r s (by omega)
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_subset (Finset.range_mono (by have := Nat.div_le_self j N; omega))
      fun r _ hrnot ↦ ?_
    rw [Finset.mem_range] at hrnot
    refine Finset.sum_eq_zero fun s _ ↦ hg_zero r s ?_
    have : j < N * r := by
      by_contra hle; push Not at hle
      have : r ≤ j / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    omega
  have hRHS : (∑ n ∈ Finset.range (j + 1),
      superVirasoroVacuumCoeff 0 n ((j : ℤ) - (N : ℤ) * (n : ℤ))) =
      ∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 1), g r s := by
    have hrew : ∀ n ∈ Finset.range (j + 1),
        superVirasoroVacuumCoeff 0 n ((j : ℤ) - (N : ℤ) * (n : ℤ)) =
          ∑ r ∈ Finset.range (n + 1), g r (n - r) := fun n _ ↦ by
      rw [superVirasoroVacuumCoeff_def]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [← coeff_svPartSeries_sq]
      dsimp only [g]
      have hadd : r + (n - r) = n := by omega
      rw [hadd, Nat.cast_zero, add_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_of_injOn (fun p ↦ ⟨p.2, p.1 - p.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun p hp ↦ ?_)
      (fun q hq hnot ↦ ?_) (fun p _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        simpa [h2] using eq_of_heq (Sigma.mk.inj h).2
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have hgt : j < q.1 + q.2 := by
        by_contra hle; apply hnot
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · simp
      exact hg_zero q.1 q.2 (by nlinarith)
  rw [hLHS, hRHS]

/-- Level-$2$ specialized vacuum series $A(s) = A_2(s)$. -/
noncomputable def svSeriesA : ℤ⟦X⟧ := svSeriesAN 2

theorem svSeriesA_def : svSeriesA = svSeriesAN 2 := rfl

/-- Sign-flipped level-$2$ specialized vacuum series $A(-s)$. -/
noncomputable def svSeriesAneg : ℤ⟦X⟧ := svNegX svSeriesA

theorem svSeriesAneg_def : svSeriesAneg = svNegX svSeriesA := rfl

/-- Odd-$m$ obstruction series $P_{\mathrm{odd}}(s) = \varphi(s^2)^8 P(s)^4 A(s)$. -/
noncomputable def svSeriesPodd : ℤ⟦X⟧ :=
  (svSubPow 2 svPhiSeries) ^ 8 * svPartSeries ^ 4 * svSeriesA

theorem svSeriesPodd_def :
    svSeriesPodd = (svSubPow 2 svPhiSeries) ^ 8 * svPartSeries ^ 4 * svSeriesA := rfl

/-- Even-$m$ theta-$4$ product $T_{4A}(s) = \theta_4(s)^4 A(-s)$. -/
noncomputable def svSeriesT4A : ℤ⟦X⟧ := svTheta4Series ^ 4 * svSeriesAneg

theorem svSeriesT4A_def : svSeriesT4A = svTheta4Series ^ 4 * svSeriesAneg := rfl

/-- Even-$m$ theta-$2$ product $T_{2A}(s) = \theta_2(s)^4 A(-s)$. -/
noncomputable def svSeriesT2A : ℤ⟦X⟧ := svTheta2Pow4 * svSeriesAneg

theorem svSeriesT2A_def : svSeriesT2A = svTheta2Pow4 * svSeriesAneg := rfl

/-- Weight-$2$ level-$2$ obstruction series $P_1(s) = -E_2^{(2)}(-s) A(-s)$. -/
noncomputable def svSeriesP1 : ℤ⟦X⟧ := -svNegX svE2Level2 * svSeriesAneg

theorem svSeriesP1_def : svSeriesP1 = -svNegX svE2Level2 * svSeriesAneg := rfl

/-- Level-$3$ weight-$2$ Eisenstein series
$E_2^{(3)}(X) = 1 + 12 \sum_{n \ge 1} \sigma_1^{(3)}(n) X^n$. -/
noncomputable def svSeriesE2Level3 : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1 else 12 * ∑ d ∈ n.divisors.filter (fun d ↦ d % 3 ≠ 0), (d : ℤ)

theorem coeff_svSeriesE2Level3 (n : ℕ) :
    svSeriesE2Level3.coeff n =
      if n = 0 then 1 else 12 * ∑ d ∈ n.divisors.filter (fun d ↦ d % 3 ≠ 0), (d : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Level-$3$ obstruction series for $3 \mid m$ ($m = 12$): $P_3(s) = E_2^{(3)}(s) A_3(s)$. -/
noncomputable def svSeriesP3 : ℤ⟦X⟧ := svSeriesE2Level3 * svSeriesAN 3

theorem svSeriesP3_def : svSeriesP3 = svSeriesE2Level3 * svSeriesAN 3 := rfl

/-- Level-$3$ obstruction series for $m \equiv 1 \pmod 3$ ($m = 19, 31$):
$P_{31}(s) = \varphi(s^3)^6 P(s)^2 A_3(s)$. -/
noncomputable def svSeriesP31 : ℤ⟦X⟧ :=
  (svSubPow 3 svPhiSeries) ^ 6 * svPartSeries ^ 2 * svSeriesAN 3

theorem svSeriesP31_def :
    svSeriesP31 = (svSubPow 3 svPhiSeries) ^ 6 * svPartSeries ^ 2 * svSeriesAN 3 := rfl

/-- Level-$4$ cusp-$0$ obstruction series for $m \equiv 1 \pmod 4$ ($m = 41$):
$P_{40}(s) = \varphi(s^4)^4 \varphi(s^2)^2 P(s)^2 A_4(s)$. -/
noncomputable def svSeriesP40 : ℤ⟦X⟧ :=
  (svSubPow 4 svPhiSeries) ^ 4 * (svSubPow 2 svPhiSeries) ^ 2 * svPartSeries ^ 2 * svSeriesAN 4

theorem svSeriesP40_def :
    svSeriesP40 =
      (svSubPow 4 svPhiSeries) ^ 4 * (svSubPow 2 svPhiSeries) ^ 2 *
        svPartSeries ^ 2 * svSeriesAN 4 := rfl

theorem coeff_mul_eq_of_coeff_eq {f₁ f₂ g₁ g₂ : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ k ≤ n, f₁.coeff k = f₂.coeff k)
    (hg : ∀ k ≤ n, g₁.coeff k = g₂.coeff k) :
    (f₁ * g₁).coeff n = (f₂ * g₂).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem prod_range_two_mul_one_sub_X_pow (N : ℕ) :
    (∏ j ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) =
      (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))) *
        (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 from by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
    rw [h1]; ring

/-- Fundamental algebraic identity for $A(s)$:
$(1 - X) \varphi(X^2)^4 A(X) = (1 + X) \varphi(X)^2$. -/
theorem one_sub_X_mul_svSubPow_two_pow_four_mul_svSeriesA :
    (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 4 * svSeriesA =
      (1 + PowerSeries.X) * svPhiSeries ^ 2 := by
  have hF2 : (1 - PowerSeries.X) ^ 2 * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2 =
      (1 - PowerSeries.X ^ 2) * svPhiSeries ^ 2 := by
    ext n
    set N := n + 1
    set P_even : ℤ⟦X⟧ :=
      ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))
    set P_odd : ℤ⟦X⟧ :=
      ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))
    set P_all : ℤ⟦X⟧ :=
      ∏ j ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))
    have hP_split : P_all = P_odd * P_even := prod_range_two_mul_one_sub_X_pow N
    have hPeven_eq : ∀ k ≤ n, (svSubPow 2 svPhiSeries).coeff k = P_even.coeff k :=
      fun k hk ↦ by
        have hsub : P_even = svSubPow 2
            (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) := by
          rw [svSubPow_prod (by omega : 1 ≤ 2)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [svSubPow_sub, svSubPow_one 2 (by omega), svSubPow_X_pow (by omega)]
        rw [hsub, coeff_svSubPow, coeff_svSubPow]
        split_ifs with h2
        · exact coeff_svPhiSeries_eq_prod (by omega)
        · rfl
    have hPall_eq : ∀ k ≤ n, svPhiSeries.coeff k = P_all.coeff k := fun k hk ↦
      coeff_svPhiSeries_eq_prod (by omega)
    have hF_trunc : ∀ k ≤ n, (svFermionSpec 2).coeff k = (svFermionSpecTrunc 2 n).coeff k :=
      fun k hk ↦ coeff_svFermionSpec_eq_trunc hk
    have hF_prod : (1 - PowerSeries.X) ^ 2 * svFermionSpecTrunc 2 n =
        (1 - PowerSeries.X ^ 2) * P_odd ^ 2 := by
      rw [svFermionSpecTrunc_eq_prod (by omega : 2 ≤ 2) n]
      have hsq : (∏ r ∈ Finset.range n,
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1) + 1)) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 2) - 1)))) =
          (∏ r ∈ Finset.range n,
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1) + 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have he : 2 * (r + 2) - 1 = 2 * (r + 1) + 1 := by omega
        rw [he, sq]
      rw [hsq]
      have hPodd : P_odd = (1 - PowerSeries.X) *
          ∏ r ∈ Finset.range n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1) + 1)) := by
        dsimp only [P_odd, N]
        rw [Finset.prod_range_succ']
        simp [mul_comm]
      rw [hPodd]; ring
    have hL : ((1 - PowerSeries.X) ^ 2 * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2).coeff n =
        ((1 - PowerSeries.X) ^ 2 * P_even ^ 2 * svFermionSpecTrunc 2 n).coeff n := by
      refine coeff_mul_eq_of_coeff_eq (fun k hk ↦ ?_) hF_trunc
      refine coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun m hm ↦ ?_)
      rw [sq, sq]
      exact coeff_mul_eq_of_coeff_eq (fun a ha ↦ hPeven_eq a (by omega))
        (fun b hb ↦ hPeven_eq b (by omega))
    have hR : ((1 - PowerSeries.X ^ 2) * svPhiSeries ^ 2).coeff n =
        ((1 - PowerSeries.X ^ 2) * P_all ^ 2).coeff n := by
      refine coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun m hm ↦ ?_)
      rw [sq, sq]
      exact coeff_mul_eq_of_coeff_eq (fun a ha ↦ hPall_eq a (by omega))
        (fun b hb ↦ hPall_eq b (by omega))
    rw [hL, hR]
    have hpoly : (1 - PowerSeries.X) ^ 2 * P_even ^ 2 * svFermionSpecTrunc 2 n =
        (1 - PowerSeries.X ^ 2) * P_all ^ 2 := by
      calc (1 - PowerSeries.X) ^ 2 * P_even ^ 2 * svFermionSpecTrunc 2 n
          = P_even ^ 2 * ((1 - PowerSeries.X) ^ 2 * svFermionSpecTrunc 2 n) := by ring
        _ = P_even ^ 2 * ((1 - PowerSeries.X ^ 2) * P_odd ^ 2) := by rw [hF_prod]
        _ = (1 - PowerSeries.X ^ 2) * (P_odd * P_even) ^ 2 := by ring
        _ = (1 - PowerSeries.X ^ 2) * P_all ^ 2 := by rw [hP_split]
    rw [hpoly]
  have hcancel : (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2 =
      (1 + PowerSeries.X) * svPhiSeries ^ 2 := by
    have h1 : svInvOneSubX *
        ((1 - PowerSeries.X) ^ 2 * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2) =
        svInvOneSubX * ((1 - PowerSeries.X ^ 2) * svPhiSeries ^ 2) :=
      congrArg (svInvOneSubX * ·) hF2
    have h2 : svInvOneSubX * (1 - PowerSeries.X ^ 2) = 1 + PowerSeries.X := by
      have : (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) =
          (1 - PowerSeries.X) * (1 + PowerSeries.X) := by ring
      rw [this, ← mul_assoc, svInvOneSubX_mul_one_sub_X, one_mul]
    have h3 : svInvOneSubX * (1 - PowerSeries.X) ^ 2 = 1 - PowerSeries.X := by
      rw [sq, ← mul_assoc, svInvOneSubX_mul_one_sub_X, one_mul]
    calc (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2
        = (svInvOneSubX * (1 - PowerSeries.X) ^ 2) *
            (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2 := by rw [h3]
      _ = svInvOneSubX *
            ((1 - PowerSeries.X) ^ 2 * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2) := by ring
      _ = svInvOneSubX * ((1 - PowerSeries.X ^ 2) * svPhiSeries ^ 2) := h1
      _ = (svInvOneSubX * (1 - PowerSeries.X ^ 2)) * svPhiSeries ^ 2 := by ring
      _ = (1 + PowerSeries.X) * svPhiSeries ^ 2 := by rw [h2]
  have hA : (svSubPow 2 svPhiSeries) ^ 2 * svSeriesA = svFermionSpec 2 := by
    rw [svSeriesA, svSeriesAN, ← mul_assoc, ← mul_pow,
      svSubPow_svPhiSeries_mul_svPartSeries (by omega : 1 ≤ 2), one_pow, one_mul]
  calc (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 4 * svSeriesA
      = (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 *
          ((svSubPow 2 svPhiSeries) ^ 2 * svSeriesA) := by ring
    _ = (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 * svFermionSpec 2 := by rw [hA]
    _ = (1 + PowerSeries.X) * svPhiSeries ^ 2 := hcancel

/-- Theta-series identity for $A(s)$:
$(1 - X) \varphi(X^2)^3 A(X) = (1 + X) \theta_4(X)$. -/
theorem one_sub_X_mul_svSubPow_two_cube_mul_svSeriesA :
    (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 3 * svSeriesA =
      (1 + PowerSeries.X) * svTheta4Series := by
  have h := one_sub_X_mul_svSubPow_two_pow_four_mul_svSeriesA
  rw [← svSubPow_two_svPhiSeries_mul_svTheta4Series] at h
  have hmul := congrArg (svSubPow 2 svPartSeries * ·) h
  have hinv := svSubPow_svPartSeries_mul_svPhiSeries (k := 2) (by omega)
  calc (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 3 * svSeriesA
      = (svSubPow 2 svPartSeries * svSubPow 2 svPhiSeries) *
          ((1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 3 * svSeriesA) := by
          rw [hinv, one_mul]
    _ = svSubPow 2 svPartSeries *
          ((1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 4 * svSeriesA) := by ring
    _ = svSubPow 2 svPartSeries *
          ((1 + PowerSeries.X) * (svSubPow 2 svPhiSeries * svTheta4Series)) := hmul
    _ = (svSubPow 2 svPartSeries * svSubPow 2 svPhiSeries) *
          ((1 + PowerSeries.X) * svTheta4Series) := by ring
    _ = (1 + PowerSeries.X) * svTheta4Series := by rw [hinv, one_mul]

/-- Sign-flipped theta-series identity for $A(-s)$:
$(1 + X) \varphi(X^2)^3 A(-X) = (1 - X) \theta_3(X)$. -/
theorem one_add_X_mul_svSubPow_two_cube_mul_svSeriesAneg :
    (1 + PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 3 * svSeriesAneg =
      (1 - PowerSeries.X) * svTheta3Series := by
  have h := congrArg svNegX one_sub_X_mul_svSubPow_two_cube_mul_svSeriesA
  have hX : svNegX (PowerSeries.X : ℤ⟦X⟧) = -PowerSeries.X := by
    have := svNegX_X_pow 1
    simpa using this
  have h2 : svNegX (svSubPow 2 svPhiSeries) = svSubPow 2 svPhiSeries :=
    svNegX_svSubPow_even ⟨1, rfl⟩ svPhiSeries
  rw [svNegX_mul, svNegX_mul, svNegX_mul, svNegX_sub, svNegX_add, svNegX_one, svNegX_pow,
    hX, h2] at h
  simpa [svSeriesAneg, svTheta3Series_def, sub_neg_eq_add, ← sub_eq_add_neg] using h

/-- Odd-$m$ obstruction identity: $(1 - X) P_{\mathrm{odd}}(X) = (1 + X) T(X)^2$. -/
theorem one_sub_X_mul_svSeriesPodd :
    (1 - PowerSeries.X) * svSeriesPodd = (1 + PowerSeries.X) * svTriSeries ^ 2 := by
  have hT : svTriSeries = svPartSeries * (svSubPow 2 svPhiSeries) ^ 2 := by
    calc svTriSeries = (svPartSeries * svPhiSeries) * svTriSeries := by
          rw [svPartSeries_mul_svPhiSeries, one_mul]
      _ = svPartSeries * (svPhiSeries * svTriSeries) := by ring
      _ = svPartSeries * (svSubPow 2 svPhiSeries) ^ 2 := by rw [svPhiSeries_mul_svTriSeries]
  calc (1 - PowerSeries.X) * svSeriesPodd
      = (svSubPow 2 svPhiSeries) ^ 4 * svPartSeries ^ 4 *
          ((1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 4 * svSeriesA) := by
          rw [svSeriesPodd]; ring
    _ = (svSubPow 2 svPhiSeries) ^ 4 * svPartSeries ^ 4 *
          ((1 + PowerSeries.X) * svPhiSeries ^ 2) := by
          rw [one_sub_X_mul_svSubPow_two_pow_four_mul_svSeriesA]
    _ = (1 + PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 4 *
          (svPartSeries * svPhiSeries) ^ 2 * svPartSeries ^ 2 := by ring
    _ = (1 + PowerSeries.X) * (svPartSeries * (svSubPow 2 svPhiSeries) ^ 2) ^ 2 := by
          rw [svPartSeries_mul_svPhiSeries]; ring
    _ = (1 + PowerSeries.X) * svTriSeries ^ 2 := by rw [← hT]

/-- Explicit cumulative triangular-sum formula for $[s^k] P_{\mathrm{odd}}(s)$. -/
theorem coeff_svSeriesPodd (k : ℕ) :
    svSeriesPodd.coeff k =
      (svTriSeries ^ 2).coeff k + 2 * ∑ j ∈ Finset.range k, (svTriSeries ^ 2).coeff j := by
  have hP : svSeriesPodd = svInvOneSubX * ((1 + PowerSeries.X) * svTriSeries ^ 2) := by
    rw [← one_sub_X_mul_svSeriesPodd, ← mul_assoc, svInvOneSubX_mul_one_sub_X, one_mul]
  rw [hP, show svInvOneSubX * ((1 + PowerSeries.X) * svTriSeries ^ 2) =
      (svInvOneSubX + svInvOneSubX * PowerSeries.X ^ 1) * svTriSeries ^ 2 by ring,
    add_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : (∑ x ∈ Finset.range (k + 1),
      svInvOneSubX.coeff x * (svTriSeries ^ 2).coeff (k - x)) =
      ∑ j ∈ Finset.range (k + 1), (svTriSeries ^ 2).coeff j := by
    simp only [coeff_svInvOneSubX, one_mul]
    rw [← Finset.sum_range_reflect (fun x ↦ (svTriSeries ^ 2).coeff x) (k + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ by congr 1
  have h2 : (∑ x ∈ Finset.range (k + 1),
      (svInvOneSubX * PowerSeries.X ^ 1).coeff x * (svTriSeries ^ 2).coeff (k - x)) =
      ∑ j ∈ Finset.range k, (svTriSeries ^ 2).coeff j := by
    rw [Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mul_X_pow', ↓reduceIte, Nat.succ_le_succ_iff, Nat.zero_le,
      coeff_svInvOneSubX, one_mul]
    have h0 : (if 1 ≤ (0 : ℕ) then (1 : ℤ) else 0) = 0 := by decide
    rw [h0, zero_mul, add_zero,
      ← Finset.sum_range_reflect (fun x ↦ (svTriSeries ^ 2).coeff x) k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k - (j + 1) = k - 1 - j by omega]
  rw [h1, h2, Finset.sum_range_succ]
  ring

/-- Key identity for bounding $T_{4A}(s) = \theta_4(s)^4 A(-s)$:
$(1 + X) \varphi(X^4)^2 T_{4A}(X) = (1 - X) \theta_4(X)^2 \varphi(X)^2$. -/
theorem one_add_X_mul_svSubPow_four_sq_mul_svSeriesT4A :
    (1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A =
      (1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2 := by
  have h6 : (svSubPow 2 svPhiSeries) ^ 6 *
      ((1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A) =
      (svSubPow 2 svPhiSeries) ^ 6 *
      ((1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2) := by
    calc (svSubPow 2 svPhiSeries) ^ 6 *
          ((1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A)
        = (svSubPow 4 svPhiSeries) ^ 2 * (svSubPow 2 svPhiSeries * svTheta4Series) ^ 2 *
            svTheta4Series ^ 2 * (svSubPow 2 svPhiSeries) *
            ((1 + PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 3 * svSeriesAneg) := by
            rw [svSeriesT4A]; ring
      _ = (svSubPow 4 svPhiSeries) ^ 2 * (svPhiSeries ^ 2) ^ 2 * svTheta4Series ^ 2 *
            (svSubPow 2 svPhiSeries) * ((1 - PowerSeries.X) * svTheta3Series) := by
            rw [svSubPow_two_svPhiSeries_mul_svTheta4Series,
              one_add_X_mul_svSubPow_two_cube_mul_svSeriesAneg]
      _ = (1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2 *
            (svSubPow 4 svPhiSeries) ^ 2 * svPhiSeries ^ 2 *
            (svSubPow 2 svPhiSeries * svTheta3Series) := by ring
      _ = (1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2 *
            (svPhiSeries * svSubPow 4 svPhiSeries * svNegX svPhiSeries) ^ 2 := by
            rw [svSubPow_two_svPhiSeries_mul_svTheta3Series]; ring
      _ = (svSubPow 2 svPhiSeries) ^ 6 *
            ((1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2) := by
            rw [svPhiSeries_mul_svSubPow_four_mul_svNegX]; ring
  have hinv := svSubPow_svPartSeries_mul_svPhiSeries (k := 2) (by omega)
  have hmul := congrArg ((svSubPow 2 svPartSeries) ^ 6 * ·) h6
  calc (1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A
      = (svSubPow 2 svPartSeries * svSubPow 2 svPhiSeries) ^ 6 *
          ((1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A) := by
          rw [hinv, one_pow, one_mul]
    _ = (svSubPow 2 svPartSeries) ^ 6 *
          ((svSubPow 2 svPhiSeries) ^ 6 *
            ((1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A)) := by ring
    _ = (svSubPow 2 svPartSeries) ^ 6 *
          ((svSubPow 2 svPhiSeries) ^ 6 *
            ((1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2)) := hmul
    _ = (svSubPow 2 svPartSeries * svSubPow 2 svPhiSeries) ^ 6 *
          ((1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2) := by ring
    _ = (1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2 := by
          rw [hinv, one_pow, one_mul]

end TauCeti
