module

public import PaperLib.Algebra.ClusterScattering.BoundedDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Mutation Homomorphisms and Conjugation Identity

Given a unimodular skew-symmetrizable matrix `B₀ : Matrix I I ℤ` (`hB₀ : B₀.IsSkewSymmetrizer d`,
`hU : IsUnit B₀.det`), a mutation index `k : I`, and `B' = squareMatrixMutation B₀ k`, this module
constructs the two piecewise-linear group homomorphisms linking the bounded-`n_k` subgroups of
`ScatteringGroup B₀ d (mutScale B₀ k * L')` to `ScatteringGroup B' d L'`:

- `mutGroupPos hB₀ hU k L' : boundedPosSubgroup hB₀ hU k →* ScatteringGroup B' d L'`
- `mutGroupNeg hB₀ hU k L' : boundedNegSubgroup hB₀ hU k →* ScatteringGroup B' d L'`

and establishes the exact conjugation identity across the initial wall `e_k^⊥`
(`mutGroup_conj_eq`): for `h_+ ∈ boundedPosSubgroup hB₀ hU k` with
`h_- = g_k⁻¹ * h_+ * g_k ∈ boundedNegSubgroup hB₀ hU k`,
`mutGroupNeg h_- = g'_k * mutGroupPos h_+ * (g'_k)⁻¹`.

## Main declarations

- `TauCeti.instDecidableBoundedPosPred`, `TauCeti.instDecidableBoundedNegPred`: decidability
  instances for `boundedPosPred` and `boundedNegPred`.
- `TauCeti.mutScale`, `TauCeti.one_le_mutScale`, `TauCeti.le_mutScale_mul`, `TauCeti.natMutPos`,
  `TauCeti.natMutNeg`, `TauCeti.boundedNegPred_mutation`, `TauCeti.boundedPosPred_mutation`,
  `TauCeti.toIntVec_natMutPos`, `TauCeti.toIntVec_natMutNeg`, `TauCeti.natMutPos_boundedPosPred`,
  `TauCeti.natMutNeg_boundedNegPred`, `TauCeti.natMutPos_involutive`,
  `TauCeti.natMutNeg_involutive`, `TauCeti.natMutPos_zero`, `TauCeti.natMutNeg_zero`,
  `TauCeti.natMutPos_add`, `TauCeti.natMutNeg_add`, `TauCeti.natMutPos_smul`,
  `TauCeti.natMutNeg_smul`, `TauCeti.natMutPos_isPrimVec`, `TauCeti.natMutNeg_isPrimVec`,
  `TauCeti.expDeg_natMutPos_le`, `TauCeti.expDeg_natMutNeg_le`, `TauCeti.dotQ_natMutPos`,
  `TauCeti.dotQ_natMutNeg`: nonnegative primal mutation maps, scaling, and dual pairing
  identities.
- `TauCeti.boundedPosSubalg`, `TauCeti.boundedNegSubalg`, `TauCeti.mutOpPosAlgHom`,
  `TauCeti.mutOpNegAlgHom`, `TauCeti.mutLiePos`, `TauCeti.mutLieNeg`: bounded-coordinate
  subalgebras, operator algebra homomorphisms, and Lie-algebra mutation maps.
- `TauCeti.mutGroupPos`, `TauCeti.mutGroupNeg`, `TauCeti.logMap_mutGroupPos`,
  `TauCeti.logMap_mutGroupNeg`, `TauCeti.mutGroupPos_mem_raySubgroup`,
  `TauCeti.mutGroupNeg_mem_raySubgroup`, `TauCeti.mutGroupPos_eq_one_of_gt`,
  `TauCeti.mutGroupNeg_eq_one_of_gt`, `TauCeti.mutGroup_conj_eq`: piecewise-linear mutation
  group homomorphisms, ray-subgroup transport, and the exact conjugation identity across `e_k^⊥`.
-/

@[expose] public section

namespace TauCeti

open PaperLib.Algebra.ClusterScattering

section MutationHomSection

/-! ### 1. Nonnegative Primal Mutation Maps `natMutPos` and `natMutNeg` -/

/-- Decidability instance for `boundedPosPred B₀ k n`. -/
instance instDecidableBoundedPosPred {I : Type*} [Fintype I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    Decidable (boundedPosPred B₀ k n) :=
  inferInstanceAs (Decidable ((n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁻ * (n j : ℤ)))

/-- Decidability instance for `boundedNegPred B₀ k n`. -/
instance instDecidableBoundedNegPred {I : Type*} [Fintype I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    Decidable (boundedNegPred B₀ k n) :=
  inferInstanceAs (Decidable ((n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁺ * (n j : ℤ)))

/-- Degree scaling factor `M = 1 + ∑ j, |B₀ k j|` bounding `expDeg (natMut ± n)` in terms of
`expDeg n`. -/
def mutScale {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) : ℕ :=
  1 + ∑ j : I, (|B₀ k j|).toNat

/-- The degree scaling factor `mutScale B₀ k` is at least `1`. -/
theorem one_le_mutScale {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) :
    1 ≤ mutScale B₀ k :=
  Nat.le_add_right 1 _

/-- Multiplying `L'` by `mutScale B₀ k` is at least `L'`. -/
theorem le_mutScale_mul {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) (L' : ℕ) :
    L' ≤ mutScale B₀ k * L' :=
  Nat.le_mul_of_pos_left L' (one_le_mutScale B₀ k)

/-- Nonnegative primal mutation `L_+` on `I → ℕ` (valid on `boundedPosPred B₀ k`). -/
def natMutPos {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) : I → ℕ :=
  fun i ↦ (mutPrimalPos B₀ k (toIntVec n) i).toNat

/-- Nonnegative primal mutation `L_-` on `I → ℕ` (valid on `boundedNegPred B₀ k`). -/
def natMutNeg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) : I → ℕ :=
  fun i ↦ (mutPrimalNeg B₀ k (toIntVec n) i).toNat

/-- Mutating `B₀` at `k` converts `boundedNegPred` into `boundedPosPred` in direction `k`. -/
theorem boundedNegPred_mutation {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedNegPred (squareMatrixMutation B₀ k) k n ↔ boundedPosPred B₀ k n := by
  rw [boundedNegPred_def, boundedPosPred_def]
  simp [posPart_neg]

/-- Mutating `B₀` at `k` converts `boundedPosPred` into `boundedNegPred` in direction `k`. -/
theorem boundedPosPred_mutation {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedPosPred (squareMatrixMutation B₀ k) k n ↔ boundedNegPred B₀ k n := by
  rw [boundedPosPred_def, boundedNegPred_def]
  simp [negPart_neg]

/-- On `boundedPosPred B₀ k n`, `natMutPos` lifts to `mutPrimalPos` under `toIntVec`. -/
theorem toIntVec_natMutPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {n : I → ℕ} (hn : boundedPosPred B₀ k n) :
    toIntVec (natMutPos B₀ k n) = mutPrimalPos B₀ k (toIntVec n) := by
  ext i
  simp only [toIntVec_apply, natMutPos]
  by_cases hi : i = k
  · rw [hi]; exact Int.toNat_of_nonneg ((boundedPosPred_iff_mutPrimalPos_nonneg B₀ k n).mp hn)
  · simp [mutPrimalPos_apply, hi]

/-- On `boundedNegPred B₀ k n`, `natMutNeg` lifts to `mutPrimalNeg` under `toIntVec`. -/
theorem toIntVec_natMutNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {n : I → ℕ} (hn : boundedNegPred B₀ k n) :
    toIntVec (natMutNeg B₀ k n) = mutPrimalNeg B₀ k (toIntVec n) := by
  ext i
  simp only [toIntVec_apply, natMutNeg]
  by_cases hi : i = k
  · rw [hi]; exact Int.toNat_of_nonneg ((boundedNegPred_iff_mutPrimalNeg_nonneg B₀ k n).mp hn)
  · simp [mutPrimalNeg_apply, hi]

/-- When `B₀ k k = 0`, `natMutPos B₀ k` preserves `boundedPosPred B₀ k`. -/
theorem natMutPos_boundedPosPred {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {n : I → ℕ} (hn : boundedPosPred B₀ k n) :
    boundedPosPred B₀ k (natMutPos B₀ k n) := by
  rw [boundedPosPred_iff_mutPrimalPos_nonneg, toIntVec_natMutPos hn,
    mutPrimalPos_involutive hkk]
  exact Int.natCast_nonneg (n k)

/-- When `B₀ k k = 0`, `natMutNeg B₀ k` preserves `boundedNegPred B₀ k`. -/
theorem natMutNeg_boundedNegPred {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {n : I → ℕ} (hn : boundedNegPred B₀ k n) :
    boundedNegPred B₀ k (natMutNeg B₀ k n) := by
  rw [boundedNegPred_iff_mutPrimalNeg_nonneg, toIntVec_natMutNeg hn,
    mutPrimalNeg_involutive hkk]
  exact Int.natCast_nonneg (n k)

/-- When `B₀ k k = 0`, `natMutPos B₀ k` is an involution on `boundedPosPred B₀ k`. -/
theorem natMutPos_involutive {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {n : I → ℕ} (hn : boundedPosPred B₀ k n) :
    natMutPos B₀ k (natMutPos B₀ k n) = n := by
  have h := toIntVec_natMutPos (natMutPos_boundedPosPred hkk hn)
  rw [toIntVec_natMutPos hn, mutPrimalPos_involutive hkk] at h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

/-- When `B₀ k k = 0`, `natMutNeg B₀ k` is an involution on `boundedNegPred B₀ k`. -/
theorem natMutNeg_involutive {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {n : I → ℕ} (hn : boundedNegPred B₀ k n) :
    natMutNeg B₀ k (natMutNeg B₀ k n) = n := by
  have h := toIntVec_natMutNeg (natMutNeg_boundedNegPred hkk hn)
  rw [toIntVec_natMutNeg hn, mutPrimalNeg_involutive hkk] at h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

/-- `natMutPos B₀ k` sends `0` to `0`. -/
theorem natMutPos_zero {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (k : I) :
    natMutPos B₀ k 0 = 0 := by
  ext i; simp [natMutPos, toIntVec_zero]

/-- `natMutNeg B₀ k` sends `0` to `0`. -/
theorem natMutNeg_zero {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (k : I) :
    natMutNeg B₀ k 0 = 0 := by
  ext i; simp [natMutNeg, toIntVec_zero]

/-- `natMutPos B₀ k` is additive on vectors satisfying `boundedPosPred B₀ k`. -/
theorem natMutPos_add {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {a b : I → ℕ}
    (ha : boundedPosPred B₀ k a) (hb : boundedPosPred B₀ k b) :
    natMutPos B₀ k (a + b) = natMutPos B₀ k a + natMutPos B₀ k b := by
  have h := toIntVec_natMutPos (boundedPosPred_add ha hb)
  rw [toIntVec_add, mutPrimalPos_add, ← toIntVec_natMutPos ha, ← toIntVec_natMutPos hb,
    ← toIntVec_add] at h
  ext i; exact Int.ofNat.inj (congr_fun h i)

/-- `natMutNeg B₀ k` is additive on vectors satisfying `boundedNegPred B₀ k`. -/
theorem natMutNeg_add {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {a b : I → ℕ}
    (ha : boundedNegPred B₀ k a) (hb : boundedNegPred B₀ k b) :
    natMutNeg B₀ k (a + b) = natMutNeg B₀ k a + natMutNeg B₀ k b := by
  have h := toIntVec_natMutNeg (boundedNegPred_add ha hb)
  rw [toIntVec_add, mutPrimalNeg_add, ← toIntVec_natMutNeg ha, ← toIntVec_natMutNeg hb,
    ← toIntVec_add] at h
  ext i; exact Int.ofNat.inj (congr_fun h i)

/-- `natMutPos B₀ k` commutes with `ℕ`-scalar multiplication on `boundedPosPred B₀ k`. -/
theorem natMutPos_smul {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (r : ℕ) {a : I → ℕ} (ha : boundedPosPred B₀ k a) :
    natMutPos B₀ k (r • a) = r • natMutPos B₀ k a := by
  by_cases hr : r = 0
  · subst hr; simp [natMutPos_zero]
  · have hra : boundedPosPred B₀ k (r • a) :=
      (boundedPosPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr ha
    have h := toIntVec_natMutPos hra
    have hsc1 : toIntVec (r • a) = (r : ℤ) • toIntVec a := by ext i; simp [toIntVec_apply]
    have hsc2 : toIntVec (r • natMutPos B₀ k a) = (r : ℤ) • toIntVec (natMutPos B₀ k a) := by
      ext i; simp [toIntVec_apply]
    rw [hsc1, mutPrimalPos_smul, ← toIntVec_natMutPos ha, ← hsc2] at h
    ext i; exact Int.ofNat.inj (congr_fun h i)

/-- `natMutNeg B₀ k` commutes with `ℕ`-scalar multiplication on `boundedNegPred B₀ k`. -/
theorem natMutNeg_smul {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (r : ℕ) {a : I → ℕ} (ha : boundedNegPred B₀ k a) :
    natMutNeg B₀ k (r • a) = r • natMutNeg B₀ k a := by
  by_cases hr : r = 0
  · subst hr; simp [natMutNeg_zero]
  · have hra : boundedNegPred B₀ k (r • a) :=
      (boundedNegPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr ha
    have h := toIntVec_natMutNeg hra
    have hsc1 : toIntVec (r • a) = (r : ℤ) • toIntVec a := by ext i; simp [toIntVec_apply]
    have hsc2 : toIntVec (r • natMutNeg B₀ k a) = (r : ℤ) • toIntVec (natMutNeg B₀ k a) := by
      ext i; simp [toIntVec_apply]
    rw [hsc1, mutPrimalNeg_smul, ← toIntVec_natMutNeg ha, ← hsc2] at h
    ext i; exact Int.ofNat.inj (congr_fun h i)

/-- When `B₀ k k = 0`, `natMutPos B₀ k` preserves primitivity on `boundedPosPred B₀ k`. -/
theorem natMutPos_isPrimVec {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {a : I → ℕ}
    (ha : boundedPosPred B₀ k a) (hprim : IsPrimVec a) :
    IsPrimVec (natMutPos B₀ k a) := by
  have hne : natMutPos B₀ k a ≠ 0 := fun hz ↦ hprim.1 (by
    have h := natMutPos_involutive hkk ha; rw [hz, natMutPos_zero] at h; exact h.symm)
  refine ⟨hne, ?_⟩
  set g := Finset.univ.gcd (natMutPos B₀ k a)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 ↦ hne (funext fun i ↦
    Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i)))
  set b : I → ℕ := fun i ↦ natMutPos B₀ k a i / g
  have hgb : g • b = natMutPos B₀ k a := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, b]
    exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hb_pred : boundedPosPred B₀ k b :=
    (boundedPosPred_smul_iff hg_pos).mp (hgb ▸ natMutPos_boundedPosPred hkk ha)
  have ha_eq : g • natMutPos B₀ k b = a := by
    rw [← natMutPos_smul g hb_pred, hgb, natMutPos_involutive hkk ha]
  have hgcd : g * Finset.univ.gcd (natMutPos B₀ k b) = 1 := by
    rw [← gcd_smul_natVec, ha_eq, hprim.2]
  exact Nat.eq_one_of_mul_eq_one_right hgcd

/-- When `B₀ k k = 0`, `natMutNeg B₀ k` preserves primitivity on `boundedNegPred B₀ k`. -/
theorem natMutNeg_isPrimVec {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {a : I → ℕ}
    (ha : boundedNegPred B₀ k a) (hprim : IsPrimVec a) :
    IsPrimVec (natMutNeg B₀ k a) := by
  have hne : natMutNeg B₀ k a ≠ 0 := fun hz ↦ hprim.1 (by
    have h := natMutNeg_involutive hkk ha; rw [hz, natMutNeg_zero] at h; exact h.symm)
  refine ⟨hne, ?_⟩
  set g := Finset.univ.gcd (natMutNeg B₀ k a)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 ↦ hne (funext fun i ↦
    Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i)))
  set b : I → ℕ := fun i ↦ natMutNeg B₀ k a i / g
  have hgb : g • b = natMutNeg B₀ k a := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, b]
    exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hb_pred : boundedNegPred B₀ k b :=
    (boundedNegPred_smul_iff hg_pos).mp (hgb ▸ natMutNeg_boundedNegPred hkk ha)
  have ha_eq : g • natMutNeg B₀ k b = a := by
    rw [← natMutNeg_smul g hb_pred, hgb, natMutNeg_involutive hkk ha]
  have hgcd : g * Finset.univ.gcd (natMutNeg B₀ k b) = 1 := by
    rw [← gcd_smul_natVec, ha_eq, hprim.2]
  exact Nat.eq_one_of_mul_eq_one_right hgcd

/-- Degree bound `expDeg (natMutPos B₀ k n) ≤ mutScale B₀ k * expDeg n` on `boundedPosPred`. -/
theorem expDeg_natMutPos_le {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {n : I → ℕ} (hn : boundedPosPred B₀ k n) :
    expDeg (natMutPos B₀ k n) ≤ mutScale B₀ k * expDeg n := by
  suffices hZ : (expDeg (natMutPos B₀ k n) : ℤ) ≤ ((mutScale B₀ k * expDeg n : ℕ) : ℤ) by
    exact_mod_cast hZ
  have hsum : (expDeg (natMutPos B₀ k n) : ℤ) = ∑ i : I, toIntVec (natMutPos B₀ k n) i := by
    simp [expDeg_def, toIntVec_apply]
  rw [hsum, toIntVec_natMutPos hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [mutPrimalPos_apply, ↓reduceIte]
  have hrest : ∑ i ∈ Finset.univ.erase k,
      (if i = k then -toIntVec n k + ∑ j : I, (B₀ k j)⁻ * toIntVec n j else toIntVec n i) ≤
      (expDeg n : ℤ) := by
    have heq : ∑ i ∈ Finset.univ.erase k,
        (if i = k then -toIntVec n k + ∑ j : I, (B₀ k j)⁻ * toIntVec n j else toIntVec n i) =
        ∑ i ∈ Finset.univ.erase k, (n i : ℤ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1, toIntVec_apply]
    rw [heq, expDeg_def, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    linarith [Int.natCast_nonneg (n k)]
  have hBsum : ∑ j : I, (B₀ k j)⁻ * toIntVec n j ≤
      (∑ j : I, ((|B₀ k j|).toNat : ℤ)) * (expDeg n : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle1 : (B₀ k j)⁻ ≤ |B₀ k j| := by
      unfold negPart
      have h1 : (0 : ℤ) ≤ |B₀ k j| := abs_nonneg _
      have h2 : -B₀ k j ≤ |B₀ k j| := neg_le_abs _
      exact max_le h2 h1
    have hle2 : ((|B₀ k j|).toNat : ℤ) = |B₀ k j| := Int.toNat_of_nonneg (abs_nonneg _)
    have hnj : (n j : ℤ) ≤ (expDeg n : ℤ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h1 : (B₀ k j)⁻ * (n j : ℤ) ≤ |B₀ k j| * (n j : ℤ) :=
      mul_le_mul_of_nonneg_right hle1 (Int.natCast_nonneg _)
    have h2 : |B₀ k j| * (n j : ℤ) ≤ |B₀ k j| * (expDeg n : ℤ) :=
      mul_le_mul_of_nonneg_left hnj (abs_nonneg _)
    rw [hle2]; simpa [toIntVec_apply] using le_trans h1 h2
  have hcast : ((mutScale B₀ k * expDeg n : ℕ) : ℤ) =
      (expDeg n : ℤ) + (∑ j : I, ((|B₀ k j|).toNat : ℤ)) * (expDeg n : ℤ) := by
    simp only [mutScale, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring
  rw [hcast]
  have hnk : (0 : ℤ) ≤ toIntVec n k := Int.natCast_nonneg (n k)
  linarith

/-- Degree bound `expDeg (natMutNeg B₀ k n) ≤ mutScale B₀ k * expDeg n` on `boundedNegPred`. -/
theorem expDeg_natMutNeg_le {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {n : I → ℕ} (hn : boundedNegPred B₀ k n) :
    expDeg (natMutNeg B₀ k n) ≤ mutScale B₀ k * expDeg n := by
  have hscale : mutScale (squareMatrixMutation B₀ k) k = mutScale B₀ k := by
    unfold mutScale; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hmut : natMutPos (squareMatrixMutation B₀ k) k n = natMutNeg B₀ k n := by
    ext i
    simp only [natMutPos, natMutNeg, mutPrimalPos_apply, mutPrimalNeg_apply,
      squareMatrixMutation_apply_row, negPart_neg]
  have h := expDeg_natMutPos_le (B₀ := squareMatrixMutation B₀ k) (k := k)
    ((boundedPosPred_mutation B₀ k n).mpr hn)
  rw [hscale, hmut] at h
  exact h

/-- Dual-adjoint pairing `dotQ d (natMutPos B₀ k n) (mutDualPosQ B₀ k q') = dotQ d n q'`. -/
theorem dotQ_natMutPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    {n : I → ℕ} (hn : boundedPosPred B₀ k n) (q' : I → ℚ) :
    dotQ d (natMutPos B₀ k n) (mutDualPosQ B₀ k q') = dotQ d n q' := by
  rw [dotQ_eq_weightedDotQ, dotQ_eq_weightedDotQ]
  have hrat1 : toRatVec (natMutPos B₀ k n) = fun i ↦ (mutPrimalPos B₀ k (toIntVec n) i : ℚ) := by
    ext i
    have h := congr_fun (toIntVec_natMutPos hn) i
    simp only [toIntVec_apply] at h
    simp only [toRatVec_apply, ← h, Int.cast_natCast]
  have hrat2 : toRatVec n = fun i ↦ (toIntVec n i : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  rw [hrat1, weightedDotQ_mutPrimalPos hB₀ k, mutDualPosQ_involutive, ← hrat2]

/-- Dual-adjoint pairing `dotQ d (natMutNeg B₀ k n) (mutDualNegQ B₀ k q') = dotQ d n q'`. -/
theorem dotQ_natMutNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    {n : I → ℕ} (hn : boundedNegPred B₀ k n) (q' : I → ℚ) :
    dotQ d (natMutNeg B₀ k n) (mutDualNegQ B₀ k q') = dotQ d n q' := by
  rw [dotQ_eq_weightedDotQ, dotQ_eq_weightedDotQ]
  have hrat1 : toRatVec (natMutNeg B₀ k n) = fun i ↦ (mutPrimalNeg B₀ k (toIntVec n) i : ℚ) := by
    ext i
    have h := congr_fun (toIntVec_natMutNeg hn) i
    simp only [toIntVec_apply] at h
    simp only [toRatVec_apply, ← h, Int.cast_natCast]
  have hrat2 : toRatVec n = fun i ↦ (toIntVec n i : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  rw [hrat1, weightedDotQ_mutPrimalNeg hB₀ k, mutDualNegQ_involutive, ← hrat2]

/-! ### 2. Subalgebras, Operator Homomorphisms, and Group Homomorphisms `mutGroupPos`/`Neg` -/

/-- Subalgebra of `TruncOp1 B₀ L` supported on `boundedPosPred B₀ k`. -/
def boundedPosSubalg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L : ℕ) : Subalgebra ℚ (TruncOp1 B₀ L) where
  carrier := {A | ∀ n m, A.toFun n m ≠ 0 → boundedPosPred B₀ k n}
  mul_mem' {A B} hA hB n m hne := by
    rw [TruncOp1.mul_apply] at hne
    split_ifs at hne with hL
    · obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hbP := hB a _ (left_ne_zero_of_mul hterm)
      have haP := hA (n - a) _ (right_ne_zero_of_mul hterm)
      rw [← natVec_add_sub_cancel (mem_boxFinset.mp ha)]
      exact boundedPosPred_add hbP haP
    · exact absurd rfl hne
  one_mem' n m hne := by
    by_cases hn : n = 0
    · subst hn; exact boundedPosPred_zero B₀ k
    · simp [hn] at hne
  add_mem' {A B} hA hB n m hne := by
    by_cases h1 : A.toFun n m = 0
    · apply hB n m; intro h2; apply hne; change A.toFun n m + B.toFun n m = 0; rw [h1, h2, add_zero]
    · exact hA n m h1
  zero_mem' _ _ hne := absurd rfl hne
  algebraMap_mem' q n m hne := by
    change (q • (1 : TruncOp1 B₀ L)).toFun n m ≠ 0 at hne
    by_cases hn : n = 0
    · subst hn; exact boundedPosPred_zero B₀ k
    · simp [hn] at hne

/-- Subalgebra of `TruncOp1 B₀ L` supported on `boundedNegPred B₀ k`. -/
def boundedNegSubalg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L : ℕ) : Subalgebra ℚ (TruncOp1 B₀ L) where
  carrier := {A | ∀ n m, A.toFun n m ≠ 0 → boundedNegPred B₀ k n}
  mul_mem' {A B} hA hB n m hne := by
    rw [TruncOp1.mul_apply] at hne
    split_ifs at hne with hL
    · obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hbP := hB a _ (left_ne_zero_of_mul hterm)
      have haP := hA (n - a) _ (right_ne_zero_of_mul hterm)
      rw [← natVec_add_sub_cancel (mem_boxFinset.mp ha)]
      exact boundedNegPred_add hbP haP
    · exact absurd rfl hne
  one_mem' n m hne := by
    by_cases hn : n = 0
    · subst hn; exact boundedNegPred_zero B₀ k
    · simp [hn] at hne
  add_mem' {A B} hA hB n m hne := by
    by_cases h1 : A.toFun n m = 0
    · apply hB n m; intro h2; apply hne; change A.toFun n m + B.toFun n m = 0; rw [h1, h2, add_zero]
    · exact hA n m h1
  zero_mem' _ _ hne := absurd rfl hne
  algebraMap_mem' q n m hne := by
    change (q • (1 : TruncOp1 B₀ L)).toFun n m ≠ 0 at hne
    by_cases hn : n = 0
    · subst hn; exact boundedNegPred_zero B₀ k
    · simp [hn] at hne

/-- Algebra homomorphism `T_+ : boundedPosSubalg B₀ k (M * L') →ₐ[ℚ] TruncOp1 B' L'`. -/
noncomputable def mutOpPosAlgHom {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ) :
    boundedPosSubalg B₀ k (mutScale B₀ k * L') →ₐ[ℚ] TruncOp1 (squareMatrixMutation B₀ k) L' where
  toFun A :=
    ⟨fun n' m' ↦
      if expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' then
        A.val.toFun (natMutPos B₀ k n') (mutDualPos B₀ k m')
      else 0,
      fun n' _ h ↦ by simp [not_le.mpr h]⟩
  map_one' := by
    ext n' m'
    dsimp only
    by_cases hn : n' = 0
    · subst hn
      simp [boundedPosPred_zero, natMutPos_zero]
    · by_cases hc : expDeg n' ≤ L' ∧ boundedPosPred B₀ k n'
      · have hne : natMutPos B₀ k n' ≠ 0 := by
          intro h0
          have hi := natMutPos_involutive (hB₀.apply_self k) hc.2
          rw [h0, natMutPos_zero] at hi
          exact hn hi.symm
        simp [hc, hn, hne]
      · simp [hc, hn]
  map_mul' A B := by
    ext n' m'
    dsimp only
    by_cases hc : expDeg n' ≤ L' ∧ boundedPosPred B₀ k n'
    · obtain ⟨hL', hbn'⟩ := hc
      set n := natMutPos B₀ k n'
      have hn_deg : expDeg n ≤ mutScale B₀ k * L' :=
        le_trans (expDeg_natMutPos_le hbn') (Nat.mul_le_mul_left _ hL')
      simp only [hL', hbn', and_self, ↓reduceIte, Subalgebra.coe_mul, TruncOp1.mul_apply, hn_deg]
      -- Match nonzero summands via the involutive bijection `a ↦ natMutPos B₀ k a`
      have hLHS : ∑ a ∈ boxFinset n,
            B.val.toFun a (mutDualPos B₀ k m') *
              A.val.toFun (n - a) (mutDualPos B₀ k m' + pStar B₀ (toIntVec a)) =
          ∑ a ∈ (boxFinset n).filter (fun a ↦ boundedPosPred B₀ k a ∧ boundedPosPred B₀ k (n - a)),
            B.val.toFun a (mutDualPos B₀ k m') *
              A.val.toFun (n - a) (mutDualPos B₀ k m' + pStar B₀ (toIntVec a)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨ha,
          B.prop a _ (left_ne_zero_of_mul hnz), A.prop (n - a) _ (right_ne_zero_of_mul hnz)⟩)
      have hRHS : ∑ a' ∈ boxFinset n',
            (if expDeg a' ≤ L' ∧ boundedPosPred B₀ k a' then
              B.val.toFun (natMutPos B₀ k a') (mutDualPos B₀ k m') else 0) *
            (if expDeg (n' - a') ≤ L' ∧ boundedPosPred B₀ k (n' - a') then
              A.val.toFun (natMutPos B₀ k (n' - a'))
                (mutDualPos B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a')))
              else 0) =
          ∑ a' ∈ (boxFinset n').filter
              (fun a' ↦ boundedPosPred B₀ k a' ∧ boundedPosPred B₀ k (n' - a')),
            B.val.toFun (natMutPos B₀ k a') (mutDualPos B₀ k m') *
            A.val.toFun (natMutPos B₀ k (n' - a'))
              (mutDualPos B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a'))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (boxFinset n')
          (fun a' ↦ boundedPosPred B₀ k a' ∧ boundedPosPred B₀ k (n' - a'))]
        have hzero : ∑ a' ∈ (boxFinset n').filter
            (fun a' ↦ ¬(boundedPosPred B₀ k a' ∧ boundedPosPred B₀ k (n' - a'))),
            (if expDeg a' ≤ L' ∧ boundedPosPred B₀ k a' then
              B.val.toFun (natMutPos B₀ k a') (mutDualPos B₀ k m') else 0) *
            (if expDeg (n' - a') ≤ L' ∧ boundedPosPred B₀ k (n' - a') then
              A.val.toFun (natMutPos B₀ k (n' - a'))
                (mutDualPos B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a')))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun a' ha' ↦ ?_
          have hnot := (Finset.mem_filter.mp ha').2
          by_cases h1 : boundedPosPred B₀ k a'
          · have h2 : ¬ boundedPosPred B₀ k (n' - a') := fun h ↦ hnot ⟨h1, h⟩
            simp [h2]
          · simp [h1]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha'
        have han' : a' ≤ n' := mem_boxFinset.mp hbox
        have haL' : expDeg a' ≤ L' := le_trans (expDeg_le_of_le han') hL'
        have hbL' : expDeg (n' - a') ≤ L' := by have := expDeg_add_sub han'; omega
        simp [haL', hbL', h1, h2]
      rw [hLHS, hRHS]
      refine Finset.sum_bij (fun a _ ↦ natMutPos B₀ k a) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha
        have hsum_eq : natMutPos B₀ k a + natMutPos B₀ k (n - a) = n' := by
          rw [← natMutPos_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox),
            natMutPos_involutive (hB₀.apply_self k) hbn']
        have hle : natMutPos B₀ k a ≤ n' := hsum_eq ▸ le_self_add
        have hsub : n' - natMutPos B₀ k a = natMutPos B₀ k (n - a) := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr hle,
          natMutPos_boundedPosPred (hB₀.apply_self k) h1,
          hsub ▸ natMutPos_boundedPosPred (hB₀.apply_self k) h2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.mp ha₁).2.1
        have h2 := (Finset.mem_filter.mp ha₂).2.1
        have := congrArg (natMutPos B₀ k) heq
        rwa [natMutPos_involutive (hB₀.apply_self k) h1,
          natMutPos_involutive (hB₀.apply_self k) h2] at this
      · intro a' ha'
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha'
        have hsum_eq : natMutPos B₀ k a' + natMutPos B₀ k (n' - a') = n := by
          rw [← natMutPos_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox)]
        have hle : natMutPos B₀ k a' ≤ n := hsum_eq ▸ le_self_add
        have hsub : n - natMutPos B₀ k a' = natMutPos B₀ k (n' - a') := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        refine ⟨natMutPos B₀ k a', Finset.mem_filter.mpr ⟨mem_boxFinset.mpr hle,
          natMutPos_boundedPosPred (hB₀.apply_self k) h1,
          hsub ▸ natMutPos_boundedPosPred (hB₀.apply_self k) h2⟩,
          natMutPos_involutive (hB₀.apply_self k) h1⟩
      · intro a ha
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha
        have hsum_eq : natMutPos B₀ k a + natMutPos B₀ k (n - a) = n' := by
          rw [← natMutPos_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox),
            natMutPos_involutive (hB₀.apply_self k) hbn']
        have hsub : n' - natMutPos B₀ k a = natMutPos B₀ k (n - a) := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        have hp_shift : mutDualPos B₀ k (m' +
            pStar (squareMatrixMutation B₀ k) (toIntVec (natMutPos B₀ k a))) =
            mutDualPos B₀ k m' + pStar B₀ (toIntVec a) := by
          rw [mutDualPos_add, toIntVec_natMutPos h1,
            ← mutDualPos_pStar_mutPrimalPos hB₀ k (mutPrimalPos B₀ k (toIntVec a)),
            mutPrimalPos_involutive (hB₀.apply_self k),
            mutDualPos_involutive B₀ k]
        rw [natMutPos_involutive (hB₀.apply_self k) h1, hp_shift, hsub,
          natMutPos_involutive (hB₀.apply_self k) h2]
    · simp only [hc, ↓reduceIte]
      by_cases hL' : expDeg n' ≤ L'
      · have hnb : ¬ boundedPosPred B₀ k n' := fun h ↦ hc ⟨hL', h⟩
        simp only [TruncOp1.mul_apply, hL', ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a' ha' ↦ ?_
        by_cases h1 : boundedPosPred B₀ k a'
        · have h2 : ¬ boundedPosPred B₀ k (n' - a') := fun h2 ↦
            hnb (natVec_add_sub_cancel (mem_boxFinset.mp ha') ▸ boundedPosPred_add h1 h2)
          simp [h2]
        · simp [h1]
      · simp [TruncOp1.mul_apply, hL']
  map_zero' := by ext n' m'; simp
  map_add' A B := by
    ext n' m'
    dsimp only
    by_cases hc : expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' <;> simp [hc]
  commutes' q := by
    ext n' m'
    change (if expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' then
        (q • (1 : TruncOp1 B₀ (mutScale B₀ k * L'))).toFun (natMutPos B₀ k n') (mutDualPos B₀ k m')
      else 0) = (q • (1 : TruncOp1 (squareMatrixMutation B₀ k) L')).toFun n' m'
    by_cases hn : n' = 0
    · subst hn
      simp [boundedPosPred_zero, natMutPos_zero]
    · by_cases hc : expDeg n' ≤ L' ∧ boundedPosPred B₀ k n'
      · have hne : natMutPos B₀ k n' ≠ 0 := by
          intro h0
          have hi := natMutPos_involutive (hB₀.apply_self k) hc.2
          rw [h0, natMutPos_zero] at hi
          exact hn hi.symm
        simp [hc, hn, hne]
      · simp [hc, hn]

/-- Algebra homomorphism `T_- : boundedNegSubalg B₀ k (M * L') →ₐ[ℚ] TruncOp1 B' L'`. -/
noncomputable def mutOpNegAlgHom {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ) :
    boundedNegSubalg B₀ k (mutScale B₀ k * L') →ₐ[ℚ] TruncOp1 (squareMatrixMutation B₀ k) L' where
  toFun A :=
    ⟨fun n' m' ↦
      if expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' then
        A.val.toFun (natMutNeg B₀ k n') (mutDualNeg B₀ k m')
      else 0,
      fun n' _ h ↦ by simp [not_le.mpr h]⟩
  map_one' := by
    ext n' m'
    dsimp only
    by_cases hn : n' = 0
    · subst hn
      simp [boundedNegPred_zero, natMutNeg_zero]
    · by_cases hc : expDeg n' ≤ L' ∧ boundedNegPred B₀ k n'
      · have hne : natMutNeg B₀ k n' ≠ 0 := by
          intro h0
          have hi := natMutNeg_involutive (hB₀.apply_self k) hc.2
          rw [h0, natMutNeg_zero] at hi
          exact hn hi.symm
        simp [hc, hn, hne]
      · simp [hc, hn]
  map_mul' A B := by
    ext n' m'
    dsimp only
    by_cases hc : expDeg n' ≤ L' ∧ boundedNegPred B₀ k n'
    · obtain ⟨hL', hbn'⟩ := hc
      set n := natMutNeg B₀ k n'
      have hn_deg : expDeg n ≤ mutScale B₀ k * L' :=
        le_trans (expDeg_natMutNeg_le hbn') (Nat.mul_le_mul_left _ hL')
      simp only [hL', hbn', and_self, ↓reduceIte, Subalgebra.coe_mul, TruncOp1.mul_apply, hn_deg]
      have hLHS : ∑ a ∈ boxFinset n,
            B.val.toFun a (mutDualNeg B₀ k m') *
              A.val.toFun (n - a) (mutDualNeg B₀ k m' + pStar B₀ (toIntVec a)) =
          ∑ a ∈ (boxFinset n).filter (fun a ↦ boundedNegPred B₀ k a ∧ boundedNegPred B₀ k (n - a)),
            B.val.toFun a (mutDualNeg B₀ k m') *
              A.val.toFun (n - a) (mutDualNeg B₀ k m' + pStar B₀ (toIntVec a)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨ha,
          B.prop a _ (left_ne_zero_of_mul hnz), A.prop (n - a) _ (right_ne_zero_of_mul hnz)⟩)
      have hRHS : ∑ a' ∈ boxFinset n',
            (if expDeg a' ≤ L' ∧ boundedNegPred B₀ k a' then
              B.val.toFun (natMutNeg B₀ k a') (mutDualNeg B₀ k m') else 0) *
            (if expDeg (n' - a') ≤ L' ∧ boundedNegPred B₀ k (n' - a') then
              A.val.toFun (natMutNeg B₀ k (n' - a'))
                (mutDualNeg B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a')))
              else 0) =
          ∑ a' ∈ (boxFinset n').filter
              (fun a' ↦ boundedNegPred B₀ k a' ∧ boundedNegPred B₀ k (n' - a')),
            B.val.toFun (natMutNeg B₀ k a') (mutDualNeg B₀ k m') *
            A.val.toFun (natMutNeg B₀ k (n' - a'))
              (mutDualNeg B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a'))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (boxFinset n')
          (fun a' ↦ boundedNegPred B₀ k a' ∧ boundedNegPred B₀ k (n' - a'))]
        have hzero : ∑ a' ∈ (boxFinset n').filter
            (fun a' ↦ ¬(boundedNegPred B₀ k a' ∧ boundedNegPred B₀ k (n' - a'))),
            (if expDeg a' ≤ L' ∧ boundedNegPred B₀ k a' then
              B.val.toFun (natMutNeg B₀ k a') (mutDualNeg B₀ k m') else 0) *
            (if expDeg (n' - a') ≤ L' ∧ boundedNegPred B₀ k (n' - a') then
              A.val.toFun (natMutNeg B₀ k (n' - a'))
                (mutDualNeg B₀ k (m' + pStar (squareMatrixMutation B₀ k) (toIntVec a')))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun a' ha' ↦ ?_
          have hnot := (Finset.mem_filter.mp ha').2
          by_cases h1 : boundedNegPred B₀ k a'
          · have h2 : ¬ boundedNegPred B₀ k (n' - a') := fun h ↦ hnot ⟨h1, h⟩
            simp [h2]
          · simp [h1]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha'
        have han' : a' ≤ n' := mem_boxFinset.mp hbox
        have haL' : expDeg a' ≤ L' := le_trans (expDeg_le_of_le han') hL'
        have hbL' : expDeg (n' - a') ≤ L' := by have := expDeg_add_sub han'; omega
        simp [haL', hbL', h1, h2]
      rw [hLHS, hRHS]
      refine Finset.sum_bij (fun a _ ↦ natMutNeg B₀ k a) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha
        have hsum_eq : natMutNeg B₀ k a + natMutNeg B₀ k (n - a) = n' := by
          rw [← natMutNeg_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox),
            natMutNeg_involutive (hB₀.apply_self k) hbn']
        have hle : natMutNeg B₀ k a ≤ n' := hsum_eq ▸ le_self_add
        have hsub : n' - natMutNeg B₀ k a = natMutNeg B₀ k (n - a) := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr hle,
          natMutNeg_boundedNegPred (hB₀.apply_self k) h1,
          hsub ▸ natMutNeg_boundedNegPred (hB₀.apply_self k) h2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.mp ha₁).2.1
        have h2 := (Finset.mem_filter.mp ha₂).2.1
        have := congrArg (natMutNeg B₀ k) heq
        rwa [natMutNeg_involutive (hB₀.apply_self k) h1,
          natMutNeg_involutive (hB₀.apply_self k) h2] at this
      · intro a' ha'
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha'
        have hsum_eq : natMutNeg B₀ k a' + natMutNeg B₀ k (n' - a') = n := by
          rw [← natMutNeg_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox)]
        have hle : natMutNeg B₀ k a' ≤ n := hsum_eq ▸ le_self_add
        have hsub : n - natMutNeg B₀ k a' = natMutNeg B₀ k (n' - a') := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        refine ⟨natMutNeg B₀ k a', Finset.mem_filter.mpr ⟨mem_boxFinset.mpr hle,
          natMutNeg_boundedNegPred (hB₀.apply_self k) h1,
          hsub ▸ natMutNeg_boundedNegPred (hB₀.apply_self k) h2⟩,
          natMutNeg_involutive (hB₀.apply_self k) h1⟩
      · intro a ha
        obtain ⟨hbox, h1, h2⟩ := Finset.mem_filter.mp ha
        have hsum_eq : natMutNeg B₀ k a + natMutNeg B₀ k (n - a) = n' := by
          rw [← natMutNeg_add h1 h2, natVec_add_sub_cancel (mem_boxFinset.mp hbox),
            natMutNeg_involutive (hB₀.apply_self k) hbn']
        have hsub : n' - natMutNeg B₀ k a = natMutNeg B₀ k (n - a) := by
          ext i; have := congr_fun hsum_eq i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        have hp_shift : mutDualNeg B₀ k (m' +
            pStar (squareMatrixMutation B₀ k) (toIntVec (natMutNeg B₀ k a))) =
            mutDualNeg B₀ k m' + pStar B₀ (toIntVec a) := by
          rw [mutDualNeg_add, toIntVec_natMutNeg h1,
            ← mutDualNeg_pStar_mutPrimalNeg hB₀ k (mutPrimalNeg B₀ k (toIntVec a)),
            mutPrimalNeg_involutive (hB₀.apply_self k),
            mutDualNeg_involutive B₀ k]
        rw [natMutNeg_involutive (hB₀.apply_self k) h1, hp_shift, hsub,
          natMutNeg_involutive (hB₀.apply_self k) h2]
    · simp only [hc, ↓reduceIte]
      by_cases hL' : expDeg n' ≤ L'
      · have hnb : ¬ boundedNegPred B₀ k n' := fun h ↦ hc ⟨hL', h⟩
        simp only [TruncOp1.mul_apply, hL', ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a' ha' ↦ ?_
        by_cases h1 : boundedNegPred B₀ k a'
        · have h2 : ¬ boundedNegPred B₀ k (n' - a') := fun h2 ↦
            hnb (natVec_add_sub_cancel (mem_boxFinset.mp ha') ▸ boundedNegPred_add h1 h2)
          simp [h2]
        · simp [h1]
      · simp [TruncOp1.mul_apply, hL']
  map_zero' := by ext n' m'; simp
  map_add' A B := by
    ext n' m'
    dsimp only
    by_cases hc : expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' <;> simp [hc]
  commutes' q := by
    ext n' m'
    change (if expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' then
        (q • (1 : TruncOp1 B₀ (mutScale B₀ k * L'))).toFun (natMutNeg B₀ k n') (mutDualNeg B₀ k m')
      else 0) = (q • (1 : TruncOp1 (squareMatrixMutation B₀ k) L')).toFun n' m'
    by_cases hn : n' = 0
    · subst hn
      simp [boundedNegPred_zero, natMutNeg_zero]
    · by_cases hc : expDeg n' ≤ L' ∧ boundedNegPred B₀ k n'
      · have hne : natMutNeg B₀ k n' ≠ 0 := by
          intro h0
          have hi := natMutNeg_involutive (hB₀.apply_self k) hc.2
          rw [h0, natMutNeg_zero] at hi
          exact hn hi.symm
        simp [hc, hn, hne]
      · simp [hc, hn]

/-- Lie-algebra map `φ_+ : ScatteringLie I (M * L') → ScatteringLie I L'`. -/
noncomputable def mutLiePos {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L')) : ScatteringLie I L' where
  coeff n' := if expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' then X.coeff (natMutPos B₀ k n') else 0
  coeff_zero := by simp [natMutPos_zero, X.coeff_zero]
  zero_of_gt n' h := by simp [not_le.mpr h]

/-- Lie-algebra map `φ_- : ScatteringLie I (M * L') → ScatteringLie I L'`. -/
noncomputable def mutLieNeg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L')) : ScatteringLie I L' where
  coeff n' := if expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' then X.coeff (natMutNeg B₀ k n') else 0
  coeff_zero := by simp [natMutNeg_zero, X.coeff_zero]
  zero_of_gt n' h := by simp [not_le.mpr h]

/-- Coefficient evaluation of `mutLiePos B₀ k L' X`. -/
@[simp] theorem mutLiePos_coeff {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L')) (n' : I → ℕ) :
    (mutLiePos B₀ k L' X).coeff n' =
      if expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' then X.coeff (natMutPos B₀ k n') else 0 := rfl

/-- Coefficient evaluation of `mutLieNeg B₀ k L' X`. -/
@[simp] theorem mutLieNeg_coeff {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L')) (n' : I → ℕ) :
    (mutLieNeg B₀ k L' X).coeff n' =
      if expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' then X.coeff (natMutNeg B₀ k n') else 0 := rfl

private theorem aeval_expPoly_subalg_mem {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} {S : Subalgebra ℚ (TruncOp1 B₀ L)}
    {A : TruncOp1 B₀ L} (hA : A ∈ S) :
    TruncOp1.exp A ∈ S := by
  rw [TruncOp1.exp_def, expPoly_def, map_sum]
  refine S.sum_mem fun r _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hA r)

private theorem op_mem_boundedPosSubalg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det} {k : I}
    {g : ScatteringGroup B₀ d L} (hg : g ∈ boundedPosSubgroup hB₀ hU k) :
    g.op ∈ boundedPosSubalg B₀ k L := by
  rw [← expMap_logMap hB₀ hU g, expMap_op]
  refine aeval_expPoly_subalg_mem fun n m hne ↦ ?_
  rw [lieOp_apply] at hne
  exact hg n (left_ne_zero_of_mul hne)

private theorem op_mem_boundedNegSubalg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det} {k : I}
    {g : ScatteringGroup B₀ d L} (hg : g ∈ boundedNegSubgroup hB₀ hU k) :
    g.op ∈ boundedNegSubalg B₀ k L := by
  rw [← expMap_logMap hB₀ hU g, expMap_op]
  refine aeval_expPoly_subalg_mem fun n m hne ↦ ?_
  rw [lieOp_apply] at hne
  exact hg n (left_ne_zero_of_mul hne)

private theorem mutOpPosAlgHom_lieOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L'))
    (hX : lieOp B₀ d (mutScale B₀ k * L') X ∈ boundedPosSubalg B₀ k (mutScale B₀ k * L')) :
    mutOpPosAlgHom hB₀ k L' ⟨lieOp B₀ d (mutScale B₀ k * L') X, hX⟩ =
      lieOp (squareMatrixMutation B₀ k) d L' (mutLiePos B₀ k L' X) := by
  ext n' m'
  change (if expDeg n' ≤ L' ∧ boundedPosPred B₀ k n' then
      (lieOp B₀ d (mutScale B₀ k * L') X).toFun (natMutPos B₀ k n') (mutDualPos B₀ k m')
    else 0) = _
  by_cases hc : expDeg n' ≤ L' ∧ boundedPosPred B₀ k n'
  · simp only [hc.1, hc.2, and_self, ↓reduceIte, lieOp_apply, mutLiePos_coeff]
    congr 1
    rw [toIntVec_natMutPos hc.2, weightedDot_mutPrimalPos hB₀ k, mutDualPos_involutive]
  · simp [hc, lieOp_apply]

private theorem mutOpNegAlgHom_lieOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (X : ScatteringLie I (mutScale B₀ k * L'))
    (hX : lieOp B₀ d (mutScale B₀ k * L') X ∈ boundedNegSubalg B₀ k (mutScale B₀ k * L')) :
    mutOpNegAlgHom hB₀ k L' ⟨lieOp B₀ d (mutScale B₀ k * L') X, hX⟩ =
      lieOp (squareMatrixMutation B₀ k) d L' (mutLieNeg B₀ k L' X) := by
  ext n' m'
  change (if expDeg n' ≤ L' ∧ boundedNegPred B₀ k n' then
      (lieOp B₀ d (mutScale B₀ k * L') X).toFun (natMutNeg B₀ k n') (mutDualNeg B₀ k m')
    else 0) = _
  by_cases hc : expDeg n' ≤ L' ∧ boundedNegPred B₀ k n'
  · simp only [hc.1, hc.2, and_self, ↓reduceIte, lieOp_apply, mutLieNeg_coeff]
    congr 1
    rw [toIntVec_natMutNeg hc.2, weightedDot_mutPrimalNeg hB₀ k, mutDualNeg_involutive]
  · simp [hc, lieOp_apply]

private theorem mutOpPosAlgHom_exp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (A : boundedPosSubalg B₀ k (mutScale B₀ k * L')) (hA0 : ∀ m, A.val.toFun 0 m = 0) :
    mutOpPosAlgHom hB₀ k L' ⟨TruncOp1.exp A.val, aeval_expPoly_subalg_mem A.prop⟩ =
      TruncOp1.exp (mutOpPosAlgHom hB₀ k L' A) := by
  have hsub : (⟨TruncOp1.exp A.val, aeval_expPoly_subalg_mem A.prop⟩ :
      boundedPosSubalg B₀ k (mutScale B₀ k * L')) =
      Polynomial.aeval A (expPoly (mutScale B₀ k * L')) := by
    apply Subtype.ext
    dsimp only
    rw [TruncOp1.exp_def]
    exact Polynomial.aeval_algHom_apply
      (boundedPosSubalg B₀ k (mutScale B₀ k * L')).val A (expPoly _)
  rw [hsub, ← Polynomial.aeval_algHom_apply, TruncOp1.exp_def]
  have hT0 : ∀ m', (mutOpPosAlgHom hB₀ k L' A).toFun 0 m' = 0 := fun m' ↦ by
    change (if expDeg (0 : I → ℕ) ≤ L' ∧ boundedPosPred B₀ k 0 then
        A.val.toFun (natMutPos B₀ k 0) (mutDualPos B₀ k m') else 0) = 0
    simp [natMutPos_zero, hA0]
  refine aeval_eq_of_polyModEq (TruncOp1.pow_succ_eq_zero hT0) ?_
  intro r hr
  rw [coeff_expPoly, coeff_expPoly]
  have hrM : r ≤ mutScale B₀ k * L' := le_trans hr (le_mutScale_mul B₀ k L')
  simp [hr, hrM]

private theorem mutOpNegAlgHom_exp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (A : boundedNegSubalg B₀ k (mutScale B₀ k * L')) (hA0 : ∀ m, A.val.toFun 0 m = 0) :
    mutOpNegAlgHom hB₀ k L' ⟨TruncOp1.exp A.val, aeval_expPoly_subalg_mem A.prop⟩ =
      TruncOp1.exp (mutOpNegAlgHom hB₀ k L' A) := by
  have hsub : (⟨TruncOp1.exp A.val, aeval_expPoly_subalg_mem A.prop⟩ :
      boundedNegSubalg B₀ k (mutScale B₀ k * L')) =
      Polynomial.aeval A (expPoly (mutScale B₀ k * L')) := by
    apply Subtype.ext
    dsimp only
    rw [TruncOp1.exp_def]
    exact Polynomial.aeval_algHom_apply
      (boundedNegSubalg B₀ k (mutScale B₀ k * L')).val A (expPoly _)
  rw [hsub, ← Polynomial.aeval_algHom_apply, TruncOp1.exp_def]
  have hT0 : ∀ m', (mutOpNegAlgHom hB₀ k L' A).toFun 0 m' = 0 := fun m' ↦ by
    change (if expDeg (0 : I → ℕ) ≤ L' ∧ boundedNegPred B₀ k 0 then
        A.val.toFun (natMutNeg B₀ k 0) (mutDualNeg B₀ k m') else 0) = 0
    simp [natMutNeg_zero, hA0]
  refine aeval_eq_of_polyModEq (TruncOp1.pow_succ_eq_zero hT0) ?_
  intro r hr
  rw [coeff_expPoly, coeff_expPoly]
  have hrM : r ≤ mutScale B₀ k * L' := le_trans hr (le_mutScale_mul B₀ k L')
  simp [hr, hrM]

/-- Group homomorphism `Φ_+ : boundedPosSubgroup hB₀ hU k (M * L') →* ScatteringGroup B' d L'`. -/
noncomputable def mutGroupPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ) :
    boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k →*
      ScatteringGroup (squareMatrixMutation B₀ k) d L' where
  toFun g := expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
    (mutLiePos B₀ k L' (logMap g.val))
  map_one' := by
    have h0 : mutLiePos B₀ k L' (logMap (1 : ScatteringGroup B₀ d (mutScale B₀ k * L'))) = 0 := by
      ext n'; simp [logMap_one hB₀ hU]
    change expMap _ _ (mutLiePos B₀ k L' (logMap 1)) = 1
    rw [h0, expMap_zero]
  map_mul' g₁ g₂ := by
    apply ScatteringGroup.ext
    have hop : ∀ g : boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k,
        (expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
          (mutLiePos B₀ k L' (logMap g.val))).op =
        mutOpPosAlgHom hB₀ k L' ⟨g.val.op, op_mem_boundedPosSubalg g.prop⟩ := by
      intro g
      have hlie : lieOp B₀ d (mutScale B₀ k * L') (logMap g.val) ∈
          boundedPosSubalg B₀ k (mutScale B₀ k * L') := fun n m hne ↦ by
        rw [lieOp_apply] at hne; exact g.prop n (left_ne_zero_of_mul hne)
      rw [expMap_op, ← mutOpPosAlgHom_lieOp hB₀ k L' (logMap g.val) hlie,
        ← mutOpPosAlgHom_exp hB₀ k L' ⟨lieOp B₀ d _ (logMap g.val), hlie⟩
          (lieOp_apply_zero _)]
      congr 1; apply Subtype.ext; dsimp only
      rw [← expMap_op (hB₀ := hB₀) (hU := hU), expMap_logMap hB₀ hU]
    rw [hop (g₁ * g₂), ScatteringGroup.mul_op, hop g₁, hop g₂, ← map_mul]
    congr 1

/-- Group homomorphism `Φ_- : boundedNegSubgroup hB₀ hU k (M * L') →* ScatteringGroup B' d L'`. -/
noncomputable def mutGroupNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ) :
    boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k →*
      ScatteringGroup (squareMatrixMutation B₀ k) d L' where
  toFun g := expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
    (mutLieNeg B₀ k L' (logMap g.val))
  map_one' := by
    have h0 : mutLieNeg B₀ k L' (logMap (1 : ScatteringGroup B₀ d (mutScale B₀ k * L'))) = 0 := by
      ext n'; simp [logMap_one hB₀ hU]
    change expMap _ _ (mutLieNeg B₀ k L' (logMap 1)) = 1
    rw [h0, expMap_zero]
  map_mul' g₁ g₂ := by
    apply ScatteringGroup.ext
    have hop : ∀ g : boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k,
        (expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
          (mutLieNeg B₀ k L' (logMap g.val))).op =
        mutOpNegAlgHom hB₀ k L' ⟨g.val.op, op_mem_boundedNegSubalg g.prop⟩ := by
      intro g
      have hlie : lieOp B₀ d (mutScale B₀ k * L') (logMap g.val) ∈
          boundedNegSubalg B₀ k (mutScale B₀ k * L') := fun n m hne ↦ by
        rw [lieOp_apply] at hne; exact g.prop n (left_ne_zero_of_mul hne)
      rw [expMap_op, ← mutOpNegAlgHom_lieOp hB₀ k L' (logMap g.val) hlie,
        ← mutOpNegAlgHom_exp hB₀ k L' ⟨lieOp B₀ d _ (logMap g.val), hlie⟩
          (lieOp_apply_zero _)]
      congr 1; apply Subtype.ext; dsimp only
      rw [← expMap_op (hB₀ := hB₀) (hU := hU), expMap_logMap hB₀ hU]
    rw [hop (g₁ * g₂), ScatteringGroup.mul_op, hop g₁, hop g₂, ← map_mul]
    congr 1

/-- `logMap` intertwines `mutGroupPos` with `mutLiePos`. -/
theorem logMap_mutGroupPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    (g : boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k) :
    logMap (mutGroupPos hB₀ hU k L' g) = mutLiePos B₀ k L' (logMap g.val) :=
  logMap_expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) _

/-- `logMap` intertwines `mutGroupNeg` with `mutLieNeg`. -/
theorem logMap_mutGroupNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    (g : boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k) :
    logMap (mutGroupNeg hB₀ hU k L' g) = mutLieNeg B₀ k L' (logMap g.val) :=
  logMap_expMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) _

/-- `mutGroupPos` maps the `natMutPos B₀ k a'`-ray subgroup into the `a'`-ray subgroup. -/
theorem mutGroupPos_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    {a' : I → ℕ} (ha' : boundedPosPred B₀ k a')
    {g : boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k}
    (hg : g.val ∈ raySubgroup hB₀ hU (natMutPos B₀ k a')) :
    mutGroupPos hB₀ hU k L' g ∈
      raySubgroup (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) a' := by
  intro n' hne
  rw [logMap_mutGroupPos, mutLiePos_coeff] at hne
  split_ifs at hne with hc
  · obtain ⟨r, hr⟩ := hg (natMutPos B₀ k n') hne
    refine ⟨r, ?_⟩
    have h := congrArg (natMutPos B₀ k) hr
    rw [natMutPos_involutive (hB₀.apply_self k) hc.2,
      natMutPos_smul r (natMutPos_boundedPosPred (hB₀.apply_self k) ha'),
      natMutPos_involutive (hB₀.apply_self k) ha'] at h
    exact h
  · exact absurd rfl hne

/-- `mutGroupNeg` maps the `natMutNeg B₀ k a'`-ray subgroup into the `a'`-ray subgroup. -/
theorem mutGroupNeg_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    {a' : I → ℕ} (ha' : boundedNegPred B₀ k a')
    {g : boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k}
    (hg : g.val ∈ raySubgroup hB₀ hU (natMutNeg B₀ k a')) :
    mutGroupNeg hB₀ hU k L' g ∈
      raySubgroup (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) a' := by
  intro n' hne
  rw [logMap_mutGroupNeg, mutLieNeg_coeff] at hne
  split_ifs at hne with hc
  · obtain ⟨r, hr⟩ := hg (natMutNeg B₀ k n') hne
    refine ⟨r, ?_⟩
    have h := congrArg (natMutNeg B₀ k) hr
    rw [natMutNeg_involutive (hB₀.apply_self k) hc.2,
      natMutNeg_smul r (natMutNeg_boundedNegPred (hB₀.apply_self k) ha'),
      natMutNeg_involutive (hB₀.apply_self k) ha'] at h
    exact h
  · exact absurd rfl hne

/-- `mutGroupPos` maps `a`-ray elements to `1` when `L' < expDeg (natMutPos B₀ k a)`. -/
theorem mutGroupPos_eq_one_of_gt {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    {a : I → ℕ} (ha : boundedPosPred B₀ k a) (hgt : L' < expDeg (natMutPos B₀ k a))
    {g : boundedPosSubgroup (L := mutScale B₀ k * L') hB₀ hU k}
    (hg : g.val ∈ raySubgroup hB₀ hU a) :
    mutGroupPos hB₀ hU k L' g = 1 := by
  have hlog : logMap (mutGroupPos hB₀ hU k L' g) = 0 := by
    rw [logMap_mutGroupPos]
    ext n'
    rw [mutLiePos_coeff, ScatteringLie.zero_coeff]
    split_ifs with hc
    · by_contra hnz
      obtain ⟨r, hr⟩ := hg (natMutPos B₀ k n') hnz
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
        hnz (by rw [hr, hr0, zero_smul]; exact (logMap g.val).coeff_zero)
      have h := congrArg (natMutPos B₀ k) hr
      rw [natMutPos_involutive (hB₀.apply_self k) hc.2, natMutPos_smul r ha] at h
      have hdeg : expDeg n' = r * expDeg (natMutPos B₀ k a) := by
        rw [h]; simp [expDeg_def, Finset.mul_sum]
      have : expDeg (natMutPos B₀ k a) ≤ r * expDeg (natMutPos B₀ k a) :=
        Nat.le_mul_of_pos_left _ hr1
      omega
    · rfl
  rw [← expMap_logMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
    (mutGroupPos hB₀ hU k L' g), hlog, expMap_zero]

/-- `mutGroupNeg` maps `a`-ray elements to `1` when `L' < expDeg (natMutNeg B₀ k a)`. -/
theorem mutGroupNeg_eq_one_of_gt {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    {a : I → ℕ} (ha : boundedNegPred B₀ k a) (hgt : L' < expDeg (natMutNeg B₀ k a))
    {g : boundedNegSubgroup (L := mutScale B₀ k * L') hB₀ hU k}
    (hg : g.val ∈ raySubgroup hB₀ hU a) :
    mutGroupNeg hB₀ hU k L' g = 1 := by
  have hlog : logMap (mutGroupNeg hB₀ hU k L' g) = 0 := by
    rw [logMap_mutGroupNeg]
    ext n'
    rw [mutLieNeg_coeff, ScatteringLie.zero_coeff]
    split_ifs with hc
    · by_contra hnz
      obtain ⟨r, hr⟩ := hg (natMutNeg B₀ k n') hnz
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
        hnz (by rw [hr, hr0, zero_smul]; exact (logMap g.val).coeff_zero)
      have h := congrArg (natMutNeg B₀ k) hr
      rw [natMutNeg_involutive (hB₀.apply_self k) hc.2, natMutNeg_smul r ha] at h
      have hdeg : expDeg n' = r * expDeg (natMutNeg B₀ k a) := by
        rw [h]; simp [expDeg_def, Finset.mul_sum]
      have : expDeg (natMutNeg B₀ k a) ≤ r * expDeg (natMutNeg B₀ k a) :=
        Nat.le_mul_of_pos_left _ hr1
      omega
    · rfl
  rw [← expMap_logMap (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k)
    (mutGroupNeg hB₀ hU k L' g), hlog, expMap_zero]

/-! ### 3. Exact Conjugation Identity Across `e_k^⊥` -/

private theorem adInitWallLie_comp_inv {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (hU : IsUnit B.det)
    {L : ℕ} (k : I) (X : ScatteringLie I L) :
    adInitWallLie B L k (-1) (adInitWallLie B L k 1 X) = X := by
  set g := expMap hB hU X
  have h1 := logMap_conj_initWallElem hB hU k g
  have h2 := logMap_conj_initWallElem_inv hB hU k
    (initWallElem hB hU L k * g * (initWallElem hB hU L k)⁻¹)
  rw [h1, logMap_expMap hB hU] at h2
  have hcancel : (initWallElem hB hU L k)⁻¹ *
      (initWallElem hB hU L k * g * (initWallElem hB hU L k)⁻¹) *
      initWallElem hB hU L k = g := by group
  rw [hcancel, logMap_expMap hB hU] at h2
  exact h2.symm

private theorem adInitWallLie_inv_comp {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (hU : IsUnit B.det)
    {L : ℕ} (k : I) (X : ScatteringLie I L) :
    adInitWallLie B L k 1 (adInitWallLie B L k (-1) X) = X := by
  set g := expMap hB hU X
  have h1 := logMap_conj_initWallElem_inv hB hU k g
  have h2 := logMap_conj_initWallElem hB hU k
    ((initWallElem hB hU L k)⁻¹ * g * initWallElem hB hU L k)
  rw [h1, logMap_expMap hB hU] at h2
  have hcancel : initWallElem hB hU L k *
      ((initWallElem hB hU L k)⁻¹ * g * initWallElem hB hU L k) *
      (initWallElem hB hU L k)⁻¹ = g := by group
  rw [hcancel, logMap_expMap hB hU] at h2
  exact h2.symm

private theorem adInitWallLie_sub {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℤ) (L : ℕ) (k : I) (ε : ℤ) (X Y : ScatteringLie I L) :
    adInitWallLie B L k ε (X - Y) = adInitWallLie B L k ε X - adInitWallLie B L k ε Y := by
  ext n
  rw [ScatteringLie.sub_coeff, adInitWallLie_coeff, adInitWallLie_coeff, adInitWallLie_coeff]
  split_ifs with hL
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ScatteringLie.sub_coeff]; ring
  · simp

private theorem pStar_mutation_self {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    pStar (squareMatrixMutation B₀ k) (toIntVec n) k = -pStar B₀ (toIntVec n) k := by
  simp [pStar_apply]

private theorem pStar_natMutNeg_self {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {n' : I → ℕ}
    (hn' : boundedNegPred B₀ k n') :
    pStar B₀ (toIntVec (natMutNeg B₀ k n')) k = pStar B₀ (toIntVec n') k := by
  rw [toIntVec_natMutNeg hn']
  simp only [pStar_apply, neg_inj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = k
  · subst hj; simp [hkk]
  · simp [hj]

/-- Nonnegative-slice binomial matching: when `0 ≤ -pStar B₀ n' k`,
`(mutLieNeg B₀ k L' Y).coeff n' = (adInitWallLie B' L' k 1 (mutLiePos B₀ k L' X)).coeff n'`. -/
private theorem mutLie_conj_nonneg_slice {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    {X Y : ScatteringLie I (mutScale B₀ k * L')}
    (hX : ∀ n, X.coeff n ≠ 0 → boundedPosPred B₀ k n)
    (hYeq : Y = adInitWallLie B₀ (mutScale B₀ k * L') k (-1) X)
    {n' : I → ℕ} (hL' : expDeg n' ≤ L') (hp : 0 ≤ -pStar B₀ (toIntVec n') k) :
    (mutLieNeg B₀ k L' Y).coeff n' =
      (adInitWallLie (squareMatrixMutation B₀ k) L' k 1 (mutLiePos B₀ k L' X)).coeff n' := by
  set B' := squareMatrixMutation B₀ k
  set Spos : ℤ := ∑ j : I, (B₀ k j)⁺ * (n' j : ℤ)
  set Sneg : ℤ := ∑ j : I, (B₀ k j)⁻ * (n' j : ℤ)
  have hSdiff : Spos - Sneg = -pStar B₀ (toIntVec n') k := by
    rw [← Finset.sum_sub_distrib, pStar_apply, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := posPart_sub_negPart (B₀ k j)
    calc (B₀ k j)⁺ * (n' j : ℤ) - (B₀ k j)⁻ * (n' j : ℤ)
        = ((B₀ k j)⁺ - (B₀ k j)⁻) * (n' j : ℤ) := by ring
      _ = B₀ k j * (n' j : ℤ) := by rw [h]
  set N : ℕ := (-pStar B₀ (toIntVec n') k).toNat
  have hN : (N : ℤ) = -pStar B₀ (toIntVec n') k := Int.toNat_of_nonneg hp
  have hpB' : 1 * pStar B' (toIntVec n') k = (N : ℤ) := by
    rw [one_mul, pStar_mutation_self, hN]
  have hSneg_sub : ∀ s : ℕ, s ≤ n' k →
      ∑ j : I, (B₀ k j)⁻ * (((n' - s • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) = Sneg := by
    intro s _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj; simp [hB₀.apply_self j]
    · simp [hj]
  rw [mutLieNeg_coeff, adInitWallLie_coeff]
  simp only [hL', ↓reduceIte]
  rw [hpB']
  by_cases hbn' : boundedNegPred B₀ k n'
  · simp only [hbn', and_self, ↓reduceIte]
    set n := natMutNeg B₀ k n'
    have hn_deg : expDeg n ≤ mutScale B₀ k * L' :=
      le_trans (expDeg_natMutNeg_le hbn') (Nat.mul_le_mul_left _ hL')
    have hn_k : (n k : ℤ) = Spos - (n' k : ℤ) := by
      have h := congr_fun (toIntVec_natMutNeg hbn') k
      simp only [toIntVec_apply, mutPrimalNeg_apply, ↓reduceIte] at h
      linarith
    have hSneg_n : ∀ r : ℕ, r ≤ n k →
        ∑ j : I, (B₀ k j)⁻ * (((n - r • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) = Sneg := by
      intro r _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj; simp [hB₀.apply_self j]
      · have hnj : n j = n' j := by
          have h := congr_fun (toIntVec_natMutNeg hbn') j
          simp only [toIntVec_apply, mutPrimalNeg_apply, hj, ↓reduceIte] at h
          exact Int.ofNat.inj h
        simp [hj, hnj]
    have hp_n : -1 * pStar B₀ (toIntVec n) k = (N : ℤ) := by
      rw [pStar_natMutNeg_self (hB₀.apply_self k) hbn', neg_one_mul, hN]
    rw [hYeq, adInitWallLie_coeff]
    simp only [hn_deg, ↓reduceIte]
    rw [hp_n]
    -- Filter both sums to the matching range `r ≤ N ∧ N - r ≤ n' k` vs `s ≤ N ∧ N - s ≤ n k`
    have hLHS : ∑ r ∈ Finset.range (n k + 1),
          descBinom (N : ℤ) r * X.coeff (n - r • (Pi.single k 1 : I → ℕ)) =
        ∑ r ∈ (Finset.range (n k + 1)).filter (fun r ↦ r ≤ N ∧ N - r ≤ n' k),
          descBinom (N : ℤ) r * X.coeff (n - r • (Pi.single k 1 : I → ℕ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      by_contra hnz
      have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrN : r ≤ N := by
        by_contra hgt
        exact left_ne_zero_of_mul hnz (descBinom_eq_zero_of_gt (by omega))
      have hb := hX _ (right_ne_zero_of_mul hnz)
      rw [boundedPosPred_def] at hb
      rw [hSneg_n r hrnk] at hb
      have hsubk : (((n - r • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) = (n k : ℤ) - (r : ℤ) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        exact Nat.cast_sub hrnk
      rw [hsubk] at hb
      have hNr : N - r ≤ n' k := by omega
      exact hnot (Finset.mem_filter.mpr ⟨hr, hrN, hNr⟩)
    have hRHS : ∑ s ∈ Finset.range (n' k + 1),
          descBinom (N : ℤ) s * (mutLiePos B₀ k L' X).coeff (n' - s • (Pi.single k 1 : I → ℕ)) =
        ∑ s ∈ (Finset.range (n' k + 1)).filter (fun s ↦ s ≤ N ∧ N - s ≤ n k),
          descBinom (N : ℤ) s * X.coeff (natMutPos B₀ k (n' - s • (Pi.single k 1 : I → ℕ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n' k + 1))
        (fun s ↦ s ≤ N ∧ N - s ≤ n k)]
      have hzero : ∑ s ∈ (Finset.range (n' k + 1)).filter (fun s ↦ ¬(s ≤ N ∧ N - s ≤ n k)),
          descBinom (N : ℤ) s *
            (mutLiePos B₀ k L' X).coeff (n' - s • (Pi.single k 1 : I → ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        obtain ⟨hsr, hnot⟩ := Finset.mem_filter.mp hs
        have hsn' : s ≤ n' k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr)
        by_cases hsN : s ≤ N
        · have hgt : n k < N - s := by omega
          have hnb_s : ¬ boundedPosPred B₀ k (n' - s • (Pi.single k 1 : I → ℕ)) := by
            rw [boundedPosPred_def]
            rw [hSneg_sub s hsn']
            have hsubk : (((n' - s • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) =
                (n' k : ℤ) - (s : ℤ) := by
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
              exact Nat.cast_sub hsn'
            rw [hsubk]; omega
          simp only [mutLiePos_coeff, hnb_s, and_false, ↓reduceIte, mul_zero]
        · rw [descBinom_eq_zero_of_gt (by omega), zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hsr, hsN, hNs⟩ := Finset.mem_filter.mp hs
      have hsn' : s ≤ n' k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr)
      have hdeg_s : expDeg (n' - s • (Pi.single k 1 : I → ℕ)) ≤ L' :=
        le_trans (expDeg_le_of_le (fun i ↦ Nat.sub_le _ _)) hL'
      have hb_s : boundedPosPred B₀ k (n' - s • (Pi.single k 1 : I → ℕ)) := by
        rw [boundedPosPred_def]
        rw [hSneg_sub s hsn']
        have hsubk : (((n' - s • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) =
            (n' k : ℤ) - (s : ℤ) := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          exact Nat.cast_sub hsn'
        rw [hsubk]; omega
      simp only [mutLiePos_coeff, hdeg_s, hb_s, and_self, ↓reduceIte]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun r _ ↦ N - r) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrr, hrN, hNr⟩ := Finset.mem_filter.mp hr
      have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2.1
      have h2 := (Finset.mem_filter.mp hr₂).2.1
      omega
    · intro s hs
      obtain ⟨hsr, hsN, hNs⟩ := Finset.mem_filter.mp hs
      have hsn' : s ≤ n' k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr)
      exact ⟨N - s, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
    · intro r hr
      obtain ⟨hrr, hrN, hNr⟩ := Finset.mem_filter.mp hr
      have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrr)
      rw [descBinom_symm hrN]
      congr 2
      have hmut_eq : natMutPos B₀ k (n' - (N - r) • (Pi.single k 1 : I → ℕ)) =
          n - r • (Pi.single k 1 : I → ℕ) := by
        have hb_s : boundedPosPred B₀ k (n' - (N - r) • (Pi.single k 1 : I → ℕ)) := by
          rw [boundedPosPred_def]
          rw [hSneg_sub (N - r) hNr]
          have hsubk : (((n' - (N - r) • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) =
              (n' k : ℤ) - ((N - r : ℕ) : ℤ) := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
            exact Nat.cast_sub hNr
          rw [hsubk]; omega
        have hi := toIntVec_natMutPos hb_s
        ext j
        have hij := congr_fun hi j
        simp only [toIntVec_apply, mutPrimalPos_apply] at hij
        by_cases hj : j = k
        · subst hj
          simp only [↓reduceIte] at hij
          rw [hSneg_sub (N - r) hNr] at hij
          have hsub1 : (((n' - (N - r) • (Pi.single j 1 : I → ℕ)) j : ℕ) : ℤ) =
              (n' j : ℤ) - ((N - r : ℕ) : ℤ) := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
            exact Nat.cast_sub hNr
          rw [hsub1] at hij
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          omega
        · simp only [hj, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hj, mul_zero, Nat.sub_zero] at hij ⊢
          have hnj : n j = n' j := by
            have h := congr_fun (toIntVec_natMutNeg hbn') j
            simp only [toIntVec_apply, mutPrimalNeg_apply, hj, ↓reduceIte] at h
            exact Int.ofNat.inj h
          rw [hnj]; exact Int.ofNat.inj hij
      rw [hmut_eq]
  · -- `¬ boundedNegPred B₀ k n'`: both sides vanish
    simp only [hbn', and_false, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsn' : s ≤ n' k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    by_cases hsN : s ≤ N
    · have hnb_s : ¬ boundedPosPred B₀ k (n' - s • (Pi.single k 1 : I → ℕ)) := by
        rw [boundedPosPred_def]
        rw [hSneg_sub s hsn']
        have hsubk : (((n' - s • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) =
            (n' k : ℤ) - (s : ℤ) := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          exact Nat.cast_sub hsn'
        rw [hsubk]
        rw [boundedNegPred_def] at hbn'
        omega
      simp only [mutLiePos_coeff, hnb_s, and_false, ↓reduceIte, mul_zero]
    · rw [descBinom_eq_zero_of_gt (by omega), zero_mul]

private def castLie {I : Type*} [Fintype I] {L₁ L₂ : ℕ} (h : L₁ = L₂)
    (X : ScatteringLie I L₁) : ScatteringLie I L₂ where
  coeff := X.coeff
  coeff_zero := X.coeff_zero
  zero_of_gt n hn := X.zero_of_gt n (h ▸ hn)

/-- Exact conjugation identity across `e_k^⊥`:
`mutGroupNeg (g_k⁻¹ * h_+ * g_k) = g'_k * mutGroupPos h_+ * (g'_k)⁻¹`. -/
theorem mutGroup_conj_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ)
    {hPos : ScatteringGroup B₀ d (mutScale B₀ k * L')}
    (hhPos : hPos ∈ boundedPosSubgroup hB₀ hU k)
    (hhNeg : (initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ * hPos *
        initWallElem hB₀ hU (mutScale B₀ k * L') k ∈ boundedNegSubgroup hB₀ hU k) :
    mutGroupNeg hB₀ hU k L'
        ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ * hPos *
          initWallElem hB₀ hU (mutScale B₀ k * L') k, hhNeg⟩ =
      initWallElem (hB₀.squareMatrixMutation k)
          (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
        mutGroupPos hB₀ hU k L' ⟨hPos, hhPos⟩ *
        (initWallElem (hB₀.squareMatrixMutation k)
          (isUnit_det_squareMatrixMutation hB₀ hU k) L' k)⁻¹ := by
  let B' := squareMatrixMutation B₀ k
  let hB' := hB₀.squareMatrixMutation k
  let hU' := isUnit_det_squareMatrixMutation hB₀ hU k
  let L := mutScale B₀ k * L'
  let hNeg := (initWallElem hB₀ hU L k)⁻¹ * hPos * initWallElem hB₀ hU L k
  let X := logMap hPos
  let Y := logMap hNeg
  have hYeq : Y = adInitWallLie B₀ L k (-1) X :=
    logMap_conj_initWallElem_inv hB₀ hU k hPos
  have hXeq : X = adInitWallLie B₀ L k 1 Y := by
    have h := logMap_conj_initWallElem hB₀ hU k hNeg
    have hcan : initWallElem hB₀ hU L k * hNeg * (initWallElem hB₀ hU L k)⁻¹ = hPos := by
      simp only [hNeg]; group
    rw [hcan] at h; exact h
  -- Check equality on `logMap`
  suffices hlog : mutLieNeg B₀ k L' Y = adInitWallLie B' L' k 1 (mutLiePos B₀ k L' X) by
    rw [← expMap_logMap hB' hU' (mutGroupNeg hB₀ hU k L' ⟨hNeg, hhNeg⟩),
      ← expMap_logMap hB' hU' (initWallElem hB' hU' L' k *
        mutGroupPos hB₀ hU k L' ⟨hPos, hhPos⟩ * (initWallElem hB' hU' L' k)⁻¹),
      logMap_mutGroupNeg, logMap_conj_initWallElem hB' hU' k, logMap_mutGroupPos, hlog]
  -- Nonpositive-slice identity via the symmetric lemma applied to `B'`
  have hnonpos : ∀ n' : I → ℕ, expDeg n' ≤ L' → 0 ≤ pStar B₀ (toIntVec n') k →
      (mutLiePos B₀ k L' X).coeff n' =
        (adInitWallLie B' L' k (-1) (mutLieNeg B₀ k L' Y)).coeff n' := by
    intro n' hL' hp
    have hscale : L = mutScale B' k * L' := by
      change mutScale B₀ k * L' = mutScale (squareMatrixMutation B₀ k) k * L'
      congr 1; unfold mutScale; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    have hmut_pos : ∀ (m : I → ℕ) (Z : ScatteringLie I L),
        (mutLiePos B₀ k L' Z).coeff m = (mutLieNeg B' k L' (castLie hscale Z)).coeff m := by
      intro m Z
      have heq : natMutNeg B' k m = natMutPos B₀ k m := by
        ext i
        simp only [B', natMutPos, natMutNeg, mutPrimalPos_apply, mutPrimalNeg_apply,
          squareMatrixMutation_apply_row, posPart_neg]
      simp only [mutLiePos_coeff, mutLieNeg_coeff, B', boundedNegPred_mutation, heq]; rfl
    have hmut_neg : ∀ (m : I → ℕ) (Z : ScatteringLie I L),
        (mutLieNeg B₀ k L' Z).coeff m = (mutLiePos B' k L' (castLie hscale Z)).coeff m := by
      intro m Z
      have heq : natMutPos B' k m = natMutNeg B₀ k m := by
        ext i
        simp only [B', natMutPos, natMutNeg, mutPrimalPos_apply, mutPrimalNeg_apply,
          squareMatrixMutation_apply_row, negPart_neg]
      simp only [mutLiePos_coeff, mutLieNeg_coeff, B', boundedPosPred_mutation, heq]; rfl
    have hY_B' : ∀ m, (castLie hscale Y).coeff m ≠ 0 → boundedPosPred B' k m := fun m hm ↦
      (boundedPosPred_mutation B₀ k m).mpr (hhNeg m hm)
    have hX_B' : castLie hscale X = adInitWallLie B' (mutScale B' k * L') k (-1)
        (castLie hscale Y) := by
      ext m
      change X.coeff m = _
      rw [hXeq, adInitWallLie_coeff, adInitWallLie_coeff]
      have hiff : expDeg m ≤ mutScale B₀ k * L' ↔ expDeg m ≤ mutScale B' k * L' := by
        rw [show mutScale B₀ k * L' = mutScale B' k * L' from hscale]
      by_cases hm : expDeg m ≤ mutScale B₀ k * L'
      · simp only [hm, hiff.mp hm, ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change _ * Y.coeff _ = _ * Y.coeff _
        rw [pStar_mutation_self]; ring_nf
      · simp only [hm, mt hiff.mpr hm, ↓reduceIte]
    have hp' : 0 ≤ -pStar B' (toIntVec n') k := by
      rw [pStar_mutation_self, neg_neg]; exact hp
    have hslice := mutLie_conj_nonneg_slice hB' k L' hY_B' hX_B' hL' hp'
    rw [hmut_pos n' X, hslice]
    rw [adInitWallLie_coeff, adInitWallLie_coeff]
    simp only [hL', ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [squareMatrixMutation_squareMatrixMutation, pStar_mutation_self, hmut_neg]
    simp only [one_mul, neg_mul, neg_neg]; rfl
  -- Combine the `pStar B' n' k ≥ 0` and `pStar B' n' k < 0` slices via `adInitWallLie_inv_comp`
  set Z := adInitWallLie B' L' k 1 (mutLiePos B₀ k L' X) - mutLieNeg B₀ k L' Y
  have hZ0 : Z = 0 := by
    ext n'
    rw [ScatteringLie.zero_coeff]
    by_cases hL' : expDeg n' ≤ L'
    · by_cases hp : 0 ≤ -pStar B₀ (toIntVec n') k
      · simp only [Z, ScatteringLie.sub_coeff]
        rw [mutLie_conj_nonneg_slice hB₀ k L' hhPos hYeq hL' hp, sub_self]
      · have hp_pos : 0 ≤ pStar B₀ (toIntVec n') k := by linarith
        set W := adInitWallLie B' L' k (-1) Z
        have hZW : Z = adInitWallLie B' L' k 1 W := (adInitWallLie_inv_comp hB' hU' k Z).symm
        rw [hZW, adInitWallLie_coeff]
        simp only [hL', ↓reduceIte]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrnk : r ≤ n' k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hW_eq :
            W = mutLiePos B₀ k L' X - adInitWallLie B' L' k (-1) (mutLieNeg B₀ k L' Y) := by
          simp only [W, Z, adInitWallLie_sub]
          rw [adInitWallLie_comp_inv hB' hU' k]
        have hdeg_r : expDeg (n' - r • (Pi.single k 1 : I → ℕ)) ≤ L' :=
          le_trans (expDeg_le_of_le (fun i ↦ Nat.sub_le _ _)) hL'
        have hp_r : 0 ≤ pStar B₀ (toIntVec (n' - r • (Pi.single k 1 : I → ℕ))) k := by
          rw [pStar_sub_smul_single_self hB₀ n' k hrnk]; exact hp_pos
        rw [hW_eq, ScatteringLie.sub_coeff, hnonpos _ hdeg_r hp_r, sub_self, mul_zero]
    · exact Z.zero_of_gt n' (not_le.mp hL')
  exact (sub_eq_zero.mp hZ0).symm

end MutationHomSection

end TauCeti
