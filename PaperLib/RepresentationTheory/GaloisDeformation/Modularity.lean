module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.LinearAlgebra.Basis.SumCoords

/-!
# Hasse–Weil Newform Elimination, Level Lowering, and Jacquet–Langlands Transfer

This module develops local arithmetic elimination criteria, level-lowering conductor exponents,
Eichler–Shimura residue point-count identities, coordinate-sum augmentation splittings, and
Hecke-equivariant Jacquet–Langlands embeddings used in modularity-lifting and Diophantine
obstruction arguments over number fields:

1. **Hasse–Weil trace sets and newform norm-divisibility elimination**: the finite Hasse–Weil
   trace set $\mathcal{A}(N_q, t)$ (`WeierstrassCurve.hasseWeilTraceSet`), bridges from
   `WeierstrassCurve.frobeniusTrace` and rational point subgroups on elliptic curves over finite
   fields, the newform norm-bounding element $B_{N_q, t}(a_{\mathfrak{f}})$
   (`WeierstrassCurve.newformBoundElem`), its Bianchi specialization at $t = 4$
   (`WeierstrassCurve.bianchiNewformBoundElem`), `WeierstrassCurve.newformBoundIdeal`, and
   single-prime elimination of `WeierstrassCurve.IsResidualModularCongruent`.
2. **Level-lowering exponents and Eichler–Shimura Frobenius polynomials**: local level-lowering
   divisor and lowered level exponents (`WeierstrassCurve.levelLoweringDivisorExp`,
   `WeierstrassCurve.loweredLevelExp`), `WeierstrassCurve.IsLevelLoweringAbove`, the reversed
   Frobenius polynomial `WeierstrassCurve.frobeniusRevCharPoly`, and Eichler–Shimura point-count
   relations (`WeierstrassCurve.HasEichlerShimuraEllipticPointCount`,
   `WeierstrassCurve.HasEichlerShimuraFakeEllipticPointCount`).
3. **Coordinate-sum augmentation splitting, simultaneous eigenvectors, and Jacquet–Langlands
   transfer**: difference-basis spanning and constant-line complementation for
   `(Pi.basisFun K α).sumCoords` (`Submodule.ker_sumCoords_basisFun_eq_span`,
   `Submodule.isCompl_span_one_ker_sumCoords`), simultaneous eigenvectors
   (`LinearMap.IsSimultaneousEigenvector`), Jacquet–Langlands embeddings
   (`LinearMap.IsJacquetLanglandsEmbedding`), and induced bilinear theta pairings
   (`LinearMap.jacquetLanglandsThetaPairing`, `LinearMap.bilinear_pi_apply_eq_sum`).

## Main declarations

- `WeierstrassCurve.hasseWeilTraceSet`, `WeierstrassCurve.frobeniusTrace_mem_hasseWeilTraceSet`,
  `WeierstrassCurve.frobeniusTrace_mem_hasseWeilTraceSet_of_subgroup`: finite Hasse–Weil trace set
  and bridges from `TauCeti`'s `WeierstrassCurve.frobeniusTrace` and `WeierstrassCurve.pointCount`.
- `WeierstrassCurve.newformBoundElem`, `WeierstrassCurve.bianchiNewformBoundElem`,
  `WeierstrassCurve.newformBoundIdeal`, `WeierstrassCurve.IsResidualModularCongruent`,
  `WeierstrassCurve.not_isResidualModularCongruent_of_not_dvd_normBound`,
  `WeierstrassCurve.not_isResidualModularCongruent_bianchi_of_not_dvd`.
- `WeierstrassCurve.levelLoweringDivisorExp`, `WeierstrassCurve.loweredLevelExp`,
  `WeierstrassCurve.IsLevelLoweringAbove`, `WeierstrassCurve.frobeniusRevCharPoly`,
  `WeierstrassCurve.HasEichlerShimuraEllipticPointCount`,
  `WeierstrassCurve.HasEichlerShimuraFakeEllipticPointCount`.
- `Submodule.ker_sumCoords_basisFun_eq_span`, `Submodule.isCompl_span_one_ker_sumCoords`,
  `LinearMap.IsSimultaneousEigenvector`, `LinearMap.IsJacquetLanglandsEmbedding`,
  `LinearMap.IsJacquetLanglandsEmbedding.equiv`, `LinearMap.jacquetLanglandsThetaPairing`,
  `LinearMap.bilinear_pi_apply_eq_sum`.
-/

@[expose] public section

namespace WeierstrassCurve
/-! ### Hasse–Weil trace sets and newform norm-divisibility elimination -/

section HasseWeilTraceSet

/-- The finite Hasse–Weil trace set $\mathcal{A}(N_q, t) = \{a \in [-2 N_q, 2 N_q] \cap \mathbb{Z}
\mid a^2 \le 4 N_q \land t \mid (N_q + 1 - a)\}$ at residue norm $N_q$ and divisor $t$. -/
def hasseWeilTraceSet (Nq t : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (Nq : ℤ))) (2 * (Nq : ℤ))).filter
    (fun a ↦ a ^ 2 ≤ 4 * (Nq : ℤ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - a))

/-- Definitional formula for `WeierstrassCurve.hasseWeilTraceSet` as a filtered integer interval. -/
theorem hasseWeilTraceSet_def (Nq t : ℕ) :
    hasseWeilTraceSet Nq t = (Finset.Icc (-(2 * (Nq : ℤ))) (2 * (Nq : ℤ))).filter
      (fun a ↦ a ^ 2 ≤ 4 * (Nq : ℤ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - a)) := rfl

/-- Membership in `hasseWeilTraceSet Nq t`: $a^2 \le 4 N_q$ and $t \mid (N_q + 1 - a)$. -/
@[simp, grind =] theorem mem_hasseWeilTraceSet_iff {Nq t : ℕ} {a : ℤ} :
    a ∈ hasseWeilTraceSet Nq t ↔ a ^ 2 ≤ 4 * (Nq : ℤ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - a) := by
  rw [hasseWeilTraceSet_def, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hsq, -⟩
  constructor <;> nlinarith

/-- Real-analytic characterization of `WeierstrassCurve.hasseWeilTraceSet`: an integer $a$ belongs
to $\mathcal{A}(N_q, t)$ if and only if $|a| \le 2\sqrt{N_q}$ in $\mathbb{R}$ and
$t \mid (N_q + 1 - a)$. -/
theorem mem_hasseWeilTraceSet_iff_abs_le_two_mul_sqrt {Nq t : ℕ} {a : ℤ} :
    a ∈ hasseWeilTraceSet Nq t ↔
      |(a : ℝ)| ≤ 2 * Real.sqrt (Nq : ℝ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - a) := by
  rw [mem_hasseWeilTraceSet_iff]
  refine and_congr_left' ?_
  have h0 : (0 : ℝ) ≤ (Nq : ℝ) := Nat.cast_nonneg Nq
  have hsqrt_nonneg : (0 : ℝ) ≤ 2 * Real.sqrt (Nq : ℝ) := by positivity
  have hsq_eq : (2 * Real.sqrt (Nq : ℝ)) ^ 2 = 4 * (Nq : ℝ) := by
    calc (2 * Real.sqrt (Nq : ℝ)) ^ 2 = 4 * Real.sqrt (Nq : ℝ) ^ 2 := by ring
      _ = 4 * (Nq : ℝ) := by rw [Real.sq_sqrt h0]
  refine ⟨fun hsq ↦ ?_, fun habs ↦ ?_⟩
  · have hsqR : |(a : ℝ)| ^ 2 ≤ (2 * Real.sqrt (Nq : ℝ)) ^ 2 := by
      rw [sq_abs, hsq_eq]; exact_mod_cast hsq
    exact nonneg_le_nonneg_of_sq_le_sq hsqrt_nonneg (by nlinarith)
  · have hsqR : (a : ℝ) ^ 2 ≤ 4 * (Nq : ℝ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg (a : ℝ)) habs 2
      rwa [sq_abs, hsq_eq] at h1
    exact_mod_cast hsqR

/-- Over a finite field $F$, if $t$ divides `W.pointCount`, then `W.frobeniusTrace` belongs to
`WeierstrassCurve.hasseWeilTraceSet (Nat.card F) t`. -/
theorem frobeniusTrace_mem_hasseWeilTraceSet {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) {t : ℕ} (ht : t ∣ W.pointCount) :
    W.frobeniusTrace ∈ hasseWeilTraceSet (Nat.card F) t := by
  rw [mem_hasseWeilTraceSet_iff]
  refine ⟨W.frobeniusTrace_sq_le_four_mul_card, ?_⟩
  have hsub : (Nat.card F : ℤ) + 1 - W.frobeniusTrace = W.pointCount := by
    rw [W.frobeniusTrace_def]; ring
  rw [hsub]
  exact Int.natCast_dvd_natCast.mpr ht

/-- Over a finite field $F$, if an elliptic curve $W$ has an additive subgroup $H$ of $F$-rational
points with $t \mid \mathrm{card}(H)$, then `W.frobeniusTrace` belongs to
`WeierstrassCurve.hasseWeilTraceSet (Nat.card F) t`. -/
theorem frobeniusTrace_mem_hasseWeilTraceSet_of_subgroup {F : Type*} [Field F] [DecidableEq F]
    [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] (H : AddSubgroup W.toAffine.Point) {t : ℕ}
    (ht : t ∣ Nat.card H) :
    W.frobeniusTrace ∈ hasseWeilTraceSet (Nat.card F) t := by
  refine W.frobeniusTrace_mem_hasseWeilTraceSet ?_
  rw [W.pointCount_eq_card_point]
  exact ht.trans (AddSubgroup.card_addSubgroup_dvd_card H)

/-- For $N_q = 5$ and $t = 4$, the Hasse–Weil trace set is $\{-2, 2\}$. -/
theorem hasseWeilTraceSet_five_four : hasseWeilTraceSet 5 4 = {-2, 2} := by decide

/-- For $N_q = 11$ and $t = 4$, the Hasse–Weil trace set is $\{-4, 0, 4\}$. -/
theorem hasseWeilTraceSet_eleven_four : hasseWeilTraceSet 11 4 = {-4, 0, 4} := by decide

/-- For $N_q = 17$ and $t = 4$, the Hasse–Weil trace set is $\{-6, -2, 2, 6\}$. -/
theorem hasseWeilTraceSet_seventeen_four : hasseWeilTraceSet 17 4 = {-6, -2, 2, 6} := by decide

end HasseWeilTraceSet

section NewformElimination

variable {ι R : Type*} [CommRing R]

/-- The newform norm-bounding element $B_{N_q, t}(a_{\mathfrak{f}}) = N_q ((N_q + 1)^2 -
a_{\mathfrak{f}}^2) \prod_{a \in \mathcal{A}(N_q, t)} (a - a_{\mathfrak{f}})$ in $R$. -/
def newformBoundElem (Nq t : ℕ) (af : R) : R :=
  (Nq : R) * (((Nq : R) + 1) ^ 2 - af ^ 2) * ∏ a ∈ hasseWeilTraceSet Nq t, ((a : R) - af)

/-- Evaluating `WeierstrassCurve.newformBoundElem` at $(N_q, t, a_{\mathfrak{f}})$. -/
@[simp, grind =] theorem newformBoundElem_apply (Nq t : ℕ) (af : R) :
    newformBoundElem Nq t af =
      (Nq : R) * (((Nq : R) + 1) ^ 2 - af ^ 2) * ∏ a ∈ hasseWeilTraceSet Nq t, ((a : R) - af) := rfl

/-- The Bianchi ($t = 4$) specialization of `WeierstrassCurve.newformBoundElem` in $R$. -/
def bianchiNewformBoundElem (Nq : ℕ) (af : R) : R := newformBoundElem Nq 4 af

/-- Evaluating `bianchiNewformBoundElem` reduces to `newformBoundElem` at $t = 4$. -/
@[simp, grind =] theorem bianchiNewformBoundElem_apply (Nq : ℕ) (af : R) :
    bianchiNewformBoundElem Nq af = newformBoundElem Nq 4 af := rfl

/-- The principal ideal generated by `WeierstrassCurve.newformBoundElem` in $R$. -/
def newformBoundIdeal (Nq t : ℕ) (af : R) : Ideal R := Ideal.span {newformBoundElem Nq t af}

/-- Definitional formula for `WeierstrassCurve.newformBoundIdeal` as a principal ideal. -/
theorem newformBoundIdeal_def (Nq t : ℕ) (af : R) :
    newformBoundIdeal Nq t af = Ideal.span {newformBoundElem Nq t af} := rfl

/-- Residual modular congruence between $(\mathrm{norm}, \mathrm{pointCount})$ and
$a_{\mathfrak{f}}$ modulo $\mathfrak{p}$ on $S \subseteq \iota$. -/
def IsResidualModularCongruent (norm pointCount : ι → ℤ) (af : ι → R) (𝔭 : Ideal R)
    (S : Set ι) : Prop :=
  ∀ u ∈ S, ((norm u + 1 - pointCount u : ℤ) : R) - af u ∈ 𝔭

/-- Unfolding characterization of `WeierstrassCurve.IsResidualModularCongruent`. -/
@[simp, grind =]
theorem isResidualModularCongruent_iff {norm pointCount : ι → ℤ} {af : ι → R} {𝔭 : Ideal R}
    {S : Set ι} :
    IsResidualModularCongruent norm pointCount af 𝔭 S ↔
      ∀ u ∈ S, ((norm u + 1 - pointCount u : ℤ) : R) - af u ∈ 𝔭 := Iff.rfl

/-- `WeierstrassCurve.IsResidualModularCongruent` is monotone under shrinking $S$. -/
theorem IsResidualModularCongruent.mono {norm pointCount : ι → ℤ} {af : ι → R} {𝔭 : Ideal R}
    {S T : Set ι} (h : IsResidualModularCongruent norm pointCount af 𝔭 S) (hTS : T ⊆ S) :
    IsResidualModularCongruent norm pointCount af 𝔭 T :=
  fun u hu ↦ h u (hTS hu)

/-- Positive witness for `IsResidualModularCongruent` at norm $5$ modulo $\mathfrak{p}$. -/
theorem isResidualModularCongruent_five (𝔭 : Ideal R) :
    IsResidualModularCongruent (fun _ : ℤ ↦ 5) (fun _ ↦ 4) (fun _ ↦ (2 : R)) 𝔭 ({0} : Set ℤ) := by
  intro u _
  have hzero : ((5 + 1 - 4 : ℤ) : R) - (2 : R) = 0 := by norm_num
  rw [hzero]; exact 𝔭.zero_mem

/-- Negative witness for `IsResidualModularCongruent` modulo $\bot$ over nontrivial $R$. -/
theorem not_isResidualModularCongruent_five_bot [Nontrivial R] :
    ¬ IsResidualModularCongruent (fun _ : ℤ ↦ 5) (fun _ ↦ 4) (fun _ ↦ (1 : R)) (⊥ : Ideal R)
        ({0} : Set ℤ) := by
  intro h
  have h0 := h 0 (Set.mem_singleton 0)
  rw [Ideal.mem_bot] at h0
  have hone : ((5 + 1 - 4 : ℤ) : R) - (1 : R) = 1 := by norm_num
  exact one_ne_zero (hone ▸ h0)

/-- Over any nontrivial commutative ring $R$, `WeierstrassCurve.IsResidualModularCongruent` modulo
the zero ideal is neither vacuous nor tautological on $\{0\} \subseteq \mathbb{Z}$. -/
theorem exists_isResidualModularCongruent_and_not [Nontrivial R] :
    (∃ af : ℤ → R, IsResidualModularCongruent (fun _ ↦ 5) (fun _ ↦ 4) af (⊥ : Ideal R) {0}) ∧
      (∃ af : ℤ → R, ¬ IsResidualModularCongruent (fun _ ↦ 5) (fun _ ↦ 4) af (⊥ : Ideal R) {0}) :=
  ⟨⟨fun _ ↦ 2, isResidualModularCongruent_five ⊥⟩,
    ⟨fun _ ↦ 1, not_isResidualModularCongruent_five_bot⟩⟩

/-- Ramified prime case: if $(p : R) \in \mathfrak{p}$ and $p \mid N_q$, then
`WeierstrassCurve.newformBoundElem Nq t af` belongs to $\mathfrak{p}$. -/
theorem newformBoundElem_mem_of_dvd_norm {𝔭 : Ideal R} {p Nq : ℕ} (t : ℕ) (af : R)
    (hp : (p : R) ∈ 𝔭) (hdvd : p ∣ Nq) :
    newformBoundElem Nq t af ∈ 𝔭 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [newformBoundElem_apply, Nat.cast_mul]
  exact Ideal.mul_mem_right _ 𝔭 (Ideal.mul_mem_right _ 𝔭 (Ideal.mul_mem_right (k : R) 𝔭 hp))

/-- If $a_E \in \mathcal{A}(N_q, t)$ and $(a_E : R) - a_{\mathfrak{f}} \in \mathfrak{p}$, then
$\prod_{a \in \mathcal{A}(N_q, t)} (a - a_{\mathfrak{f}}) \in \mathfrak{p}$. -/
theorem prod_hasseWeilTraceSet_sub_mem_of_good {𝔭 : Ideal R} {Nq t : ℕ} {aE : ℤ} {af : R}
    (ha : aE ∈ hasseWeilTraceSet Nq t) (hcong : (aE : R) - af ∈ 𝔭) :
    (∏ a ∈ hasseWeilTraceSet Nq t, ((a : R) - af)) ∈ 𝔭 := by
  classical
  rw [← Finset.mul_prod_erase (hasseWeilTraceSet Nq t) (fun a : ℤ ↦ (a : R) - af) ha]
  exact Ideal.mul_mem_right _ 𝔭 hcong

/-- Good-reduction case: if $a_E^2 \le 4 N_q$, $t \mid (N_q + 1 - a_E)$, and
$(a_E : R) - a_{\mathfrak{f}} \in \mathfrak{p}$, then `newformBoundElem Nq t af ∈ 𝔭`. -/
theorem newformBoundElem_mem_of_good {𝔭 : Ideal R} {Nq t : ℕ} {aE : ℤ} {af : R}
    (hsq : aE ^ 2 ≤ 4 * (Nq : ℤ)) (ht : (t : ℤ) ∣ ((Nq : ℤ) + 1 - aE))
    (hcong : (aE : R) - af ∈ 𝔭) :
    newformBoundElem Nq t af ∈ 𝔭 :=
  Ideal.mul_mem_left 𝔭 _ (prod_hasseWeilTraceSet_sub_mem_of_good
    (mem_hasseWeilTraceSet_iff.mpr ⟨hsq, ht⟩) hcong)

/-- Multiplicative-reduction case: if $(N_q + 1) - a_{\mathfrak{f}} \in \mathfrak{p}$ or
$-(N_q + 1) - a_{\mathfrak{f}} \in \mathfrak{p}$, then `newformBoundElem Nq t af ∈ 𝔭`. -/
theorem newformBoundElem_mem_of_multiplicative {𝔭 : Ideal R} {Nq : ℕ} (t : ℕ) {af : R}
    (hmult : ((Nq : R) + 1 - af ∈ 𝔭) ∨ (-((Nq : R) + 1) - af ∈ 𝔭)) :
    newformBoundElem Nq t af ∈ 𝔭 := by
  have hsq : ((Nq : R) + 1) ^ 2 - af ^ 2 ∈ 𝔭 := by
    rcases hmult with hpos | hneg
    · have hfac : ((Nq : R) + 1) ^ 2 - af ^ 2 = ((Nq : R) + 1 - af) * ((Nq : R) + 1 + af) := by
        ring
      rw [hfac]; exact Ideal.mul_mem_right _ 𝔭 hpos
    · have hfac :
          ((Nq : R) + 1) ^ 2 - af ^ 2 = (-((Nq : R) + 1) - af) * (-((Nq : R) + 1 - af)) := by
        ring
      rw [hfac]; exact Ideal.mul_mem_right _ 𝔭 hneg
  exact Ideal.mul_mem_right _ 𝔭 (Ideal.mul_mem_left 𝔭 (Nq : R) hsq)

/-- Combined reduction trichotomy: under ramified, good, or multiplicative reduction congruences at
residue norm $N_q$, `WeierstrassCurve.newformBoundElem Nq t af` belongs to $\mathfrak{p}$. -/
theorem newformBoundElem_mem {𝔭 : Ideal R} {p Nq t : ℕ} {af : R}
    (h : ((p : R) ∈ 𝔭 ∧ p ∣ Nq) ∨
      (∃ aE : ℤ, aE ^ 2 ≤ 4 * (Nq : ℤ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - aE) ∧ (aE : R) - af ∈ 𝔭) ∨
      (((Nq : R) + 1 - af ∈ 𝔭) ∨ (-((Nq : R) + 1) - af ∈ 𝔭))) :
    newformBoundElem Nq t af ∈ 𝔭 := by
  rcases h with ⟨hp, hdvd⟩ | ⟨aE, hsq, ht, hcong⟩ | hmult
  · exact newformBoundElem_mem_of_dvd_norm t af hp hdvd
  · exact newformBoundElem_mem_of_good hsq ht hcong
  · exact newformBoundElem_mem_of_multiplicative t hmult

/-- Under any of the three local reduction congruences at residue norm $N_q$, the principal ideal
`WeierstrassCurve.newformBoundIdeal Nq t af` is contained in $\mathfrak{p}$. -/
theorem newformBoundIdeal_le {𝔭 : Ideal R} {p Nq t : ℕ} {af : R}
    (h : ((p : R) ∈ 𝔭 ∧ p ∣ Nq) ∨
      (∃ aE : ℤ, aE ^ 2 ≤ 4 * (Nq : ℤ) ∧ (t : ℤ) ∣ ((Nq : ℤ) + 1 - aE) ∧ (aE : R) - af ∈ 𝔭) ∨
      (((Nq : R) + 1 - af ∈ 𝔭) ∨ (-((Nq : R) + 1) - af ∈ 𝔭))) :
    newformBoundIdeal Nq t af ≤ 𝔭 :=
  (Ideal.span_singleton_le_iff_mem 𝔭).mpr (newformBoundElem_mem h)

/-- Under `WeierstrassCurve.IsResidualModularCongruent` and Hasse–Weil / torsion bounds at $v \in
S$, `WeierstrassCurve.newformBoundElem Nq t (af v)` belongs to $\mathfrak{p}$. -/
theorem newformBoundElem_mem_of_isResidualModularCongruent {norm pointCount : ι → ℤ} {af : ι → R}
    {𝔭 : Ideal R} {S : Set ι} {v : ι} {Nq t : ℕ}
    (hcong : IsResidualModularCongruent norm pointCount af 𝔭 S) (hv : v ∈ S)
    (hnorm : norm v = (Nq : ℤ)) (hsq : (norm v + 1 - pointCount v) ^ 2 ≤ 4 * (Nq : ℤ))
    (ht : (t : ℤ) ∣ pointCount v) :
    newformBoundElem Nq t (af v) ∈ 𝔭 := by
  refine newformBoundElem_mem_of_good hsq ?_ (hcong v hv)
  have hsub : (Nq : ℤ) + 1 - (norm v + 1 - pointCount v) = pointCount v := by rw [hnorm]; ring
  rwa [hsub]

/-- Under `WeierstrassCurve.IsResidualModularCongruent` and Hasse–Weil / torsion bounds at $v \in
S$, `WeierstrassCurve.newformBoundIdeal Nq t (af v)` is contained in $\mathfrak{p}$. -/
theorem newformBoundIdeal_le_of_isResidualModularCongruent {norm pointCount : ι → ℤ} {af : ι → R}
    {𝔭 : Ideal R} {S : Set ι} {v : ι} {Nq t : ℕ}
    (hcong : IsResidualModularCongruent norm pointCount af 𝔭 S) (hv : v ∈ S)
    (hnorm : norm v = (Nq : ℤ)) (hsq : (norm v + 1 - pointCount v) ^ 2 ≤ 4 * (Nq : ℤ))
    (ht : (t : ℤ) ∣ pointCount v) :
    newformBoundIdeal Nq t (af v) ≤ 𝔭 :=
  (Ideal.span_singleton_le_iff_mem 𝔭).mpr
    (newformBoundElem_mem_of_isResidualModularCongruent hcong hv hnorm hsq ht)

/-- Single-prime newform elimination criterion: if $C_{\mathfrak{f}} \in
\mathrm{newformBoundIdeal}(N_q, t, a_{\mathfrak{f}}(v))$ at a good place $v \in S$, every integer
in $\mathfrak{p} \cap \mathbb{Z}$ is divisible by $p$, and $p \nmid C_{\mathfrak{f}}$, then no
residual modular congruence modulo $\mathfrak{p}$ holds on $S$. -/
theorem not_isResidualModularCongruent_of_not_dvd_normBound {norm pointCount : ι → ℤ} {af : ι → R}
    {𝔭 : Ideal R} {S : Set ι} {v : ι} {p Nq t : ℕ} {Cf : ℤ}
    (hv : v ∈ S) (hnorm : norm v = (Nq : ℤ))
    (hsq : (norm v + 1 - pointCount v) ^ 2 ≤ 4 * (Nq : ℤ)) (ht : (t : ℤ) ∣ pointCount v)
    (hCf : (Cf : R) ∈ newformBoundIdeal Nq t (af v))
    (hcap : ∀ m : ℤ, (m : R) ∈ 𝔭 → (p : ℤ) ∣ m) (hndvd : ¬ (p : ℤ) ∣ Cf) :
    ¬ IsResidualModularCongruent norm pointCount af 𝔭 S :=
  fun hcong ↦ hndvd (hcap Cf
    (newformBoundIdeal_le_of_isResidualModularCongruent hcong hv hnorm hsq ht hCf))

/-- Bianchi ($t = 4$) single-prime newform elimination criterion via
`WeierstrassCurve.bianchiNewformBoundElem`. -/
theorem not_isResidualModularCongruent_bianchi_of_not_dvd {norm pointCount : ι → ℤ} {af : ι → R}
    {𝔭 : Ideal R} {S : Set ι} {v : ι} {p Nq : ℕ} {Cf : ℤ}
    (hv : v ∈ S) (hnorm : norm v = (Nq : ℤ))
    (hsq : (norm v + 1 - pointCount v) ^ 2 ≤ 4 * (Nq : ℤ)) (ht : (4 : ℤ) ∣ pointCount v)
    (hCf : (Cf : R) ∈ Ideal.span {bianchiNewformBoundElem Nq (af v)})
    (hcap : ∀ m : ℤ, (m : R) ∈ 𝔭 → (p : ℤ) ∣ m) (hndvd : ¬ (p : ℤ) ∣ Cf) :
    ¬ IsResidualModularCongruent norm pointCount af 𝔭 S :=
  not_isResidualModularCongruent_of_not_dvd_normBound hv hnorm hsq ht hCf hcap hndvd

end NewformElimination
/-! ### Level-lowering exponents and Eichler–Shimura Frobenius polynomials -/

section LevelLowering

/-- Local level-lowering divisor exponent $\delta_p(f_q, v_\Delta)$, equal to $1$ when $f_q = 1$
and $p \mid v_\Delta$, and $0$ otherwise. -/
def levelLoweringDivisorExp (p fq vDelta : ℕ) : ℕ := if fq = 1 ∧ p ∣ vDelta then 1 else 0

/-- Definitional formula for `WeierstrassCurve.levelLoweringDivisorExp`. -/
theorem levelLoweringDivisorExp_def (p fq vDelta : ℕ) :
    levelLoweringDivisorExp p fq vDelta = if fq = 1 ∧ p ∣ vDelta then 1 else 0 := rfl

/-- At $f_q = 1$ with $p \mid v_\Delta$, `WeierstrassCurve.levelLoweringDivisorExp` equals $1$. -/
@[simp] theorem levelLoweringDivisorExp_one_of_dvd {p vDelta : ℕ} (h : p ∣ vDelta) :
    levelLoweringDivisorExp p 1 vDelta = 1 := by simp [levelLoweringDivisorExp_def, h]

/-- At $f_q = 1$ with $p \nmid v_\Delta$, `WeierstrassCurve.levelLoweringDivisorExp` equals $0$. -/
@[simp] theorem levelLoweringDivisorExp_one_of_not_dvd {p vDelta : ℕ} (h : ¬ p ∣ vDelta) :
    levelLoweringDivisorExp p 1 vDelta = 0 := by simp [levelLoweringDivisorExp_def, h]

/-- Whenever $f_q \ne 1$, `WeierstrassCurve.levelLoweringDivisorExp` vanishes. -/
@[simp] theorem levelLoweringDivisorExp_eq_zero_of_ne_one {p fq vDelta : ℕ} (h : fq ≠ 1) :
    levelLoweringDivisorExp p fq vDelta = 0 := by simp [levelLoweringDivisorExp_def, h]

/-- Non-clamping bound: `levelLoweringDivisorExp p fq vDelta` never exceeds $f_q$. -/
theorem levelLoweringDivisorExp_le (p fq vDelta : ℕ) :
    levelLoweringDivisorExp p fq vDelta ≤ fq := by
  rw [levelLoweringDivisorExp_def]
  split_ifs with h
  · exact h.1.symm.le
  · exact Nat.zero_le fq

/-- Lowered level exponent $f_q^{\mathrm{low}}(p, v_\Delta) = f_q - \delta_p(f_q, v_\Delta)$. -/
def loweredLevelExp (p fq vDelta : ℕ) : ℕ := fq - levelLoweringDivisorExp p fq vDelta

/-- Definitional formula for `WeierstrassCurve.loweredLevelExp`. -/
theorem loweredLevelExp_def (p fq vDelta : ℕ) :
    loweredLevelExp p fq vDelta = fq - levelLoweringDivisorExp p fq vDelta := rfl

/-- Exact conductor-exponent additivity without natural-number subtraction truncation. -/
theorem loweredLevelExp_add_levelLoweringDivisorExp (p fq vDelta : ℕ) :
    loweredLevelExp p fq vDelta + levelLoweringDivisorExp p fq vDelta = fq :=
  Nat.sub_add_cancel (levelLoweringDivisorExp_le p fq vDelta)

/-- At $f_q = 1$ with $p \mid v_\Delta$, `WeierstrassCurve.loweredLevelExp` vanishes. -/
@[simp] theorem loweredLevelExp_eq_zero_of_one_of_dvd {p vDelta : ℕ} (h : p ∣ vDelta) :
    loweredLevelExp p 1 vDelta = 0 := by simp [loweredLevelExp_def, h]

/-- At $f_q = 1$ with $p \nmid v_\Delta$, `WeierstrassCurve.loweredLevelExp` equals $1$. -/
@[simp] theorem loweredLevelExp_eq_one_of_one_of_not_dvd {p vDelta : ℕ} (h : ¬ p ∣ vDelta) :
    loweredLevelExp p 1 vDelta = 1 := by simp [loweredLevelExp_def, h]

/-- For $f_q \ge 2$, `WeierstrassCurve.loweredLevelExp` remains equal to $f_q$. -/
@[simp] theorem loweredLevelExp_eq_of_two_le {p fq : ℕ} (hfq : 2 ≤ fq) (vDelta : ℕ) :
    loweredLevelExp p fq vDelta = fq := by
  have hne : fq ≠ 1 := by omega
  simp [loweredLevelExp_def, hne]

/-- Local level-lowering hypothesis above $p$ on $S_p \subseteq \iota$: for every $q \in S_p$,
$v_{\mathcal{N}}(q) \le 1$, $p \mid v_\Delta(q)$, and $e_{\mathrm{ram}}(q) + 1 < p$. -/
def IsLevelLoweringAbove {ι : Type*} (p : ℕ) (Sp : Set ι) (vN vDelta eRam : ι → ℕ) : Prop :=
  ∀ q ∈ Sp, vN q ≤ 1 ∧ p ∣ vDelta q ∧ eRam q + 1 < p

/-- Unfolding characterization of `WeierstrassCurve.IsLevelLoweringAbove`. -/
@[simp, grind =]
theorem isLevelLoweringAbove_iff {ι : Type*} {p : ℕ} {Sp : Set ι} {vN vDelta eRam : ι → ℕ} :
    IsLevelLoweringAbove p Sp vN vDelta eRam ↔
      ∀ q ∈ Sp, vN q ≤ 1 ∧ p ∣ vDelta q ∧ eRam q + 1 < p := Iff.rfl

/-- `WeierstrassCurve.IsLevelLoweringAbove` is monotone under shrinking $S_p$. -/
theorem IsLevelLoweringAbove.mono {ι : Type*} {p : ℕ} {Sp Tp : Set ι} {vN vDelta eRam : ι → ℕ}
    (h : IsLevelLoweringAbove p Sp vN vDelta eRam) (hsub : Tp ⊆ Sp) :
    IsLevelLoweringAbove p Tp vN vDelta eRam :=
  fun q hq ↦ h q (hsub hq)

/-- Under `WeierstrassCurve.IsLevelLoweringAbove`, any prime $q \in S_p$ with
$v_{\mathcal{N}}(q) = 1$ has lowered level exponent $0$. -/
theorem IsLevelLoweringAbove.loweredLevelExp_eq_zero_of_eq_one {ι : Type*} {p : ℕ} {Sp : Set ι}
    {vN vDelta eRam : ι → ℕ} (h : IsLevelLoweringAbove p Sp vN vDelta eRam) {q : ι} (hq : q ∈ Sp)
    (hvN : vN q = 1) :
    loweredLevelExp p (vN q) (vDelta q) = 0 := by
  rw [hvN]; exact loweredLevelExp_eq_zero_of_one_of_dvd (h q hq).2.1

/-- Positive witness for `WeierstrassCurve.IsLevelLoweringAbove` on $\mathbb{Z}$ at $p = 5$. -/
theorem isLevelLoweringAbove_five :
    IsLevelLoweringAbove 5 ({0} : Set ℤ) (fun _ ↦ 1) (fun _ ↦ 5) (fun _ ↦ 1) :=
  fun _ _ ↦ ⟨le_rfl, dvd_refl 5, by dsimp; decide⟩

/-- Negative witness for `WeierstrassCurve.IsLevelLoweringAbove` on $\mathbb{Z}$ at $p = 2$. -/
theorem not_isLevelLoweringAbove_two :
    ¬ IsLevelLoweringAbove 2 ({0} : Set ℤ) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) :=
  fun h ↦ absurd (h 0 (Set.mem_singleton 0)).2.2 (by decide)

end LevelLowering

section EichlerShimura

/-- The reversed degree-$2$ Frobenius characteristic polynomial
$P_{a_{\mathfrak{f}}, N_q}(X) = 1 - a_{\mathfrak{f}} X + N_q X^2$ over a commutative ring $R$. -/
noncomputable def frobeniusRevCharPoly {R : Type*} [CommRing R] (af : R) (Nq : ℕ) : Polynomial R :=
  1 - Polynomial.C af * Polynomial.X + Polynomial.C (Nq : R) * Polynomial.X ^ 2

/-- Definitional formula for `WeierstrassCurve.frobeniusRevCharPoly`. -/
theorem frobeniusRevCharPoly_def {R : Type*} [CommRing R] (af : R) (Nq : ℕ) :
    frobeniusRevCharPoly af Nq =
      1 - Polynomial.C af * Polynomial.X + Polynomial.C (Nq : R) * Polynomial.X ^ 2 := rfl

/-- Evaluating `WeierstrassCurve.frobeniusRevCharPoly` at an arbitrary element $x \in R$. -/
theorem eval_frobeniusRevCharPoly {R : Type*} [CommRing R] (af : R) (Nq : ℕ) (x : R) :
    (frobeniusRevCharPoly af Nq).eval x = 1 - af * x + (Nq : R) * x ^ 2 := by
  simp [frobeniusRevCharPoly_def]

/-- Evaluating `WeierstrassCurve.frobeniusRevCharPoly` at $0$ yields $1$. -/
@[simp] theorem eval_zero_frobeniusRevCharPoly {R : Type*} [CommRing R] (af : R) (Nq : ℕ) :
    (frobeniusRevCharPoly af Nq).eval 0 = 1 := by simp [frobeniusRevCharPoly_def]

/-- Evaluating `frobeniusRevCharPoly` at $1$ yields $1 - a_{\mathfrak{f}} + N_q$. -/
@[simp] theorem eval_one_frobeniusRevCharPoly {R : Type*} [CommRing R] (af : R) (Nq : ℕ) :
    (frobeniusRevCharPoly af Nq).eval 1 = 1 - af + (Nq : R) := by simp [frobeniusRevCharPoly_def]

/-- Eichler–Shimura elliptic residue point count $1 + N_q - a_{\mathfrak{f}}$. -/
def eichlerShimuraEllipticPointCount (Nq : ℕ) (af : ℤ) : ℤ := 1 + (Nq : ℤ) - af

/-- Evaluating `WeierstrassCurve.eichlerShimuraEllipticPointCount`. -/
@[simp, grind =] theorem eichlerShimuraEllipticPointCount_apply (Nq : ℕ) (af : ℤ) :
    eichlerShimuraEllipticPointCount Nq af = 1 + (Nq : ℤ) - af := rfl

/-- `WeierstrassCurve.eichlerShimuraEllipticPointCount` agrees with
`WeierstrassCurve.frobeniusRevCharPoly` evaluated at $1$. -/
theorem eichlerShimuraEllipticPointCount_eq_eval_one (Nq : ℕ) (af : ℤ) :
    eichlerShimuraEllipticPointCount Nq af = (frobeniusRevCharPoly af Nq).eval 1 := by
  rw [eval_one_frobeniusRevCharPoly, eichlerShimuraEllipticPointCount_apply]; ring

/-- Eichler–Shimura fake elliptic point count $(1 + N_q - a_{\mathfrak{f}})^2$. -/
def eichlerShimuraFakeEllipticPointCount (Nq : ℕ) (af : ℤ) : ℤ := (1 + (Nq : ℤ) - af) ^ 2

/-- Evaluating `WeierstrassCurve.eichlerShimuraFakeEllipticPointCount`. -/
@[simp, grind =] theorem eichlerShimuraFakeEllipticPointCount_apply (Nq : ℕ) (af : ℤ) :
    eichlerShimuraFakeEllipticPointCount Nq af = (1 + (Nq : ℤ) - af) ^ 2 := rfl

/-- `WeierstrassCurve.eichlerShimuraFakeEllipticPointCount` agrees with the square of
`WeierstrassCurve.frobeniusRevCharPoly` evaluated at $1$. -/
theorem eichlerShimuraFakeEllipticPointCount_eq_eval_one_sq (Nq : ℕ) (af : ℤ) :
    eichlerShimuraFakeEllipticPointCount Nq af = ((frobeniusRevCharPoly af Nq).eval 1) ^ 2 := by
  rw [← eichlerShimuraEllipticPointCount_eq_eval_one, eichlerShimuraEllipticPointCount_apply,
    eichlerShimuraFakeEllipticPointCount_apply]

/-- Eichler–Shimura elliptic point-count relation on $S \subseteq \iota$. -/
def HasEichlerShimuraEllipticPointCount {ι : Type*} (S : Set ι) (N : ι → ℕ) (af : ι → ℤ)
    (cardE : ι → ℕ) : Prop :=
  ∀ q ∈ S, (cardE q : ℤ) = eichlerShimuraEllipticPointCount (N q) (af q)

/-- Unfolding characterization of `WeierstrassCurve.HasEichlerShimuraEllipticPointCount`. -/
@[simp, grind =]
theorem hasEichlerShimuraEllipticPointCount_iff {ι : Type*} {S : Set ι} {N : ι → ℕ} {af : ι → ℤ}
    {cardE : ι → ℕ} :
    HasEichlerShimuraEllipticPointCount S N af cardE ↔
      ∀ q ∈ S, (cardE q : ℤ) = eichlerShimuraEllipticPointCount (N q) (af q) := Iff.rfl

/-- `WeierstrassCurve.HasEichlerShimuraEllipticPointCount` is monotone under shrinking $S$. -/
theorem HasEichlerShimuraEllipticPointCount.mono {ι : Type*} {S T : Set ι} {N : ι → ℕ}
    {af : ι → ℤ} {cardE : ι → ℕ} (h : HasEichlerShimuraEllipticPointCount S N af cardE)
    (hsub : T ⊆ S) :
    HasEichlerShimuraEllipticPointCount T N af cardE :=
  fun q hq ↦ h q (hsub hq)

/-- `WeierstrassCurve.HasEichlerShimuraEllipticPointCount` holds on $S$ if and only if
$N(q) + 1 - c_E(q) = a_{\mathfrak{f}}(q)$ for every $q \in S$. -/
theorem hasEichlerShimuraEllipticPointCount_iff_trace_eq {ι : Type*} (S : Set ι) (N : ι → ℕ)
    (af : ι → ℤ) (cardE : ι → ℕ) :
    HasEichlerShimuraEllipticPointCount S N af cardE ↔
      ∀ q ∈ S, (N q : ℤ) + 1 - (cardE q : ℤ) = af q := by
  rw [hasEichlerShimuraEllipticPointCount_iff]
  refine forall₂_congr fun q _ ↦ ?_
  rw [eichlerShimuraEllipticPointCount_apply]; omega

/-- For Weierstrass curves over finite fields, the Eichler–Shimura elliptic point-count relation
against `WeierstrassCurve.pointCount` holds iff `WeierstrassCurve.frobeniusTrace` equals
$a_{\mathfrak{f}}$ on $S$. -/
theorem hasEichlerShimuraEllipticPointCount_pointCount_iff_frobeniusTrace_eq {ι : Type*}
    {F : ι → Type*} [∀ q, Field (F q)] [∀ q, Finite (F q)] (W : ∀ q, WeierstrassCurve (F q))
    (S : Set ι) (af : ι → ℤ) :
    HasEichlerShimuraEllipticPointCount S (fun q ↦ Nat.card (F q)) af (fun q ↦ (W q).pointCount) ↔
      ∀ q ∈ S, (W q).frobeniusTrace = af q := by
  rw [hasEichlerShimuraEllipticPointCount_iff_trace_eq]
  exact forall₂_congr fun q _ ↦ by rw [(W q).frobeniusTrace_def]

/-- Positive witness for `WeierstrassCurve.HasEichlerShimuraEllipticPointCount` on $\mathbb{Z}$. -/
theorem hasEichlerShimuraEllipticPointCount_five :
    HasEichlerShimuraEllipticPointCount ({0} : Set ℤ) (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ 4) :=
  fun _ _ ↦ rfl

/-- Negative witness for `WeierstrassCurve.HasEichlerShimuraEllipticPointCount` on $\mathbb{Z}$. -/
theorem not_hasEichlerShimuraEllipticPointCount_five :
    ¬ HasEichlerShimuraEllipticPointCount ({0} : Set ℤ) (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ 5) :=
  fun h ↦ absurd (h 0 (Set.mem_singleton 0)) (by decide)

/-- Eichler–Shimura fake elliptic point-count relation on $S \subseteq \iota$. -/
def HasEichlerShimuraFakeEllipticPointCount {ι : Type*} (S : Set ι) (N : ι → ℕ) (af : ι → ℤ)
    (cardA : ι → ℕ) : Prop :=
  ∀ q ∈ S, (cardA q : ℤ) = eichlerShimuraFakeEllipticPointCount (N q) (af q)

/-- Unfolding characterization of `WeierstrassCurve.HasEichlerShimuraFakeEllipticPointCount`. -/
@[simp, grind =]
theorem hasEichlerShimuraFakeEllipticPointCount_iff {ι : Type*} {S : Set ι} {N : ι → ℕ}
    {af : ι → ℤ} {cardA : ι → ℕ} :
    HasEichlerShimuraFakeEllipticPointCount S N af cardA ↔
      ∀ q ∈ S, (cardA q : ℤ) = eichlerShimuraFakeEllipticPointCount (N q) (af q) := Iff.rfl

/-- `WeierstrassCurve.HasEichlerShimuraFakeEllipticPointCount` is monotone under shrinking $S$. -/
theorem HasEichlerShimuraFakeEllipticPointCount.mono {ι : Type*} {S T : Set ι} {N : ι → ℕ}
    {af : ι → ℤ} {cardA : ι → ℕ} (h : HasEichlerShimuraFakeEllipticPointCount S N af cardA)
    (hsub : T ⊆ S) :
    HasEichlerShimuraFakeEllipticPointCount T N af cardA :=
  fun q hq ↦ h q (hsub hq)

/-- Squaring $c_E$ transfers `HasEichlerShimuraEllipticPointCount` to
`HasEichlerShimuraFakeEllipticPointCount` on $S$. -/
theorem hasEichlerShimuraFakeEllipticPointCount_of_elliptic {ι : Type*} {S : Set ι} {N : ι → ℕ}
    {af : ι → ℤ} {cardE : ι → ℕ} (hE : HasEichlerShimuraEllipticPointCount S N af cardE) :
    HasEichlerShimuraFakeEllipticPointCount S N af (fun q ↦ cardE q ^ 2) := by
  intro q hq
  rw [Nat.cast_pow, hE q hq, eichlerShimuraEllipticPointCount_apply,
    eichlerShimuraFakeEllipticPointCount_apply]

/-- Positive witness for `HasEichlerShimuraFakeEllipticPointCount` on $\mathbb{Z}$. -/
theorem hasEichlerShimuraFakeEllipticPointCount_five :
    HasEichlerShimuraFakeEllipticPointCount ({0} : Set ℤ) (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ 16) :=
  fun _ _ ↦ rfl

/-- Negative witness for `HasEichlerShimuraFakeEllipticPointCount` on $\mathbb{Z}$. -/
theorem not_hasEichlerShimuraFakeEllipticPointCount_five :
    ¬ HasEichlerShimuraFakeEllipticPointCount ({0} : Set ℤ) (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ 15) :=
  fun h ↦ absurd (h 0 (Set.mem_singleton 0)) (by decide)

end EichlerShimura

end WeierstrassCurve
/-! ### Coordinate-sum augmentation, simultaneous eigenvectors, and Jacquet–Langlands -/

namespace Submodule

/-- For any finite type $\alpha$ with decidable equality and any ring $K$, the augmentation kernel
`LinearMap.ker (Pi.basisFun K α).sumCoords` is spanned by indicator differences
$\delta_i - \delta_{i_0}$ from a base index $i_0 \in \alpha$. -/
theorem ker_sumCoords_basisFun_eq_span {α K : Type*} [Finite α] [DecidableEq α] [Ring K]
    (i₀ : α) :
    LinearMap.ker (Pi.basisFun K α).sumCoords =
      Submodule.span K (Set.range fun i : α ↦ Pi.single i (1 : K) - Pi.single i₀ 1) := by
  simpa only [Pi.basisFun_apply] using (Pi.basisFun K α).ker_sumCoords_eq_span i₀

/-- Over a ring $K$, whenever `Fintype.card α` is invertible in $K$, the constant-function line
$K \cdot 1$ and `LinearMap.ker (Pi.basisFun K α).sumCoords` are complementary in $\alpha \to K$. -/
theorem isCompl_span_one_ker_sumCoords {α K : Type*} [Fintype α] [Ring K]
    (hcard : IsUnit (Fintype.card α : K)) :
    IsCompl (Submodule.span K {(1 : α → K)}) (LinearMap.ker (Pi.basisFun K α).sumCoords) := by
  let u : Kˣ := hcard.unit
  have hu : (u : K) = (Fintype.card α : K) := IsUnit.unit_spec hcard
  have hsum_one : (Pi.basisFun K α).sumCoords (1 : α → K) = (Fintype.card α : K) := by simp
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro f hf hker
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [LinearMap.mem_ker, map_smul, hsum_one, smul_eq_mul, ← hu] at hker
    have hc : c = 0 := by
      calc c = c * ((u : K) * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
        _ = (c * (u : K)) * ↑u⁻¹ := (mul_assoc c _ _).symm
        _ = 0 := by rw [hker, zero_mul]
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    let c : K := (Pi.basisFun K α).sumCoords f * ↑u⁻¹
    refine Submodule.mem_sup.mpr
      ⟨c • (1 : α → K), Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1),
        f - c • (1 : α → K), ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, hsum_one, smul_eq_mul, ← hu]
    calc (Pi.basisFun K α).sumCoords f - ((Pi.basisFun K α).sumCoords f * ↑u⁻¹) * (u : K)
        = (Pi.basisFun K α).sumCoords f - (Pi.basisFun K α).sumCoords f * (↑u⁻¹ * (u : K)) := by
          rw [mul_assoc]
      _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]

end Submodule

namespace LinearMap

section SimultaneousEigenvector

/-- A vector $f \in M$ is a simultaneous eigenvector on $S \subseteq \iota$ for a family
$T : \iota \to (M \to_R M)$ with eigenvalue system $a : \iota \to R$ if $f \ne 0$ and
$T_v(f) = a(v) \cdot f$ for every $v \in S$. -/
def IsSimultaneousEigenvector {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (T : ι → M →ₗ[R] M) (S : Set ι) (f : M) (a : ι → R) : Prop :=
  f ≠ 0 ∧ ∀ v ∈ S, T v f = a v • f

/-- Unfolding characterization of `LinearMap.IsSimultaneousEigenvector`. -/
@[simp, grind =]
theorem isSimultaneousEigenvector_iff {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : ι → M →ₗ[R] M} {S : Set ι} {f : M} {a : ι → R} :
    IsSimultaneousEigenvector T S f a ↔ f ≠ 0 ∧ ∀ v ∈ S, T v f = a v • f := Iff.rfl

/-- Every simultaneous eigenvector is nonzero. -/
theorem IsSimultaneousEigenvector.ne_zero {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {T : ι → M →ₗ[R] M} {S : Set ι} {f : M} {a : ι → R}
    (h : IsSimultaneousEigenvector T S f a) : f ≠ 0 := h.1

/-- Action of $T_v$ on a simultaneous eigenvector at an index $v \in S$. -/
theorem IsSimultaneousEigenvector.apply_eq_smul {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {T : ι → M →ₗ[R] M} {S : Set ι} {f : M} {a : ι → R}
    (h : IsSimultaneousEigenvector T S f a) {v : ι} (hv : v ∈ S) : T v f = a v • f := h.2 v hv

/-- `LinearMap.IsSimultaneousEigenvector` is monotone under shrinking $S$. -/
theorem IsSimultaneousEigenvector.mono {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : ι → M →ₗ[R] M} {S S' : Set ι} {f : M} {a : ι → R}
    (h : IsSimultaneousEigenvector T S f a) (hsub : S' ⊆ S) :
    IsSimultaneousEigenvector T S' f a :=
  ⟨h.1, fun v hv ↦ h.2 v (hsub hv)⟩

/-- Over a ring $R$ acting without zero scalar divisors on $M$, the simultaneous eigenvalue system
of a simultaneous eigenvector on $S$ is uniquely determined on $S$. -/
theorem IsSimultaneousEigenvector.eq_on_of_noZeroSMulDivisors {ι R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M] {T : ι → M →ₗ[R] M} {S : Set ι}
    {f : M} {a b : ι → R} (ha : IsSimultaneousEigenvector T S f a)
    (hb : IsSimultaneousEigenvector T S f b) :
    Set.EqOn a b S := by
  intro v hv
  have hsub : (a v - b v) • f = 0 := by
    rw [sub_smul, ← ha.apply_eq_smul hv, ← hb.apply_eq_smul hv, sub_self]
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero hsub).resolve_right ha.ne_zero)

/-- Positive witness for `IsSimultaneousEigenvector` on $1 \in R$ over nontrivial $R$. -/
theorem isSimultaneousEigenvector_id_one {R : Type*} [Semiring R] [Nontrivial R] :
    IsSimultaneousEigenvector (fun _ : ℤ ↦ (LinearMap.id : R →ₗ[R] R)) ({0} : Set ℤ) (1 : R)
      (fun _ ↦ 1) :=
  ⟨one_ne_zero, fun _ _ ↦ (one_smul R (1 : R)).symm⟩

/-- Over nontrivial $R$, neither $(0, 1)$ nor $(1, 0)$ satisfies `IsSimultaneousEigenvector` for
`LinearMap.id`. -/
theorem not_isSimultaneousEigenvector_id_one_zero {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsSimultaneousEigenvector (fun _ : ℤ ↦ (LinearMap.id : R →ₗ[R] R)) ({0} : Set ℤ) (0 : R)
        (fun _ ↦ 1) ∧
      ¬ IsSimultaneousEigenvector (fun _ : ℤ ↦ (LinearMap.id : R →ₗ[R] R)) ({0} : Set ℤ) (1 : R)
        (fun _ ↦ 0) :=
  ⟨fun h ↦ h.ne_zero rfl, fun h ↦ by
    have h0 := h.apply_eq_smul (Set.mem_singleton (0 : ℤ))
    rw [id_apply, zero_smul] at h0; exact one_ne_zero h0⟩

end SimultaneousEigenvector

section JacquetLanglands

variable {ι K SQuat SHilb : Type*} [Semiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb]
  [Module K SQuat] [Module K SHilb]

/-- A $K$-linear map $j_{\mathrm{JL}} : S_{\mathrm{Quat}} \to_K S_{\mathrm{Hilb}}$ is a
Hecke-equivariant Jacquet–Langlands embedding onto $S^{\mathrm{new}} \le S_{\mathrm{Hilb}}$ for
Hecke operator families $T^{\mathrm{quat}}, T^{\mathrm{hilb}}$ on $S \subseteq \iota$ if it is
injective, has range $S^{\mathrm{new}}$, and intertwines $T^{\mathrm{quat}}_v$ with
$T^{\mathrm{hilb}}_v$ for every $v \in S$. -/
def IsJacquetLanglandsEmbedding (TQuat : ι → SQuat →ₗ[K] SQuat)
    (THilb : ι → SHilb →ₗ[K] SHilb) (S : Set ι) (SNew : Submodule K SHilb)
    (jJL : SQuat →ₗ[K] SHilb) : Prop :=
  Function.Injective jJL ∧ LinearMap.range jJL = SNew ∧
    ∀ v ∈ S, jJL.comp (TQuat v) = (THilb v).comp jJL

/-- Unfolding characterization of `LinearMap.IsJacquetLanglandsEmbedding`. -/
@[simp, grind =]
theorem isJacquetLanglandsEmbedding_iff {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} :
    IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL ↔
      Function.Injective jJL ∧ LinearMap.range jJL = SNew ∧
        ∀ v ∈ S, jJL.comp (TQuat v) = (THilb v).comp jJL := Iff.rfl

/-- Every Jacquet–Langlands embedding is injective. -/
theorem IsJacquetLanglandsEmbedding.injective {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) :
    Function.Injective jJL := hJL.1

/-- The range of a Jacquet–Langlands embedding equals $S^{\mathrm{new}}$. -/
theorem IsJacquetLanglandsEmbedding.range_eq {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) :
    LinearMap.range jJL = SNew := hJL.2.1

/-- A Jacquet–Langlands embedding intertwines $T^{\mathrm{quat}}_v$ and $T^{\mathrm{hilb}}_v$ for
every $v \in S$. -/
theorem IsJacquetLanglandsEmbedding.intertwines {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    {v : ι} (hv : v ∈ S) :
    jJL.comp (TQuat v) = (THilb v).comp jJL := hJL.2.2 v hv

/-- Pointwise Hecke intertwining for a Jacquet–Langlands embedding at $v \in S$. -/
theorem IsJacquetLanglandsEmbedding.map_hecke {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    {v : ι} (hv : v ∈ S) (f : SQuat) :
    jJL (TQuat v f) = THilb v (jJL f) :=
  LinearMap.congr_fun (hJL.intertwines hv) f

/-- `LinearMap.IsJacquetLanglandsEmbedding` is monotone under shrinking $S$. -/
theorem IsJacquetLanglandsEmbedding.mono {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S S' : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    (hsub : S' ⊆ S) :
    IsJacquetLanglandsEmbedding TQuat THilb S' SNew jJL :=
  ⟨hJL.1, hJL.2.1, fun v hv ↦ hJL.2.2 v (hsub hv)⟩

/-- Every element in the image of a Jacquet–Langlands embedding belongs to $S^{\mathrm{new}}$. -/
theorem IsJacquetLanglandsEmbedding.apply_mem {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    (f : SQuat) :
    jJL f ∈ SNew := by
  rw [← hJL.range_eq]; exact mem_range_self jJL f

/-- The newspace $S^{\mathrm{new}}$ of a Jacquet–Langlands embedding is stable under every Hecke
operator $T^{\mathrm{hilb}}_v$ with $v \in S$. -/
theorem IsJacquetLanglandsEmbedding.hecke_mem_newspace {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    {v : ι} (hv : v ∈ S) {g : SHilb} (hg : g ∈ SNew) :
    THilb v g ∈ SNew := by
  rw [← hJL.range_eq] at hg ⊢
  rcases hg with ⟨f, rfl⟩
  exact ⟨TQuat v f, hJL.map_hecke hv f⟩

/-- For any Hecke-invariant submodule $S^{\mathrm{new}} \le S_{\mathrm{Hilb}}$, the inclusion
`Submodule.subtype` is a Jacquet–Langlands embedding for the restricted Hecke operators. -/
theorem isJacquetLanglandsEmbedding_subtype {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    (SNew : Submodule K SHilb) (hinv : ∀ v, ∀ g ∈ SNew, THilb v g ∈ SNew) :
    IsJacquetLanglandsEmbedding (fun v ↦ (THilb v).restrict (hinv v)) THilb S SNew SNew.subtype :=
  ⟨Submodule.subtype_injective SNew, Submodule.range_subtype SNew,
    fun _ _ ↦ LinearMap.ext fun _ ↦ rfl⟩

/-- A Jacquet–Langlands embedding $j_{\mathrm{JL}}$ onto $S^{\mathrm{new}}$ corestricts to a
canonical $K$-linear equivalence $S_{\mathrm{Quat}} \simeq_K S^{\mathrm{new}}$. -/
noncomputable def IsJacquetLanglandsEmbedding.equiv {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) :
    SQuat ≃ₗ[K] SNew :=
  (LinearEquiv.ofInjective jJL hJL.injective).trans (LinearEquiv.ofEq _ _ hJL.range_eq)

/-- Coercing `hJL.equiv f` to $S_{\mathrm{Hilb}}$ recovers $j_{\mathrm{JL}}(f)$. -/
@[simp, grind =] theorem IsJacquetLanglandsEmbedding.equiv_apply_coe
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (f : SQuat) :
    (hJL.equiv f : SHilb) = jJL f := rfl

/-- Applying `hJL.equiv.symm` to $\langle j_{\mathrm{JL}}(f), h_f\rangle$ recovers $f$. -/
@[simp] theorem IsJacquetLanglandsEmbedding.equiv_symm_apply
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (f : SQuat)
    (hf : jJL f ∈ SNew) :
    hJL.equiv.symm ⟨jJL f, hf⟩ = f := by
  apply hJL.equiv.injective; ext; simp

/-- Simultaneous Hecke eigenform transfer across a Jacquet–Langlands embedding. -/
theorem IsJacquetLanglandsEmbedding.isSimultaneousEigenvector_iff
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (f : SQuat) (a : ι → K) :
    IsSimultaneousEigenvector THilb S (jJL f) a ↔
      IsSimultaneousEigenvector TQuat S f a := by
  rw [LinearMap.isSimultaneousEigenvector_iff, LinearMap.isSimultaneousEigenvector_iff,
    map_ne_zero_iff jJL hJL.injective]
  refine and_congr_right' (forall₂_congr fun v hv ↦ ?_)
  rw [← hJL.map_hecke hv f, ← jJL.map_smul, hJL.injective.eq_iff]

/-- Spectral Jacquet–Langlands correspondence: a simultaneous Hecke eigensystem $a$ on $S$ occurs
in $S^{\mathrm{new}} \le S_{\mathrm{Hilb}}$ if and only if it occurs in $S_{\mathrm{Quat}}$. -/
theorem IsJacquetLanglandsEmbedding.exists_isSimultaneousEigenvector_iff
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (a : ι → K) :
    (∃ g ∈ SNew, IsSimultaneousEigenvector THilb S g a) ↔
      ∃ f : SQuat, IsSimultaneousEigenvector TQuat S f a := by
  constructor
  · rintro ⟨g, hg, hvec⟩
    rw [← hJL.range_eq] at hg
    rcases hg with ⟨f, rfl⟩
    exact ⟨f, (hJL.isSimultaneousEigenvector_iff f a).mp hvec⟩
  · rintro ⟨f, hvec⟩
    exact ⟨jJL f, hJL.apply_mem f, (hJL.isSimultaneousEigenvector_iff f a).mpr hvec⟩

end JacquetLanglands

section JacquetLanglandsWitnessesAndTheta

/-- Over any semiring $K$, `LinearMap.inl K K K` is a Jacquet–Langlands embedding of $K$ onto
$\ker(\mathrm{snd}) \le K \times K$ intertwining identity Hecke families. -/
theorem isJacquetLanglandsEmbedding_inl (K : Type*) [Semiring K] :
    IsJacquetLanglandsEmbedding (fun _ : ℤ ↦ (LinearMap.id : K →ₗ[K] K))
      (fun _ : ℤ ↦ (LinearMap.id : K × K →ₗ[K] K × K)) ({0} : Set ℤ)
      (LinearMap.ker (LinearMap.snd K K K)) (LinearMap.inl K K K) :=
  ⟨LinearMap.inl_injective, LinearMap.range_inl K K K, fun _ _ ↦ rfl⟩

/-- Over any nontrivial semiring $K$, $0 : K \to_K K \times K$ is not a Jacquet–Langlands
embedding. -/
theorem not_isJacquetLanglandsEmbedding_zero {K : Type*} [Semiring K] [Nontrivial K] :
    ¬ IsJacquetLanglandsEmbedding (fun _ : ℤ ↦ (LinearMap.id : K →ₗ[K] K))
        (fun _ : ℤ ↦ (LinearMap.id : K × K →ₗ[K] K × K)) ({0} : Set ℤ)
        (LinearMap.ker (LinearMap.snd K K K)) (0 : K →ₗ[K] K × K) := by
  rintro ⟨hinj, -, -⟩
  exact one_ne_zero (hinj (by rfl : (0 : K →ₗ[K] K × K) 1 = (0 : K →ₗ[K] K × K) 0))

/-- Over any nontrivial semiring $K$, an injective map onto $S^{\mathrm{new}}$ that fails to
intertwine the Hecke operators on $S$ is not a Jacquet–Langlands embedding. -/
theorem not_isJacquetLanglandsEmbedding_of_not_intertwines {K : Type*} [Semiring K] [Nontrivial K] :
    ¬ IsJacquetLanglandsEmbedding (fun _ : ℤ ↦ (0 : K →ₗ[K] K))
        (fun _ : ℤ ↦ (LinearMap.id : K × K →ₗ[K] K × K)) ({0} : Set ℤ)
        (LinearMap.ker (LinearMap.snd K K K)) (LinearMap.inl K K K) := by
  intro hJL
  have h0 := hJL.map_hecke (Set.mem_singleton (0 : ℤ)) (1 : K)
  have h1 : (0 : K) = 1 := congrArg Prod.fst h0
  exact one_ne_zero h1.symm

/-- Indicator-basis double-sum expansion of any $K$-bilinear map
$B : (\alpha \to K) \to_K (\alpha \to K) \to_K M$ over a finite index type $\alpha$:
$B(f, g) = \sum_{i \in \alpha} \sum_{j \in \alpha} (f(i) g(j)) \cdot B(\delta_i, \delta_j)$. -/
theorem bilinear_pi_apply_eq_sum {α K M : Type*} [Fintype α] [DecidableEq α] [CommSemiring K]
    [AddCommMonoid M] [Module K M] (B : (α → K) →ₗ[K] (α → K) →ₗ[K] M) (f g : α → K) :
    B f g = ∑ i : α, ∑ j : α, (f i * g j) • B (Pi.single i 1) (Pi.single j 1) := by
  have hexp : ∀ h : α → K, h = ∑ i : α, h i • Pi.single i (1 : K) := fun h ↦ by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using ((Pi.basisFun K α).sum_repr h).symm
  have hf : B f g = ∑ i : α, f i • B (Pi.single i 1) g := by
    conv_lhs => rw [hexp f]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg : B (Pi.single i 1) g = ∑ j : α, g j • B (Pi.single i 1) (Pi.single j 1) := by
    conv_lhs => rw [hexp g]
    simp only [map_sum, map_smul]
  rw [hg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_smul (f i) (g j) _).symm

/-- Induced $K$-bilinear Jacquet–Langlands theta pairing
$\Theta_{\mathrm{JL}}(f, g) = \sum_{i, j \in \alpha} (f(i) g(j)) \cdot e_{\mathrm{JL}}(\theta_{i,j})
\in S^{\mathrm{new}}$ associated to a Jacquet–Langlands embedding $j_{\mathrm{JL}}$ and a
quaternionic theta kernel $\theta : \alpha \to \alpha \to S_{\mathrm{Quat}}$. -/
def jacquetLanglandsThetaPairing {ι α K SQuat SHilb : Type*} [Fintype α] [CommSemiring K]
    [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat] [Module K SHilb]
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat) :
    (α → K) →ₗ[K] (α → K) →ₗ[K] SNew where
  toFun f :=
    { toFun g := ⟨jJL (∑ i : α, ∑ j : α, (f i * g j) • θ i j), hJL.apply_mem _⟩
      map_add' g₁ g₂ := Subtype.ext <| by
        simp [mul_add, add_smul, Finset.sum_add_distrib, map_sum, map_add]
      map_smul' c g := Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul]
        rw [← map_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_left_comm] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ Subtype.ext <| by
    simp [add_mul, add_smul, Finset.sum_add_distrib, map_sum, map_add]
  map_smul' c f := LinearMap.ext fun g ↦ Subtype.ext <| by
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, RingHom.id_apply, SetLike.val_smul]
    rw [← map_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_assoc]

/-- Coercing `LinearMap.jacquetLanglandsThetaPairing hJL θ f g` to $S_{\mathrm{Hilb}}$ yields
$j_{\mathrm{JL}}(\sum_{i, j} (f(i) g(j)) \cdot \theta(i, j))$. -/
@[simp, grind =] theorem jacquetLanglandsThetaPairing_apply_coe {ι α K SQuat SHilb : Type*}
    [Fintype α] [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat]
    [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat)
    (f g : α → K) :
    (jacquetLanglandsThetaPairing hJL θ f g : SHilb) =
      jJL (∑ i : α, ∑ j : α, (f i * g j) • θ i j) := rfl

/-- `LinearMap.jacquetLanglandsThetaPairing` factors through `hJL.equiv` on the double-sum
quaternionic pairing. -/
theorem jacquetLanglandsThetaPairing_apply_eq_equiv {ι α K SQuat SHilb : Type*} [Fintype α]
    [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat] [Module K SHilb]
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat)
    (f g : α → K) :
    jacquetLanglandsThetaPairing hJL θ f g =
      hJL.equiv (∑ i : α, ∑ j : α, (f i * g j) • θ i j) := rfl

/-- Evaluating `LinearMap.jacquetLanglandsThetaPairing hJL θ` on indicator basis elements
$(\delta_i, \delta_j)$ recovers $e_{\mathrm{JL}}(\theta(i, j))$ without killing off-diagonal
pairs. -/
@[simp] theorem jacquetLanglandsThetaPairing_single {ι α K SQuat SHilb : Type*} [Fintype α]
    [DecidableEq α] [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat]
    [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat) (i j : α) :
    jacquetLanglandsThetaPairing hJL θ (Pi.single i 1) (Pi.single j 1) =
      hJL.equiv (θ i j) := by
  apply Subtype.ext
  rw [jacquetLanglandsThetaPairing_apply_coe, IsJacquetLanglandsEmbedding.equiv_apply_coe]
  congr 1
  simp [Pi.single_apply]

/-- Indicator-basis double-sum expansion of `LinearMap.jacquetLanglandsThetaPairing` via
`LinearMap.bilinear_pi_apply_eq_sum`. -/
theorem jacquetLanglandsThetaPairing_eq_sum {ι α K SQuat SHilb : Type*} [Fintype α]
    [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat]
    [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat)
    (f g : α → K) :
    jacquetLanglandsThetaPairing hJL θ f g =
      ∑ i : α, ∑ j : α, (f i * g j) • hJL.equiv (θ i j) := by
  classical
  rw [bilinear_pi_apply_eq_sum (jacquetLanglandsThetaPairing hJL θ) f g]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacquetLanglandsThetaPairing_single]

/-- Every $K$-bilinear pairing $B : (\alpha \to K) \to_K (\alpha \to K) \to_K S^{\mathrm{new}}$
arises as `LinearMap.jacquetLanglandsThetaPairing hJL` for the theta kernel
$\theta(i, j) = e_{\mathrm{JL}}^{-1}(B(\delta_i, \delta_j))$. -/
theorem eq_jacquetLanglandsThetaPairing_of_bilinear {ι α K SQuat SHilb : Type*} [Fintype α]
    [DecidableEq α] [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat]
    [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    (B : (α → K) →ₗ[K] (α → K) →ₗ[K] SNew) :
    B = jacquetLanglandsThetaPairing hJL
      (fun i j ↦ hJL.equiv.symm (B (Pi.single i 1) (Pi.single j 1))) := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [bilinear_pi_apply_eq_sum B f g, jacquetLanglandsThetaPairing_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Action of a Hilbert Hecke operator $T^{\mathrm{hilb}}_v$ ($v \in S$) on the Jacquet–Langlands
theta pairing applies $T^{\mathrm{quat}}_v$ entrywise to the theta kernel $\theta$. -/
theorem jacquetLanglandsThetaPairing_map_hecke {ι α K SQuat SHilb : Type*} [Fintype α]
    [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat] [Module K SHilb]
    {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL) (θ : α → α → SQuat)
    {v : ι} (hv : v ∈ S) (f g : α → K) :
    THilb v (jacquetLanglandsThetaPairing hJL θ f g : SHilb) =
      (jacquetLanglandsThetaPairing hJL (fun i j ↦ TQuat v (θ i j)) f g : SHilb) := by
  rw [jacquetLanglandsThetaPairing_apply_coe, jacquetLanglandsThetaPairing_apply_coe,
    ← hJL.map_hecke hv, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- Left Hecke equivariance of the Jacquet–Langlands theta pairing: if the theta kernel $\theta$
satisfies the Brandt–Hecke relation $T^{\mathrm{quat}}_v(\theta_{i, j}) = \sum_k
(B^{\mathrm{quat}}_v \delta_i)(k) \cdot \theta_{k, j}$ on $S$, then
$T^{\mathrm{hilb}}_v(\Theta_{\mathrm{JL}}(f, g)) = \Theta_{\mathrm{JL}}(B^{\mathrm{quat}}_v f,
g)$ for all $v \in S$ and $f, g : \alpha \to K$. -/
theorem jacquetLanglandsThetaPairing_hecke_left {ι α K SQuat SHilb : Type*} [Fintype α]
    [DecidableEq α] [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb] [Module K SQuat]
    [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat} {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι}
    {SNew : Submodule K SHilb} {jJL : SQuat →ₗ[K] SHilb}
    (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    {BQuat : ι → (α → K) →ₗ[K] (α → K)} {θ : α → α → SQuat}
    (hcompat : ∀ v ∈ S, ∀ i j : α,
      TQuat v (θ i j) = ∑ k : α, BQuat v (Pi.single i 1) k • θ k j)
    {v : ι} (hv : v ∈ S) (f g : α → K) :
    THilb v (jacquetLanglandsThetaPairing hJL θ f g : SHilb) =
      (jacquetLanglandsThetaPairing hJL θ (BQuat v f) g : SHilb) := by
  rw [jacquetLanglandsThetaPairing_map_hecke hJL θ hv f g, jacquetLanglandsThetaPairing_apply_coe,
    jacquetLanglandsThetaPairing_apply_coe]
  congr 1
  have hBf : ∀ k : α, BQuat v f k = ∑ i : α, f i * BQuat v (Pi.single i 1) k := fun k ↦ by
    have hexp : f = ∑ i : α, f i • Pi.single i (1 : K) := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using ((Pi.basisFun K α).sum_repr f).symm
    conv_lhs => rw [hexp]
    simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : α, ∑ j : α, (f i * g j) • TQuat v (θ i j)
      = ∑ i : α, ∑ j : α, ∑ k : α,
          ((f i * BQuat v (Pi.single i 1) k) * g j) • θ k j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcompat v hv i j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, mul_right_comm]
    _ = ∑ i : α, ∑ k : α, ∑ j : α,
          ((f i * BQuat v (Pi.single i 1) k) * g j) • θ k j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : α, ∑ i : α, ∑ j : α,
          ((f i * BQuat v (Pi.single i 1) k) * g j) • θ k j := Finset.sum_comm
    _ = ∑ k : α, ∑ j : α, ∑ i : α,
          ((f i * BQuat v (Pi.single i 1) k) * g j) • θ k j := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ k : α, ∑ j : α, (BQuat v f k * g j) • θ k j := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hBf k, Finset.sum_mul, Finset.sum_smul]

/-- Eichler–Shimizu theta eigenform transfer: pairing a simultaneous $B^{\mathrm{quat}}$-eigenvector
$f$ against any $g$ with nonvanishing $\Theta_{\mathrm{JL}}(f, g)$ produces a simultaneous
$T^{\mathrm{hilb}}$-eigenvector in $S^{\mathrm{new}}$ with the same Hecke eigenvalues. -/
theorem isSimultaneousEigenvector_jacquetLanglandsThetaPairing {ι α K SQuat SHilb : Type*}
    [Fintype α] [DecidableEq α] [CommSemiring K] [AddCommMonoid SQuat] [AddCommMonoid SHilb]
    [Module K SQuat] [Module K SHilb] {TQuat : ι → SQuat →ₗ[K] SQuat}
    {THilb : ι → SHilb →ₗ[K] SHilb} {S : Set ι} {SNew : Submodule K SHilb}
    {jJL : SQuat →ₗ[K] SHilb} (hJL : IsJacquetLanglandsEmbedding TQuat THilb S SNew jJL)
    {BQuat : ι → (α → K) →ₗ[K] (α → K)} {θ : α → α → SQuat}
    (hcompat : ∀ v ∈ S, ∀ i j : α,
      TQuat v (θ i j) = ∑ k : α, BQuat v (Pi.single i 1) k • θ k j)
    {f g : α → K} {a : ι → K}
    (hf : IsSimultaneousEigenvector BQuat S f a)
    (hne : (jacquetLanglandsThetaPairing hJL θ f g : SHilb) ≠ 0) :
    IsSimultaneousEigenvector THilb S (jacquetLanglandsThetaPairing hJL θ f g : SHilb) a := by
  refine ⟨hne, fun v hv ↦ ?_⟩
  rw [jacquetLanglandsThetaPairing_hecke_left hJL hcompat hv, hf.apply_eq_smul hv,
    map_smul, LinearMap.smul_apply, SetLike.val_smul]

/-- Explicit off-diagonal nonvanishing witness on `Fin 2`: over any nontrivial commutative semiring
$K$, `LinearMap.jacquetLanglandsThetaPairing` preserves off-diagonal indicator pairs
$(\delta_0, \delta_1)$. -/
theorem jacquetLanglandsThetaPairing_finTwo_offDiagonal_ne_zero {K : Type*} [CommSemiring K]
    [Nontrivial K] :
    jacquetLanglandsThetaPairing (isJacquetLanglandsEmbedding_inl K)
        (fun i j : Fin 2 ↦ if i ≠ j then (1 : K) else 0)
        (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1) ≠ 0 := by
  rw [jacquetLanglandsThetaPairing_single]
  intro h
  have h1 : (1 : K) = 0 := by
    simpa using congrArg (fun x : LinearMap.ker (LinearMap.snd K K K) ↦ x.1.1) h
  exact one_ne_zero h1

end JacquetLanglandsWitnessesAndTheta

end LinearMap

end
