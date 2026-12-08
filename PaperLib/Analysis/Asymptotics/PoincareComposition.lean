module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Composition, Algebraic Inversion, and Compositional Reversion of Poincaré Expansions

Given $\psi : \alpha \to \mathbb{K}$ with $\psi = o(1)$ along a filter $l$ over a normed field
$\mathbb{K}$, the power sequence $\varphi_k(x) = \psi(x)^k$ forms an asymptotic scale
(`Asymptotics.isAsymptoticScale_pow`). Building on `PaperLib.Analysis.Asymptotics.PoincareScale`
and `Mathlib.RingTheory.PowerSeries`, this module develops the nonlinear algebraic and compositional
calculus of Poincaré expansions under standard Lean axioms.

## Main declarations

- `Asymptotics.HasPoincareExpansion.comp_tendsto`,
  `Asymptotics.HasAllOrdersPoincareExpansion.comp_tendsto`: pullbacks along filter limits.
- `Asymptotics.HasPoincareExpansion.sum`, `Asymptotics.HasAllOrdersPoincareExpansion.sum`,
  `Asymptotics.HasPoincareExpansion.pow_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.pow_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.mul_psi`,
  `Asymptotics.HasAllOrdersPoincareExpansion.of_mul_psi`,
  `Asymptotics.HasAllOrdersPoincareExpansion.mul_psi_iff`: power scales, sums, powers, and shifts.
- `Asymptotics.HasAllOrdersPoincareExpansion.subst_powerSeries`,
  `Asymptotics.HasAllOrdersPoincareExpansion.comp_zero_pow`: formal power series composition.
- `Asymptotics.hasAllOrdersPoincareExpansion_inv_one_add`,
  `Asymptotics.HasAllOrdersPoincareExpansion.inv_one_add_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.inv_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.div_pow`,
  `Asymptotics.hasAllOrdersPoincareExpansion_log_one_add`,
  `Asymptotics.HasAllOrdersPoincareExpansion.log_one_add_pow`: reciprocals, quotients, and real
  logarithms.
- `Asymptotics.HasAllOrdersPoincareExpansion.isTheta_of_coeff_zero_ne_zero`,
  `Asymptotics.HasAllOrdersPoincareExpansion.substInvOfIsUnit_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.substInv_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.hasPoincareExpansion_substInv_four`: de Bruijn's
  asymptotic compositional reversion and explicit order-$4$ reversion coefficients.
- `Asymptotics.hasPoincareExpansion_log_one_add_add_sq_four`,
  `Asymptotics.hasPoincareExpansion_revert_add_sq_four`,
  `Asymptotics.not_exists_hasAllOrdersPoincareExpansion_revert_sq`: concrete examples and sharpness.
-/

public section

open Filter Finset
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Filter Pullbacks, Power Scales, Shifts, and Integer Powers -/

section PullbackShiftAndPowers

/-- Pulling back a finite-order Poincaré expansion along `Tendsto u l l'`. -/
theorem HasPoincareExpansion.comp_tendsto {α β 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {l' : Filter β} {φ : ℕ → β → 𝕜}
    {f : β → E} {c : ℕ → E} {N : ℕ} {u : α → β} (hf : HasPoincareExpansion l' φ f c N)
    (hu : Tendsto u l l') : HasPoincareExpansion l (fun k x ↦ φ k (u x)) (f ∘ u) c N := by
  rw [hasPoincareExpansion_iff] at hf ⊢; exact hf.comp_tendsto hu

/-- Pulling back an all-orders Poincaré expansion along `Tendsto u l l'`. -/
theorem HasAllOrdersPoincareExpansion.comp_tendsto {α β 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {l' : Filter β} {φ : ℕ → β → 𝕜}
    {f : β → E} {c : ℕ → E} {u : α → β} (hf : HasAllOrdersPoincareExpansion l' φ f c)
    (hu : Tendsto u l l') : HasAllOrdersPoincareExpansion l (fun k x ↦ φ k (u x)) (f ∘ u) c := by
  exact fun N ↦ (hf N).comp_tendsto hu

/-- Finite-sum linearity for Poincaré expansions of order $N$. -/
theorem HasPoincareExpansion.sum {ι α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {l : Filter α} {φ : ℕ → α → 𝕜} {s : Finset ι} {f : ι → α → E}
    {c : ι → ℕ → E} {N : ℕ} (hs : ∀ i ∈ s, HasPoincareExpansion l φ (f i) (c i) N) :
    HasPoincareExpansion l φ (fun x ↦ ∑ i ∈ s, f i x) (fun k ↦ ∑ i ∈ s, c i k) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPoincareExpansion.zero (E := E) l φ N
  | @insert a s ha ih =>
    refine (((hs a (mem_insert_self a s)).add
      (ih fun i hi ↦ hs i (mem_insert_of_mem hi))).congr_left
      (Eventually.of_forall fun x ↦ by simp [sum_insert ha])).congr_coeff fun k _ ↦ ?_
    simp [sum_insert ha]

/-- Finite-sum linearity for all-orders Poincaré expansions. -/
theorem HasAllOrdersPoincareExpansion.sum {ι α 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {φ : ℕ → α → 𝕜} {s : Finset ι}
    {f : ι → α → E} {c : ι → ℕ → E} (hs : ∀ i ∈ s, HasAllOrdersPoincareExpansion l φ (f i) (c i)) :
    HasAllOrdersPoincareExpansion l φ (fun x ↦ ∑ i ∈ s, f i x) (fun k ↦ ∑ i ∈ s, c i k) := by
  exact fun N ↦ HasPoincareExpansion.sum fun i hi ↦ hs i hi N

/-- Every constant vector $a \in E$ admits an all-orders Poincaré expansion along $\psi^k$. -/
theorem hasAllOrdersPoincareExpansion_const_pow {α 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (l : Filter α) (ψ : α → 𝕜) (a : E) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun _ ↦ a)
      (fun k ↦ if k = 0 then a else 0) := by
  rintro (_ | m)
  · simpa [hasPoincareExpansion_zero] using isBigO_const_one 𝕜 a l
  · exact (isBigO_zero (fun x ↦ ψ x ^ (m + 1)) l).congr_left fun x ↦ by
      simp [smul_ite, mem_range.mpr (Nat.succ_pos m)]

/-- Every monomial $\psi(x)^m$ admits an all-orders Poincaré expansion along $\psi^k$ when
$\psi = o(1)$. -/
theorem hasAllOrdersPoincareExpansion_pow_self {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ : α → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜))) (m : ℕ) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ ψ x ^ m)
      (fun k ↦ if k = m then (1 : 𝕜) else 0) := by
  intro N; rw [hasPoincareExpansion_iff]
  by_cases hmN : m < N
  · exact (isBigO_zero (fun x ↦ ψ x ^ N) l).congr_left fun x ↦ by
      simp [smul_eq_mul, mem_range.mpr hmN]
  · have hNm : N ≤ m := le_of_not_gt hmN
    refine ((isAsymptoticScale_pow ((isLittleO_one_iff 𝕜).mp hψ)).isBigO_of_le hNm).congr_left
      fun x ↦ ?_
    have hsum : ∑ k ∈ range N, ψ x ^ k • (if k = m then (1 : 𝕜) else 0) = 0 :=
      sum_eq_zero fun k hk ↦ by simp [ne_of_lt (lt_of_lt_of_le (mem_range.mp hk) hNm)]
    rw [hsum, sub_zero]

/-- If $\psi = o(1)$ and $f$ admits an all-orders Poincaré expansion along $\psi^k$ with
coefficients $c$, then $f(x) \to c_0$ along $l$. -/
theorem HasAllOrdersPoincareExpansion.tendsto_nhds_zero_coeff {α 𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {ψ : α → 𝕜} {f : α → E} {c : ℕ → E}
    (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c) : Tendsto f l (𝓝 (c 0)) := by
  have h1 : (fun x ↦ f x - c 0) =O[l] ψ := by simpa [hasPoincareExpansion_iff] using hf 1
  have ho : (fun x ↦ f x - c 0) =o[l] (fun _ ↦ (1 : 𝕜)) := h1.trans_isLittleO hψ
  rw [isLittleO_one_iff] at ho
  simpa [sub_add_cancel] using ho.add (tendsto_const_nhds (x := c 0))

/-- If $g$ admits an all-orders Poincaré expansion along $\psi^k$ with $d_0 = 0$, then
$g = O(\psi)$ along $l$. -/
theorem HasAllOrdersPoincareExpansion.isBigO_self_of_coeff_zero {α 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {ψ : α → 𝕜} {g : α → E}
    {d : ℕ → E} (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 = 0) :
    g =O[l] ψ := by
  simpa [hasPoincareExpansion_iff, hd0] using hg 1

/-- Index-shifting multiplication by $\psi$: $x \mapsto \psi(x) f(x)$ has expansion coefficients
$0 \mapsto 0$ and $k + 1 \mapsto c_k$. -/
theorem HasAllOrdersPoincareExpansion.mul_psi {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ ψ x * f x)
      (fun | 0 => 0 | k + 1 => c k) := by
  rintro (_ | m)
  · have hf0 : f =O[l] (fun _ ↦ (1 : 𝕜)) := by simpa [hasPoincareExpansion_zero] using hf 0
    exact hasPoincareExpansion_zero.mpr ((hψ.isBigO.mul hf0).congr_right fun _ ↦ by simp)
  · refine (((isBigO_refl ψ l).mul (hf m)).congr_right fun x ↦ (pow_succ' (ψ x) m).symm).congr_left
      fun x ↦ ?_
    rw [sum_range_succ', smul_zero, add_zero, mul_sub, mul_sum]
    exact congrArg (ψ x * f x - ·) (sum_congr rfl fun j _ ↦ by
      simp [smul_eq_mul, pow_succ', mul_assoc])

/-- Index-shifting division by $\psi$: if $\psi \ne 0$ eventually and $\psi \cdot f$ has expansion
coefficients $d$ with $d_0 = 0$, then $f$ has expansion coefficients $k \mapsto d_{k+1}$. -/
theorem HasAllOrdersPoincareExpansion.of_mul_psi {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f : α → 𝕜} {d : ℕ → 𝕜} (hne : ∀ᶠ x in l, ψ x ≠ 0)
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ ψ x * f x) d)
    (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f (fun k ↦ d (k + 1)) := by
  intro N; rw [hasPoincareExpansion_iff, isBigO_iff]
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hg (N + 1))
  refine ⟨C, ?_⟩
  filter_upwards [hne, hC] with x hx hbd
  have hsum : ψ x * f x - ∑ k ∈ range (N + 1), ψ x ^ k • d k =
      ψ x * (f x - ∑ j ∈ range N, ψ x ^ j • d (j + 1)) := by
    rw [sum_range_succ', hd0, smul_zero, add_zero, mul_sub, mul_sum]
    exact congrArg (ψ x * f x - ·) (sum_congr rfl fun j _ ↦ by
      simp [smul_eq_mul, pow_succ', mul_assoc])
  rw [hsum, pow_succ', norm_mul, norm_mul, ← mul_assoc, mul_comm C ‖ψ x‖, mul_assoc] at hbd
  exact le_of_mul_le_mul_left hbd (norm_pos_iff.mpr hx)

/-- Equivalence of all-orders Poincaré expansions of $f$ and $\psi \cdot f$ when $\psi = o(1)$ is
eventually nonzero. -/
theorem HasAllOrdersPoincareExpansion.mul_psi_iff {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜))) (hne : ∀ᶠ x in l, ψ x ≠ 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ ψ x * f x)
        (fun | 0 => 0 | k + 1 => c k) ↔
      HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c := by
  exact ⟨fun h ↦ h.of_mul_psi hne rfl, fun h ↦ h.mul_psi hψ⟩

/-- Finite-order Poincaré expansion of an integer power $x \mapsto f(x)^m$ along $\psi^k$. -/
theorem HasPoincareExpansion.pow_pow {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f : α → 𝕜} {c : ℕ → 𝕜} {N : ℕ} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasPoincareExpansion l (fun k x ↦ ψ x ^ k) f c N) (m : ℕ) :
    HasPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ f x ^ m)
      (fun k ↦ PowerSeries.coeff k (PowerSeries.mk c ^ m)) N := by
  induction m with
  | zero =>
    refine ((hasAllOrdersPoincareExpansion_const_pow l ψ (1 : 𝕜) N).congr_left
      (Eventually.of_forall fun x ↦ (pow_zero (f x)).symm)).congr_coeff fun k _ ↦ ?_
    rw [pow_zero, PowerSeries.coeff_one]
  | succ m ih =>
    refine ((ih.mul_pow hψ hf).congr_left
      (Eventually.of_forall fun x ↦ (pow_succ (f x) m).symm)).congr_coeff fun k _ ↦ ?_
    rw [pow_succ, PowerSeries.coeff_mul]
    exact sum_congr rfl fun ij _ ↦ by rw [PowerSeries.coeff_mk]

/-- All-orders Poincaré expansion of an integer power $x \mapsto f(x)^m$ along $\psi^k$. -/
theorem HasAllOrdersPoincareExpansion.pow_pow {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c) (m : ℕ) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ f x ^ m)
      (fun k ↦ PowerSeries.coeff k (PowerSeries.mk c ^ m)) := by
  exact fun N ↦ (hf N).pow_pow hψ m

end PullbackShiftAndPowers

/-! ### 2. Formal Power Series Composition (`PowerSeries.subst`) -/

section Composition

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {D : PowerSeries R}
    (hD : PowerSeries.constantCoeff D = 0) {k m : ℕ} (hkm : k < m) :
    PowerSeries.coeff k (D ^ m) = 0 := by
  induction m generalizing k with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = k := mem_antidiagonal.mp hij
    rcases eq_or_ne ij.2 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hD, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_subst_eq_sum_range_of_lt {R : Type*} [CommRing R] (P : PowerSeries R)
    {D : PowerSeries R} (hD : PowerSeries.constantCoeff D = 0) {k N : ℕ} (hkN : k < N) :
    PowerSeries.coeff k (P.subst D) =
      ∑ m ∈ range N, PowerSeries.coeff m P * PowerSeries.coeff k (D ^ m) := by
  rw [PowerSeries.coeff_subst_eq_sum_range P hD k]; simp only [smul_eq_mul]
  exact sum_subset (range_mono (Nat.succ_le_of_lt hkN)) fun m _ hm ↦ by
    rw [coeff_pow_eq_zero_of_lt hD (not_lt.mp (hm ∘ mem_range.mpr)), mul_zero]

/-- **Master Poincaré Composition Theorem**: composing an outer all-orders expansion $G$ at $0$
with formal series $P$ and a vanishing inner expansion $g$ ($d_0 = 0$) along $\psi^k$ yields an
all-orders expansion of $G \circ g$ with formal series `P.subst (PowerSeries.mk d)`. -/
theorem HasAllOrdersPoincareExpansion.subst_powerSeries {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ g : α → 𝕜} {d : ℕ → 𝕜} {G : 𝕜 → 𝕜} {P : PowerSeries 𝕜}
    (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hG : HasAllOrdersPoincareExpansion (𝓝 (0 : 𝕜)) (fun k y ↦ y ^ k) G
      (fun k ↦ PowerSeries.coeff k P))
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ G (g x))
      (fun k ↦ PowerSeries.coeff k (P.subst (PowerSeries.mk d))) := by
  let D : PowerSeries 𝕜 := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have hg_O : g =O[l] ψ := hg.isBigO_self_of_coeff_zero hd0
  have hg_lim : Tendsto g l (𝓝 0) := hd0 ▸ hg.tendsto_nhds_zero_coeff hψ
  intro N
  have houter : (fun x ↦ G (g x) - ∑ m ∈ range N, g x ^ m • PowerSeries.coeff m P) =O[l]
      (fun x ↦ ψ x ^ N) := ((hG N).comp_tendsto hg_lim).trans (hg_O.pow N)
  have hpoly : HasPoincareExpansion l (fun k x ↦ ψ x ^ k)
      (fun x ↦ ∑ m ∈ range N, PowerSeries.coeff m P • g x ^ m)
      (fun k ↦ PowerSeries.coeff k (P.subst D)) N := by
    refine (HasPoincareExpansion.sum (s := range N) fun m _ ↦
      ((hg N).pow_pow hψ m).const_smul (PowerSeries.coeff m P)).congr_coeff fun k hk ↦ ?_
    simp only [smul_eq_mul]; exact (coeff_subst_eq_sum_range_of_lt P hD0 hk).symm
  refine (houter.add hpoly).congr_left fun x ↦ ?_
  have hcomm : ∑ m ∈ range N, g x ^ m • PowerSeries.coeff m P =
      ∑ m ∈ range N, PowerSeries.coeff m P • g x ^ m :=
    sum_congr rfl fun m _ ↦ mul_comm (g x ^ m) (PowerSeries.coeff m P)
  rw [hcomm]; abel

/-- Sequence-indexed form of `HasAllOrdersPoincareExpansion.subst_powerSeries`. -/
theorem HasAllOrdersPoincareExpansion.comp_zero_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ g : α → 𝕜} {c d : ℕ → 𝕜} {G : 𝕜 → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hG : HasAllOrdersPoincareExpansion (𝓝 (0 : 𝕜)) (fun k y ↦ y ^ k) G c)
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ G (g x))
      (fun k ↦ PowerSeries.coeff k ((PowerSeries.mk c).subst (PowerSeries.mk d))) := by
  have hG' : HasAllOrdersPoincareExpansion (𝓝 (0 : 𝕜)) (fun k y ↦ y ^ k) G
      (fun k ↦ PowerSeries.coeff k (PowerSeries.mk c)) :=
    fun N ↦ (hG N).congr_coeff fun k _ ↦ (PowerSeries.coeff_mk k c).symm
  exact hG'.subst_powerSeries hψ hg hd0

end Composition

/-! ### 3. Reciprocals, Quotients, and Real Logarithms -/

section ReciprocalsQuotientsAndLog

private lemma range_succ_eq_insert_zero_Icc (m : ℕ) : range (m + 1) = insert 0 (Icc 1 m) := by
  ext k; simp only [mem_range, mem_insert, mem_Icc]; omega

/-- Over any normed field $\mathbb{K}$, $y \mapsto (1 + y)^{-1}$ admits an all-orders Poincaré
expansion along $y^k$ at $\mathcal{N}(0)$ with coefficients $c_k = (-1)^k$. -/
theorem hasAllOrdersPoincareExpansion_inv_one_add {𝕜 : Type*} [NormedField 𝕜] :
    HasAllOrdersPoincareExpansion (𝓝 (0 : 𝕜)) (fun k (y : 𝕜) ↦ y ^ k)
      (fun y ↦ (1 + y)⁻¹) (fun k ↦ (-1 : 𝕜) ^ k) := by
  have hneg : Tendsto (fun y : 𝕜 ↦ -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : 𝕜))).tendsto
  have hpull := hasAllOrdersPoincareExpansion_inv_one_sub.comp_tendsto hneg
  intro N
  have hscale : (fun y : 𝕜 ↦ (-y) ^ N) =O[𝓝 0] (fun y : 𝕜 ↦ y ^ N) :=
    isBigO_iff.mpr ⟨1, Eventually.of_forall fun y ↦ by simp⟩
  refine ((hpull N).trans hscale).congr_left fun y ↦ ?_
  simp only [Function.comp_apply, sub_neg_eq_add, smul_eq_mul, mul_one]
  refine congrArg ((1 + y)⁻¹ - ·) (sum_congr rfl fun k _ ↦ ?_)
  rw [neg_eq_neg_one_mul y, mul_pow, mul_comm]

/-- All-orders Poincaré expansion of $x \mapsto (1 + g(x))^{-1}$ along $\psi^k$ ($d_0 = 0$). -/
theorem HasAllOrdersPoincareExpansion.inv_one_add_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ g : α → 𝕜} {d : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ (1 + g x)⁻¹)
      (fun | 0 => 1 | n + 1 => ∑ k ∈ Icc 1 (n + 1),
        (-1 : 𝕜) ^ k * PowerSeries.coeff (n + 1) (PowerSeries.mk d ^ k)) := by
  let D : PowerSeries 𝕜 := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have hcomp := hasAllOrdersPoincareExpansion_inv_one_add.comp_zero_pow hψ hg hd0
  refine fun N ↦ (hcomp N).congr_coeff fun m _ ↦ ?_
  rw [PowerSeries.coeff_subst_eq_sum_range _ hD0 m]
  rcases m with _ | n
  · simp [PowerSeries.coeff_mk]
  · rw [range_succ_eq_insert_zero_Icc (n + 1), sum_insert (by simp)]
    simp [D, PowerSeries.coeff_mk, PowerSeries.coeff_one, smul_eq_mul]

/-- All-orders Poincaré expansion of $x \mapsto f(x)^{-1}$ along $\psi^k$ when $c_0 \ne 0$, with
coefficients given by `(PowerSeries.mk c)⁻¹`. -/
theorem HasAllOrdersPoincareExpansion.inv_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ f : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c) (hc0 : c 0 ≠ 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ (f x)⁻¹)
      (fun k ↦ PowerSeries.coeff k (PowerSeries.mk c)⁻¹) := by
  let g : α → 𝕜 := fun x ↦ (c 0)⁻¹ * (f x - c 0)
  let d : ℕ → 𝕜 := fun k ↦ (c 0)⁻¹ * (c k - if k = 0 then c 0 else 0)
  have hd0 : d 0 = 0 := by simp [d]
  have hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d :=
    (hf.sub (hasAllOrdersPoincareExpansion_const_pow l ψ (c 0))).const_smul (c 0)⁻¹
  let P : PowerSeries 𝕜 := PowerSeries.mk fun k ↦ (-1 : 𝕜) ^ k
  let C : PowerSeries 𝕜 := PowerSeries.mk c
  let D : PowerSeries 𝕜 := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have h1D : 1 + D = PowerSeries.C (c 0)⁻¹ * C := by
    ext (_ | _) <;> simp [D, C, d, PowerSeries.coeff_one, inv_mul_cancel₀ hc0]
  have hPD : (PowerSeries.C (c 0)⁻¹ * P.subst D) * C = 1 := by
    have hsub := congrArg
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hD0))
      (PowerSeries.mk_neg_one_pow_mul_one_add_eq_one 𝕜)
    rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at hsub
    calc (PowerSeries.C (c 0)⁻¹ * P.subst D) * C = P.subst D * (PowerSeries.C (c 0)⁻¹ * C) := by
          ring
      _ = P.subst D * (1 + D) := by rw [h1D]
      _ = 1 := hsub
  have hinv_eq : PowerSeries.C (c 0)⁻¹ * P.subst D = C⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simpa [C] using hc0)).mpr hPD
  have hcomp := (hasAllOrdersPoincareExpansion_inv_one_add.comp_zero_pow hψ hg hd0).const_smul
    (c 0)⁻¹
  have hfeq : (fun x ↦ (c 0)⁻¹ • (1 + g x)⁻¹) =ᶠ[l] (fun x ↦ (f x)⁻¹) :=
    Eventually.of_forall fun x ↦ by
      dsimp only
      have hx : c 0 * (1 + g x) = f x := by
        dsimp only [g]; rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul,
          add_sub_cancel]
      rw [← hx, mul_inv, smul_eq_mul]
  exact fun N ↦ ((hcomp.congr_left hfeq) N).congr_coeff fun k _ ↦ by
    rw [← hinv_eq, smul_eq_mul, PowerSeries.coeff_C_mul]

/-- All-orders Poincaré expansion of $x \mapsto f(x) / g(x)$ along $\psi^k$ when $d_0 \ne 0$. -/
theorem HasAllOrdersPoincareExpansion.div_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ f g : α → 𝕜} {c d : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c)
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 ≠ 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ f x / g x)
      (fun k ↦ PowerSeries.coeff k (PowerSeries.mk c * (PowerSeries.mk d)⁻¹)) := by
  have hmul := hf.mul_pow hψ (hg.inv_pow hψ hd0)
  refine fun N ↦ ((hmul N).congr_left
    (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (g x)).symm)).congr_coeff fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul]; exact sum_congr rfl fun ij _ ↦ by rw [PowerSeries.coeff_mk]

/-- Taylor–Poincaré all-orders expansion of $y \mapsto \log(1 + y)$ at $0$ on $\mathbb{R}$. -/
theorem hasAllOrdersPoincareExpansion_log_one_add :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℝ)) (fun k (y : ℝ) ↦ y ^ k) (fun y ↦ Real.log (1 + y))
      (fun | 0 => 0 | k + 1 => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) := by
  intro N; rw [hasPoincareExpansion_iff, isBigO_iff]; refine ⟨2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  have hy_abs : |y| ≤ 1 / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
  have hneg_lt : |-y| < 1 := by rw [abs_neg]; linarith
  have h1y : 1 / 2 ≤ 1 - |y| := by linarith
  rcases N with _ | m
  · have hbd0 := Real.abs_log_sub_add_sum_range_le hneg_lt 0
    simp only [range_zero, sum_empty, zero_add, sub_neg_eq_add, abs_neg, pow_one] at hbd0
    simp only [range_zero, sum_empty, sub_zero, pow_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact hbd0.trans ((div_le_div₀ (by positivity) hy_abs (by positivity) h1y).trans (by norm_num))
  · have hbdm := Real.abs_log_sub_add_sum_range_le hneg_lt m
    simp only [sub_neg_eq_add, abs_neg] at hbdm
    have hsum : Real.log (1 + y) - ∑ k ∈ range (m + 1), y ^ k •
          (match k with | 0 => (0 : ℝ) | k + 1 => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) =
        (∑ i ∈ range m, (-y) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 + y) := by
      rw [sum_range_succ', smul_zero, add_zero, sub_eq_neg_add, ← sum_neg_distrib]
      refine congrArg (· + Real.log (1 + y)) (sum_congr rfl fun i _ ↦ ?_)
      dsimp only; rw [smul_eq_mul, neg_eq_neg_one_mul y, mul_pow, pow_succ (-1 : ℝ) i,
        Nat.cast_succ]; ring
    rw [hsum, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact hbdm.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1y).trans_eq
      (by ring))

/-- Explicit finite-sum Poincaré expansion of $x \mapsto \log(1 + g(x))$ on $\mathbb{R}$ along
$\psi^k$ when $d_0 = 0$. -/
theorem HasAllOrdersPoincareExpansion.log_one_add_pow {α : Type*} {l : Filter α}
    {ψ g : α → ℝ} {d : ℕ → ℝ} (hψ : ψ =o[l] (fun _ ↦ (1 : ℝ)))
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ Real.log (1 + g x))
      (fun | 0 => 0 | n + 1 => ∑ k ∈ Icc 1 (n + 1),
        ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) * PowerSeries.coeff (n + 1) (PowerSeries.mk d ^ k)) := by
  let D : PowerSeries ℝ := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have hcomp := HasAllOrdersPoincareExpansion.comp_zero_pow (G := fun y ↦ Real.log (1 + y)) hψ
    hasAllOrdersPoincareExpansion_log_one_add hg hd0
  refine fun N ↦ (hcomp N).congr_coeff fun m _ ↦ ?_
  rw [PowerSeries.coeff_subst_eq_sum_range _ hD0 m]
  rcases m with _ | n
  · simp [PowerSeries.coeff_mk]
  · rw [range_succ_eq_insert_zero_Icc (n + 1), sum_insert (by simp)]
    simp only [D, PowerSeries.coeff_mk, smul_eq_mul]; rw [zero_mul, zero_add]
    refine sum_congr rfl fun k hk ↦ ?_
    rcases k with _ | j; · simp at hk
    rfl

end ReciprocalsQuotientsAndLog

/-! ### 4. Asymptotic Compositional Reversion (`PowerSeries.substInv`) -/

section Reversion

/-- If $u$ admits an all-orders Poincaré expansion along $\psi^k$ ($\psi = o(1)$) with $c_0 = 0$
and $c_1 \ne 0$, then $u = \Theta(\psi)$ along $l$. -/
theorem HasAllOrdersPoincareExpansion.isTheta_of_coeff_zero_ne_zero {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ u : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hu : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) u c)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) : u =Θ[l] ψ := by
  refine ⟨hu.isBigO_self_of_coeff_zero hc0, ?_⟩
  have herr : (fun x ↦ u x - c 1 * ψ x) =o[l] ψ := by
    refine ((hu 2).isLittleO_sub_sum
      (isAsymptoticScale_pow ((isLittleO_one_iff 𝕜).mp hψ))).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ pow_one (ψ x))
    simp [sum_range_succ, hc0, smul_eq_mul, mul_comm]
  rw [isBigO_iff]
  have hc1_pos : 0 < ‖c 1‖ := norm_pos_iff.mpr hc1
  refine ⟨2 / ‖c 1‖, ?_⟩
  filter_upwards [herr.bound (half_pos hc1_pos)] with x hx
  have htri : ‖c 1‖ * ‖ψ x‖ - ‖u x‖ ≤ ‖u x - c 1 * ψ x‖ := by
    rw [← norm_mul, norm_sub_rev]; exact norm_sub_norm_le (c 1 * ψ x) (u x)
  have hle : (‖c 1‖ / 2) * ‖ψ x‖ ≤ ‖u x‖ := by linarith
  calc ‖ψ x‖ = (2 / ‖c 1‖) * ((‖c 1‖ / 2) * ‖ψ x‖) := by field_simp [hc1_pos.ne']
    _ ≤ (2 / ‖c 1‖) * ‖u x‖ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- **De Bruijn's Asymptotic Reversion Theorem** (`PowerSeries.substInvOfIsUnit` form): if
$\psi = o(1)$ and $u$ admits an all-orders Poincaré expansion along $\psi^k$ with $c_0 = 0$ and
$c_1 \ne 0$, then $\psi$ admits an all-orders expansion along $u^p$ with coefficients given by
`(PowerSeries.mk c).substInvOfIsUnit`. -/
theorem HasAllOrdersPoincareExpansion.substInvOfIsUnit_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ u : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hu : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) u c)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) :
    HasAllOrdersPoincareExpansion l (fun p x ↦ u x ^ p) ψ
      (fun p ↦ PowerSeries.coeff p
        ((PowerSeries.mk c).substInvOfIsUnit (by simpa using hc1.isUnit))) := by
  let C : PowerSeries 𝕜 := PowerSeries.mk c
  have hC0 : PowerSeries.constantCoeff C = 0 := by simp [C, hc0]
  have hC1 : IsUnit (PowerSeries.coeff 1 C) := by simpa [C] using hc1.isUnit
  let D : PowerSeries 𝕜 := C.substInvOfIsUnit hC1
  have hDC : D.subst C = PowerSeries.X := C.subst_substInvOfIsUnit_left hC0 hC1
  have hψ_le_u : ψ =O[l] u := (hu.isTheta_of_coeff_zero_ne_zero hψ hc0 hc1).2
  rintro (_ | _ | m)
  · simpa [hasPoincareExpansion_zero] using hψ.isBigO
  · have hD0 : PowerSeries.coeff 0 D = 0 := by simp [D, PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [hasPoincareExpansion_iff, hD0] using hψ_le_u
  · let M := m + 2
    have hpoly : HasPoincareExpansion l (fun k x ↦ ψ x ^ k)
        (fun x ↦ ∑ p ∈ range M, PowerSeries.coeff p D • u x ^ p)
        (fun k ↦ if k = 1 then (1 : 𝕜) else 0) M := by
      refine (HasPoincareExpansion.sum (s := range M) fun p _ ↦
        ((hu M).pow_pow hψ p).const_smul (PowerSeries.coeff p D)).congr_coeff fun k hk ↦ ?_
      simp only [smul_eq_mul]
      rw [← coeff_subst_eq_sum_range_of_lt D hC0 hk, hDC, PowerSeries.coeff_X]
    have hdiff : (fun x ↦ (∑ p ∈ range M, PowerSeries.coeff p D • u x ^ p) - ψ x) =O[l]
        (fun x ↦ ψ x ^ M) :=
      IsBigO.congr_left hpoly fun x ↦ by simp [smul_eq_mul, mem_range.mpr (by omega : 1 < M)]
    refine (hdiff.neg_left.trans (hψ_le_u.pow M)).congr_left fun x ↦ ?_
    have hcomm : ∑ p ∈ range M, u x ^ p • PowerSeries.coeff p D =
        ∑ p ∈ range M, PowerSeries.coeff p D • u x ^ p :=
      sum_congr rfl fun p _ ↦ mul_comm (u x ^ p) (PowerSeries.coeff p D)
    rw [hcomm]; abel

/-- **De Bruijn's Asymptotic Reversion Theorem** (`PowerSeries.substInv` form). -/
theorem HasAllOrdersPoincareExpansion.substInv_pow {α 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter α} {ψ u : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hu : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) u c) (hc0 : c 0 = 0)
    [Invertible (PowerSeries.coeff 1 (PowerSeries.mk c))] :
    HasAllOrdersPoincareExpansion l (fun p x ↦ u x ^ p) ψ
      (fun p ↦ PowerSeries.coeff p (PowerSeries.mk c).substInv) := by
  have hc1 : c 1 ≠ 0 := by
    simpa [PowerSeries.coeff_mk] using
      (isUnit_of_invertible (PowerSeries.coeff 1 (PowerSeries.mk c))).ne_zero
  have heq : (PowerSeries.mk c).substInvOfIsUnit (by simpa using hc1.isUnit) =
      (PowerSeries.mk c).substInv := by
    rw [PowerSeries.substInvOfIsUnit_eq_substInv]; exact congrArg _ (Subsingleton.elim _ _)
  exact fun N ↦ (hu.substInvOfIsUnit_pow hψ hc0 hc1 N).congr_coeff fun p _ ↦ by rw [heq]

private lemma coeff_two_pow_two_of_zero {R : Type*} [CommSemiring R] {C : PowerSeries R}
    (hC0 : PowerSeries.constantCoeff C = 0) :
    PowerSeries.coeff 2 (C ^ 2) = PowerSeries.coeff 1 C ^ 2 := by
  have h0 : PowerSeries.coeff 0 C = 0 := by simpa using hC0
  rw [sq, PowerSeries.coeff_mul, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [h0, sq]

private lemma coeff_three_pow_two_of_zero {R : Type*} [CommRing R] {C : PowerSeries R}
    (hC0 : PowerSeries.constantCoeff C = 0) :
    PowerSeries.coeff 3 (C ^ 2) = 2 * PowerSeries.coeff 1 C * PowerSeries.coeff 2 C := by
  have h0 : PowerSeries.coeff 0 C = 0 := by simpa using hC0
  rw [sq, PowerSeries.coeff_mul, show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp [h0]; ring

private lemma coeff_three_pow_three_of_zero {R : Type*} [CommRing R] {C : PowerSeries R}
    (hC0 : PowerSeries.constantCoeff C = 0) :
    PowerSeries.coeff 3 (C ^ 3) = PowerSeries.coeff 1 C ^ 3 := by
  have h0 : PowerSeries.coeff 0 C = 0 := by simpa using hC0
  rw [pow_succ, PowerSeries.coeff_mul,
    show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp [h0, coeff_pow_eq_zero_of_lt hC0 (by omega : 0 < 2),
    coeff_pow_eq_zero_of_lt hC0 (by omega : 1 < 2), coeff_two_pow_two_of_zero hC0]; ring

private lemma coeff_substInv_low {𝕜 : Type*} [Field 𝕜] {c : ℕ → 𝕜} (hc0 : c 0 = 0)
    (hc1 : c 1 ≠ 0) :
    let D := (PowerSeries.mk c).substInvOfIsUnit (by simpa using hc1.isUnit)
    PowerSeries.coeff 0 D = 0 ∧ PowerSeries.coeff 1 D = (c 1)⁻¹ ∧
      PowerSeries.coeff 2 D = -c 2 / c 1 ^ 3 ∧
      PowerSeries.coeff 3 D = (2 * c 2 ^ 2 - c 1 * c 3) / c 1 ^ 5 := by
  intro D
  let C : PowerSeries 𝕜 := PowerSeries.mk c
  have hC_coeff : ∀ n, PowerSeries.coeff n C = c n := fun n ↦ PowerSeries.coeff_mk n c
  have hC0 : PowerSeries.constantCoeff C = 0 := by simp [C, hc0]
  have hC1 : IsUnit (PowerSeries.coeff 1 C) := by simpa [C] using hc1.isUnit
  have hDC : D.subst C = PowerSeries.X := C.subst_substInvOfIsUnit_left hC0 hC1
  have hD0 : PowerSeries.coeff 0 D = 0 := by simp [D, PowerSeries.coeff_zero_eq_constantCoeff]
  have hD1 : PowerSeries.coeff 1 D = (c 1)⁻¹ := by simp [D]
  have hc2_eq : PowerSeries.coeff 2 (D.subst C) = 0 := by rw [hDC, PowerSeries.coeff_X]; simp
  rw [PowerSeries.coeff_subst_eq_sum_range D hC0 2, sum_range_succ, sum_range_succ, sum_range_one,
    pow_zero, pow_one, PowerSeries.coeff_one] at hc2_eq
  simp only [smul_eq_mul, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_add,
    coeff_two_pow_two_of_zero hC0, hC_coeff, hD1] at hc2_eq
  have hD2 : PowerSeries.coeff 2 D = -c 2 / c 1 ^ 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hc1)
    calc PowerSeries.coeff 2 D * c 1 ^ 3 = (PowerSeries.coeff 2 D * c 1 ^ 2) * c 1 := by ring
      _ = -((c 1)⁻¹ * c 2) * c 1 := by rw [eq_neg_of_add_eq_zero_right hc2_eq]
      _ = (-c 2 / c 1 ^ 3) * c 1 ^ 3 := by field_simp [hc1]
  have hc3_eq : PowerSeries.coeff 3 (D.subst C) = 0 := by rw [hDC, PowerSeries.coeff_X]; simp
  rw [PowerSeries.coeff_subst_eq_sum_range D hC0 3, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one, pow_zero, pow_one, PowerSeries.coeff_one] at hc3_eq
  simp only [smul_eq_mul, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_add,
    coeff_three_pow_two_of_zero hC0, coeff_three_pow_three_of_zero hC0, hC_coeff, hD1, hD2]
      at hc3_eq
  have hD3 : PowerSeries.coeff 3 D = (2 * c 2 ^ 2 - c 1 * c 3) / c 1 ^ 5 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 hc1)
    calc PowerSeries.coeff 3 D * c 1 ^ 5 = (PowerSeries.coeff 3 D * c 1 ^ 3) * c 1 ^ 2 := by ring
      _ = -((c 1)⁻¹ * c 3 + -c 2 / c 1 ^ 3 * (2 * c 1 * c 2)) * c 1 ^ 2 := by
        rw [eq_neg_of_add_eq_zero_right hc3_eq]
      _ = ((2 * c 2 ^ 2 - c 1 * c 3) / c 1 ^ 5) * c 1 ^ 5 := by field_simp [hc1]; ring
  exact ⟨hD0, hD1, hD2, hD3⟩

/-- Explicit order-$4$ asymptotic reversion formula:
$\psi = c_1^{-1} u - \frac{c_2}{c_1^3} u^2 + \frac{2 c_2^2 - c_1 c_3}{c_1^5} u^3 + O(u^4)$. -/
theorem HasAllOrdersPoincareExpansion.hasPoincareExpansion_substInv_four {α 𝕜 : Type*}
    [NormedField 𝕜] {l : Filter α} {ψ u : α → 𝕜} {c : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hu : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) u c)
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) :
    HasPoincareExpansion l (fun p x ↦ u x ^ p) ψ
      (fun
        | 0 => 0
        | 1 => (c 1)⁻¹
        | 2 => -c 2 / c 1 ^ 3
        | 3 => (2 * c 2 ^ 2 - c 1 * c 3) / c 1 ^ 5
        | _ => 0) 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := coeff_substInv_low hc0 hc1
  refine (hu.substInvOfIsUnit_pow hψ hc0 hc1 4).congr_coeff fun p hp ↦ ?_
  interval_cases p <;> assumption

end Reversion

/-! ### 5. Concrete Examples and Sharpness of Nonvanishing Linear Term -/

section ExamplesAndSharpness

/-- Concrete logarithmic composition example: as $t \to 0$ in $\mathbb{R}$,
$\log(1 + t + t^2) = t + \frac{1}{2} t^2 - \frac{2}{3} t^3 + O(t^4)$. -/
theorem hasPoincareExpansion_log_one_add_add_sq_four :
    HasPoincareExpansion (𝓝 (0 : ℝ)) (fun k t ↦ t ^ k) (fun t ↦ Real.log (1 + (t + t ^ 2)))
      (fun | 0 => 0 | 1 => 1 | 2 => 1 / 2 | 3 => -(2 / 3) | _ => 0) 4 := by
  have ht : (id : ℝ → ℝ) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by rw [isLittleO_one_iff]; exact tendsto_id
  let d : ℕ → ℝ := fun k ↦ (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0)
  have hg : HasAllOrdersPoincareExpansion (𝓝 (0 : ℝ)) (fun k t ↦ t ^ k) (fun t ↦ t + t ^ 2) d :=
    ((hasAllOrdersPoincareExpansion_pow_self ht 1).add
      (hasAllOrdersPoincareExpansion_pow_self ht 2)).congr_left (Eventually.of_forall fun t ↦ by
        simp)
  have hd0 : d 0 = 0 := by simp [d]
  let D : PowerSeries ℝ := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have h1D : PowerSeries.coeff 1 D = 1 := by simp [D, d]
  have h2D : PowerSeries.coeff 2 D = 1 := by simp [D, d]
  have h3D : PowerSeries.coeff 3 D = 0 := by simp [D, d]
  refine (hg.log_one_add_pow ht hd0 4).congr_coeff fun k hk ↦ ?_
  interval_cases k
  · rfl
  · dsimp only; rw [show Icc 1 1 = {1} by decide, sum_singleton]; simp [D, h1D]
  · dsimp only
    rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide), pow_one,
      coeff_two_pow_two_of_zero hD0]
    norm_num [D, h1D, h2D]
  · dsimp only
    rw [show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide), pow_one,
      coeff_three_pow_two_of_zero hD0, coeff_three_pow_three_of_zero hD0]
    norm_num [D, h1D, h2D, h3D]

/-- Concrete asymptotic reversion example (Catalan initial terms): for $u(t) = t + t^2$ as
$t \to 0$ in $\mathbb{R}$, $t = u(t) - u(t)^2 + 2 u(t)^3 + O(u(t)^4)$. -/
theorem hasPoincareExpansion_revert_add_sq_four :
    HasPoincareExpansion (𝓝 (0 : ℝ)) (fun p t ↦ (t + t ^ 2) ^ p) id
      (fun | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 2 | _ => 0) 4 := by
  have ht : (id : ℝ → ℝ) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by rw [isLittleO_one_iff]; exact tendsto_id
  let c : ℕ → ℝ := fun k ↦ (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0)
  have hu : HasAllOrdersPoincareExpansion (𝓝 (0 : ℝ)) (fun k t ↦ t ^ k) (fun t ↦ t + t ^ 2) c :=
    ((hasAllOrdersPoincareExpansion_pow_self ht 1).add
      (hasAllOrdersPoincareExpansion_pow_self ht 2)).congr_left (Eventually.of_forall fun t ↦ by
        simp)
  refine (hu.hasPoincareExpansion_substInv_four ht (by simp [c]) (by simp [c])).congr_coeff
    fun p hp ↦ ?_
  interval_cases p <;> simp [c]

/-- Sharpness of $c_1 \ne 0$ in `HasAllOrdersPoincareExpansion.substInvOfIsUnit_pow`: $u(t) = t^2$
($c_0 = c_1 = 0$, $c_2 = 1$) admits no all-orders Poincaré reversion expressing $t$ in powers of
$u(t)$ at $0$. -/
theorem not_exists_hasAllOrdersPoincareExpansion_revert_sq :
    ¬ ∃ b : ℕ → ℝ, HasAllOrdersPoincareExpansion (𝓝 (0 : ℝ)) (fun p t ↦ (t ^ 2) ^ p) id b := by
  rintro ⟨b, hb⟩
  have hsq : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by omega : 0 < 2)).congr_right fun t ↦ pow_zero t
  have hb0 : b 0 = 0 := tendsto_nhds_unique (hb.tendsto_nhds_zero_coeff hsq) tendsto_id
  have hlittle : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] (id : ℝ → ℝ) :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by omega : 1 < 2)).congr_right fun t ↦ pow_one t
  have hid_o : (id : ℝ → ℝ) =o[𝓝 0] (id : ℝ → ℝ) :=
    (hb.isBigO_self_of_coeff_zero hb0).trans_isLittleO hlittle
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hid_o.bound (by norm_num : (0 : ℝ) < 1 / 2))
  have ht₀_pos : 0 < δ / 2 := half_pos hδ_pos
  have hcontra := @hδ (δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; linarith)
  rw [id_eq, Real.norm_eq_abs, abs_of_pos ht₀_pos] at hcontra
  linarith

end ExamplesAndSharpness

end Asymptotics
