module

public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Scales, Poincaré Expansions, and Van der Corput Neutrix Calculus

This module develops vector-valued Poincaré asymptotic expansions along general scalar asymptotic
scales (`Asymptotics.IsAsymptoticScale`, imported from
`TauCeti.Analysis.Asymptotics.AsymptoticExpansion`), their algebraic and operator calculus,
uniqueness of asymptotic coefficients, Cauchy multiplication of scalar expansions along power
scales, van der Corput's algebraic neutrix calculus, and totally ordered infinite asymptotic scales
with Hadamard finite-part uniqueness and the concrete power-logarithm scale at infinity.

## Main declarations

- `Asymptotics.HasPoincareExpansion`, `Asymptotics.HasAllOrdersPoincareExpansion`: vector-valued
  finite-order and all-orders Poincaré expansions along an arbitrary filter $l$ and scalar gauge
  scale $\varphi_{k+1} = o(\varphi_k)$.
- `Asymptotics.isAsymptoticScale_pow_nhds_zero`, `Asymptotics.isAsymptoticScale_rpow_nhdsGT_zero`,
  `Asymptotics.isAsymptoticScale_inv_pow_atTop`, `Asymptotics.isAsymptoticScale_rpow_neg_atTop`:
  canonical asymptotic scales at $0$, $0^+$, and $+\infty$.
- `Asymptotics.HasPoincareExpansion.tendsto_inv_smul_sub_sum`,
  `Asymptotics.HasPoincareExpansion.coeff_unique`,
  `Asymptotics.HasAllOrdersPoincareExpansion.coeff_unique`,
  `Asymptotics.HasPoincareExpansion.mul_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.mul_pow`: iterative limit extraction, uniqueness of
  Poincaré coefficients, and Cauchy multiplication along power scales $\psi^k$ with $\psi = o(1)$.
- `Asymptotics.IsNeutrix`, `Asymptotics.HasNeutrixLimit`, `Asymptotics.zeroTendstoSubmodule`:
  van der Corput neutrices, uniqueness and linearity of neutrix limits, and the zero-limit
  submodule along a filter.
- `Asymptotics.IsInfiniteAsymptoticScale`, `Asymptotics.finitePartComb`,
  `Asymptotics.HasFinitePartDecomp`, `Asymptotics.asymptoticNeutrix`,
  `Asymptotics.HadamardExponent`, `Asymptotics.hadamardScale`: totally ordered infinite asymptotic
  scales, uniqueness of Hadamard finite-part decompositions, the associated asymptotic neutrix, and
  the lexicographic power-logarithm scale $x^\alpha (\log x)^\beta$ on $\mathbb{R}$ at `atTop`.
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Asymptotic Scales and Vector-Valued Poincaré Expansions -/

section ScalesAndDefs

/-- Eventual termwise congruence preserves `IsAsymptoticScale`. -/
theorem IsAsymptoticScale.congr {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {φ₁ φ₂ : ℕ → α → 𝕜} (hφ : IsAsymptoticScale l φ₁) (heq : ∀ k, φ₁ k =ᶠ[l] φ₂ k) :
    IsAsymptoticScale l φ₂ := hφ.congr' heq

/-- Nonnegative integer powers $\varphi_k(x) = x^k$ form an asymptotic scale along $\mathcal{N}(0)$.
-/
theorem isAsymptoticScale_pow_nhds_zero {𝕜 : Type*} [NormedField 𝕜] :
    IsAsymptoticScale (𝓝 (0 : 𝕜)) (fun k (x : 𝕜) ↦ x ^ k) :=
  IsAsymptoticScale.of_isLittleO fun k ↦ isLittleO_pow_pow (Nat.lt_succ_self k)

/-- Real powers $\varphi_k(x) = x^k$ form an asymptotic scale along $\mathcal{N}_{>0}(0)$ in
$\mathbb{R}$. -/
theorem isAsymptoticScale_rpow_nhdsGT_zero :
    IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ (k : ℝ)) :=
  IsAsymptoticScale.of_isLittleO fun k ↦
    ((isLittleO_pow_pow (Nat.lt_succ_self k)).mono nhdsWithin_le_nhds).congr
      (fun x ↦ (Real.rpow_natCast x (k + 1)).symm) (fun x ↦ (Real.rpow_natCast x k).symm)

/-- Reciprocal integer powers $\varphi_k(x) = (x^k)^{-1}$ form an asymptotic scale along `atTop`. -/
theorem isAsymptoticScale_inv_pow_atTop :
    IsAsymptoticScale (atTop : Filter ℝ) (fun k (x : ℝ) ↦ (x ^ k)⁻¹) :=
  IsAsymptoticScale.of_isLittleO fun k ↦
    isLittleO_of_tendsto'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx h0 ↦
        absurd (inv_eq_zero.mp h0) (pow_ne_zero k hx.ne'))
      (tendsto_inv_atTop_zero.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only
        rw [inv_div_inv, pow_succ]
        exact (div_mul_cancel_left₀ (pow_ne_zero k hx.ne') x).symm)

/-- Shifted negative real powers $\varphi_k(x) = x^{-(\alpha + k)}$ form an asymptotic scale along
`atTop` on $\mathbb{R}$ for every $\alpha \in \mathbb{R}$. -/
theorem isAsymptoticScale_rpow_neg_atTop (α : ℝ) :
    IsAsymptoticScale (atTop : Filter ℝ) (fun k (x : ℝ) ↦ x ^ (-(α + (k : ℝ)))) :=
  IsAsymptoticScale.of_isLittleO fun k ↦
    isLittleO_of_tendsto'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx h0 ↦ absurd h0 (Real.rpow_pos_of_pos hx _).ne')
      (tendsto_inv_atTop_zero.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only
        rw [← Real.rpow_sub hx, Nat.cast_add, Nat.cast_one]
        have hexp : -(α + ((k : ℝ) + 1)) - -(α + (k : ℝ)) = -1 := by ring
        rw [hexp, Real.rpow_neg_one])

/-- Non-vacuity witness for `IsAsymptoticScale` along `atTop` on $\mathbb{R}$. -/
theorem exists_isAsymptoticScale_atTop : ∃ φ : ℕ → ℝ → ℝ, IsAsymptoticScale atTop φ :=
  ⟨fun k x ↦ (x ^ k)⁻¹, isAsymptoticScale_inv_pow_atTop⟩

/-- The constant sequence $\varphi_k(x) = 1$ is not an asymptotic scale along `atTop` on
$\mathbb{R}$. -/
theorem not_isAsymptoticScale_const_one_atTop :
    ¬ IsAsymptoticScale (atTop : Filter ℝ) (fun _ _ ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero (isLittleO_const_const_iff.mp (h.isLittleO 0))

/-- Non-tautology witness for `IsAsymptoticScale` along `atTop` on $\mathbb{R}$. -/
theorem exists_not_isAsymptoticScale_atTop : ∃ φ : ℕ → ℝ → ℝ, ¬ IsAsymptoticScale atTop φ :=
  ⟨fun _ _ ↦ 1, not_isAsymptoticScale_const_one_atTop⟩

/-- Vector-valued Poincaré asymptotic expansion $f(x) - \sum_{k < N} \varphi_k(x) \cdot c_k =
O(\varphi_N(x))$ of order $N$ along a filter $l$. -/
def HasPoincareExpansion {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (l : Filter α) (φ : ℕ → α → 𝕜) (f : α → E) (c : ℕ → E) (N : ℕ) : Prop :=
  (fun x ↦ f x - ∑ k ∈ range N, φ k x • c k) =O[l] (φ N)

/-- Characterization of `HasPoincareExpansion l φ f c N` by the big-$O$ remainder bound
$f - \sum_{k < N} \varphi_k \cdot c_k = O(\varphi_N)$ along $l$. -/
@[simp, grind =]
lemma hasPoincareExpansion_iff {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {l : Filter α} {φ : ℕ → α → 𝕜} {f : α → E} {c : ℕ → E} {N : ℕ} :
    HasPoincareExpansion l φ f c N ↔ (fun x ↦ f x - ∑ k ∈ range N, φ k x • c k) =O[l] (φ N) :=
  Iff.rfl

/-- Order-$0$ Poincaré expansion reduces to the big-$O$ bound $f = O(\varphi_0)$. -/
lemma hasPoincareExpansion_zero {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {l : Filter α} {φ : ℕ → α → 𝕜} {f : α → E} {c : ℕ → E} :
    HasPoincareExpansion l φ f c 0 ↔ f =O[l] (φ 0) := by simp [HasPoincareExpansion]

/-- All-orders vector-valued Poincaré asymptotic expansion along $(l, \varphi)$. -/
def HasAllOrdersPoincareExpansion {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (l : Filter α) (φ : ℕ → α → 𝕜) (f : α → E) (c : ℕ → E) : Prop :=
  ∀ N : ℕ, HasPoincareExpansion l φ f c N

/-- Characterization of `HasAllOrdersPoincareExpansion l φ f c` as `HasPoincareExpansion` at every
order $N \in \mathbb{N}$. -/
@[simp, grind =]
lemma hasAllOrdersPoincareExpansion_iff {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {l : Filter α} {φ : ℕ → α → 𝕜} {f : α → E} {c : ℕ → E} :
    HasAllOrdersPoincareExpansion l φ f c ↔ ∀ N : ℕ, HasPoincareExpansion l φ f c N := Iff.rfl

end ScalesAndDefs

/-! ### Poincaré Calculus, Coefficient Extraction, Uniqueness, and Cauchy Multiplication -/

section PoincareCalculus

variable {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {l : Filter α} {φ : ℕ → α → 𝕜}

/-- The zero function admits a Poincaré expansion of every order $N$ with zero coefficients. -/
theorem HasPoincareExpansion.zero (l : Filter α) (φ : ℕ → α → 𝕜) (N : ℕ) :
    HasPoincareExpansion l φ (0 : α → E) (0 : ℕ → E) N := by
  simpa [HasPoincareExpansion] using isBigO_zero (φ N) l

/-- Pointwise addition of Poincaré expansions of order $N$. -/
theorem HasPoincareExpansion.add {f₁ f₂ : α → E} {c₁ c₂ : ℕ → E} {N : ℕ}
    (h₁ : HasPoincareExpansion l φ f₁ c₁ N) (h₂ : HasPoincareExpansion l φ f₂ c₂ N) :
    HasPoincareExpansion l φ (f₁ + f₂) (c₁ + c₂) N :=
  (IsBigO.add h₁ h₂).congr_left fun x ↦ by simp only [Pi.add_apply, smul_add, sum_add_distrib]; abel

/-- Pointwise negation of a Poincaré expansion of order $N$. -/
theorem HasPoincareExpansion.neg {f : α → E} {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion l φ f c N) : HasPoincareExpansion l φ (-f) (-c) N :=
  h.neg_left.congr_left fun x ↦ by simp only [Pi.neg_apply, smul_neg, sum_neg_distrib]; abel

/-- Pointwise subtraction of Poincaré expansions of order $N$. -/
theorem HasPoincareExpansion.sub {f₁ f₂ : α → E} {c₁ c₂ : ℕ → E} {N : ℕ}
    (h₁ : HasPoincareExpansion l φ f₁ c₁ N) (h₂ : HasPoincareExpansion l φ f₂ c₂ N) :
    HasPoincareExpansion l φ (f₁ - f₂) (c₁ - c₂) N := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication of a Poincaré expansion of order $N$. -/
theorem HasPoincareExpansion.const_smul {f : α → E} {c : ℕ → E} {N : ℕ} (a : 𝕜)
    (h : HasPoincareExpansion l φ f c N) :
    HasPoincareExpansion l φ (fun x ↦ a • f x) (fun k ↦ a • c k) N :=
  (h.const_smul_left a).congr_left fun x ↦ by
    simp only [Pi.smul_apply, smul_sub, smul_sum]
    exact congrArg (a • f x - ·) (sum_congr rfl fun k _ ↦ smul_comm a (φ k x) (c k))

/-- Eventual left congruence preserves Poincaré expansions of order $N$. -/
theorem HasPoincareExpansion.congr_left {f₁ f₂ : α → E} {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion l φ f₁ c N) (hf : f₁ =ᶠ[l] f₂) :
    HasPoincareExpansion l φ f₂ c N :=
  IsBigO.congr' h (hf.mono fun _ hx ↦ by dsimp only; rw [hx]) EventuallyEq.rfl

/-- Agreement of coefficients for $k < N$ preserves Poincaré expansions of order $N$. -/
theorem HasPoincareExpansion.congr_coeff {f : α → E} {c₁ c₂ : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion l φ f c₁ N) (hc : ∀ k < N, c₁ k = c₂ k) :
    HasPoincareExpansion l φ f c₂ N :=
  IsBigO.congr_left h fun x ↦
    congrArg (f x - ·) (sum_congr rfl fun k hk ↦ by rw [hc k (mem_range.mp hk)])

/-- Order-lowering monotonicity along an asymptotic scale: $M \le N$ lowers order $N$ to $M$. -/
theorem HasPoincareExpansion.mono {f : α → E} {c : ℕ → E} {M N : ℕ}
    (hφ : IsAsymptoticScale l φ) (hMN : M ≤ N) (h : HasPoincareExpansion l φ f c N) :
    HasPoincareExpansion l φ f c M := by
  have htail : (fun x ↦ ∑ k ∈ Ico M N, φ k x • c k) =O[l] (φ M) :=
    IsBigO.fun_sum fun k hk ↦
      ((hφ.isBigO_of_le (mem_Ico.mp hk).1).smul (isBigO_const_one 𝕜 (c k) l)).congr_right
        fun x ↦ mul_one (φ M x)
  refine ((h.trans (hφ.isBigO_of_le hMN)).add htail).congr_left fun x ↦ ?_
  rw [← sum_range_add_sum_Ico _ hMN]
  abel

/-- The zero function admits an all-orders Poincaré expansion with zero coefficients. -/
theorem HasAllOrdersPoincareExpansion.zero (l : Filter α) (φ : ℕ → α → 𝕜) :
    HasAllOrdersPoincareExpansion l φ (0 : α → E) (0 : ℕ → E) :=
  fun N ↦ HasPoincareExpansion.zero l φ N

/-- Pointwise addition of all-orders Poincaré expansions. -/
theorem HasAllOrdersPoincareExpansion.add {f₁ f₂ : α → E} {c₁ c₂ : ℕ → E}
    (h₁ : HasAllOrdersPoincareExpansion l φ f₁ c₁) (h₂ : HasAllOrdersPoincareExpansion l φ f₂ c₂) :
    HasAllOrdersPoincareExpansion l φ (f₁ + f₂) (c₁ + c₂) := fun N ↦ (h₁ N).add (h₂ N)

/-- Pointwise negation of an all-orders Poincaré expansion. -/
theorem HasAllOrdersPoincareExpansion.neg {f : α → E} {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion l φ f c) : HasAllOrdersPoincareExpansion l φ (-f) (-c) :=
  fun N ↦ (h N).neg

/-- Pointwise subtraction of all-orders Poincaré expansions. -/
theorem HasAllOrdersPoincareExpansion.sub {f₁ f₂ : α → E} {c₁ c₂ : ℕ → E}
    (h₁ : HasAllOrdersPoincareExpansion l φ f₁ c₁) (h₂ : HasAllOrdersPoincareExpansion l φ f₂ c₂) :
    HasAllOrdersPoincareExpansion l φ (f₁ - f₂) (c₁ - c₂) := fun N ↦ (h₁ N).sub (h₂ N)

/-- Constant scalar multiplication of an all-orders Poincaré expansion. -/
theorem HasAllOrdersPoincareExpansion.const_smul {f : α → E} {c : ℕ → E} (a : 𝕜)
    (h : HasAllOrdersPoincareExpansion l φ f c) :
    HasAllOrdersPoincareExpansion l φ (fun x ↦ a • f x) (fun k ↦ a • c k) :=
  fun N ↦ (h N).const_smul a

/-- Eventual left congruence preserves all-orders Poincaré expansions. -/
theorem HasAllOrdersPoincareExpansion.congr_left {f₁ f₂ : α → E} {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion l φ f₁ c) (hf : f₁ =ᶠ[l] f₂) :
    HasAllOrdersPoincareExpansion l φ f₂ c := fun N ↦ (h N).congr_left hf

/-- Little-$o$ upgrade: along an asymptotic scale $\varphi$, an expansion of order $N + 1$ implies
$f(x) - \sum_{k=0}^N \varphi_k(x) \cdot c_k = o(\varphi_N(x))$ along $l$. -/
theorem HasPoincareExpansion.isLittleO_sub_sum {f : α → E} {c : ℕ → E} {N : ℕ}
    (hφ : IsAsymptoticScale l φ) (h : HasPoincareExpansion l φ f c (N + 1)) :
    (fun x ↦ f x - ∑ k ∈ range (N + 1), φ k x • c k) =o[l] (φ N) :=
  h.trans_isLittleO (hφ.isLittleO N)

/-- Any $o(\varphi_N)$ remainder bound yields a big-$O$ Poincaré expansion of order $N$. -/
theorem hasPoincareExpansion_of_isLittleO {f : α → E} {c : ℕ → E} {N : ℕ}
    (h : (fun x ↦ f x - ∑ k ∈ range N, φ k x • c k) =o[l] (φ N)) :
    HasPoincareExpansion l φ f c N := h.isBigO

/-- If $f(x) - \sum_{k=0}^N \varphi_k(x) \cdot c_k = o(\varphi_N(x))$ along $l$, then $f$ admits a
Poincaré expansion of order $N$ with coefficients $c$. -/
theorem hasPoincareExpansion_of_isLittleO_sub_sum_succ {f : α → E} {c : ℕ → E} {N : ℕ}
    (h : (fun x ↦ f x - ∑ k ∈ range (N + 1), φ k x • c k) =o[l] (φ N)) :
    HasPoincareExpansion l φ f c N := by
  have hterm : (fun x ↦ φ N x • c N) =O[l] (φ N) :=
    ((isBigO_refl (φ N) l).smul (isBigO_const_one 𝕜 (c N) l)).congr_right fun x ↦ mul_one (φ N x)
  refine (h.isBigO.add hterm).congr_left fun x ↦ ?_
  rw [sum_range_succ]
  abel

end PoincareCalculus

section ContinuousLinearPostcomp

/-- Postcomposition with $L : E \to_L[\mathbb{K}] F$ over a nontrivially normed field $\mathbb{K}$
preserves Poincaré expansions of order $N$. -/
theorem _root_.ContinuousLinearMap.comp_hasPoincareExpansion {α 𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {l : Filter α}
    {φ : ℕ → α → 𝕜} {f : α → E} {c : ℕ → E} {N : ℕ} (h : HasPoincareExpansion l φ f c N) :
    HasPoincareExpansion l φ (fun x ↦ L (f x)) (fun k ↦ L (c k)) N :=
  ((L.isBigO_comp _ l).trans h).congr_left fun x ↦ by rw [map_sub, map_sum]; simp only [map_smul]

/-- Postcomposition with $L : E \to_L[\mathbb{K}] F$ over a nontrivially normed field $\mathbb{K}$
preserves all-orders Poincaré expansions. -/
theorem _root_.ContinuousLinearMap.comp_hasAllOrdersPoincareExpansion {α 𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {l : Filter α}
    {φ : ℕ → α → 𝕜} {f : α → E} {c : ℕ → E} (h : HasAllOrdersPoincareExpansion l φ f c) :
    HasAllOrdersPoincareExpansion l φ (fun x ↦ L (f x)) (fun k ↦ L (c k)) :=
  fun N ↦ L.comp_hasPoincareExpansion (h N)

end ContinuousLinearPostcomp

section ExtractionAndUniqueness

variable {α 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {l : Filter α} {φ : ℕ → α → 𝕜}

/-- Iterative coefficient extraction limit: if $\varphi$ is an asymptotic scale, $\varphi_N \ne 0$
eventually, and $f$ has an order-$(N+1)$ expansion, then
$\varphi_N(x)^{-1} \cdot (f(x) - \sum_{k < N} \varphi_k(x) \cdot c_k) \to c_N$ along $l$. -/
theorem HasPoincareExpansion.tendsto_inv_smul_sub_sum {f : α → E} {c : ℕ → E} {N : ℕ}
    (hφ : IsAsymptoticScale l φ) (hne : ∀ᶠ x in l, φ N x ≠ 0)
    (h : HasPoincareExpansion l φ f c (N + 1)) :
    Tendsto (fun x ↦ (φ N x)⁻¹ • (f x - ∑ k ∈ range N, φ k x • c k)) l (𝓝 (c N)) := by
  have hlim :
      Tendsto (fun x ↦ (φ N x)⁻¹ • (f x - ∑ k ∈ range (N + 1), φ k x • c k) + c N) l
        (𝓝 (c N)) := by
    simpa [zero_add] using
      (h.isLittleO_sub_sum hφ).tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := c N))
  refine hlim.congr' (hne.mono fun x hx ↦ ?_)
  rw [sum_range_succ, sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ hx, one_smul,
    sub_add_cancel]

/-- Uniqueness of finite-order Poincaré coefficients along `[l.NeBot]` when $\varphi_k$ ($k \le N$)
are eventually nonzero. -/
theorem HasPoincareExpansion.coeff_unique [l.NeBot] {f : α → E} {c d : ℕ → E} {N : ℕ}
    (hφ : IsAsymptoticScale l φ) (hne : ∀ k ≤ N, ∀ᶠ x in l, φ k x ≠ 0)
    (hc : HasPoincareExpansion l φ f c (N + 1)) (hd : HasPoincareExpansion l φ f d (N + 1)) :
    ∀ k ≤ N, c k = d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    have hck := (hc.mono hφ (Nat.add_le_add_right hkN 1)).tendsto_inv_smul_sub_sum hφ (hne k hkN)
    have hdk : Tendsto (fun x ↦ (φ k x)⁻¹ • (f x - ∑ j ∈ range k, φ j x • c j)) l (𝓝 (d k)) :=
      ((hd.mono hφ (Nat.add_le_add_right hkN 1)).tendsto_inv_smul_sub_sum hφ
        (hne k hkN)).congr fun x ↦ congrArg ((φ k x)⁻¹ • (f x - ·)) <|
          sum_congr rfl fun j hj ↦ by
            rw [ih j (mem_range.mp hj) (le_trans (Nat.le_of_lt (mem_range.mp hj)) hkN)]
    exact tendsto_nhds_unique hck hdk

/-- Uniqueness of all-orders Poincaré coefficients along `[l.NeBot]` when every $\varphi_k$ is
eventually nonzero. -/
theorem HasAllOrdersPoincareExpansion.coeff_unique [l.NeBot] {f : α → E} {c d : ℕ → E}
    (hφ : IsAsymptoticScale l φ) (hne : ∀ k, ∀ᶠ x in l, φ k x ≠ 0)
    (hc : HasAllOrdersPoincareExpansion l φ f c) (hd : HasAllOrdersPoincareExpansion l φ f d) :
    c = d :=
  funext fun k ↦ (hc (k + 1)).coeff_unique hφ (fun j _ ↦ hne j) (hd (k + 1)) k le_rfl

end ExtractionAndUniqueness

section CauchyProductAndWitnesses

private lemma mul_sum_range_eq_sum_antidiagonal_add_rem {R : Type*} [CommSemiring R]
    (u : R) (c d : ℕ → R) (N : ℕ) :
    (∑ i ∈ range N, u ^ i * c i) * (∑ j ∈ range N, u ^ j * d j) =
      (∑ k ∈ range N, u ^ k * (∑ ij ∈ antidiagonal k, c ij.1 * d ij.2)) +
      u ^ N * ∑ p ∈ (range N ×ˢ range N).filter (fun p ↦ N ≤ p.1 + p.2),
        u ^ (p.1 + p.2 - N) * (c p.1 * d p.2) := by
  rw [sum_mul_sum, ← sum_product',
    ← sum_filter_add_sum_filter_not (range N ×ˢ range N) (fun p : ℕ × ℕ ↦ p.1 + p.2 < N)]
  congr 1
  · have hpart : ((range N ×ˢ range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N)) =
        (range N).biUnion (fun k ↦ antidiagonal k) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_antidiagonal]
      exact ⟨fun ⟨_, hij⟩ ↦ ⟨i + j, hij, rfl⟩, fun ⟨k, hk, heq⟩ ↦ ⟨⟨by omega, by omega⟩, heq ▸ hk⟩⟩
    rw [hpart, sum_biUnion]
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      rw [← mem_antidiagonal.mp hij]
      ring
    · intro _ _ _ _ hne _ hs₁ hs₂ _ hij
      exact (hne ((mem_antidiagonal.mp (hs₁ hij)).symm.trans (mem_antidiagonal.mp (hs₂ hij)))).elim
  · simp_rw [not_lt]
    rw [mul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hp ↦ ?_
    have hpow : u ^ i * u ^ j = u ^ N * u ^ (i + j - N) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le (mem_filter.mp hp).2]
    calc (u ^ i * c i) * (u ^ j * d j) = (u ^ i * u ^ j) * (c i * d j) := by ring
      _ = u ^ N * (u ^ (i + j - N) * (c i * d j)) := by rw [hpow, mul_assoc]

/-- Cauchy multiplication of scalar Poincaré expansions of order $N$ along a power scale
$\varphi_k(x) = \psi(x)^k$ generated by $\psi = o(1)$ along $l$. -/
theorem HasPoincareExpansion.mul_pow {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f g : α → 𝕜} {c d : ℕ → 𝕜} {N : ℕ} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasPoincareExpansion l (fun k x ↦ ψ x ^ k) f c N)
    (hg : HasPoincareExpansion l (fun k x ↦ ψ x ^ k) g d N) :
    HasPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ f x * g x)
      (fun k ↦ ∑ ij ∈ antidiagonal k, c ij.1 * d ij.2) N := by
  rw [hasPoincareExpansion_iff] at hf hg ⊢
  simp only [smul_eq_mul] at hf hg ⊢
  let Sf : α → 𝕜 := fun x ↦ ∑ k ∈ range N, ψ x ^ k * c k
  let Sg : α → 𝕜 := fun x ↦ ∑ k ∈ range N, ψ x ^ k * d k
  have hpow1 : ∀ k : ℕ, (fun x ↦ ψ x ^ k) =O[l] (fun _ ↦ (1 : 𝕜)) := fun k ↦
    (hψ.isBigO.pow k).congr_right fun _ ↦ one_pow k
  have hSf1 : Sf =O[l] (fun _ ↦ (1 : 𝕜)) :=
    IsBigO.fun_sum fun k _ ↦ ((hpow1 k).const_mul_left (c k)).congr_left fun _ ↦ mul_comm _ _
  have hSg1 : Sg =O[l] (fun _ ↦ (1 : 𝕜)) :=
    IsBigO.fun_sum fun k _ ↦ ((hpow1 k).const_mul_left (d k)).congr_left fun _ ↦ mul_comm _ _
  have hf_one : f =O[l] (fun _ ↦ (1 : 𝕜)) :=
    ((hf.trans (hpow1 N)).add hSf1).congr_left fun x ↦ sub_add_cancel (f x) (Sf x)
  have h1 : (fun x ↦ f x * (g x - Sg x)) =O[l] (fun x ↦ ψ x ^ N) :=
    (hf_one.mul hg).congr_right fun _ ↦ one_mul _
  have h2 : (fun x ↦ (f x - Sf x) * Sg x) =O[l] (fun x ↦ ψ x ^ N) :=
    (hf.mul hSg1).congr_right fun _ ↦ mul_one _
  have hrem : (fun x ↦ ∑ p ∈ (range N ×ˢ range N).filter (fun p ↦ N ≤ p.1 + p.2),
        ψ x ^ (p.1 + p.2 - N) * (c p.1 * d p.2)) =O[l] (fun _ ↦ (1 : 𝕜)) :=
    IsBigO.fun_sum fun p _ ↦
      ((hpow1 (p.1 + p.2 - N)).const_mul_left (c p.1 * d p.2)).congr_left fun _ ↦ mul_comm _ _
  have h3 : (fun x ↦ ψ x ^ N * ∑ p ∈ (range N ×ˢ range N).filter (fun p ↦ N ≤ p.1 + p.2),
        ψ x ^ (p.1 + p.2 - N) * (c p.1 * d p.2)) =O[l] (fun x ↦ ψ x ^ N) :=
    ((isBigO_refl (fun x ↦ ψ x ^ N) l).mul hrem).congr_right fun _ ↦ mul_one _
  refine ((h1.add h2).add h3).congr_left fun x ↦ ?_
  have hmul := mul_sum_range_eq_sum_antidiagonal_add_rem (ψ x) c d N
  dsimp only [Sf, Sg]
  linear_combination -hmul

/-- All-orders Cauchy multiplication of scalar Poincaré expansions along $\psi^k$ ($\psi = o(1)$).
-/
theorem HasAllOrdersPoincareExpansion.mul_pow {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}
    {ψ f g : α → 𝕜} {c d : ℕ → 𝕜} (hψ : ψ =o[l] (fun _ ↦ (1 : 𝕜)))
    (hf : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) f c)
    (hg : HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) g d) :
    HasAllOrdersPoincareExpansion l (fun k x ↦ ψ x ^ k) (fun x ↦ f x * g x)
      (fun k ↦ ∑ ij ∈ antidiagonal k, c ij.1 * d ij.2) :=
  fun N ↦ (hf N).mul_pow hψ (hg N)

/-- Over any normed field $\mathbb{K}$, $x \mapsto (1 - x)^{-1}$ admits an all-orders Poincaré
expansion along $x^k$ at $\mathcal{N}(0)$ with coefficients $c_k = 1$. -/
theorem hasAllOrdersPoincareExpansion_inv_one_sub {𝕜 : Type*} [NormedField 𝕜] :
    HasAllOrdersPoincareExpansion (𝓝 (0 : 𝕜)) (fun k (x : 𝕜) ↦ x ^ k)
      (fun x ↦ (1 - x)⁻¹) (fun _ ↦ (1 : 𝕜)) := by
  intro N
  rw [hasPoincareExpansion_iff, isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx_norm : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have h1x_norm : (1 / 2 : ℝ) ≤ ‖(1 : 𝕜) - x‖ := by
    have htri := norm_sub_norm_le (1 : 𝕜) x
    rw [norm_one] at htri
    linarith
  have h1x_ne : (1 : 𝕜) - x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hgeom : (1 - x)⁻¹ - ∑ k ∈ range N, x ^ k • (1 : 𝕜) = (1 - x)⁻¹ * x ^ N := by
    simp only [smul_eq_mul, mul_one]
    apply mul_right_cancel₀ h1x_ne
    calc ((1 - x)⁻¹ - ∑ k ∈ range N, x ^ k) * (1 - x)
        = 1 - (1 - x ^ N) := by rw [sub_mul, inv_mul_cancel₀ h1x_ne, geom_sum_mul_neg x N]
      _ = x ^ N * ((1 - x)⁻¹ * (1 - x)) := by rw [inv_mul_cancel₀ h1x_ne]; ring
      _ = (1 - x)⁻¹ * x ^ N * (1 - x) := by ring
  rw [hgeom, norm_mul, norm_inv]
  gcongr
  exact (inv_anti₀ (by positivity) h1x_norm).trans_eq (by norm_num)

/-- At `atTop` on $\mathbb{R}$, $x \mapsto (1 + x)^{-1}$ admits an all-orders Poincaré expansion
along $(x^k)^{-1}$ with $c_0 = 0$ and $c_{k+1} = (-1)^k$. -/
theorem hasAllOrdersPoincareExpansion_inv_one_add_atTop :
    HasAllOrdersPoincareExpansion (atTop : Filter ℝ) (fun k (x : ℝ) ↦ (x ^ k)⁻¹)
      (fun x : ℝ ↦ (1 + x)⁻¹) (fun | 0 => 0 | k + 1 => (-1 : ℝ) ^ k) := by
  intro N
  rcases N with _ | m
  · rw [hasPoincareExpansion_zero, isBigO_iff]
    refine ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
    rw [pow_zero, inv_one, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rw [hasPoincareExpansion_iff, isBigO_iff]
    refine ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < 1 + x := by linarith
    have hsum : ∑ k ∈ range (m + 1), (x ^ k)⁻¹ •
          (match k with | 0 => (0 : ℝ) | k + 1 => (-1 : ℝ) ^ k) =
        x⁻¹ * ∑ j ∈ range m, (-x⁻¹) ^ j := by
      rw [sum_range_succ', smul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [smul_eq_mul, pow_succ', mul_inv, ← inv_pow, neg_pow]
      ring
    have hident : (1 + x)⁻¹ - x⁻¹ * ∑ j ∈ range m, (-x⁻¹) ^ j = (1 + x)⁻¹ * (-x⁻¹) ^ m := by
      apply mul_right_cancel₀ hx1.ne'
      have hfactor : x⁻¹ * (1 + x) = 1 - (-x⁻¹) := by field_simp [hx0.ne']; ring
      calc ((1 + x)⁻¹ - x⁻¹ * ∑ j ∈ range m, (-x⁻¹) ^ j) * (1 + x)
          = (1 + x)⁻¹ * (1 + x) - (∑ j ∈ range m, (-x⁻¹) ^ j) * (x⁻¹ * (1 + x)) := by ring
        _ = 1 - (1 - (-x⁻¹) ^ m) := by
            rw [inv_mul_cancel₀ hx1.ne', hfactor, geom_sum_mul_neg (-x⁻¹) m]
        _ = (-x⁻¹) ^ m * ((1 + x)⁻¹ * (1 + x)) := by rw [inv_mul_cancel₀ hx1.ne']; ring
        _ = (1 + x)⁻¹ * (-x⁻¹) ^ m * (1 + x) := by ring
    rw [hsum, hident, one_mul, norm_mul, norm_pow, norm_neg, norm_inv, norm_inv, pow_succ',
      mul_inv, norm_mul, norm_inv, norm_inv, norm_pow, ← inv_pow,
      Real.norm_of_nonneg hx1.le, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hx0 (by linarith)) (by positivity)

/-- Non-vacuity witness for `HasPoincareExpansion` on $\mathbb{R}$ along `atTop`. -/
theorem exists_hasPoincareExpansion_atTop (N : ℕ) :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), HasPoincareExpansion atTop (fun k x ↦ (x ^ k)⁻¹) f c N :=
  ⟨fun x ↦ (1 + x)⁻¹, fun | 0 => 0 | k + 1 => (-1 : ℝ) ^ k,
    hasAllOrdersPoincareExpansion_inv_one_add_atTop N⟩

/-- Non-tautology witness for `HasPoincareExpansion` on $\mathbb{R}$ along `atTop`. -/
theorem exists_not_hasPoincareExpansion_atTop :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), ¬ HasPoincareExpansion atTop (fun k x ↦ (x ^ k)⁻¹) f c 1 := by
  refine ⟨fun _ ↦ 1, 0, fun h ↦ ?_⟩
  have h1 : HasPoincareExpansion atTop (fun k (x : ℝ) ↦ (x ^ k)⁻¹) (fun _ ↦ (1 : ℝ))
      (fun k ↦ if k = 0 then 1 else 0) 1 := by
    simpa [hasPoincareExpansion_iff] using isBigO_zero (fun x : ℝ ↦ x⁻¹) atTop
  have hne : ∀ k ≤ 0, ∀ᶠ x : ℝ in atTop, (x ^ k)⁻¹ ≠ 0 := fun k _ ↦
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ inv_ne_zero (pow_ne_zero k hx.ne')
  have heq := h1.coeff_unique isAsymptoticScale_inv_pow_atTop hne h 0 le_rfl
  norm_num at heq

/-- Non-vacuity witness for `HasAllOrdersPoincareExpansion` on $\mathbb{R}$ along `atTop`. -/
theorem exists_hasAllOrdersPoincareExpansion_atTop :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), HasAllOrdersPoincareExpansion atTop (fun k x ↦ (x ^ k)⁻¹) f c :=
  ⟨fun x ↦ (1 + x)⁻¹, fun | 0 => 0 | k + 1 => (-1 : ℝ) ^ k,
    hasAllOrdersPoincareExpansion_inv_one_add_atTop⟩

/-- Non-tautology witness for `HasAllOrdersPoincareExpansion` on $\mathbb{R}$ along `atTop`. -/
theorem exists_not_hasAllOrdersPoincareExpansion_atTop :
    ∃ f : ℝ → ℝ, ∀ c : ℕ → ℝ,
      ¬ HasAllOrdersPoincareExpansion atTop (fun k x ↦ (x ^ k)⁻¹) f c := by
  refine ⟨id, fun c h ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBigO_iff.mp (by simpa [hasPoincareExpansion_zero] using h 0 :
    (id : ℝ → ℝ) =O[atTop] fun _ : ℝ ↦ (1 : ℝ))
  obtain ⟨a, ha⟩ := eventually_atTop.mp hC
  let x : ℝ := max a (|C| + 1)
  have hbound := ha x (le_max_left _ _)
  have hx_ge : |C| + 1 ≤ x := le_max_right _ _
  rw [id_eq, norm_one, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ x)] at hbound
  linarith [le_abs_self C]

end CauchyProductAndWitnesses

/-! ### Van der Corput Neutrices and Ordered Infinite Asymptotic Scales -/

section Neutrices

/-- A $K$-submodule $V \subseteq (\Lambda \to K)$ over a ring $K$ is a *van der Corput neutrix* if
the only constant function in $V$ is $0$. -/
def IsNeutrix {Λ K : Type*} [Ring K] (V : Submodule K (Λ → K)) : Prop :=
  ∀ c : K, (fun _ : Λ ↦ c) ∈ V → c = 0

/-- Characterization of `IsNeutrix V`: the only constant function belonging to $V$ is $0$. -/
@[simp, grind =]
lemma isNeutrix_iff {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} :
    IsNeutrix V ↔ ∀ c : K, (fun _ : Λ ↦ c) ∈ V → c = 0 := Iff.rfl

/-- A map $y : \Lambda \to K$ has *neutrix limit* $Y \in K$ modulo $V$ if $(x \mapsto y(x) - Y) \in
V$. -/
def HasNeutrixLimit {Λ K : Type*} [Ring K] (V : Submodule K (Λ → K)) (y : Λ → K) (Y : K) : Prop :=
  (fun x ↦ y x - Y) ∈ V

/-- Characterization of `HasNeutrixLimit V y Y` as $(x \mapsto y(x) - Y) \in V$. -/
@[simp, grind =]
lemma hasNeutrixLimit_iff {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} {y : Λ → K} {Y : K} :
    HasNeutrixLimit V y Y ↔ (fun x ↦ y x - Y) ∈ V := Iff.rfl

/-- Uniqueness of neutrix limits with respect to a van der Corput neutrix $V$. -/
theorem HasNeutrixLimit.unique {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} (hV : IsNeutrix V)
    {y : Λ → K} {Y₁ Y₂ : K} (h₁ : HasNeutrixLimit V y Y₁) (h₂ : HasNeutrixLimit V y Y₂) :
    Y₁ = Y₂ :=
  sub_eq_zero.mp <| hV (Y₁ - Y₂) <| by
    convert V.sub_mem h₂ h₁ using 1
    ext x
    simp only [Pi.sub_apply]
    abel

/-- Every constant map $x \mapsto Y$ has neutrix limit $Y$ modulo any submodule $V$. -/
theorem hasNeutrixLimit_const {Λ K : Type*} [Ring K] (V : Submodule K (Λ → K)) (Y : K) :
    HasNeutrixLimit V (fun _ ↦ Y) Y := by
  rw [hasNeutrixLimit_iff]
  convert V.zero_mem
  exact sub_self Y

/-- Addition of neutrix limits modulo a submodule $V$. -/
theorem HasNeutrixLimit.add {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} {y₁ y₂ : Λ → K}
    {Y₁ Y₂ : K} (h₁ : HasNeutrixLimit V y₁ Y₁) (h₂ : HasNeutrixLimit V y₂ Y₂) :
    HasNeutrixLimit V (y₁ + y₂) (Y₁ + Y₂) := by
  rw [hasNeutrixLimit_iff]
  convert V.add_mem h₁ h₂ using 1
  ext x
  simp only [Pi.add_apply]
  abel

/-- Negation of a neutrix limit modulo a submodule $V$. -/
theorem HasNeutrixLimit.neg {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} {y : Λ → K} {Y : K}
    (h : HasNeutrixLimit V y Y) : HasNeutrixLimit V (-y) (-Y) := by
  rw [hasNeutrixLimit_iff]
  convert V.neg_mem h using 1
  ext x
  simp only [Pi.neg_apply]
  abel

/-- Subtraction of neutrix limits modulo a submodule $V$. -/
theorem HasNeutrixLimit.sub {Λ K : Type*} [Ring K] {V : Submodule K (Λ → K)} {y₁ y₂ : Λ → K}
    {Y₁ Y₂ : K} (h₁ : HasNeutrixLimit V y₁ Y₁) (h₂ : HasNeutrixLimit V y₂ Y₂) :
    HasNeutrixLimit V (y₁ - y₂) (Y₁ - Y₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication of a neutrix limit over a commutative ring $K$. -/
theorem HasNeutrixLimit.smul {Λ K : Type*} [CommRing K] {V : Submodule K (Λ → K)} {y : Λ → K}
    {Y : K} (c : K) (h : HasNeutrixLimit V y Y) : HasNeutrixLimit V (c • y) (c * Y) := by
  rw [hasNeutrixLimit_iff]
  convert V.smul_mem c h using 1
  ext x
  simp [mul_sub]

/-- Submodule of functions $f : \Lambda \to K$ converging to $0$ along a filter $l$. -/
def zeroTendstoSubmodule {Λ K : Type*} [Ring K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousConstSMul K K] (l : Filter Λ) : Submodule K (Λ → K) where
  carrier := {f : Λ → K | Tendsto f l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' hf hg := by simpa [Pi.add_def] using hf.add hg
  smul_mem' c _ hf := by simpa [Pi.smul_def] using hf.const_smul c

/-- Carrier set of `zeroTendstoSubmodule l`. -/
lemma zeroTendstoSubmodule_def {Λ K : Type*} [Ring K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousConstSMul K K] (l : Filter Λ) :
    ((zeroTendstoSubmodule l : Submodule K (Λ → K)) : Set (Λ → K)) =
      {f : Λ → K | Tendsto f l (𝓝 0)} := rfl

/-- Membership characterization for `zeroTendstoSubmodule l`. -/
@[simp, grind =]
lemma mem_zeroTendstoSubmodule_iff {Λ K : Type*} [Ring K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousConstSMul K K] {l : Filter Λ} {f : Λ → K} :
    f ∈ zeroTendstoSubmodule l ↔ Tendsto f l (𝓝 0) := Iff.rfl

/-- Along `[l.NeBot]` into a Hausdorff ring $K$, `zeroTendstoSubmodule l` is a neutrix. -/
theorem isNeutrix_zeroTendstoSubmodule {Λ K : Type*} [Ring K] [TopologicalSpace K]
    [ContinuousAdd K] [ContinuousConstSMul K K] [T2Space K] (l : Filter Λ) [l.NeBot] :
    IsNeutrix (zeroTendstoSubmodule l : Submodule K (Λ → K)) :=
  fun _ hc ↦ tendsto_nhds_unique tendsto_const_nhds hc

/-- Over any nontrivial ring $K$, the full function space $\top$ is not a neutrix. -/
theorem not_isNeutrix_top {Λ K : Type*} [Ring K] [Nontrivial K] :
    ¬ IsNeutrix (⊤ : Submodule K (Λ → K)) := fun h ↦ one_ne_zero (h 1 Submodule.mem_top)

/-- Non-vacuity witness for `IsNeutrix` on $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_isNeutrix : ∃ V : Submodule ℝ (ℕ → ℝ), IsNeutrix V :=
  ⟨zeroTendstoSubmodule atTop, isNeutrix_zeroTendstoSubmodule atTop⟩

/-- Non-tautology witness for `IsNeutrix` on $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_not_isNeutrix : ∃ V : Submodule ℝ (ℕ → ℝ), ¬ IsNeutrix V := ⟨⊤, not_isNeutrix_top⟩

/-- Non-vacuity witness for `HasNeutrixLimit` on $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_hasNeutrixLimit :
    ∃ (y : ℕ → ℝ) (Y : ℝ), HasNeutrixLimit (zeroTendstoSubmodule atTop) y Y :=
  ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ + 1, 1,
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr fun _ ↦ by
        simp [Function.comp_apply]⟩

/-- Non-tautology witness for `HasNeutrixLimit` on $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_not_hasNeutrixLimit :
    ∃ (y : ℕ → ℝ) (Y : ℝ), ¬ HasNeutrixLimit (zeroTendstoSubmodule atTop) y Y :=
  ⟨fun _ ↦ 1, 0, fun h ↦
    one_ne_zero ((hasNeutrixLimit_const (zeroTendstoSubmodule atTop) (1 : ℝ)).unique
      (isNeutrix_zeroTendstoSubmodule atTop) h)⟩

end Neutrices

section InfiniteAsymptoticScale

/-- Totally ordered infinite asymptotic scale: $1 = o(B_i)$ for all $i$ and $B_i = o(B_j)$ for
$i < j$ along $l$. -/
def IsInfiniteAsymptoticScale {α I : Type*} [LinearOrder I] (l : Filter α) (B : I → α → ℝ) :
    Prop :=
  (∀ i : I, (fun _ ↦ (1 : ℝ)) =o[l] B i) ∧ ∀ ⦃i j : I⦄, i < j → B i =o[l] B j

/-- Characterization of `IsInfiniteAsymptoticScale l B` by $1 = o(B_i)$ and $B_i = o(B_j)$ for
$i < j$ along $l$. -/
@[simp, grind =]
lemma isInfiniteAsymptoticScale_iff {α I : Type*} [LinearOrder I] {l : Filter α} {B : I → α → ℝ} :
    IsInfiniteAsymptoticScale l B ↔
      (∀ i : I, (fun _ ↦ (1 : ℝ)) =o[l] B i) ∧ ∀ ⦃i j : I⦄, i < j → B i =o[l] B j := Iff.rfl

/-- Every basis function $B_i$ of an infinite asymptotic scale satisfies $1 = o(B_i)$ along $l$. -/
theorem IsInfiniteAsymptoticScale.one_isLittleO {α I : Type*} [LinearOrder I] {l : Filter α}
    {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) (i : I) : (fun _ ↦ (1 : ℝ)) =o[l] B i :=
  hB.1 i

/-- Strict growth dominance along an infinite asymptotic scale: $i < j \implies B_i = o(B_j)$. -/
theorem IsInfiniteAsymptoticScale.isLittleO {α I : Type*} [LinearOrder I] {l : Filter α}
    {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) {i j : I} (hij : i < j) :
    B i =o[l] B j := hB.2 hij

/-- Every basis function $B_i$ of an infinite asymptotic scale is eventually nonzero along $l$. -/
theorem IsInfiniteAsymptoticScale.eventually_ne_zero {α I : Type*} [LinearOrder I] {l : Filter α}
    {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) (i : I) : ∀ᶠ x in l, B i x ≠ 0 := by
  have htop : Tendsto (fun x ↦ ‖B i x‖) l atTop :=
    (isLittleO_one_left_iff ℝ).mp (hB.one_isLittleO i)
  filter_upwards [htop.eventually_gt_atTop 0] with x hx h0
  simp [h0] at hx

/-- Strictly increasing reciprocals $\varphi_k(x) = B_{u(k)}(x)^{-1}$ form a Poincaré scale. -/
theorem IsInfiniteAsymptoticScale.isAsymptoticScale_inv_comp {α I : Type*} [LinearOrder I]
    {l : Filter α} {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) {u : ℕ → I}
    (hu : StrictMono u) : IsAsymptoticScale l (fun k x ↦ (B (u k) x)⁻¹) :=
  IsAsymptoticScale.of_isLittleO fun k ↦
    (hB.isLittleO (hu (Nat.lt_succ_self k))).inv_rev <|
      (hB.eventually_ne_zero (u k)).mono fun _ hx h0 ↦ absurd h0 hx

/-- Reciprocals $\varphi_k(x) = B_k(x)^{-1}$ of a $\mathbb{N}$-indexed infinite scale form a
Poincaré scale. -/
theorem IsInfiniteAsymptoticScale.isAsymptoticScale_inv {α : Type*} {l : Filter α}
    {B : ℕ → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) :
    IsAsymptoticScale l (fun k x ↦ (B k x)⁻¹) :=
  hB.isAsymptoticScale_inv_comp strictMono_id

/-- Finite linear combination $\sum_{i \in \mathrm{supp}(c)} B_i(x) \cdot c_i$ over $c : I \to_0 E$.
-/
noncomputable def finitePartComb {α I E : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) (x : α) : E := c.sum fun i v ↦ B i x • v

/-- Evaluation formula for `finitePartComb B c x`. -/
@[simp, grind =]
lemma finitePartComb_apply {α I E : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) (x : α) : finitePartComb B c x = c.sum (fun i v ↦ B i x • v) :=
  rfl

/-- Definitional unfolding of `finitePartComb B c` as a function of $x \in \alpha$. -/
lemma finitePartComb_def {α I E : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) : finitePartComb B c = fun x ↦ c.sum (fun i v ↦ B i x • v) := rfl

/-- The finite-part linear combination with zero coefficient support vanishes identically. -/
@[simp]
lemma finitePartComb_zero {α I E : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (x : α) : finitePartComb B (0 : I →₀ E) x = 0 := by simp [finitePartComb]

/-- Hadamard finite-part decomposition $f(x) - (\sum_i B_i(x) c_i + c_0) = o(1)$ along $l$. -/
def HasFinitePartDecomp {α I E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter α) (B : I → α → ℝ) (f : α → E) (c : I →₀ E) (c₀ : E) : Prop :=
  (fun x ↦ f x - (finitePartComb B c x + c₀)) =o[l] (fun _ ↦ (1 : ℝ))

/-- Characterization of `HasFinitePartDecomp l B f c c₀` by the $o(1)$ remainder condition. -/
@[simp, grind =]
lemma hasFinitePartDecomp_iff {α I E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {B : I → α → ℝ} {f : α → E} {c : I →₀ E} {c₀ : E} :
    HasFinitePartDecomp l B f c c₀ ↔
      (fun x ↦ f x - (finitePartComb B c x + c₀)) =o[l] (fun _ ↦ (1 : ℝ)) := Iff.rfl

/-- Uniqueness of Hadamard finite-part decompositions $\sum_i B_i c_i + c_0 + r$ ($r = o(1)$)
along `[l.NeBot]` for an ordered infinite asymptotic scale $B$. -/
theorem IsInfiniteAsymptoticScale.finitePart_unique {α I E : Type*} [LinearOrder I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {c₁ c₂ : I →₀ E} {a₁ a₂ : E} {r₁ r₂ : α → E}
    (hr₁ : r₁ =o[l] (fun _ ↦ (1 : ℝ))) (hr₂ : r₂ =o[l] (fun _ ↦ (1 : ℝ)))
    (heq : (fun x ↦ finitePartComb B c₁ x + a₁ + r₁ x) =ᶠ[l]
           (fun x ↦ finitePartComb B c₂ x + a₂ + r₂ x)) :
    c₁ = c₂ ∧ a₁ = a₂ ∧ r₁ =ᶠ[l] r₂ := by
  classical
  have hc : c₁ = c₂ := by
    by_contra hcd
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcd
    let imax := (c₁ - c₂).support.max' (Finsupp.support_nonempty_iff.mpr hsub)
    have hsum_sub : ∀ x, finitePartComb B (c₁ - c₂) x =
        finitePartComb B c₁ x - finitePartComb B c₂ x := fun x ↦ by
      rw [finitePartComb_apply, finitePartComb_apply, finitePartComb_apply, sub_eq_add_neg,
        Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _),
        Finsupp.sum_neg_index (fun _ ↦ smul_zero _)]
      simp [Finsupp.sum, smul_neg, sub_eq_add_neg]
    have hdom_o : (fun x ↦ ∑ i ∈ (c₁ - c₂).support.erase imax, B i x • (c₁ - c₂) i) =o[l]
        B imax := IsLittleO.fun_sum fun i hi ↦
      ((hB.isLittleO (lt_of_le_of_ne (le_max' _ i (mem_of_mem_erase hi))
        (ne_of_mem_erase hi))).smul_isBigO (isBigO_const_one ℝ ((c₁ - c₂) i) l)).congr_right
        fun x ↦ mul_one (B imax x)
    have hconst_o : (fun _ : α ↦ a₂ - a₁) =o[l] B imax :=
      (isBigO_const_one ℝ (a₂ - a₁) l).trans_isLittleO (hB.one_isLittleO imax)
    have hmain_o : (fun x ↦ B imax x • (c₁ - c₂) imax) =o[l] B imax := by
      refine ((hconst_o.add ((hr₂.sub hr₁).trans (hB.one_isLittleO imax))).sub hdom_o).congr'
        ?_ EventuallyEq.rfl
      filter_upwards [heq] with x hx
      have hsplit : finitePartComb B (c₁ - c₂) x =
          B imax x • (c₁ - c₂) imax + ∑ i ∈ (c₁ - c₂).support.erase imax, B i x • (c₁ - c₂) i := by
        rw [finitePartComb_apply, Finsupp.sum, ← add_sum_erase _ _ (max'_mem _ _)]
      have hbal : finitePartComb B (c₁ - c₂) x = (a₂ - a₁) + (r₂ x - r₁ x) := by
        rw [hsum_sub]
        have hx' : finitePartComb B c₁ x + a₁ + r₁ x = finitePartComb B c₂ x + a₂ + r₂ x := hx
        calc finitePartComb B c₁ x - finitePartComb B c₂ x
            = (finitePartComb B c₁ x + a₁ + r₁ x) - finitePartComb B c₂ x - a₁ - r₁ x := by abel
          _ = (finitePartComb B c₂ x + a₂ + r₂ x) - finitePartComb B c₂ x - a₁ - r₁ x := by rw [hx']
          _ = (a₂ - a₁) + (r₂ x - r₁ x) := by abel
      rw [← hbal, hsplit, add_sub_cancel_right]
    have hlim : Tendsto (fun _ : α ↦ (c₁ - c₂) imax) l (𝓝 0) :=
      hmain_o.tendsto_inv_smul_nhds_zero.congr' <|
        (hB.eventually_ne_zero imax).mono fun x hx ↦ by rw [smul_smul, inv_mul_cancel₀ hx, one_smul]
    exact Finsupp.mem_support_iff.mp (max'_mem (c₁ - c₂).support _)
      (tendsto_nhds_unique tendsto_const_nhds hlim)
  subst hc
  have ha_o : (fun _ : α ↦ a₁ - a₂) =o[l] (fun _ : α ↦ (1 : ℝ)) :=
    (hr₂.sub hr₁).congr' (heq.mono fun x hx ↦ by
      have hx' : a₁ + r₁ x = a₂ + r₂ x := add_left_cancel (by simpa only [add_assoc] using hx)
      calc r₂ x - r₁ x = (a₂ + r₂ x) - a₂ - r₁ x := by abel
        _ = (a₁ + r₁ x) - a₂ - r₁ x := by rw [← hx']
        _ = a₁ - a₂ := by abel) EventuallyEq.rfl
  have ha : a₁ = a₂ := sub_eq_zero.mp (isLittleO_const_const_iff.mp ha_o)
  subst ha
  exact ⟨rfl, rfl, heq.mono fun _ hx ↦ add_left_cancel hx⟩

/-- Uniqueness of `HasFinitePartDecomp` along `[l.NeBot]` and an ordered infinite scale $B$. -/
theorem HasFinitePartDecomp.unique {α I E : Type*} [LinearOrder I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c₁ c₂ : I →₀ E} {a₁ a₂ : E}
    (h₁ : HasFinitePartDecomp l B f c₁ a₁) (h₂ : HasFinitePartDecomp l B f c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  have heq :
      (fun x ↦ finitePartComb B c₁ x + a₁ + (f x - (finitePartComb B c₁ x + a₁))) =ᶠ[l]
      (fun x ↦ finitePartComb B c₂ x + a₂ + (f x - (finitePartComb B c₂ x + a₂))) :=
    Eventually.of_forall fun x ↦ by simp [add_sub_cancel]
  exact ⟨(hB.finitePart_unique h₁ h₂ heq).1, (hB.finitePart_unique h₁ h₂ heq).2.1⟩

/-- Asymptotic neutrix generated by $B : I \to \alpha \to \mathbb{R}$ and $o(1)$ remainders along
$l$. -/
noncomputable def asymptoticNeutrix {α I K : Type*} [SeminormedCommRing K] [NormedAlgebra ℝ K]
    (l : Filter α) (B : I → α → ℝ) : Submodule K (α → K) where
  carrier := {f : α → K | ∃ c : I →₀ K, (fun x ↦ f x - finitePartComb B c x) =o[l] fun _ ↦ (1 : ℝ)}
  zero_mem' := ⟨0, (isLittleO_zero (fun _ : α ↦ (1 : ℝ)) l).congr_left fun _ ↦ by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, (h₁.add h₂).congr_left fun x ↦ ?_⟩
    have hadd : finitePartComb B (c₁ + c₂) x = finitePartComb B c₁ x + finitePartComb B c₂ x :=
      Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)
    simp only [Pi.add_apply, hadd]
    abel
  smul_mem' := by
    rintro a f ⟨c, hc⟩
    refine ⟨a • c, (hc.const_mul_left a).congr_left fun x ↦ ?_⟩
    have hsmul : finitePartComb B (a • c) x = a * finitePartComb B c x := by
      rw [finitePartComb_apply, finitePartComb_apply,
        Finsupp.sum_smul_index' (fun _ ↦ smul_zero _)]
      simp only [Finsupp.sum, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, Algebra.mul_smul_comm]
    simp only [Pi.smul_apply, smul_eq_mul, hsmul, mul_sub]

/-- Carrier set of `asymptoticNeutrix l B`. -/
lemma asymptoticNeutrix_def {α I K : Type*} [SeminormedCommRing K] [NormedAlgebra ℝ K]
    (l : Filter α) (B : I → α → ℝ) :
    ((asymptoticNeutrix l B : Submodule K (α → K)) : Set (α → K)) =
      {f : α → K | ∃ c : I →₀ K, (fun x ↦ f x - finitePartComb B c x) =o[l] fun _ ↦ (1 : ℝ)} :=
  rfl

/-- Membership characterization for `asymptoticNeutrix l B`. -/
@[simp, grind =]
lemma mem_asymptoticNeutrix_iff {α I K : Type*} [SeminormedCommRing K] [NormedAlgebra ℝ K]
    {l : Filter α} {B : I → α → ℝ} {f : α → K} :
    f ∈ asymptoticNeutrix l B ↔
      ∃ c : I →₀ K, (fun x ↦ f x - finitePartComb B c x) =o[l] fun _ ↦ (1 : ℝ) := Iff.rfl

/-- Along `[l.NeBot]` and an infinite asymptotic scale $B$, `asymptoticNeutrix l B` is a neutrix. -/
theorem IsInfiniteAsymptoticScale.isNeutrix_asymptoticNeutrix {α I K : Type*} [LinearOrder I]
    [NormedCommRing K] [NormedAlgebra ℝ K] {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) :
    IsNeutrix (asymptoticNeutrix l B : Submodule K (α → K)) := by
  rintro a ⟨c, hc⟩
  have h1 : HasFinitePartDecomp l B (fun _ : α ↦ a) c 0 := by simpa [HasFinitePartDecomp] using hc
  have h2 : HasFinitePartDecomp l B (fun _ : α ↦ a) 0 a :=
    (isLittleO_zero (fun _ : α ↦ (1 : ℝ)) l).congr_left fun _ ↦ by simp
  exact (h1.unique hB h2).2.symm

/-- Neutrix limits modulo `asymptoticNeutrix l B` coincide with Hadamard finite parts. -/
theorem hasNeutrixLimit_asymptoticNeutrix_iff {α I K : Type*} [SeminormedCommRing K]
    [NormedAlgebra ℝ K] {l : Filter α} {B : I → α → ℝ} {f : α → K} {c₀ : K} :
    HasNeutrixLimit (asymptoticNeutrix l B) f c₀ ↔
      ∃ c : I →₀ K, HasFinitePartDecomp l B f c c₀ :=
  exists_congr fun _ ↦ isLittleO_congr (Eventually.of_forall fun _ ↦ by dsimp only; abel) .rfl

/-- Lexicographically ordered exponent pairs $(\alpha, \beta) \in \mathbb{R} \times_{\mathrm{lex}}
\mathbb{R}$ with $\alpha > 0$, or $\alpha = 0$ and $\beta > 0$. -/
abbrev HadamardExponent : Type :=
  {p : ℝ ×ₗ ℝ // 0 < (ofLex p).1 ∨ ((ofLex p).1 = 0 ∧ 0 < (ofLex p).2)}

/-- Concrete Hadamard power-logarithm scale $B_{(\alpha, \beta)}(x) = x^\alpha (\log x)^\beta$. -/
noncomputable def hadamardScale (p : HadamardExponent) (x : ℝ) : ℝ :=
  x ^ (ofLex p.1).1 * (Real.log x) ^ (ofLex p.1).2

/-- Evaluation formula for the Hadamard power-logarithm basis function `hadamardScale p x`. -/
@[simp, grind =]
lemma hadamardScale_apply (p : HadamardExponent) (x : ℝ) :
    hadamardScale p x = x ^ (ofLex p.1).1 * (Real.log x) ^ (ofLex p.1).2 := rfl

/-- Definitional unfolding of `hadamardScale` as a function of $(p, x)$. -/
lemma hadamardScale_def :
    hadamardScale = fun (p : HadamardExponent) (x : ℝ) ↦
      x ^ (ofLex p.1).1 * (Real.log x) ^ (ofLex p.1).2 := rfl

/-- The Hadamard power-logarithm family `hadamardScale` is an ordered infinite asymptotic scale on
$\mathbb{R}$ along `atTop`. -/
theorem isInfiniteAsymptoticScale_hadamardScale :
    IsInfiniteAsymptoticScale (atTop : Filter ℝ) hadamardScale := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  refine ⟨fun p ↦ ?_, fun p q hlt ↦ ?_⟩
  · rw [isLittleO_one_left_iff ℝ]
    have hnonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ hadamardScale p x :=
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
          (Real.rpow_nonneg (Real.log_pos hx).le _)
    have htop : Tendsto (hadamardScale p) atTop atTop := by
      rcases p.2 with hp₁ | ⟨hp₁, hp₂⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt (-(ofLex p.1).2)
        let a := (ofLex p.1).1 / 2
        have ha : 0 < a := half_pos hp₁
        have hdom : ∀ᶠ x : ℝ in atTop, x ^ a ≤ hadamardScale p x := by
          filter_upwards [eventually_gt_atTop (Real.exp 1),
            (isLittleO_log_rpow_rpow_atTop (N : ℝ) ha).bound zero_lt_one] with x hx hbd
          have hx0 : 0 < x := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hx)
          have hlog1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
          have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
          rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hbd
          have hlog_inv : (Real.log x) ^ (-(N : ℝ)) ≤ (Real.log x) ^ (ofLex p.1).2 :=
            Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith)
          have hge1 : 1 ≤ x ^ a * (Real.log x) ^ (-(N : ℝ)) := by
            rw [← mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hlog0 (N : ℝ)), one_mul, mul_assoc,
              ← Real.rpow_add hlog0, neg_add_cancel, Real.rpow_zero, mul_one]
            exact hbd
          calc x ^ a = x ^ a * 1 := (mul_one _).symm
            _ ≤ x ^ a * (x ^ a * (Real.log x) ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg hx0.le _)
            _ ≤ x ^ a * (x ^ a * (Real.log x) ^ (ofLex p.1).2) := by gcongr
            _ = hadamardScale p x := by
              rw [hadamardScale_apply, ← mul_assoc, ← Real.rpow_add hx0, add_halves]
        exact tendsto_atTop_mono' atTop hdom (tendsto_rpow_atTop ha)
      · exact ((tendsto_rpow_atTop hp₂).comp hlog).congr' <|
          (eventually_gt_atTop (1 : ℝ)).mono fun x _ ↦ by simp [hadamardScale, hp₁]
    exact htop.congr' (hnonneg.mono fun x hx ↦ (Real.norm_of_nonneg hx).symm)
  · have hlex : Prod.Lex (· < ·) (· < ·) (ofLex p.1) (ofLex q.1) := hlt
    have hq_ne : ∀ᶠ x : ℝ in atTop, hadamardScale q x = 0 → hadamardScale p x = 0 :=
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx h0 ↦
        absurd h0 (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
          (Real.rpow_pos_of_pos (Real.log_pos hx) _)).ne'
    rcases Prod.lex_iff.mp hlex with h₁ | ⟨h₁_eq, h₂⟩
    · refine isLittleO_of_tendsto' hq_ne <|
        ((isLittleO_log_rpow_rpow_atTop ((ofLex p.1).2 - (ofLex q.1).2)
          (sub_pos.mpr h₁)).tendsto_div_nhds_zero).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 := zero_lt_one.trans hx
      have hlog0 := Real.log_pos hx
      dsimp only [hadamardScale]
      rw [Real.rpow_sub hlog0, Real.rpow_sub hx0]
      field_simp [(Real.rpow_pos_of_pos hx0 _).ne', (Real.rpow_pos_of_pos hlog0 _).ne']
    · refine isLittleO_of_tendsto' hq_ne <|
        ((tendsto_rpow_neg_atTop (sub_pos.mpr h₂)).comp hlog).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 := zero_lt_one.trans hx
      have hlog0 := Real.log_pos hx
      dsimp only [hadamardScale, Function.comp_apply]
      rw [h₁_eq, neg_sub, Real.rpow_sub hlog0]
      field_simp [(Real.rpow_pos_of_pos hx0 _).ne', (Real.rpow_pos_of_pos hlog0 _).ne']

/-- Non-vacuity witness for `IsInfiniteAsymptoticScale` on $\mathbb{R}$ along `atTop`. -/
theorem exists_isInfiniteAsymptoticScale_atTop :
    ∃ B : HadamardExponent → ℝ → ℝ, IsInfiniteAsymptoticScale atTop B :=
  ⟨hadamardScale, isInfiniteAsymptoticScale_hadamardScale⟩

/-- Non-tautology witness for `IsInfiniteAsymptoticScale` on $\mathbb{R}$ along `atTop`. -/
theorem exists_not_isInfiniteAsymptoticScale_atTop :
    ∃ B : HadamardExponent → ℝ → ℝ, ¬ IsInfiniteAsymptoticScale atTop B :=
  ⟨0, fun h ↦ one_ne_zero
    (isLittleO_const_const_iff.mp (h.one_isLittleO ⟨toLex (1, 0), Or.inl zero_lt_one⟩))⟩

private lemma hasFinitePartDecomp_linear_add_inv_atTop :
    HasFinitePartDecomp atTop hadamardScale (fun x : ℝ ↦ x + 2 + x⁻¹)
      (Finsupp.single ⟨toLex (1, 0), Or.inl zero_lt_one⟩ 1) 2 := by
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff]
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  simp [finitePartComb, hadamardScale, Real.rpow_one]

/-- Non-vacuity witness for `HasFinitePartDecomp` along `hadamardScale` at `atTop`. -/
theorem exists_hasFinitePartDecomp_atTop :
    ∃ (f : ℝ → ℝ) (c : HadamardExponent →₀ ℝ) (c₀ : ℝ),
      HasFinitePartDecomp atTop hadamardScale f c c₀ :=
  ⟨_, _, _, hasFinitePartDecomp_linear_add_inv_atTop⟩

/-- Non-tautology witness for `HasFinitePartDecomp` along `hadamardScale` at `atTop`. -/
theorem exists_not_hasFinitePartDecomp_atTop :
    ∃ (f : ℝ → ℝ) (c₀ : ℝ), ¬ HasFinitePartDecomp atTop hadamardScale f 0 c₀ := by
  refine ⟨fun x ↦ x + 2 + x⁻¹, 0, fun h ↦ ?_⟩
  have heq := (h.unique isInfiniteAsymptoticScale_hadamardScale
    hasFinitePartDecomp_linear_add_inv_atTop).2
  norm_num at heq

end InfiniteAsymptoticScale

end Asymptotics
