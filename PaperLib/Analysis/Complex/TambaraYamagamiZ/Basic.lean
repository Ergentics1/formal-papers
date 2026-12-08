module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Tambara–Yamagami Fusion Rings $\mathrm{TY}(\mathbb{Z}_k)$ and Torus T-Duality Carriers

This module develops the canonical algebraic and geometric carriers for $c=1$ compact boson
shift orbifolds, the integral Tambara–Yamagami fusion ring $\mathrm{TY}(\mathbb{Z}_k)$, and
$c=2$ toroidal target-space backgrounds $(\Lambda, B) \in \mathrm{GL}_2(\mathbb{R}) \times
\mathfrak{so}(2, \mathbb{R})$ with upper-half-plane moduli $(\tau, \rho) \in \mathbb{H} \times
\mathbb{H}$, $(\mathbb{Z}/2\mathbb{Z})^2 \ltimes (\mathrm{SL}(2, \mathbb{Z}) \times
\mathrm{SL}(2, \mathbb{Z}))$ T-duality actions, $\mathrm{O}(2, 2; \mathbb{Z})$ charge matrices,
and the $4 \times 4$ Narain generalized metric.

## Main declarations

* **Compact boson circle spectrum and $\mathrm{TY}(\mathbb{Z}_k)$ fusion ring**:
  `Complex.circleMomentum`, `Complex.circleOrbifoldRadius`, `Complex.IsCircleSelfDual`,
  `Complex.circleDefectMatrix`, `Complex.TambaraYamagamiZ`, `Complex.tyEta`, `Complex.tyDefect`,
  `Complex.instCommRingTambaraYamagamiZ`, `Complex.tyEta_mul_tyEta`,
  `Complex.tyEta_mul_tyDefect`, `Complex.tyDefect_mul_tyDefect`,
  `Complex.not_isUnit_tyDefect`.
* **Two-torus backgrounds and moduli**:
  `Complex.TorusBackground`, `Complex.TorusBackground.gramMatrix`,
  `Complex.TorusBackground.pullbackBField`, `Complex.TorusBackground.bFlux`,
  `Complex.TorusBackground.complexModulus`, `Complex.TorusBackground.kahlerModulus`,
  `Complex.TorusBackground.ofModuli`, `Complex.moduli_surjective`,
  `Complex.orbifoldColumnScale`, `Complex.TorusBackground.shiftOrbifold`.
* **T-duality moduli actions, $\mathrm{O}(2, 2; \mathbb{Z})$ charges, and generalized metric**:
  `Complex.orbifoldModuli`, `Complex.mirrorModuli`, `Complex.invertModuli`,
  `Complex.applyZ2Moduli`, `Complex.tDualityModuli`, `Complex.IsSelfDualModuli`,
  `Complex.narainEta`, `Complex.orbifoldChargeSigma1`, `Complex.orbifoldChargeSigma2`,
  `Complex.tDualityChargeSLTau`, `Complex.tDualityChargeSLRho`,
  `Complex.tDualityChargeMirror`, `Complex.tDualityChargeInvert`,
  `Complex.TorusBackground.generalizedMetric`,
  `Complex.TorusBackground.IsGeneralizedMetricInvariant`,
  `Complex.TorusBackground.transpose_generalizedMetric`,
  `Complex.TorusBackground.generalizedMetric_mul_narainEta_mul_generalizedMetric`,
  `Complex.TorusBackground.generalizedMetric_quadForm_pos`,
  `Complex.TorusBackground.shiftOrbifold_generalizedMetric`,
  `Complex.TorusBackground.ofModuli_I_generalizedMetric`,
  `Complex.TorusBackground.isGeneralizedMetricInvariant_ofModuli_I_iff`,
  `Complex.TorusBackground.ofModuli_mirror_generalizedMetric`,
  `Complex.TorusBackground.ofModuli_invert_generalizedMetric`,
  `Complex.TorusBackground.ofModuli_slTau_generalizedMetric`,
  `Complex.TorusBackground.ofModuli_slRho_generalizedMetric`.
-/

@[expose] public section

namespace Complex

open Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### Compact Boson Circle Spectrum and Tambara–Yamagami Fusion Ring $\mathrm{TY}(\mathbb{Z}_k)$
-/

/-- Chiral momentum pair $(p_L, p_R) = (n/R + wR, n/R - wR)$ of a $c=1$ compact boson primary
operator at compactification radius $R$. -/
noncomputable def circleMomentum (R : ℝ) (n w : ℤ) : ℝ × ℝ :=
  ((n : ℝ) / R + (w : ℝ) * R, (n : ℝ) / R - (w : ℝ) * R)

/-- Unfolding identity for `Complex.circleMomentum`. -/
theorem circleMomentum_def (R : ℝ) (n w : ℤ) :
    circleMomentum R n w = ((n : ℝ) / R + (w : ℝ) * R, (n : ℝ) / R - (w : ℝ) * R) := by rfl

@[simp]
theorem circleMomentum_fst (R : ℝ) (n w : ℤ) :
    (circleMomentum R n w).1 = (n : ℝ) / R + (w : ℝ) * R := by rfl

@[simp]
theorem circleMomentum_snd (R : ℝ) (n w : ℤ) :
    (circleMomentum R n w).2 = (n : ℝ) / R - (w : ℝ) * R := by rfl

/-- Compactification radius $(W / N) R$ of the $c=1$ compact boson orbifolded by the diagonal
shift subgroup $\mathbb{Z}_N \times \mathbb{Z}_W$. -/
noncomputable def circleOrbifoldRadius (N W : ℕ) (R : ℝ) : ℝ :=
  ((W : ℝ) / (N : ℝ)) * R

@[simp]
theorem circleOrbifoldRadius_apply (N W : ℕ) (R : ℝ) :
    circleOrbifoldRadius N W R = ((W : ℝ) / (N : ℝ)) * R := by rfl

/-- Self-duality condition $(W / N) R = 1 / R$ for a $c=1$ compact boson at radius $R > 0$
under the $\mathbb{Z}_N \times \mathbb{Z}_W$ shift orbifold and T-duality $R \mapsto 1/R$. -/
def IsCircleSelfDual (N W : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ 0 < N ∧ 0 < W ∧ circleOrbifoldRadius N W R = 1 / R

/-- Unfolding equivalence for `Complex.IsCircleSelfDual`. -/
theorem isCircleSelfDual_def (N W : ℕ) (R : ℝ) :
    IsCircleSelfDual N W R ↔ 0 < R ∧ 0 < N ∧ 0 < W ∧ circleOrbifoldRadius N W R = 1 / R := by rfl

/-- The $2 \times 2$ charge transformation matrix $\begin{pmatrix} 0 & k \\ 1/k & 0 \end{pmatrix}$
representing the action $(n, w) \mapsto (kw, n/k)$ of the $\mathbb{Z}_k$ duality defect. -/
noncomputable def circleDefectMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then k else if i = 1 ∧ j = 0 then 1 / k else 0

@[simp]
theorem circleDefectMatrix_apply (k : ℝ) (i j : Fin 2) :
    circleDefectMatrix k i j =
      if i = 0 ∧ j = 1 then k else if i = 1 ∧ j = 0 then 1 / k else 0 := by rfl

/-- Integral fusion algebra carrier $\mathbb{Z}[\mathbb{Z}_k] \oplus \mathbb{Z}\mathcal{D}$ for
the Tambara–Yamagami fusion rules of a $\mathbb{Z}_k$ duality defect. -/
@[ext]
structure TambaraYamagamiZ (k : ℕ) where
  /-- Coefficients of the invertible $\mathbb{Z}_k$ symmetry lines $\eta_a$. -/
  etaCoeff : ZMod k → ℤ
  /-- Coefficient of the non-invertible duality defect line $\mathcal{D}$. -/
  defectCoeff : ℤ

/-- Invertible symmetry generator $\eta_a$ ($a \in \mathbb{Z}/k\mathbb{Z}$) in
`Complex.TambaraYamagamiZ k`. -/
def tyEta {k : ℕ} (a : ZMod k) : TambaraYamagamiZ k where
  etaCoeff b := if b = a then 1 else 0
  defectCoeff := 0

/-- Duality defect generator $\mathcal{D}$ in `Complex.TambaraYamagamiZ k`. -/
def tyDefect (k : ℕ) : TambaraYamagamiZ k where
  etaCoeff _ := 0
  defectCoeff := 1

@[simp]
theorem tyEta_etaCoeff {k : ℕ} (a b : ZMod k) :
    (tyEta a).etaCoeff b = if b = a then 1 else 0 := by rfl

@[simp]
theorem tyEta_defectCoeff {k : ℕ} (a : ZMod k) :
    (tyEta a).defectCoeff = 0 := by rfl

@[simp]
theorem tyDefect_etaCoeff (k : ℕ) (a : ZMod k) : (tyDefect k).etaCoeff a = 0 := by rfl

@[simp]
theorem tyDefect_defectCoeff (k : ℕ) : (tyDefect k).defectCoeff = 1 := by rfl

/-- Pointwise additive group structure on `Complex.TambaraYamagamiZ k`. -/
instance instAddCommGroupTambaraYamagamiZ (k : ℕ) : AddCommGroup (TambaraYamagamiZ k) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.etaCoeff + y.etaCoeff, x.defectCoeff + y.defectCoeff⟩
  neg x := ⟨-x.etaCoeff, -x.defectCoeff⟩
  sub x y := ⟨x.etaCoeff - y.etaCoeff, x.defectCoeff - y.defectCoeff⟩
  nsmul n x := ⟨n • x.etaCoeff, n • x.defectCoeff⟩
  zsmul z x := ⟨z • x.etaCoeff, z • x.defectCoeff⟩
  add_assoc x y z := by ext a <;> exact add_assoc _ _ _
  zero_add x := by ext a <;> exact zero_add _
  add_zero x := by ext a <;> exact add_zero _
  nsmul_zero x := by ext a <;> exact zero_nsmul _
  nsmul_succ n x := by ext a <;> exact succ_nsmul _ _
  sub_eq_add_neg x y := by ext a <;> exact sub_eq_add_neg _ _
  zsmul_zero' x := by ext a <;> exact zero_zsmul _
  zsmul_succ' n x := by ext a <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' n x := by ext a <;> apply SubNegMonoid.zsmul_neg'
  neg_add_cancel x := by ext a <;> exact neg_add_cancel _
  add_comm x y := by ext a <;> exact add_comm _ _

@[simp]
theorem zero_etaCoeff {k : ℕ} (a : ZMod k) :
    (0 : TambaraYamagamiZ k).etaCoeff a = 0 := by rfl

@[simp]
theorem zero_defectCoeff {k : ℕ} : (0 : TambaraYamagamiZ k).defectCoeff = 0 := by rfl

@[simp]
theorem add_etaCoeff {k : ℕ} (x y : TambaraYamagamiZ k) (a : ZMod k) :
    (x + y).etaCoeff a = x.etaCoeff a + y.etaCoeff a := by rfl

@[simp]
theorem add_defectCoeff {k : ℕ} (x y : TambaraYamagamiZ k) :
    (x + y).defectCoeff = x.defectCoeff + y.defectCoeff := by rfl

@[simp]
theorem neg_etaCoeff {k : ℕ} (x : TambaraYamagamiZ k) (a : ZMod k) :
    (-x).etaCoeff a = -x.etaCoeff a := by rfl

@[simp]
theorem neg_defectCoeff {k : ℕ} (x : TambaraYamagamiZ k) :
    (-x).defectCoeff = -x.defectCoeff := by rfl

@[simp]
theorem sub_etaCoeff {k : ℕ} (x y : TambaraYamagamiZ k) (a : ZMod k) :
    (x - y).etaCoeff a = x.etaCoeff a - y.etaCoeff a := by rfl

@[simp]
theorem sub_defectCoeff {k : ℕ} (x y : TambaraYamagamiZ k) :
    (x - y).defectCoeff = x.defectCoeff - y.defectCoeff := by rfl

private theorem sum_etaCoeff {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TambaraYamagamiZ k)
    (a : ZMod k) : (∑ i ∈ s, f i).etaCoeff a = ∑ i ∈ s, (f i).etaCoeff a := by
  classical
  exact Finset.induction_on s (by simp) fun _ _ hi ih ↦ by
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_etaCoeff, ih]

private theorem sum_defectCoeff {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TambaraYamagamiZ k) :
    (∑ i ∈ s, f i).defectCoeff = ∑ i ∈ s, (f i).defectCoeff := by
  classical
  exact Finset.induction_on s (by simp) fun _ _ hi ih ↦ by
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_defectCoeff, ih]

/-- Multiplicative identity $\eta_0$ on `Complex.TambaraYamagamiZ k`. -/
instance instOneTambaraYamagamiZ (k : ℕ) : One (TambaraYamagamiZ k) where
  one := tyEta 0

/-- Fusion multiplication on `Complex.TambaraYamagamiZ k` for nonzero $k$. -/
instance instMulTambaraYamagamiZ (k : ℕ) [NeZero k] : Mul (TambaraYamagamiZ k) where
  mul x y :=
    { etaCoeff := fun c ↦
        (∑ a : ZMod k, x.etaCoeff a * y.etaCoeff (c - a)) + x.defectCoeff * y.defectCoeff
      defectCoeff :=
        (∑ a : ZMod k, x.etaCoeff a) * y.defectCoeff +
          x.defectCoeff * (∑ a : ZMod k, y.etaCoeff a) }

@[simp]
theorem mul_etaCoeff {k : ℕ} [NeZero k] (x y : TambaraYamagamiZ k) (c : ZMod k) :
    (x * y).etaCoeff c =
      (∑ a : ZMod k, x.etaCoeff a * y.etaCoeff (c - a)) + x.defectCoeff * y.defectCoeff := by rfl

@[simp]
theorem mul_defectCoeff {k : ℕ} [NeZero k] (x y : TambaraYamagamiZ k) :
    (x * y).defectCoeff =
      (∑ a : ZMod k, x.etaCoeff a) * y.defectCoeff +
        x.defectCoeff * (∑ a : ZMod k, y.etaCoeff a) := by rfl

private theorem sum_conv_zmod {k : ℕ} [NeZero k] (f g : ZMod k → ℤ) :
    (∑ c : ZMod k, ∑ a : ZMod k, f a * g (c - a)) =
      (∑ a : ZMod k, f a) * (∑ b : ZMod k, g b) := by
  rw [Finset.sum_comm]
  have hshift : ∀ a : ZMod k,
      (∑ c : ZMod k, f a * g (c - a)) = f a * (∑ b : ZMod k, g b) := fun a ↦ by
    rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp (Equiv.subRight a) g
  simp_rw [hshift, ← Finset.sum_mul]

private theorem ty_mul_comm {k : ℕ} [NeZero k] (x y : TambaraYamagamiZ k) : x * y = y * x := by
  ext c
  · simp only [mul_etaCoeff]; congr 1
    · rw [← Equiv.sum_comp (Equiv.subLeft c)]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Equiv.subLeft_apply, mul_comm]
    · ring
  · simp only [mul_defectCoeff]; ring

private theorem ty_one_mul {k : ℕ} [NeZero k] (x : TambaraYamagamiZ k) : 1 * x = x := by
  change tyEta 0 * x = x; ext c <;> simp [mul_etaCoeff, mul_defectCoeff]

private theorem ty_left_distrib {k : ℕ} [NeZero k] (x y z : TambaraYamagamiZ k) :
    x * (y + z) = x * y + x * z := by
  ext c
  · simp only [mul_etaCoeff, add_etaCoeff, add_defectCoeff, mul_add, Finset.sum_add_distrib]; ring
  · simp only [mul_defectCoeff, add_etaCoeff, add_defectCoeff, Finset.sum_add_distrib]; ring

private theorem ty_mul_assoc {k : ℕ} [NeZero k] (x y z : TambaraYamagamiZ k) :
    x * y * z = x * (y * z) := by
  ext c
  · simp only [mul_etaCoeff, mul_defectCoeff]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have hconv :
        (∑ b : ZMod k, ∑ a : ZMod k, x.etaCoeff a * y.etaCoeff (b - a) * z.etaCoeff (c - b)) =
          ∑ a : ZMod k, ∑ u : ZMod k,
            x.etaCoeff a * (y.etaCoeff u * z.etaCoeff (c - a - u)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      let e : ZMod k ≃ ZMod k :=
        ⟨fun u ↦ u + a, fun b ↦ b - a, fun u ↦ add_sub_cancel_right u a,
          fun b ↦ sub_add_cancel b a⟩
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [e, Equiv.coe_fn_mk]
      rw [add_sub_cancel_right, show c - (u + a) = c - a - u by abel, mul_assoc]
    have hz :
        (∑ b : ZMod k, x.defectCoeff * y.defectCoeff * z.etaCoeff (c - b)) =
          x.defectCoeff * y.defectCoeff * (∑ b : ZMod k, z.etaCoeff b) := by
      rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp (Equiv.subLeft c) z.etaCoeff
    rw [hconv, hz]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  · simp only [mul_defectCoeff, mul_etaCoeff, Finset.sum_add_distrib, sum_conv_zmod,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-- Commutative Tambara–Yamagami fusion ring structure on `Complex.TambaraYamagamiZ k`. -/
instance instCommRingTambaraYamagamiZ (k : ℕ) [NeZero k] : CommRing (TambaraYamagamiZ k) where
  __ := instAddCommGroupTambaraYamagamiZ k
  __ := instOneTambaraYamagamiZ k
  __ := instMulTambaraYamagamiZ k
  left_distrib x y z := by exact ty_left_distrib x y z
  right_distrib x y z := by rw [ty_mul_comm, ty_left_distrib, ty_mul_comm z x, ty_mul_comm z y]
  zero_mul x := by ext c <;> simp
  mul_zero x := by ext c <;> simp
  mul_assoc x y z := by exact ty_mul_assoc x y z
  one_mul x := by exact ty_one_mul x
  mul_one x := by rw [ty_mul_comm, ty_one_mul]
  mul_comm x y := by exact ty_mul_comm x y

/-- The trivial symmetry line $\eta_0$ is the multiplicative identity of
`Complex.TambaraYamagamiZ k`. -/
theorem tyEta_zero_eq_one {k : ℕ} : tyEta (0 : ZMod k) = 1 := by rfl

/-- Invertible $\mathbb{Z}_k$ symmetry lines multiply by $\eta_a \eta_b = \eta_{a + b}$. -/
@[simp]
theorem tyEta_mul_tyEta {k : ℕ} [NeZero k] (a b : ZMod k) :
    tyEta a * tyEta b = tyEta (a + b) := by
  ext c
  · simp only [mul_etaCoeff, tyEta_etaCoeff, tyEta_defectCoeff, mul_zero, add_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_iff_eq_add,
      add_comm b a]
  · simp

/-- Absorptive fusion rule $\eta_a \mathcal{D} = \mathcal{D}$ in `Complex.TambaraYamagamiZ k`. -/
@[simp]
theorem tyEta_mul_tyDefect {k : ℕ} [NeZero k] (a : ZMod k) :
    tyEta a * tyDefect k = tyDefect k := by ext c <;> simp

/-- Absorptive fusion rule $\mathcal{D} \eta_a = \mathcal{D}$ in `Complex.TambaraYamagamiZ k`. -/
@[simp]
theorem tyDefect_mul_tyEta {k : ℕ} [NeZero k] (a : ZMod k) :
    tyDefect k * tyEta a = tyDefect k := by rw [mul_comm, tyEta_mul_tyDefect]

/-- Self-fusion rule $\mathcal{D}^2 = \sum_{a \in \mathbb{Z}_k} \eta_a$ in
`Complex.TambaraYamagamiZ k`. -/
theorem tyDefect_mul_tyDefect (k : ℕ) [NeZero k] :
    tyDefect k * tyDefect k = ∑ a : ZMod k, tyEta a := by
  ext c <;> simp [sum_etaCoeff, sum_defectCoeff]

/-- For $k \ge 2$, the duality defect $\mathcal{D}$ has no multiplicative inverse in
`Complex.TambaraYamagamiZ k`. -/
theorem not_isUnit_tyDefect {k : ℕ} [NeZero k] (hk : 2 ≤ k) : ¬ IsUnit (tyDefect k) := by
  rintro ⟨u, hu⟩
  have hmul : tyDefect k * ((u⁻¹ : Units (TambaraYamagamiZ k)) : TambaraYamagamiZ k) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  have h0 := congr_arg (fun z : TambaraYamagamiZ k ↦ z.etaCoeff 0) hmul
  have h1 := congr_arg (fun z : TambaraYamagamiZ k ↦ z.etaCoeff 1) hmul
  have hne : (1 : ZMod k) ≠ 0 := by
    have : Fact (1 < k) := ⟨by omega⟩
    exact one_ne_zero
  simp only [mul_etaCoeff, tyDefect_etaCoeff, zero_mul, Finset.sum_const_zero, zero_add,
    tyDefect_defectCoeff, one_mul, ← tyEta_zero_eq_one, tyEta_etaCoeff, ↓reduceIte, hne] at h0 h1
  omega

/-- Ising Kramers–Wannier self-fusion rule $\sigma^2 = 1 + \epsilon$ in
`Complex.TambaraYamagamiZ 2`. -/
theorem tyDefect_two_mul_self : tyDefect 2 * tyDefect 2 = 1 + tyEta (1 : ZMod 2) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [tyDefect_mul_tyDefect, huniv, Finset.sum_pair (by decide), tyEta_zero_eq_one]

/-- Spin-flip involution rule $\epsilon^2 = 1$ in `Complex.TambaraYamagamiZ 2`. -/
theorem tyEta_two_one_mul_self : tyEta (1 : ZMod 2) * tyEta (1 : ZMod 2) = 1 := by
  rw [tyEta_mul_tyEta, show (1 : ZMod 2) + 1 = 0 by decide, tyEta_zero_eq_one]

/-! ### Two-Torus Backgrounds $(\Lambda, B)$, Moduli $(\tau, \rho)$, and Shift Orbifolds -/

/-- Target-space data $(\Lambda, B)$ of a $c=2$ compact boson background on the toroidal branch:
a basis matrix $\Lambda \in \mathrm{GL}_2(\mathbb{R})$ of the compactification torus together with
an antisymmetric $2 \times 2$ Kalb–Ramond matrix $B$. -/
@[ext]
structure TorusBackground where
  /-- Generating $2 \times 2$ lattice basis matrix $\Lambda \in \mathrm{GL}_2(\mathbb{R})$. -/
  lattice : GL (Fin 2) ℝ
  /-- Antisymmetric $2 \times 2$ Kalb–Ramond tensor $B$ on the target torus. -/
  bField : Matrix (Fin 2) (Fin 2) ℝ
  /-- Skew-symmetry $B^{\top} = -B$ of the Kalb–Ramond field. -/
  transpose_bField : bField.transpose = -bField

/-- Torus metric (Gram matrix) $G = \Lambda^{\top} \Lambda$ associated to a
`Complex.TorusBackground`. -/
def TorusBackground.gramMatrix (T : TorusBackground) : Matrix (Fin 2) (Fin 2) ℝ :=
  T.lattice.val.transpose * T.lattice.val

/-- Unfolding identity for `Complex.TorusBackground.gramMatrix`. -/
theorem TorusBackground.gramMatrix_def (T : TorusBackground) :
    T.gramMatrix = T.lattice.val.transpose * T.lattice.val := by rfl

/-- Pullback antisymmetric matrix $\Lambda^{\top} B \Lambda$ in lattice coordinates. -/
def TorusBackground.pullbackBField (T : TorusBackground) : Matrix (Fin 2) (Fin 2) ℝ :=
  T.lattice.val.transpose * T.bField * T.lattice.val

/-- Unfolding identity for `Complex.TorusBackground.pullbackBField`. -/
theorem TorusBackground.pullbackBField_def (T : TorusBackground) :
    T.pullbackBField = T.lattice.val.transpose * T.bField * T.lattice.val := by rfl

/-- Off-diagonal antisymmetric flux parameter $b = (\Lambda^{\top} B \Lambda)_{01}$. -/
def TorusBackground.bFlux (T : TorusBackground) : ℝ :=
  T.pullbackBField 0 1

@[simp]
theorem TorusBackground.bFlux_apply (T : TorusBackground) :
    T.bFlux = T.pullbackBField 0 1 := by rfl

/-- The Gram matrix $G = \Lambda^{\top} \Lambda$ is symmetric. -/
theorem TorusBackground.transpose_gramMatrix (T : TorusBackground) :
    T.gramMatrix.transpose = T.gramMatrix := by
  rw [TorusBackground.gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The pullback Kalb–Ramond matrix $\Lambda^{\top} B \Lambda$ is skew-symmetric. -/
theorem TorusBackground.transpose_pullbackBField (T : TorusBackground) :
    T.pullbackBField.transpose = -T.pullbackBField := by
  rw [TorusBackground.pullbackBField_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, T.transpose_bField]
  simp [Matrix.mul_assoc]

/-- The $2 \times 2$ antisymmetric pullback matrix $\Lambda^{\top} B \Lambda$ has entries
$\begin{pmatrix} 0 & b \\ -b & 0 \end{pmatrix}$ where $b = (\Lambda^{\top} B \Lambda)_{01}$. -/
theorem TorusBackground.pullbackBField_apply_fin_two (T : TorusBackground) (i j : Fin 2) :
    T.pullbackBField i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => T.bFlux
      | 1, 0 => -T.bFlux
      | 1, 1 => 0 := by
  have h00 : T.pullbackBField 0 0 = 0 := by
    have h := congr_fun (congr_fun T.transpose_pullbackBField 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  have h10 : T.pullbackBField 1 0 = -T.bFlux := by
    have h := congr_fun (congr_fun T.transpose_pullbackBField 0) 1
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, TorusBackground.bFlux_apply] using h
  have h11 : T.pullbackBField 1 1 = 0 := by
    have h := congr_fun (congr_fun T.transpose_pullbackBField 1) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  fin_cases i <;> fin_cases j <;> simp [TorusBackground.bFlux_apply, h00, h10, h11]

/-- The Gram determinant equals $(\det \Lambda)^2$. -/
theorem TorusBackground.det_gramMatrix (T : TorusBackground) :
    T.gramMatrix.det = T.lattice.val.det ^ 2 := by
  simp [TorusBackground.gramMatrix, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Positive-definiteness of $\det G$ for any `Complex.TorusBackground`. -/
theorem TorusBackground.det_gramMatrix_pos (T : TorusBackground) :
    0 < T.gramMatrix.det := by
  rw [T.det_gramMatrix]
  exact sq_pos_of_ne_zero (Matrix.isUnit_iff_isUnit_det _ |>.mp T.lattice.isUnit).ne_zero

/-- Strict positivity of the top-left Gram entry $G_{00} > 0$. -/
theorem TorusBackground.gramMatrix_zero_zero_pos (T : TorusBackground) :
    0 < T.gramMatrix 0 0 := by
  have hdet : T.lattice.val.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp T.lattice.isUnit).ne_zero
  have hcol : T.lattice.val 0 0 ≠ 0 ∨ T.lattice.val 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have hsum : T.gramMatrix 0 0 = T.lattice.val 0 0 ^ 2 + T.lattice.val 1 0 ^ 2 := by
    simp [TorusBackground.gramMatrix, Matrix.mul_apply, sq]
  rw [hsum]
  rcases hcol with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Complex structure modulus $\tau = \frac{G_{01}}{G_{00}} + i \frac{\sqrt{\det G}}{G_{00}} \in
\mathbb{H}$ of a $c=2$ torus background. -/
noncomputable def TorusBackground.complexModulus (T : TorusBackground) : ℍ :=
  ⟨((T.gramMatrix 0 1 / T.gramMatrix 0 0 : ℝ) : ℂ) +
      ((Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 : ℝ) : ℂ) * Complex.I, by
    simp [div_pos (Real.sqrt_pos.mpr T.det_gramMatrix_pos) T.gramMatrix_zero_zero_pos]⟩

/-- Kähler modulus $\rho = b + i \sqrt{\det G} \in \mathbb{H}$ of a $c=2$ torus background. -/
noncomputable def TorusBackground.kahlerModulus (T : TorusBackground) : ℍ :=
  ⟨(T.bFlux : ℂ) + (Real.sqrt T.gramMatrix.det : ℂ) * Complex.I, by
    simp [Real.sqrt_pos.mpr T.det_gramMatrix_pos]⟩

@[simp]
theorem TorusBackground.complexModulus_re (T : TorusBackground) :
    T.complexModulus.re = T.gramMatrix 0 1 / T.gramMatrix 0 0 := by
  simp [TorusBackground.complexModulus, UpperHalfPlane.re]

@[simp]
theorem TorusBackground.complexModulus_im (T : TorusBackground) :
    T.complexModulus.im = Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 := by
  simp [TorusBackground.complexModulus, UpperHalfPlane.im]

@[simp]
theorem TorusBackground.kahlerModulus_re (T : TorusBackground) :
    T.kahlerModulus.re = T.bFlux := by
  simp [TorusBackground.kahlerModulus, UpperHalfPlane.re]

@[simp]
theorem TorusBackground.kahlerModulus_im (T : TorusBackground) :
    T.kahlerModulus.im = Real.sqrt T.gramMatrix.det := by
  simp [TorusBackground.kahlerModulus, UpperHalfPlane.im]

/-- Complex coercion of `Complex.TorusBackground.complexModulus`. -/
theorem TorusBackground.coe_complexModulus (T : TorusBackground) :
    (T.complexModulus : ℂ) =
      ((T.gramMatrix 0 1 / T.gramMatrix 0 0 : ℝ) : ℂ) +
        ((Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 : ℝ) : ℂ) * Complex.I := by rfl

/-- Complex coercion of `Complex.TorusBackground.kahlerModulus`. -/
theorem TorusBackground.coe_kahlerModulus (T : TorusBackground) :
    (T.kahlerModulus : ℂ) =
      (T.bFlux : ℂ) + (Real.sqrt T.gramMatrix.det : ℂ) * Complex.I := by rfl

/-- Canonical target-torus background $(\Lambda, B)$ realizing $(\tau, \rho) \in \mathbb{H}^2$. -/
noncomputable def TorusBackground.ofModuli (τ ρ : ℍ) : TorusBackground where
  lattice :=
    { val := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => Real.sqrt (ρ.im / τ.im)
        | 0, 1 => Real.sqrt (ρ.im / τ.im) * τ.re
        | 1, 0 => 0
        | 1, 1 => Real.sqrt (ρ.im / τ.im) * τ.im
      inv := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / Real.sqrt (ρ.im / τ.im)
        | 0, 1 => -τ.re / (Real.sqrt (ρ.im / τ.im) * τ.im)
        | 1, 0 => 0
        | 1, 1 => 1 / (Real.sqrt (ρ.im / τ.im) * τ.im)
      val_inv := by
        have hs : Real.sqrt (ρ.im / τ.im) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos ρ.im_pos τ.im_pos)).ne'
        have hτ : τ.im ≠ 0 := τ.im_ne_zero
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp; ring
      inv_val := by
        have hs : Real.sqrt (ρ.im / τ.im) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos ρ.im_pos τ.im_pos)).ne'
        have hτ : τ.im ≠ 0 := τ.im_ne_zero
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp; ring }
  bField := Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ρ.re / ρ.im
    | 1, 0 => -(ρ.re / ρ.im)
    | _, _ => 0
  transpose_bField := by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem TorusBackground.ofModuli_lattice_val (τ ρ : ℍ) (i j : Fin 2) :
    (TorusBackground.ofModuli τ ρ).lattice.val i j = match i, j with
      | 0, 0 => Real.sqrt (ρ.im / τ.im)
      | 0, 1 => Real.sqrt (ρ.im / τ.im) * τ.re
      | 1, 0 => 0
      | 1, 1 => Real.sqrt (ρ.im / τ.im) * τ.im := by rfl

@[simp]
theorem TorusBackground.ofModuli_bField (τ ρ : ℍ) (i j : Fin 2) :
    (TorusBackground.ofModuli τ ρ).bField i j = match i, j with
      | 0, 1 => ρ.re / ρ.im
      | 1, 0 => -(ρ.re / ρ.im)
      | _, _ => 0 := by rfl

private theorem ofModuli_gramMatrix_zero_zero (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).gramMatrix 0 0 = ρ.im / τ.im := by
  rw [TorusBackground.gramMatrix_def]
  simp [Matrix.mul_apply, ← sq, Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le)]

private theorem ofModuli_gramMatrix_zero_one (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).gramMatrix 0 1 = (ρ.im / τ.im) * τ.re := by
  rw [TorusBackground.gramMatrix_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    TorusBackground.ofModuli_lattice_val]
  rw [← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le)]; ring

private theorem ofModuli_sqrt_det_gramMatrix (τ ρ : ℍ) :
    Real.sqrt (TorusBackground.ofModuli τ ρ).gramMatrix.det = ρ.im := by
  have hdet : (TorusBackground.ofModuli τ ρ).lattice.val.det = ρ.im := by
    simp only [Matrix.det_fin_two, TorusBackground.ofModuli_lattice_val, mul_zero, sub_zero]
    rw [← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le),
      div_mul_cancel₀ _ τ.im_ne_zero]
  rw [TorusBackground.det_gramMatrix, hdet, Real.sqrt_sq ρ.im_pos.le]

private theorem ofModuli_bFlux (τ ρ : ℍ) : (TorusBackground.ofModuli τ ρ).bFlux = ρ.re := by
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  rw [TorusBackground.bFlux_apply, TorusBackground.pullbackBField_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    TorusBackground.ofModuli_lattice_val, TorusBackground.ofModuli_bField, mul_zero, zero_mul,
    add_zero, zero_add]
  rw [show Real.sqrt (ρ.im / τ.im) * (ρ.re / ρ.im) * (Real.sqrt (ρ.im / τ.im) * τ.im) =
    Real.sqrt (ρ.im / τ.im) ^ 2 * τ.im * (ρ.re / ρ.im) by ring,
    Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le)]
  field_simp

/-- Complex structure modulus of `Complex.TorusBackground.ofModuli τ ρ` is $\tau$. -/
@[simp]
theorem TorusBackground.ofModuli_complexModulus (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).complexModulus = τ := by
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  apply UpperHalfPlane.ext_re_im
  · rw [TorusBackground.complexModulus_re, ofModuli_gramMatrix_zero_one,
      ofModuli_gramMatrix_zero_zero]; field_simp
  · rw [TorusBackground.complexModulus_im, ofModuli_sqrt_det_gramMatrix,
      ofModuli_gramMatrix_zero_zero]; field_simp

/-- Kähler modulus of `Complex.TorusBackground.ofModuli τ ρ` is $\rho$. -/
@[simp]
theorem TorusBackground.ofModuli_kahlerModulus (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).kahlerModulus = ρ := by
  apply UpperHalfPlane.ext_re_im
  · rw [TorusBackground.kahlerModulus_re, ofModuli_bFlux]
  · rw [TorusBackground.kahlerModulus_im, ofModuli_sqrt_det_gramMatrix]

/-- Every moduli pair $(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$ arises from a
`Complex.TorusBackground`. -/
theorem moduli_surjective :
    Function.Surjective (fun T : TorusBackground ↦ (T.complexModulus, T.kahlerModulus)) :=
  fun ⟨τ, ρ⟩ ↦ ⟨TorusBackground.ofModuli τ ρ, by simp⟩

/-- Diagonal $2 \times 2$ lattice column-scaling matrix
$\mathrm{diag}(W_1/N_1, W_2/N_2) \in \mathrm{GL}_2(\mathbb{R})$ induced by the shift orbifold
$\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2} \times \mathbb{Z}_{W_1} \times \mathbb{Z}_{W_2}$. -/
noncomputable def orbifoldColumnScale (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) : GL (Fin 2) ℝ where
  val := Matrix.diagonal ![(W₁ : ℝ) / (N₁ : ℝ), (W₂ : ℝ) / (N₂ : ℝ)]
  inv := Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), (N₂ : ℝ) / (W₂ : ℝ)]
  val_inv := by
    have hN₁0 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    have hN₂0 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    have hW₁0 : (W₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₁.ne'
    have hW₂0 : (W₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₂.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  inv_val := by
    have hN₁0 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    have hN₂0 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    have hW₁0 : (W₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₁.ne'
    have hW₂0 : (W₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₂.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

@[simp]
theorem orbifoldColumnScale_val (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).val =
      Matrix.diagonal ![(W₁ : ℝ) / (N₁ : ℝ), (W₂ : ℝ) / (N₂ : ℝ)] := by rfl

/-- Inverse matrix of `Complex.orbifoldColumnScale`. -/
theorem orbifoldColumnScale_inv (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).inv =
      Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), (N₂ : ℝ) / (W₂ : ℝ)] := by rfl

/-- Orbifolded torus background $\mathcal{T}'$ obtained from $\mathcal{T}$ by scaling the two
basis columns of $\Lambda$ by $W_1/N_1$ and $W_2/N_2$ while keeping the target-space field $B$
fixed. -/
noncomputable def TorusBackground.shiftOrbifold (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) : TorusBackground where
  lattice := T.lattice * orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  bField := T.bField
  transpose_bField := T.transpose_bField

@[simp]
theorem TorusBackground.shiftOrbifold_lattice (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).lattice =
      T.lattice * orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ := by rfl

@[simp]
theorem TorusBackground.shiftOrbifold_bField (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).bField = T.bField := by rfl

/-! ### T-Duality Moduli Actions, $\mathrm{O}(2,2;\mathbb{Z})$ Charges, and Generalized Metric -/

/-- Moduli-space orbifold action $(\tau, \rho) \mapsto \left(\frac{N_1 W_2}{N_2 W_1}\tau,
\frac{W_1 W_2}{N_1 N_2}\rho\right)$ on $\mathbb{H} \times \mathbb{H}$. -/
noncomputable def orbifoldModuli (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) : ℍ × ℍ :=
  ((⟨((N₁ : ℝ) * (W₂ : ℝ)) / ((N₂ : ℝ) * (W₁ : ℝ)),
      div_pos (mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hW₂))
        (mul_pos (Nat.cast_pos.mpr hN₂) (Nat.cast_pos.mpr hW₁))⟩ : {x : ℝ // 0 < x}) • τρ.1,
   (⟨((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)),
      div_pos (mul_pos (Nat.cast_pos.mpr hW₁) (Nat.cast_pos.mpr hW₂))
        (mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂))⟩ : {x : ℝ // 0 < x}) • τρ.2)

@[simp]
theorem coe_orbifoldModuli_fst (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    (((orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ).1 : ℍ) : ℂ) =
      ((((N₁ : ℝ) * (W₂ : ℝ)) / ((N₂ : ℝ) * (W₁ : ℝ)) : ℝ) : ℂ) * (τρ.1 : ℂ) := by
  simp [orbifoldModuli, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]

@[simp]
theorem coe_orbifoldModuli_snd (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    (((orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ).2 : ℍ) : ℂ) =
      ((((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) * (τρ.2 : ℂ) := by
  simp [orbifoldModuli, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]

/-- Mirror symmetry involution $\mathbb{Z}_2^M : (\tau, \rho) \mapsto (\rho, \tau)$ on
$\mathbb{H} \times \mathbb{H}$. -/
def mirrorModuli (τρ : ℍ × ℍ) : ℍ × ℍ := (τρ.2, τρ.1)

/-- Unfolding identity for `Complex.mirrorModuli`. -/
theorem mirrorModuli_def (τρ : ℍ × ℍ) : mirrorModuli τρ = (τρ.2, τρ.1) := by rfl

/-- Spacetime inversion involution $\mathbb{Z}_2^I : (\tau, \rho) \mapsto
(-\bar{\tau}, -\bar{\rho})$ on $\mathbb{H} \times \mathbb{H}$ via `UpperHalfPlane.J`. -/
noncomputable def invertModuli (τρ : ℍ × ℍ) : ℍ × ℍ :=
  (UpperHalfPlane.J • τρ.1, UpperHalfPlane.J • τρ.2)

/-- Unfolding identity for `Complex.invertModuli`. -/
theorem invertModuli_def (τρ : ℍ × ℍ) :
    invertModuli τρ = (UpperHalfPlane.J • τρ.1, UpperHalfPlane.J • τρ.2) := by rfl

@[simp]
theorem mirrorModuli_fst (τρ : ℍ × ℍ) : (mirrorModuli τρ).1 = τρ.2 := by rfl

@[simp]
theorem mirrorModuli_snd (τρ : ℍ × ℍ) : (mirrorModuli τρ).2 = τρ.1 := by rfl

@[simp]
theorem invertModuli_fst (τρ : ℍ × ℍ) : (invertModuli τρ).1 = UpperHalfPlane.J • τρ.1 := by rfl

@[simp]
theorem invertModuli_snd (τρ : ℍ × ℍ) : (invertModuli τρ).2 = UpperHalfPlane.J • τρ.2 := by rfl

/-- Complex coercion of the first component of `Complex.invertModuli`. -/
theorem coe_invertModuli_fst (τρ : ℍ × ℍ) :
    (((invertModuli τρ).1 : ℍ) : ℂ) = -starRingEnd ℂ (τρ.1 : ℂ) :=
  UpperHalfPlane.coe_J_smul τρ.1

/-- Complex coercion of the second component of `Complex.invertModuli`. -/
theorem coe_invertModuli_snd (τρ : ℍ × ℍ) :
    (((invertModuli τρ).2 : ℍ) : ℂ) = -starRingEnd ℂ (τρ.2 : ℂ) :=
  UpperHalfPlane.coe_J_smul τρ.2

/-- Action of $(m, i) \in \mathbb{Z}_2^M \times \mathbb{Z}_2^I$ (indexed by `Fin 2 × Fin 2`) on
$(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$. -/
noncomputable def applyZ2Moduli (m i : Fin 2) (τρ : ℍ × ℍ) : ℍ × ℍ :=
  let τρ₁ := if m = 1 then mirrorModuli τρ else τρ
  if i = 1 then invertModuli τρ₁ else τρ₁

@[simp]
theorem applyZ2Moduli_zero_zero (τρ : ℍ × ℍ) : applyZ2Moduli 0 0 τρ = τρ := by rfl

@[simp]
theorem applyZ2Moduli_one_zero (τρ : ℍ × ℍ) : applyZ2Moduli 1 0 τρ = mirrorModuli τρ := by rfl

@[simp]
theorem applyZ2Moduli_zero_one (τρ : ℍ × ℍ) : applyZ2Moduli 0 1 τρ = invertModuli τρ := by rfl

@[simp]
theorem applyZ2Moduli_one_one (τρ : ℍ × ℍ) :
    applyZ2Moduli 1 1 τρ = invertModuli (mirrorModuli τρ) := by rfl

/-- Combined T-duality transformation of type $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ applying
$(g_1, g_2) \in \mathrm{SL}(2, \mathbb{Z})^2$ after `applyZ2Moduli m i` on $(\tau, \rho)$. -/
noncomputable def tDualityModuli (m i : Fin 2) (g₁ g₂ : SL(2, ℤ)) (τρ : ℍ × ℍ) : ℍ × ℍ :=
  let z := applyZ2Moduli m i τρ
  (g₁ • z.1, g₂ • z.2)

@[simp]
theorem tDualityModuli_apply (m i : Fin 2) (g₁ g₂ : SL(2, ℤ)) (τρ : ℍ × ℍ) :
    tDualityModuli m i g₁ g₂ τρ =
      (g₁ • (applyZ2Moduli m i τρ).1, g₂ • (applyZ2Moduli m i τρ).2) := by rfl

/-- Self-duality of moduli $(\tau, \rho) \in \mathbb{H}^2$ under the diagonal shift orbifold
$\mathbb{Z}_{N_1} \times \mathbb{Z}_{N_2} \times \mathbb{Z}_{W_1} \times \mathbb{Z}_{W_2}$ and a
T-duality of type $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$. -/
def IsSelfDualModuli (m i : Fin 2) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) : Prop :=
  ∃ g₁ g₂ : SL(2, ℤ),
    orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ = tDualityModuli m i g₁ g₂ τρ

@[simp]
theorem isSelfDualModuli_iff (m i : Fin 2) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    IsSelfDualModuli m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ ↔
      ∃ g₁ g₂ : SL(2, ℤ),
        orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ = tDualityModuli m i g₁ g₂ τρ := by rfl

/-- Split-signature $(2, 2)$ Narain pairing matrix $\eta = \begin{pmatrix} 0 & I_2 \\ I_2 & 0
\end{pmatrix}$ on $(n_1, n_2, w_1, w_2) \in \mathbb{Z}^4$. -/
def narainEta : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => 1
    | 3, 1 => 1
    | _, _ => 0

@[simp]
theorem narainEta_apply (i j : Fin 4) :
    narainEta i j =
      match i, j with
      | 0, 2 => 1
      | 1, 3 => 1
      | 2, 0 => 1
      | 3, 1 => 1
      | _, _ => 0 := by rfl

/-- Diagonal charge-scaling matrix $\sigma_{N_1, W_1} = \mathrm{diag}(N_1/W_1, 1, W_1/N_1, 1)$. -/
noncomputable def orbifoldChargeSigma1 (N₁ W₁ : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), 1, (W₁ : ℝ) / (N₁ : ℝ), 1]

@[simp]
theorem orbifoldChargeSigma1_apply (N₁ W₁ : ℕ) :
    orbifoldChargeSigma1 N₁ W₁ =
      Matrix.diagonal ![(N₁ : ℝ) / (W₁ : ℝ), 1, (W₁ : ℝ) / (N₁ : ℝ), 1] := by rfl

/-- Diagonal charge-scaling matrix
$\tilde{\sigma}_{N_2, W_2} = \mathrm{diag}(1, N_2/W_2, 1, W_2/N_2)$. -/
noncomputable def orbifoldChargeSigma2 (N₂ W₂ : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, (N₂ : ℝ) / (W₂ : ℝ), 1, (W₂ : ℝ) / (N₂ : ℝ)]

@[simp]
theorem orbifoldChargeSigma2_apply (N₂ W₂ : ℕ) :
    orbifoldChargeSigma2 N₂ W₂ =
      Matrix.diagonal ![1, (N₂ : ℝ) / (W₂ : ℝ), 1, (W₂ : ℝ) / (N₂ : ℝ)] := by rfl

/-- $4 \times 4$ $\mathrm{O}(2,2;\mathbb{Z})$ charge representation of
$\mathrm{SL}(2,\mathbb{Z})_\tau$. -/
def tDualityChargeSLTau (g : SL(2, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => g 0 0
    | 0, 1 => -g 0 1
    | 1, 0 => -g 1 0
    | 1, 1 => g 1 1
    | 2, 2 => g 1 1
    | 2, 3 => g 1 0
    | 3, 2 => g 0 1
    | 3, 3 => g 0 0
    | _, _ => 0

@[simp]
theorem tDualityChargeSLTau_apply (g : SL(2, ℤ)) (i j : Fin 4) :
    tDualityChargeSLTau g i j =
      match i, j with
      | 0, 0 => g 0 0
      | 0, 1 => -g 0 1
      | 1, 0 => -g 1 0
      | 1, 1 => g 1 1
      | 2, 2 => g 1 1
      | 2, 3 => g 1 0
      | 3, 2 => g 0 1
      | 3, 3 => g 0 0
      | _, _ => 0 := by rfl

/-- $4 \times 4$ $\mathrm{O}(2,2;\mathbb{Z})$ charge representation of
$\mathrm{SL}(2,\mathbb{Z})_\rho$. -/
def tDualityChargeSLRho (g' : SL(2, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => g' 1 1
    | 0, 3 => g' 1 0
    | 1, 1 => g' 1 1
    | 1, 2 => -g' 1 0
    | 2, 1 => -g' 0 1
    | 2, 2 => g' 0 0
    | 3, 0 => g' 0 1
    | 3, 3 => g' 0 0
    | _, _ => 0

@[simp]
theorem tDualityChargeSLRho_apply (g' : SL(2, ℤ)) (i j : Fin 4) :
    tDualityChargeSLRho g' i j =
      match i, j with
      | 0, 0 => g' 1 1
      | 0, 3 => g' 1 0
      | 1, 1 => g' 1 1
      | 1, 2 => -g' 1 0
      | 2, 1 => -g' 0 1
      | 2, 2 => g' 0 0
      | 3, 0 => g' 0 1
      | 3, 3 => g' 0 0
      | _, _ => 0 := by rfl

/-- $4 \times 4$ mirror symmetry matrix $M \in \mathrm{O}(2,2;\mathbb{Z})$ swapping $n_1$ and
$w_1$. -/
def tDualityChargeMirror : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | 3, 3 => 1
    | _, _ => 0

@[simp]
theorem tDualityChargeMirror_apply (i j : Fin 4) :
    tDualityChargeMirror i j =
      match i, j with
      | 0, 2 => 1
      | 1, 1 => 1
      | 2, 0 => 1
      | 3, 3 => 1
      | _, _ => 0 := by rfl

/-- $4 \times 4$ spacetime inversion matrix $I = \mathrm{diag}(-1, 1, -1, 1) \in
\mathrm{O}(2,2;\mathbb{Z})$. -/
def tDualityChargeInvert : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![-1, 1, -1, 1]

@[simp]
theorem tDualityChargeInvert_def :
    tDualityChargeInvert = Matrix.diagonal ![-1, 1, -1, 1] := by rfl

/-- Generalized $4 \times 4$ Narain metric
$\mathcal{G} = \begin{pmatrix} G^{-1} & G^{-1} \widetilde{B} \\
-\widetilde{B} G^{-1} & G - \widetilde{B} G^{-1} \widetilde{B} \end{pmatrix}$ indexed on `Fin 4`,
where $G = \Lambda^{\top}\Lambda$ and $\widetilde{B} = \Lambda^{\top} B \Lambda$. -/
noncomputable def TorusBackground.generalizedMetric (T : TorusBackground) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let G := T.gramMatrix
  let B := T.pullbackBField
  (Matrix.fromBlocks G⁻¹ (G⁻¹ * B) (-B * G⁻¹) (G - B * G⁻¹ * B)).submatrix
    (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm

/-- Unfolding identity for `Complex.TorusBackground.generalizedMetric`. -/
theorem TorusBackground.generalizedMetric_def (T : TorusBackground) :
    T.generalizedMetric =
      (Matrix.fromBlocks T.gramMatrix⁻¹ (T.gramMatrix⁻¹ * T.pullbackBField)
          (-T.pullbackBField * T.gramMatrix⁻¹)
          (T.gramMatrix - T.pullbackBField * T.gramMatrix⁻¹ * T.pullbackBField)).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by rfl

/-- Matrix self-duality (isometry) condition $\mathcal{G} = M^{\top} \mathcal{G} M$ for
invertible $M \in \mathrm{GL}_4(\mathbb{R})$. -/
def TorusBackground.IsGeneralizedMetricInvariant (T : TorusBackground)
    (M : GL (Fin 4) ℝ) : Prop :=
  T.generalizedMetric = M.val.transpose * T.generalizedMetric * M.val

@[simp]
theorem TorusBackground.isGeneralizedMetricInvariant_iff (T : TorusBackground)
    (M : GL (Fin 4) ℝ) :
    T.IsGeneralizedMetricInvariant M ↔
      T.generalizedMetric = M.val.transpose * T.generalizedMetric * M.val := by rfl

/-- The $4 \times 4$ generalized metric $\mathcal{G}$ of any `Complex.TorusBackground` is
symmetric. -/
theorem TorusBackground.transpose_generalizedMetric (T : TorusBackground) :
    T.generalizedMetric.transpose = T.generalizedMetric := by
  have hGinv : T.gramMatrix⁻¹.transpose = T.gramMatrix⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, T.transpose_gramMatrix]
  rw [TorusBackground.generalizedMetric_def, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, hGinv, Matrix.transpose_sub, T.transpose_gramMatrix]
  simp [Matrix.transpose_mul, T.transpose_pullbackBField, hGinv, Matrix.mul_assoc]

private theorem TorusBackground.gramMatrix_inv_eq (T : TorusBackground) :
    T.gramMatrix⁻¹ = T.lattice.inv * T.lattice.inv.transpose := by
  have hdet : IsUnit T.gramMatrix.det := isUnit_iff_ne_zero.mpr T.det_gramMatrix_pos.ne'
  have hmul : T.gramMatrix * (T.lattice.inv * T.lattice.inv.transpose) = 1 := by
    rw [TorusBackground.gramMatrix_def]
    calc
      T.lattice.val.transpose * T.lattice.val * (T.lattice.inv * T.lattice.inv.transpose)
          = T.lattice.val.transpose * (T.lattice.val * T.lattice.inv) *
              T.lattice.inv.transpose := by simp only [Matrix.mul_assoc]
      _ = T.lattice.val.transpose * T.lattice.inv.transpose := by
            rw [T.lattice.val_inv, Matrix.mul_one]
      _ = (T.lattice.inv * T.lattice.val).transpose := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [T.lattice.inv_val, Matrix.transpose_one]
  calc
    T.gramMatrix⁻¹ = T.gramMatrix⁻¹ * (T.gramMatrix * (T.lattice.inv * T.lattice.inv.transpose)) :=
      by rw [hmul, Matrix.mul_one]
    _ = (T.gramMatrix⁻¹ * T.gramMatrix) * (T.lattice.inv * T.lattice.inv.transpose) := by
          rw [Matrix.mul_assoc]
    _ = T.lattice.inv * T.lattice.inv.transpose := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private theorem submatrix_mul_submatrix {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m m ℝ) (e : n ≃ m) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun k ↦ A (e i) k * B k (e j)

/-- The $4 \times 4$ Narain generalized metric lies in $\mathrm{O}(2, 2; \mathbb{R})$:
$\mathcal{G} \eta \mathcal{G} = \eta$. -/
theorem TorusBackground.generalizedMetric_mul_narainEta_mul_generalizedMetric
    (T : TorusBackground) :
    T.generalizedMetric * narainEta.map (Int.cast : ℤ → ℝ) * T.generalizedMetric =
      narainEta.map (Int.cast : ℤ → ℝ) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  have hdet : IsUnit T.gramMatrix.det := isUnit_iff_ne_zero.mpr T.det_gramMatrix_pos.ne'
  have hmul1 : T.gramMatrix * T.gramMatrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul2 : T.gramMatrix⁻¹ * T.gramMatrix = 1 := Matrix.nonsing_inv_mul _ hdet
  have heta :
      narainEta.map (Int.cast : ℤ → ℝ) =
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0).submatrix e e := by
    have he0 : e 0 = Sum.inl 0 := by decide
    have he1 : e 1 = Sum.inl 1 := by decide
    have he2 : e 2 = Sum.inr 0 := by decide
    have he3 : e 3 = Sum.inr 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [he0, he1, he2, he3, Matrix.fromBlocks]
  rw [TorusBackground.generalizedMetric_def, heta]
  change ((Matrix.fromBlocks T.gramMatrix⁻¹ (T.gramMatrix⁻¹ * T.pullbackBField)
        (-T.pullbackBField * T.gramMatrix⁻¹)
        (T.gramMatrix - T.pullbackBField * T.gramMatrix⁻¹ * T.pullbackBField)).submatrix e e *
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0).submatrix e e) *
    (Matrix.fromBlocks T.gramMatrix⁻¹ (T.gramMatrix⁻¹ * T.pullbackBField)
      (-T.pullbackBField * T.gramMatrix⁻¹)
      (T.gramMatrix - T.pullbackBField * T.gramMatrix⁻¹ * T.pullbackBField)).submatrix e e =
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0).submatrix e e
  rw [submatrix_mul_submatrix, submatrix_mul_submatrix]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_assoc]
  · simp [Matrix.mul_sub, Matrix.mul_assoc, hmul2]
  · simp [Matrix.sub_mul, Matrix.mul_assoc, hmul1]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hmul2]
    rw [← Matrix.mul_assoc T.gramMatrix, hmul1, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.neg_mul]
    abel

/-- The $4 \times 4$ Narain generalized metric $\mathcal{G}$ of any `Complex.TorusBackground` is
positive definite: $v^{\top} \mathcal{G} v > 0$ for all nonzero $v \in \mathbb{R}^4$. -/
theorem TorusBackground.generalizedMetric_quadForm_pos (T : TorusBackground)
    (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v (T.generalizedMetric.mulVec v) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  let E : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks T.lattice.inv.transpose (T.lattice.inv.transpose * T.pullbackBField) 0
      T.lattice.val
  let Einv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks T.lattice.val.transpose (-T.pullbackBField * T.lattice.inv) 0 T.lattice.inv
  let F : Matrix (Fin 4) (Fin 4) ℝ := E.submatrix e e
  let Finv : Matrix (Fin 4) (Fin 4) ℝ := Einv.submatrix e e
  have hGinv : T.gramMatrix⁻¹ = T.lattice.inv * T.lattice.inv.transpose := T.gramMatrix_inv_eq
  have hG : T.gramMatrix = T.lattice.val.transpose * T.lattice.val := rfl
  have hFtF : T.generalizedMetric = F.transpose * F := by
    rw [TorusBackground.generalizedMetric_def]
    change _ = (E.submatrix e e).transpose * E.submatrix e e
    rw [Matrix.transpose_submatrix, submatrix_mul_submatrix]
    congr 1
    simp only [E, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_transpose, Matrix.transpose_mul, T.transpose_pullbackBField,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hGinv
    · rw [hGinv, Matrix.mul_assoc]
    · simp [hGinv, Matrix.mul_assoc]
    · rw [hGinv, hG]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hFinvF : Finv * F = 1 := by
    change Einv.submatrix e e * E.submatrix e e = 1
    rw [submatrix_mul_submatrix]
    have hE : Einv * E = 1 := by
      have htr : T.lattice.val.transpose * T.lattice.inv.transpose = 1 := by
        rw [← Matrix.transpose_mul, T.lattice.inv_val, Matrix.transpose_one]
      simp only [Einv, E, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_assoc, T.lattice.inv_val, htr]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
      refine ⟨rfl, ?_, rfl, rfl⟩
      rw [← Matrix.mul_assoc T.lattice.val.transpose, htr, Matrix.one_mul]
      simp
    rw [hE]
    ext i j
    simp [Matrix.one_apply]
  have hFv : F.mulVec v ≠ 0 := by
    intro h0
    apply hv
    calc
      v = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (Finv * F).mulVec v := by rw [hFinvF]
      _ = Finv.mulVec (F.mulVec v) := (Matrix.mulVec_mulVec v Finv F).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [hFtF, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have ⟨i, hi⟩ : ∃ i : Fin 4, F.mulVec v i ≠ 0 := Function.ne_iff.mp hFv
  rw [dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Shift-orbifold covariance of the generalized metric:
$\mathcal{G}(\mathcal{T}') = \Sigma^{\top} \mathcal{G}(\mathcal{T}) \Sigma$ where
$\Sigma = \sigma_{N_1, W_1} \tilde{\sigma}_{N_2, W_2}$. -/
theorem TorusBackground.shiftOrbifold_generalizedMetric (T : TorusBackground)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).generalizedMetric =
      (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂).transpose *
        T.generalizedMetric * (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  let D := orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  have hDtr : D.val.transpose = D.val := by simp [D, orbifoldColumnScale]
  have hDinv_tr : D.inv.transpose = D.inv := by simp [D, orbifoldColumnScale]
  have hSigma :
      orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂ =
        (Matrix.fromBlocks D.inv 0 0 D.val).submatrix e e := by
    have he0 : e 0 = Sum.inl 0 := by decide
    have he1 : e 1 = Sum.inl 1 := by decide
    have he2 : e 2 = Sum.inr 0 := by decide
    have he3 : e 3 = Sum.inr 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [he0, he1, he2, he3, D, orbifoldColumnScale, Matrix.fromBlocks, Matrix.mul_apply,
        Fin.sum_univ_four]
  have hG' : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix =
      D.val * T.gramMatrix * D.val := by
    simp [TorusBackground.gramMatrix_def, D, Matrix.transpose_mul, Matrix.mul_assoc]
  have hB' : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).pullbackBField =
      D.val * T.pullbackBField * D.val := by
    simp [TorusBackground.pullbackBField_def, D, Matrix.transpose_mul, Matrix.mul_assoc]
  have hGinv' : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix⁻¹ =
      D.inv * T.gramMatrix⁻¹ * D.inv := by
    rw [TorusBackground.gramMatrix_inv_eq, T.gramMatrix_inv_eq]
    simp only [TorusBackground.shiftOrbifold_lattice]
    have hinv : (T.lattice * D).inv = D.inv * T.lattice.inv := by
      change ((T.lattice * D)⁻¹ : GL (Fin 2) ℝ).val = _
      rw [_root_.mul_inv_rev]; rfl
    rw [hinv, Matrix.transpose_mul, hDinv_tr]
    simp only [Matrix.mul_assoc]
  rw [TorusBackground.generalizedMetric_def, TorusBackground.generalizedMetric_def, hSigma]
  rw [Matrix.transpose_submatrix, submatrix_mul_submatrix, submatrix_mul_submatrix]
  congr 1
  simp only [Matrix.fromBlocks_transpose, hDtr, hDinv_tr, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hGinv'
  · rw [hGinv', hB']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.inv D.val, D.inv_val, Matrix.one_mul]
  · rw [hB', hGinv']
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.val D.inv, D.val_inv, Matrix.one_mul]
  · rw [hGinv', hG', hB', Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.val D.inv, D.val_inv, Matrix.one_mul,
      ← Matrix.mul_assoc D.inv D.val, D.inv_val, Matrix.one_mul]

private theorem ofModuli_gramMatrix_eq (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).gramMatrix =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => ρ.im / τ.im
        | 0, 1 => (ρ.im / τ.im) * τ.re
        | 1, 0 => (ρ.im / τ.im) * τ.re
        | 1, 1 => (ρ.im / τ.im) * (τ.re ^ 2 + τ.im ^ 2) := by
  have hs : Real.sqrt (ρ.im / τ.im) ^ 2 = ρ.im / τ.im :=
    Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le)
  ext i j
  rw [TorusBackground.gramMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      TorusBackground.ofModuli_lattice_val, Matrix.of_apply]
  · calc
      Real.sqrt (ρ.im / τ.im) * Real.sqrt (ρ.im / τ.im) + 0 * 0
          = Real.sqrt (ρ.im / τ.im) ^ 2 := by ring
      _ = ρ.im / τ.im := hs
  · calc
      Real.sqrt (ρ.im / τ.im) * (Real.sqrt (ρ.im / τ.im) * τ.re) +
          0 * (Real.sqrt (ρ.im / τ.im) * τ.im)
          = Real.sqrt (ρ.im / τ.im) ^ 2 * τ.re := by ring
      _ = (ρ.im / τ.im) * τ.re := by rw [hs]
  · calc
      Real.sqrt (ρ.im / τ.im) * τ.re * Real.sqrt (ρ.im / τ.im) +
          Real.sqrt (ρ.im / τ.im) * τ.im * 0
          = Real.sqrt (ρ.im / τ.im) ^ 2 * τ.re := by ring
      _ = (ρ.im / τ.im) * τ.re := by rw [hs]
  · calc
      Real.sqrt (ρ.im / τ.im) * τ.re * (Real.sqrt (ρ.im / τ.im) * τ.re) +
          Real.sqrt (ρ.im / τ.im) * τ.im * (Real.sqrt (ρ.im / τ.im) * τ.im)
          = Real.sqrt (ρ.im / τ.im) ^ 2 * (τ.re ^ 2 + τ.im ^ 2) := by ring
      _ = (ρ.im / τ.im) * (τ.re ^ 2 + τ.im ^ 2) := by rw [hs]

private theorem ofModuli_gramMatrix_inv_eq (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).gramMatrix⁻¹ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (τ.re ^ 2 + τ.im ^ 2) / (ρ.im * τ.im)
        | 0, 1 => -τ.re / (ρ.im * τ.im)
        | 1, 0 => -τ.re / (ρ.im * τ.im)
        | 1, 1 => 1 / (ρ.im * τ.im) := by
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  have hs : Real.sqrt (ρ.im / τ.im) ^ 2 = ρ.im / τ.im :=
    Real.sq_sqrt (div_nonneg ρ.im_pos.le τ.im_pos.le)
  have hs0 : Real.sqrt (ρ.im / τ.im) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos ρ.im_pos τ.im_pos)).ne'
  rw [TorusBackground.gramMatrix_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      TorusBackground.ofModuli, Matrix.of_apply] <;>
    field_simp [hs0, hτ, hρ] <;>
    rw [hs] <;>
    field_simp [hτ, hρ] <;>
    ring

private theorem ofModuli_pullbackBField_eq (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).pullbackBField =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => ρ.re
        | 1, 0 => -ρ.re
        | _, _ => 0 := by
  ext i j
  rw [TorusBackground.pullbackBField_apply_fin_two, ofModuli_bFlux]
  fin_cases i <;> fin_cases j <;> rfl

private theorem ofModuli_generalizedMetric_apply (τ ρ : ℍ) (i j : Fin 4) :
    (TorusBackground.ofModuli τ ρ).generalizedMetric i j =
      (match i, j with
        | 0, 0 => τ.re ^ 2 + τ.im ^ 2
        | 0, 1 => -τ.re
        | 0, 2 => ρ.re * τ.re
        | 0, 3 => ρ.re * (τ.re ^ 2 + τ.im ^ 2)
        | 1, 0 => -τ.re
        | 1, 1 => 1
        | 1, 2 => -ρ.re
        | 1, 3 => -ρ.re * τ.re
        | 2, 0 => ρ.re * τ.re
        | 2, 1 => -ρ.re
        | 2, 2 => ρ.re ^ 2 + ρ.im ^ 2
        | 2, 3 => (ρ.re ^ 2 + ρ.im ^ 2) * τ.re
        | 3, 0 => ρ.re * (τ.re ^ 2 + τ.im ^ 2)
        | 3, 1 => -ρ.re * τ.re
        | 3, 2 => (ρ.re ^ 2 + ρ.im ^ 2) * τ.re
        | 3, 3 => (ρ.re ^ 2 + ρ.im ^ 2) * (τ.re ^ 2 + τ.im ^ 2)) / (ρ.im * τ.im) := by
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  have he0 : e 0 = Sum.inl 0 := by decide
  have he1 : e 1 = Sum.inl 1 := by decide
  have he2 : e 2 = Sum.inr 0 := by decide
  have he3 : e 3 = Sum.inr 1 := by decide
  rw [TorusBackground.generalizedMetric_def, ofModuli_gramMatrix_inv_eq, ofModuli_gramMatrix_eq,
    ofModuli_pullbackBField_eq]
  change (Matrix.fromBlocks _ _ _ _).submatrix e e i j = _
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, he3, Matrix.fromBlocks, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hτ, hρ] <;>
    ring

/-- At the self-dual square torus $\tau = \rho = i$, the generalized metric is the identity
matrix $I_4$. -/
theorem TorusBackground.ofModuli_I_generalizedMetric :
    (TorusBackground.ofModuli ⟨Complex.I, by simp⟩ ⟨Complex.I, by simp⟩).generalizedMetric = 1 := by
  ext i j
  rw [ofModuli_generalizedMetric_apply]
  fin_cases i <;> fin_cases j <;> simp [UpperHalfPlane.re, UpperHalfPlane.im]

/-- At $\tau = \rho = i$, `Complex.TorusBackground.IsGeneralizedMetricInvariant` characterizes
orthogonal matrices $M^{\top} M = I_4$. -/
theorem TorusBackground.isGeneralizedMetricInvariant_ofModuli_I_iff (M : GL (Fin 4) ℝ) :
    (TorusBackground.ofModuli ⟨Complex.I, by simp⟩
      ⟨Complex.I, by simp⟩).IsGeneralizedMetricInvariant M ↔ M.val.transpose * M.val = 1 := by
  rw [isGeneralizedMetricInvariant_iff, ofModuli_I_generalizedMetric, Matrix.mul_one, eq_comm]

/-- Mirror symmetry covariance of the generalized metric:
$\mathcal{G}(\rho, \tau) = M_{\mathrm{ch}} \mathcal{G}(\tau, \rho) M_{\mathrm{ch}}^{\top}$. -/
theorem TorusBackground.ofModuli_mirror_generalizedMetric (τ ρ : ℍ) :
    (TorusBackground.ofModuli ρ τ).generalizedMetric =
      tDualityChargeMirror.map (Int.cast : ℤ → ℝ) *
        (TorusBackground.ofModuli τ ρ).generalizedMetric *
        (tDualityChargeMirror.map (Int.cast : ℤ → ℝ)).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ofModuli_generalizedMetric_apply] <;>
    ring

/-- Spacetime inversion covariance of the generalized metric:
$\mathcal{G}(-\bar{\tau}, -\bar{\rho}) = I_{\mathrm{ch}} \mathcal{G}(\tau, \rho)
I_{\mathrm{ch}}^{\top}$. -/
theorem TorusBackground.ofModuli_invert_generalizedMetric (τ ρ : ℍ) :
    (TorusBackground.ofModuli (UpperHalfPlane.J • τ) (UpperHalfPlane.J • ρ)).generalizedMetric =
      tDualityChargeInvert.map (Int.cast : ℤ → ℝ) *
        (TorusBackground.ofModuli τ ρ).generalizedMetric *
        (tDualityChargeInvert.map (Int.cast : ℤ → ℝ)).transpose := by
  have hre (z : ℍ) : (UpperHalfPlane.J • z).re = -z.re := by simp
  have him (z : ℍ) : (UpperHalfPlane.J • z).im = z.im := by simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ofModuli_generalizedMetric_apply, hre, him] <;>
    ring

private theorem sl2_smul_re_im (g : SL(2, ℤ)) (z : ℍ) :
    let a : ℝ := Int.cast (g 0 0)
    let b : ℝ := Int.cast (g 0 1)
    let c : ℝ := Int.cast (g 1 0)
    let d : ℝ := Int.cast (g 1 1)
    let D : ℝ := (c * z.re + d) ^ 2 + (c * z.im) ^ 2
    0 < D ∧
      (g • z).re = ((a * z.re + b) * (c * z.re + d) + a * c * z.im ^ 2) / D ∧
      (g • z).im = z.im / D := by
  intro a b c d D
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    dsimp only [a, b, c, d]
    exact_mod_cast h
  have hDpos : 0 < D := by
    by_contra hle
    push Not at hle
    have h1 : (c * z.re + d) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c * z.re + d), sq_nonneg (c * z.im)]
    have h2 : (c * z.im) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c * z.re + d), sq_nonneg (c * z.im)]
    have hc : c = 0 := by
      have : c * z.im = 0 := sq_eq_zero_iff.mp h2
      exact (mul_eq_zero.mp this).resolve_right z.im_ne_zero
    have hd : d = 0 := by
      have : c * z.re + d = 0 := sq_eq_zero_iff.mp h1
      simpa [hc] using this
    rw [hc, hd] at hdet; norm_num at hdet
  have hcoe : ((g • z : ℍ) : ℂ) =
      (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
    simpa [a, b, c, d] using UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hden_re : ((c : ℂ) * (z : ℂ) + (d : ℂ)).re = c * z.re + d := by simp
  have hden_im : ((c : ℂ) * (z : ℂ) + (d : ℂ)).im = c * z.im := by simp
  have hnum_re : ((a : ℂ) * (z : ℂ) + (b : ℂ)).re = a * z.re + b := by simp
  have hnum_im : ((a : ℂ) * (z : ℂ) + (b : ℂ)).im = a * z.im := by simp
  have hns : Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) = D := by
    rw [Complex.normSq_apply, hden_re, hden_im]; ring
  refine ⟨hDpos, ?_, ?_⟩
  · have h := congr_arg Complex.re hcoe
    rw [Complex.div_re, hnum_re, hnum_im, hden_re, hden_im, hns] at h
    have hre : (g • z).re = ((a * z.re + b) * (c * z.re + d) + a * z.im * (c * z.im)) / D := by
      simpa [add_div] using h
    rw [hre]; ring
  · have h := congr_arg Complex.im hcoe
    rw [Complex.div_im, hnum_re, hnum_im, hden_re, hden_im, hns] at h
    calc
      (g • z).im = (a * z.im * (c * z.re + d) - (a * z.re + b) * (c * z.im)) / D := by
        simpa [sub_div] using h
      _ = (a * d - b * c) * z.im / D := by ring
      _ = z.im / D := by rw [hdet, one_mul]

/-- $\mathrm{SL}(2, \mathbb{Z})_\tau$ covariance of the generalized metric:
$\mathcal{G}(g \cdot \tau, \rho) = \rho_\tau(g) \mathcal{G}(\tau, \rho)
\rho_\tau(g)^{\top}$. -/
theorem TorusBackground.ofModuli_slTau_generalizedMetric (g : SL(2, ℤ)) (τ ρ : ℍ) :
    (TorusBackground.ofModuli (g • τ) ρ).generalizedMetric =
      (tDualityChargeSLTau g).map (Int.cast : ℤ → ℝ) *
        (TorusBackground.ofModuli τ ρ).generalizedMetric *
        ((tDualityChargeSLTau g).map (Int.cast : ℤ → ℝ)).transpose := by
  obtain ⟨hDpos, hre, him⟩ := sl2_smul_re_im g τ
  set a : ℝ := Int.cast (g 0 0)
  set b : ℝ := Int.cast (g 0 1)
  set c : ℝ := Int.cast (g 1 0)
  set d : ℝ := Int.cast (g 1 1)
  set D : ℝ := (c * τ.re + d) ^ 2 + (c * τ.im) ^ 2
  have hD : D ≠ 0 := hDpos.ne'
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    dsimp only [a, b, c, d]
    exact_mod_cast h
  have hnorm : (g • τ).re ^ 2 + (g • τ).im ^ 2 = ((a * τ.re + b) ^ 2 + (a * τ.im) ^ 2) / D := by
    rw [hre, him]
    field_simp [hD]
    calc
      ((a * τ.re + b) * (τ.re * c + d) + a * c * τ.im ^ 2) ^ 2 + τ.im ^ 2
          = D * ((a * τ.re + b) ^ 2 + a ^ 2 * τ.im ^ 2) +
              τ.im ^ 2 * (1 - (a * d - b * c) ^ 2) := by simp only [D]; ring
      _ = D * ((a * τ.re + b) ^ 2 + a ^ 2 * τ.im ^ 2) := by rw [hdet]; ring
  ext i j
  rw [ofModuli_generalizedMetric_apply]
  simp only [hnorm]
  simp only [hre, him]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ofModuli_generalizedMetric_apply] <;>
    field_simp [hD, hτ, hρ] <;>
    dsimp only [D, a, b, c, d] <;>
    ring

/-- $\mathrm{SL}(2, \mathbb{Z})_\rho$ covariance of the generalized metric:
$\mathcal{G}(\tau, g' \cdot \rho) = \rho_\rho(g') \mathcal{G}(\tau, \rho)
\rho_\rho(g')^{\top}$. -/
theorem TorusBackground.ofModuli_slRho_generalizedMetric (g' : SL(2, ℤ)) (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ (g' • ρ)).generalizedMetric =
      (tDualityChargeSLRho g').map (Int.cast : ℤ → ℝ) *
        (TorusBackground.ofModuli τ ρ).generalizedMetric *
        ((tDualityChargeSLRho g').map (Int.cast : ℤ → ℝ)).transpose := by
  obtain ⟨hDpos, hre, him⟩ := sl2_smul_re_im g' ρ
  set a : ℝ := Int.cast (g' 0 0)
  set b : ℝ := Int.cast (g' 0 1)
  set c : ℝ := Int.cast (g' 1 0)
  set d : ℝ := Int.cast (g' 1 1)
  set D : ℝ := (c * ρ.re + d) ^ 2 + (c * ρ.im) ^ 2
  have hD : D ≠ 0 := hDpos.ne'
  have hτ : τ.im ≠ 0 := τ.im_ne_zero
  have hρ : ρ.im ≠ 0 := ρ.im_ne_zero
  have hdet : a * d - b * c = 1 := by
    have h := g'.prop
    rw [Matrix.det_fin_two] at h
    dsimp only [a, b, c, d]
    exact_mod_cast h
  have hnorm : (g' • ρ).re ^ 2 + (g' • ρ).im ^ 2 = ((a * ρ.re + b) ^ 2 + (a * ρ.im) ^ 2) / D := by
    rw [hre, him]
    field_simp [hD]
    calc
      ((a * ρ.re + b) * (ρ.re * c + d) + a * c * ρ.im ^ 2) ^ 2 + ρ.im ^ 2
          = D * ((a * ρ.re + b) ^ 2 + a ^ 2 * ρ.im ^ 2) +
              ρ.im ^ 2 * (1 - (a * d - b * c) ^ 2) := by simp only [D]; ring
      _ = D * ((a * ρ.re + b) ^ 2 + a ^ 2 * ρ.im ^ 2) := by rw [hdet]; ring
  ext i j
  rw [ofModuli_generalizedMetric_apply]
  simp only [hnorm]
  simp only [hre, him]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ofModuli_generalizedMetric_apply] <;>
    field_simp [hD, hτ, hρ] <;>
    dsimp only [D, a, b, c, d] <;>
    ring

end Complex

end
