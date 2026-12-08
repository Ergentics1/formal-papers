module

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Diamond Norm, Superoperator Amplification, and Depolarizing Channels

Finite-dimensional theory of superoperator tensor amplification $\Phi \otimes \mathrm{id}_k$,
the induced trace norm $\|\Psi\|_{1 \to 1}$, the completely bounded trace (diamond) norm
$\|\Phi\|_\diamond$, unitary conjugation channels, trace-norm contractivity of completely positive
trace-preserving (CPTP) maps, and the exact diamond distance $\|\mathcal{D}_\lambda -
\mathcal{D}_0\|_\diamond = 2|\lambda|(1 - |d|^{-2})$ for depolarizing channels.

## Main declarations

- `Matrix.ampSuperop`: tensor amplification $\Phi \otimes \mathrm{id}_k$ on
  `Matrix (d × k) (d × k) ℂ`, with `ampSuperop_apply`, `ampSuperop_id`, `ampSuperop_comp`,
  `ampSuperop_add`, `ampSuperop_sub`, `ampSuperop_smul`, `isCompletelyPositive_ampSuperop`, and
  `isCPTP_ampSuperop`.
- `Matrix.adUnitary`, `Matrix.isCPTP_adUnitary`: unitary conjugation channel
  $X \mapsto U X U^*$ and its CPTP property.
- `Matrix.depolarizingChannel`, `Matrix.isCPTP_depolarizingChannel`: depolarizing channel
  $\mathcal{D}_\lambda(X) = \lambda X + (1 - \lambda)\frac{\mathrm{Tr}(X)}{|d|} I_d$.
- `Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm`, `Matrix.IsCPTP.traceNorm_le`: operator-norm
  Hölder bound $\|M X\|_1 \le \|M\|_{\mathrm{op}} \|X\|_1$ and trace-norm contractivity of CPTP
  channels.
- `Matrix.inducedTraceNorm`, `Matrix.diamondNorm`: induced $1 \to 1$ trace norm and diamond norm,
  with `diamondNorm_nonneg`, `diamondNorm_zero`, `diamondNorm_neg`, `diamondNorm_smul`,
  `diamondNorm_add_le`, `diamondNorm_sub_le`, `inducedTraceNorm_ampSuperop_le_diamondNorm`,
  `diamondNorm_adUnitary`, `IsCPTP.diamondNorm_eq_one`, and
  `diamondNorm_depolarizingChannel_sub_zero`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Superoperator tensor amplification and standard channels -/

section Amplification

variable {d : Type*}

/-- Tensor amplification $\Phi \otimes \mathrm{id}_k$ of a matrix superoperator
$\Phi \in \mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$ acting on $M_{d \times k}(\mathbb{C})$. -/
@[expose] def ampSuperop (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) :
    Module.End ℂ (Matrix (d × k) (d × k) ℂ) where
  toFun X := of fun p q ↦ Φ (of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1
  map_add' X Y := by
    ext p q
    have hslice : (of fun a b ↦ (X + Y) (a, p.2) (b, q.2)) =
        (of fun a b ↦ X (a, p.2) (b, q.2)) + (of fun a b ↦ Y (a, p.2) (b, q.2)) := by
      ext a b; rfl
    change Φ (of fun a b ↦ (X + Y) (a, p.2) (b, q.2)) p.1 q.1 =
      Φ (of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 +
        Φ (of fun a b ↦ Y (a, p.2) (b, q.2)) p.1 q.1
    rw [hslice, map_add]; rfl
  map_smul' c X := by
    ext p q
    have hslice : (of fun a b ↦ (c • X) (a, p.2) (b, q.2)) =
        c • (of fun a b ↦ X (a, p.2) (b, q.2)) := by
      ext a b; rfl
    change Φ (of fun a b ↦ (c • X) (a, p.2) (b, q.2)) p.1 q.1 =
      c * Φ (of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1
    rw [hslice, map_smul]; rfl

theorem ampSuperop_def (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*)
    (X : Matrix (d × k) (d × k) ℂ) :
    ampSuperop Φ k X = of fun p q ↦ Φ (of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 := rfl

@[simp, grind =]
theorem ampSuperop_apply (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*)
    (X : Matrix (d × k) (d × k) ℂ) (p q : d × k) :
    ampSuperop Φ k X p q = Φ (of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 := rfl

@[simp]
theorem ampSuperop_id (k : Type*) :
    ampSuperop (LinearMap.id : Module.End ℂ (Matrix d d ℂ)) k = LinearMap.id := by
  ext X p q; rfl

theorem ampSuperop_comp (Φ Ψ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) :
    ampSuperop (Φ ∘ₗ Ψ) k = ampSuperop Φ k ∘ₗ ampSuperop Ψ k := by
  ext X p q; rfl

theorem ampSuperop_add (Φ Ψ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) :
    ampSuperop (Φ + Ψ) k = ampSuperop Φ k + ampSuperop Ψ k := by
  ext X p q; rfl

theorem ampSuperop_sub (Φ Ψ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) :
    ampSuperop (Φ - Ψ) k = ampSuperop Φ k - ampSuperop Ψ k := by
  ext X p q; rfl

theorem ampSuperop_smul (c : ℂ) (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) :
    ampSuperop (c • Φ) k = c • ampSuperop Φ k := by
  ext X p q; rfl

@[simp]
theorem ampSuperop_kronecker {k : Type*} (Φ : Module.End ℂ (Matrix d d ℂ))
    (A : Matrix d d ℂ) (B : Matrix k k ℂ) :
    ampSuperop Φ k (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hslice : (of fun a b ↦ (A ⊗ₖ B) (a, j₁) (b, j₂)) = B j₁ j₂ • A := by
    ext a b; simp [kroneckerMap_apply, mul_comm]
  rw [ampSuperop_apply, hslice, map_smul]
  simp [kroneckerMap_apply, mul_comm]

theorem trace_ampSuperop_of_isTracePreserving {k : Type*} [Fintype d] [Fintype k]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : IsTracePreserving Φ) :
    IsTracePreserving (ampSuperop Φ k) := by
  intro X
  simp only [trace, diag_apply, Fintype.sum_prod_type, ampSuperop_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
  simpa [trace] using hΦ (of fun a b ↦ X (a, j) (b, j))

theorem isCompletelyPositive_ampSuperop {k : Type*} [Fintype d] [Fintype k]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (ampSuperop Φ k) := by
  classical
  by_cases hk : Nonempty k
  · obtain ⟨k₀⟩ := hk
    rw [isCompletelyPositive_iff_exists_kraus] at hΦ ⊢
    obtain ⟨L, hL⟩ := hΦ
    let L' : (d × k) × (d × k) → Matrix (d × k) (d × k) ℂ := fun p ↦
      if p.1.2 = k₀ ∧ p.2.2 = k₀ then L (p.1.1, p.2.1) ⊗ₖ (1 : Matrix k k ℂ) else 0
    refine ⟨L', fun X ↦ ?_⟩
    have hsum_split :
        (∑ p : (d × k) × (d × k), L' p * X * (L' p)ᴴ) =
          ∑ s : d × d,
            (L s ⊗ₖ (1 : Matrix k k ℂ)) * X * (L s ⊗ₖ (1 : Matrix k k ℂ))ᴴ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k₀]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single k₀]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [L']
        · intro v _ hv; simp [L', hv]
        · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
      · intro u _ hu
        exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun v _ ↦ by simp [L', hu]
      · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
    rw [hsum_split]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [ampSuperop_apply, hL, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
      Matrix.one_apply, of_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₂]
    · simp only [↓reduceIte, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single j₁]
      · simp [mul_assoc]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hj₁; exact False.elim (hj₁ (Finset.mem_univ j₁))
    · intro r _ hr; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]
    · intro hj₂; exact False.elim (hj₂ (Finset.mem_univ j₂))
  · rw [not_nonempty_iff] at hk
    rw [isCompletelyPositive_iff_posSemidef]
    refine ⟨by ext p; exact (IsEmpty.false p.2).elim, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]

theorem isCPTP_ampSuperop {k : Type*} [Fintype d] [Fintype k]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : IsCPTP Φ) :
    IsCPTP (ampSuperop Φ k) :=
  ⟨isCompletelyPositive_ampSuperop hΦ.1, trace_ampSuperop_of_isTracePreserving hΦ.2⟩

end Amplification

section StandardChannels

/-- Unitary conjugation channel $\mathrm{Ad}_U(X) = U X U^*$ on $M_d(\mathbb{C})$. -/
@[expose] def adUnitary {d : Type*} [Fintype d] (U : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem adUnitary_def {d : Type*} [Fintype d] (U : Matrix d d ℂ) (X : Matrix d d ℂ) :
    adUnitary U X = U * X * Uᴴ := rfl

@[simp, grind =]
theorem adUnitary_apply {d : Type*} [Fintype d] (U : Matrix d d ℂ) (X : Matrix d d ℂ) :
    adUnitary U X = U * X * Uᴴ := rfl

theorem ampSuperop_adUnitary {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (U : Matrix d d ℂ) :
    ampSuperop (adUnitary U) k = adUnitary (U ⊗ₖ (1 : Matrix k k ℂ)) := by
  ext X ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [ampSuperop_apply, adUnitary_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, of_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j₂]
  · simp only [↓reduceIte, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · simp [mul_assoc]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hj₁; exact False.elim (hj₁ (Finset.mem_univ j₁))
  · intro r _ hr; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]
  · intro hj₂; exact False.elim (hj₂ (Finset.mem_univ j₂))

theorem isCPTP_adUnitary {d : Type*} [Fintype d] [DecidableEq d] {U : Matrix d d ℂ}
    (hU : U ∈ unitaryGroup d ℂ) : IsCPTP (adUnitary U) := by
  refine ⟨?_, fun X ↦ ?_⟩
  · rw [isCompletelyPositive_iff_exists_kraus]
    by_cases hd : Nonempty d
    · obtain ⟨d₀⟩ := hd
      refine ⟨fun p : d × d ↦ if p = (d₀, d₀) then U else 0, fun X ↦ ?_⟩
      rw [Finset.sum_eq_single (d₀, d₀)]
      · simp [adUnitary_apply]
      · intro s _ hs; simp [hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [not_nonempty_iff] at hd
      refine ⟨fun _ ↦ 0, fun X ↦ ?_⟩
      ext i; exact (IsEmpty.false i).elim
  · rw [adUnitary_apply, trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

/-- Depolarizing channel $\mathcal{D}_\lambda(X) = \lambda X + (1 - \lambda)
\frac{\mathrm{Tr}(X)}{|d|} I_d$ on $M_d(\mathbb{C})$. -/
@[expose] def depolarizingChannel (d : Type*) [Fintype d] [DecidableEq d] (lam : ℂ) :
    Module.End ℂ (Matrix d d ℂ) where
  toFun X := lam • X + ((1 - lam) * X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)
  map_add' X Y := by
    simp only [trace_add, mul_add, add_div, add_smul, smul_add]
    abel
  map_smul' c X := by
    simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    have hcoeff : (1 - lam) * (c * X.trace) / (Fintype.card d : ℂ) =
        c * ((1 - lam) * X.trace / (Fintype.card d : ℂ)) := by ring
    rw [mul_comm lam c, hcoeff]

theorem depolarizingChannel_def (d : Type*) [Fintype d] [DecidableEq d] (lam : ℂ)
    (X : Matrix d d ℂ) :
    depolarizingChannel d lam X =
      lam • X + ((1 - lam) * X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := rfl

@[simp, grind =]
theorem depolarizingChannel_apply (d : Type*) [Fintype d] [DecidableEq d] (lam : ℂ)
    (X : Matrix d d ℂ) :
    depolarizingChannel d lam X =
      lam • X + ((1 - lam) * X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := rfl

theorem depolarizingChannel_zero_apply (d : Type*) [Fintype d] [DecidableEq d]
    (X : Matrix d d ℂ) :
    depolarizingChannel d 0 X = (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  simp [depolarizingChannel_apply]

theorem depolarizingChannel_one_apply (d : Type*) [Fintype d] [DecidableEq d]
    (X : Matrix d d ℂ) :
    depolarizingChannel d 1 X = X := by
  simp [depolarizingChannel_apply]

theorem depolarizingChannel_sub_zero_apply (d : Type*) [Fintype d] [DecidableEq d] (lam : ℂ)
    (X : Matrix d d ℂ) :
    (depolarizingChannel d lam - depolarizingChannel d 0) X =
      lam • (X - (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)) := by
  ext i j
  rw [LinearMap.sub_apply, Matrix.sub_apply, depolarizingChannel_apply, depolarizingChannel_apply,
    Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp only [smul_eq_mul]
  ring

/-- Every depolarizing channel $\mathcal{D}_\lambda$ with $\lambda \in [0, 1]$ on a nonempty
finite system $d$ is CPTP. -/
theorem isCPTP_depolarizingChannel {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : IsCPTP (depolarizingChannel d lam) := by
  have hcp0 : IsCompletelyPositive (depolarizingChannel d 0) := by
    rw [isCompletelyPositive_iff_posSemidef]
    have hdiag : (of fun (p q : d × d) ↦ depolarizingChannel d 0 (single p.1 q.1 1) p.2 q.2) =
        diagonal (fun _ : d × d ↦ (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ)) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rw [of_apply, depolarizingChannel_zero_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
      by_cases ha : a₁ = b₁ <;> by_cases hb : a₂ = b₂ <;>
        simp [ha, hb, trace, Matrix.one_apply]
    exact hdiag ▸ PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr (by positivity)
  have hdecomp : depolarizingChannel d lam =
      lam • (LinearMap.id : Module.End ℂ (Matrix d d ℂ)) +
        (1 - lam) • depolarizingChannel d 0 := by
    ext X i j
    simp [depolarizingChannel_apply, Complex.real_smul]; ring
  refine ⟨hdecomp ▸ (isCompletelyPositive_id.smul h0).add
    (hcp0.smul (sub_nonneg.mpr h1)), fun X ↦ ?_⟩
  have hd : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [depolarizingChannel_apply, trace_add, trace_smul, trace_one, smul_eq_mul]
  rw [div_mul_cancel₀ _ hd]; ring

end StandardChannels

/-! ### 2. Operator-norm Hölder inequality and CPTP trace-norm contractivity -/

section TraceNormContraction

variable {m : Type*} [Fintype m]

private lemma l2OpNorm_le_one_of_mem_unitaryGroup [DecidableEq m] {P : Matrix m m ℂ}
    (hP : P ∈ unitaryGroup m ℂ) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem hP]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg P]

private lemma re_trace_conjTranspose_mul_posSemidef_mul_le [DecidableEq m]
    (R B : Matrix m m ℂ) :
    ((R * B * Rᴴ).trace).re ≤ ‖B‖ * ((R * Rᴴ).trace).re := by
  let v : m → EuclideanSpace ℂ m := fun i ↦ (EuclideanSpace.equiv m ℂ).symm (fun j ↦ star (R i j))
  have hB : ∀ w : EuclideanSpace ℂ m, (inner ℂ w (toEuclideanLin B w)).re ≤ ‖B‖ * ‖w‖ ^ 2 := by
    intro w
    calc (inner ℂ w (toEuclideanLin B w)).re
        ≤ ‖inner ℂ w (toEuclideanLin B w)‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖toEuclideanLin B w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖B‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec w) (norm_nonneg _)
      _ = ‖B‖ * ‖w‖ ^ 2 := by ring
  have hsum : ((R * B * Rᴴ).trace).re =
      ∑ i : m, (inner ℂ (v i) (toEuclideanLin B (v i))).re := by
    rw [trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [v]
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toLpLin_apply, mulVec,
      Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (R i k * B k j * star (R i j)).re =
      (B k j * star (R i j) * star (star (R i k))).re
    rw [star_star]
    ring_nf
  have hnorm_sq : ((R * Rᴴ).trace).re = ∑ i : m, ‖v i‖ ^ 2 := by
    rw [trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : (v i).ofLp j = star (R i j) := rfl
    rw [hvj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.norm_conj]
  rw [hsum, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hB (v i)

/-- Operator-norm Hölder inequality $\|M X\|_1 \le \|M\|_{\mathrm{op}} \|X\|_1$. -/
theorem traceNorm_mul_le_l2OpNorm_mul_traceNorm [DecidableEq m] (M X : Matrix m m ℂ) :
    (M * X).kyFanTraceNorm ≤ ‖M‖ * X.kyFanTraceNorm := by
  obtain ⟨P, hP_u, hPMX⟩ := exists_unitary_mul_posSemidef (M * X)
  obtain ⟨Q, hQ_u, hQX⟩ := exists_unitary_mul_posSemidef X
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQX.nonneg
  rw [star_eq_conjTranspose] at hR
  have hX_eq : X = Qᴴ * (Rᴴ * R) := by
    rw [← hR, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hQ_u,
      Matrix.one_mul]
  let B : Matrix m m ℂ := P * M * Qᴴ
  have hB_norm : ‖B‖ ≤ ‖M‖ := by
    have hP_op : ‖P‖ ≤ 1 := l2OpNorm_le_one_of_mem_unitaryGroup hP_u
    have hQ_op : ‖Qᴴ‖ ≤ 1 :=
      l2OpNorm_le_one_of_mem_unitaryGroup (Unitary.star_mem hQ_u)
    calc ‖P * M * Qᴴ‖ ≤ ‖P * M‖ * ‖Qᴴ‖ := norm_mul_le _ _
      _ ≤ (‖P‖ * ‖M‖) * ‖Qᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hP_op (norm_nonneg _)) hQ_op (norm_nonneg _)
          (by positivity)
      _ = ‖M‖ := by ring
  have htr_eq : (P * (M * X)).trace = (R * B * Rᴴ).trace := by
    calc (P * (M * X)).trace = (B * (Rᴴ * R)).trace := by
          simp only [B, hX_eq, Matrix.mul_assoc]
      _ = (R * (B * Rᴴ)).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm]
      _ = (R * B * Rᴴ).trace := by
          simp only [Matrix.mul_assoc]
  have hX_norm : ((R * Rᴴ).trace).re = X.kyFanTraceNorm := by
    have hqx_norm : ((Q * X).trace).re = (Q * X).kyFanTraceNorm := hQX.traceNorm_eq_re_trace.symm
    rw [trace_mul_comm, ← hR, hqx_norm, traceNorm_unitary_mul ⟨Q, hQ_u⟩ X]
  calc (M * X).kyFanTraceNorm
      = (P * (M * X)).kyFanTraceNorm := (traceNorm_unitary_mul ⟨P, hP_u⟩ _).symm
    _ = ((P * (M * X)).trace).re := hPMX.traceNorm_eq_re_trace
    _ = ((R * B * Rᴴ).trace).re := by rw [htr_eq]
    _ ≤ ‖B‖ * ((R * Rᴴ).trace).re := re_trace_conjTranspose_mul_posSemidef_mul_le R B
    _ ≤ ‖M‖ * X.kyFanTraceNorm := by
          rw [hX_norm]
          exact mul_le_mul_of_nonneg_right hB_norm X.kyFanTraceNorm_nonneg

/-- Right operator-norm Hölder inequality $\|X M\|_1 \le \|X\|_1 \|M\|_{\mathrm{op}}$. -/
theorem traceNorm_mul_le_traceNorm_mul_l2OpNorm [DecidableEq m] (X M : Matrix m m ℂ) :
    (X * M).kyFanTraceNorm ≤ X.kyFanTraceNorm * ‖M‖ := by
  calc (X * M).kyFanTraceNorm = (X * M)ᴴ.kyFanTraceNorm := (kyFanTraceNorm_conjTranspose _).symm
    _ = (Mᴴ * Xᴴ).kyFanTraceNorm := by rw [conjTranspose_mul]
    _ ≤ ‖Mᴴ‖ * Xᴴ.kyFanTraceNorm := traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _
    _ = X.kyFanTraceNorm * ‖M‖ := by
        rw [← star_eq_conjTranspose, norm_star, kyFanTraceNorm_conjTranspose, mul_comm]

private lemma sum_kraus_opNorm_bound [DecidableEq m] (L : m × m → Matrix m m ℂ)
    (hcomp : ∑ s, (L s)ᴴ * L s = 1) (P : Matrix m m ℂ) (hP_op : ‖P‖ ≤ 1) :
    ‖∑ s, (L s)ᴴ * P * L s‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖toEuclideanLin (∑ s, (L s)ᴴ * P * L s) x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  by_cases hBx : toEuclideanLin (∑ s, (L s)ᴴ * P * L s) x = 0
  · rw [hBx, norm_zero]; exact norm_nonneg x
  have hP_step : ∀ w : EuclideanSpace ℂ m, ‖toEuclideanLin P w‖ ≤ ‖P‖ * ‖w‖ :=
    fun w ↦ P.l2_opNorm_mulVec w
  have hsum_norm_sq : ∀ z : EuclideanSpace ℂ m,
      ∑ s, ‖toEuclideanLin (L s) z‖ ^ 2 = ‖z‖ ^ 2 := by
    intro z
    have hinner_z : (inner ℂ z (toEuclideanLin (∑ s, (L s)ᴴ * L s) z)).re = ‖z‖ ^ 2 := by
      rw [hcomp, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hinner_z]
    simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hadj : inner ℂ z (toEuclideanLin ((L s)ᴴ * L s) z) =
        inner ℂ (toEuclideanLin (L s) z) (toEuclideanLin (L s) z) := by
      have hmul : toEuclideanLin ((L s)ᴴ * L s) z =
          toEuclideanLin (L s)ᴴ (toEuclideanLin (L s) z) := by
        ext i; simp [toLpLin_apply, mulVec_mulVec]
      rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj, inner_self_eq_norm_sq_to_K]
    norm_cast
  let y : EuclideanSpace ℂ m := toEuclideanLin (∑ s, (L s)ᴴ * P * L s) x
  have hy_sq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    have hinner_yx : (inner ℂ y (toEuclideanLin (∑ s, (L s)ᴴ * P * L s) x)).re = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hinner_yx]
    have hexp : (inner ℂ y (toEuclideanLin (∑ s, (L s)ᴴ * P * L s) x)).re =
        ∑ s, (inner ℂ (toEuclideanLin (L s) y)
          (toEuclideanLin P (toEuclideanLin (L s) x))).re := by
      simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hadj : inner ℂ y (toEuclideanLin ((L s)ᴴ * P * L s) x) =
          inner ℂ (toEuclideanLin (L s) y) (toEuclideanLin P (toEuclideanLin (L s) x)) := by
        have hmul : toEuclideanLin ((L s)ᴴ * P * L s) x =
            toEuclideanLin (L s)ᴴ (toEuclideanLin P (toEuclideanLin (L s) x)) := by
          ext i
          simp [toLpLin_apply, Matrix.mul_assoc, mulVec_mulVec]
        rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [hadj]
    rw [hexp]
    calc ∑ s, (inner ℂ (toEuclideanLin (L s) y)
            (toEuclideanLin P (toEuclideanLin (L s) x))).re
        ≤ ∑ s, ‖toEuclideanLin (L s) y‖ * ‖toEuclideanLin (L s) x‖ := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          calc (inner ℂ (toEuclideanLin (L s) y)
                  (toEuclideanLin P (toEuclideanLin (L s) x))).re
              ≤ ‖inner ℂ (toEuclideanLin (L s) y)
                  (toEuclideanLin P (toEuclideanLin (L s) x))‖ :=
                Complex.re_le_norm _
            _ ≤ ‖toEuclideanLin (L s) y‖ * ‖toEuclideanLin P (toEuclideanLin (L s) x)‖ :=
              norm_inner_le_norm _ _
            _ ≤ ‖toEuclideanLin (L s) y‖ * (‖P‖ * ‖toEuclideanLin (L s) x‖) :=
              mul_le_mul_of_nonneg_left (hP_step _) (norm_nonneg _)
            _ ≤ ‖toEuclideanLin (L s) y‖ * (1 * ‖toEuclideanLin (L s) x‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hP_op (norm_nonneg _)) (norm_nonneg _)
            _ = ‖toEuclideanLin (L s) y‖ * ‖toEuclideanLin (L s) x‖ := by ring
      _ ≤ Real.sqrt (∑ s, ‖toEuclideanLin (L s) y‖ ^ 2) *
            Real.sqrt (∑ s, ‖toEuclideanLin (L s) x‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖y‖ * ‖x‖ := by
        rw [hsum_norm_sq y, hsum_norm_sq x, Real.sqrt_sq (norm_nonneg y),
          Real.sqrt_sq (norm_nonneg x)]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hBx
  have hle : ‖y‖ ≤ ‖x‖ := by nlinarith
  exact hle

/-- Every CPTP superoperator $\Lambda$ is a contraction in trace norm:
$\|\Lambda(X)\|_1 \le \|X\|_1$. -/
theorem IsCPTP.traceNorm_le {Λ : Module.End ℂ (Matrix m m ℂ)}
    (hΛ : IsCPTP Λ) (X : Matrix m m ℂ) : (Λ X).kyFanTraceNorm ≤ X.kyFanTraceNorm := by
  classical
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Λ).mp hΛ.1
  have hcomp : ∑ s, (L s)ᴴ * L s = 1 := by
    ext i j
    have htr := hΛ.2 (single j i 1)
    have hsingle : (single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
      by_cases hij : i = j
      · subst hij; simp [trace_single_eq_same]
      · simp [hij, Ne.symm hij, trace]
    rw [hL, trace_sum, hsingle] at htr
    have hterm (s : m × m) :
        (L s * single j i 1 * (L s)ᴴ).trace = ((L s)ᴴ * L s) i j := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
      simp [Matrix.mul_apply]
    simpa [Matrix.sum_apply, hterm] using htr
  obtain ⟨P, hP_u, hPΛX⟩ := exists_unitary_mul_posSemidef (Λ X)
  let B : Matrix m m ℂ := ∑ s, (L s)ᴴ * P * L s
  have hB_norm : ‖B‖ ≤ 1 :=
    sum_kraus_opNorm_bound L hcomp P (l2OpNorm_le_one_of_mem_unitaryGroup hP_u)
  have htr_eq : (P * Λ X).trace = (B * X).trace := by
    rw [hL, Matrix.mul_sum, trace_sum]
    simp only [B, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp [Matrix.mul_assoc]
  calc (Λ X).kyFanTraceNorm = (P * Λ X).kyFanTraceNorm := (traceNorm_unitary_mul ⟨P, hP_u⟩ _).symm
    _ = ((P * Λ X).trace).re := hPΛX.traceNorm_eq_re_trace
    _ = ((B * X).trace).re := by rw [htr_eq]
    _ ≤ (B * X).kyFanTraceNorm := re_trace_le_traceNorm (B * X)
    _ ≤ ‖B‖ * X.kyFanTraceNorm := traceNorm_mul_le_l2OpNorm_mul_traceNorm B X
    _ ≤ 1 * X.kyFanTraceNorm := mul_le_mul_of_nonneg_right hB_norm X.kyFanTraceNorm_nonneg
    _ = X.kyFanTraceNorm := one_mul _

end TraceNormContraction

/-! ### 3. Induced trace norm and diamond norm -/

section DiamondNorm

variable {d : Type*} [Fintype d]

/-- Induced $1 \to 1$ trace norm $\|\Psi\|_{1 \to 1} = \sup_{\|X\|_1 \le 1} \|\Psi(X)\|_1$
of a matrix superoperator $\Psi \in \mathrm{End}_{\mathbb{C}}(M_m(\mathbb{C}))$. -/
@[expose] def inducedTraceNorm {m : Type*} [Fintype m] (Ψ : Module.End ℂ (Matrix m m ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix m m ℂ, X.kyFanTraceNorm ≤ 1 ∧ r = (Ψ X).kyFanTraceNorm }

theorem inducedTraceNorm_def {m : Type*} [Fintype m] (Ψ : Module.End ℂ (Matrix m m ℂ)) :
    inducedTraceNorm Ψ =
      sSup { r : ℝ | ∃ X : Matrix m m ℂ, X.kyFanTraceNorm ≤ 1 ∧ r = (Ψ X).kyFanTraceNorm } := rfl

private lemma traceNorm_finset_sum_le {ι m : Type*} [Fintype m] (s : Finset ι)
    (f : ι → Matrix m m ℂ) :
    (∑ i ∈ s, f i).kyFanTraceNorm ≤ ∑ i ∈ s, (f i).kyFanTraceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (kyFanTraceNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma ampSuperop_unit_expansion [DecidableEq d] (Φ : Module.End ℂ (Matrix d d ℂ))
    (k : Type*) [Fintype k] [DecidableEq k] (X : Matrix (d × k) (d × k) ℂ) :
    ampSuperop Φ k X =
      ∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d,
        Φ (single a b 1) i j •
          ((single i a 1 ⊗ₖ (1 : Matrix k k ℂ)) * X * (single b j 1 ⊗ₖ (1 : Matrix k k ℂ))) := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  have hX_slice : (of fun a b ↦ X (a, s) (b, s')) =
      ∑ a : d, ∑ b : d, X (a, s) (b, s') • single a b (1 : ℂ) := by
    ext u v
    simp only [of_apply, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single u (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])]
    rw [Fintype.sum_eq_single v (fun b hb ↦ by simp [hb])]
    simp
  rw [ampSuperop_apply, hX_slice, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r']
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, single_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single s']
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single s]
            · simp [mul_comm]
            · intro v _ hv; simp [Ne.symm hv]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · intro u _ hu
            exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hu]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro v _ hv; simp [hv]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hu]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro j _ hj
      have hzero : ((single r a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
          (single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))) (r, s) (r', s') = 0 := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, single_apply,
          Matrix.one_apply]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hj]
      rw [hzero, mul_zero]
    · intro hr'; exact False.elim (hr' (Finset.mem_univ r'))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
        (single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))) (r, s) (r', s') = 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, single_apply,
        Matrix.one_apply]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [hi]
    rw [hzero, mul_zero]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

private lemma l2OpNorm_single_kronecker_one [DecidableEq d] (i a : d)
    (k : Type*) [Fintype k] [DecidableEq k] :
    ‖(single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖WithLp.toLp 2 ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ WithLp.ofLp x)‖ ≤ 1 * ‖x‖
  rw [one_mul]
  have hnorm_x : ∑ p : d × k, ‖x p‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hnorm_y :
      ‖WithLp.toLp 2 ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ WithLp.ofLp x)‖ ^ 2 ≤
        ∑ p : d × k, ‖x p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [mulVec, dotProduct, kroneckerMap_apply, single_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_comm]
      gcongr with s _
      have hval : (∑ u : d, ∑ v : k,
          ((if i = i ∧ a = u then (1 : ℂ) else 0) * if s = v then 1 else 0) * x (u, v)) =
          x (a, s) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hs; exact False.elim (hs (Finset.mem_univ s))
        · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hu]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      rw [hval]
      exact Finset.single_le_sum (f := fun y : d ↦ ‖x.ofLp (y, s)‖ ^ 2)
        (fun y _ ↦ sq_nonneg ‖x.ofLp (y, s)‖) (Finset.mem_univ a)
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Ne.symm hr]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hnorm_x] at hnorm_y
  nlinarith [norm_nonneg
    (WithLp.toLp 2 ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ WithLp.ofLp x)), norm_nonneg x]

private lemma ampSuperop_traceNorm_le_uniform [DecidableEq d]
    (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) [Fintype k]
    (X : Matrix (d × k) (d × k) ℂ) :
    (ampSuperop Φ k X).kyFanTraceNorm ≤
      (∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d, ‖Φ (single a b 1) i j‖) * X.kyFanTraceNorm := by
  classical
  rw [ampSuperop_unit_expansion]
  calc (∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d,
        Φ (single a b 1) i j •
          ((single i a 1 ⊗ₖ (1 : Matrix k k ℂ)) * X *
            (single b j 1 ⊗ₖ (1 : Matrix k k ℂ)))).kyFanTraceNorm
      ≤ ∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d,
          (Φ (single a b 1) i j •
            ((single i a 1 ⊗ₖ (1 : Matrix k k ℂ)) * X *
              (single b j 1 ⊗ₖ (1 : Matrix k k ℂ)))).kyFanTraceNorm := by
        refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact traceNorm_finset_sum_le _ _
    _ ≤ ∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d, ‖Φ (single a b 1) i j‖ * X.kyFanTraceNorm := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [kyFanTraceNorm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hstep1 : ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
            (single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))).kyFanTraceNorm ≤
            ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X).kyFanTraceNorm *
              ‖(single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))‖ :=
          traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
        have hstep2 : ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X).kyFanTraceNorm ≤
            ‖(single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))‖ * X.kyFanTraceNorm :=
          traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _
        have h1 := l2OpNorm_single_kronecker_one i a k
        have h2 := l2OpNorm_single_kronecker_one b j k
        nlinarith [kyFanTraceNorm_nonneg X,
          kyFanTraceNorm_nonneg ((single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X),
          norm_nonneg (single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)),
          norm_nonneg (single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))]
    _ = (∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d, ‖Φ (single a b 1) i j‖) * X.kyFanTraceNorm := by
        simp [Finset.sum_mul]

private lemma bddAbove_inducedTraceNorm {m : Type*} [Fintype m]
    (Ψ : Module.End ℂ (Matrix m m ℂ)) :
    BddAbove { r : ℝ | ∃ X : Matrix m m ℂ, X.kyFanTraceNorm ≤ 1 ∧ r = (Ψ X).kyFanTraceNorm } := by
  classical
  let e : (m × Unit) ≃ m := Equiv.prodPUnit m
  let C : ℝ := ∑ a : m, ∑ b : m, ∑ i : m, ∑ j : m, ‖Ψ (single a b 1) i j‖
  refine ⟨C, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hamp : (ampSuperop Ψ Unit (X.submatrix e e)).kyFanTraceNorm = (Ψ X).kyFanTraceNorm := by
    have hmat : ampSuperop Ψ Unit (X.submatrix e e) = (Ψ X).submatrix e e := by
      ext p q; rfl
    rw [hmat, traceNorm_submatrix_equiv]
  calc (Ψ X).kyFanTraceNorm = (ampSuperop Ψ Unit (X.submatrix e e)).kyFanTraceNorm := hamp.symm
    _ ≤ C * (X.submatrix e e).kyFanTraceNorm := ampSuperop_traceNorm_le_uniform Ψ Unit _
    _ = C * X.kyFanTraceNorm := by rw [traceNorm_submatrix_equiv]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hX
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = C := mul_one _

theorem inducedTraceNorm_nonneg {m : Type*} [Fintype m] (Ψ : Module.End ℂ (Matrix m m ℂ)) :
    0 ≤ inducedTraceNorm Ψ := by
  refine le_csSup (bddAbove_inducedTraceNorm Ψ) ?_
  exact ⟨0, by simp, by simp⟩

theorem apply_traceNorm_le_inducedTraceNorm_mul_traceNorm {m : Type*} [Fintype m]
    (Ψ : Module.End ℂ (Matrix m m ℂ)) (X : Matrix m m ℂ) :
    (Ψ X).kyFanTraceNorm ≤ inducedTraceNorm Ψ * X.kyFanTraceNorm := by
  by_cases hX0 : X = 0
  · simp [hX0]
  have hpos : 0 < X.kyFanTraceNorm := traceNorm_pos_iff_ne_zero.mpr hX0
  let Y : Matrix m m ℂ := (X.kyFanTraceNorm⁻¹ : ℂ) • X
  have hY : Y.kyFanTraceNorm ≤ 1 := by
    rw [kyFanTraceNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hle : (Ψ Y).kyFanTraceNorm ≤ inducedTraceNorm Ψ :=
    le_csSup (bddAbove_inducedTraceNorm Ψ) ⟨Y, hY, rfl⟩
  have hΨY : (Ψ Y).kyFanTraceNorm = X.kyFanTraceNorm⁻¹ * (Ψ X).kyFanTraceNorm := by
    rw [map_smul, kyFanTraceNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hΨY, inv_mul_le_iff₀ hpos] at hle
  linarith

theorem inducedTraceNorm_le_of_forall {m : Type*} [Fintype m]
    (Ψ : Module.End ℂ (Matrix m m ℂ)) {C : ℝ}
    (h : ∀ X : Matrix m m ℂ, X.kyFanTraceNorm ≤ 1 → (Ψ X).kyFanTraceNorm ≤ C) :
    inducedTraceNorm Ψ ≤ C := by
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  exact h X hX

/-- The completely bounded trace norm (**diamond norm**)
$\|\Phi\|_\diamond = \sup_{n \ge 1} \|\Phi \otimes \mathrm{id}_{\mathrm{Fin}\,n}\|_{1 \to 1}$
of a matrix superoperator $\Phi \in \mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$. -/
@[expose] def diamondNorm (Φ : Module.End ℂ (Matrix d d ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (X : Matrix (d × Fin (n + 1)) (d × Fin (n + 1)) ℂ),
    X.kyFanTraceNorm ≤ 1 ∧ r = (ampSuperop Φ (Fin (n + 1)) X).kyFanTraceNorm }

theorem diamondNorm_def (Φ : Module.End ℂ (Matrix d d ℂ)) :
    diamondNorm Φ =
      sSup { r : ℝ | ∃ (n : ℕ) (X : Matrix (d × Fin (n + 1)) (d × Fin (n + 1)) ℂ),
        X.kyFanTraceNorm ≤ 1 ∧ r = (ampSuperop Φ (Fin (n + 1)) X).kyFanTraceNorm } := rfl

private lemma bddAbove_diamondNorm (Φ : Module.End ℂ (Matrix d d ℂ)) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (X : Matrix (d × Fin (n + 1)) (d × Fin (n + 1)) ℂ),
      X.kyFanTraceNorm ≤ 1 ∧ r = (ampSuperop Φ (Fin (n + 1)) X).kyFanTraceNorm } := by
  classical
  let C : ℝ := ∑ a : d, ∑ b : d, ∑ i : d, ∑ j : d, ‖Φ (single a b 1) i j‖
  refine ⟨C, ?_⟩
  rintro r ⟨n, X, hX, rfl⟩
  calc (ampSuperop Φ (Fin (n + 1)) X).kyFanTraceNorm
      ≤ C * X.kyFanTraceNorm := ampSuperop_traceNorm_le_uniform Φ (Fin (n + 1)) X
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hX
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = C := mul_one _

theorem diamondNorm_nonneg (Φ : Module.End ℂ (Matrix d d ℂ)) : 0 ≤ diamondNorm Φ := by
  refine le_csSup (bddAbove_diamondNorm Φ) ?_
  exact ⟨0, 0, by simp, by simp⟩

theorem inducedTraceNorm_ampSuperop_le_diamondNorm (Φ : Module.End ℂ (Matrix d d ℂ))
    (k : Type*) [Fintype k] :
    inducedTraceNorm (ampSuperop Φ k) ≤ diamondNorm Φ := by
  by_cases hk : Nonempty k
  · have hpos : 0 < Fintype.card k := Fintype.card_pos
    let n : ℕ := Fintype.card k - 1
    have hn : Fintype.card k = n + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
    let ek : k ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
    let e : (d × k) ≃ (d × Fin (n + 1)) := Equiv.prodCongr (Equiv.refl d) ek
    refine inducedTraceNorm_le_of_forall _ fun X hX ↦ ?_
    have hreindex : ampSuperop Φ (Fin (n + 1)) (X.submatrix e.symm e.symm) =
        (ampSuperop Φ k X).submatrix e.symm e.symm := by
      ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
      simp only [ampSuperop_apply, submatrix_apply, e, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, Equiv.coe_refl]
      congr 1
    have hnorm_eq : (ampSuperop Φ k X).kyFanTraceNorm =
        (ampSuperop Φ (Fin (n + 1)) (X.submatrix e.symm e.symm)).kyFanTraceNorm := by
      rw [hreindex, traceNorm_submatrix_equiv]
    rw [hnorm_eq]
    refine le_csSup (bddAbove_diamondNorm Φ) ⟨n, X.submatrix e.symm e.symm, ?_, rfl⟩
    rwa [traceNorm_submatrix_equiv]
  · rw [not_nonempty_iff] at hk
    refine inducedTraceNorm_le_of_forall _ fun X _ ↦ ?_
    simp [diamondNorm_nonneg Φ]

theorem apply_ampSuperop_traceNorm_le_diamondNorm_mul_traceNorm
    (Φ : Module.End ℂ (Matrix d d ℂ)) (k : Type*) [Fintype k]
    (X : Matrix (d × k) (d × k) ℂ) :
    (ampSuperop Φ k X).kyFanTraceNorm ≤ diamondNorm Φ * X.kyFanTraceNorm := by
  calc (ampSuperop Φ k X).kyFanTraceNorm
      ≤ inducedTraceNorm (ampSuperop Φ k) * X.kyFanTraceNorm :=
        apply_traceNorm_le_inducedTraceNorm_mul_traceNorm _ _
    _ ≤ diamondNorm Φ * X.kyFanTraceNorm :=
        mul_le_mul_of_nonneg_right (inducedTraceNorm_ampSuperop_le_diamondNorm Φ k)
          X.kyFanTraceNorm_nonneg

theorem diamondNorm_le_of_forall (Φ : Module.End ℂ (Matrix d d ℂ)) {C : ℝ}
    (h : ∀ (n : ℕ) (X : Matrix (d × Fin (n + 1)) (d × Fin (n + 1)) ℂ),
      X.kyFanTraceNorm ≤ 1 → (ampSuperop Φ (Fin (n + 1)) X).kyFanTraceNorm ≤ C) :
    diamondNorm Φ ≤ C := by
  refine csSup_le ⟨0, ⟨0, 0, by simp, by simp⟩⟩ ?_
  rintro r ⟨n, X, hX, rfl⟩
  exact h n X hX

@[simp]
theorem diamondNorm_zero : diamondNorm (0 : Module.End ℂ (Matrix d d ℂ)) = 0 := by
  apply le_antisymm _ (diamondNorm_nonneg _)
  refine diamondNorm_le_of_forall _ fun n X _ ↦ ?_
  have h0 : ampSuperop (0 : Module.End ℂ (Matrix d d ℂ)) (Fin (n + 1)) X = 0 := by
    ext p q; rfl
  simp [h0]

@[simp]
theorem diamondNorm_neg (Φ : Module.End ℂ (Matrix d d ℂ)) : diamondNorm (-Φ) = diamondNorm Φ := by
  simp only [diamondNorm_def]
  congr 1
  ext r
  constructor <;> rintro ⟨n, X, hX, rfl⟩ <;> refine ⟨n, X, hX, ?_⟩
  · have hneg : ampSuperop (-Φ) (Fin (n + 1)) X = -ampSuperop Φ (Fin (n + 1)) X := by
      ext p q; rfl
    rw [hneg, kyFanTraceNorm_neg]
  · have hneg : ampSuperop (-Φ) (Fin (n + 1)) X = -ampSuperop Φ (Fin (n + 1)) X := by
      ext p q; rfl
    rw [hneg, kyFanTraceNorm_neg]

theorem diamondNorm_smul (c : ℂ) (Φ : Module.End ℂ (Matrix d d ℂ)) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  by_cases hc : c = 0
  · simp [hc, diamondNorm_zero]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  apply le_antisymm
  · refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
    rw [ampSuperop_smul, LinearMap.smul_apply, kyFanTraceNorm_smul]
    exact mul_le_mul_of_nonneg_left
      ((apply_ampSuperop_traceNorm_le_diamondNorm_mul_traceNorm Φ _ X).trans
        ((mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Φ)).trans (mul_one _).le))
      (norm_nonneg c)
  · rw [← le_inv_mul_iff₀ hc_pos]
    refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
    have hsmul : ampSuperop Φ (Fin (n + 1)) X =
        c⁻¹ • ampSuperop (c • Φ) (Fin (n + 1)) X := by
      rw [ampSuperop_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hsmul, kyFanTraceNorm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_left
      ((apply_ampSuperop_traceNorm_le_diamondNorm_mul_traceNorm (c • Φ) _ X).trans
        ((mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg (c • Φ))).trans (mul_one _).le))
      (inv_nonneg.mpr hc_pos.le)

theorem diamondNorm_add_le (Φ Ψ : Module.End ℂ (Matrix d d ℂ)) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
  rw [ampSuperop_add, LinearMap.add_apply]
  exact (kyFanTraceNorm_add_le _ _).trans
    (add_le_add
      ((apply_ampSuperop_traceNorm_le_diamondNorm_mul_traceNorm Φ _ X).trans
        ((mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Φ)).trans (mul_one _).le))
      ((apply_ampSuperop_traceNorm_le_diamondNorm_mul_traceNorm Ψ _ X).trans
        ((mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Ψ)).trans (mul_one _).le)))

theorem diamondNorm_sub_le (Φ Ψ : Module.End ℂ (Matrix d d ℂ)) :
    diamondNorm (Φ - Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [sub_eq_add_neg, ← diamondNorm_neg Ψ]
  exact diamondNorm_add_le Φ (-Ψ)

private lemma kronecker_one_mem_unitaryGroup [DecidableEq d] {U : Matrix d d ℂ}
    (hU : U ∈ unitaryGroup d ℂ) (k : Type*) [Fintype k] [DecidableEq k] :
    (U ⊗ₖ (1 : Matrix k k ℂ)) ∈ unitaryGroup (d × k) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Matrix.one_apply]
  have hU1 : (U * Uᴴ) i₁ i₂ = if i₁ = i₂ then 1 else 0 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Finset.sum_comm, Finset.sum_eq_single j₁]
    · simpa [Matrix.mul_apply, conjTranspose_apply] using hU1
    · intro r _ hr; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]
    · intro hj₁; exact False.elim (hj₁ (Finset.mem_univ j₁))
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hj (congr_arg Prod.snd h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr1 : j₁ = r <;> by_cases hr2 : j₂ = r <;> simp_all

/-- Every unitary conjugation channel $\mathrm{Ad}_U$ on a nonempty finite system has diamond norm
equal to $1$. -/
theorem diamondNorm_adUnitary [DecidableEq d] [Nonempty d] {U : Matrix d d ℂ}
    (hU : U ∈ unitaryGroup d ℂ) : diamondNorm (adUnitary U) = 1 := by
  apply le_antisymm
  · refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
    rw [ampSuperop_adUnitary, adUnitary_apply]
    let Uk : unitaryGroup (d × Fin (n + 1)) ℂ :=
      ⟨U ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        kronecker_one_mem_unitaryGroup hU (Fin (n + 1))⟩
    have hstar : ((star Uk : unitaryGroup (d × Fin (n + 1)) ℂ) :
        Matrix (d × Fin (n + 1)) (d × Fin (n + 1)) ℂ) =
        (U ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))ᴴ := rfl
    rw [← hstar, traceNorm_mul_unitary _ (star Uk), traceNorm_unitary_mul Uk]
    exact hX
  · obtain ⟨i₀⟩ := ‹Nonempty d›
    let X : Matrix (d × Fin 1) (d × Fin 1) ℂ := single (i₀, 0) (i₀, 0) 1
    have hdiag : X = diagonal fun p ↦ if p = (i₀, 0) then (1 : ℂ) else 0 := by
      ext p q; simp [X, single_apply, diagonal_apply]; grind
    have hX : X.kyFanTraceNorm ≤ 1 := by
      rw [hdiag, traceNorm_diagonal, Fintype.sum_eq_single (i₀, 0) (fun p hp ↦ by simp [hp])]
      simp
    have hnorm1 : (ampSuperop (adUnitary U) (Fin 1) X).kyFanTraceNorm = 1 := by
      rw [ampSuperop_adUnitary, adUnitary_apply]
      let Uk : unitaryGroup (d × Fin 1) ℂ :=
        ⟨U ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ),
          kronecker_one_mem_unitaryGroup hU (Fin 1)⟩
      have hstar : ((star Uk : unitaryGroup (d × Fin 1) ℂ) :
          Matrix (d × Fin 1) (d × Fin 1) ℂ) =
          (U ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ := rfl
      rw [← hstar, traceNorm_mul_unitary _ (star Uk), traceNorm_unitary_mul Uk, hdiag,
        traceNorm_diagonal, Fintype.sum_eq_single (i₀, 0) (fun p hp ↦ by simp [hp])]
      simp
    calc (1 : ℝ) = (ampSuperop (adUnitary U) (Fin 1) X).kyFanTraceNorm := hnorm1.symm
      _ ≤ diamondNorm (adUnitary U) := le_csSup (bddAbove_diamondNorm _) ⟨0, X, hX, rfl⟩

/-- Every CPTP superoperator $\Lambda$ on a nonempty finite system has diamond norm equal to $1$. -/
theorem IsCPTP.diamondNorm_eq_one [Nonempty d]
    {Λ : Module.End ℂ (Matrix d d ℂ)} (hΛ : IsCPTP Λ) : diamondNorm Λ = 1 := by
  classical
  apply le_antisymm
  · refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
    exact ((isCPTP_ampSuperop hΛ).traceNorm_le X).trans hX
  · obtain ⟨i₀⟩ := ‹Nonempty d›
    let X : Matrix (d × Fin 1) (d × Fin 1) ℂ := single (i₀, 0) (i₀, 0) 1
    have hdiag : X = diagonal fun p ↦ if p = (i₀, 0) then (1 : ℂ) else 0 := by
      ext p q; simp [X, single_apply, diagonal_apply]; grind
    have hX : X.kyFanTraceNorm ≤ 1 := by
      rw [hdiag, traceNorm_diagonal]
      rw [Fintype.sum_eq_single (i₀, 0) (fun p hp ↦ by simp [hp])]
      simp
    have hpsd : X.PosSemidef := by
      rw [hdiag]; exact PosSemidef.diagonal fun p ↦ by split_ifs <;> norm_num
    have hamp_psd : (ampSuperop Λ (Fin 1) X).PosSemidef :=
      (isCompletelyPositive_ampSuperop hΛ.1).posSemidef hpsd
    have hnorm1 : (ampSuperop Λ (Fin 1) X).kyFanTraceNorm = 1 := by
      rw [hamp_psd.traceNorm_eq_re_trace, (isCPTP_ampSuperop hΛ).2 X]
      simp [X, trace_single_eq_same]
    calc (1 : ℝ) = (ampSuperop Λ (Fin 1) X).kyFanTraceNorm := hnorm1.symm
      _ ≤ diamondNorm Λ := le_csSup (bddAbove_diamondNorm _) ⟨0, X, hX, rfl⟩

end DiamondNorm

/-! ### 4. Exact diamond distance for depolarizing channels -/

section DepolarizingDistance

variable {d : Type*} [Fintype d] [DecidableEq d]

private def weylShiftOp (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  of fun x y ↦
    if x.1 = (y.1 + a.1) % n then
      Complex.exp (2 * Real.pi * Complex.I * (b.1 * x.1 : ℂ) / (n : ℂ))
    else 0

private lemma fin_eq_of_add_mod_eq {n : ℕ} (hn : 0 < n) {x y a : Fin n}
    (hx : x.1 = (y.1 + a.1) % n) : y = ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩ := by
  ext; dsimp
  have hy2 := y.2; have ha2 := a.2
  rw [hx]
  by_cases hya : y.1 + a.1 < n
  · rw [Nat.mod_eq_of_lt hya]
    have h1 : y.1 + a.1 + (n - a.1) = y.1 + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hy2]
  · have hmod : (y.1 + a.1) % n = y.1 + a.1 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : y.1 + a.1 - n + (n - a.1) = y.1 := by omega
    rw [h1, Nat.mod_eq_of_lt hy2]

private lemma add_mod_eq_of_fin_eq {n : ℕ} (x a : Fin n) :
    x.1 = (((x.1 + (n - a.1)) % n) + a.1) % n := by
  have hx2 := x.2; have ha2 := a.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : x.1 + (n - a.1) + a.1 = x.1 + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx2]

private lemma weylShiftOp_mem_unitaryGroup {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    weylShiftOp n a b ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, weylShiftOp, of_apply, conjTranspose_apply, Matrix.one_apply]
  let z₀ : Fin n := ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
  have hz₀ : x.1 = (z₀.1 + a.1) % n := add_mod_eq_of_fin_eq x a
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single z₀]
    · simp only [hz₀, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul,
        map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_add]
      rw [← hz₀]
      have harg : (2 * Real.pi * Complex.I * (b.1 * x.1 : ℂ) / (n : ℂ)) +
          (2 * Real.pi * -Complex.I * (b.1 * x.1 : ℂ) / (n : ℂ)) = 0 := by ring
      rw [harg, Complex.exp_zero]
    · intro z _ hz
      have hnot : x.1 ≠ (z.1 + a.1) % n := fun hm ↦ hz (fin_eq_of_add_mod_eq hn hm)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ z₀))
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : x.1 = (z.1 + a.1) % n
    · have h2 : y.1 ≠ (z.1 + a.1) % n := fun hm ↦
        hxy ((Fin.ext h1 : x = ⟨(z.1 + a.1) % n, Nat.mod_lt _ hn⟩).trans
          (Fin.ext hm : y = ⟨(z.1 + a.1) % n, Nat.mod_lt _ hn⟩).symm)
      simp [h1, h2]
    · simp [h1]

private lemma sum_weylShiftOp_conj_eq_depolarizingZero {n : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ((n ^ 2 : ℂ)⁻¹) •
      ∑ a : Fin n, ∑ b : Fin n, weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ =
      depolarizingChannel (Fin n) 0 X := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext x y
  simp only [depolarizingChannel_zero_apply, Fintype.card_fin]
  have hterm : ∀ a b : Fin n,
      (weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ) x y =
        Complex.exp (2 * Real.pi * Complex.I * (b.1 * ((x.1 : ℤ) - (y.1 : ℤ)) : ℂ) / (n : ℂ)) *
          X ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
            ⟨(y.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩ := by
    intro a b
    let u₀ : Fin n := ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
    let v₀ : Fin n := ⟨(y.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
    have hu₀ : x.1 = (u₀.1 + a.1) % n := add_mod_eq_of_fin_eq x a
    have hv₀ : y.1 = (v₀.1 + a.1) % n := add_mod_eq_of_fin_eq y a
    simp only [Matrix.mul_apply, weylShiftOp, of_apply, conjTranspose_apply]
    rw [Finset.sum_eq_single v₀]
    · simp only [hv₀, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_eq_single u₀]
      · simp only [hu₀, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul,
          map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
        have hu1 : ⟨((u₀.1 + a.1) % n + (n - a.1)) % n, Nat.mod_lt _ hn⟩ = u₀ :=
          (fin_eq_of_add_mod_eq hn (x := ⟨(u₀.1 + a.1) % n, Nat.mod_lt _ hn⟩) rfl).symm
        have hv1 : ⟨((v₀.1 + a.1) % n + (n - a.1)) % n, Nat.mod_lt _ hn⟩ = v₀ :=
          (fin_eq_of_add_mod_eq hn (x := ⟨(v₀.1 + a.1) % n, Nat.mod_lt _ hn⟩) rfl).symm
        rw [mul_right_comm, ← Complex.exp_add, hu1, hv1]
        congr 2
        rw [← hu₀, ← hv₀]
        push_cast
        ring
      · intro u _ hu
        have hnot : x.1 ≠ (u.1 + a.1) % n := fun hm ↦ hu (fin_eq_of_add_mod_eq hn hm)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ u₀))
    · intro v _ hv
      have hnot : y.1 ≠ (v.1 + a.1) % n := fun hm ↦ hv (fin_eq_of_add_mod_eq hn hm)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ v₀))
  have hlhs : (((n ^ 2 : ℂ)⁻¹) •
      ∑ a : Fin n, ∑ b : Fin n, weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ) x y =
      (n ^ 2 : ℂ)⁻¹ *
        ∑ a : Fin n, ∑ b : Fin n, (weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ) x y := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hlhs]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, mul_zero, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hshift : (∑ a : Fin n, X ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
        ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩) = X.trace := by
      let σ : Fin n ≃ Fin n :=
        { toFun := fun a ↦ ⟨(x.1 + (n - a.1)) % n, Nat.mod_lt _ hn⟩
          invFun := fun u ↦ ⟨(x.1 + (n - u.1)) % n, Nat.mod_lt _ hn⟩
          left_inv := fun a ↦ by
            have hcomm : x.1 = (a.1 + (x.1 + (n - a.1)) % n) % n := by
              rw [Nat.add_comm]; exact add_mod_eq_of_fin_eq x a
            exact (fin_eq_of_add_mod_eq hn hcomm).symm
          right_inv := fun u ↦ by
            have hcomm : x.1 = (u.1 + (x.1 + (n - u.1)) % n) % n := by
              rw [Nat.add_comm]; exact add_mod_eq_of_fin_eq x u
            exact (fin_eq_of_add_mod_eq hn hcomm).symm }
      have hcomp := Equiv.sum_comp σ fun u ↦ X u u
      simp only [σ, Equiv.coe_fn_mk] at hcomp
      exact hcomp
    rw [← Finset.mul_sum, hshift]
    rw [Matrix.smul_apply, Matrix.one_apply_eq x, smul_eq_mul, mul_one]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.one_apply, hxy, ↓reduceIte, smul_eq_mul, mul_zero]
    have hgeom : ∑ b : Fin n,
        Complex.exp (2 * Real.pi * Complex.I *
          (b.1 * ((x.1 : ℤ) - (y.1 : ℤ)) : ℂ) / (n : ℂ)) = 0 := by
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) / (n : ℂ))
      have hζ_pow : ζ ^ n = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) / (n : ℂ)) =
            ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp
        rw [harg]
        simpa using Complex.exp_int_mul_two_pi_mul_I ((x.1 : ℤ) - (y.1 : ℤ))
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hk' : ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) = (k : ℂ) * (n : ℂ) := by
          have hmul := congrArg (fun z : ℂ ↦ z * (n : ℂ)) hk
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hcancel : (2 * Real.pi * Complex.I * ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) / (n : ℂ)) *
              (n : ℂ) = 2 * Real.pi * Complex.I * ((x.1 : ℤ) - (y.1 : ℤ) : ℂ) :=
            div_mul_cancel₀ _ hn0
          rw [hcancel] at hmul
          have hre := congrArg (fun z : ℂ ↦ z / (2 * Real.pi * Complex.I)) hmul
          rw [mul_div_cancel_left₀ _ hpi] at hre
          calc ((x.1 : ℤ) - (y.1 : ℤ) : ℂ)
              = (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) / (2 * Real.pi * Complex.I) := hre
            _ = (k : ℂ) * (n : ℂ) := by field_simp
        have hk_int : (x.1 : ℤ) - (y.1 : ℤ) = k * n := by exact_mod_cast hk'
        have hx2 := x.2; have hy2 := y.2
        have hdiff : |(x.1 : ℤ) - (y.1 : ℤ)| < n := abs_lt.mpr ⟨by omega, by omega⟩
        have hdvd : (n : ℤ) ∣ (x.1 : ℤ) - (y.1 : ℤ) := ⟨k, by linarith⟩
        have hzero : (x.1 : ℤ) - (y.1 : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hdiff
        exact hxy (Fin.ext (by omega))
      have hsum_geom : ∑ b : Fin n, ζ ^ b.1 = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
      convert hsum_geom using 2 with b
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_eq_zero (fun a _ ↦ by rw [hgeom, zero_mul]), mul_zero]

private lemma diamondNorm_depolarizingChannel_one_sub_zero_fin {n : ℕ} (hn : 0 < n) :
    diamondNorm (depolarizingChannel (Fin n) 1 - depolarizingChannel (Fin n) 0) =
      2 * (1 - 1 / (n : ℝ) ^ 2) := by
  have hn0C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith
  have hnonneg_coeff : 0 ≤ 1 - 1 / (n : ℝ) ^ 2 := by
    have hdiv_le : 1 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1le
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm
  · have hdecomp : depolarizingChannel (Fin n) 1 - depolarizingChannel (Fin n) 0 =
        (1 - ((n ^ 2 : ℂ)⁻¹)) • adUnitary (weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩) -
          ((n ^ 2 : ℂ)⁻¹) •
            ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩), adUnitary (weylShiftOp n p.1 p.2) := by
      ext X i j
      have h00 : weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩ = 1 := by
        ext x y
        simp only [weylShiftOp, of_apply, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt y.2,
          Fin.val_inj]
        by_cases hxy : x = y <;> simp [hxy]
      have hD0 := congr_fun₂ (sum_weylShiftOp_conj_eq_depolarizingZero hn X) i j
      have hsplit : (∑ a : Fin n, ∑ b : Fin n, weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ) =
          X + ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩),
            weylShiftOp n p.1 p.2 * X * (weylShiftOp n p.1 p.2)ᴴ := by
        have hprod : (∑ a : Fin n, ∑ b : Fin n, weylShiftOp n a b * X * (weylShiftOp n a b)ᴴ) =
            ∑ p : Fin n × Fin n, weylShiftOp n p.1 p.2 * X * (weylShiftOp n p.1 p.2)ᴴ :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦
            weylShiftOp n p.1 p.2 * X * (weylShiftOp n p.1 p.2)ᴴ)).symm
        rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩))]
        simp [h00, conjTranspose_one]
      rw [hsplit] at hD0
      have hsub : (depolarizingChannel (Fin n) 1 - depolarizingChannel (Fin n) 0) X i j =
          X i j - depolarizingChannel (Fin n) 0 X i j := by
        change (depolarizingChannel (Fin n) 1 X - depolarizingChannel (Fin n) 0 X) i j =
          X i j - depolarizingChannel (Fin n) 0 X i j
        rw [depolarizingChannel_one_apply]
        rfl
      have hrhs : ((1 - ((n ^ 2 : ℂ)⁻¹)) • adUnitary (weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩) -
            ((n ^ 2 : ℂ)⁻¹) •
              ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩), adUnitary (weylShiftOp n p.1 p.2)) X i j =
          (1 - (n ^ 2 : ℂ)⁻¹) * X i j -
            (n ^ 2 : ℂ)⁻¹ * (∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩),
              weylShiftOp n p.1 p.2 * X * (weylShiftOp n p.1 p.2)ᴴ) i j := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          adUnitary_apply, h00, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
        rfl
      rw [hsub, hrhs]
      change (n ^ 2 : ℂ)⁻¹ * (X i j + (∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩),
        weylShiftOp n p.1 p.2 * X * (weylShiftOp n p.1 p.2)ᴴ) i j) =
        depolarizingChannel (Fin n) 0 X i j at hD0
      rw [← hD0]
      ring
    rw [hdecomp]
    have hsum_le : ∀ s : Finset (Fin n × Fin n),
        diamondNorm (∑ p ∈ s, adUnitary (weylShiftOp n p.1 p.2)) ≤
          ∑ p ∈ s, diamondNorm (adUnitary (weylShiftOp n p.1 p.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [diamondNorm_zero]
      | @insert p s hp ih =>
        rw [Finset.sum_insert hp, Finset.sum_insert hp]
        exact (diamondNorm_add_le _ _).trans (add_le_add_right ih _)
    have h1 : ‖(1 - ((n ^ 2 : ℂ)⁻¹))‖ = 1 - 1 / (n : ℝ) ^ 2 := by
      have hreal : (1 - ((n ^ 2 : ℂ)⁻¹)) = ((1 - 1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; simp [one_div]
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnonneg_coeff]
    have h2 : ‖((n ^ 2 : ℂ)⁻¹)‖ = 1 / (n : ℝ) ^ 2 := by
      rw [norm_inv, norm_pow, Complex.norm_natCast, one_div]
    calc diamondNorm ((1 - ((n ^ 2 : ℂ)⁻¹)) • adUnitary (weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩) -
          ((n ^ 2 : ℂ)⁻¹) •
            ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩), adUnitary (weylShiftOp n p.1 p.2))
        ≤ diamondNorm ((1 - ((n ^ 2 : ℂ)⁻¹)) • adUnitary (weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩)) +
            diamondNorm (((n ^ 2 : ℂ)⁻¹) •
              ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩), adUnitary (weylShiftOp n p.1 p.2)) :=
          diamondNorm_sub_le _ _
      _ = ‖(1 - ((n ^ 2 : ℂ)⁻¹))‖ * diamondNorm (adUnitary (weylShiftOp n ⟨0, hn⟩ ⟨0, hn⟩)) +
            ‖((n ^ 2 : ℂ)⁻¹)‖ *
              diamondNorm (∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩),
                adUnitary (weylShiftOp n p.1 p.2)) := by
          rw [diamondNorm_smul, diamondNorm_smul]
      _ ≤ (1 - 1 / (n : ℝ) ^ 2) * 1 + (1 / (n : ℝ) ^ 2) *
            ∑ p ∈ Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩),
              diamondNorm (adUnitary (weylShiftOp n p.1 p.2)) := by
          rw [h1, h2, diamondNorm_adUnitary (weylShiftOp_mem_unitaryGroup hn _ _)]
          gcongr
          exact hsum_le (Finset.univ.erase (⟨0, hn⟩, ⟨0, hn⟩))
      _ = 2 * (1 - 1 / (n : ℝ) ^ 2) := by
          simp_rw [diamondNorm_adUnitary (weylShiftOp_mem_unitaryGroup hn _ _)]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hcard : 1 ≤ n * n := Nat.mul_pos hn hn
          rw [Nat.cast_sub hcard, Nat.cast_mul, Nat.cast_one]
          simp only [one_div]
          field_simp
          ring
  · let Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      depolarizingChannel (Fin n) 1 - depolarizingChannel (Fin n) 0
    let X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then (n : ℂ)⁻¹ else 0
    let P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      (2 : ℂ) • X - 1
    have hX_sq : X * X = X := by
      ext p q
      simp only [Matrix.mul_apply, X, of_apply, Fintype.sum_prod_type]
      by_cases hp : p.1 = p.2
      · by_cases hq : q.1 = q.2
        · have hdiag_sum :
              (∑ a : Fin n, ∑ b : Fin n,
                (if a = b then (n : ℂ)⁻¹ else 0) * if a = b then (n : ℂ)⁻¹ else 0) = (n : ℂ)⁻¹ := by
            have hinner : ∀ a : Fin n, (∑ b : Fin n,
                (if a = b then (n : ℂ)⁻¹ else 0) * if a = b then (n : ℂ)⁻¹ else 0) =
                (n : ℂ)⁻¹ * (n : ℂ)⁻¹ := fun a ↦ by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · intro ha; exact False.elim (ha (Finset.mem_univ a))
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
          simpa [hp, hq] using hdiag_sum
        · simp only [hq, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · simp only [hp, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hX_herm : X.IsHermitian := by
      ext p q
      simp only [conjTranspose_apply, X, of_apply]
      by_cases hp : p.1 = p.2 ∧ q.1 = q.2
      · simp [hp]
      · have hq : ¬(q.1 = q.2 ∧ p.1 = p.2) := fun h ↦ hp ⟨h.2, h.1⟩
        simp [hp, hq]
    have hX_tr : X.trace = 1 := by
      simp only [trace, diag_apply, X, of_apply, Fintype.sum_prod_type, and_self]
      have hinner : ∀ a : Fin n, (∑ b : Fin n, if a = b then (n : ℂ)⁻¹ else 0) = (n : ℂ)⁻¹ :=
        fun a ↦ by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn0C
    have hX_psd : X.PosSemidef := by
      have hsq : X = Xᴴ * X := by rw [hX_herm.eq, hX_sq]
      exact hsq ▸ posSemidef_conjTranspose_mul_self X
    have hX_norm : X.kyFanTraceNorm ≤ 1 := by
      rw [hX_psd.traceNorm_eq_re_trace, hX_tr]; simp
    have hP_u : P ∈ unitaryGroup (Fin n × Fin n) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      have hPh : Pᴴ = P := by
        simp only [P, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hX_herm.eq]
        norm_num
      rw [hPh]
      have hXX : ((2 : ℂ) • X - 1) * ((2 : ℂ) • X - 1) = (4 : ℂ) • (X * X) - (4 : ℂ) • X + 1 := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
          mul_smul_comm]
        module
      rw [hXX, hX_sq]
      abel
    have hampX : ampSuperop Φ (Fin n) X =
        X - ((n ^ 2 : ℂ)⁻¹) • (1 : Matrix (Fin n × Fin n) _ ℂ) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have hslice : (of fun a b ↦ X (a, j₁) (b, j₂)) =
          (n : ℂ)⁻¹ • single j₁ j₂ (1 : ℂ) := by
        ext a b
        simp only [of_apply, X]
        by_cases h1 : a = j₁
        · subst h1
          by_cases h2 : b = j₂
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      have htr_slice : ((n : ℂ)⁻¹ • single j₁ j₂ (1 : ℂ)).trace =
          if j₁ = j₂ then (n : ℂ)⁻¹ else 0 := by
        by_cases hj : j₁ = j₂
        · subst hj; simp [trace_single_eq_same]
        · simp [trace, hj]
      have hlhs : ampSuperop Φ (Fin n) X (i₁, j₁) (i₂, j₂) =
          (of fun a b ↦ X (a, j₁) (b, j₂)) i₁ i₂ -
            depolarizingChannel (Fin n) 0 (of fun a b ↦ X (a, j₁) (b, j₂)) i₁ i₂ := by
        rw [ampSuperop_apply]
        change (depolarizingChannel (Fin n) 1 (of fun a b ↦ X (a, j₁) (b, j₂)) -
          depolarizingChannel (Fin n) 0 (of fun a b ↦ X (a, j₁) (b, j₂))) i₁ i₂ = _
        rw [depolarizingChannel_one_apply]
        rfl
      rw [hlhs, hslice, depolarizingChannel_zero_apply, htr_slice]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Fintype.card_fin]
        by_cases hi : i₁ = i₂
        · subst hi
          by_cases hij : i₁ = j₁
          · subst hij
            simp only [X, of_apply, and_self, ↓reduceIte, Matrix.smul_apply, single_apply_same,
              smul_eq_mul, mul_one, one_apply_eq, Matrix.sub_apply]
            rw [div_eq_mul_inv, ← sq, inv_pow]
          · simp only [X, of_apply, hij, Ne.symm hij, and_self, ↓reduceIte, Matrix.smul_apply,
              single_apply, smul_eq_mul, mul_zero, one_apply_eq, Matrix.sub_apply]
            rw [div_eq_mul_inv, ← sq, inv_pow]
        · simp [hi, Matrix.smul_apply, Matrix.sub_apply, single_apply, X, of_apply, eq_comm]
      · simp [hj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, single_apply, X,
          of_apply, eq_comm]
    have htr_witness : ((P * ampSuperop Φ (Fin n) X).trace).re = 2 * (1 - 1 / (n : ℝ) ^ 2) := by
      rw [hampX]
      have hprod : P * (X - ((n ^ 2 : ℂ)⁻¹) • (1 : Matrix (Fin n × Fin n) _ ℂ)) =
          ((1 - 2 * ((n ^ 2 : ℂ)⁻¹)) • X) + ((n ^ 2 : ℂ)⁻¹) • 1 := by
        simp only [P, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hX_sq,
          Matrix.one_mul, Matrix.mul_one]
        module
      rw [hprod, trace_add, trace_smul, trace_smul, hX_tr, trace_one, Fintype.card_prod,
        Fintype.card_fin]
      have hcalc : ((1 - 2 * ((n ^ 2 : ℂ)⁻¹)) * (1 : ℂ) +
          ((n ^ 2 : ℂ)⁻¹) * ((n * n : ℕ) : ℂ)) =
          ((2 * (1 - 1 / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring
      simp only [smul_eq_mul]
      rw [hcalc, Complex.ofReal_re]
    have hm : 0 < Fintype.card (Fin n) := by simpa using hn
    let k : ℕ := Fintype.card (Fin n) - 1
    have hk : Fintype.card (Fin n) = k + 1 := (Nat.succ_pred_eq_of_pos hm).symm
    let e : (Fin n × Fin n) ≃ (Fin n × Fin (k + 1)) :=
      Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hk)
    have hamp_sub : (ampSuperop Φ (Fin (k + 1)) (X.submatrix e.symm e.symm)).kyFanTraceNorm =
        (ampSuperop Φ (Fin n) X).kyFanTraceNorm := by
      have hmat : ampSuperop Φ (Fin (k + 1)) (X.submatrix e.symm e.symm) =
          (ampSuperop Φ (Fin n) X).submatrix e.symm e.symm := by
        ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        simp only [ampSuperop_apply, submatrix_apply, e, Equiv.prodCongr_symm, Equiv.refl_symm,
          Equiv.prodCongr_apply, Equiv.coe_refl]
        congr 1
      rw [hmat, traceNorm_submatrix_equiv]
    calc 2 * (1 - 1 / (n : ℝ) ^ 2)
        = ((P * ampSuperop Φ (Fin n) X).trace).re := htr_witness.symm
      _ ≤ (ampSuperop Φ (Fin n) X).kyFanTraceNorm := re_trace_unitary_mul_le_traceNorm _ hP_u
      _ = (ampSuperop Φ (Fin (k + 1)) (X.submatrix e.symm e.symm)).kyFanTraceNorm := hamp_sub.symm
      _ ≤ diamondNorm Φ := by
          refine le_csSup (bddAbove_diamondNorm Φ) ⟨k, X.submatrix e.symm e.symm, ?_, rfl⟩
          rwa [traceNorm_submatrix_equiv]

/-- Exact diamond distance for depolarizing channels:
$\|\mathcal{D}_\lambda - \mathcal{D}_0\|_\diamond = 2|\lambda|(1 - |d|^{-2})$ for every nonempty
finite system $d$. -/
theorem diamondNorm_depolarizingChannel_sub_zero [Nonempty d] (lam : ℂ) :
    diamondNorm (depolarizingChannel d lam - depolarizingChannel d 0) =
      2 * ‖lam‖ * (1 - 1 / (Fintype.card d : ℝ) ^ 2) := by
  have hsmul : depolarizingChannel d lam - depolarizingChannel d 0 =
      lam • (depolarizingChannel d 1 - depolarizingChannel d 0) := by
    ext X i j
    have h1 := congr_fun₂ (depolarizingChannel_sub_zero_apply d lam X) i j
    have h2 := congr_fun₂ (depolarizingChannel_sub_zero_apply d 1 X) i j
    simp only [one_smul] at h2
    change (depolarizingChannel d lam - depolarizingChannel d 0) X i j =
      lam * (depolarizingChannel d 1 - depolarizingChannel d 0) X i j
    rw [h1, h2]; rfl
  rw [hsmul, diamondNorm_smul]
  have hpos : 0 < Fintype.card d := Fintype.card_pos
  let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  have hreindex : diamondNorm (depolarizingChannel d 1 - depolarizingChannel d 0) =
      diamondNorm (depolarizingChannel (Fin (Fintype.card d)) 1 -
        depolarizingChannel (Fin (Fintype.card d)) 0) := by
    apply le_antisymm
    · refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
      let E : (d × Fin (n + 1)) ≃ (Fin (Fintype.card d) × Fin (n + 1)) :=
        Equiv.prodCongr e (Equiv.refl _)
      have hmat : ampSuperop (depolarizingChannel (Fin (Fintype.card d)) 1 -
          depolarizingChannel (Fin (Fintype.card d)) 0) (Fin (n + 1)) (X.submatrix E.symm E.symm) =
          (ampSuperop (depolarizingChannel d 1 - depolarizingChannel d 0) (Fin (n + 1)) X).submatrix
            E.symm E.symm := by
        ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        rw [ampSuperop_apply, submatrix_apply, ampSuperop_apply]
        change (depolarizingChannel (Fin (Fintype.card d)) 1
              (of fun a b ↦ X.submatrix E.symm E.symm (a, (i₁, r₁).2) (b, (i₂, r₂).2)) -
            depolarizingChannel (Fin (Fintype.card d)) 0
              (of fun a b ↦ X.submatrix E.symm E.symm (a, (i₁, r₁).2) (b, (i₂, r₂).2)))
              (i₁, r₁).1 (i₂, r₂).1 =
          (depolarizingChannel d 1
              (of fun a b ↦ X (a, (E.symm (i₁, r₁)).2) (b, (E.symm (i₂, r₂)).2)) -
            depolarizingChannel d 0
              (of fun a b ↦ X (a, (E.symm (i₁, r₁)).2) (b, (E.symm (i₂, r₂)).2)))
              (E.symm (i₁, r₁)).1 (E.symm (i₂, r₂)).1
        rw [depolarizingChannel_one_apply, depolarizingChannel_one_apply]
        have htr : (of fun a b ↦ X.submatrix E.symm E.symm (a, (i₁, r₁).2) (b, (i₂, r₂).2)).trace =
            (of fun a b ↦ X (a, (E.symm (i₁, r₁)).2) (b, (E.symm (i₂, r₂)).2)).trace := by
          simp only [trace, diag_apply, of_apply, submatrix_apply, E, Equiv.prodCongr_symm,
            Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl]
          exact Equiv.sum_comp e.symm fun a ↦ X (a, r₁) (a, r₂)
        simp only [Matrix.sub_apply, depolarizingChannel_zero_apply, Fintype.card_fin]
        rw [htr]
        by_cases hi : i₁ = i₂
        · subst hi; simp [E]
        · have hi' : e.symm i₁ ≠ e.symm i₂ := fun h ↦ hi (e.symm.injective h)
          simp [E, hi, hi']
      rw [← traceNorm_submatrix_equiv E.symm E.symm, ← hmat]
      refine le_csSup (bddAbove_diamondNorm _) ⟨n, X.submatrix E.symm E.symm, ?_, rfl⟩
      rwa [traceNorm_submatrix_equiv]
    · refine diamondNorm_le_of_forall _ fun n X hX ↦ ?_
      let E : (d × Fin (n + 1)) ≃ (Fin (Fintype.card d) × Fin (n + 1)) :=
        Equiv.prodCongr e (Equiv.refl _)
      have hmat : ampSuperop (depolarizingChannel d 1 - depolarizingChannel d 0) (Fin (n + 1))
          (X.submatrix E E) =
          (ampSuperop (depolarizingChannel (Fin (Fintype.card d)) 1 -
            depolarizingChannel (Fin (Fintype.card d)) 0) (Fin (n + 1)) X).submatrix E E := by
        ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        rw [ampSuperop_apply, submatrix_apply, ampSuperop_apply]
        change (depolarizingChannel d 1
              (of fun a b ↦ X.submatrix E E (a, (i₁, r₁).2) (b, (i₂, r₂).2)) -
            depolarizingChannel d 0
              (of fun a b ↦ X.submatrix E E (a, (i₁, r₁).2) (b, (i₂, r₂).2)))
              (i₁, r₁).1 (i₂, r₂).1 =
          (depolarizingChannel (Fin (Fintype.card d)) 1
              (of fun a b ↦ X (a, (E (i₁, r₁)).2) (b, (E (i₂, r₂)).2)) -
            depolarizingChannel (Fin (Fintype.card d)) 0
              (of fun a b ↦ X (a, (E (i₁, r₁)).2) (b, (E (i₂, r₂)).2)))
              (E (i₁, r₁)).1 (E (i₂, r₂)).1
        rw [depolarizingChannel_one_apply, depolarizingChannel_one_apply]
        have htr : (of fun a b ↦ X.submatrix E E (a, (i₁, r₁).2) (b, (i₂, r₂).2)).trace =
            (of fun a b ↦ X (a, (E (i₁, r₁)).2) (b, (E (i₂, r₂)).2)).trace := by
          simp only [trace, diag_apply, of_apply, submatrix_apply, E, Equiv.prodCongr_apply,
            Equiv.coe_refl]
          exact Equiv.sum_comp e fun a ↦ X (a, r₁) (a, r₂)
        simp only [Matrix.sub_apply, depolarizingChannel_zero_apply, Fintype.card_fin]
        rw [htr]
        by_cases hi : i₁ = i₂
        · subst hi; simp [E]
        · have hi' : e i₁ ≠ e i₂ := fun h ↦ hi (e.injective h)
          simp [E, hi, hi']
      rw [← traceNorm_submatrix_equiv E E, ← hmat]
      refine le_csSup (bddAbove_diamondNorm _) ⟨n, X.submatrix E E, ?_, rfl⟩
      rwa [traceNorm_submatrix_equiv]
  rw [hreindex, diamondNorm_depolarizingChannel_one_sub_zero_fin hpos]
  ring

end DepolarizingDistance

end Matrix
