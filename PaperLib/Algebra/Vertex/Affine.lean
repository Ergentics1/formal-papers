module

public import PaperLib.Algebra.Vertex.Borcherds.LieQuotient
public import PaperLib.Algebra.Vertex.Conformal
public import PaperLib.Algebra.Vertex.Reconstruction
public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm

import PaperLib.Algebra.Vertex.Borcherds.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Universal Affine Vertex Algebras and Heisenberg Conformal Vector Modes

Constructs the universal affine formal vertex algebra on `TauCeti.CurrentAlgebra.VacuumModule`
over any field $K$ of characteristic zero, together with its operator-product expansions, Lie
quotient homomorphism, and Heisenberg conformal vector mode identities:

1. **Vacuum current fields & PBW spanning**: `vacuumCurrentField`, translation covariance under
   `vacuumTranslation`, vacuum regularity, order-$2$ locality, and `negModeSpan_vacuumCurrentField`.
2. **Universal affine formal vertex algebra & OPEs**: `affineVertexAlgebra`, nontriviality,
   injectivity of `affineStateEmbedding`, OPEs at $0$, $1$, $n \ge 2$, and `affineLieQuotientHom`.
3. **Heisenberg dual frames, conformal vector, & primary currents**: automatic Lie invariance on
   abelian $H$, dual-frame symmetry, `Module.Finite K H`, `Module.finrank K H = Fintype.card ι`,
   `heisenbergBasis`, and `heisenbergConformalVector` ($\omega_{\mathrm{Heis}}$) as a conformal
   vector of central charge $c = \lvert\iota\rvert = \dim_K H$ satisfying
   $[L_m, J^x_{(n)}] = -n J^x_{(m+n)}$, weight-$1$ primarity of $x_{(-1)}\lvert 0\rangle$,
   weight-$2$ quasi-primarity of $\omega_{\mathrm{Heis}}$, and non-primarity when $\iota$ is
   nonempty.
4. **Rational witnesses**: `diagonalCartan ℚ (Fin d)` ($d \in \mathbb{N}$) witnesses with
   conformal central charge $d$ and non-primary $\omega_{\mathrm{Heis}}$ at $d + 1 \ge 1$.

## Main declarations

- `TauCeti.CurrentAlgebra.vacuumCurrentField`,
  `TauCeti.CurrentAlgebra.negModeSpan_vacuumCurrentField`, `TauCeti.CurrentAlgebra.vacuum_ne_zero`,
  `TauCeti.CurrentAlgebra.affineVertexAlgebra`, `TauCeti.CurrentAlgebra.eq_affineVertexAlgebra`,
  `TauCeti.CurrentAlgebra.existsUnique_affineVertexAlgebra`.
- `TauCeti.CurrentAlgebra.affineStateEmbedding`,
  `TauCeti.CurrentAlgebra.affineStateEmbedding_injective`,
  `TauCeti.CurrentAlgebra.ncoeff_zero_affineStateEmbedding`,
  `TauCeti.CurrentAlgebra.ncoeff_one_affineStateEmbedding`,
  `TauCeti.CurrentAlgebra.ncoeff_affineStateEmbedding_eq_zero_of_two_le`,
  `TauCeti.CurrentAlgebra.affineLieQuotientHom`.
- `TauCeti.CurrentAlgebra.lieInvariant_of_isLieAbelian`,
  `TauCeti.CurrentAlgebra.sum_heisenberg_dual_left`,
  `TauCeti.CurrentAlgebra.finite_of_heisenberg_dual`,
  `TauCeti.CurrentAlgebra.finrank_eq_card_of_heisenberg_dual`,
  `TauCeti.CurrentAlgebra.heisenbergBasis`, `TauCeti.CurrentAlgebra.heisenbergConformalVector`,
  `TauCeti.CurrentAlgebra.lie_virasoroMode_heisenbergConformalVector_vacuumCurrentField`,
  `TauCeti.CurrentAlgebra.isConformalVector_heisenbergConformalVector`,
  `TauCeti.CurrentAlgebra.isConformalVector_heisenbergConformalVector_finrank`,
  `TauCeti.CurrentAlgebra.isPrimary_affineStateEmbedding_heisenberg`,
  `TauCeti.CurrentAlgebra.isQuasiPrimary_heisenbergConformalVector`,
  `TauCeti.CurrentAlgebra.not_isPrimary_heisenbergConformalVector_of_weight`,
  `TauCeti.CurrentAlgebra.not_isPrimary_heisenbergConformalVector`.
- `TauCeti.CurrentAlgebra.ratHeisenbergBilin`, `TauCeti.CurrentAlgebra.ratHeisenbergGen`,
  `TauCeti.CurrentAlgebra.ratHeisenbergConformalVector`,
  `TauCeti.CurrentAlgebra.isConformalVector_ratHeisenbergConformalVector`,
  `TauCeti.CurrentAlgebra.not_isPrimary_ratHeisenbergConformalVector`.
-/

public section

noncomputable section

open Finset LieAlgebra TauCeti.UniversalEnvelopingAlgebra VertexOperator
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)
open scoped LaurentSeries TensorProduct VertexOperator

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### Internal field-commutator and quadratic-state helpers -/

section InternalHelpers

private lemma sum_single_ite_smul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (P : ℕ) (p : ℕ → Prop) [DecidablePred p] (c : R) (g : ℕ → V) {k : ℕ} (hk : k < P)
    (hp : ∀ r : ℕ, p r ↔ r = k) :
    ∑ r ∈ range P, (if p r then c else 0) • g r = c • g k := by
  rw [sum_eq_single k
    (fun r _ hr ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hp r).mp h) hr, zero_smul])
    (fun hm ↦ absurd (mem_range.mpr hk) hm),
    ite_eq_left_iff.mpr fun h ↦ absurd ((hp k).mpr rfl) h]

private lemma sum_none_ite_smul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (P : ℕ) (p : ℕ → Prop) [DecidablePred p] (c : R) (g : ℕ → V)
    (hp : ∀ r : ℕ, ¬ p r) :
    ∑ r ∈ range P, (if p r then c else 0) • g r = 0 :=
  sum_eq_zero fun r _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hp r), zero_smul]

private lemma ncoeff_comm_apply_of_nonneg_zero {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {X Y C : Module.End R V} {vac : V} {r₀ : R}
    (hcomm : ⁅X, Y⁆ = C + algebraMap R (Module.End R V) r₀) (hx : X vac = 0) :
    X (Y vac) = C vac + r₀ • vac := by
  have hc := LinearMap.congr_fun hcomm vac
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_zero,
    sub_zero, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self] at hc

private lemma lie_ncoeff_normalOrder_central {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (X Y Z : VertexOperator R V) {cXY cXZ : ℤ → R}
    (hXY : ∀ r s : ℤ,
      ⁅X[[r]], Y[[s]]⁆ = algebraMap R (Module.End R V) (if r + s = 0 then cXY r else 0))
    (hXZ : ∀ r s : ℤ,
      ⁅X[[r]], Z[[s]]⁆ = algebraMap R (Module.End R V) (if r + s = 0 then cXZ r else 0))
    (hc0 : cXY 0 = 0 ∧ cXZ 0 = 0) (m n : ℤ) :
    ⁅X[[n]], (normalOrder Y Z)[[m + 1]]⁆ = cXY n • Z[[m + n]] + cXZ n • Y[[m + n]] := by
  ext v; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  obtain ⟨P₁, hP₁⟩ := Z.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P₂, hP₂⟩ := Z.exists_forall_ncoeff_apply_eq_zero ((X[[n]]) v)
  obtain ⟨Q₁, hQ₁⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q₂, hQ₂⟩ := Y.exists_forall_ncoeff_apply_eq_zero ((X[[n]]) v)
  let P := P₁ + P₂ + m.natAbs + n.natAbs + 3; let Q := Q₁ + Q₂ + m.natAbs + n.natAbs + 3
  rw [ncoeff_normalOrder,
    normalOrderCoeff_eq_sum Y Z (m + 1) v (P := P) (Q := Q)
      (fun r _ ↦ hP₁ _ (by omega)) (fun r _ ↦ hQ₁ _ (by omega)),
    normalOrderCoeff_eq_sum Y Z (m + 1) ((X[[n]]) v) (P := P) (Q := Q)
      (fun r _ ↦ hP₂ _ (by omega)) (fun r _ ↦ hQ₂ _ (by omega)),
    map_add, map_sum, map_sum, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  have hc_app {W : VertexOperator R V} {c : ℤ → R}
      (hW : ∀ r s : ℤ,
        ⁅X[[r]], W[[s]]⁆ = algebraMap R (Module.End R V) (if r + s = 0 then c r else 0))
      (r s : ℤ) (u : V) :
      (X[[r]]) ((W[[s]]) u) - (W[[s]]) ((X[[r]]) u) = (if r + s = 0 then c r else 0) • u := by
    have hc := LinearMap.congr_fun (hW r s) u
    rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at hc
  have hXY_app := hc_app hXY; have hXZ_app := hc_app hXZ
  have hstep3 (A B C : Module.End R V) (u : V) :
      A (B (C u)) - B (C (A u)) = (A (B (C u)) - B (A (C u))) + B (A (C u) - C (A u)) := by
    rw [map_sub]; abel
  have hsum1 : ∑ r ∈ range P, ((X[[n]]) ((Y[[-(r : ℤ) - 1]]) ((Z[[m + 1 + r]]) v)) -
        (Y[[-(r : ℤ) - 1]]) ((Z[[m + 1 + r]]) ((X[[n]]) v))) =
      (∑ r ∈ range P, (if n + (-(r : ℤ) - 1) = 0 then cXY n else 0) • (Z[[m + 1 + r]]) v) +
        ∑ r ∈ range P,
          (if n + (m + 1 + r) = 0 then cXZ n else 0) • (Y[[-(r : ℤ) - 1]]) v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ ↦ by
      rw [hstep3 (X[[n]]) (Y[[-(r : ℤ) - 1]]) (Z[[m + 1 + r]]) v, hXY_app, hXZ_app, map_smul]
  have hsum2 : ∑ r ∈ range Q, ((X[[n]]) ((Z[[m + 1 - r - 1]]) ((Y[[(r : ℤ)]]) v)) -
        (Z[[m + 1 - r - 1]]) ((Y[[(r : ℤ)]]) ((X[[n]]) v))) =
      (∑ r ∈ range Q, (if n + (m + 1 - r - 1) = 0 then cXZ n else 0) • (Y[[(r : ℤ)]]) v) +
        ∑ r ∈ range Q, (if n + (r : ℤ) = 0 then cXY n else 0) • (Z[[m + 1 - r - 1]]) v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ ↦ by
      rw [hstep3 (X[[n]]) (Z[[m + 1 - r - 1]]) (Y[[(r : ℤ)]]) v, hXZ_app, hXY_app, map_smul]
  rw [hsum1, hsum2]
  have hy_pair : (∑ r ∈ range P,
        (if n + (-(r : ℤ) - 1) = 0 then cXY n else 0) • (Z[[m + 1 + r]]) v) +
      (∑ r ∈ range Q,
        (if n + (r : ℤ) = 0 then cXY n else 0) • (Z[[m + 1 - r - 1]]) v) =
      cXY n • (Z[[m + n]]) v := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [sum_none_ite_smul P _ _ _ (fun _ ↦ by omega), zero_add,
        sum_single_ite_smul Q _ _ _ (k := (-n).toNat) (by omega) (fun _ ↦ by omega),
        Int.toNat_of_nonneg (by omega), show m + 1 - (-n) - 1 = m + n by omega]
    · simp [hc0.1]
    · rw [sum_single_ite_smul P _ _ _ (k := (n - 1).toNat) (by omega) (fun _ ↦ by omega),
        sum_none_ite_smul Q _ _ _ (fun _ ↦ by omega), add_zero,
        Int.toNat_of_nonneg (by omega), show m + 1 + (n - 1) = m + n by omega]
  have hz_pair : (∑ r ∈ range P,
        (if n + (m + 1 + r) = 0 then cXZ n else 0) • (Y[[-(r : ℤ) - 1]]) v) +
      (∑ r ∈ range Q,
        (if n + (m + 1 - r - 1) = 0 then cXZ n else 0) • (Y[[(r : ℤ)]]) v) =
      cXZ n • (Y[[m + n]]) v := by
    by_cases hmn : m + n < 0
    · rw [sum_single_ite_smul P _ _ _ (k := (-m - n - 1).toNat) (by omega) (fun _ ↦ by omega),
        sum_none_ite_smul Q _ _ _ (fun _ ↦ by omega), add_zero,
        Int.toNat_of_nonneg (by omega), show -(-m - n - 1) - 1 = m + n by omega]
    · rw [sum_none_ite_smul P _ _ _ (fun _ ↦ by omega), zero_add,
        sum_single_ite_smul Q _ _ _ (k := (m + n).toNat) (by omega) (fun _ ↦ by omega),
        Int.toNat_of_nonneg (by omega)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]; rw [← hy_pair, ← hz_pair]; abel

private lemma field_quadratic_gen {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V]
    [Module R V] (A : FormalVertexAxioms R V) {F₁ F₂ : VertexOperator R V} {s₁ s₂ : V}
    (h₁ : A.field s₁ = F₁) (h₂ : A.field s₂ = F₂)
    (hs₂ : (F₂[[-1]]) A.vacuum = s₂) :
    A.field ((F₁[[-1]]) ((F₂[[-1]]) A.vacuum)) = normalOrder F₁ F₂ := by
  rw [hs₂, ← h₁, PaperLib.Algebra.Vertex.FormalVertexAxioms.field_ncoeff_neg_one_apply, h₁, h₂]

private lemma lie_ncoeff_sum_normalOrder_gen {K H ι V : Type*} [Field K] [CharZero K] [Fintype ι]
    [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
    (J : H →ₗ[K] VertexOperator K V) (κ : H → H → K) (e f : ι → H)
    (hJcomm : ∀ (x y : H) (m n : ℤ),
      ⁅(J x)[[m]], (J y)[[n]]⁆ =
        algebraMap K (Module.End K V) (if m + n = 0 then (m : K) * κ x y else 0))
    (hdual_f : ∀ x : H, ∑ i, κ x (e i) • f i = x)
    (hdual_e : ∀ x : H, ∑ i, κ x (f i) • e i = x)
    {C : VertexOperator K V} (hC : C = (2 : K)⁻¹ • ∑ i, normalOrder (J (e i)) (J (f i)))
    (x : H) (m n : ℤ) :
    ⁅C[[m + 1]], (J x)[[n]]⁆ = -((n : K) • (J x)[[m + n]]) := by
  let Jmode : H →ₗ[K] Module.End K V :=
    (LinearMap.proj (m + n)).comp ((ncoeff (R := K) (V := V)).comp J)
  have hJmode (w : H) : Jmode w = (J w)[[m + n]] := rfl
  have hrev : ⁅(J x)[[n]], C[[m + 1]]⁆ = (n : K) • (J x)[[m + n]] := by
    rw [hC, map_smul, Pi.smul_apply, map_sum, Finset.sum_apply, lie_smul, lie_sum]
    have hterm (i : ι) : ⁅(J x)[[n]], (normalOrder (J (e i)) (J (f i)))[[m + 1]]⁆ =
        (n : K) • (κ x (e i) • (J (f i))[[m + n]] + κ x (f i) • (J (e i))[[m + n]]) := by
      rw [lie_ncoeff_normalOrder_central (J x) (J (e i)) (J (f i))
        (cXY := fun r ↦ (r : K) * κ x (e i)) (cXZ := fun r ↦ (r : K) * κ x (f i))
        (fun r s ↦ hJcomm x (e i) r s) (fun r s ↦ hJcomm x (f i) r s)
        ⟨by simp, by simp⟩ m n, mul_smul, mul_smul, ← smul_add]
    simp only [hterm, ← smul_sum, sum_add_distrib]
    have hsum_f : ∑ i, κ x (e i) • (J (f i))[[m + n]] = (J x)[[m + n]] := by
      have hm := congrArg Jmode (hdual_f x); rw [map_sum] at hm
      exact (sum_congr rfl fun i _ ↦ by rw [← hJmode (f i), ← map_smul]).trans hm
    have hsum_e : ∑ i, κ x (f i) • (J (e i))[[m + n]] = (J x)[[m + n]] := by
      have hm := congrArg Jmode (hdual_e x); rw [map_sum] at hm
      exact (sum_congr rfl fun i _ ↦ by rw [← hJmode (e i), ← map_smul]).trans hm
    rw [hsum_f, hsum_e, ← two_smul K ((J x)[[m + n]]), smul_comm (n : K) (2 : K), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← lie_skew, hrev]

private lemma eq_of_agree_on_negModeSpan {R H V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (vac : V) (J : H → VertexOperator R V) (hspan : negModeSpan vac J = ⊤)
    {S T : Module.End R V} (hvac : S vac = T vac)
    (hcomm : ∀ (x : H) (k : ℕ),
      ⁅S, (J x)[[-(k : ℤ) - 1]]⁆ = ⁅T, (J x)[[-(k : ℤ) - 1]]⁆) :
    S = T := by
  refine LinearMap.ext fun v ↦ negModeSpan_induction (by rw [hspan]; trivial : v ∈ _)
    (p := fun w ↦ S w = T w) hvac (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ hx ↦ by simp [hx]) fun x k w hw ↦ ?_
  have hc := LinearMap.congr_fun (hcomm x k) w
  rwa [Ring.lie_def, Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hw,
    sub_left_inj] at hc

private lemma apply_quadratic_gen {R H V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (J : H → VertexOperator R V) (vac : V) (L_op : ℤ → Module.End R V)
    (hvac : ∀ m : ℤ, 0 ≤ m → L_op m vac = 0)
    (hcomm : ∀ (x : H) (m n : ℤ), ⁅L_op m, (J x)[[n]]⁆ = -((n : R) • (J x)[[m + n]]))
    (y z : H) {m : ℤ} (hm : 0 ≤ m) :
    L_op m (((J y)[[-1]]) (((J z)[[-1]]) vac)) =
      ((J y)[[m - 1]]) (((J z)[[-1]]) vac) + ((J y)[[-1]]) (((J z)[[m - 1]]) vac) := by
  have hstep (x : H) (u : V) :
      L_op m (((J x)[[-1]]) u) = ((J x)[[-1]]) (L_op m u) + ((J x)[[m - 1]]) u := by
    have hc := LinearMap.congr_fun (hcomm x m (-1)) u
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.neg_apply, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      neg_neg, show m + -1 = m - 1 by omega, sub_eq_iff_eq_add] at hc
    rw [hc, add_comm]
  rw [hstep y, hstep z, hvac m hm, map_zero, zero_add]; abel

private lemma apply_quadratic_zero_sum_gen {K H ι V : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] (J : H → VertexOperator K V) (vac : V) (e f : ι → H)
    (L_op : ℤ → Module.End K V) (hvac : ∀ m : ℤ, 0 ≤ m → L_op m vac = 0)
    (hcomm : ∀ (x : H) (m n : ℤ), ⁅L_op m, (J x)[[n]]⁆ = -((n : K) • (J x)[[m + n]]))
    {ω : V} (hω : ω = (2 : K)⁻¹ • ∑ i, ((J (e i))[[-1]]) (((J (f i))[[-1]]) vac)) :
    L_op 0 ω = (2 : K) • ω := by
  rw [hω, map_smul, map_sum, smul_comm (2 : K) (2 : K)⁻¹]
  refine congrArg (fun u : V ↦ (2 : K)⁻¹ • u)
    ((sum_congr rfl fun i _ ↦ ?_).trans (smul_sum.symm))
  rw [apply_quadratic_gen J vac L_op hvac hcomm (e i) (f i) (le_refl 0),
    show (0 : ℤ) - 1 = -1 by omega, ← two_smul K]

private lemma apply_quadratic_pos_gen {R H V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (J : H → VertexOperator R V) (vac : V) (κ : H → H → R) (L_op : ℤ → Module.End R V)
    (hJvac : ∀ (x : H) (n : ℤ), 0 ≤ n → ((J x)[[n]]) vac = 0)
    (hJcomm : ∀ (x y : H) (m n : ℤ),
      ⁅(J x)[[m]], (J y)[[n]]⁆ =
        algebraMap R (Module.End R V) (if m + n = 0 then (m : R) * κ x y else 0))
    (hvac : ∀ m : ℤ, 0 ≤ m → L_op m vac = 0)
    (hcomm : ∀ (x : H) (m n : ℤ), ⁅L_op m, (J x)[[n]]⁆ = -((n : R) • (J x)[[m + n]]))
    (y z : H) {m : ℤ} (hm : 1 ≤ m) :
    L_op m (((J y)[[-1]]) (((J z)[[-1]]) vac)) =
      (if m - 1 + -1 = 0 then ((m - 1 : ℤ) : R) * κ y z else 0) • vac := by
  rw [apply_quadratic_gen J vac L_op hvac hcomm y z (by omega),
    hJvac z (m - 1) (by omega), map_zero, add_zero]
  have hc := LinearMap.congr_fun (hJcomm y z (m - 1) (-1)) vac
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hJvac y (m - 1) (by omega), map_zero, sub_zero, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self] at hc

end InternalHelpers

/-! ### 1. Vacuum Current Fields and State Embedding over Commutative Rings -/

section VacuumCommRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

/-- The $R$-linear current-field map $x \mapsto J^x(z)$ on `VacuumModule Φ hΦ hΦs a`. -/
def vacuumCurrentField : L →ₗ[R] VertexOperator R (VacuumModule Φ hΦ hΦs a) :=
  currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
    ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- Definitional unfolding of `vacuumCurrentField`. -/
theorem vacuumCurrentField_def : vacuumCurrentField Φ hΦ hΦs a =
    currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
      ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
        (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) := by rfl

/-- The $n$-th mode of `vacuumCurrentField Φ hΦ hΦs a x` acts via `envelopingAction` of
$t^n \otimes x$. -/
@[simp, grind =] theorem ncoeff_vacuumCurrentField (x : L) (n : ℤ) :
    (vacuumCurrentField Φ hΦ hΦs a x)[[n]] = envelopingAction
      (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a (HahnSeries.single n (1 : R) ⊗ₜ[R] x) :=
  ncoeff_currentField _ _ x n

/-- Every current field `vacuumCurrentField Φ hΦ hΦs a x` is translation-covariant under
`vacuumTranslation Φ hΦ hΦs a`. -/
theorem isTranslationCovariant_vacuumCurrentField (x : L) :
    PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant
      (vacuumTranslation Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a x) := by
  rw [PaperLib.Algebra.Vertex.VertexOperator.isTranslationCovariant_iff]; intro n
  rw [ncoeff_derivative, vacuumCurrentField_def, lie_vacuumTranslation_ncoeff_currentField,
    neg_zsmul]
  exact congrArg Neg.neg
    (Int.cast_smul_eq_zsmul R (M := Module.End R (VacuumModule Φ hΦ hΦs a)) n _)

/-- Nonnegative modes of `vacuumCurrentField Φ hΦ hΦs a x` annihilate `vacuum Φ hΦ hΦs a`. -/
theorem ncoeff_vacuumCurrentField_vacuum_eq_zero (x : L) {n : ℤ} (hn : 0 ≤ n) :
    ((vacuumCurrentField Φ hΦ hΦs a x)[[n]]) (vacuum Φ hΦ hΦs a) = 0 :=
  ncoeff_currentField_vacuum_eq_zero x hn

/-- Any two current fields on `VacuumModule Φ hΦ hΦs a` are mutually local of order `2`. -/
theorem isLocalOfOrder_vacuumCurrentField (x y : L) :
    (vacuumCurrentField Φ hΦ hΦs a x).IsLocalOfOrder (vacuumCurrentField Φ hΦ hΦs a y) 2 :=
  isLocalOfOrder_currentField_envelopingAction Φ hΦ hΦs a
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0) x y

/-- Commutator relation of the current field modes on `VacuumModule Φ hΦ hΦs a`:
$[J^x_{(m)}, J^y_{(n)}] = J^{[x, y]}_{(m+n)} + a n \delta_{m+n, 0} \Phi(x, y) \mathrm{id}$. -/
theorem lie_ncoeff_vacuumCurrentField (x y : L) (m n : ℤ) :
    ⁅(vacuumCurrentField Φ hΦ hΦs a x)[[m]], (vacuumCurrentField Φ hΦ hΦs a y)[[n]]⁆ =
      (vacuumCurrentField Φ hΦ hΦs a ⁅x, y⁆)[[m + n]] +
        algebraMap R (Module.End R (VacuumModule Φ hΦ hΦs a))
          (if m + n = 0 then a * n * Φ x y else 0) :=
  ncoeff_currentField_mul_sub_mul Φ a
    ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))
    (envelopingAction_mul_sub_mul (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a) x y m n

/-- The canonical $R$-linear state map $x \mapsto x_{(-1)} \lvert 0\rangle$. -/
def affineStateEmbedding : L →ₗ[R] VacuumModule Φ hΦ hΦs a where
  toFun x := ((vacuumCurrentField Φ hΦ hΦs a x)[[-1]]) (vacuum Φ hΦ hΦs a)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluation formula for `affineStateEmbedding`: $x \mapsto J^x_{(-1)} \lvert 0\rangle$. -/
@[grind =] theorem affineStateEmbedding_apply (x : L) : affineStateEmbedding Φ hΦ hΦs a x =
    ((vacuumCurrentField Φ hΦ hΦs a x)[[-1]]) (vacuum Φ hΦ hΦs a) := by rfl

end VacuumCommRing

/-! ### 2. PBW Spanning, Nontriviality, and Injectivity over a Field -/

section VacuumField
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- Over any field $K$, the vacuum vector $\lvert 0\rangle$ of `VacuumModule Φ hΦ hΦs a` is
nonzero, at every central value $a \in K$. -/
theorem vacuum_ne_zero : vacuum Φ hΦ hΦs a ≠ 0 := fun h0 ↦ by
  rw [← one_smul (CentralQuotient K (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a)
    (vacuum Φ hΦ hΦs a), smul_vacuum_eq_zero_iff] at h0
  exact orderLeftIdeal_ne_top Φ hΦ hΦs a (le_refl 0)
    (eq_top_iff.mpr fun u _ ↦ by simpa using (orderLeftIdeal Φ hΦ hΦs a 0).smul_mem u h0)

/-- Over any field $K$, `VacuumModule Φ hΦ hΦs a` is nontrivial at every central value
$a \in K$. -/
instance instNontrivialVacuumModule : Nontrivial (VacuumModule Φ hΦ hΦs a) :=
  ⟨⟨vacuum Φ hΦ hΦs a, 0, vacuum_ne_zero Φ hΦ hΦs a⟩⟩

private theorem truncSubmodule_zero_mem_negModeSpan {u : currentAlgebra K L}
    (hu : u ∈ truncSubmodule K L 0) {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a)) :
    envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a u • v ∈
      negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a) := by
  rw [truncSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨m, hm, x, rfl⟩
    have hex : envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
          (HahnSeries.single m (1 : K) ⊗ₜ[K] x) • v =
        ((vacuumCurrentField Φ hΦ hΦs a x)[[m]]) v := by
      rw [ncoeff_vacuumCurrentField, envelopingAction_apply]
    rw [hex]; exact ncoeff_mem_negModeSpan_of_neg x hm hv
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, add_smul]; exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ hw => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ r hw

/-- **PBW negative-mode spanning.** Over any field $K$, negative modes of
`vacuumCurrentField Φ hΦ hΦs a` acting on `vacuum Φ hΦ hΦs a` span
`VacuumModule Φ hΦ hΦs a`. -/
theorem negModeSpan_vacuumCurrentField :
    negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a) = ⊤ := by
  have hact (u : UniversalEnvelopingAlgebra K (negativeLieSubalgebra Φ hΦ hΦs)) :
      ∀ ⦃v : VacuumModule Φ hΦ hΦs a⦄,
        v ∈ negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a) →
        negativeEnvelopingHom Φ hΦ hΦs a u • v ∈
          negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a) :=
    TauCeti.UniversalEnvelopingAlgebra.induction_ι K (negativeLieSubalgebra Φ hΦ hΦs)
      (fun x _ hv ↦ by
        rw [negativeEnvelopingHom_ι]
        have hx : ofTwoCocycle.proj (twoCocycleOfBilinear K L Φ hΦ hΦs) x.1 ∈
            truncSubmodule K L 0 := by
          simpa [ofTwoCocycle.proj_apply] using (mem_negativeLieSubalgebra.mp x.2).1
        exact truncSubmodule_zero_mem_negModeSpan Φ hΦ hΦs a hx hv)
      (fun r _ hv ↦ by rw [AlgHom.commutes, algebraMap_smul]; exact Submodule.smul_mem _ r hv)
      (fun _ _ h₁ h₂ _ hv ↦ by
        rw [map_add, add_smul]; exact Submodule.add_mem _ (h₁ hv) (h₂ hv))
      (fun _ _ h₁ h₂ _ hv ↦ by rw [map_mul, mul_smul]; exact h₁ (h₂ hv)) u
  rw [Submodule.eq_top_iff']; intro v
  obtain ⟨u, rfl⟩ := (vacuumPBWEquiv Φ hΦ hΦs a).surjective v
  rw [vacuumPBWEquiv_apply]; exact hact u (vacuum_mem_negModeSpan _ _)

/-- **Injectivity of the affine state embedding** $x \mapsto x_{(-1)} \lvert 0\rangle$. -/
theorem affineStateEmbedding_injective :
    Function.Injective (affineStateEmbedding Φ hΦ hΦs a) := by
  intro x y h
  have hneg (z : L) : ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs)
      (HahnSeries.single (-1) (1 : K) ⊗ₜ[K] z, 0) ∈ negativeLieSubalgebra Φ hΦ hΦs :=
    ofProd_mem_negativeLieSubalgebra.mpr
      ⟨single_tmul_mem_truncSubmodule K L (by omega) 1 z, rfl⟩
  let f : L → negativeLieSubalgebra Φ hΦ hΦs := fun z ↦
    ⟨ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs)
        (HahnSeries.single (-1) (1 : K) ⊗ₜ[K] z, 0),
      hneg z⟩
  have hf (z : L) : affineStateEmbedding Φ hΦ hΦs a z =
      vacuumPBWEquiv Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι K (f z)) := by
    rw [affineStateEmbedding_apply, vacuumPBWEquiv_apply, negativeEnvelopingHom_ι]
    simp [f, ofTwoCocycle.proj_apply]
  rw [hf x, hf y] at h
  have hf_eq := TauCeti.UniversalEnvelopingAlgebra.ι_injective K
    (negativeLieSubalgebra Φ hΦ hΦs) ((vacuumPBWEquiv Φ hΦ hΦs a).injective h)
  have hprod := congrArg (fun w : negativeLieSubalgebra Φ hΦ hΦs ↦
    ((ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs)).symm w.1).1) hf_eq
  simp only [f, Equiv.symm_apply_apply] at hprod
  simpa using congrArg (coeff K L (-1)) hprod

end VacuumField

/-! ### 3. Universal Affine Formal Vertex Algebra, OPEs, and Lie Quotient Homomorphism -/

section AffineVertexAlgebra
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- **Universal affine formal vertex algebra** $V^a(L, \Phi)$ over a field $K$ of characteristic
zero, reconstructed from `vacuumCurrentField Φ hΦ hΦs a` and
`vacuumTranslation Φ hΦ hΦs a`. -/
def affineVertexAlgebra : FormalVertexAxioms K (VacuumModule Φ hΦ hΦs a) :=
  FormalVertexAxioms.ofGeneratingFields (vacuum Φ hΦ hΦs a) (vacuumTranslation Φ hΦ hΦs a)
    (vacuumCurrentField Φ hΦ hΦs a) vacuumTranslation_vacuum
    (isTranslationCovariant_vacuumCurrentField Φ hΦ hΦs a)
    (fun x _ hn ↦ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
    (fun x y ↦ ⟨2, isLocalOfOrder_vacuumCurrentField Φ hΦ hΦs a x y⟩)
    (negModeSpan_vacuumCurrentField Φ hΦ hΦs a)

/-- Definitional unfolding of `affineVertexAlgebra`. -/
theorem affineVertexAlgebra_def : affineVertexAlgebra Φ hΦ hΦs a =
    FormalVertexAxioms.ofGeneratingFields (vacuum Φ hΦ hΦs a) (vacuumTranslation Φ hΦ hΦs a)
      (vacuumCurrentField Φ hΦ hΦs a) vacuumTranslation_vacuum
      (isTranslationCovariant_vacuumCurrentField Φ hΦ hΦs a)
      (fun x _ hn ↦ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
      (fun x y ↦ ⟨2, isLocalOfOrder_vacuumCurrentField Φ hΦ hΦs a x y⟩)
      (negModeSpan_vacuumCurrentField Φ hΦ hΦs a) := by rfl

/-- The vacuum vector of `affineVertexAlgebra Φ hΦ hΦs a` is `vacuum Φ hΦ hΦs a`. -/
@[simp, grind =] theorem affineVertexAlgebra_vacuum :
    (affineVertexAlgebra Φ hΦ hΦs a).vacuum = vacuum Φ hΦ hΦs a := by
  rw [affineVertexAlgebra_def, FormalVertexAxioms.ofGeneratingFields_vacuum]

/-- The translation operator of `affineVertexAlgebra Φ hΦ hΦs a` is
`vacuumTranslation Φ hΦ hΦs a`. -/
@[simp, grind =] theorem affineVertexAlgebra_translation :
    (affineVertexAlgebra Φ hΦ hΦs a).translation = vacuumTranslation Φ hΦ hΦs a := by
  rw [affineVertexAlgebra_def, FormalVertexAxioms.ofGeneratingFields_translation]

/-- State--field assignment $Y(x_{(-1)}\lvert 0\rangle, z) = J^x(z)$ for all $x \in L$. -/
@[simp, grind =] theorem affineVertexAlgebra_field_affineStateEmbedding (x : L) :
    (affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x) =
      vacuumCurrentField Φ hΦ hΦs a x := by
  rw [affineVertexAlgebra_def, affineStateEmbedding_apply]
  exact FormalVertexAxioms.ofGeneratingFields_field_gen _ _ _ _ _ _ _ _ x

/-- **Uniqueness of the universal affine formal vertex algebra.** Any formal vertex algebra `A'`
on `VacuumModule Φ hΦ hΦs a` with vacuum `vacuum Φ hΦ hΦs a` sending $x_{(-1)}\lvert 0\rangle$
to $J^x(z)$ for all $x \in L$ equals `affineVertexAlgebra Φ hΦ hΦs a`. -/
theorem eq_affineVertexAlgebra {A' : FormalVertexAxioms K (VacuumModule Φ hΦ hΦs a)}
    (hvac : A'.vacuum = vacuum Φ hΦ hΦs a)
    (hgen : ∀ x : L, A'.field (affineStateEmbedding Φ hΦ hΦs a x) =
      vacuumCurrentField Φ hΦ hΦs a x) : A' = affineVertexAlgebra Φ hΦ hΦs a := by
  rw [affineVertexAlgebra_def]
  exact FormalVertexAxioms.eq_ofGeneratingFields vacuumTranslation_vacuum
    (isTranslationCovariant_vacuumCurrentField Φ hΦ hΦs a)
    (fun x _ hn ↦ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
    (fun x y ↦ ⟨2, isLocalOfOrder_vacuumCurrentField Φ hΦ hΦs a x y⟩)
    (negModeSpan_vacuumCurrentField Φ hΦ hΦs a)
    hvac (fun x ↦ by simpa only [affineStateEmbedding_apply] using hgen x)

/-- **Existence and uniqueness of the universal affine formal vertex algebra.** -/
theorem existsUnique_affineVertexAlgebra :
    ∃! A : FormalVertexAxioms K (VacuumModule Φ hΦ hΦs a),
      A.vacuum = vacuum Φ hΦ hΦs a ∧ A.translation = vacuumTranslation Φ hΦ hΦs a ∧
        ∀ x : L, A.field (affineStateEmbedding Φ hΦ hΦs a x) =
          vacuumCurrentField Φ hΦ hΦs a x := by
  simpa only [affineStateEmbedding_apply] using
    FormalVertexAxioms.existsUnique_ofGeneratingFields
      (vacuum Φ hΦ hΦs a) (vacuumTranslation Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a)
      vacuumTranslation_vacuum (isTranslationCovariant_vacuumCurrentField Φ hΦ hΦs a)
      (fun x _ hn ↦ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
      (fun x y ↦ ⟨2, isLocalOfOrder_vacuumCurrentField Φ hΦ hΦs a x y⟩)
      (negModeSpan_vacuumCurrentField Φ hΦ hΦs a)

private theorem ncoeff_nonneg_affineStateEmbedding_eq (x y : L) {n : ℤ} (hn : 0 ≤ n) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[n]])
      (affineStateEmbedding Φ hΦ hΦs a y) =
      ((vacuumCurrentField Φ hΦ hΦs a ⁅x, y⁆)[[n - 1]]) (vacuum Φ hΦ hΦs a) +
        (if n - 1 = 0 then a * (-1 : ℤ) * Φ x y else 0) • vacuum Φ hΦ hΦs a := by
  rw [affineVertexAlgebra_field_affineStateEmbedding
      (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) x,
    affineStateEmbedding_apply]
  have h := ncoeff_comm_apply_of_nonneg_zero
    (lie_ncoeff_vacuumCurrentField Φ hΦ hΦs a x y n (-1))
    (ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
  rwa [show n + -1 = n - 1 by omega] at h

/-- Zeroth-mode OPE:
$(x_{(-1)}\lvert 0\rangle)_{(0)}(y_{(-1)}\lvert 0\rangle) = [x, y]_{(-1)}\lvert 0\rangle$. -/
theorem ncoeff_zero_affineStateEmbedding (x y : L) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[0]])
      (affineStateEmbedding Φ hΦ hΦs a y) = affineStateEmbedding Φ hΦ hΦs a ⁅x, y⁆ := by
  rw [ncoeff_nonneg_affineStateEmbedding_eq Φ hΦ hΦs a x y (le_refl 0),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_smul, add_zero, zero_sub,
    affineStateEmbedding_apply]

/-- First-mode OPE:
$(x_{(-1)}\lvert 0\rangle)_{(1)}(y_{(-1)}\lvert 0\rangle) = -a \Phi(x, y) \lvert 0\rangle$. -/
theorem ncoeff_one_affineStateEmbedding (x y : L) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[1]])
      (affineStateEmbedding Φ hΦ hΦs a y) = (-a * Φ x y) • vacuum Φ hΦ hΦs a := by
  rw [ncoeff_nonneg_affineStateEmbedding_eq Φ hΦ hΦs a x y zero_le_one, sub_self,
    ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a ⁅x, y⁆ (le_refl 0), zero_add,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  congr 1; push_cast; ring

/-- Higher-mode OPE:
$(x_{(-1)}\lvert 0\rangle)_{(n)}(y_{(-1)}\lvert 0\rangle) = 0$ for every integer $n \ge 2$. -/
theorem ncoeff_affineStateEmbedding_eq_zero_of_two_le (x y : L) {n : ℤ} (hn : 2 ≤ n) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[n]])
      (affineStateEmbedding Φ hΦ hΦs a y) = 0 := by
  rw [ncoeff_nonneg_affineStateEmbedding_eq Φ hΦ hΦs a x y (by omega),
    ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a ⁅x, y⁆ (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_smul, add_zero]

/-- The canonical $K$-Lie algebra homomorphism $\overline{\iota} \colon L \to V^a(L, \Phi) / TV$,
$x \mapsto x_{(-1)}\lvert 0\rangle + TV$, into the Borcherds Lie quotient. -/
def affineLieQuotientHom : L →ₗ⁅K⁆ (affineVertexAlgebra Φ hΦ hΦs a).LieQuotient where
  toLinearMap :=
    (affineVertexAlgebra Φ hΦ hΦs a).lieQuotientMk ∘ₗ affineStateEmbedding Φ hΦ hΦs a
  map_lie' {x y} := by
    change (affineVertexAlgebra Φ hΦ hΦs a).lieQuotientMk
        (affineStateEmbedding Φ hΦ hΦs a ⁅x, y⁆) =
      ⁅(affineVertexAlgebra Φ hΦ hΦs a).lieQuotientMk (affineStateEmbedding Φ hΦ hΦs a x),
        (affineVertexAlgebra Φ hΦ hΦs a).lieQuotientMk (affineStateEmbedding Φ hΦ hΦs a y)⁆
    rw [(affineVertexAlgebra Φ hΦ hΦs a).lie_lieQuotientMk, ncoeff_zero_affineStateEmbedding]

/-- Evaluation formula for `affineLieQuotientHom`: $x \mapsto x_{(-1)}\lvert 0\rangle + TV$. -/
@[simp, grind =] theorem affineLieQuotientHom_apply (x : L) :
    affineLieQuotientHom Φ hΦ hΦs a x =
      (affineVertexAlgebra Φ hΦ hΦs a).lieQuotientMk (affineStateEmbedding Φ hΦ hΦs a x) := by
  rfl

end AffineVertexAlgebra

/-! ### 4. Abelian Dual Frames, Finite Rank, and Heisenberg Conformal Vector Mode Identities -/

section AbelianDualFrame
variable {K H ι : Type*} [Field K] [LieRing H] [LieAlgebra K H]

/-- Every bilinear form on an abelian Lie algebra is automatically Lie-invariant. -/
theorem lieInvariant_of_isLieAbelian [IsLieAbelian H] (Φ : LinearMap.BilinForm K H) :
    Φ.lieInvariant H := fun _ _ _ ↦ by simp [trivial_lie_zero]

/-- Symmetry of finite dual families under $\kappa = -a\Phi$: if $\Phi$ is symmetric and
$\sum_i (-a \Phi(x, e_i)) f_i = x$ for all $x \in H$, then
$\sum_i (-a \Phi(x, f_i)) e_i = x$ for all $x \in H$. -/
theorem sum_heisenberg_dual_left {Φ : LinearMap.BilinForm K H} (hΦs : Φ.IsSymm) (a : K)
    [Fintype ι] {e f : ι → H}
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) :
    ∑ i, (-a * Φ x (f i)) • e i = x := by
  have hnondeg (w : H) (hw : ∀ y : H, -a * Φ w y = 0) : w = 0 := by
    rw [← hdual w]; exact sum_eq_zero fun i _ ↦ by rw [hw (e i), zero_smul]
  refine sub_eq_zero.mp (hnondeg _ fun y ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, mul_sub, sub_eq_zero, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc
    ∑ i, -a * ((-a * Φ x (f i)) * Φ (e i) y)
      = -a * ∑ i, Φ x ((-a * Φ y (e i)) • f i) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, LinearMap.BilinForm.isSymm_def.mp hΦs (e i) y]; ring
    _ = -a * Φ x (∑ i, (-a * Φ y (e i)) • f i) := by rw [map_sum]
    _ = -a * Φ x y := by rw [hdual y]

/-- Existence of a finite dual frame $(e_i, f_i)_{i \in \iota}$ for $\kappa = -a\Phi$ implies that
$H$ is finite-dimensional over $K$. -/
theorem finite_of_heisenberg_dual (Φ : LinearMap.BilinForm K H) (a : K) [Fintype ι]
    {e f : ι → H} (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) :
    Module.Finite K H :=
  Module.Finite.of_surjective (Fintype.linearCombination K f) fun x ↦
    ⟨fun i ↦ -a * Φ x (e i), by simpa [Fintype.linearCombination_apply] using hdual x⟩

/-- Over a field $K$ of characteristic zero, if finite families $(e_i)_{i \in \iota}$ and
$(f_i)_{i \in \iota}$ satisfy $\sum_i (-a \Phi(x, e_i)) f_i = x$ for all $x \in H$ and
$-a \Phi(e_i, f_i) = 1$ for all $i \in \iota$, then $\dim_K H = \lvert\iota\rvert$. -/
theorem finrank_eq_card_of_heisenberg_dual [CharZero K] {Φ : LinearMap.BilinForm K H}
    (hΦs : Φ.IsSymm) (a : K) [Fintype ι] {e f : ι → H}
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    Module.finrank K H = Fintype.card ι := by
  classical
  have : Module.Finite K H := finite_of_heisenberg_dual Φ a hdual
  let α : H →ₗ[K] (ι → K) :=
    { toFun := fun x i ↦ -a * Φ x (e i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by ext i; simp [mul_left_comm] }
  let β : (ι → K) →ₗ[K] H := Fintype.linearCombination K f
  have hβα : β ∘ₗ α = LinearMap.id := LinearMap.ext fun x ↦ by
    simpa [α, β, Fintype.linearCombination_apply] using hdual x
  have htr1 : LinearMap.trace K H (β ∘ₗ α) = (Module.finrank K H : K) := by
    rw [hβα, LinearMap.trace_id]
  have htr2 : LinearMap.trace K (ι → K) (α ∘ₗ β) = (Fintype.card ι : K) := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K ι), Matrix.trace]
    have hdiag (i : ι) : α (β (Pi.single i 1)) i = 1 := by
      have hβ : β (Pi.single i 1) = f i := by simp [β]
      rw [hβ]; change -a * Φ (f i) (e i) = 1
      rw [LinearMap.BilinForm.isSymm_def.mp hΦs (f i) (e i), hnorm i]
    simp [hdiag]
  exact Nat.cast_injective (by rw [← htr1, LinearMap.trace_comp_comm' α β, htr2])

/-- The spanning family $f$ of a normalized Heisenberg dual pair $(e, f)$ is a $K$-basis of $H$. -/
def heisenbergBasis [CharZero K] {Φ : LinearMap.BilinForm K H} (hΦs : Φ.IsSymm) (a : K)
    [Fintype ι] {e f : ι → H} (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) : Module.Basis ι K H :=
  basisOfTopLeSpanOfCardEqFinrank f
    (fun x _ ↦ hdual x ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (finrank_eq_card_of_heisenberg_dual hΦs a hdual hnorm).symm

/-- Underlying function of `heisenbergBasis` is the spanning family `f`. -/
theorem heisenbergBasis_def [CharZero K] {Φ : LinearMap.BilinForm K H} (hΦs : Φ.IsSymm) (a : K)
    [Fintype ι] {e f : ι → H} (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    ⇑(heisenbergBasis hΦs a hdual hnorm) = f := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

/-- The $i$-th basis vector of `heisenbergBasis` is $f_i$. -/
@[simp, grind =] theorem heisenbergBasis_apply [CharZero K] {Φ : LinearMap.BilinForm K H}
    (hΦs : Φ.IsSymm) (a : K) [Fintype ι] {e f : ι → H}
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) (i : ι) :
    heisenbergBasis hΦs a hdual hnorm i = f i := by rw [heisenbergBasis_def]

end AbelianDualFrame

section HeisenbergConformalDef
variable {K H ι : Type*} [Field K] [LieRing H] [LieAlgebra K H]
variable (Φ : LinearMap.BilinForm K H) (hΦ : Φ.lieInvariant H) (hΦs : Φ.IsSymm) (a : K)
variable [Fintype ι] (e f : ι → H)

/-- The **Heisenberg conformal vector**
$\omega_{\mathrm{Heis}} = \frac{1}{2} \sum_{i \in \iota} (e_i)_{(-1)} (f_i)_{(-1)} \lvert 0\rangle$
in `VacuumModule Φ hΦ hΦs a`. -/
def heisenbergConformalVector : VacuumModule Φ hΦ hΦs a :=
  (2 : K)⁻¹ • ∑ i, ((vacuumCurrentField Φ hΦ hΦs a (e i))[[-1]])
    (((vacuumCurrentField Φ hΦ hΦs a (f i))[[-1]]) (vacuum Φ hΦ hΦs a))

/-- Definitional unfolding of `heisenbergConformalVector`. -/
theorem heisenbergConformalVector_def : heisenbergConformalVector Φ hΦ hΦs a e f =
    (2 : K)⁻¹ • ∑ i, ((vacuumCurrentField Φ hΦ hΦs a (e i))[[-1]])
      (((vacuumCurrentField Φ hΦ hΦs a (f i))[[-1]]) (vacuum Φ hΦ hΦs a)) := by rfl

private lemma lie_vacuumCurrentField_abelian [IsLieAbelian H] (x y : H) (m n : ℤ) :
    ⁅(vacuumCurrentField Φ hΦ hΦs a x)[[m]], (vacuumCurrentField Φ hΦ hΦs a y)[[n]]⁆ =
      algebraMap K (Module.End K (VacuumModule Φ hΦ hΦs a))
        (if m + n = 0 then (m : K) * (-a * Φ x y) else 0) := by
  rw [lie_ncoeff_vacuumCurrentField, trivial_lie_zero, map_zero, map_zero, Pi.zero_apply, zero_add]
  congr 1; split_ifs with h
  · have hn : (n : K) = -(m : K) := by rw [show n = -m by omega, Int.cast_neg]
    rw [hn]; ring
  · rfl

private lemma ncoeff_heisenbergConformalVector_vacuum_eq_zero [CharZero K]
    {m : ℤ} (hm : 0 ≤ m) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]]) (vacuum Φ hΦ hΦs a) = 0 := by
  have h := (affineVertexAlgebra Φ hΦ hΦs a).ncoeff_field_apply_vacuum_of_nonneg
    (heisenbergConformalVector Φ hΦ hΦs a e f) (m + 1) (by omega)
  rwa [affineVertexAlgebra_vacuum] at h

/-- State--field expansion of the Heisenberg conformal vector:
$Y(\omega_{\mathrm{Heis}}, z) = \frac{1}{2} \sum_{i \in \iota} :J^{e_i}(z) J^{f_i}(z):$. -/
theorem affineVertexAlgebra_field_heisenbergConformalVector [CharZero K] :
    (affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f) =
      (2 : K)⁻¹ • ∑ i, normalOrder (vacuumCurrentField Φ hΦ hΦs a (e i))
        (vacuumCurrentField Φ hΦ hΦs a (f i)) := by
  rw [heisenbergConformalVector_def, map_smul, map_sum]; congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← affineVertexAlgebra_vacuum Φ hΦ hΦs a]
  exact field_quadratic_gen (affineVertexAlgebra Φ hΦ hΦs a)
    (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs a (e i))
    (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs a (f i))
    (by rw [affineVertexAlgebra_vacuum, affineStateEmbedding_apply])

end HeisenbergConformalDef

section HeisenbergConformalModes
variable {K H ι : Type*} [Field K] [CharZero K] [LieRing H] [LieAlgebra K H] [IsLieAbelian H]
variable (Φ : LinearMap.BilinForm K H) (hΦ : Φ.lieInvariant H) (hΦs : Φ.IsSymm) (a : K)
variable [Fintype ι] (e f : ι → H)

/-- **Heisenberg Virasoro--current commutator** ($K$-scalar form):
$[(\omega_{\mathrm{Heis}})_{(m+1)}, J^x_{(n)}] = -n J^x_{(m+n)}$. -/
theorem lie_ncoeff_heisenbergConformalVector_vacuumCurrentField
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) (m n : ℤ) :
    ⁅(((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]]),
      (vacuumCurrentField Φ hΦ hΦs a x)[[n]]⁆ =
      -((n : K) • (vacuumCurrentField Φ hΦ hΦs a x)[[m + n]]) :=
  lie_ncoeff_sum_normalOrder_gen (vacuumCurrentField Φ hΦ hΦs a) (fun y z ↦ -a * Φ y z) e f
    (lie_vacuumCurrentField_abelian Φ hΦ hΦs a) hdual (sum_heisenberg_dual_left hΦs a hdual)
    (affineVertexAlgebra_field_heisenbergConformalVector Φ hΦ hΦs a e f) x m n

/-- **Heisenberg Virasoro--current commutator** ($\mathbb{Z}$-scalar form). -/
theorem lie_ncoeff_heisenbergConformalVector_vacuumCurrentField_zsmul
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) (m n : ℤ) :
    ⁅(((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]]),
      (vacuumCurrentField Φ hΦ hΦs a x)[[n]]⁆ =
      (-n) • (vacuumCurrentField Φ hΦ hΦs a x)[[m + n]] := by
  rw [lie_ncoeff_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual x m n,
    neg_zsmul]
  exact congrArg Neg.neg
    (Int.cast_smul_eq_zsmul K (M := Module.End K (VacuumModule Φ hΦ hΦs a)) n _)

/-- Current-state commutator ($K$-scalar form):
$[L_m, (x_{(-1)}\lvert 0\rangle)_{(n)}] = -n (x_{(-1)}\lvert 0\rangle)_{(m+n)}$. -/
theorem lie_ncoeff_heisenbergConformalVector_affineStateEmbedding
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) (m n : ℤ) :
    ⁅(((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]]),
      (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[n]])⁆ =
      -((n : K) • ((affineVertexAlgebra Φ hΦ hΦs a).field
        (affineStateEmbedding Φ hΦ hΦs a x))[[m + n]]) := by
  rw [affineVertexAlgebra_field_affineStateEmbedding
    (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) x]
  exact lie_ncoeff_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual x m n

/-- Current-state commutator ($\mathbb{Z}$-scalar form). -/
theorem lie_ncoeff_heisenbergConformalVector_affineStateEmbedding_zsmul
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) (m n : ℤ) :
    ⁅(((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]]),
      (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[n]])⁆ =
      (-n) • ((affineVertexAlgebra Φ hΦ hΦs a).field
        (affineStateEmbedding Φ hΦ hΦs a x))[[m + n]] := by
  rw [lie_ncoeff_heisenbergConformalVector_affineStateEmbedding Φ hΦ hΦs a e f hdual x m n,
    neg_zsmul]
  exact congrArg Neg.neg
    (Int.cast_smul_eq_zsmul K (M := Module.End K (VacuumModule Φ hΦ hΦs a)) n _)

/-- **Translation mode of the Heisenberg conformal vector**:
$L_{-1} = (\omega_{\mathrm{Heis}})_{(0)} = T$. -/
theorem ncoeff_zero_heisenbergConformalVector
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[0]]) =
      vacuumTranslation Φ hΦ hΦs a := by
  refine eq_of_agree_on_negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a)
    (negModeSpan_vacuumCurrentField Φ hΦ hΦs a) ?_ (fun x k ↦ ?_)
  · have hvac := (affineVertexAlgebra Φ hΦ hΦs a).ncoeff_field_apply_vacuum_of_nonneg
      (heisenbergConformalVector Φ hΦ hΦs a e f) 0 (le_refl 0)
    rwa [affineVertexAlgebra_vacuum,
      ← vacuumTranslation_vacuum (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)] at hvac
  · have hL := lie_ncoeff_heisenbergConformalVector_vacuumCurrentField
      Φ hΦ hΦs a e f hdual x (-1) (-(k : ℤ) - 1)
    have hT := lie_vacuumTranslation_ncoeff_currentField
      (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) x (-(k : ℤ) - 1)
    rw [show (-1 : ℤ) + 1 = 0 by omega,
      show -1 + (-(k : ℤ) - 1) = -(k : ℤ) - 1 - 1 by omega] at hL
    rw [← vacuumCurrentField_def] at hT; exact hL.trans hT.symm

private theorem ncoeff_pos_heisenbergConformalVector_apply_eq_sum
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) {m : ℤ} (hm : 1 ≤ m) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[m + 1]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) =
      (2 : K)⁻¹ • ∑ i,
        (if m - 1 + -1 = 0 then ((m - 1 : ℤ) : K) * (-a * Φ (e i) (f i)) else 0) •
          vacuum Φ hΦ hΦs a := by
  conv_lhs => arg 2; rw [heisenbergConformalVector_def]
  rw [map_smul, map_sum]; congr 1
  exact sum_congr rfl fun i _ ↦
    apply_quadratic_pos_gen (vacuumCurrentField Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a)
      (fun y z ↦ -a * Φ y z)
      (fun r ↦ ((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[r + 1]])
      (fun x _ hn ↦ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x hn)
      (lie_vacuumCurrentField_abelian Φ hΦ hΦs a)
      (fun _ hr ↦ ncoeff_heisenbergConformalVector_vacuum_eq_zero Φ hΦ hΦs a e f hr)
      (lie_ncoeff_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual)
      (e i) (f i) hm

/-- **Conformal weight-$2$ identity**:
$L_0 \omega_{\mathrm{Heis}} = (\omega_{\mathrm{Heis}})_{(1)} \omega_{\mathrm{Heis}} =
2 \omega_{\mathrm{Heis}}$. -/
theorem ncoeff_one_heisenbergConformalVector_apply
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[1]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) =
      (2 : K) • heisenbergConformalVector Φ hΦ hΦs a e f := by
  simpa only [zero_add] using
    apply_quadratic_zero_sum_gen (vacuumCurrentField Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) e f
      (fun r ↦ ((affineVertexAlgebra Φ hΦ hΦs a).field
        (heisenbergConformalVector Φ hΦ hΦs a e f))[[r + 1]])
      (fun _ hr ↦ ncoeff_heisenbergConformalVector_vacuum_eq_zero Φ hΦ hΦs a e f hr)
      (lie_ncoeff_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual)
      (heisenbergConformalVector_def Φ hΦ hΦs a e f)

/-- **Quasi-primary vanishing**:
$L_1 \omega_{\mathrm{Heis}} = (\omega_{\mathrm{Heis}})_{(2)} \omega_{\mathrm{Heis}} = 0$. -/
theorem ncoeff_two_heisenbergConformalVector_apply
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[2]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) = 0 := by
  rw [show (2 : ℤ) = 1 + 1 by omega,
    ncoeff_pos_heisenbergConformalVector_apply_eq_sum Φ hΦ hΦs a e f hdual (le_refl 1),
    sum_eq_zero (fun _ _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_smul]),
    smul_zero]

/-- **Central-charge mode identity**:
$L_2 \omega_{\mathrm{Heis}} = (\omega_{\mathrm{Heis}})_{(3)} \omega_{\mathrm{Heis}} =
\frac{\lvert\iota\rvert}{2} \lvert 0\rangle$. -/
theorem ncoeff_three_heisenbergConformalVector_apply
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[3]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) =
      ((Fintype.card ι : K) / 2) • vacuum Φ hΦ hΦs a := by
  rw [show (3 : ℤ) = 2 + 1 by omega,
    ncoeff_pos_heisenbergConformalVector_apply_eq_sum Φ hΦ hΦs a e f hdual (by omega)]
  have hterm (i : ι) :
      (if (2 : ℤ) - 1 + -1 = 0 then (((2 : ℤ) - 1 : ℤ) : K) * (-a * Φ (e i) (f i))
          else 0) • vacuum Φ hΦ hΦs a =
        vacuum Φ hΦ hΦs a := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hnorm i]; simp
  simp only [hterm, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, div_eq_inv_mul]

/-- Rational-algebra form of $(\omega_{\mathrm{Heis}})_{(3)} \omega_{\mathrm{Heis}} =
(\lvert\iota\rvert / 2)\lvert 0\rangle$. -/
theorem ncoeff_three_heisenbergConformalVector_apply_ratCast
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[3]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) =
      (algebraMap ℚ K (2 : ℚ)⁻¹ * (Fintype.card ι : K)) • vacuum Φ hΦ hΦs a := by
  rw [ncoeff_three_heisenbergConformalVector_apply Φ hΦ hΦs a e f hdual hnorm]
  congr 1; rw [map_inv₀, map_ofNat, div_eq_inv_mul]

/-- **Higher-mode vanishing**:
$(\omega_{\mathrm{Heis}})_{(j)} \omega_{\mathrm{Heis}} = 0$ for every integer $j \ge 4$. -/
theorem ncoeff_heisenbergConformalVector_apply_eq_zero_of_four_le
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) {j : ℤ} (hj : 4 ≤ j) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[j]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) = 0 := by
  rw [show j = (j - 1) + 1 by omega,
    ncoeff_pos_heisenbergConformalVector_apply_eq_sum Φ hΦ hΦs a e f hdual (by omega),
    sum_eq_zero (fun _ _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_smul]),
    smul_zero]

/-- **Non-primarity witness mode at positive rank**: when $\iota$ is nonempty ($d \ge 1$),
$L_2 \omega_{\mathrm{Heis}} = (\omega_{\mathrm{Heis}})_{(3)} \omega_{\mathrm{Heis}} \ne 0$. -/
theorem ncoeff_three_heisenbergConformalVector_apply_ne_zero [Nonempty ι]
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (heisenbergConformalVector Φ hΦ hΦs a e f))[[3]])
      (heisenbergConformalVector Φ hΦ hΦs a e f) ≠ 0 := by
  rw [ncoeff_three_heisenbergConformalVector_apply Φ hΦ hΦs a e f hdual hnorm]
  have hcard : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact smul_ne_zero (div_ne_zero hcard two_ne_zero) (vacuum_ne_zero Φ hΦ hΦs a)

/-- **Heisenberg Virasoro--current commutator (`virasoroMode` form)**:
$[L_m, J^x_{(n)}] = -n J^x_{(m+n)}$ for all $x \in H$ and $m, n \in \mathbb{Z}$. -/
theorem lie_virasoroMode_heisenbergConformalVector_vacuumCurrentField
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x) (x : H) (m n : ℤ) :
    ⁅(affineVertexAlgebra Φ hΦ hΦs a).virasoroMode
        (heisenbergConformalVector Φ hΦ hΦs a e f) m,
      (vacuumCurrentField Φ hΦ hΦs a x)[[n]]⁆ =
      -((n : K) • (vacuumCurrentField Φ hΦ hΦs a x)[[m + n]]) := by
  rw [(affineVertexAlgebra Φ hΦ hΦs a).virasoroMode_def]
  exact lie_ncoeff_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual x m n

/-- **Heisenberg conformal vector (`Fintype.card` central charge)**: $\omega_{\mathrm{Heis}}$ is a
conformal vector of central charge $c = \lvert\iota\rvert$ in
`affineVertexAlgebra Φ hΦ hΦs a`. -/
theorem isConformalVector_heisenbergConformalVector
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (affineVertexAlgebra Φ hΦ hΦs a).IsConformalVector
      (heisenbergConformalVector Φ hΦ hΦs a e f) (Fintype.card ι : K) := by
  rw [(affineVertexAlgebra Φ hΦ hΦs a).isConformalVector_iff_field]
  refine ⟨?_, ncoeff_one_heisenbergConformalVector_apply Φ hΦ hΦs a e f hdual,
    ncoeff_two_heisenbergConformalVector_apply Φ hΦ hΦs a e f hdual, ?_, fun _ hj ↦
      ncoeff_heisenbergConformalVector_apply_eq_zero_of_four_le Φ hΦ hΦs a e f hdual hj⟩
  · rw [ncoeff_zero_heisenbergConformalVector Φ hΦ hΦs a e f hdual,
      affineVertexAlgebra_translation]
  · rw [ncoeff_three_heisenbergConformalVector_apply Φ hΦ hΦs a e f hdual hnorm,
      affineVertexAlgebra_vacuum]

/-- **Heisenberg conformal vector (`Module.finrank` central charge)**: $\omega_{\mathrm{Heis}}$ is
a conformal vector of central charge $c = \dim_K H$ in `affineVertexAlgebra Φ hΦ hΦs a`. -/
theorem isConformalVector_heisenbergConformalVector_finrank
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (affineVertexAlgebra Φ hΦ hΦs a).IsConformalVector
      (heisenbergConformalVector Φ hΦ hΦs a e f) (Module.finrank K H : K) := by
  rw [finrank_eq_card_of_heisenberg_dual hΦs a hdual hnorm]
  exact isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e f hdual hnorm

/-- **Primarity of generating Heisenberg currents**: every generating current state
$x_{(-1)}\lvert 0\rangle$ ($x \in H$) is primary of conformal weight $1$ with respect to
$\omega_{\mathrm{Heis}}$. -/
theorem isPrimary_affineStateEmbedding_heisenberg
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) (x : H) :
    (affineVertexAlgebra Φ hΦ hΦs a).IsPrimary
      (heisenbergConformalVector Φ hΦ hΦs a e f) (affineStateEmbedding Φ hΦ hΦs a x) 1 := by
  rw [(affineVertexAlgebra Φ hΦ hΦs a).isPrimary_iff_lie_virasoroMode
    (isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e f hdual hnorm)]
  intro m n
  rw [(affineVertexAlgebra Φ hΦ hΦs a).virasoroMode_def,
    lie_ncoeff_heisenbergConformalVector_affineStateEmbedding Φ hΦ hΦs a e f hdual x m n]
  exact (neg_smul (n : K) _).symm.trans (congrArg (· • _) (by ring))

/-- **Quasi-primarity of $\omega_{\mathrm{Heis}}$**: the Heisenberg conformal vector is
quasi-primary of conformal weight $2$ with respect to itself. -/
theorem isQuasiPrimary_heisenbergConformalVector
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    (affineVertexAlgebra Φ hΦ hΦs a).IsQuasiPrimary
      (heisenbergConformalVector Φ hΦ hΦs a e f)
      (heisenbergConformalVector Φ hΦ hΦs a e f) 2 :=
  (isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e f hdual hnorm).isQuasiPrimary

/-- **Non-primarity of $\omega_{\mathrm{Heis}}$ at positive rank (arbitrary weight)**: when $\iota$
is nonempty ($d \ge 1$), $\omega_{\mathrm{Heis}}$ is not primary of any conformal weight
$\Delta \in K$. -/
theorem not_isPrimary_heisenbergConformalVector_of_weight [Nonempty ι]
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) (Δ : K) :
    ¬ (affineVertexAlgebra Φ hΦ hΦs a).IsPrimary
      (heisenbergConformalVector Φ hΦ hΦs a e f)
      (heisenbergConformalVector Φ hΦ hΦs a e f) Δ :=
  (affineVertexAlgebra Φ hΦ hΦs a).not_isPrimary_conformalVector_of_ne_zero
    (isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e f hdual hnorm)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) Δ

/-- **Non-primarity of $\omega_{\mathrm{Heis}}$ of conformal weight $2$**: when $\iota$ is nonempty
($d \ge 1$), $\omega_{\mathrm{Heis}}$ is not primary of conformal weight $2$. -/
theorem not_isPrimary_heisenbergConformalVector [Nonempty ι]
    (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
    (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1) :
    ¬ (affineVertexAlgebra Φ hΦ hΦs a).IsPrimary
      (heisenbergConformalVector Φ hΦ hΦs a e f)
      (heisenbergConformalVector Φ hΦ hΦs a e f) 2 :=
  not_isPrimary_heisenbergConformalVector_of_weight Φ hΦ hΦs a e f hdual hnorm 2

end HeisenbergConformalModes

/-! ### 5. Concrete Rank-`d` Heisenberg Witnesses over `ℚ` -/

section RationalHeisenbergWitnesses
open TauCeti

/-- Symmetric trace bilinear form restricted to `diagonalCartan ℚ (Fin d)`. -/
def ratHeisenbergBilin (d : ℕ) : LinearMap.BilinForm ℚ (diagonalCartan ℚ (Fin d)) :=
  (traceBilinForm ℚ (Fin d)).compl₁₂ (diagonalCartan ℚ (Fin d)).incl.toLinearMap
    (diagonalCartan ℚ (Fin d)).incl.toLinearMap

/-- Definitional unfolding of `ratHeisenbergBilin`. -/
theorem ratHeisenbergBilin_def (d : ℕ) : ratHeisenbergBilin d =
    (traceBilinForm ℚ (Fin d)).compl₁₂ (diagonalCartan ℚ (Fin d)).incl.toLinearMap
      (diagonalCartan ℚ (Fin d)).incl.toLinearMap := by rfl

/-- Evaluation formula for `ratHeisenbergBilin d`: the trace of the matrix product $xy$. -/
@[simp, grind =] theorem ratHeisenbergBilin_apply {d : ℕ} (x y : diagonalCartan ℚ (Fin d)) :
    ratHeisenbergBilin d x y = ((x : Matrix (Fin d) (Fin d) ℚ) * y).trace := by
  simp [ratHeisenbergBilin_def]

/-- Symmetry of `ratHeisenbergBilin d`. -/
theorem ratHeisenbergBilin_isSymm (d : ℕ) : (ratHeisenbergBilin d).IsSymm :=
  ⟨fun x y ↦ by simp [Matrix.trace_mul_comm (x : Matrix (Fin d) (Fin d) ℚ) y]⟩

/-- Standard orthonormal diagonal basis of `diagonalCartan ℚ (Fin d)`. -/
def ratHeisenbergGen (d : ℕ) (i : Fin d) : diagonalCartan ℚ (Fin d) :=
  diagonalEquiv ℚ (Fin d) (Pi.single i 1)

/-- Definitional unfolding of `ratHeisenbergGen`. -/
theorem ratHeisenbergGen_def (d : ℕ) (i : Fin d) :
    ratHeisenbergGen d i = diagonalEquiv ℚ (Fin d) (Pi.single i 1) := by rfl

/-- Matrix coercion of `ratHeisenbergGen d i` is the single-entry matrix $E_{i,i}$. -/
@[simp, grind =] theorem coe_ratHeisenbergGen {d : ℕ} (i : Fin d) :
    (ratHeisenbergGen d i : Matrix (Fin d) (Fin d) ℚ) = Matrix.single i i 1 := by
  rw [ratHeisenbergGen_def, diagonalEquiv_apply, Matrix.diagonal_single]

/-- Dual-frame expansion for `ratHeisenbergGen d` at central value $a = -1$. -/
theorem sum_ratHeisenbergGen_dual {d : ℕ} (x : diagonalCartan ℚ (Fin d)) :
    ∑ i : Fin d, (-(-1 : ℚ) * ratHeisenbergBilin d x (ratHeisenbergGen d i)) •
      ratHeisenbergGen d i = x := by
  obtain ⟨v, rfl⟩ := (diagonalEquiv ℚ (Fin d)).surjective x
  have hpair (i : Fin d) :
      ratHeisenbergBilin d (diagonalEquiv ℚ (Fin d) v) (ratHeisenbergGen d i) = v i := by
    rw [ratHeisenbergBilin_apply, diagonalEquiv_apply, ratHeisenbergGen_def, diagonalEquiv_apply,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun hi ↦ absurd (mem_univ i) hi)]; simp
  rw [sum_congr rfl (fun i _ ↦ by rw [hpair i, neg_neg, one_mul])]
  simp only [ratHeisenbergGen_def, ← map_smul, ← map_sum]
  congr 1; ext j; simp [Pi.single_apply]

/-- Unit normalization $\kappa(e_i, e_i) = 1$ for `ratHeisenbergGen d` at $a = -1$. -/
theorem ratHeisenbergGen_norm {d : ℕ} (i : Fin d) :
    -(-1 : ℚ) * ratHeisenbergBilin d (ratHeisenbergGen d i) (ratHeisenbergGen d i) = 1 := by simp

/-- Concrete rank-$d$ Heisenberg conformal vector over $\mathbb{Q}$ indexed by `Fin d`. -/
def ratHeisenbergConformalVector (d : ℕ) :
    VacuumModule (ratHeisenbergBilin d) (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
      (ratHeisenbergBilin_isSymm d) (-1 : ℚ) :=
  heisenbergConformalVector (ratHeisenbergBilin d)
    (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
    (ratHeisenbergBilin_isSymm d) (-1 : ℚ) (ratHeisenbergGen d) (ratHeisenbergGen d)

/-- Definitional unfolding of `ratHeisenbergConformalVector`. -/
theorem ratHeisenbergConformalVector_def (d : ℕ) : ratHeisenbergConformalVector d =
    heisenbergConformalVector (ratHeisenbergBilin d)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
      (ratHeisenbergBilin_isSymm d) (-1 : ℚ) (ratHeisenbergGen d) (ratHeisenbergGen d) := by rfl

/-- Concrete non-vacuity witness for the rank-$(d+1)$ rational Heisenberg vertex algebra
($d + 1 = 1$ and `[Nontrivial]` `Fin 2` at $d + 1 = 2$): $\dim_{\mathbb{Q}} \mathfrak{h} = d + 1$
and $L_2 \omega_{\mathrm{Heis}} = \frac{d + 1}{2}\lvert 0\rangle \ne 0$. -/
theorem ncoeff_three_ratHeisenbergConformalVector_ne_zero (d : ℕ) :
    Module.finrank ℚ (diagonalCartan ℚ (Fin (d + 1))) = d + 1 ∧
      (((affineVertexAlgebra (ratHeisenbergBilin (d + 1))
          (lieInvariant_of_isLieAbelian (ratHeisenbergBilin (d + 1)))
          (ratHeisenbergBilin_isSymm (d + 1)) (-1 : ℚ)).field
        (ratHeisenbergConformalVector (d + 1)))[[3]])
        (ratHeisenbergConformalVector (d + 1)) ≠ 0 :=
  ⟨by simpa using finrank_eq_card_of_heisenberg_dual
        (ratHeisenbergBilin_isSymm (d + 1)) (-1 : ℚ)
        sum_ratHeisenbergGen_dual ratHeisenbergGen_norm,
    ncoeff_three_heisenbergConformalVector_apply_ne_zero _ _ _ _ _ _
      sum_ratHeisenbergGen_dual ratHeisenbergGen_norm⟩

/-- Concrete conformal-vector witness on `diagonalCartan ℚ (Fin d)`: central charge $d$,
weight-$1$ primary generators `ratHeisenbergGen d i`, and weight-$2$ quasi-primarity. -/
theorem isConformalVector_ratHeisenbergConformalVector (d : ℕ) :
    (affineVertexAlgebra (ratHeisenbergBilin d)
        (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
        (ratHeisenbergBilin_isSymm d) (-1 : ℚ)).IsConformalVector
      (ratHeisenbergConformalVector d) (d : ℚ) ∧
    (∀ i : Fin d, (affineVertexAlgebra (ratHeisenbergBilin d)
        (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
        (ratHeisenbergBilin_isSymm d) (-1 : ℚ)).IsPrimary
      (ratHeisenbergConformalVector d)
      (affineStateEmbedding (ratHeisenbergBilin d)
        (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
        (ratHeisenbergBilin_isSymm d) (-1 : ℚ) (ratHeisenbergGen d i)) 1) ∧
    (affineVertexAlgebra (ratHeisenbergBilin d)
        (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
        (ratHeisenbergBilin_isSymm d) (-1 : ℚ)).IsQuasiPrimary
      (ratHeisenbergConformalVector d) (ratHeisenbergConformalVector d) 2 := by
  refine ⟨?_, fun i ↦ isPrimary_affineStateEmbedding_heisenberg _ _ _ _ _ _
    sum_ratHeisenbergGen_dual ratHeisenbergGen_norm _,
    isQuasiPrimary_heisenbergConformalVector _ _ _ _ _ _
      sum_ratHeisenbergGen_dual ratHeisenbergGen_norm⟩
  simpa [ratHeisenbergConformalVector_def] using
    isConformalVector_heisenbergConformalVector (ratHeisenbergBilin d)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d)) (ratHeisenbergBilin_isSymm d) (-1 : ℚ)
      (ratHeisenbergGen d) (ratHeisenbergGen d) sum_ratHeisenbergGen_dual ratHeisenbergGen_norm

/-- Concrete non-primarity witness on `diagonalCartan ℚ (Fin (d + 1))` ($d + 1 \ge 1$, including
`[Nontrivial]` `Fin 2` at $d = 1$): `ratHeisenbergConformalVector (d + 1)` is not primary of any
weight $\Delta \in \mathbb{Q}$. -/
theorem not_isPrimary_ratHeisenbergConformalVector (d : ℕ) (Δ : ℚ) :
    ¬ (affineVertexAlgebra (ratHeisenbergBilin (d + 1))
        (lieInvariant_of_isLieAbelian (ratHeisenbergBilin (d + 1)))
        (ratHeisenbergBilin_isSymm (d + 1)) (-1 : ℚ)).IsPrimary
      (ratHeisenbergConformalVector (d + 1)) (ratHeisenbergConformalVector (d + 1)) Δ :=
  not_isPrimary_heisenbergConformalVector_of_weight _ _ _ _ _ _
    sum_ratHeisenbergGen_dual ratHeisenbergGen_norm Δ

end RationalHeisenbergWitnesses

end TauCeti.CurrentAlgebra
