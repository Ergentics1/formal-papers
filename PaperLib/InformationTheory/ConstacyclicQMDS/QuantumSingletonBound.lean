module

public import PaperLib.InformationTheory.ConstacyclicQMDS.QuantumCode
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Hilbert-Space Quantum Singleton Bound

This module proves the standard Lean axioms Hilbert-space Quantum Singleton Bound on `QuditSpace Q
ι` via
discrete Weyl operator Parseval identities and Shor–Laflamme / Rains weight enumerators:

1. **Discrete Weyl Parseval identities** (`QuantumInformation.singleWeyl`,
   `QuantumInformation.tensorWeyl_parseval`, `QuantumInformation.first_subset_parseval`,
   `QuantumInformation.second_subset_parseval`): exact Fourier–Weyl orthogonality relating partial
   trace purities to support-filtered operator traces.
2. **Quantum Singleton Bound** (`QuantumInformation.quantum_singleton_bound_le`,
   `QuantumInformation.quantum_singleton_bound_eq_one_of_lt`,
   `QuantumInformation.quantum_singleton_bound_two_mul_le`,
   `QuantumInformation.quantum_singleton_bound_qary`,
   `QuantumInformation.IsQuantumCodeQary.quantum_singleton_bound`): `2(d - 1) ≤ n`,
   `K ≤ q ^ (n - 2(d - 1))`, and `k + 2 d ≤ n + 2` for every `[[n, k, d]]_q` quantum code (`q ≥ 2`).

## Main declarations

- `QuantumInformation.singleWeyl`, `QuantumInformation.tensorWeyl_parseval`
- `QuantumInformation.rawWeightA`, `QuantumInformation.rawWeightB`
- `QuantumInformation.quantum_singleton_bound_le`,
  `QuantumInformation.quantum_singleton_bound_eq_one_of_lt`,
  `QuantumInformation.quantum_singleton_bound_two_mul_le`,
  `QuantumInformation.quantum_singleton_bound_qary`,
  `QuantumInformation.IsQuantumCodeQary.quantum_singleton_bound`
-/

@[expose] public section

open Finset BigOperators
open scoped InnerProductSpace

namespace QuantumInformation

section QuantumSingletonBound

/-- Single-qudit discrete Weyl matrix kernel on `Q` via `e : Q ≃ ZMod q`. -/
noncomputable def singleWeyl {Q : Type*} {q : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    (ab : ZMod q × ZMod q) (x y : Q) : ℂ :=
  if e x = e y + ab.1 then ZMod.stdAddChar (ab.2 * e y) else 0

/-- At `ab = 0`, `singleWeyl e 0 x y` is the Kronecker delta `if x = y then 1 else 0`. -/
@[simp]
theorem singleWeyl_zero {Q : Type*} [DecidableEq Q] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    (x y : Q) :
    singleWeyl e 0 x y = if x = y then 1 else 0 := by
  simp only [singleWeyl, Prod.fst_zero, add_zero, Prod.snd_zero, zero_mul,
    AddChar.map_zero_eq_one, e.apply_eq_iff_eq]

/-- Injectivity of `mulShift` for `ZMod.stdAddChar` on `ZMod q`. -/
theorem zmod_stdAddChar_mulShift_inj {q : ℕ} [NeZero q] {y₁ y₂ : ZMod q} :
    (ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift y₁ =
      (ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift y₂ ↔ y₁ = y₂ := by
  constructor
  · intro h
    have hsub : (ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift (y₁ - y₂) = 1 := by
      ext b
      have hb := DFunLike.congr_fun h b
      simp only [AddChar.mulShift_apply] at hb ⊢
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, hb, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one, one_apply]
    by_contra hne
    exact (ZMod.isPrimitive_stdAddChar q) (sub_ne_zero.mpr hne) hsub
  · rintro rfl; rfl

/-- Single-site discrete Weyl Parseval identity on `Q` (`|Q| = q`). -/
theorem singleWeyl_parseval {Q : Type*} [Fintype Q] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    (f : Q → Q → ℂ) :
    ∑ ab : ZMod q × ZMod q,
        (∑ x : Q, ∑ y : Q, f x y * singleWeyl e ab x y) *
          star (∑ x : Q, ∑ y : Q, f x y * singleWeyl e ab x y) =
      (q : ℂ) * ∑ x : Q, ∑ y : Q, f x y * star (f x y) := by
  have hchar_pos : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n q]; exact NeZero.pos q
  have hinner : ∀ a b : ZMod q,
      (∑ x : Q, ∑ y : Q, f x y * singleWeyl e (a, b) x y) =
        ∑ y' : ZMod q, f (e.symm (y' + a)) (e.symm y') * ZMod.stdAddChar (b * y') := by
    intro a b
    rw [← Equiv.sum_comp e.symm]
    simp_rw [← Equiv.sum_comp e.symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    simp only [singleWeyl, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single_of_mem (y' + a) (Finset.mem_univ _)]
    · simp
    · intro x' _ hne; simp [hne]
  rw [Fintype.sum_prod_type]
  simp_rw [hinner]
  have hsum_b : ∀ a : ZMod q,
      (∑ b : ZMod q,
          (∑ y₁ : ZMod q, f (e.symm (y₁ + a)) (e.symm y₁) * ZMod.stdAddChar (b * y₁)) *
            star (∑ y₂ : ZMod q, f (e.symm (y₂ + a)) (e.symm y₂) * ZMod.stdAddChar (b * y₂))) =
        (q : ℂ) * ∑ y' : ZMod q,
          f (e.symm (y' + a)) (e.symm y') * star (f (e.symm (y' + a)) (e.symm y')) := by
    intro a
    simp_rw [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) ?_
    have hpair : ∀ y₁ y₂ : ZMod q,
        (∑ b : ZMod q,
            f (e.symm (y₁ + a)) (e.symm y₁) * ZMod.stdAddChar (b * y₁) *
              star (f (e.symm (y₂ + a)) (e.symm y₂) * ZMod.stdAddChar (b * y₂))) =
          if y₁ = y₂ then (q : ℂ) *
            (f (e.symm (y₁ + a)) (e.symm y₁) * star (f (e.symm (y₂ + a)) (e.symm y₂)))
          else 0 := by
      intro y₁ y₂
      have hpull : (∑ b : ZMod q,
            f (e.symm (y₁ + a)) (e.symm y₁) * ZMod.stdAddChar (b * y₁) *
              star (f (e.symm (y₂ + a)) (e.symm y₂) * ZMod.stdAddChar (b * y₂))) =
          (f (e.symm (y₁ + a)) (e.symm y₁) * star (f (e.symm (y₂ + a)) (e.symm y₂))) *
            ∑ b : ZMod q,
              ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift y₁) b *
                star (((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift y₂) b) := by
        simp_rw [star_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [AddChar.mulShift_apply, mul_comm y₁ b, mul_comm y₂ b]
        ring
      rw [hpull, AddChar.sum_mul_star_eq_ite hchar_pos]
      simp only [zmod_stdAddChar_mulShift_inj, ZMod.card]
      split_ifs <;> ring
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum]
  simp_rw [hsum_b, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hshift : ∀ y' : ZMod q,
      (∑ a : ZMod q,
          f (e.symm (y' + a)) (e.symm y') * star (f (e.symm (y' + a)) (e.symm y'))) =
        ∑ x' : ZMod q, f (e.symm x') (e.symm y') * star (f (e.symm x') (e.symm y')) := fun y' ↦
    Equiv.sum_comp (Equiv.addLeft y')
      (fun x' ↦ f (e.symm x') (e.symm y') * star (f (e.symm x') (e.symm y')))
  simp_rw [hshift]
  rw [Finset.sum_comm,
    Equiv.sum_comp e.symm (fun x ↦ ∑ y' : ZMod q, f x (e.symm y') * star (f x (e.symm y')))]
  refine Finset.sum_congr rfl fun x _ ↦
    Equiv.sum_comp e.symm (fun y ↦ f x y * star (f x y))

/-- Splitting equivalence `(↥(insert a S) → X) ≃ X × (↥S → X)` when `a ∉ S`. -/
def insertPiEquiv {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) (X : Type*) :
    (↥(insert a S) → X) ≃ X × (↥S → X) where
  toFun g := (g ⟨a, Finset.mem_insert_self a S⟩, fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p j :=
    if hja : j.1 = a then p.1 else p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hja⟩
  left_inv g := by
    ext ⟨j, hj⟩
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja]
  right_inv := fun ⟨x, f⟩ ↦ by
    refine Prod.ext (by simp) ?_
    ext ⟨i, hi⟩
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    simp [hia]

/-- Product over `↥(insert a S)` splits into the `a`-factor times the product over `↥S`. -/
theorem prod_insertPiEquiv {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    {M : Type*} [CommMonoid M] (F : ι → M) :
    (∏ j : ↥(insert a S), F j.1) = F a * ∏ i : ↥S, F i.1 := by
  have h1 : (∏ j : ↥(insert a S), F j.1) = ∏ j ∈ insert a S, F j :=
    Finset.prod_coe_sort (insert a S) F
  have h2 : (∏ i : ↥S, F i.1) = ∏ i ∈ S, F i := Finset.prod_coe_sort S F
  rw [h1, Finset.prod_insert ha, h2]

/-- Multi-qudit discrete Weyl Parseval identity on any subset `S : Finset ι`. -/
theorem tensorWeyl_parseval {Q ι : Type*} [Fintype Q] [DecidableEq ι] {q : ℕ} [NeZero q]
    (e : Q ≃ ZMod q) (S : Finset ι) (G : (S → Q) → (S → Q) → ℂ) :
    ∑ α : S → ZMod q × ZMod q,
        (∑ u : S → Q, ∑ v : S → Q, G u v * ∏ i : S, singleWeyl e (α i) (u i) (v i)) *
          star (∑ u : S → Q, ∑ v : S → Q, G u v * ∏ i : S, singleWeyl e (α i) (u i) (v i)) =
      (q : ℂ) ^ S.card * ∑ u : S → Q, ∑ v : S → Q, G u v * star (G u v) := by
  induction S using Finset.induction_on with
  | empty =>
    have huniq1 : Unique ((∅ : Finset ι) → ZMod q × ZMod q) := Pi.uniqueOfIsEmpty _
    have huniq2 : Unique ((∅ : Finset ι) → Q) := Pi.uniqueOfIsEmpty _
    simp [Finset.univ_unique]
  | @insert a S ha ih =>
    let eA := insertPiEquiv ha (ZMod q × ZMod q)
    let eQ := insertPiEquiv ha Q
    rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
    have hprod_split : ∀ (ab : ZMod q × ZMod q) (α' : S → ZMod q × ZMod q)
        (x y : Q) (u' v' : S → Q),
        (∏ j : ↥(insert a S),
            singleWeyl e (eA.symm (ab, α') j) (eQ.symm (x, u') j) (eQ.symm (y, v') j)) =
          singleWeyl e ab x y * ∏ i : S, singleWeyl e (α' i) (u' i) (v' i) := by
      intro ab α' x y u' v'
      let H : ι → ℂ := fun k ↦
        if hka : k = a then singleWeyl e ab x y
        else if hkS : k ∈ S then singleWeyl e (α' ⟨k, hkS⟩) (u' ⟨k, hkS⟩) (v' ⟨k, hkS⟩)
        else 1
      have h1 : (∏ j : ↥(insert a S),
          singleWeyl e (eA.symm (ab, α') j) (eQ.symm (x, u') j) (eQ.symm (y, v') j)) =
          ∏ j : ↥(insert a S), H j.1 := by
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        by_cases hja : j = a
        · subst hja; simp [H, eA, eQ, insertPiEquiv]
        · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja
          simp [H, hja, hjS, eA, eQ, insertPiEquiv]
      have h2 : (∏ i : S, H i.1) = ∏ i : S, singleWeyl e (α' i) (u' i) (v' i) := by
        refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [H, hia, hi]
      rw [h1, prod_insertPiEquiv ha H, h2]
      simp [H]
    have hinner_uv : ∀ (ab : ZMod q × ZMod q) (α' : S → ZMod q × ZMod q),
        (∑ u : ↥(insert a S) → Q, ∑ v : ↥(insert a S) → Q,
            G u v * ∏ j : ↥(insert a S), singleWeyl e (eA.symm (ab, α') j) (u j) (v j)) =
          ∑ x : Q, ∑ y : Q,
            (∑ u' : S → Q, ∑ v' : S → Q,
              G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                ∏ i : S, singleWeyl e (α' i) (u' i) (v' i)) * singleWeyl e ab x y := by
      intro ab α'
      rw [← Equiv.sum_comp eQ.symm]
      simp_rw [← Equiv.sum_comp eQ.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [hprod_split]; ring
    simp_rw [hinner_uv]
    rw [Finset.sum_comm]
    simp_rw [singleWeyl_parseval e]
    rw [← Finset.mul_sum]
    have hrec : (∑ α' : S → ZMod q × ZMod q, ∑ x : Q, ∑ y : Q,
          (∑ u' : S → Q, ∑ v' : S → Q,
            G (eQ.symm (x, u')) (eQ.symm (y, v')) *
              ∏ i : S, singleWeyl e (α' i) (u' i) (v' i)) *
            star (∑ u' : S → Q, ∑ v' : S → Q,
              G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                ∏ i : S, singleWeyl e (α' i) (u' i) (v' i))) =
        (q : ℂ) ^ S.card * ∑ u : ↥(insert a S) → Q, ∑ v : ↥(insert a S) → Q,
          G u v * star (G u v) := by
      rw [Finset.sum_comm]
      have hswap_α : ∀ x : Q,
          (∑ α' : S → ZMod q × ZMod q, ∑ y : Q,
            (∑ u' : S → Q, ∑ v' : S → Q,
              G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                ∏ i : S, singleWeyl e (α' i) (u' i) (v' i)) *
              star (∑ u' : S → Q, ∑ v' : S → Q,
                G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                  ∏ i : S, singleWeyl e (α' i) (u' i) (v' i))) =
          ∑ y : Q, ∑ α' : S → ZMod q × ZMod q,
            (∑ u' : S → Q, ∑ v' : S → Q,
              G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                ∏ i : S, singleWeyl e (α' i) (u' i) (v' i)) *
              star (∑ u' : S → Q, ∑ v' : S → Q,
                G (eQ.symm (x, u')) (eQ.symm (y, v')) *
                  ∏ i : S, singleWeyl e (α' i) (u' i) (v' i)) := fun _ ↦ Finset.sum_comm
      simp_rw [hswap_α, ih, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp eQ.symm]
      simp_rw [← Equiv.sum_comp eQ.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    rw [hrec, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]

/-- Real-norm version of `tensorWeyl_parseval`. -/
theorem tensorWeyl_parseval_real {Q ι : Type*} [Fintype Q] [DecidableEq ι] {q : ℕ} [NeZero q]
    (e : Q ≃ ZMod q) (S : Finset ι) (G : (S → Q) → (S → Q) → ℂ) :
    ∑ α : S → ZMod q × ZMod q,
        ‖∑ u : S → Q, ∑ v : S → Q, G u v * ∏ i : S, singleWeyl e (α i) (u i) (v i)‖ ^ 2 =
      (q : ℝ) ^ S.card * ∑ u : S → Q, ∑ v : S → Q, ‖G u v‖ ^ 2 := by
  refine Complex.ofReal_inj.mp ?_
  push_cast
  simp_rw [← Complex.mul_conj', ← RCLike.star_def]
  exact tensorWeyl_parseval e S G

/-- Global `n`-qudit Weyl basis operator `B_α` indexed by `α : ι → ZMod q × ZMod q`. -/
noncomputable def weylBasisOp {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q) (α : ι → ZMod q × ZMod q) :
    QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι :=
  matOp fun x y ↦ ∏ i : ι, singleWeyl e (α i) (x i) (y i)

/-- At `α = 0`, `weylBasisOp e 0` is the identity operator `LinearMap.id`. -/
@[simp]
theorem weylBasisOp_zero {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (e : Q ≃ ZMod q) :
    weylBasisOp e (0 : ι → ZMod q × ZMod q) = LinearMap.id := by
  classical
  refine opMat_ext fun x y ↦ ?_
  rw [weylBasisOp, opMat_matOp, opMat_def, LinearMap.id_apply, inner_quditKet_left,
    quditKet_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ∃ i₀ : ι, x i₀ ≠ y i₀ := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    simp only [eq_false hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Support finset `{i : ι | α i ≠ 0}` of a Weyl multi-index `α`. -/
def weylSupp {ι : Type*} [Fintype ι] {q : ℕ} (α : ι → ZMod q × ZMod q) : Finset ι :=
  Finset.univ.filter fun i ↦ α i ≠ 0

/-- Extension by zero `(S → ZMod q × ZMod q) → (ι → ZMod q × ZMod q)` outside `S`. -/
def extWeylIndex {ι : Type*} [DecidableEq ι] {q : ℕ} (S : Finset ι)
    (β : S → ZMod q × ZMod q) (i : ι) : ZMod q × ZMod q :=
  if hi : i ∈ S then β ⟨i, hi⟩ else 0

/-- `weylBasisOp e α` is supported on any `S : Finset ι` containing `weylSupp α`. -/
theorem isSupportedOn_weylBasisOp {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q) (α : ι → ZMod q × ZMod q)
    {S : Finset ι} (hS : weylSupp α ⊆ S) :
    IsSupportedOn S (weylBasisOp e α) := by
  refine ⟨fun u v ↦ ∏ i : S, singleWeyl e (α i.1) (u i) (v i), fun x y ↦ ?_⟩
  rw [weylBasisOp, opMat_matOp]
  by_cases hout : ∀ i ∉ S, x i = y i
  · simp only [eq_true hout, ↓reduceIte]
    have hcoe : (∏ i : S, singleWeyl e (α i.1) (x i.1) (y i.1)) =
        ∏ i ∈ S, singleWeyl e (α i) (x i) (y i) :=
      Finset.prod_coe_sort S fun i ↦ singleWeyl e (α i) (x i) (y i)
    rw [hcoe]
    symm
    refine Finset.prod_subset S.subset_univ fun i _ hiS ↦ ?_
    have hα0 : α i = 0 := by
      by_contra hnz
      exact hiS (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
    simp [hα0, hout i hiS]
  · simp only [eq_false hout, ↓reduceIte]
    push Not at hout
    obtain ⟨i₀, hi₀S, hne⟩ := hout
    have hα0 : α i₀ = 0 := by
      by_contra hnz
      exact hi₀S (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hα0, hne])

/-- Factorization of `opMat (weylBasisOp e (extWeylIndex S β))` across `splitComplEquiv S`. -/
theorem opMat_weylBasisOp_extWeylIndex {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q) (S : Finset ι)
    (β : S → ZMod q × ZMod q) (u u' : S → Q) (w w' : (↥Sᶜ) → Q) :
    opMat (weylBasisOp e (extWeylIndex S β))
        (splitComplEquiv S (u, w)) (splitComplEquiv S (u', w')) =
      if w = w' then ∏ i : S, singleWeyl e (β i) (u i) (u' i) else 0 := by
  rw [weylBasisOp, opMat_matOp]
  have huniv : (Finset.univ : Finset ι) = S ∪ Sᶜ := (Finset.union_compl S).symm
  rw [huniv, Finset.prod_union disjoint_compl_right]
  have h1 : (∏ i ∈ S,
        singleWeyl e (extWeylIndex S β i) (splitComplEquiv S (u, w) i)
          (splitComplEquiv S (u', w') i)) =
      ∏ i : S, singleWeyl e (β i) (u i) (u' i) := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [extWeylIndex, hi]
  have h2 : (∏ i ∈ Sᶜ,
        singleWeyl e (extWeylIndex S β i) (splitComplEquiv S (u, w) i)
          (splitComplEquiv S (u', w') i)) =
      if w = w' then 1 else 0 := by
    by_cases hww : w = w'
    · subst hww
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      simp [extWeylIndex, hi']
    · simp only [hww, ↓reduceIte]
      have hne : ∃ j : ↥Sᶜ, w j ≠ w' j := by
        by_contra hall; push Not at hall; exact hww (funext hall)
      obtain ⟨⟨i₀, hi₀⟩, hj_ne⟩ := hne
      have hi₀' : i₀ ∉ S := Finset.mem_compl.mp hi₀
      exact Finset.prod_eq_zero hi₀ (by simp [extWeylIndex, hi₀', hj_ne])
  rw [h1, h2]
  split_ifs <;> simp

/-- Partial trace of a matrix kernel `P : (ι → Q) → (ι → Q) → ℂ` onto `S : Finset ι`. -/
def partialTrace {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    (P : (ι → Q) → (ι → Q) → ℂ) (S : Finset ι) (u u' : S → Q) : ℂ :=
  ∑ w : (↥Sᶜ) → Q, P (splitComplEquiv S (u, w)) (splitComplEquiv S (u', w))

/-- Hilbert–Schmidt purity `Tr(ρ_S²)` of `partialTrace P S`. -/
noncomputable def subsetPurity {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    (P : (ι → Q) → (ι → Q) → ℂ) (S : Finset ι) : ℝ :=
  ∑ u : S → Q, ∑ u' : S → Q, ‖partialTrace P S u u'‖ ^ 2

/-- Bijection between `S → ZMod q × ZMod q` and `{α : ι → ZMod q × ZMod q | weylSupp α ⊆ S}`. -/
theorem sum_extWeylIndex_eq_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    {M : Type*} [AddCommMonoid M] (S : Finset ι) (F : (ι → ZMod q × ZMod q) → M) :
    (∑ β : S → ZMod q × ZMod q, F (extWeylIndex S β)) =
      ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S), F α := by
  refine Finset.sum_bij (fun β _ ↦ extWeylIndex S β) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro β _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    have hnz : extWeylIndex S β i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hiS
    exact hnz (by simp [extWeylIndex, hiS])
  · intro β₁ _ β₂ _ heq
    funext ⟨i, hi⟩
    have h := congrFun heq i
    simpa [extWeylIndex, hi] using h
  · intro α hα
    have hsub := (Finset.mem_filter.mp hα).2
    refine ⟨fun i ↦ α i.1, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [extWeylIndex, hi]
    · have h0 : α i = 0 := by
        by_contra hnz
        exact hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
      simp [extWeylIndex, hi, h0]

/-- First subset Parseval identity: for `P x y = ∑ r, b_r(x) star(b_r(y))`,
`q^|S| * subsetPurity P S = ∑_{weylSupp α ⊆ S} ‖∑ r, ⟪b r, B_α (b r)⟫_ℂ‖^2`. -/
theorem first_subset_parseval {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (S : Finset ι) :
    (q : ℝ) ^ S.card *
        subsetPurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)) S =
      ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S),
        ‖∑ r : Fin K, ⟪b r, weylBasisOp e α (b r)⟫_ℂ‖ ^ 2 := by
  classical
  let P : (ι → Q) → (ι → Q) → ℂ := fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)
  rw [← sum_extWeylIndex_eq_filter S]
  have htr : ∀ β : S → ZMod q × ZMod q,
      (∑ r : Fin K, ⟪b r, weylBasisOp e (extWeylIndex S β) (b r)⟫_ℂ) =
        ∑ u : S → Q, ∑ u' : S → Q,
          partialTrace P S u' u * ∏ i : S, singleWeyl e (β i) (u i) (u' i) := by
    intro β
    simp_rw [inner_op_eq_sum_opMat]
    rw [Finset.sum_comm]
    have hswap_r : ∀ x : ι → Q,
        (∑ r : Fin K, ∑ y : ι → Q,
          star ((b r).ofLp x) * (b r).ofLp y * opMat (weylBasisOp e (extWeylIndex S β)) x y) =
        ∑ y : ι → Q, ∑ r : Fin K,
          star ((b r).ofLp x) * (b r).ofLp y * opMat (weylBasisOp e (extWeylIndex S β)) x y :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap_r]
    have hP_entry : ∀ x y : ι → Q,
        (∑ r : Fin K, star ((b r).ofLp x) * (b r).ofLp y *
          opMat (weylBasisOp e (extWeylIndex S β)) x y) =
          P y x * opMat (weylBasisOp e (extWeylIndex S β)) x y := by
      intro x y
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hP_entry]
    rw [← Equiv.sum_comp (splitComplEquiv S)]
    simp_rw [← Equiv.sum_comp (splitComplEquiv S), Fintype.sum_prod_type,
      opMat_weylBasisOp_extWeylIndex]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hdiag : ∀ w : (↥Sᶜ) → Q,
        (∑ w' : (↥Sᶜ) → Q,
          P (splitComplEquiv S (u', w')) (splitComplEquiv S (u, w)) *
            if w = w' then ∏ i : S, singleWeyl e (β i) (u i) (u' i) else 0) =
        P (splitComplEquiv S (u', w)) (splitComplEquiv S (u, w)) *
          ∏ i : S, singleWeyl e (β i) (u i) (u' i) := fun w ↦ by
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
      · simp
      · intro w' _ hne; simp [hne.symm]
    simp_rw [hdiag]
    exact (Finset.sum_mul _ _ _).symm
  simp_rw [htr]
  rw [tensorWeyl_parseval_real e S (fun u u' ↦ partialTrace P S u' u)]
  exact (congrArg ((q : ℝ) ^ S.card * ·) Finset.sum_comm).symm

/-- Helper rewriting a product of `S`-sums of `P` into a sum over `Fin K × Fin K` and
`(S → Q) × (S → Q)`. -/
theorem prod_sum_proj_eq {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {K : ℕ}
    (b : Fin K → QuditSpace Q ι) (S : Finset ι) (w₁ w₂ : (↥Sᶜ) → Q) :
    (∑ u : S → Q,
        (∑ r : Fin K,
          (b r).ofLp (splitComplEquiv S (u, w₁)) *
            star ((b r).ofLp (splitComplEquiv S (u, w₂))))) *
      star (∑ u' : S → Q,
        (∑ r : Fin K,
          (b r).ofLp (splitComplEquiv S (u', w₁)) *
            star ((b r).ofLp (splitComplEquiv S (u', w₂))))) =
    ∑ rr : Fin K × Fin K, ∑ uu : (S → Q) × (S → Q),
      (star ((b rr.1).ofLp (splitComplEquiv S (uu.1, w₂))) *
        (b rr.2).ofLp (splitComplEquiv S (uu.2, w₂))) *
      star (star ((b rr.1).ofLp (splitComplEquiv S (uu.1, w₁))) *
        (b rr.2).ofLp (splitComplEquiv S (uu.2, w₁))) := by
  simp only [star_sum, star_mul, star_star]
  rw [Finset.sum_comm (s := Finset.univ (α := S → Q)),
    Finset.sum_comm (s := Finset.univ (α := S → Q)),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring

/-- Second subset Parseval identity:
`q^|S| * subsetPurity P Sᶜ = ∑_{weylSupp α ⊆ S} ∑ r₁, ∑ r₂, ‖⟪b r₁, B_α (b r₂)⟫_ℂ‖^2`. -/
theorem second_subset_parseval {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (S : Finset ι) :
    (q : ℝ) ^ S.card *
        subsetPurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)) Sᶜ =
      ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S),
        ∑ r₁ : Fin K, ∑ r₂ : Fin K, ‖⟪b r₁, weylBasisOp e α (b r₂)⟫_ℂ‖ ^ 2 := by
  classical
  let P : (ι → Q) → (ι → Q) → ℂ := fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)
  rw [← sum_extWeylIndex_eq_filter S]
  let G (r₁ r₂ : Fin K) (u u' : S → Q) : ℂ :=
    ∑ w : (↥Sᶜ) → Q,
      star ((b r₁).ofLp (splitComplEquiv S (u, w))) * (b r₂).ofLp (splitComplEquiv S (u', w))
  have hmel : ∀ (β : S → ZMod q × ZMod q) (r₁ r₂ : Fin K),
      ⟪b r₁, weylBasisOp e (extWeylIndex S β) (b r₂)⟫_ℂ =
        ∑ u : S → Q, ∑ u' : S → Q, G r₁ r₂ u u' * ∏ i : S, singleWeyl e (β i) (u i) (u' i) := by
    intro β r₁ r₂
    rw [inner_op_eq_sum_opMat, ← Equiv.sum_comp (splitComplEquiv S)]
    simp_rw [← Equiv.sum_comp (splitComplEquiv S), Fintype.sum_prod_type,
      opMat_weylBasisOp_extWeylIndex]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hdiag : ∀ w : (↥Sᶜ) → Q,
        (∑ w' : (↥Sᶜ) → Q,
          star ((b r₁).ofLp (splitComplEquiv S (u, w))) *
            (b r₂).ofLp (splitComplEquiv S (u', w')) *
            if w = w' then ∏ i : S, singleWeyl e (β i) (u i) (u' i) else 0) =
        star ((b r₁).ofLp (splitComplEquiv S (u, w))) *
          (b r₂).ofLp (splitComplEquiv S (u', w)) *
          ∏ i : S, singleWeyl e (β i) (u i) (u' i) := fun w ↦ by
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
      · simp
      · intro w' _ hne; simp [hne.symm]
    simp_rw [hdiag]
    exact (Finset.sum_mul _ _ _).symm
  simp_rw [hmel]
  rw [Finset.sum_comm]
  have hswap_β : ∀ r₁ : Fin K,
      (∑ β : S → ZMod q × ZMod q, ∑ r₂ : Fin K,
        ‖∑ u : S → Q, ∑ u' : S → Q, G r₁ r₂ u u' * ∏ i : S, singleWeyl e (β i) (u i) (u' i)‖ ^ 2) =
      ∑ r₂ : Fin K, ∑ β : S → ZMod q × ZMod q,
        ‖∑ u : S → Q, ∑ u' : S → Q, G r₁ r₂ u u' * ∏ i : S, singleWeyl e (β i) (u i) (u' i)‖ ^ 2 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap_β, tensorWeyl_parseval_real e S, ← Finset.mul_sum]
  congr 1
  refine Complex.ofReal_inj.mp ?_
  rw [subsetPurity]
  push_cast
  simp_rw [← Complex.mul_conj', ← RCLike.star_def]
  have hpt : ∀ w₁ w₂ : (↥Sᶜ) → Q,
      partialTrace P Sᶜ w₁ w₂ =
        ∑ u : S → Q, P (splitComplEquiv S (u, w₁)) (splitComplEquiv S (u, w₂)) := by
    intro w₁ w₂
    dsimp only [partialTrace]
    let eCC : ((↥Sᶜᶜ) → Q) ≃ (S → Q) :=
      Equiv.piCongrLeft' (fun _ ↦ Q)
        { toFun := fun i ↦ ⟨i.1, Classical.not_not.mp (by simpa [Finset.mem_compl] using i.2)⟩
          invFun := fun i ↦ ⟨i.1, Finset.mem_compl.mpr fun h ↦ Finset.mem_compl.mp h i.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp eCC.symm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heq1 : splitComplEquiv Sᶜ (w₁, eCC.symm u) = splitComplEquiv S (u, w₁) := by
      ext i
      by_cases hi : i ∈ S
      · have hic : i ∉ Sᶜ := by simp [hi]
        simp [hi, hic, eCC]
      · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [hi, hic]
    have heq2 : splitComplEquiv Sᶜ (w₂, eCC.symm u) = splitComplEquiv S (u, w₂) := by
      ext i
      by_cases hi : i ∈ S
      · have hic : i ∉ Sᶜ := by simp [hi]
        simp [hi, hic, eCC]
      · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        simp [hi, hic]
    rw [heq1, heq2]
  change (∑ w₁ : (↥Sᶜ) → Q, ∑ w₂ : (↥Sᶜ) → Q,
      partialTrace P Sᶜ w₁ w₂ * star (partialTrace P Sᶜ w₁ w₂)) = _
  simp_rw [hpt]
  dsimp only [P]
  simp_rw [prod_sum_proj_eq b S]
  let T_fn : (Fin K × Fin K) → ((S → Q) × (S → Q)) → (((↥Sᶜ) → Q) × ((↥Sᶜ) → Q)) → ℂ :=
    fun rr uu ww ↦
      (star ((b rr.1).ofLp (splitComplEquiv S (uu.1, ww.2))) *
        (b rr.2).ofLp (splitComplEquiv S (uu.2, ww.2))) *
      star (star ((b rr.1).ofLp (splitComplEquiv S (uu.1, ww.1))) *
        (b rr.2).ofLp (splitComplEquiv S (uu.2, ww.1)))
  change (∑ w₁ : (↥Sᶜ) → Q, ∑ w₂ : (↥Sᶜ) → Q,
      ∑ rr : Fin K × Fin K, ∑ uu : (S → Q) × (S → Q), T_fn rr uu (w₁, w₂)) = _
  rw [← Fintype.sum_prod_type
    (fun ww : ((↥Sᶜ) → Q) × ((↥Sᶜ) → Q) ↦ ∑ rr, ∑ uu, T_fn rr uu ww)]
  rw [Finset.sum_comm]
  have hswap_ww : ∀ rr : Fin K × Fin K,
      (∑ ww, ∑ uu, T_fn rr uu ww) = ∑ uu, ∑ ww, T_fn rr uu ww := fun _ ↦ Finset.sum_comm
  simp_rw [hswap_ww]
  rw [Fintype.sum_prod_type (fun rr : Fin K × Fin K ↦ ∑ uu, ∑ ww, T_fn rr uu ww)]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [Fintype.sum_prod_type (fun uu : (S → Q) × (S → Q) ↦ ∑ ww, T_fn (r₁, r₂) uu ww)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
  dsimp only [G, T_fn]
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm,
    ← Fintype.sum_prod_type (fun ww : ((↥Sᶜ) → Q) × ((↥Sᶜ) → Q) ↦
      (star ((b r₁).ofLp (splitComplEquiv S (u, ww.2))) *
        (b r₂).ofLp (splitComplEquiv S (u', ww.2))) *
      star (star ((b r₁).ofLp (splitComplEquiv S (u, ww.1))) *
        (b r₂).ofLp (splitComplEquiv S (u', ww.1))))]

/-- Sum of `subsetPurity P S` over all subsets `S` of cardinality `s`. -/
noncomputable def sizePurity {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    (P : (ι → Q) → (ι → Q) → ℂ) (s : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.powersetCard s, subsetPurity P S

/-- Complement involution on `powersetCard`: summing `subsetPurity P Sᶜ` over `|S| = s ≤ n` gives
`sizePurity P (n - s)`. -/
theorem sum_powersetCard_subsetPurity_compl {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] (P : (ι → Q) → (ι → Q) → ℂ) {s : ℕ} (hs : s ≤ Fintype.card ι) :
    (∑ S ∈ Finset.univ.powersetCard s, subsetPurity P Sᶜ) =
      sizePurity P (Fintype.card ι - s) := by
  rw [sizePurity]
  refine Finset.sum_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hS.2]
  · intro S₁ _ S₂ _ h; exact compl_inj_iff.mp h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨Tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl T⟩
    rw [Finset.card_compl, hT.2]
    omega

/-- Double-counting identity summing a function `F α` over `S ∈ powersetCard s` and
`weylSupp α ⊆ S` into weight-stratified binomial sums. -/
theorem sum_powersetCard_filter_weylSupp {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    [NeZero q]
    (s : ℕ) (F : (ι → ZMod q × ZMod q) → ℝ) :
    (∑ S ∈ Finset.univ.powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S), F α) =
      ∑ j ∈ range (s + 1),
        ((Fintype.card ι - j).choose (s - j) : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α ↦ (weylSupp α).card = j), F α := by
  have hswap : (∑ S ∈ Finset.univ.powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S), F α) =
      ∑ α : ι → ZMod q × ZMod q,
        (#((Finset.univ.powersetCard s).filter fun S ↦ weylSupp α ⊆ S) : ℝ) * F α := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hvanish : ∀ α : ι → ZMod q × ZMod q,
      ¬ (weylSupp α).card ≤ s →
        (#((Finset.univ.powersetCard s).filter fun S ↦ weylSupp α ⊆ S) : ℝ) * F α = 0 := by
    intro α hgt
    have hemp : ((Finset.univ.powersetCard s).filter fun S ↦ weylSupp α ⊆ S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact hgt ((Finset.card_le_card hS.2).trans hS.1.2.le)
    simp [hemp]
  have hfilt_le : (∑ α : ι → ZMod q × ZMod q,
        (#((Finset.univ.powersetCard s).filter fun S ↦ weylSupp α ⊆ S) : ℝ) * F α) =
      ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod q × ZMod q ↦ (weylSupp α).card ≤ s),
        (#((Finset.univ.powersetCard s).filter fun S ↦ weylSupp α ⊆ S) : ℝ) * F α :=
    (Finset.sum_filter_of_ne fun α _ hnz ↦ by_contra fun hgt ↦ hnz (hvanish α hgt)).symm
  rw [hfilt_le]
  have hpart : (Finset.univ.filter fun α : ι → ZMod q × ZMod q ↦ (weylSupp α).card ≤ s) =
      (range (s + 1)).biUnion
        (fun j ↦ Finset.univ.filter fun α : ι → ZMod q × ZMod q ↦ (weylSupp α).card = j) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩, fun ⟨_, hj, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hcard_eq : (weylSupp α).card = j := (Finset.mem_filter.mp hα).2
    rw [card_powersetCard_filter_subset (weylSupp α) (by omega), hcard_eq]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
    exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2

/-- Unnormalized Shor–Laflamme weight enumerator `rawA e b j = K^2 A_j`. -/
noncomputable def rawWeightA {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (j : ℕ) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α ↦ (weylSupp α).card = j),
    ‖∑ r : Fin K, ⟪b r, weylBasisOp e α (b r)⟫_ℂ‖ ^ 2

/-- Unnormalized Shor–Laflamme dual weight enumerator `rawB e b j = K B_j`. -/
noncomputable def rawWeightB {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (j : ℕ) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α ↦ (weylSupp α).card = j),
    ∑ r₁ : Fin K, ∑ r₂ : Fin K, ‖⟪b r₁, weylBasisOp e α (b r₂)⟫_ℂ‖ ^ 2

/-- Nonnegativity of `rawWeightA`. -/
theorem rawWeightA_nonneg {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (j : ℕ) : 0 ≤ rawWeightA e b j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- At weight `0`, `rawWeightA e b 0 = K^2` for any orthonormal family `b : Fin K → QuditSpace Q ι`.
-/
theorem rawWeightA_zero {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) {b : Fin K → QuditSpace Q ι}
    (hb_orth : Orthonormal ℂ b) :
    rawWeightA e b 0 = (K : ℝ) ^ 2 := by
  rw [rawWeightA]
  have hfilt : (Finset.univ.filter fun α : ι → ZMod q × ZMod q ↦ (weylSupp α).card = 0) =
      {0} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
      Finset.mem_singleton, weylSupp, Finset.filter_eq_empty_iff, not_ne_iff]
    exact ⟨fun h ↦ funext fun _ ↦ h trivial, fun h _ _ ↦ by rw [h]; rfl⟩
  rw [hfilt, Finset.sum_singleton, weylBasisOp_zero]
  have h1 : ∀ r : Fin K, ⟪b r, (LinearMap.id : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (b r)⟫_ℂ = 1 :=
    fun r ↦ by simpa using orthonormal_iff_ite.mp hb_orth r r
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]

/-- Under `DetectsQuantumErrors C t`, `rawWeightA e b j = K * rawWeightB e b j` for all `j ≤ t`. -/
theorem rawWeightA_eq_mul_rawWeightB_of_detects {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype ι] [DecidableEq ι] {q K t : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    {C : Submodule ℂ (QuditSpace Q ι)} (hdet : DetectsQuantumErrors C t)
    {b : Fin K → QuditSpace Q ι} (hb_mem : ∀ r, b r ∈ C) (hb_orth : Orthonormal ℂ b)
    {j : ℕ} (hj : j ≤ t) :
    rawWeightA e b j = (K : ℝ) * rawWeightB e b j := by
  rw [rawWeightA, rawWeightB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hcard : (weylSupp α).card ≤ t := by rw [(Finset.mem_filter.mp hα).2]; exact hj
  obtain ⟨c, hc⟩ := hdet (weylSupp α) hcard (weylBasisOp e α)
    (isSupportedOn_weylBasisOp e α Subset.rfl)
  have hij : ∀ r₁ r₂ : Fin K, ⟪b r₁, weylBasisOp e α (b r₂)⟫_ℂ = if r₁ = r₂ then c else 0 := by
    intro r₁ r₂
    rw [hc (b r₁) (hb_mem r₁) (b r₂) (hb_mem r₂), orthonormal_iff_ite.mp hb_orth r₁ r₂]
    split_ifs <;> simp
  simp_rw [hij]
  simp only [ ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, mul_pow]
  have hrhs : (∑ r₁ : Fin K, ∑ r₂ : Fin K, ‖if r₁ = r₂ then c else (0 : ℂ)‖ ^ 2) =
      (K : ℝ) * ‖c‖ ^ 2 := by
    have hrow : ∀ r₁ : Fin K,
        (∑ r₂ : Fin K, ‖if r₁ = r₂ then c else (0 : ℂ)‖ ^ 2) = ‖c‖ ^ 2 := fun r₁ ↦ by
      rw [Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ _)]
      · simp
      · intro r₂ _ hne; simp [hne.symm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrhs]
  ring

/-- Size-`s` Parseval identity for `rawWeightA`:
`q^s * sizePurity P s = ∑ j ≤ s, C(n - j, s - j) * rawWeightA e b j`. -/
theorem sizePurity_mul_eq_sum_rawWeightA {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q) (b : Fin K → QuditSpace Q ι)
    (s : ℕ) :
    (q : ℝ) ^ s *
        sizePurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)) s =
      ∑ j ∈ range (s + 1),
        ((Fintype.card ι - j).choose (s - j) : ℝ) * rawWeightA e b j := by
  rw [sizePurity, Finset.mul_sum]
  have hterm : ∀ S ∈ Finset.univ.powersetCard s,
      (q : ℝ) ^ s * subsetPurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)) S =
        ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S),
          ‖∑ r : Fin K, ⟪b r, weylBasisOp e α (b r)⟫_ℂ‖ ^ 2 := by
    intro S hS
    rw [← (Finset.mem_powersetCard.mp hS).2]
    exact first_subset_parseval e b S
  rw [Finset.sum_congr rfl hterm, sum_powersetCard_filter_weylSupp]
  rfl

/-- Complementary size-`(n - s)` Parseval identity for `rawWeightB`:
`q^s * sizePurity P (n - s) = ∑ j ≤ s, C(n - j, s - j) * rawWeightB e b j`. -/
theorem sizePurity_compl_mul_eq_sum_rawWeightB {Q ι : Type*} [Fintype Q]
    [Fintype ι] [DecidableEq ι] {q K : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    (b : Fin K → QuditSpace Q ι) {s : ℕ} (hs : s ≤ Fintype.card ι) :
    (q : ℝ) ^ s *
        sizePurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y))
          (Fintype.card ι - s) =
      ∑ j ∈ range (s + 1),
        ((Fintype.card ι - j).choose (s - j) : ℝ) * rawWeightB e b j := by
  rw [← sum_powersetCard_subsetPurity_compl _ hs, Finset.mul_sum]
  have hterm : ∀ S ∈ Finset.univ.powersetCard s,
      (q : ℝ) ^ s *
        subsetPurity (fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)) Sᶜ =
        ∑ α ∈ Finset.univ.filter (fun α ↦ weylSupp α ⊆ S),
          ∑ r₁ : Fin K, ∑ r₂ : Fin K, ‖⟪b r₁, weylBasisOp e α (b r₂)⟫_ℂ‖ ^ 2 := by
    intro S hS
    rw [← (Finset.mem_powersetCard.mp hS).2]
    exact second_subset_parseval e b S
  rw [Finset.sum_congr rfl hterm, sum_powersetCard_filter_weylSupp]
  rfl

/-- Construction of an orthonormal `Fin K`-indexed basis in `QuditSpace Q ι` from `C` of dimension
`K`. -/
theorem exists_orthonormal_basis_of_finrank_eq {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] (C : Submodule ℂ (QuditSpace Q ι)) {K : ℕ}
    (hdim : Module.finrank ℂ C = K) :
    ∃ b : Fin K → QuditSpace Q ι, (∀ r, b r ∈ C) ∧ Orthonormal ℂ b := by
  let ob := (stdOrthonormalBasis ℂ C).reindex (finCongr hdim)
  refine ⟨fun r ↦ (ob r : QuditSpace Q ι), fun r ↦ (ob r).2, ?_⟩
  rw [orthonormal_iff_ite]
  intro r₁ r₂
  simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp ob.orthonormal r₁ r₂

/-- **Hilbert-space Quantum Singleton Bound (main regime `2 * (d - 1) ≤ n`)**: every `((n, K, d))_q`
quantum code `C ≤ QuditSpace Q ι` with `q = Fintype.card Q ≥ 2` and `2 * (d - 1) ≤ Fintype.card ι`
satisfies `K ≤ q ^ (n - 2 * (d - 1))`. -/
theorem quantum_singleton_bound_le {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] (hq : 2 ≤ Fintype.card Q) {C : Submodule ℂ (QuditSpace Q ι)} {K d : ℕ}
    (hC : IsQuantumCode C K d) (hdn : 2 * (d - 1) ≤ Fintype.card ι) :
    K ≤ Fintype.card Q ^ (Fintype.card ι - 2 * (d - 1)) := by
  rcases hC with ⟨hK1, hd1, hdim, hdet, -, -⟩
  set q := Fintype.card Q
  set n := Fintype.card ι
  set t := d - 1
  have hq_nz : NeZero q := ⟨by omega⟩
  let e : Q ≃ ZMod q := Fintype.equivOfCardEq (by simp [q, ZMod.card])
  obtain ⟨b, hb_mem, hb_orth⟩ := exists_orthonormal_basis_of_finrank_eq C hdim
  let P : (ι → Q) → (ι → Q) → ℂ := fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)
  have hid1 := sizePurity_mul_eq_sum_rawWeightA e b (n - t)
  have hid2 := sizePurity_compl_mul_eq_sum_rawWeightB e b (by omega : t ≤ n)
  have hpow_split : (q : ℝ) ^ (n - t) = (q : ℝ) ^ (n - 2 * t) * (q : ℝ) ^ t := by
    rw [← pow_add]; congr 1; omega
  have heq_bridge : (K : ℝ) * ∑ j ∈ range (n - t + 1),
        ((n - j).choose (n - t - j) : ℝ) * rawWeightA e b j =
      (q : ℝ) ^ (n - 2 * t) * ∑ j ∈ range (t + 1),
        ((n - j).choose (t - j) : ℝ) * rawWeightA e b j := by
    calc (K : ℝ) * ∑ j ∈ range (n - t + 1),
          ((n - j).choose (n - t - j) : ℝ) * rawWeightA e b j
        = (K : ℝ) * ((q : ℝ) ^ (n - t) * sizePurity P (n - t)) := by rw [hid1]
      _ = (q : ℝ) ^ (n - 2 * t) * ((K : ℝ) * ((q : ℝ) ^ t * sizePurity P (n - t))) := by
          rw [hpow_split]; ring
      _ = (q : ℝ) ^ (n - 2 * t) * ((K : ℝ) * ∑ j ∈ range (t + 1),
          ((n - j).choose (t - j) : ℝ) * rawWeightB e b j) := by rw [hid2]
      _ = (q : ℝ) ^ (n - 2 * t) * ∑ j ∈ range (t + 1),
          ((n - j).choose (t - j) : ℝ) * rawWeightA e b j := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [rawWeightA_eq_mul_rawWeightB_of_detects e hdet hb_mem hb_orth (by omega)]
          ring
  set S_sum : ℝ := ∑ j ∈ range (t + 1), ((n - j).choose (t - j) : ℝ) * rawWeightA e b j
  have hdom : S_sum ≤ ∑ j ∈ range (n - t + 1),
      ((n - j).choose (n - t - j) : ℝ) * rawWeightA e b j := by
    have hsub : range (t + 1) ⊆ range (n - t + 1) :=
      Finset.range_mono (by omega)
    refine le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (rawWeightA_nonneg e b j))
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsymm : (n - j).choose (n - t - j) = (n - j).choose t := by
      have heq : n - t - j = (n - j) - t := by omega
      rw [heq, Nat.choose_symm (by omega : t ≤ n - j)]
    rw [hsymm]
    refine mul_le_mul_of_nonneg_right ?_ (rawWeightA_nonneg e b j)
    exact_mod_cast choose_le_choose_of_add_le (by omega) (by omega)
  have hS_pos : 0 < S_sum := by
    have h0_mem : 0 ∈ range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    have h0_le : ((n - 0).choose (t - 0) : ℝ) * rawWeightA e b 0 ≤ S_sum :=
      Finset.single_le_sum (f := fun j ↦ ((n - j).choose (t - j) : ℝ) * rawWeightA e b j)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (rawWeightA_nonneg e b j)) h0_mem
    rw [Nat.sub_zero, Nat.sub_zero, rawWeightA_zero e hb_orth] at h0_le
    have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ n)
    have hK_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le (mul_pos hch_pos hK_pos) h0_le
  have hmul_le : (K : ℝ) * S_sum ≤ (q : ℝ) ^ (n - 2 * t) * S_sum := by
    calc (K : ℝ) * S_sum
        ≤ (K : ℝ) * ∑ j ∈ range (n - t + 1),
            ((n - j).choose (n - t - j) : ℝ) * rawWeightA e b j :=
          mul_le_mul_of_nonneg_left hdom (Nat.cast_nonneg K)
      _ = (q : ℝ) ^ (n - 2 * t) * S_sum := heq_bridge
  have hreal_le : (K : ℝ) ≤ (q : ℝ) ^ (n - 2 * t) := le_of_mul_le_mul_right hmul_le hS_pos
  exact_mod_cast hreal_le

/-- **Hilbert-space Quantum Singleton Bound (high-distance regime `n < 2 * (d - 1)`)**: every
`((n, K, d))_q` quantum code with `q ≥ 2` and `Fintype.card ι < 2 * (d - 1)` is one-dimensional
(`K = 1`). -/
theorem quantum_singleton_bound_eq_one_of_lt {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card Q) {C : Submodule ℂ (QuditSpace Q ι)}
    {K d : ℕ} (hC : IsQuantumCode C K d) (hlt : Fintype.card ι < 2 * (d - 1)) :
    K = 1 := by
  rcases hC with ⟨hK1, hd1, hdim, hdet, hdn, hpure⟩
  set n := Fintype.card ι
  rcases Nat.even_or_odd' n with ⟨m, hn_even | hn_odd⟩
  · have hm_le : m ≤ d - 1 := by omega
    have hC' : IsQuantumCode C K (m + 1) :=
      ⟨hK1, Nat.succ_pos m, hdim, by simpa using hdet.mono hm_le, by omega,
        fun hK ↦ by simpa using (hpure hK).mono hm_le⟩
    have hle := quantum_singleton_bound_le hq hC' (by omega)
    have hsub0 : n - 2 * (m + 1 - 1) = 0 := by omega
    rw [hsub0, pow_zero] at hle
    omega
  · set q := Fintype.card Q
    have hq_nz : NeZero q := ⟨by omega⟩
    have hm1_le : m + 1 ≤ d - 1 := by omega
    let e : Q ≃ ZMod q := Fintype.equivOfCardEq (by simp [q, ZMod.card])
    obtain ⟨b, hb_mem, hb_orth⟩ := exists_orthonormal_basis_of_finrank_eq C hdim
    let P : (ι → Q) → (ι → Q) → ℂ := fun x y ↦ ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp y)
    have hA_m := sizePurity_mul_eq_sum_rawWeightA e b m
    have hA_m1 := sizePurity_mul_eq_sum_rawWeightA e b (m + 1)
    have hB_m := sizePurity_compl_mul_eq_sum_rawWeightB e b (by omega : m ≤ n)
    have hB_m1 := sizePurity_compl_mul_eq_sum_rawWeightB e b (by omega : m + 1 ≤ n)
    have hsub_m : n - m = m + 1 := by omega
    have hsub_m1 : n - (m + 1) = m := by omega
    rw [hsub_m] at hB_m
    rw [hsub_m1] at hB_m1
    let X : ℝ := ∑ j ∈ range (m + 1), ((n - j).choose (m - j) : ℝ) * rawWeightA e b j
    let Y : ℝ := ∑ j ∈ range (m + 2), ((n - j).choose (m + 1 - j) : ℝ) * rawWeightA e b j
    have hX_eq : ∑ j ∈ range (m + 1),
        ((n - j).choose (m - j) : ℝ) * ((K : ℝ) * rawWeightB e b j) = X := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← rawWeightA_eq_mul_rawWeightB_of_detects e hdet hb_mem hb_orth (by omega)]
    have hY_eq : ∑ j ∈ range (m + 2),
        ((n - j).choose (m + 1 - j) : ℝ) * ((K : ℝ) * rawWeightB e b j) = Y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← rawWeightA_eq_mul_rawWeightB_of_detects e hdet hb_mem hb_orth (by omega)]
    -- Note C(2m + 1 - j, m - j) = C(2m + 1 - j, m + 1), so X and Y match both equations!
    have hrel1 : (K : ℝ) * Y = (q : ℝ) * X := by
      calc (K : ℝ) * Y
          = (K : ℝ) * ((q : ℝ) ^ (m + 1) * sizePurity P (m + 1)) := by rw [hA_m1]
        _ = (q : ℝ) * ((K : ℝ) * ((q : ℝ) ^ m * sizePurity P (m + 1))) := by
            rw [pow_succ']; ring
        _ = (q : ℝ) * ((K : ℝ) * ∑ j ∈ range (m + 1),
            ((n - j).choose (m - j) : ℝ) * rawWeightB e b j) := by rw [hB_m]
        _ = (q : ℝ) * X := by
            rw [← hX_eq, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrel2 : (q : ℝ) * ((K : ℝ) * X) = Y := by
      calc (q : ℝ) * ((K : ℝ) * X)
          = (K : ℝ) * ((q : ℝ) * ((q : ℝ) ^ m * sizePurity P m)) := by
              dsimp only [X]; rw [← hA_m]; ring
        _ = (K : ℝ) * ((q : ℝ) ^ (m + 1) * sizePurity P m) := by
              rw [← mul_assoc (q : ℝ), ← pow_succ']
        _ = (K : ℝ) * ∑ j ∈ range (m + 2),
            ((n - j).choose (m + 1 - j) : ℝ) * rawWeightB e b j := by rw [hB_m1]
        _ = Y := by
            rw [← hY_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hX_pos : 0 < X := by
      have h0 : ((n - 0).choose (m - 0) : ℝ) * rawWeightA e b 0 ≤ X :=
        Finset.single_le_sum (f := fun j ↦ ((n - j).choose (m - j) : ℝ) * rawWeightA e b j)
          (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (rawWeightA_nonneg e b j))
          (Finset.mem_range.mpr (Nat.succ_pos m))
      rw [Nat.sub_zero, Nat.sub_zero, rawWeightA_zero e hb_orth] at h0
      have hch : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hK_sq : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      exact lt_of_lt_of_le (mul_pos hch hK_sq) h0
    have hqX_pos : 0 < (q : ℝ) * X := mul_pos (by positivity) hX_pos
    have hK_sq_eq : (K : ℝ) ^ 2 * ((q : ℝ) * X) = 1 * ((q : ℝ) * X) := by
      calc (K : ℝ) ^ 2 * ((q : ℝ) * X) = (K : ℝ) * ((q : ℝ) * ((K : ℝ) * X)) := by ring
        _ = (K : ℝ) * Y := by rw [hrel2]
        _ = 1 * ((q : ℝ) * X) := by rw [hrel1, one_mul]
    have hK_sq1 : K ^ 2 = 1 := by
      exact_mod_cast mul_right_cancel₀ hqX_pos.ne' hK_sq_eq
    nlinarith

private lemma sum_diag_opMat_weylBasisOp_eq_zero {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (e : Q ≃ ZMod q)
    {α : ι → ZMod q × ZMod q} (hα : α ≠ 0) :
    (∑ x : ι → Q, opMat (weylBasisOp e α) x x) = 0 := by
  have hprod : (∑ x : ι → Q, opMat (weylBasisOp e α) x x) =
      ∏ i : ι, ∑ a : Q, singleWeyl e (α i) a a := by
    simp only [weylBasisOp, opMat_matOp]
    exact (Fintype.prod_sum fun i a ↦ singleWeyl e (α i) a a).symm
  rw [hprod]
  have hex : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  by_cases ha : (α i₀).1 = 0
  · have hb : (α i₀).2 ≠ 0 := fun hb ↦ hi₀ (Prod.ext ha hb)
    have hsum : (∑ a : Q, singleWeyl e (α i₀) a a) =
        ∑ y : ZMod q, ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift (α i₀).2) y := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [singleWeyl, ha, AddChar.mulShift_apply, mul_comm]
    rw [hsum]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hb)
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : e a ≠ e a + (α i₀).1 := fun h ↦ ha (by simpa using h.symm)
    simp [singleWeyl, hne]

/-- **Hilbert-space Quantum Singleton Distance Bound**: every `((n, K, d))_q` quantum code with
`q ≥ 2` satisfies `2 * (d - 1) ≤ n` (both for `K ≥ 2` and for pure `K = 1` codes). -/
theorem quantum_singleton_bound_two_mul_le {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] (hq : 2 ≤ Fintype.card Q) {C : Submodule ℂ (QuditSpace Q ι)} {K d : ℕ}
    (hC : IsQuantumCode C K d) :
    2 * (d - 1) ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  have hK : K = 1 := quantum_singleton_bound_eq_one_of_lt hq hC hlt
  subst hK
  rcases hC with ⟨_, hd1, hdim, hdet, hdn, hpure_imp⟩
  have hpure : DetectsQuantumErrorsPure C (d - 1) := hpure_imp rfl
  set q := Fintype.card Q
  set n := Fintype.card ι
  set t := d - 1
  have ht_le : t ≤ n := by omega
  have hq_nz : NeZero q := ⟨by omega⟩
  let e : Q ≃ ZMod q := Fintype.equivOfCardEq (by simp [q, ZMod.card])
  obtain ⟨b, hb_mem, hb_orth⟩ := exists_orthonormal_basis_of_finrank_eq C hdim
  let P : (ι → Q) → (ι → Q) → ℂ := fun x y ↦ ∑ r : Fin 1, (b r).ofLp x * star ((b r).ofLp y)
  have hA_zero : ∀ j : ℕ, 1 ≤ j → j ≤ t → rawWeightA e b j = 0 := by
    intro j hj1 hjt
    rw [rawWeightA]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hcard : (weylSupp α).card = j := (Finset.mem_filter.mp hα).2
    have hα_ne : α ≠ 0 := by
      intro h0
      have hsupp0 : weylSupp α = ∅ := by
        rw [h0, weylSupp, Finset.filter_eq_empty_iff]
        intro _ _; simp
      rw [hsupp0, Finset.card_empty] at hcard
      omega
    have hzero : ∀ r : Fin 1, ⟪b r, weylBasisOp e α (b r)⟫_ℂ = 0 := fun r ↦ by
      rw [hpure (weylSupp α) (by omega) (weylBasisOp e α)
        (isSupportedOn_weylBasisOp e α Subset.rfl) (b r) (hb_mem r) (b r) (hb_mem r),
        sum_diag_opMat_weylBasisOp_eq_zero e hα_ne, mul_zero, zero_mul]
    simp [hzero]
  have hB_zero : ∀ j : ℕ, 1 ≤ j → j ≤ t → rawWeightB e b j = 0 := by
    intro j hj1 hjt
    have hAB := rawWeightA_eq_mul_rawWeightB_of_detects e hdet hb_mem hb_orth hjt
    rw [hA_zero j hj1 hjt, Nat.cast_one, one_mul] at hAB
    exact hAB.symm
  have hB0 : rawWeightB e b 0 = 1 := by
    have hAB := rawWeightA_eq_mul_rawWeightB_of_detects e hdet hb_mem hb_orth (Nat.zero_le t)
    rw [rawWeightA_zero e hb_orth, Nat.cast_one, one_pow, one_mul] at hAB
    exact hAB.symm
  have hpur_t : (q : ℝ) ^ t * sizePurity P (n - t) = (n.choose t : ℝ) := by
    rw [sizePurity_compl_mul_eq_sum_rawWeightB e b ht_le,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos t))]
    · simp [hB0, n]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [hB_zero j (by omega) (by omega), mul_zero]
  have hpur_nt : (q : ℝ) ^ (n - t) * sizePurity P (n - t) = (n.choose t : ℝ) := by
    rw [sizePurity_mul_eq_sum_rawWeightA e b (n - t),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos (n - t)))]
    · rw [Nat.sub_zero, Nat.sub_zero, rawWeightA_zero e hb_orth, Nat.cast_one, one_pow, mul_one,
        Nat.choose_symm ht_le]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [hA_zero j (by omega) (by omega), mul_zero]
  have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht_le
  have hpur_ne : sizePurity P (n - t) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpur_t
    exact hch_pos.ne hpur_t
  have hpow_real : (q : ℝ) ^ t = (q : ℝ) ^ (n - t) :=
    mul_right_cancel₀ hpur_ne (hpur_t.trans hpur_nt.symm)
  have hpow_nat : q ^ t = q ^ (n - t) := by exact_mod_cast hpow_real
  have ht_eq : t = n - t := Nat.pow_right_injective (by omega) hpow_nat
  omega

/-- **`q`-ary Quantum Singleton Bound**: every `[[n, k, d]]_q` quantum code (`q ≥ 2`) with either
`2 * (d - 1) ≤ n` or `1 ≤ k` satisfies `k + 2 * d ≤ n + 2`. -/
theorem quantum_singleton_bound_qary {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] (hq : 2 ≤ Fintype.card Q) {C : Submodule ℂ (QuditSpace Q ι)} {k d : ℕ}
    (hC : IsQuantumCodeQary C k d) (hcond : 2 * (d - 1) ≤ Fintype.card ι ∨ 1 ≤ k) :
    k + 2 * d ≤ Fintype.card ι + 2 := by
  have hd1 : 1 ≤ d := hC.2.1
  by_cases h2d : 2 * (d - 1) ≤ Fintype.card ι
  · have hpow := quantum_singleton_bound_le hq hC h2d
    have hk_le : k ≤ Fintype.card ι - 2 * (d - 1) :=
      (Nat.pow_le_pow_iff_right hq).mp hpow
    omega
  · rcases hcond with h2d' | hk1
    · exact absurd h2d' h2d
    · have h1 := quantum_singleton_bound_eq_one_of_lt hq hC (by omega)
      have hgt : 1 < Fintype.card Q ^ k :=
        lt_of_lt_of_le (by omega : 1 < Fintype.card Q) (Nat.le_self_pow (by omega) _)
      omega

/-- **Unconditional `q`-ary Quantum Singleton Bound**: every `[[n, k, d]]_q` quantum code
(`q ≥ 2`) satisfies `k + 2 * d ≤ n + 2`, with no side condition on `k` or `d`. -/
theorem IsQuantumCodeQary.quantum_singleton_bound {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card Q) {C : Submodule ℂ (QuditSpace Q ι)}
    {k d : ℕ} (hC : IsQuantumCodeQary C k d) :
    k + 2 * d ≤ Fintype.card ι + 2 :=
  quantum_singleton_bound_qary hq hC (Or.inl (quantum_singleton_bound_two_mul_le hq hC))

end QuantumSingletonBound

end QuantumInformation
