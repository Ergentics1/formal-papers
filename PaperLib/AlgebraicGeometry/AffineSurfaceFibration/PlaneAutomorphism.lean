module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneEpimorphism
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.TameCoordinate

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Plane Automorphisms and Jung's Theorem

Over a field `F`, this module develops the basic subgroup and degree/Jacobian machinery for the
automorphism group `Aut_F(F[X_0, X_1])` and proves **Jung's Theorem** in characteristic zero:

- **Jonquières and affine subgroups**: defines `jonquieresSubgroup F`, constructs explicit affine
  automorphisms `mkAffineAut`, characterizes membership in `affineSubgroup (Fin 2) F` by total
  degree `≤ 1`, and characterizes the complements `A \ J` and `J \ A`
  (`coeff_X_zero_ne_zero_of_mem_affine_not_jonquieres`,
  `exists_deg_ge_two_of_mem_jonquieres_not_affine`).
- **Homogeneous leading forms and Jacobian**: proves Euler's identity, dehomogenization
  injectivity, and homogeneous dependence under vanishing Jacobian in characteristic zero
  (`eq_C_mul_pow_of_jacobian_eq_zero`).
- **Jung's Theorem**: over a field `F` of characteristic zero, `Aut_F(F[X_0, X_1])` is generated
  by `affineSubgroup (Fin 2) F` and `jonquieresSubgroup F`
  (`affineSubgroup_sup_jonquieresSubgroup_eq_top`), and hence every automorphism is tame
  (`tameSubgroup_fin_two_eq_top`).

For the amalgamated free product structure (`A *_C J`, ping-pong, exponential degree growth) and
Rentschler's Theorem on locally nilpotent derivations, see the companion module
`PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler`.
-/

@[expose] public section

open scoped Polynomial

namespace MvPolynomial.PlaneAutomorphism

/-! ### 1. Basic degree and bivariate helpers -/

section Helpers

variable {F : Type*} [Field F]

/-- Every `F`-algebra automorphism of `F[X_0, X_1]` preserves scalar polynomials `C r`. -/
private lemma algEquiv_C (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) (r : F) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

/-- For any automorphism `σ` of `F[X_0, X_1]` and variable `i : Fin 2`, `σ (X i)` has positive
total degree. -/
lemma one_le_totalDegree_apply_X (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F)
    (i : Fin 2) : 1 ≤ (σ (X i)).totalDegree := by
  by_contra hlt
  have h0 : (σ (X i)).totalDegree = 0 := by omega
  have hr : σ (X i) = C ((σ (X i)).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  exact not_isCoordinate_C ((σ (X i)).coeff 0) (by rw [← hr]; exact ⟨i, σ, rfl⟩)

/-- For `d : Fin 2 →₀ ℕ`, `d.degree = d 0 + d 1`. -/
lemma finTwo_finsupp_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  classical
  change d.sum (fun _ n ↦ n) = d 0 + d 1
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

/-- Every polynomial `p ∈ F[X_0, X_1]` with `p.totalDegree ≤ 1` is an affine linear form
`C a * X 0 + C b * X 1 + C c`. -/
lemma eq_linear_of_totalDegree_le_one {p : MvPolynomial (Fin 2) F} (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff (Finsupp.single 0 1)) * X 0 + C (p.coeff (Finsupp.single 1 1)) * X 1 +
      C (p.coeff 0) := by
  classical
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_C]
  have hd_eq : d 0 + d 1 = d.degree := (finTwo_finsupp_degree d).symm
  by_cases h0 : d = 0
  · subst h0
    have h00 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have h01 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    simp [h00, h01]
  · by_cases h1 : d = Finsupp.single 0 1
    · subst h1
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      simp [hne, hne0]
    · by_cases h2 : d = Finsupp.single 1 1
      · subst h2
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 1; simp at this
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 1; simp at this
        simp [hne, hne0]
      · have hgt : 1 < d.degree := by
          by_contra hle
          have hsum : d 0 + d 1 ≤ 1 := by omega
          have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
          rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · apply h0; ext i; fin_cases i <;> simp [ha, hb]
          · apply h1; ext i; fin_cases i <;> simp [ha, hb]
          · apply h2; ext i; fin_cases i <;> simp [ha, hb]
        have hzero : p.coeff d = 0 := by
          apply coeff_eq_zero_of_totalDegree_lt
          change p.totalDegree < d.degree
          omega
        simp [hzero, Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- A polynomial `p ∈ F[X_0, X_1]` lies in `Submodule.span F (insert 1 (Set.range X))` if and only
if `p.totalDegree ≤ 1`. -/
lemma mem_span_one_range_X_iff_totalDegree_le_one (p : MvPolynomial (Fin 2) F) :
    p ∈ Submodule.span F (insert (1 : MvPolynomial (Fin 2) F) (Set.range X)) ↔
      p.totalDegree ≤ 1 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_) (fun r x _ hx ↦ ?_) hp
    · rintro x (rfl | ⟨i, rfl⟩)
      · simp
      · simp [totalDegree_X]
    · exact le_trans (totalDegree_add x y) (max_le hx hy)
    · exact le_trans (totalDegree_smul_le r x) hx
  · intro hp
    rw [eq_linear_of_totalDegree_le_one hp]
    have h1 : (1 : MvPolynomial (Fin 2) F) ∈ Submodule.span F (insert 1 (Set.range X)) :=
      Submodule.subset_span (Set.mem_insert 1 _)
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) F) ∈
        Submodule.span F (insert 1 (Set.range X)) :=
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨0, rfl⟩)
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F) ∈
        Submodule.span F (insert 1 (Set.range X)) :=
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨1, rfl⟩)
    have hC : ∀ r : F, (C r : MvPolynomial (Fin 2) F) ∈
        Submodule.span F (insert 1 (Set.range X)) := fun r ↦ by
      rw [show (C r : MvPolynomial (Fin 2) F) = r • 1 by rw [smul_eq_C_mul, mul_one]]
      exact Submodule.smul_mem _ r h1
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (hC _)
    · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hX0
    · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hX1

/-- Total degree of a univariate polynomial evaluated at a nonconstant `g ∈ F[X_0, X_1]`. -/
lemma totalDegree_aeval_poly {P : F[X]} {g : MvPolynomial (Fin 2) F} (hP : P ≠ 0)
    (hg : 1 ≤ g.totalDegree) :
    (Polynomial.aeval g P).totalDegree = P.natDegree * g.totalDegree := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  have hpow : ∀ k : ℕ, (g ^ k).totalDegree = k * g.totalDegree := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hg0) hg0, ih, Nat.succ_mul]
  have hterm : ∀ k : ℕ, ∀ c : F, c ≠ 0 →
      (C c * g ^ k).totalDegree = k * g.totalDegree := fun k c hc ↦ by
    rw [totalDegree_mul_of_isDomain (by simpa using hc) (pow_ne_zero k hg0), totalDegree_C,
      zero_add, hpow]
  set d := P.natDegree with hd_def
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [← hd_def, map_sum, Finset.sum_range_succ]
  have hlc : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlead : ((Polynomial.aeval g) (Polynomial.C (P.coeff d) * Polynomial.X ^ d)).totalDegree =
      d * g.totalDegree := by
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    exact hterm d (P.coeff d) hlc
  by_cases hd0 : d = 0
  · simp only [hd0, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul] at hlead ⊢
    exact hlead
  · have hlt : (∑ i ∈ Finset.range d,
        (Polynomial.aeval g) (Polynomial.C (P.coeff i) * Polynomial.X ^ i)).totalDegree <
        ((Polynomial.aeval g) (Polynomial.C (P.coeff d) * Polynomial.X ^ d)).totalDegree := by
      rw [hlead]
      refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (Nat.mul_pos (Nat.pos_of_ne_zero hd0) (by omega))]
      intro i hi
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
      have hi_lt : i < d := Finset.mem_range.mp hi
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add, hpow]
      exact Nat.mul_lt_mul_of_pos_right hi_lt (by omega)
    rw [totalDegree_add_eq_right_of_totalDegree_lt hlt, hlead]

/-- Total degree of `Polynomial.aeval (X 1) P` equals `P.natDegree`. -/
lemma totalDegree_aeval_X_one (P : F[X]) :
    (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) F) P).totalDegree = P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [totalDegree_aeval_poly hP (by simp [totalDegree_X]), totalDegree_X, mul_one]

/-- Every polynomial `Polynomial.aeval (X 1) P` lies in `Algebra.adjoin F (X '' ({0}ᶜ))`. -/
lemma aeval_X_one_mem_adjoin_compl_zero (P : F[X]) :
    Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) F) P ∈
      Algebra.adjoin F (X '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin
        (Set.mem_image_of_mem X (by decide : (1 : Fin 2) ∈ ({(0 : Fin 2)}ᶜ : Set (Fin 2))))) n)

/-- Every element of `Algebra.adjoin F (X '' ({0}ᶜ))` is of the form `Polynomial.aeval (X 1) P`. -/
lemma exists_aeval_X_one_of_mem_adjoin_compl_zero {h : MvPolynomial (Fin 2) F}
    (hh : h ∈ Algebra.adjoin F (X '' ({(0 : Fin 2)}ᶜ : Set (Fin 2)))) :
    ∃ P : F[X], h = Polynomial.aeval (X (1 : Fin 2)) P := by
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    exact ⟨Polynomial.X, by simp⟩
  | algebraMap r => exact ⟨Polynomial.C r, by simp⟩
  | add _ _ _ _ hp hq =>
    rcases hp with ⟨P, rfl⟩; rcases hq with ⟨Q, rfl⟩
    exact ⟨P + Q, by simp⟩
  | mul _ _ _ _ hp hq =>
    rcases hp with ⟨P, rfl⟩; rcases hq with ⟨Q, rfl⟩
    exact ⟨P * Q, by simp⟩

/-- `Polynomial.aeval (X 1)` is injective on `F[X]`. -/
lemma aeval_X_one_injective :
    Function.Injective (Polynomial.aeval (R := F) (X (1 : Fin 2) : MvPolynomial (Fin 2) F)) := by
  intro P Q hPQ
  let ev : MvPolynomial (Fin 2) F →ₐ[F] F[X] :=
    aeval (R := F) ![(0 : F[X]), Polynomial.X]
  have h := congr_arg ev hPQ
  have hev : ∀ R : F[X],
      ev (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) F) R) = R := fun R ↦ by
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ev, Polynomial.algebraMap_eq]
  simpa [hev] using h

/-- In characteristic zero, a bivariate polynomial with `pderiv 0 h = 0` depends only on `X 1`. -/
lemma exists_aeval_X_one_of_pderiv_zero_eq_zero [CharZero F] {h : MvPolynomial (Fin 2) F}
    (hh : pderiv 0 h = 0) :
    ∃ P : F[X], h = Polynomial.aeval (X (1 : Fin 2)) P := by
  have hd0_zero : ∀ d ∈ h.support, d 0 = 0 := by
    intro d hd
    by_contra hd0
    set d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
    have hd'_add : d' + Finsupp.single 0 1 = d := by
      ext i
      fin_cases i
      · change d' 0 + Finsupp.single (0 : Fin 2) 1 0 = d 0
        simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · change d' 1 + Finsupp.single (0 : Fin 2) 1 1 = d 1
        simp [d']
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff d') hh
    rw [coeff_pderiv, hd'_add, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hne : ((d' 0 : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d' 0)
    have h0 : h.coeff d = 0 := (mul_eq_zero.mp hcoeff).resolve_right hne
    exact (mem_support_iff.mp hd) h0
  refine ⟨∑ d ∈ h.support, Polynomial.C (h.coeff d) * Polynomial.X ^ (d 1), ?_⟩
  conv_lhs => rw [h.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    hd0_zero d hd, pow_zero, one_mul]
  simp [algebraMap_eq]

/-- Coefficient of `d : Fin 2 →₀ ℕ` in `Polynomial.aeval (X 1) P`. -/
lemma coeff_aeval_X_one (P : F[X]) (d : Fin 2 →₀ ℕ) :
    (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) F) P).coeff d =
      if d 0 = 0 then P.coeff (d 1) else 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, algebraMap_eq, ← monomial_eq_C_mul_X_pow_single]
    · rw [coeff_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hd0 : d 0 = 0
      · simp only [hd0, ↓reduceIte]
        have heq : Finsupp.single (1 : Fin 2) n = d ↔ n = d 1 := by
          constructor
          · rintro rfl; simp
          · intro h; ext i; fin_cases i
            · change Finsupp.single (1 : Fin 2) n 0 = d 0; simp [hd0]
            · change Finsupp.single (1 : Fin 2) n 1 = d 1; simp [h]
        by_cases hnd : n = d 1
        · subst hnd
          have hs : Finsupp.single (1 : Fin 2) (d 1) = d := heq.mpr rfl
          simp [hs]
        · have hne : Finsupp.single (1 : Fin 2) n ≠ d := fun h ↦ hnd (heq.mp h)
          simp [hne, Ne.symm hnd]
      · simp only [hd0, ↓reduceIte]
        have hne : Finsupp.single (1 : Fin 2) n ≠ d := by
          rintro rfl; exact hd0 (by simp)
        simp [hne]
where
  monomial_eq_C_mul_X_pow_single (n : ℕ) (c : F) :
      monomial (Finsupp.single (1 : Fin 2) n) c = C c * X (1 : Fin 2) ^ n := by
    rw [monomial_eq, Finsupp.prod_single_index (by simp)]

end Helpers

/-! ### 2. The Jonquières subgroup, affine subgroup, and intersection -/

section Subgroups

/-- The Jonquières (triangular) subgroup `J ≤ Aut_F(F[X_0, X_1])` consisting of automorphisms
sending `X 0 ↦ C a * X 0 + P(X 1)` and `X 1 ↦ C b * X 1 + C c` with `a, b ∈ Fˣ`. -/
noncomputable def jonquieresSubgroup (F : Type*) [Field F] :
    Subgroup (MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) where
  carrier := {σ | ∃ (a b : Fˣ) (c : F) (P : F[X]),
    σ (X 0) = C (a : F) * X 0 + Polynomial.aeval (X 1) P ∧
      σ (X 1) = C (b : F) * X 1 + C c}
  one_mem' := ⟨1, 1, 0, 0, by simp, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a₁, b₁, c₁, P₁, hσ0, hσ1⟩ ⟨a₂, b₂, c₂, P₂, hτ0, hτ1⟩
    refine ⟨a₁ * a₂, b₁ * b₂, (b₂ : F) * c₁ + c₂,
      Polynomial.C (a₂ : F) * P₁ + P₂.comp (Polynomial.C (b₁ : F) * Polynomial.X + Polynomial.C c₁),
      ?_, ?_⟩
    · change σ (τ (X 0)) = _
      rw [hτ0, map_add, map_mul, algEquiv_C, hσ0]
      have hcomp : σ (Polynomial.aeval (X (1 : Fin 2)) P₂) =
          Polynomial.aeval (X (1 : Fin 2))
            (P₂.comp (Polynomial.C (b₁ : F) * Polynomial.X + Polynomial.C c₁)) := by
        rw [Polynomial.aeval_comp]
        have hev : Polynomial.aeval (X (1 : Fin 2))
            (Polynomial.C (b₁ : F) * Polynomial.X + Polynomial.C c₁) = σ (X 1) := by
          simp [hσ1, algebraMap_eq]
        rw [hev]
        exact (Polynomial.aeval_algHom_apply σ.toAlgHom (X 1) P₂).symm
      rw [hcomp, map_add, map_mul, Polynomial.aeval_C, algebraMap_eq]
      simp only [Units.val_mul, map_mul]
      ring
    · change σ (τ (X 1)) = _
      rw [hτ1, map_add, map_mul, algEquiv_C, algEquiv_C, hσ1]
      simp only [Units.val_mul, map_mul, map_add]
      ring
  inv_mem' := by
    rintro σ ⟨a, b, c, P, hσ0, hσ1⟩
    set Q : F[X] := Polynomial.C (↑b⁻¹ : F) * (Polynomial.X - Polynomial.C c)
    refine ⟨a⁻¹, b⁻¹, -(↑b⁻¹ : F) * c, -(Polynomial.C (↑a⁻¹ : F) * P.comp Q), ?_, ?_⟩
    · apply σ.injective
      change σ (σ.symm (X 0)) = _
      have hcomp : σ (Polynomial.aeval (X 1) (P.comp Q)) = Polynomial.aeval (X 1) P := by
        change σ.toAlgHom (Polynomial.aeval (X 1) (P.comp Q)) = _
        rw [← Polynomial.aeval_algHom_apply σ.toAlgHom (X 1), AlgEquiv.coe_toAlgHom,
          Polynomial.aeval_comp]
        have hQσ : Polynomial.aeval (σ (X 1)) Q = X 1 := by
          simp only [Q, hσ1, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
            algebraMap_eq]
          rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        rw [hQσ]
      rw [σ.apply_symm_apply, map_add, map_mul, algEquiv_C, hσ0, map_neg, map_mul,
        Polynomial.aeval_C, algebraMap_eq, map_neg, map_mul, algEquiv_C, hcomp]
      have hinv : (C (↑a⁻¹ : F) * C (a : F) : MvPolynomial (Fin 2) F) = 1 := by
        rw [← C_mul, Units.inv_mul, C_1]
      calc (X (0 : Fin 2) : MvPolynomial (Fin 2) F) = 1 * X 0 := by ring
        _ = (C (↑a⁻¹ : F) * C (a : F)) * X 0 +
              (C (↑a⁻¹ : F) * Polynomial.aeval (X 1) P -
                C (↑a⁻¹ : F) * Polynomial.aeval (X 1) P) := by rw [hinv]; ring
        _ = C (↑a⁻¹ : F) * (C (a : F) * X 0 + Polynomial.aeval (X 1) P) +
              -(C (↑a⁻¹ : F) * Polynomial.aeval (X 1) P) := by ring
    · apply σ.injective
      change σ (σ.symm (X 1)) = _
      rw [σ.apply_symm_apply, map_add, map_mul, algEquiv_C, algEquiv_C, hσ1]
      simp only [map_neg, map_mul]
      have hinv : (C (↑b⁻¹ : F) * C (b : F) : MvPolynomial (Fin 2) F) = 1 := by
        rw [← C_mul, Units.inv_mul, C_1]
      calc (X (1 : Fin 2) : MvPolynomial (Fin 2) F) = 1 * X 1 + 0 := by ring
        _ = (C (↑b⁻¹ : F) * C (b : F)) * X 1 + (C (↑b⁻¹ : F) * C c + -C (↑b⁻¹ : F) * C c) := by
            rw [hinv]; ring
        _ = C (↑b⁻¹ : F) * (C (b : F) * X 1 + C c) + -C (↑b⁻¹ : F) * C c := by ring

variable {F : Type*} [Field F]

@[simp]
lemma mem_jonquieresSubgroup_iff (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) :
    σ ∈ jonquieresSubgroup F ↔
      ∃ (a b : Fˣ) (c : F) (P : F[X]),
        σ (X 0) = C (a : F) * X 0 + Polynomial.aeval (X 1) P ∧
          σ (X 1) = C (b : F) * X 1 + C c :=
  Iff.rfl

/-- Every Jonquières automorphism factors as an `X 0`-elementary times an `X 1`-elementary
automorphism, hence belongs to `elementarySubgroup (Fin 2) F ≤ tameSubgroup (Fin 2) F`. -/
lemma jonquieresSubgroup_le_elementarySubgroup :
    jonquieresSubgroup F ≤ elementarySubgroup (Fin 2) F := by
  rintro σ ⟨a, b, c, P, hσ0, hσ1⟩
  let τ₁ := elementaryAut (1 : Fin 2) b (C c) (by
    rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c)
  let τ₂ := elementaryAut (0 : Fin 2) a (Polynomial.aeval (X 1) P)
    (aeval_X_one_mem_adjoin_compl_zero P)
  have heq : σ = τ₂ * τ₁ := by
    apply AlgEquiv.ext
    intro f
    change σ.toAlgHom f = (τ₂ * τ₁).toAlgHom f
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
    fin_cases i
    · change σ (X 0) = τ₂ (τ₁ (X 0))
      rw [elementaryAut_apply_X_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        elementaryAut_apply_X_self, hσ0]
    · change σ (X 1) = τ₂ (τ₁ (X 1))
      rw [elementaryAut_apply_X_self, map_add, map_mul, algEquiv_C, algEquiv_C,
        elementaryAut_apply_X_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), hσ1]
  rw [heq]
  exact Subgroup.mul_mem _
    (fixingVarComplSubgroup_le_elementarySubgroup 0
      (elementaryAut_mem_fixingVarComplSubgroup _ _ _ _))
    (fixingVarComplSubgroup_le_elementarySubgroup 1
      (elementaryAut_mem_fixingVarComplSubgroup _ _ _ _))

lemma jonquieresSubgroup_le_tameSubgroup :
    jonquieresSubgroup F ≤ tameSubgroup (Fin 2) F :=
  le_trans jonquieresSubgroup_le_elementarySubgroup elementarySubgroup_le_tameSubgroup

/-- Every `elementaryAut 0 u h hh` lies in `jonquieresSubgroup F`. -/
lemma elementaryAut_zero_mem_jonquieresSubgroup (u : Fˣ) (h : MvPolynomial (Fin 2) F)
    (hh : h ∈ Algebra.adjoin F (X '' ({(0 : Fin 2)}ᶜ : Set (Fin 2)))) :
    elementaryAut 0 u h hh ∈ jonquieresSubgroup F := by
  obtain ⟨P, rfl⟩ := exists_aeval_X_one_of_mem_adjoin_compl_zero hh
  exact ⟨u, 1, 0, P, by simp, by
    rw [elementaryAut_apply_X_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]; simp⟩

/-- Construct an affine automorphism from an invertible `2 × 2` linear map and translation. -/
noncomputable def mkAffineAut (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F)
    (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  let d := a₀₀ * a₁₁ - a₀₁ * a₁₀
  let fwd : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    aeval ![C a₀₀ * X 0 + C a₀₁ * X 1 + C c₀, C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁]
  let inv : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    aeval ![C (d⁻¹ * a₁₁) * (X 0 - C c₀) - C (d⁻¹ * a₀₁) * (X 1 - C c₁),
      -(C (d⁻¹ * a₁₀) * (X 0 - C c₀)) + C (d⁻¹ * a₀₀) * (X 1 - C c₁)]
  AlgEquiv.ofAlgHom fwd inv
    (algHom_ext fun i ↦ by
      fin_cases i
      · change fwd (inv (X 0)) = X 0
        simp only [fwd, inv, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_sub, map_mul, aeval_C, algebraMap_eq]
        have h1 : (C d⁻¹ * C a₁₁ * C a₀₀ - C d⁻¹ * C a₀₁ * C a₁₀ :
            MvPolynomial (Fin 2) F) = 1 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_sub,
            show d⁻¹ * a₁₁ * a₀₀ - d⁻¹ * a₀₁ * a₁₀ = d⁻¹ * d by simp only [d]; ring,
            inv_mul_cancel₀ hdet, C_1]
        have h2 : (C d⁻¹ * C a₁₁ * C a₀₁ - C d⁻¹ * C a₀₁ * C a₁₁ :
            MvPolynomial (Fin 2) F) = 0 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_sub,
            show d⁻¹ * a₁₁ * a₀₁ - d⁻¹ * a₀₁ * a₁₁ = 0 by ring, C_0]
        have hre : C d⁻¹ * C a₁₁ * (C a₀₀ * X (0 : Fin 2) + C a₀₁ * X 1 + C c₀ - C c₀) -
            C d⁻¹ * C a₀₁ * (C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁ - C c₁) =
            (C d⁻¹ * C a₁₁ * C a₀₀ - C d⁻¹ * C a₀₁ * C a₁₀) * X 0 +
            (C d⁻¹ * C a₁₁ * C a₀₁ - C d⁻¹ * C a₀₁ * C a₁₁) * X 1 := by ring
        rw [hre, h1, h2]; ring
      · change fwd (inv (X 1)) = X 1
        simp only [fwd, inv, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_sub, map_add, map_mul, map_neg, aeval_C, algebraMap_eq]
        have h1 : (-(C d⁻¹ * C a₁₀ * C a₀₀) + C d⁻¹ * C a₀₀ * C a₁₀ :
            MvPolynomial (Fin 2) F) = 0 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_neg, ← C_add,
            show -(d⁻¹ * a₁₀ * a₀₀) + d⁻¹ * a₀₀ * a₁₀ = 0 by ring, C_0]
        have h2 : (-(C d⁻¹ * C a₁₀ * C a₀₁) + C d⁻¹ * C a₀₀ * C a₁₁ :
            MvPolynomial (Fin 2) F) = 1 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_neg, ← C_add,
            show -(d⁻¹ * a₁₀ * a₀₁) + d⁻¹ * a₀₀ * a₁₁ = d⁻¹ * d by simp only [d]; ring,
            inv_mul_cancel₀ hdet, C_1]
        have hre : -(C d⁻¹ * C a₁₀ * (C a₀₀ * X (0 : Fin 2) + C a₀₁ * X 1 + C c₀ - C c₀)) +
            C d⁻¹ * C a₀₀ * (C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁ - C c₁) =
            (-(C d⁻¹ * C a₁₀ * C a₀₀) + C d⁻¹ * C a₀₀ * C a₁₀) * X 0 +
            (-(C d⁻¹ * C a₁₀ * C a₀₁) + C d⁻¹ * C a₀₀ * C a₁₁) * X 1 := by ring
        rw [hre, h1, h2]; ring)
    (algHom_ext fun i ↦ by
      fin_cases i
      · change inv (fwd (X 0)) = X 0
        simp only [fwd, inv, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_add, map_mul, aeval_C, algebraMap_eq]
        have h1 : (C a₀₀ * (C d⁻¹ * C a₁₁) - C a₀₁ * (C d⁻¹ * C a₁₀) :
            MvPolynomial (Fin 2) F) = 1 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_sub,
            show a₀₀ * (d⁻¹ * a₁₁) - a₀₁ * (d⁻¹ * a₁₀) = d⁻¹ * d by simp only [d]; ring,
            inv_mul_cancel₀ hdet, C_1]
        have h2 : (-(C a₀₀ * (C d⁻¹ * C a₀₁)) + C a₀₁ * (C d⁻¹ * C a₀₀) :
            MvPolynomial (Fin 2) F) = 0 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_neg, ← C_add,
            show -(a₀₀ * (d⁻¹ * a₀₁)) + a₀₁ * (d⁻¹ * a₀₀) = 0 by ring, C_0]
        have hre : C a₀₀ * (C d⁻¹ * C a₁₁ * (X (0 : Fin 2) - C c₀) -
              C d⁻¹ * C a₀₁ * (X 1 - C c₁)) +
            C a₀₁ * (-(C d⁻¹ * C a₁₀ * (X 0 - C c₀)) + C d⁻¹ * C a₀₀ * (X 1 - C c₁)) + C c₀ =
            (C a₀₀ * (C d⁻¹ * C a₁₁) - C a₀₁ * (C d⁻¹ * C a₁₀)) * (X 0 - C c₀) +
            (-(C a₀₀ * (C d⁻¹ * C a₀₁)) + C a₀₁ * (C d⁻¹ * C a₀₀)) * (X 1 - C c₁) + C c₀ := by ring
        rw [hre, h1, h2]; ring
      · change inv (fwd (X 1)) = X 1
        simp only [fwd, inv, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_add, map_mul, aeval_C, algebraMap_eq]
        have h1 : (C a₁₀ * (C d⁻¹ * C a₁₁) - C a₁₁ * (C d⁻¹ * C a₁₀) :
            MvPolynomial (Fin 2) F) = 0 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_sub,
            show a₁₀ * (d⁻¹ * a₁₁) - a₁₁ * (d⁻¹ * a₁₀) = 0 by ring, C_0]
        have h2 : (-(C a₁₀ * (C d⁻¹ * C a₀₁)) + C a₁₁ * (C d⁻¹ * C a₀₀) :
            MvPolynomial (Fin 2) F) = 1 := by
          rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_neg, ← C_add,
            show -(a₁₀ * (d⁻¹ * a₀₁)) + a₁₁ * (d⁻¹ * a₀₀) = d⁻¹ * d by simp only [d]; ring,
            inv_mul_cancel₀ hdet, C_1]
        have hre : C a₁₀ * (C d⁻¹ * C a₁₁ * (X (0 : Fin 2) - C c₀) -
              C d⁻¹ * C a₀₁ * (X 1 - C c₁)) +
            C a₁₁ * (-(C d⁻¹ * C a₁₀ * (X 0 - C c₀)) + C d⁻¹ * C a₀₀ * (X 1 - C c₁)) + C c₁ =
            (C a₁₀ * (C d⁻¹ * C a₁₁) - C a₁₁ * (C d⁻¹ * C a₁₀)) * (X 0 - C c₀) +
            (-(C a₁₀ * (C d⁻¹ * C a₀₁)) + C a₁₁ * (C d⁻¹ * C a₀₀)) * (X 1 - C c₁) + C c₁ := by ring
        rw [hre, h1, h2]; ring)

@[simp]
lemma mkAffineAut_X_zero (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F) (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet (X 0) = C a₀₀ * X 0 + C a₀₁ * X 1 + C c₀ := by
  simp [mkAffineAut]

@[simp]
lemma mkAffineAut_X_one (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F) (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet (X 1) = C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁ := by
  simp [mkAffineAut]

lemma mkAffineAut_symm_X_zero (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F) (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    (mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm (X 0) =
      C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₁) * (X 0 - C c₀) -
        C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₁) * (X 1 - C c₁) := by
  simp [mkAffineAut]

lemma mkAffineAut_symm_X_one (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F) (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    (mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm (X 1) =
      -(C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₀) * (X 0 - C c₀)) +
        C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₀) * (X 1 - C c₁) := by
  simp [mkAffineAut]

lemma mkAffineAut_mem_affineSubgroup (a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ : F)
    (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet ∈ affineSubgroup (Fin 2) F := by
  have hlin : ∀ u v w : F,
      (C u * X (0 : Fin 2) + C v * X 1 + C w).totalDegree ≤ 1 := fun u v w ↦ by
    refine le_trans (totalDegree_add _ _)
      (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_)) ?_)
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_X])
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_X])
    · simp
  intro i
  rw [mem_span_one_range_X_iff_totalDegree_le_one, mem_span_one_range_X_iff_totalDegree_le_one]
  fin_cases i
  · change ((mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet) (X 0)).totalDegree ≤ 1 ∧
      ((mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm (X 0)).totalDegree ≤ 1
    constructor
    · rw [mkAffineAut_X_zero]; exact hlin _ _ _
    · rw [mkAffineAut_symm_X_zero]
      have hre : C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₁) * (X (0 : Fin 2) - C c₀) -
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₁) * (X 1 - C c₁) =
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₁) * X 0 +
          C (-((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₁)) * X 1 +
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₁ * c₁ - (a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₁ * c₀) := by
        simp only [map_neg, map_sub, map_mul]; ring
      rw [hre]; exact hlin _ _ _
  · change ((mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet) (X 1)).totalDegree ≤ 1 ∧
      ((mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm (X 1)).totalDegree ≤ 1
    constructor
    · rw [mkAffineAut_X_one]; exact hlin _ _ _
    · rw [mkAffineAut_symm_X_one]
      have hre : -(C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₀) * (X (0 : Fin 2) - C c₀)) +
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₀) * (X 1 - C c₁) =
          C (-((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₀)) * X 0 +
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₀) * X 1 +
          C ((a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₁₀ * c₀ - (a₀₀ * a₁₁ - a₀₁ * a₁₀)⁻¹ * a₀₀ * c₁) := by
        simp only [map_neg, map_sub, map_mul]; ring
      rw [hre]; exact hlin _ _ _

/-- The 2×2 Jacobian determinant of two bivariate polynomials `f, g ∈ F[X_0, X_1]`. -/
noncomputable def jacobian (f g : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 2) F :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- Multiplicativity of the 2×2 Jacobian determinant under algebra endomorphisms. -/
lemma jacobian_comp (σ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F)
    (f g : MvPolynomial (Fin 2) F) :
    jacobian (σ f) (σ g) = σ (jacobian f g) * jacobian (σ (X 0)) (σ (X 1)) := by
  rw [jacobian, jacobian, jacobian, pderiv_algHom, pderiv_algHom, pderiv_algHom, pderiv_algHom]
  simp only [Fin.sum_univ_two, map_sub, map_mul]
  ring

/-- The Jacobian determinant of any `F`-algebra automorphism of `F[X_0, X_1]` is a nonzero
constant. -/
lemma exists_jacobian_eq_C_ne_zero (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) :
    ∃ u : F, u ≠ 0 ∧ jacobian (σ (X 0)) (σ (X 1)) = C u := by
  have h1 : jacobian (σ.symm (σ (X 0))) (σ.symm (σ (X 1))) = 1 := by
    simp [jacobian]
  have hcomp := jacobian_comp σ.symm.toAlgHom (σ (X 0)) (σ (X 1))
  simp only [AlgEquiv.coe_toAlgHom] at hcomp
  rw [h1] at hcomp
  have hmul : σ.symm (jacobian (σ (X 0)) (σ (X 1))) * jacobian (σ.symm (X 0)) (σ.symm (X 1)) =
      1 := hcomp.symm
  have hne : jacobian (σ (X 0)) (σ (X 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_mul] at hmul; exact zero_ne_one hmul
  have hne2 : jacobian (σ.symm (X 0)) (σ.symm (X 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  have hdeg_sum : (σ.symm (jacobian (σ (X 0)) (σ (X 1)))).totalDegree +
      (jacobian (σ.symm (X 0)) (σ.symm (X 1))).totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain (by simpa using hne) hne2, hmul, totalDegree_one]
  have hdeg0 : (σ.symm (jacobian (σ (X 0)) (σ (X 1)))).totalDegree = 0 := by omega
  set u := (σ.symm (jacobian (σ (X 0)) (σ (X 1)))).coeff 0
  have hu : σ.symm (jacobian (σ (X 0)) (σ (X 1))) = C u :=
    totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hJ : jacobian (σ (X 0)) (σ (X 1)) = C u := by
    apply σ.symm.injective
    rw [hu, algEquiv_C]
  refine ⟨u, ?_, hJ⟩
  intro hu0
  rw [hu0, map_zero] at hJ
  exact hne hJ

/-- An automorphism `σ` of `F[X_0, X_1]` belongs to `affineSubgroup (Fin 2) F` if and only if
both `σ (X 0)` and `σ (X 1)` have total degree at most `1`. -/
lemma mem_affineSubgroup_iff_totalDegree_le_one
    (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) :
    σ ∈ affineSubgroup (Fin 2) F ↔
      (σ (X 0)).totalDegree ≤ 1 ∧ (σ (X 1)).totalDegree ≤ 1 := by
  constructor
  · intro hσ
    exact ⟨(mem_span_one_range_X_iff_totalDegree_le_one _).mp (hσ 0).1,
      (mem_span_one_range_X_iff_totalDegree_le_one _).mp (hσ 1).1⟩
  · rintro ⟨h0, h1⟩
    set a₀₀ := (σ (X 0)).coeff (Finsupp.single 0 1)
    set a₀₁ := (σ (X 0)).coeff (Finsupp.single 1 1)
    set c₀ := (σ (X 0)).coeff 0
    set a₁₀ := (σ (X 1)).coeff (Finsupp.single 0 1)
    set a₁₁ := (σ (X 1)).coeff (Finsupp.single 1 1)
    set c₁ := (σ (X 1)).coeff 0
    have hσ0 : σ (X 0) = C a₀₀ * X 0 + C a₀₁ * X 1 + C c₀ := eq_linear_of_totalDegree_le_one h0
    have hσ1 : σ (X 1) = C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁ := eq_linear_of_totalDegree_le_one h1
    have hJ : jacobian (σ (X 0)) (σ (X 1)) = C (a₀₀ * a₁₁ - a₀₁ * a₁₀) := by
      simp only [jacobian, hσ0, hσ1, map_add, pderiv_C_mul, pderiv_X_self, pderiv_C,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, add_zero, zero_add, map_sub, map_mul]
    obtain ⟨u, hu0, huJ⟩ := exists_jacobian_eq_C_ne_zero σ
    have hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0 := by
      rw [hJ] at huJ
      have hcu := C_injective _ _ huJ
      rwa [hcu]
    have heq : σ = mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet := by
      apply AlgEquiv.ext
      intro f
      change σ.toAlgHom f = (mkAffineAut a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).toAlgHom f
      refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
      fin_cases i
      · exact hσ0.trans (mkAffineAut_X_zero a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm
      · exact hσ1.trans (mkAffineAut_X_one a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet).symm
    rw [heq]
    exact mkAffineAut_mem_affineSubgroup a₀₀ a₀₁ c₀ a₁₀ a₁₁ c₁ hdet

/-- Characterization of elements in `affineSubgroup (Fin 2) F \ jonquieresSubgroup F`: the
`X 0`-coefficient of `σ (X 1)` is nonzero. -/
lemma coeff_X_zero_ne_zero_of_mem_affine_not_jonquieres
    {σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F}
    (hA : σ ∈ affineSubgroup (Fin 2) F) (hJ : σ ∉ jonquieresSubgroup F) :
    (σ (X 1)).coeff (Finsupp.single 0 1) ≠ 0 := by
  intro hcoeff
  apply hJ
  obtain ⟨h0, h1⟩ := (mem_affineSubgroup_iff_totalDegree_le_one σ).mp hA
  set a₀₀ := (σ (X 0)).coeff (Finsupp.single 0 1)
  set a₀₁ := (σ (X 0)).coeff (Finsupp.single 1 1)
  set c₀ := (σ (X 0)).coeff 0
  set a₁₁ := (σ (X 1)).coeff (Finsupp.single 1 1)
  set c₁ := (σ (X 1)).coeff 0
  have hσ0 : σ (X 0) = C a₀₀ * X 0 + C a₀₁ * X 1 + C c₀ := eq_linear_of_totalDegree_le_one h0
  have hσ1 : σ (X 1) = C a₁₁ * X 1 + C c₁ := by
    have := eq_linear_of_totalDegree_le_one h1
    simp only [hcoeff, map_zero, zero_mul, zero_add] at this
    exact this
  have hJac : jacobian (σ (X 0)) (σ (X 1)) = C (a₀₀ * a₁₁) := by
    simp only [jacobian, hσ0, hσ1, map_add, pderiv_C_mul, pderiv_X_self, pderiv_C,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, add_zero, zero_add, sub_zero, map_mul]
  obtain ⟨u, hu0, huJ⟩ := exists_jacobian_eq_C_ne_zero σ
  have hmul_ne : a₀₀ * a₁₁ ≠ 0 := by
    rw [hJac] at huJ
    rwa [C_injective _ _ huJ]
  refine ⟨Units.mk0 a₀₀ (left_ne_zero_of_mul hmul_ne),
    Units.mk0 a₁₁ (right_ne_zero_of_mul hmul_ne), c₁,
    Polynomial.C a₀₁ * Polynomial.X + Polynomial.C c₀, ?_, hσ1⟩
  simp only [Units.val_mk0, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_eq, hσ0]
  ring

/-- Characterization of `σ ∈ jonquieresSubgroup F \ affineSubgroup (Fin 2) F`: the polynomial `P`
in `σ (X 0) = C a * X 0 + P(X 1)` has degree `≥ 2`. -/
lemma exists_deg_ge_two_of_mem_jonquieres_not_affine
    {σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F}
    (hJ : σ ∈ jonquieresSubgroup F) (hA : σ ∉ affineSubgroup (Fin 2) F) :
    ∃ (a b : Fˣ) (c : F) (P : F[X]),
      2 ≤ P.natDegree ∧
      σ (X 0) = C (a : F) * X 0 + Polynomial.aeval (X 1) P ∧
      σ (X 1) = C (b : F) * X 1 + C c := by
  rcases hJ with ⟨a, b, c, P, hσ0, hσ1⟩
  refine ⟨a, b, c, P, ?_, hσ0, hσ1⟩
  by_contra hlt
  apply hA
  rw [mem_affineSubgroup_iff_totalDegree_le_one]
  refine ⟨?_, ?_⟩
  · rw [hσ0]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_X])
    · rw [totalDegree_aeval_X_one]; omega
  · rw [hσ1]
    exact le_trans (totalDegree_add _ _)
      (max_le (le_trans (totalDegree_mul _ _) (by simp [totalDegree_X])) (by simp))

end Subgroups

/-! ### 3. Homogeneous components, Euler's identity, and Jung's Theorem -/

section JungTheorem

variable {F : Type*} [Field F]

/-- `pderiv i` of a homogeneous polynomial of degree `n` is homogeneous of degree `n - 1`. -/
lemma isHomogeneous_pderiv {p : MvPolynomial (Fin 2) F} {n : ℕ} (hp : p.IsHomogeneous n)
    (i : Fin 2) : (pderiv i p).IsHomogeneous (n - 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have hne : p.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hd
  have hdeg : (d + Finsupp.single i 1).degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp hne
  have hadd : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [finTwo_finsupp_degree, finTwo_finsupp_degree]
    fin_cases i <;> simp <;> omega
  suffices d.degree = n - 1 by rwa [Finsupp.degree_eq_weight_one] at this
  omega

/-- The `(n - 1)`-th homogeneous component of `pderiv i f` equals
`pderiv i (homogeneousComponent n f)` for `1 ≤ n`. -/
lemma homogeneousComponent_pderiv (f : MvPolynomial (Fin 2) F) {n : ℕ} (hn : 1 ≤ n) (i : Fin 2) :
    homogeneousComponent (n - 1) (pderiv i f) = pderiv i (homogeneousComponent n f) := by
  ext d
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have hadd : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [finTwo_finsupp_degree, finTwo_finsupp_degree]
    fin_cases i <;> simp <;> omega
  rw [hadd]
  by_cases h : d.degree = n - 1
  · rw [h]
    simp [show n - 1 + 1 = n by omega]
  · have h' : d.degree + 1 ≠ n := by omega
    simp [h, h']

/-- `pderiv i f` has total degree at most `f.totalDegree - 1`. -/
lemma totalDegree_pderiv_le (f : MvPolynomial (Fin 2) F) (i : Fin 2) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hne : f.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hd
  have hle : (d + Finsupp.single i 1).degree ≤ f.totalDegree := by
    rw [totalDegree]
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
  have hadd : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [finTwo_finsupp_degree, finTwo_finsupp_degree]
    fin_cases i <;> simp <;> omega
  change d.degree ≤ f.totalDegree - 1
  omega

/-- The top `(m + n)`-th homogeneous component of `p * q` (when `p.totalDegree ≤ m`,
`q.totalDegree ≤ n`) equals the product of the top homogeneous components. -/
lemma homogeneousComponent_mul_top {p q : MvPolynomial (Fin 2) F} {m n : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hd : d.degree = m + n
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hadd : xy.1.degree + xy.2.degree = d.degree := by
      rw [← Finset.mem_antidiagonal.mp hxy, finTwo_finsupp_degree, finTwo_finsupp_degree,
        finTwo_finsupp_degree]
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    by_cases h1 : xy.1.degree = m
    · have h2 : xy.2.degree = n := by omega
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, zero_mul]
      by_cases hgt1 : m < xy.1.degree
      · have h0 : p.coeff xy.1 = 0 :=
          coeff_eq_zero_of_totalDegree_lt (show p.totalDegree < xy.1.degree by omega)
        rw [h0, zero_mul]
      · have h0 : q.coeff xy.2 = 0 :=
          coeff_eq_zero_of_totalDegree_lt (show q.totalDegree < xy.2.degree by omega)
        rw [h0, mul_zero]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hadd : xy.1.degree + xy.2.degree = d.degree := by
      rw [← Finset.mem_antidiagonal.mp hxy, finTwo_finsupp_degree, finTwo_finsupp_degree,
        finTwo_finsupp_degree]
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    by_cases h1 : xy.1.degree = m
    · have h2 : xy.2.degree ≠ n := by omega
      simp [h1, h2]
    · simp [h1]

/-- The top `(k * n)`-th homogeneous component of `g ^ k` (when `g.totalDegree ≤ n`) equals
`(homogeneousComponent n g) ^ k`. -/
lemma homogeneousComponent_pow_top {g : MvPolynomial (Fin 2) F} {n : ℕ} (hg : g.totalDegree ≤ n)
    (k : ℕ) :
    homogeneousComponent (k * n) (g ^ k) = (homogeneousComponent n g) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    have hgk : (g ^ k).totalDegree ≤ k * n :=
      le_trans (totalDegree_pow g k) (Nat.mul_le_mul_left k hg)
    rw [homogeneousComponent_mul_top hgk hg, ih]

/-- Top homogeneous component of a nonzero polynomial is nonzero. -/
lemma homogeneousComponent_totalDegree_ne_zero {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  have hsup : ∃ d ∈ f.support, d.degree = f.totalDegree := by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun s ↦ s.sum fun _ e ↦ e)
    exact ⟨d, hd, hmax.symm⟩
  rcases hsup with ⟨d, hd, hdeg⟩
  intro h0
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff d) h0
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  simp only [hdeg, ↓reduceIte] at hc
  exact (mem_support_iff.mp hd) hc

/-- Euler's identity for homogeneous bivariate polynomials of degree `d`. -/
lemma euler_identity {H : MvPolynomial (Fin 2) F} {d : ℕ} (hH : H.IsHomogeneous d) :
    X 0 * pderiv 0 H + X 1 * pderiv 1 H = (d : F) • H := by
  rw [← homogeneousComponent_eq_self hH, homogeneousComponent_apply, map_sum, map_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.degree = d := (Finset.mem_filter.mp hs).2
  rw [X_mul_pderiv_monomial, X_mul_pderiv_monomial, ← add_nsmul, ← finTwo_finsupp_degree, hdeg,
    Nat.cast_smul_eq_nsmul]

/-- De-homogenization `ev : F[X_0, X_1] →ₐ[F] F[T]` sending `X 0 ↦ 1` and `X 1 ↦ T`. -/
noncomputable def dehomog : MvPolynomial (Fin 2) F →ₐ[F] F[X] :=
  aeval ![1, Polynomial.X]

/-- Coefficient of `T^j` in `dehomog H` for a homogeneous polynomial `H` of degree `d`. -/
lemma coeff_dehomog_of_isHomogeneous {H : MvPolynomial (Fin 2) F} {d : ℕ}
    (hH : H.IsHomogeneous d) (j : ℕ) :
    (dehomog H).coeff j =
      if j ≤ d then H.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j) else 0 := by
  conv_lhs => rw [← homogeneousComponent_eq_self hH, homogeneousComponent_apply]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hmon : ∀ s : Fin 2 →₀ ℕ, ∀ c : F,
      dehomog (monomial s c) = Polynomial.C c * Polynomial.X ^ (s 1) := fun s c ↦ by
    simp only [dehomog, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, one_mul]
    rfl
  simp_rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hjd : j ≤ d
  · simp only [hjd, ↓reduceIte]
    set s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j) + Finsupp.single 1 j
    have hs₀_deg : s₀.degree = d := by
      rw [finTwo_finsupp_degree]; simp [s₀]; omega
    have hs₀_1 : s₀ 1 = j := by simp [s₀]
    by_cases hmem : s₀ ∈ H.support
    · rw [Finset.sum_eq_single s₀]
      · simp [hs₀_1]
      · intro s hs hne
        have hsd : s.degree = d := (Finset.mem_filter.mp hs).2
        have hs1 : s 1 ≠ j := fun h1 ↦ hne (by
          ext i; fin_cases i
          · change s 0 = s₀ 0
            have := finTwo_finsupp_degree s
            simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
            omega
          · change s 1 = s₀ 1; simpa [hs₀_1] using h1)
        simp [Ne.symm hs1]
      · intro hnot
        exfalso; exact hnot (Finset.mem_filter.mpr ⟨hmem, hs₀_deg⟩)
    · rw [mem_support_iff, not_not] at hmem
      rw [hmem]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsd : s.degree = d := (Finset.mem_filter.mp hs).2
      by_cases hj1 : j = s 1
      · have hs_eq : s = s₀ := by
          ext i; fin_cases i
          · change s 0 = s₀ 0
            have := finTwo_finsupp_degree s
            simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
            omega
          · change s 1 = s₀ 1; simpa [hs₀_1] using hj1.symm
        rw [hs_eq, hmem, zero_mul]
      · simp [hj1]
  · simp only [hjd, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsd : s.degree = d := (Finset.mem_filter.mp hs).2
    have hle : s 1 ≤ d := by have := finTwo_finsupp_degree s; omega
    have hne : j ≠ s 1 := by omega
    simp [hne]

/-- `dehomog` is injective on homogeneous polynomials of a fixed degree `d`. -/
lemma dehomog_injective_on_isHomogeneous {H₁ H₂ : MvPolynomial (Fin 2) F} {d : ℕ}
    (h₁ : H₁.IsHomogeneous d) (h₂ : H₂.IsHomogeneous d) (heq : dehomog H₁ = dehomog H₂) :
    H₁ = H₂ := by
  ext s
  by_cases hsd : s.degree = d
  · have hle : s 1 ≤ d := by have := finTwo_finsupp_degree s; omega
    have hs_eq : Finsupp.single (0 : Fin 2) (d - s 1) + Finsupp.single 1 (s 1) = s := by
      ext i; fin_cases i
      · change (Finsupp.single (0 : Fin 2) (d - s 1) + Finsupp.single 1 (s 1) : Fin 2 →₀ ℕ) 0 =
          s 0
        have := finTwo_finsupp_degree s; simp; omega
      · change (Finsupp.single (0 : Fin 2) (d - s 1) + Finsupp.single 1 (s 1) : Fin 2 →₀ ℕ) 1 =
          s 1
        simp
    have hc := congr_arg (fun P : F[X] ↦ P.coeff (s 1)) heq
    rw [coeff_dehomog_of_isHomogeneous h₁, coeff_dehomog_of_isHomogeneous h₂, hs_eq] at hc
    simp only [hle, ↓reduceIte] at hc
    exact hc
  · rw [h₁.coeff_eq_zero hsd, h₂.coeff_eq_zero hsd]

/-- `dehomog` intertwines `pderiv 1` with univariate `Polynomial.derivative`. -/
lemma dehomog_pderiv_one (H : MvPolynomial (Fin 2) F) :
    dehomog (pderiv 1 H) = (dehomog H).derivative := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [dehomog]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change dehomog (pderiv 1 (p * X 0)) = (dehomog (p * X 0)).derivative
      simp only [pderiv_mul, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
        map_mul, hp]
      have hX0 : dehomog (X (0 : Fin 2) : MvPolynomial (Fin 2) F) = 1 := by simp [dehomog]
      simp [hX0]
    · change dehomog (pderiv 1 (p * X 1)) = (dehomog (p * X 1)).derivative
      simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, hp]
      have hX1 : dehomog (X (1 : Fin 2) : MvPolynomial (Fin 2) F) = Polynomial.X := by
        simp [dehomog]
      simp [hX1, Polynomial.derivative_mul]

/-- In characteristic zero, `P' * R = P * R'` with `R ≠ 0` forces `P = C c * R`. -/
lemma eq_C_mul_of_derivative_mul_eq [CharZero F] {P R : F[X]} (hR : R ≠ 0)
    (hdiff : P.derivative * R = P * R.derivative) :
    ∃ c : F, P = Polynomial.C c * R := by
  have hdeg_eq : ∀ Q : F[X], Q ≠ 0 → Q.derivative * R = Q * R.derivative →
      Q.natDegree = R.natDegree := fun Q hQ hQdiff ↦ by
    by_cases hQ0 : Q.natDegree = 0
    · have hQd : Q.derivative = 0 := Polynomial.derivative_eq_zero.mpr hQ0
      rw [hQd, zero_mul] at hQdiff
      have hRd : R.derivative = 0 := (mul_eq_zero.mp hQdiff.symm).resolve_left hQ
      have hR0 : R.natDegree = 0 := Polynomial.derivative_eq_zero.mp hRd
      omega
    · by_cases hR0 : R.natDegree = 0
      · have hRd : R.derivative = 0 := Polynomial.derivative_eq_zero.mpr hR0
        rw [hRd, mul_zero] at hQdiff
        have hQd : Q.derivative = 0 := (mul_eq_zero.mp hQdiff).resolve_right hR
        exact absurd (Polynomial.derivative_eq_zero.mp hQd) hQ0
      · have hQn : ((Q.natDegree - 1 : ℕ) : F) + 1 = (Q.natDegree : F) := by
          exact_mod_cast (show Q.natDegree - 1 + 1 = Q.natDegree by omega)
        have hRn : ((R.natDegree - 1 : ℕ) : F) + 1 = (R.natDegree : F) := by
          exact_mod_cast (show R.natDegree - 1 + 1 = R.natDegree by omega)
        have hdeg_Qd : Q.derivative.natDegree = Q.natDegree - 1 := by
          have hle := Polynomial.natDegree_derivative_le Q
          have hge : Q.natDegree - 1 ≤ Q.derivative.natDegree := by
            apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, show Q.natDegree - 1 + 1 = Q.natDegree by omega,
              Polynomial.coeff_natDegree, hQn]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)
              (Nat.cast_ne_zero.mpr hQ0)
          omega
        have hdeg_Rd : R.derivative.natDegree = R.natDegree - 1 := by
          have hle := Polynomial.natDegree_derivative_le R
          have hge : R.natDegree - 1 ≤ R.derivative.natDegree := by
            apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, show R.natDegree - 1 + 1 = R.natDegree by omega,
              Polynomial.coeff_natDegree, hRn]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR)
              (Nat.cast_ne_zero.mpr hR0)
          omega
        have hlc := congr_arg Polynomial.leadingCoeff hQdiff
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at hlc
        have hlc_Qd : Q.derivative.leadingCoeff = Q.leadingCoeff * (Q.natDegree : F) := by
          rw [Polynomial.leadingCoeff, hdeg_Qd, Polynomial.coeff_derivative,
            show Q.natDegree - 1 + 1 = Q.natDegree by omega, Polynomial.coeff_natDegree, hQn]
        have hlc_Rd : R.derivative.leadingCoeff = R.leadingCoeff * (R.natDegree : F) := by
          rw [Polynomial.leadingCoeff, hdeg_Rd, Polynomial.coeff_derivative,
            show R.natDegree - 1 + 1 = R.natDegree by omega, Polynomial.coeff_natDegree, hRn]
        rw [hlc_Qd, hlc_Rd] at hlc
        have hmul : (Q.leadingCoeff * R.leadingCoeff) * (Q.natDegree : F) =
            (Q.leadingCoeff * R.leadingCoeff) * (R.natDegree : F) := by linear_combination hlc
        have hQR_ne : Q.leadingCoeff * R.leadingCoeff ≠ 0 :=
          mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)
            (Polynomial.leadingCoeff_ne_zero.mpr hR)
        exact Nat.cast_injective (mul_left_cancel₀ hQR_ne hmul)
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  · have hdeg := hdeg_eq P hP hdiff
    set c : F := P.leadingCoeff * R.leadingCoeff⁻¹
    refine ⟨c, ?_⟩
    set W : F[X] := P - Polynomial.C c * R
    suffices hW : W = 0 from sub_eq_zero.mp hW
    by_contra hW_ne
    have hWdiff : W.derivative * R = W * R.derivative := by
      simp only [W, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hdiff
    have hWdeg : W.natDegree = R.natDegree := hdeg_eq W hW_ne hWdiff
    have hWcoeff : W.coeff P.natDegree = 0 := by
      rw [show W = P - Polynomial.C c * R from rfl, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_natDegree]
      simp only [c]
      rw [mul_assoc, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hR), mul_one, sub_self]
    have hWne : W.coeff P.natDegree ≠ 0 := by
      rw [hdeg, ← hWdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hW_ne
    exact hWne hWcoeff

/-- If `F_m` (homogeneous of degree `m = k * n`) and `G_n ≠ 0` (homogeneous of degree `n ≥ 1`)
have vanishing Jacobian `J(F_m, G_n) = 0` in characteristic zero, then `F_m = C c * G_n ^ k`. -/
lemma eq_C_mul_pow_of_jacobian_eq_zero [CharZero F] {Fm Gn : MvPolynomial (Fin 2) F}
    {m n k : ℕ} (hFm : Fm.IsHomogeneous m) (hGn : Gn.IsHomogeneous n) (hGn0 : Gn ≠ 0)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hmn : m = k * n) (hJ : jacobian Fm Gn = 0) :
    ∃ c : F, Fm = C c * Gn ^ k := by
  set P : F[X] := dehomog Fm
  set Q : F[X] := dehomog Gn
  have hQ0 : Q ≠ 0 := fun h0 ↦ hGn0
    (dehomog_injective_on_isHomogeneous hGn (isHomogeneous_zero (Fin 2) F n)
      (by simpa [Q] using h0))
  have heul : ∀ (H : MvPolynomial (Fin 2) F) (d : ℕ), H.IsHomogeneous d →
      dehomog (pderiv 0 H) =
        Polynomial.C (d : F) * dehomog H - Polynomial.X * (dehomog H).derivative :=
    fun H d hH ↦ by
      have h := congr_arg dehomog (euler_identity hH)
      simp only [map_add, map_mul, map_smul, dehomog_pderiv_one] at h
      have hX0 : dehomog (X (0 : Fin 2) : MvPolynomial (Fin 2) F) = 1 := by simp [dehomog]
      have hX1 : dehomog (X (1 : Fin 2) : MvPolynomial (Fin 2) F) = Polynomial.X := by
        simp [dehomog]
      rw [hX0, hX1, one_mul, Polynomial.smul_eq_C_mul] at h
      linear_combination h
  have hJev := congr_arg dehomog hJ
  simp only [jacobian, map_sub, map_mul, map_zero, heul Fm m hFm, heul Gn n hGn,
    dehomog_pderiv_one] at hJev
  have hlin : Polynomial.C (m : F) * P * Q.derivative =
      Polynomial.C (n : F) * P.derivative * Q := by
    linear_combination hJev
  rw [hmn, Nat.cast_mul, Polynomial.C_mul] at hlin
  have hn_ne : (Polynomial.C (n : F) : F[X]) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := F).mpr (by omega))
  have hk_rel : Polynomial.C (k : F) * P * Q.derivative = P.derivative * Q := by
    apply mul_left_cancel₀ hn_ne
    linear_combination hlin
  have hpow_rel : P.derivative * Q ^ k = P * (Q ^ k).derivative := by
    rw [Polynomial.derivative_pow]
    have h1 : Q ^ k = Q * Q ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h1]
    linear_combination -(Q ^ (k - 1)) * hk_rel
  obtain ⟨c, hc⟩ := eq_C_mul_of_derivative_mul_eq (pow_ne_zero k hQ0) hpow_rel
  refine ⟨c, dehomog_injective_on_isHomogeneous hFm ?_ ?_⟩
  · have hGpow : (Gn ^ k).IsHomogeneous (k * n) := by
      have := IsHomogeneous.pow hGn k
      rwa [mul_comm] at this
    rw [hmn]
    simpa using (isHomogeneous_C (Fin 2) c).mul hGpow
  · simp only [map_mul, map_pow, dehomog, aeval_C]
    exact hc

/-- Evaluation along a ray `X 0 ↦ T, X 1 ↦ λ * T` applied to a homogeneous polynomial of degree
`d` gives `C ((dehomog H).eval λ) * T ^ d`. -/
lemma rayEval_of_isHomogeneous (lam : F) {H : MvPolynomial (Fin 2) F} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    aeval ![Polynomial.X, Polynomial.C lam * Polynomial.X] H =
      Polynomial.C ((dehomog H).eval lam) * Polynomial.X ^ d := by
  rw [← homogeneousComponent_eq_self hH, homogeneousComponent_apply, map_sum, map_sum,
    ← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.degree = d := (Finset.mem_filter.mp hs).2
  have hsum : s 0 + s 1 = d := (finTwo_finsupp_degree s).symm.trans hsd
  simp only [Polynomial.coe_evalRingHom, dehomog, aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow, ← Polynomial.C_pow,
    Polynomial.C_mul]
  rw [show Polynomial.X ^ s 0 * (Polynomial.C (lam ^ s 1) * Polynomial.X ^ s 1) =
      Polynomial.C (lam ^ s 1) * (Polynomial.X ^ s 0 * Polynomial.X ^ s 1) by ring,
    ← pow_add, hsum]
  ring

/-- If `σ : Aut_F(F[X_0, X_1])` satisfies `σ (X 1) = X 1` (in characteristic zero), then
`σ ∈ jonquieresSubgroup F`. -/
lemma mem_jonquieresSubgroup_of_apply_X_one_eq [CharZero F]
    {σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F} (h1 : σ (X 1) = X 1) :
    σ ∈ jonquieresSubgroup F := by
  obtain ⟨u, hu0, huJ⟩ := exists_jacobian_eq_C_ne_zero σ
  have hp0 : pderiv 0 (σ (X 0)) = C u := by
    simpa [jacobian, h1] using huJ
  have hdiff0 : pderiv 0 (σ (X 0) - C u * X 0) = 0 := by
    rw [map_sub, hp0, pderiv_C_mul, pderiv_X_self, mul_one, sub_self]
  obtain ⟨P, hP⟩ := exists_aeval_X_one_of_pderiv_zero_eq_zero hdiff0
  refine ⟨Units.mk0 u hu0, 1, 0, P, ?_, by simp [h1]⟩
  have heq : σ (X 0) = C u * X 0 + (σ (X 0) - C u * X 0) := by ring
  rw [heq, hP]; rfl

/-- **Jung's Theorem**: Over a field `F` of characteristic zero, the affine subgroup and the
Jonquières subgroup generate the full automorphism group `Aut_F(F[X_0, X_1])`. -/
theorem affineSubgroup_sup_jonquieresSubgroup_eq_top [CharZero F] :
    affineSubgroup (Fin 2) F ⊔ jonquieresSubgroup F = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  suffices h : ∀ N : ℕ, ∀ σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F,
      (σ (X 0)).totalDegree + (σ (X 1)).totalDegree ≤ N →
      σ ∈ affineSubgroup (Fin 2) F ⊔ jonquieresSubgroup F from
    h _ σ le_rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro σ hN
    set f := σ (X 0)
    set g := σ (X 1)
    set m := f.totalDegree
    set n := g.totalDegree
    have hm1 : 1 ≤ m := one_le_totalDegree_apply_X σ 0
    have hn1 : 1 ≤ n := one_le_totalDegree_apply_X σ 1
    -- Helper: handle the case `g.totalDegree = 1`.
    have hdeg_one : ∀ τ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F,
        (τ (X 1)).totalDegree = 1 → τ ∈ affineSubgroup (Fin 2) F ⊔ jonquieresSubgroup F := by
      intro τ hτ1
      set a := (τ (X 1)).coeff (Finsupp.single 0 1)
      set b := (τ (X 1)).coeff (Finsupp.single 1 1)
      set c := (τ (X 1)).coeff 0
      have hτg : τ (X 1) = C a * X 0 + C b * X 1 + C c :=
        eq_linear_of_totalDegree_le_one (le_of_eq hτ1)
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h0
        push Not at h0
        simp only [h0.1, h0.2, map_zero, zero_mul, add_zero, zero_add] at hτg
        have : (τ (X 1)).totalDegree = 0 := by rw [hτg, totalDegree_C]
        omega
      have hex_α : ∃ α : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F,
          α ∈ affineSubgroup (Fin 2) F ∧ α (τ (X 1)) = X 1 := by
        by_cases hb : b ≠ 0
        · refine ⟨mkAffineAut 1 0 0 (-b⁻¹ * a) b⁻¹ (-b⁻¹ * c) (by simp [hb]),
            mkAffineAut_mem_affineSubgroup _ _ _ _ _ _ _, ?_⟩
          rw [hτg, map_add, map_add, map_mul, map_mul, algEquiv_C, algEquiv_C, algEquiv_C,
            mkAffineAut_X_zero, mkAffineAut_X_one]
          simp only [C_1, one_mul, C_0, zero_mul, add_zero, map_mul, map_neg]
          have hbinv : (C b * C b⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
            rw [← C_mul, mul_inv_cancel₀ hb, C_1]
          have hre : C a * X (0 : Fin 2) +
              C b * (-C b⁻¹ * C a * X 0 + C b⁻¹ * X 1 + -C b⁻¹ * C c) + C c =
              (C a - (C b * C b⁻¹) * C a) * X 0 + (C b * C b⁻¹) * X 1 +
              (C c - (C b * C b⁻¹) * C c) := by ring
          rw [hre, hbinv]; ring
        · have ha : a ≠ 0 := hab.resolve_right hb
          have hb0 : b = 0 := not_not.mp hb
          refine ⟨mkAffineAut 0 a⁻¹ (-a⁻¹ * c) 1 0 0 (by simp [ha]),
            mkAffineAut_mem_affineSubgroup _ _ _ _ _ _ _, ?_⟩
          have hτg' : τ (X 1) = C a * X 0 + C c := by
            rw [hτg, hb0, C_0, zero_mul, add_zero]
          rw [hτg', map_add, map_mul, algEquiv_C, algEquiv_C, mkAffineAut_X_zero]
          simp only [C_0, zero_mul, zero_add, map_mul, map_neg]
          have hainv : (C a * C a⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
            rw [← C_mul, mul_inv_cancel₀ ha, C_1]
          have hre : C a * (C a⁻¹ * X (1 : Fin 2) + -C a⁻¹ * C c) + C c =
              (C a * C a⁻¹) * X 1 + (C c - (C a * C a⁻¹) * C c) := by ring
          rw [hre, hainv]; ring
      rcases hex_α with ⟨α, hαA, hα1⟩
      have hατ_J : α * τ ∈ jonquieresSubgroup F :=
        mem_jonquieresSubgroup_of_apply_X_one_eq (by change α (τ (X 1)) = X 1; exact hα1)
      have hτ_eq : τ = α⁻¹ * (α * τ) := by group
      rw [hτ_eq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left hαA))
        (Subgroup.mem_sup_right hατ_J)
    by_cases hn_eq1 : n = 1
    · exact hdeg_one σ hn_eq1
    · by_cases hm_eq1 : m = 1
      · let sw := swapAut (R := F) (0 : Fin 2) 1
        have hsw : (σ * sw) (X 1) = f := by
          change σ (sw (X 1)) = f; rw [swapAut_X_right]
        have hmem := hdeg_one (σ * sw) (by rw [hsw]; exact hm_eq1)
        have hσ_eq : σ = (σ * sw) * sw⁻¹ := by group
        rw [hσ_eq]
        exact Subgroup.mul_mem _ hmem
          (Subgroup.inv_mem _ (Subgroup.mem_sup_left (swapAut_mem_affineSubgroup (R := F) 0 1)))
      · -- Both `m ≥ 2` and `n ≥ 2`.
        have hm2 : 2 ≤ m := by omega
        have hn2 : 2 ≤ n := by omega
        have hf0 : f ≠ 0 := fun h0 ↦ by simp [m, h0] at hm2
        have hg0 : g ≠ 0 := fun h0 ↦ by simp [n, h0] at hn2
        set Fm := homogeneousComponent m f
        set Gn := homogeneousComponent n g
        have hFm_ne : Fm ≠ 0 := homogeneousComponent_totalDegree_ne_zero hf0
        have hGn_ne : Gn ≠ 0 := homogeneousComponent_totalDegree_ne_zero hg0
        have hFm_hom : Fm.IsHomogeneous m := homogeneousComponent_isHomogeneous m f
        have hGn_hom : Gn.IsHomogeneous n := homogeneousComponent_isHomogeneous n g
        set P : F[X] := dehomog Fm
        set Q : F[X] := dehomog Gn
        have hP0 : P ≠ 0 := fun h0 ↦ hFm_ne
          (dehomog_injective_on_isHomogeneous hFm_hom (isHomogeneous_zero (Fin 2) F m)
            (by simpa [P] using h0))
        have hQ0 : Q ≠ 0 := fun h0 ↦ hGn_ne
          (dehomog_injective_on_isHomogeneous hGn_hom (isHomogeneous_zero (Fin 2) F n)
            (by simpa [Q] using h0))
        -- Choose `lam : F` with `P.eval lam ≠ 0` and `Q.eval lam ≠ 0`.
        have hex_lam : ∃ lam : F, P.eval lam ≠ 0 ∧ Q.eval lam ≠ 0 := by
          classical
          have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
          have hinf : (Set.univ : Set F).Infinite :=
            @Set.infinite_univ F (Infinite.of_injective Nat.cast Nat.cast_injective)
          have hfin : {x : F | (P * Q).eval x = 0}.Finite :=
            (Polynomial.roots (P * Q)).toFinset.finite_toSet.subset fun x hx ↦ by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPQ0,
                Polynomial.IsRoot.def]
              exact hx
          obtain ⟨lam, -, hlam⟩ := (hinf.sdiff hfin).nonempty
          simp only [Set.mem_ofPred_eq, Polynomial.eval_mul] at hlam
          exact ⟨lam, left_ne_zero_of_mul hlam, right_ne_zero_of_mul hlam⟩
        rcases hex_lam with ⟨lam, hPlam, hQlam⟩
        -- Apply the ray homomorphism `π : X 0 ↦ T, X 1 ↦ lam * T`.
        set π : MvPolynomial (Fin 2) F →ₐ[F] F[X] :=
          aeval ![Polynomial.X, Polynomial.C lam * Polynomial.X]
        have hπ_deg : ∀ (h : MvPolynomial (Fin 2) F),
            (dehomog (homogeneousComponent h.totalDegree h)).eval lam ≠ 0 →
            (π h).natDegree = h.totalDegree := fun h hlam ↦ by
          set d := h.totalDegree with hd_def
          rw [← sum_homogeneousComponent h, map_sum, ← hd_def, Finset.sum_range_succ]
          have htop : π (homogeneousComponent d h) =
              Polynomial.C ((dehomog (homogeneousComponent d h)).eval lam) *
                Polynomial.X ^ d :=
            rayEval_of_isHomogeneous lam (homogeneousComponent_isHomogeneous d h)
          have htop_deg : (π (homogeneousComponent d h)).natDegree = d := by
            rw [htop, Polynomial.natDegree_C_mul_X_pow d _ hlam]
          by_cases hd0 : d = 0
          · simp [hd0]
          · have hlt : (∑ i ∈ Finset.range d, π (homogeneousComponent i h)).natDegree < d := by
              refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
              rw [Finset.fold_max_lt]
              refine ⟨Nat.pos_of_ne_zero hd0, fun i hi ↦ ?_⟩
              dsimp only [Function.comp_apply]
              rw [show π (homogeneousComponent i h) =
                  Polynomial.C ((dehomog (homogeneousComponent i h)).eval lam) *
                    Polynomial.X ^ i from
                rayEval_of_isHomogeneous lam (homogeneousComponent_isHomogeneous i h)]
              exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ i)
                (Finset.mem_range.mp hi)
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), htop_deg]
        have hπf_deg : (π f).natDegree = m := hπ_deg f hPlam
        have hπg_deg : (π g).natDegree = n := hπ_deg g hQlam
        have hadj : Algebra.adjoin F ({π f, π g} : Set F[X]) = ⊤ := by
          rw [eq_top_iff]
          suffices hall : ∀ p : F[X], p ∈ Algebra.adjoin F ({π f, π g} : Set F[X]) from
            fun p _ ↦ hall p
          have hX_mem : Polynomial.X ∈ Algebra.adjoin F ({π f, π g} : Set F[X]) := by
            have hmem : ∀ q : MvPolynomial (Fin 2) F,
                π (σ q) ∈ Algebra.adjoin F ({π f, π g} : Set F[X]) := fun q ↦ by
              induction q using MvPolynomial.induction_on with
              | C r =>
                rw [algEquiv_C, ← algebraMap_eq, AlgHom.commutes]
                exact Subalgebra.algebraMap_mem _ r
              | add a b ha hb =>
                rw [map_add, map_add]; exact Subalgebra.add_mem _ ha hb
              | mul_X a i ha =>
                rw [map_mul, map_mul]
                refine Subalgebra.mul_mem _ ha ?_
                fin_cases i
                · change π f ∈ _
                  exact Algebra.subset_adjoin (Set.mem_insert (π f) {π g})
                · change π g ∈ _
                  exact Algebra.subset_adjoin
                    (Set.mem_insert_of_mem (π f) (Set.mem_singleton (π g)))
            have h0 := hmem (σ.symm (X 0))
            rw [σ.apply_symm_apply] at h0
            simpa [π] using h0
          intro p
          induction p using Polynomial.induction_on' with
          | add a b ha hb => exact Subalgebra.add_mem _ ha hb
          | monomial j r =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
              (Subalgebra.pow_mem _ hX_mem j)
        -- By Abhyankar–Moh–Suzuki degree divisibility, `m ∣ n ∨ n ∣ m`.
        have hdvd : m ∣ n ∨ n ∣ m := by
          have := Polynomial.PlaneEpimorphism.exists_dvd_natDegree_of_adjoin_eq_top
            (by omega : 0 < (π f).natDegree) (by omega : 0 < (π g).natDegree) hadj
          rwa [hπf_deg, hπg_deg] at this
        -- Top homogeneous component of `jacobian f g` vanishes.
        have hJ_hom : jacobian Fm Gn = 0 := by
          obtain ⟨u, _, huJ⟩ := exists_jacobian_eq_C_ne_zero σ
          have h0 : homogeneousComponent ((m - 1) + (n - 1)) (jacobian f g) = 0 := by
            rw [huJ]
            exact homogeneousComponent_eq_zero ((m - 1) + (n - 1)) (C u)
              (by rw [totalDegree_C]; omega)
          have hcomp : homogeneousComponent ((m - 1) + (n - 1)) (jacobian f g) =
              jacobian Fm Gn := by
            simp only [jacobian, map_sub]
            rw [homogeneousComponent_mul_top (totalDegree_pderiv_le f 0)
                (totalDegree_pderiv_le g 1),
              homogeneousComponent_mul_top (totalDegree_pderiv_le f 1)
                (totalDegree_pderiv_le g 0),
              homogeneousComponent_pderiv f hm1 0, homogeneousComponent_pderiv g hn1 1,
              homogeneousComponent_pderiv f hm1 1, homogeneousComponent_pderiv g hn1 0]
          rw [← hcomp, h0]
        -- Reduction step when `d₂ ∣ d₁`.
        have hreduce : ∀ (τ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F),
            (τ (X 0)).totalDegree + (τ (X 1)).totalDegree ≤ N →
            2 ≤ (τ (X 0)).totalDegree → 2 ≤ (τ (X 1)).totalDegree →
            (τ (X 1)).totalDegree ∣ (τ (X 0)).totalDegree →
            jacobian (homogeneousComponent (τ (X 0)).totalDegree (τ (X 0)))
              (homogeneousComponent (τ (X 1)).totalDegree (τ (X 1))) = 0 →
            τ ∈ affineSubgroup (Fin 2) F ⊔ jonquieresSubgroup F := by
          intro τ hτN hm'2 hn'2 hdiv hJ'
          set f' := τ (X 0)
          set g' := τ (X 1)
          set m' := f'.totalDegree
          set n' := g'.totalDegree
          obtain ⟨k, hk_eq⟩ := hdiv
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; omega
          have hg'0 : g' ≠ 0 := fun h0 ↦ by simp [n', h0] at hn'2
          obtain ⟨c, hc⟩ := eq_C_mul_pow_of_jacobian_eq_zero
            (homogeneousComponent_isHomogeneous m' f')
            (homogeneousComponent_isHomogeneous n' g')
            (homogeneousComponent_totalDegree_ne_zero hg'0)
            (by omega) hk1 (by rw [hk_eq, mul_comm]) hJ'
          let elem := elementaryAut (0 : Fin 2) 1 (-(C c * X 1 ^ k)) (by
            have hmem : (C c * X (1 : Fin 2) ^ k : MvPolynomial (Fin 2) F) =
                Polynomial.aeval (X 1) (Polynomial.C c * Polynomial.X ^ k) := by
              simp [algebraMap_eq]
            rw [hmem, ← map_neg]
            exact aeval_X_one_mem_adjoin_compl_zero _)
          have helem_J : elem ∈ jonquieresSubgroup F :=
            elementaryAut_zero_mem_jonquieresSubgroup _ _ _
          have h0_eq : (τ * elem) (X 0) = f' - C c * g' ^ k := by
            change τ (elem (X 0)) = _
            rw [elementaryAut_apply_X_self]
            simp only [Units.val_one, C_1, one_mul, ← sub_eq_add_neg, map_sub, map_mul, map_pow,
              algEquiv_C]
            rfl
          have h1_eq : (τ * elem) (X 1) = g' := by
            change τ (elem (X 1)) = _
            rw [elementaryAut_apply_X_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
          have hdeg_lt : ((τ * elem) (X 0)).totalDegree < m' := by
            rw [h0_eq]
            have hsub_le : (f' - C c * g' ^ k).totalDegree ≤ m' := by
              refine le_trans (totalDegree_sub _ _) (max_le le_rfl ?_)
              refine le_trans (totalDegree_mul _ _) ?_
              rw [totalDegree_C, zero_add]
              exact le_trans (totalDegree_pow g' k) (by rw [hk_eq, mul_comm])
            refine lt_of_le_of_ne hsub_le fun heq ↦ ?_
            have hne : f' - C c * g' ^ k ≠ 0 := fun h0 ↦ by simp [h0] at heq; omega
            have htop_ne := homogeneousComponent_totalDegree_ne_zero hne
            rw [heq, map_sub, homogeneousComponent_C_mul,
              show m' = k * n' by rw [hk_eq, mul_comm],
              homogeneousComponent_pow_top (le_refl n') k, ← show m' = k * n' by
                rw [hk_eq, mul_comm], ← hc, sub_self] at htop_ne
            exact htop_ne rfl
          have hsum_lt : ((τ * elem) (X 0)).totalDegree + ((τ * elem) (X 1)).totalDegree < N := by
            rw [h1_eq]; omega
          have hmem := ih _ hsum_lt (τ * elem) le_rfl
          have hτ_eq : τ = (τ * elem) * elem⁻¹ := by group
          rw [hτ_eq]
          exact Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (Subgroup.mem_sup_right helem_J))
        rcases hdvd with hmn_dvd | hnm_dvd
        · let sw := swapAut (R := F) (0 : Fin 2) 1
          have hsw0 : (σ * sw) (X 0) = g := by
            change σ (sw (X 0)) = g; rw [swapAut_X_left]
          have hsw1 : (σ * sw) (X 1) = f := by
            change σ (sw (X 1)) = f; rw [swapAut_X_right]
          have hJ_sw : jacobian Gn Fm = 0 := by
            have : jacobian Gn Fm = -jacobian Fm Gn := by simp only [jacobian]; ring
            rw [this, hJ_hom, neg_zero]
          have hmem := hreduce (σ * sw) (by rw [hsw0, hsw1]; omega)
            (by rw [hsw0]; exact hn2) (by rw [hsw1]; exact hm2)
            (by rw [hsw0, hsw1]; exact hmn_dvd) (by rw [hsw0, hsw1]; exact hJ_sw)
          have hσ_eq : σ = (σ * sw) * sw⁻¹ := by group
          rw [hσ_eq]
          exact Subgroup.mul_mem _ hmem
            (Subgroup.inv_mem _ (Subgroup.mem_sup_left (swapAut_mem_affineSubgroup (R := F) 0 1)))
        · exact hreduce σ hN hm2 hn2 hnm_dvd hJ_hom

/-- **Jung's Theorem (Tame Formulation)**: Every `F`-algebra automorphism of `F[X_0, X_1]` over a
characteristic-zero field `F` is tame. -/
theorem tameSubgroup_fin_two_eq_top [CharZero F] :
    tameSubgroup (Fin 2) F = ⊤ := by
  rw [eq_top_iff, ← affineSubgroup_sup_jonquieresSubgroup_eq_top (F := F)]
  exact sup_le affineSubgroup_le_tameSubgroup jonquieresSubgroup_le_tameSubgroup

end JungTheorem

end MvPolynomial.PlaneAutomorphism
