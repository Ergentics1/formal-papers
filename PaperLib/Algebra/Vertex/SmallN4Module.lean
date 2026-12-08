module

public import PaperLib.Algebra.LieSuperalgebra.IrreducibleQuotient
public import PaperLib.Algebra.Vertex.SmallN4Superconformal
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerchModular

/-!
# Highest-Weight Modules, Characters, and Denominators of the Small $N=4$ Superconformal Algebra

Equips `SmallN4SCA K σ` (in both the Neveu--Schwarz `.NS` and Ramond `.R` sectors) with its
canonical `SuperTriangularDecomposition`, parameterizes irreducible highest-weight quotients
`SmallN4Irred K σ c h s p₀` by central charge `c`, conformal weight `h`, $J_0$-charge `s`, and
vacuum parity `p₀`, establishes classification `(c₁, h₁, s₁, p₁) = (c₂, h₂, s₂, p₂)`,
defines normalized `(±)` characters `smallN4Char` over `ℂ` and evaluates them on the trivial
module `(0, 0, 0, p₀)`, and defines Wakimoto's $N=4$ denominators `smallN4Denom` together with
their theta-quotient forms, modular $S$- and $T$-transformations, $z + 1/2$ half-period shift, and
nonvanishing on `InSmallN4Strip`.

## Main definitions

- `PaperLib.Algebra.Vertex.SmallN4.smallN4H`, `PaperLib.Algebra.Vertex.SmallN4.smallN4NNeg`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4NPos`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4GradingElem`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Triangular`: triangular decomposition of `SmallN4SCA K σ`.
- `PaperLib.Algebra.Vertex.SmallN4.smallN4Weight`,
  `PaperLib.Algebra.Vertex.SmallN4.SmallN4Irred`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4IrredGrading`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4WeightVal`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Char`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom`,
  `PaperLib.Algebra.Vertex.SmallN4.InSmallN4Strip`: highest-weight modules, normalized
  characters, and Wakimoto's $N=4$ denominators.

## Main results

- `PaperLib.Algebra.Vertex.SmallN4.nonempty_smallN4Irred_equiv_iff`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4IrredParityShiftEquiv`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Char_irred_zero`: classification and trivial-module
  character evaluation.
- `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom_eq_theta_quot`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom_S_transform`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom_T_transform`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom_add_half`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Denom_ne_zero_of_inSmallN4Strip`: theta-quotient
  forms, modular/shift identities, and strip nonvanishing.

## References

- T. Eguchi and A. Taormina, *On the unitary representations of $N=2$ and $N=4$ superconformal
  algebras*, Phys. Lett. B **210** (1988), 125--132.
- V. G. Kac and M. Wakimoto, *Quantum reduction and representation theory of superconformal
  algebras*, Adv. Math. **185** (2004), 400--458.
-/

public section

namespace PaperLib.Algebra.Vertex.SmallN4

open Superalgebra LieSuperalgebra Complex ModularForm
open scoped DirectSum Real ModularForm

/-! ### 1. Adjoint Weight Eigenspaces and Triangular Decomposition -/

section TriangularDecomposition

variable (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K]

/-- Action of `ad(L₀)` on any mode generator `gen g` scales by `(confDeg σ g : K)`. -/
theorem bracket_L0_gen (g : SmallN4Gen) :
    bracket (smallN4Grading K σ) (gen (.L 0) : SmallN4SCA K σ) (gen g) =
      (confDeg σ g : K) • gen g := by
  cases g <;> simp [neg_smul]

/-- Action of `ad(J⁰₀)` on any mode generator `gen g` scales by `(jChargeDeg g : K)`. -/
theorem bracket_J0_gen (g : SmallN4Gen) :
    bracket (smallN4Grading K σ) (gen (.J0 0) : SmallN4SCA K σ) (gen g) =
      (jChargeDeg g : K) • gen g := by
  cases g <;> simp [neg_smul]

/-- Regular Cartan grading element `h₀ = -6 L₀ + J⁰₀` of `SmallN4SCA K σ`. -/
noncomputable def smallN4GradingElem : SmallN4SCA K σ :=
  -(6 : K) • gen (.L 0) + gen (.J0 0)

omit [CharZero K] in
theorem smallN4GradingElem_def :
    smallN4GradingElem K σ = -(6 : K) • gen (.L 0) + gen (.J0 0) := (rfl)

omit [CharZero K] in
theorem smallN4GradingElem_mem_zero : smallN4GradingElem K σ ∈ smallN4Grading K σ 0 := by
  have hL : (gen (.L 0) : SmallN4SCA K σ) ∈ smallN4Grading K σ 0 :=
    SmallN4Gen.parity_L 0 ▸ gen_mem_smallN4Grading (.L 0)
  have hJ : (gen (.J0 0) : SmallN4SCA K σ) ∈ smallN4Grading K σ 0 :=
    SmallN4Gen.parity_J0 0 ▸ gen_mem_smallN4Grading (.J0 0)
  rw [smallN4GradingElem_def]
  exact add_mem ((smallN4Grading K σ 0).smul_mem (-6) hL) hJ

/-- Action of `ad(h₀)` on any mode generator `gen g` scales by `(adWeight σ g : K)`. -/
theorem bracket_gradingElem_gen (g : SmallN4Gen) :
    bracket (smallN4Grading K σ) (smallN4GradingElem K σ) (gen g) =
      (adWeight σ g : K) • gen g := by
  rw [smallN4GradingElem_def, map_add, LinearMap.add_apply, neg_smul, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, bracket_L0_gen, bracket_J0_gen, smul_smul,
    ← neg_smul, ← add_smul]
  congr 1
  have hq := congrArg (Rat.cast (K := K)) (adWeight_eq_six_confDeg_add_jChargeDeg σ g)
  push_cast at hq
  linear_combination -hq

/-- Coordinate-wise action of `ad(h₀)`: the `g`-th coefficient of `[h₀, x]` is
`(adWeight σ g : K) * x.toFinsupp g`. -/
theorem toFinsupp_bracket_gradingElem (x : SmallN4SCA K σ) (g : SmallN4Gen) :
    (bracket (smallN4Grading K σ) (smallN4GradingElem K σ) x).toFinsupp g =
      (adWeight σ g : K) * x.toFinsupp g := by
  classical
  let toF : SmallN4SCA K σ →ₗ[K] (SmallN4Gen →₀ K) := (SmallN4SCA.equivFinsupp K σ).toLinearMap
  have htoF : ∀ y : SmallN4SCA K σ, y.toFinsupp = toF y := fun y ↦
    (SmallN4SCA.equivFinsupp_apply K σ y).symm
  have happ : ∀ (s : Finset SmallN4Gen) (f : SmallN4Gen → SmallN4Gen →₀ K),
      (∑ a ∈ s, f a) g = ∑ a ∈ s, f a g := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [htoF]
  conv_lhs => rw [x.eq_sum_gen, Finsupp.sum, map_sum, map_sum]
  rw [happ]
  have hterm : ∀ b ∈ x.toFinsupp.support,
      toF (bracket (smallN4Grading K σ) (smallN4GradingElem K σ) (x.toFinsupp b • gen b)) g =
        if b = g then (adWeight σ g : K) * x.toFinsupp g else 0 := fun b _ ↦ by
    rw [map_smul, bracket_gradingElem_gen, smul_smul, map_smul, ← htoF]
    simp only [toFinsupp_gen, Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with hbg
    · subst hbg; ring
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hg
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hg, mul_zero]

/-- A mode generator has `adWeight σ g = 0` if and only if `g ∈ {.C, .L 0, .J0 0}`. -/
theorem adWeight_eq_zero_iff (g : SmallN4Gen) :
    adWeight σ g = 0 ↔ g = .C ∨ g = .L 0 ∨ g = .J0 0 := by
  cases σ <;> cases g <;> simp <;> omega

/-- Mode-filtered `K`-submodule `{x | ∀ g, ¬P g → x.toFinsupp g = 0}` of `SmallN4SCA K σ`. -/
def smallN4ModeSubspace (P : SmallN4Gen → Prop) : Submodule K (SmallN4SCA K σ) where
  carrier := {x | ∀ g : SmallN4Gen, ¬P g → x.toFinsupp g = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy g hg := by simp [hx g hg, hy g hg]
  smul_mem' _ _ hx g hg := by simp [hx g hg]

omit [CharZero K] in
theorem mem_smallN4ModeSubspace_iff {P : SmallN4Gen → Prop}
    {x : SmallN4SCA K σ} :
    x ∈ smallN4ModeSubspace K σ P ↔ ∀ g : SmallN4Gen, ¬P g → x.toFinsupp g = 0 := Iff.rfl

omit [CharZero K] in
private lemma proj_toFinsupp_apply (i : ZMod 2) (x : SmallN4SCA K σ) (g : SmallN4Gen) :
    (proj (smallN4Grading K σ) i x).toFinsupp g =
      if g.parity = i then x.toFinsupp g else 0 := by
  have hsum : (proj (smallN4Grading K σ) 0 x).toFinsupp g +
      (proj (smallN4Grading K σ) 1 x).toFinsupp g = x.toFinsupp g := by
    rw [← Finsupp.add_apply, ← toFinsupp_add, proj_zero_add_proj_one]
  have h0 := mem_smallN4Grading_iff.mp (proj_mem (smallN4Grading K σ) 0 x) g
  have h1 := mem_smallN4Grading_iff.mp (proj_mem (smallN4Grading K σ) 1 x) g
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one g.parity with hp | hp
  · simp only [hp, ↓reduceIte]; rw [h1 (by rw [hp]; decide), add_zero] at hsum; exact hsum
  · simp only [hp, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]; exact h0 (by rw [hp]; decide)
  · simp only [hp, (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte]; exact h1 (by rw [hp]; decide)
  · simp only [hp, ↓reduceIte]; rw [h0 (by rw [hp]; decide), zero_add] at hsum; exact hsum

omit [CharZero K] in
private lemma isGradedSubmodule_smallN4ModeSubspace (P : SmallN4Gen → Prop) :
    IsGradedSubmodule (smallN4Grading K σ) (smallN4ModeSubspace K σ P) := fun i x hx g hg ↦ by
  rw [proj_toFinsupp_apply]
  split_ifs
  · exact hx g hg
  · rfl

private lemma adWeight_genBracket_support (g₁ g₂ g : SmallN4Gen)
    (hg : (bracket (smallN4Grading K σ) (gen g₁ : SmallN4SCA K σ) (gen g₂)).toFinsupp g ≠ 0) :
    adWeight σ g = adWeight σ g₁ + adWeight σ g₂ := by
  set z := bracket (smallN4Grading K σ) (gen g₁ : SmallN4SCA K σ) (gen g₂)
  have hjac := LieSuperalgebra.bracket_jacobi (R := K) (ℒ := smallN4Grading K σ) (gen g₂)
    (smallN4GradingElem_mem_zero K σ) (gen_mem_smallN4Grading g₁)
  rw [koszulSign_zero_left, one_smul, bracket_gradingElem_gen, bracket_gradingElem_gen,
    map_smul, LinearMap.smul_apply, map_smul, ← add_smul] at hjac
  have hcoord := toFinsupp_bracket_gradingElem K σ z g
  rw [hjac, toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  have heq : ((adWeight σ g : K) - ((adWeight σ g₁ : K) + (adWeight σ g₂ : K))) *
      z.toFinsupp g = 0 := by linear_combination -hcoord
  have hcast : (adWeight σ g : K) = ((adWeight σ g₁ + adWeight σ g₂ : ℤ) : K) := by
    rw [Int.cast_add]
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hg)
  exact Int.cast_injective hcast

private lemma smallN4ModeSubspace_bracket {P₁ P₂ Q : SmallN4Gen → Prop}
    (hadd : ∀ g₁ g₂ g, P₁ g₁ → P₂ g₂ → adWeight σ g = adWeight σ g₁ + adWeight σ g₂ → Q g)
    {x y : SmallN4SCA K σ} (hx : x ∈ smallN4ModeSubspace K σ P₁)
    (hy : y ∈ smallN4ModeSubspace K σ P₂) :
    bracket (smallN4Grading K σ) x y ∈ smallN4ModeSubspace K σ Q := by
  have hgen : ∀ g₁ g₂, P₁ g₁ → P₂ g₂ →
      bracket (smallN4Grading K σ) (gen g₁ : SmallN4SCA K σ) (gen g₂) ∈
        smallN4ModeSubspace K σ Q := fun g₁ g₂ h1 h2 g hgQ ↦ by
    by_contra hne
    exact hgQ (hadd g₁ g₂ g h1 h2 (adWeight_genBracket_support K σ g₁ g₂ g hne))
  rw [y.eq_sum_gen, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun g₂ hg₂ ↦ ?_
  rw [x.eq_sum_gen, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun g₁ hg₁ ↦ ?_
  have hp1 : P₁ g₁ := by
    by_contra hnp; exact Finsupp.mem_support_iff.mp hg₁ (hx g₁ hnp)
  have hp2 : P₂ g₂ := by
    by_contra hnp; exact Finsupp.mem_support_iff.mp hg₂ (hy g₂ hnp)
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hgen g₁ g₂ hp1 hp2))

/-- Cartan subalgebra `H = span {C, L₀, J⁰₀}` of `SmallN4SCA K σ`. -/
def smallN4H : Submodule K (SmallN4SCA K σ) :=
  smallN4ModeSubspace K σ fun g ↦ adWeight σ g = 0

/-- Creation nilradical `N⁻ = {x | adWeight < 0}` of `SmallN4SCA K σ`. -/
def smallN4NNeg : Submodule K (SmallN4SCA K σ) :=
  smallN4ModeSubspace K σ fun g ↦ adWeight σ g < 0

/-- Annihilation nilradical `N⁺ = {x | adWeight > 0}` of `SmallN4SCA K σ`. -/
def smallN4NPos : Submodule K (SmallN4SCA K σ) :=
  smallN4ModeSubspace K σ fun g ↦ 0 < adWeight σ g

omit [CharZero K] in
theorem gen_C_mem_smallN4H : (gen .C : SmallN4SCA K σ) ∈ smallN4H K σ := fun g hg ↦ by
  classical
  rw [toFinsupp_gen, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact False.elim (hg (by simp))
  · rfl

omit [CharZero K] in
theorem gen_L0_mem_smallN4H : (gen (.L 0) : SmallN4SCA K σ) ∈ smallN4H K σ := fun g hg ↦ by
  classical
  rw [toFinsupp_gen, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact False.elim (hg (by simp))
  · rfl

omit [CharZero K] in
theorem gen_J0_mem_smallN4H : (gen (.J0 0) : SmallN4SCA K σ) ∈ smallN4H K σ := fun g hg ↦ by
  classical
  rw [toFinsupp_gen, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact False.elim (hg (by simp))
  · rfl

omit [CharZero K] in
theorem smallN4GradingElem_mem_H : smallN4GradingElem K σ ∈ smallN4H K σ := by
  rw [smallN4GradingElem_def]
  exact add_mem ((smallN4H K σ).smul_mem (-6) (gen_L0_mem_smallN4H K σ))
    (gen_J0_mem_smallN4H K σ)

omit [CharZero K] in
theorem eq_comb_of_mem_smallN4H {x : SmallN4SCA K σ} (hx : x ∈ smallN4H K σ) :
    x = x.toFinsupp .C • gen .C + x.toFinsupp (.L 0) • gen (.L 0) +
      x.toFinsupp (.J0 0) • gen (.J0 0) := by
  ext g
  simp only [toFinsupp_add, toFinsupp_smul, toFinsupp_gen, Finsupp.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hg : adWeight σ g = 0
  · rcases (adWeight_eq_zero_iff σ g).mp hg with rfl | rfl | rfl <;>
      classical simp
  · rw [hx g hg]
    have h1 : g ≠ .C := fun h ↦ hg (h ▸ by simp)
    have h2 : g ≠ .L 0 := fun h ↦ hg (h ▸ by simp)
    have h3 : g ≠ .J0 0 := fun h ↦ hg (h ▸ by simp)
    classical simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- Canonical triangular decomposition of `SmallN4SCA K σ` for any characteristic-zero field `K`
and sector `σ ∈ {.NS, .R}`. -/
noncomputable def smallN4Triangular :
    SuperTriangularDecomposition K (SmallN4SCA K σ) (smallN4Grading K σ) where
  H := smallN4H K σ
  nNeg := smallN4NNeg K σ
  nPos := smallN4NPos K σ
  H_even := fun x hx ↦ mem_smallN4Grading_iff.mpr fun g hg ↦ hx g fun hw ↦ by
    rcases (adWeight_eq_zero_iff σ g).mp hw with rfl | rfl | rfl <;> simp at hg
  H_abelian := fun x hx y hy ↦ by
    rw [eq_comb_of_mem_smallN4H K σ hx, eq_comb_of_mem_smallN4H K σ hy]
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  nNeg_graded := isGradedSubmodule_smallN4ModeSubspace K σ _
  nNeg_sub := fun _ hx _ hy ↦
    smallN4ModeSubspace_bracket K σ (fun _ _ _ h1 h2 hw ↦ by omega) hx hy
  nPos_graded := isGradedSubmodule_smallN4ModeSubspace K σ _
  nPos_sub := fun _ hx _ hy ↦
    smallN4ModeSubspace_bracket K σ (fun _ _ _ h1 h2 hw ↦ by omega) hx hy
  borel_mul := fun _ hh _ hn ↦
    smallN4ModeSubspace_bracket K σ (fun _ _ _ h1 h2 hw ↦ by omega) hh hn
  H_inf_nPos := eq_bot_iff.mpr fun x ⟨hH, hP⟩ ↦ by
    rw [Submodule.mem_bot]
    ext g
    by_cases hw : adWeight σ g = 0
    · exact hP g (by omega)
    · exact hH g hw
  isCompl := by
    refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hN, hB⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
    · rw [Submodule.mem_bot]
      obtain ⟨h, hh, p, hp, rfl⟩ := Submodule.mem_sup.mp hB
      ext g
      simp only [toFinsupp_add, toFinsupp_zero, Finsupp.add_apply, Finsupp.zero_apply]
      by_cases hw : adWeight σ g < 0
      · rw [hh g (by omega), hp g (by omega), add_zero]
      · exact hN g hw
    · classical
      let xNeg : SmallN4SCA K σ := ⟨x.toFinsupp.filter fun g ↦ adWeight σ g < 0⟩
      let xH : SmallN4SCA K σ := ⟨x.toFinsupp.filter fun g ↦ adWeight σ g = 0⟩
      let xPos : SmallN4SCA K σ := ⟨x.toFinsupp.filter fun g ↦ 0 < adWeight σ g⟩
      have hNeg : xNeg ∈ smallN4NNeg K σ := fun g hg ↦ by simp [xNeg, hg]
      have hH : xH ∈ smallN4H K σ := fun g hg ↦ by simp [xH, hg]
      have hPos : xPos ∈ smallN4NPos K σ := fun g hg ↦ by simp [xPos, hg]
      have hsum : x = xNeg + (xH + xPos) := by
        ext g
        simp only [toFinsupp_add, Finsupp.add_apply, xNeg, xH, xPos, Finsupp.filter_apply]
        rcases lt_trichotomy (adWeight σ g) 0 with hlt | heq | hgt
        · simp [hlt, show adWeight σ g ≠ 0 by omega, show ¬(0 < adWeight σ g) by omega]
        · simp [heq]
        · simp [hgt, show ¬(adWeight σ g < 0) by omega, show adWeight σ g ≠ 0 by omega]
      rw [hsum]
      exact Submodule.add_mem_sup hNeg (Submodule.add_mem_sup hH hPos)
  gradingElem := ⟨smallN4GradingElem K σ, smallN4GradingElem_mem_H K σ⟩
  nNeg_graded_by_elem := fun x hx ↦ by
    rw [x.eq_sum_gen, Finsupp.sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hw : adWeight σ g < 0 := by
      by_contra hnw; exact Finsupp.mem_support_iff.mp hg (hx g hnw)
    let k : ℕ+ := ⟨(-adWeight σ g).toNat, by omega⟩
    have hk : (adWeight σ g : K) = -((k : ℕ) : K) := by
      have hkZ : adWeight σ g = -((k : ℕ) : ℤ) := by simp [k]; omega
      exact_mod_cast hkZ
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k ?_)
    rw [Module.End.mem_eigenspace_iff]
    change bracket (smallN4Grading K σ) (smallN4GradingElem K σ) (gen g) = -((k : ℕ) : K) • gen g
    rw [bracket_gradingElem_gen, hk]

theorem gen_C_mem_triangularH : (gen .C : SmallN4SCA K σ) ∈ (smallN4Triangular K σ).H :=
  gen_C_mem_smallN4H K σ

theorem gen_L0_mem_triangularH : (gen (.L 0) : SmallN4SCA K σ) ∈ (smallN4Triangular K σ).H :=
  gen_L0_mem_smallN4H K σ

theorem gen_J0_mem_triangularH : (gen (.J0 0) : SmallN4SCA K σ) ∈ (smallN4Triangular K σ).H :=
  gen_J0_mem_smallN4H K σ

end TriangularDecomposition

/-! ### 2. Highest-Weight Parameterization `(c, h, s, p₀)` and Classification -/

section HighestWeightModules

variable (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K]

/-- Linear weight functional on `smallN4Triangular.H` sending `(C, L₀, J⁰₀) ↦ (c, h, s)`. -/
def smallN4Weight (c h s : K) : ↥(smallN4Triangular K σ).H →ₗ[K] K where
  toFun u := c * u.1.toFinsupp .C + h * u.1.toFinsupp (.L 0) + s * u.1.toFinsupp (.J0 0)
  map_add' u v := by simp only [Submodule.coe_add, toFinsupp_add, Finsupp.add_apply]; ring
  map_smul' r u := by
    simp only [SetLike.val_smul, toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem smallN4Weight_apply (c h s : K) (u : ↥(smallN4Triangular K σ).H) :
    smallN4Weight K σ c h s u =
      c * u.1.toFinsupp .C + h * u.1.toFinsupp (.L 0) + s * u.1.toFinsupp (.J0 0) := (rfl)

@[simp, grind =] theorem smallN4Weight_apply_C (c h s : K) :
    smallN4Weight K σ c h s ⟨gen .C, gen_C_mem_triangularH K σ⟩ = c := by
  classical simp [smallN4Weight]

@[simp, grind =] theorem smallN4Weight_apply_L0 (c h s : K) :
    smallN4Weight K σ c h s ⟨gen (.L 0), gen_L0_mem_triangularH K σ⟩ = h := by
  classical simp [smallN4Weight]

@[simp, grind =] theorem smallN4Weight_apply_J0 (c h s : K) :
    smallN4Weight K σ c h s ⟨gen (.J0 0), gen_J0_mem_triangularH K σ⟩ = s := by
  classical simp [smallN4Weight]

@[simp, grind =] theorem smallN4Weight_zero : smallN4Weight K σ 0 0 0 = 0 := by
  ext u; simp [smallN4Weight]

/-- Every linear functional on `smallN4Triangular.H` has the form `smallN4Weight K σ c h s`. -/
theorem eq_smallN4Weight (mu : ↥(smallN4Triangular K σ).H →ₗ[K] K) :
    mu = smallN4Weight K σ (mu ⟨gen .C, gen_C_mem_triangularH K σ⟩)
      (mu ⟨gen (.L 0), gen_L0_mem_triangularH K σ⟩)
      (mu ⟨gen (.J0 0), gen_J0_mem_triangularH K σ⟩) := by
  ext u
  have hu : u = u.1.toFinsupp .C • ⟨gen .C, gen_C_mem_triangularH K σ⟩ +
      u.1.toFinsupp (.L 0) • ⟨gen (.L 0), gen_L0_mem_triangularH K σ⟩ +
      u.1.toFinsupp (.J0 0) • ⟨gen (.J0 0), gen_J0_mem_triangularH K σ⟩ :=
    Subtype.ext (eq_comb_of_mem_smallN4H K σ u.2)
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, smul_eq_mul, smallN4Weight_apply]
  ring

/-- Injectivity of `smallN4Weight K σ` in `(c, h, s)`. -/
@[simp] theorem smallN4Weight_inj {c₁ h₁ s₁ c₂ h₂ s₂ : K} :
    smallN4Weight K σ c₁ h₁ s₁ = smallN4Weight K σ c₂ h₂ s₂ ↔
      c₁ = c₂ ∧ h₁ = h₂ ∧ s₁ = s₂ := by
  constructor
  · intro heq
    have hc := DFunLike.congr_fun heq ⟨gen .C, gen_C_mem_triangularH K σ⟩
    have hh := DFunLike.congr_fun heq ⟨gen (.L 0), gen_L0_mem_triangularH K σ⟩
    have hs := DFunLike.congr_fun heq ⟨gen (.J0 0), gen_J0_mem_triangularH K σ⟩
    simp only [smallN4Weight_apply_C, smallN4Weight_apply_L0, smallN4Weight_apply_J0] at hc hh hs
    exact ⟨hc, hh, hs⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Irreducible highest-weight module `L(c, h, s; p₀)` of `SmallN4SCA K σ`. -/
noncomputable abbrev SmallN4Irred (c h s : K) (p₀ : ZMod 2) :=
  SuperIrreducibleQuotient (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

/-- Canonical `ZMod 2`-grading on `SmallN4Irred K σ c h s p₀`. -/
@[expose] noncomputable def smallN4IrredGrading (c h s : K) (p₀ : ZMod 2) :
    ZMod 2 → Submodule K (SmallN4Irred K σ c h s p₀) :=
  superIrreducibleGrading (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

theorem smallN4IrredGrading_def (c h s : K) (p₀ : ZMod 2) :
    smallN4IrredGrading K σ c h s p₀ =
      superIrreducibleGrading (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀ := (rfl)

noncomputable instance instDecompositionSmallN4IrredGrading (c h s : K) (p₀ : ZMod 2) :
    DirectSum.Decomposition (smallN4IrredGrading K σ c h s p₀) :=
  instDecompositionSuperIrreducibleGrading (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

noncomputable instance instLieSupermoduleSmallN4IrredGrading (c h s : K) (p₀ : ZMod 2) :
    GradedLieSupermodule K (smallN4Grading K σ) (smallN4IrredGrading K σ c h s p₀) :=
  instLieSupermoduleSuperIrreducibleGrading (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

instance instIsIrreducibleSmallN4IrredGrading (c h s : K) (p₀ : ZMod 2) :
    GradedLieSupermodule.IsIrreducible K (smallN4Grading K σ) (smallN4IrredGrading K σ c h s p₀) :=
  instIsIrreducibleSuperIrreducibleQuotient (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

/-- Two irreducible highest-weight `SmallN4SCA` modules are isomorphic if and only if their
central charges, conformal weights, $J_0$-charges, and vacuum parities all coincide. -/
theorem nonempty_smallN4Irred_equiv_iff (c₁ h₁ s₁ c₂ h₂ s₂ : K) (p₁ p₂ : ZMod 2) :
    Nonempty (LieSupermoduleEquiv (smallN4Grading K σ)
      (smallN4IrredGrading K σ c₁ h₁ s₁ p₁)
      (smallN4IrredGrading K σ c₂ h₂ s₂ p₂)) ↔
      c₁ = c₂ ∧ h₁ = h₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  exact (nonempty_lieSupermoduleEquiv_iff_eq (smallN4Triangular K σ)
    (smallN4Weight K σ c₁ h₁ s₁) (smallN4Weight K σ c₂ h₂ s₂) p₁ p₂).trans
    (by rw [smallN4Weight_inj]; tauto)

/-- Canonical parity-shift isomorphism `L(c, h, s; p₀ + 1) ≃ Π L(c, h, s; p₀)` for `SmallN4SCA`. -/
noncomputable def smallN4IrredParityShiftEquiv (c h s : K) (p₀ : ZMod 2) :
    LieSupermoduleEquiv (smallN4Grading K σ)
      (smallN4IrredGrading K σ c h s (p₀ + 1))
      (parityShift (smallN4IrredGrading K σ c h s p₀)) :=
  superIrreducibleParityShiftEquiv (smallN4Triangular K σ) (smallN4Weight K σ c h s) p₀

end HighestWeightModules

/-! ### 3. Normalized `(±)` Characters and Wakimoto's $N=4$ Denominators -/

section CharactersAndDenominators

/-- Normalized Virasoro--Jacobi weight valuation
`μ ↦ exp(2πi τ (μ(L₀) - μ(C)/24) + 2πi z μ(J⁰₀))` on `smallN4Triangular.H`. -/
noncomputable def smallN4WeightVal (σ : SmallN4Sector) (τ z : ℂ)
    (mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ) : ℂ :=
  cexp (2 * π * I * τ *
      (mu ⟨gen (.L 0), gen_L0_mem_triangularH ℂ σ⟩ -
        mu ⟨gen .C, gen_C_mem_triangularH ℂ σ⟩ / 24) +
    2 * π * I * z * mu ⟨gen (.J0 0), gen_J0_mem_triangularH ℂ σ⟩)

@[simp, grind =] theorem smallN4WeightVal_zero (σ : SmallN4Sector) (τ z : ℂ) :
    smallN4WeightVal σ τ z 0 = 1 := by
  simp [smallN4WeightVal]

@[simp, grind =] theorem smallN4WeightVal_smallN4Weight (σ : SmallN4Sector) (c h s τ z : ℂ) :
    smallN4WeightVal σ τ z (smallN4Weight ℂ σ c h s) =
      cexp (2 * π * I * τ * (h - c / 24) + 2 * π * I * z * s) := by
  simp [smallN4WeightVal]

/-- Normalized `(±)` character (`sign = true` for `ch^{(+)}`, `sign = false` for `ch^{(-)}`) of a
graded `SmallN4SCA ℂ σ`-module `(M, ℳ)` at `(τ, z)`. -/
noncomputable def smallN4Char (σ : SmallN4Sector) (sign : Bool) {M : Type*} [AddCommGroup M]
    [Module ℂ M] (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ (smallN4Grading ℂ σ) ℳ] (τ z : ℂ) : ℂ :=
  signedCharacter (smallN4Triangular ℂ σ) ℳ sign (smallN4WeightVal σ τ z)

theorem smallN4Char_def (σ : SmallN4Sector) (sign : Bool) {M : Type*} [AddCommGroup M]
    [Module ℂ M] (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ (smallN4Grading ℂ σ) ℳ] (τ z : ℂ) :
    smallN4Char σ sign ℳ τ z =
      signedCharacter (smallN4Triangular ℂ σ) ℳ sign (smallN4WeightVal σ τ z) := (rfl)

theorem smallN4Char_congr {σ : SmallN4Sector} {sign : Bool} {M N : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ℳ : ZMod 2 → Submodule ℂ M} [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ (smallN4Grading ℂ σ) ℳ]
    {𝒩 : ZMod 2 → Submodule ℂ N} [DirectSum.Decomposition 𝒩]
    [GradedLieSupermodule ℂ (smallN4Grading ℂ σ) 𝒩]
    (e : LieSupermoduleEquiv (smallN4Grading ℂ σ) ℳ 𝒩) (τ z : ℂ) :
    smallN4Char σ sign ℳ τ z = smallN4Char σ sign 𝒩 τ z :=
  signedCharacter_congr (smallN4Triangular ℂ σ) ℳ e sign (smallN4WeightVal σ τ z)

theorem smallN4Char_parityShift (σ : SmallN4Sector) (sign : Bool) {M : Type*} [AddCommGroup M]
    [Module ℂ M] (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ (smallN4Grading ℂ σ) ℳ] (τ z : ℂ) :
    smallN4Char σ sign (parityShift ℳ) τ z =
      (if sign then (1 : ℂ) else -1) * smallN4Char σ sign ℳ τ z :=
  signedCharacter_parityShift (smallN4Triangular ℂ σ) ℳ sign (smallN4WeightVal σ τ z)

/-- The trivial highest-weight module `(c, h, s) = (0, 0, 0)` in either sector `.NS` or `.R` has
normalized character `1` (for `p₀ = 0` or `sign = true`) and `-1` (for `p₀ = 1, sign = false`). -/
theorem smallN4Char_irred_zero (σ : SmallN4Sector) (sign : Bool) (p₀ : ZMod 2) (τ z : ℂ) :
    smallN4Char σ sign (smallN4IrredGrading ℂ σ 0 0 0 p₀) τ z =
      if sign ∨ p₀ = 0 then 1 else -1 := by
  have haux : ∀ (mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ), mu = 0 →
      signedCharacter (smallN4Triangular ℂ σ)
        (superIrreducibleGrading (smallN4Triangular ℂ σ) mu p₀) sign
        (smallN4WeightVal σ τ z) = if sign ∨ p₀ = 0 then 1 else -1 := by
    intro mu hmu; subst hmu
    rw [signedCharacter_superIrreducible_zero, smallN4WeightVal_zero, mul_one]
  exact haux (smallN4Weight ℂ σ 0 0 0) (smallN4Weight_zero ℂ σ)

/-- Wakimoto's $N=4$ superconformal Weyl--Kac denominator
$\overset{N=4}{R}^{(\varepsilon)}_{\varepsilon'}(\tau, z)$
in sector `σ` (`.NS` corresponds to $\varepsilon' = 1/2$, `.R` to $\varepsilon' = 0$) and sign
`sign` (`true` corresponds to $(+) \leftrightarrow \varepsilon = 1/2$, `false` to
$(-) \leftrightarrow \varepsilon = 0$):
- `(.NS, true)`: $-i \eta(\tau)^3 \vartheta_{11}(\tau, 2z) / \vartheta_{00}(\tau, z)^2$
- `(.NS, false)`: $+i \eta(\tau)^3 \vartheta_{11}(\tau, 2z) / \vartheta_{01}(\tau, z)^2$
- `(.R, true)`: $-i \eta(\tau)^3 \vartheta_{11}(\tau, 2z) / \vartheta_{10}(\tau, z)^2$
- `(.R, false)`: $+i \eta(\tau)^3 \vartheta_{11}(\tau, 2z) / \vartheta_{11}(\tau, z)^2$. -/
noncomputable def smallN4Denom (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) : ℂ :=
  match σ, sign with
  | .NS, true => -I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta00 τ z ^ 2
  | .NS, false => I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta01 τ z ^ 2
  | .R, true => -I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta10 τ z ^ 2
  | .R, false => I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta11 τ z ^ 2

theorem smallN4Denom_def (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) :
    smallN4Denom σ sign τ z = match σ, sign with
      | .NS, true => -I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta00 τ z ^ 2
      | .NS, false => I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta01 τ z ^ 2
      | .R, true => -I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta10 τ z ^ 2
      | .R, false => I * η τ ^ 3 * jacobiTheta11 τ (2 * z) / jacobiTheta11 τ z ^ 2 := (rfl)

/-- Triple-theta quotient identities for all four $N=4$ denominators for $\mathrm{Im}\,\tau > 0$. -/
theorem smallN4Denom_eq_theta_quot {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (jacobiTheta00 τ z ≠ 0 →
      smallN4Denom .NS true τ z =
        -I * (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z) / jacobiTheta00 τ z) ∧
    (jacobiTheta01 τ z ≠ 0 →
      smallN4Denom .NS false τ z =
        I * (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z) / jacobiTheta01 τ z) ∧
    (jacobiTheta10 τ z ≠ 0 →
      smallN4Denom .R true τ z =
        -I * (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z) / jacobiTheta10 τ z) ∧
    (jacobiTheta11 τ z ≠ 0 →
      smallN4Denom .R false τ z =
        I * (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z) / jacobiTheta11 τ z) := by
  have hdup := eta_cube_mul_jacobiTheta11_two_mul hτ z
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;>
    simp only [smallN4Denom_def] <;>
    rw [mul_assoc _ (η τ ^ 3), hdup] <;>
    field_simp [h0]

/-- Modular $S$-transformation $(\tau, z) \mapsto (-1/\tau, z/\tau)$ for `smallN4Denom`. -/
theorem smallN4Denom_S_transform {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    smallN4Denom .NS true (-1 / τ) (z / τ) =
      -τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .NS true τ z ∧
    smallN4Denom .NS false (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .R true τ z ∧
    smallN4Denom .R true (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .NS false τ z ∧
    smallN4Denom .R false (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .R false τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h2z : (2 : ℂ) * (z / τ) = (2 * z) / τ := by ring
  have hnum := eta_cube_mul_jacobiTheta11_neg_one_div hτ (2 * z)
  have hexp4 : cexp (π * I * (2 * z) ^ 2 / τ) =
      cexp (2 * π * I * z ^ 2 / τ) * cexp (2 * π * I * z ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE0 : cexp (2 * π * I * z ^ 2 / τ) ≠ 0 := Complex.exp_ne_zero _
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  let E := cexp (2 * π * I * z ^ 2 / τ)
  let N := η τ ^ 3 * jacobiTheta11 τ (2 * z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [smallN4Denom_def, h2z]
    rw [mul_assoc (-I), hnum, jacobiTheta00_sq_neg_one_div hτ z, hexp4]
    have hc : -I * (I * τ ^ 2 * (E * E) * N) / (-I * τ * E * jacobiTheta00 τ z ^ 2) =
        (-I * τ * E) * (-τ * E * (-I * η τ ^ 3 * jacobiTheta11 τ (2 * z))) /
          ((-I * τ * E) * jacobiTheta00 τ z ^ 2) := by
      congr 1; dsimp [N]; ring
    rw [hc, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hI0) hτ0) hE0),
      mul_div_assoc]
  · simp only [smallN4Denom_def, h2z]
    rw [mul_assoc I, hnum, jacobiTheta01_sq_neg_one_div hτ z, hexp4]
    have hc : I * (I * τ ^ 2 * (E * E) * N) / (-I * τ * E * jacobiTheta10 τ z ^ 2) =
        (-I * τ * E) * (τ * E * (-I * η τ ^ 3 * jacobiTheta11 τ (2 * z))) /
          ((-I * τ * E) * jacobiTheta10 τ z ^ 2) := by
      congr 1; dsimp [N]; ring
    rw [hc, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hI0) hτ0) hE0),
      mul_div_assoc]
  · simp only [smallN4Denom_def, h2z]
    rw [mul_assoc (-I), hnum, jacobiTheta10_sq_neg_one_div hτ z, hexp4]
    have hc : -I * (I * τ ^ 2 * (E * E) * N) / (-I * τ * E * jacobiTheta01 τ z ^ 2) =
        (-I * τ * E) * (τ * E * (I * η τ ^ 3 * jacobiTheta11 τ (2 * z))) /
          ((-I * τ * E) * jacobiTheta01 τ z ^ 2) := by
      congr 1; dsimp [N]; ring
    rw [hc, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hI0) hτ0) hE0),
      mul_div_assoc]
  · simp only [smallN4Denom_def, h2z]
    rw [mul_assoc I, hnum, jacobiTheta11_sq_neg_one_div hτ z, hexp4]
    have hc : I * (I * τ ^ 2 * (E * E) * N) / (I * τ * E * jacobiTheta11 τ z ^ 2) =
        (I * τ * E) * (τ * E * (I * η τ ^ 3 * jacobiTheta11 τ (2 * z))) /
          ((I * τ * E) * jacobiTheta11 τ z ^ 2) := by
      congr 1; dsimp [N]; ring
    rw [hc, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hI0 hτ0) hE0), mul_div_assoc]

/-- Modular $T$-transformation $\tau \mapsto \tau + 1$ for `smallN4Denom`. -/
theorem smallN4Denom_T_transform (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) :
    smallN4Denom σ sign (τ + 1) z =
      match σ with
      | .NS => -I * smallN4Denom .NS (!sign) τ z
      | .R => smallN4Denom .R sign τ z := by
  have heta3 : η (τ + 1) ^ 3 * jacobiTheta11 (τ + 1) (2 * z) =
      I * (η τ ^ 3 * jacobiTheta11 τ (2 * z)) := by
    rw [eta_add_one, jacobiTheta11_add_one, mul_pow]
    have hphase : cexp (π * I / 12) ^ 3 * cexp (π * I / 4) = I := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add,
        show ((3 : ℕ) : ℂ) * (π * I / 12) + π * I / 4 = ((π / 2 : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp
    calc (cexp (π * I / 12) ^ 3 * η τ ^ 3) * (cexp (π * I / 4) * jacobiTheta11 τ (2 * z))
        = (cexp (π * I / 12) ^ 3 * cexp (π * I / 4)) * (η τ ^ 3 * jacobiTheta11 τ (2 * z)) := by
            ring
      _ = I * (η τ ^ 3 * jacobiTheta11 τ (2 * z)) := by rw [hphase]
  have hsq4 : cexp (π * I / 4) ^ 2 = I := by
    rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (π * I / 4) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  cases σ <;> cases sign <;> simp only [smallN4Denom_def, Bool.not_true, Bool.not_false]
  · rw [mul_assoc I, heta3, jacobiTheta01_add_one, ← mul_div_assoc]
    congr 1; ring
  · rw [mul_assoc (-I), heta3, jacobiTheta00_add_one, ← mul_div_assoc]
    congr 1; ring
  · rw [mul_assoc I, heta3, jacobiTheta11_add_one, mul_pow, hsq4]
    rw [show I * (I * (η τ ^ 3 * jacobiTheta11 τ (2 * z))) =
      I * (I * η τ ^ 3 * jacobiTheta11 τ (2 * z)) by ring,
      mul_div_mul_left _ _ I_ne_zero]
  · rw [mul_assoc (-I), heta3, jacobiTheta10_add_one, mul_pow, hsq4]
    rw [show -I * (I * (η τ ^ 3 * jacobiTheta11 τ (2 * z))) =
      I * (-I * η τ ^ 3 * jacobiTheta11 τ (2 * z)) by ring,
      mul_div_mul_left _ _ I_ne_zero]

/-- Elliptic half-period shift $z \mapsto z + 1/2$ flips the `(±)` sign of `smallN4Denom`. -/
theorem smallN4Denom_add_half (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) :
    smallN4Denom σ sign τ (z + 1 / 2) = smallN4Denom σ (!sign) τ z := by
  have h2 : (2 : ℂ) * (z + 1 / 2) = 2 * z + 1 := by ring
  cases σ <;> cases sign <;>
    simp only [smallN4Denom_def, Bool.not_true, Bool.not_false, h2, jacobiTheta11_add_one_right,
      jacobiTheta00_add_half, jacobiTheta01_add_half, jacobiTheta10_add_half,
      jacobiTheta11_add_half] <;> ring

/-- Open horizontal convergence strip `{(τ, z) | -(Im τ)/2 < Im z < 0}` for $N=4$ superconformal
characters in both the `.NS` and `.R` sectors. -/
def InSmallN4Strip (τ z : ℂ) : Prop :=
  -(τ.im / 2) < z.im ∧ z.im < 0

theorem inSmallN4Strip_iff (τ z : ℂ) :
    InSmallN4Strip τ z ↔ -(τ.im / 2) < z.im ∧ z.im < 0 := Iff.rfl

theorem InSmallN4Strip.im_tau_pos {τ z : ℂ} (h : InSmallN4Strip τ z) : 0 < τ.im := by
  obtain ⟨h1, h2⟩ := h; linarith

private lemma notMem_lattice_of_im_bounds {τ w : ℂ} (hτ : 0 < τ.im)
    (hlo : -τ.im < w.im) (hhi : w.im < τ.im) (hne : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
    Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
    zero_mul] at hlo hhi hne
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · exact hne (by simp)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

/-- All four Mumford theta functions $\vartheta_{ab}(\tau, z)$ are nonzero on `InSmallN4Strip τ z`.
-/
theorem jacobiTheta_ne_zero_of_inSmallN4Strip {τ z : ℂ} (h : InSmallN4Strip τ z) :
    jacobiTheta00 τ z ≠ 0 ∧ jacobiTheta01 τ z ≠ 0 ∧
      jacobiTheta10 τ z ≠ 0 ∧ jacobiTheta11 τ z ≠ 0 := by
  have hτ := h.im_tau_pos
  obtain ⟨h1, h2⟩ := h
  refine ⟨jacobiTheta00_ne_zero hτ (notMem_lattice_of_im_bounds hτ
      (by simp; linarith) (by simp; linarith) (by simp; linarith)),
    jacobiTheta01_ne_zero hτ (notMem_lattice_of_im_bounds hτ
      (by simp; linarith) (by simp; linarith) (by simp; linarith)),
    jacobiTheta10_ne_zero hτ (notMem_lattice_of_im_bounds hτ
      (by simp; linarith) (by simp; linarith) (by simp; linarith)),
    jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds hτ
      (by linarith) (by linarith) (by linarith))⟩

/-- Every $N=4$ denominator `smallN4Denom σ sign τ z` is nonzero on `InSmallN4Strip τ z`. -/
theorem smallN4Denom_ne_zero_of_inSmallN4Strip (σ : SmallN4Sector) (sign : Bool)
    {τ z : ℂ} (h : InSmallN4Strip τ z) : smallN4Denom σ sign τ z ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip h
  obtain ⟨e1, e2, e3, e4⟩ := smallN4Denom_eq_theta_quot h.im_tau_pos z
  cases σ <;> cases sign
  · rw [e2 h01]
    exact div_ne_zero (mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero h00 h10) h11)) h01
  · rw [e1 h00]
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero (mul_ne_zero h01 h10) h11)) h00
  · rw [e4 h11]
    exact div_ne_zero (mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero h00 h01) h10)) h11
  · rw [e3 h10]
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero (mul_ne_zero h00 h01) h11)) h10

end CharactersAndDenominators

end PaperLib.Algebra.Vertex.SmallN4
