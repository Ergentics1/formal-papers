module

public import PaperLib.Algebra.ClusterScattering.TruncatedOperator
import Mathlib.Tactic.Ring

/-!
# Tensor-Square Operators and Bimodule Automorphism/Derivation Lemmas

This module builds the tensor-square `ℚ`-algebra `TruncOp2 B₀ L` and the bilinear
form bimodule `TruncOp12 B₀ L` over `TruncOp1 B₀ L`, proving the three unified
bimodule lemmas (`isAuto_mul`, `isAuto_exp`, `isDeriv_log`) and specializing them
to the multiplication form `mulForm B₀ L` and the Poisson bracket form
`poissonForm B₀ d L`.

## Main declarations

- `TauCeti.TruncOp2`, `TauCeti.leftOp`, `TauCeti.rightOp`, `TauCeti.commute_leftOp_rightOp`,
  `TauCeti.leftOp_pow_mul_rightOp_pow_eq_zero`: truncated weight-0 tensor-square operator algebra
  and commuting left/right tensor embeddings.
- `TauCeti.TruncOp12`, `TauCeti.postComp`, `TauCeti.preComp`, `TauCeti.postComp_mul`,
  `TauCeti.preComp_mul`, `TauCeti.postComp_preComp`: truncated weight-0 bilinear form bimodule and
  its left/right actions.
- `TauCeti.isAuto_mul`, `TauCeti.postComp_aeval`, `TauCeti.isAuto_exp`, `TauCeti.isDeriv_log`:
  unified bimodule automorphism closure, polynomial intertwining, exponential, and logarithm
  lemmas.
- `TauCeti.mulForm`, `TauCeti.poissonForm`, `TauCeti.postComp_mulForm_apply`,
  `TauCeti.postComp_poissonForm_apply`, `TauCeti.preComp_mulForm_mul_apply`,
  `TauCeti.preComp_poissonForm_mul_apply`, `TauCeti.preComp_mulForm_add_apply`,
  `TauCeti.preComp_poissonForm_add_apply`: degree-0 multiplication and Poisson bracket forms and
  their explicit action formulas.
-/

@[expose] public section

namespace TauCeti

open PaperLib.Algebra.ClusterScattering

section OperatorBimoduleSection

/-- Weight-0 formal tensor-square operators truncated at total degree `L`, representing maps
`z^{m₁} ⊗ z^{m₂} ↦ ∑_{|a|+|b| ≤ L} F(a, b, m₁, m₂) z^{m₁+p*(a)} ⊗ z^{m₂+p*(b)} t^{a+b}`. -/
@[ext]
structure TruncOp2 {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ) where
  /-- Coefficient function `F(a, b, m₁, m₂)` of `z^{m₁+p*(a)} ⊗ z^{m₂+p*(b)} t^{a+b}`. -/
  toFun : (I → ℕ) → (I → ℕ) → (I → ℤ) → (I → ℤ) → ℚ
  /-- Coefficients vanish whenever total exponent degree `expDeg a + expDeg b` exceeds `L`. -/
  zero_of_gt : ∀ a b m₁ m₂, L < expDeg a + expDeg b → toFun a b m₁ m₂ = 0

/-- Weight-0 bilinear maps `R ⊗ R → R` truncated at degree `L`, representing maps
`z^{m₁} ⊗ z^{m₂} ↦ ∑_{|n| ≤ L} Φ(n, m₁, m₂) z^{m₁+m₂+p*(n)} t^n`. -/
@[ext]
structure TruncOp12 {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ) where
  /-- Coefficient function `Φ(n, m₁, m₂)` of `z^{m₁+m₂+p*(n)} t^n`. -/
  toFun : (I → ℕ) → (I → ℤ) → (I → ℤ) → ℚ
  /-- Coefficients vanish whenever exponent degree `expDeg n` exceeds `L`. -/
  zero_of_gt : ∀ n m₁ m₂, L < expDeg n → toFun n m₁ m₂ = 0

namespace TruncOp2

variable {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}

/-- Zero operator in `TruncOp2 B₀ L`. -/
instance instZero : Zero (TruncOp2 B₀ L) :=
  ⟨⟨fun _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ rfl⟩⟩

/-- Pointwise addition of truncated tensor-square operators. -/
instance instAdd : Add (TruncOp2 B₀ L) :=
  ⟨fun F G ↦ ⟨fun a b m₁ m₂ ↦ F.toFun a b m₁ m₂ + G.toFun a b m₁ m₂,
    fun a b m₁ m₂ h ↦ by rw [F.zero_of_gt a b m₁ m₂ h, G.zero_of_gt a b m₁ m₂ h, add_zero]⟩⟩

/-- Pointwise negation of truncated tensor-square operators. -/
instance instNeg : Neg (TruncOp2 B₀ L) :=
  ⟨fun F ↦ ⟨fun a b m₁ m₂ ↦ -F.toFun a b m₁ m₂,
    fun a b m₁ m₂ h ↦ by rw [F.zero_of_gt a b m₁ m₂ h, neg_zero]⟩⟩

/-- Pointwise subtraction of truncated tensor-square operators. -/
instance instSub : Sub (TruncOp2 B₀ L) :=
  ⟨fun F G ↦ ⟨fun a b m₁ m₂ ↦ F.toFun a b m₁ m₂ - G.toFun a b m₁ m₂,
    fun a b m₁ m₂ h ↦ by rw [F.zero_of_gt a b m₁ m₂ h, G.zero_of_gt a b m₁ m₂ h, sub_zero]⟩⟩

/-- Rational scalar multiplication on `TruncOp2 B₀ L`. -/
instance instSMul : SMul ℚ (TruncOp2 B₀ L) :=
  ⟨fun q F ↦ ⟨fun a b m₁ m₂ ↦ q * F.toFun a b m₁ m₂,
    fun a b m₁ m₂ h ↦ by rw [F.zero_of_gt a b m₁ m₂ h, mul_zero]⟩⟩

/-- Identity operator in `TruncOp2 B₀ L`, supported at `(0, 0)`. -/
instance instOne : One (TruncOp2 B₀ L) :=
  ⟨⟨fun a b _ _ ↦ if a = 0 ∧ b = 0 then 1 else 0, fun a b _ _ h ↦ by
    have hne : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩; simp at h
    simp [hne]⟩⟩

/-- Composition product in `TruncOp2 B₀ L`, truncated at total degree `L`. -/
instance instMul [DecidableEq I] : Mul (TruncOp2 B₀ L) :=
  ⟨fun G F ↦ ⟨fun a b m₁ m₂ ↦
      if expDeg a + expDeg b ≤ L then
        ∑ a₁ ∈ boxFinset a, ∑ b₁ ∈ boxFinset b,
          F.toFun a₁ b₁ m₁ m₂ *
            G.toFun (a - a₁) (b - b₁)
              (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁))
      else 0,
    fun a b _ _ h ↦ by simp [not_le.mpr h]⟩⟩

@[simp] theorem zero_apply (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (0 : TruncOp2 B₀ L).toFun a b m₁ m₂ = 0 := rfl

@[simp] theorem add_apply (F G : TruncOp2 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (F + G).toFun a b m₁ m₂ = F.toFun a b m₁ m₂ + G.toFun a b m₁ m₂ := rfl

@[simp] theorem neg_apply (F : TruncOp2 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (-F).toFun a b m₁ m₂ = -F.toFun a b m₁ m₂ := rfl

@[simp] theorem sub_apply (F G : TruncOp2 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (F - G).toFun a b m₁ m₂ = F.toFun a b m₁ m₂ - G.toFun a b m₁ m₂ := rfl

@[simp] theorem smul_apply (q : ℚ) (F : TruncOp2 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (q • F).toFun a b m₁ m₂ = q * F.toFun a b m₁ m₂ := rfl

@[simp] theorem one_apply (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (1 : TruncOp2 B₀ L).toFun a b m₁ m₂ = if a = 0 ∧ b = 0 then 1 else 0 := rfl

@[simp] theorem mul_apply [DecidableEq I] (G F : TruncOp2 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (G * F).toFun a b m₁ m₂ =
      if expDeg a + expDeg b ≤ L then
        ∑ a₁ ∈ boxFinset a, ∑ b₁ ∈ boxFinset b,
          F.toFun a₁ b₁ m₁ m₂ *
            G.toFun (a - a₁) (b - b₁)
              (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁))
      else 0 := rfl

/-- Additive commutative group structure on `TruncOp2 B₀ L`. -/
instance instAddCommGroup : AddCommGroup (TruncOp2 B₀ L) where
  add_assoc F G H := by ext a b m₁ m₂; exact add_assoc _ _ _
  zero_add F := by ext a b m₁ m₂; exact zero_add _
  add_zero F := by ext a b m₁ m₂; exact add_zero _
  add_comm F G := by ext a b m₁ m₂; exact add_comm _ _
  neg_add_cancel F := by ext a b m₁ m₂; exact neg_add_cancel _
  sub_eq_add_neg F G := by ext a b m₁ m₂; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Associative ring structure on `TruncOp2 B₀ L` under operator composition. -/
instance instRing [DecidableEq I] : Ring (TruncOp2 B₀ L) where
  mul_assoc H G F := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [mul_apply, hL, ↓reduceIte]
      have hLHS : ∑ a₁ ∈ boxFinset a, ∑ b₁ ∈ boxFinset b, F.toFun a₁ b₁ m₁ m₂ *
          (if expDeg (a - a₁) + expDeg (b - b₁) ≤ L then
            ∑ a₂ ∈ boxFinset (a - a₁), ∑ b₂ ∈ boxFinset (b - b₁),
              G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
                H.toFun (a - a₁ - a₂) (b - b₁ - b₂)
                  (m₁ + pStar B₀ (toIntVec a₁) + pStar B₀ (toIntVec a₂))
                  (m₂ + pStar B₀ (toIntVec b₁) + pStar B₀ (toIntVec b₂))
          else 0) =
          ∑ a₁ ∈ boxFinset a, ∑ a₂ ∈ boxFinset (a - a₁),
            ∑ b₁ ∈ boxFinset b, ∑ b₂ ∈ boxFinset (b - b₁),
              F.toFun a₁ b₁ m₁ m₂ *
                G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
                H.toFun (a - a₁ - a₂) (b - b₁ - b₂)
                  (m₁ + pStar B₀ (toIntVec (a₁ + a₂)))
                  (m₂ + pStar B₀ (toIntVec (b₁ + b₂))) := by
        refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
        have hsub : ∀ b₁ ∈ boxFinset b, expDeg (a - a₁) + expDeg (b - b₁) ≤ L := by
          intro b₁ hb₁
          have ha1 := expDeg_add_sub (mem_boxFinset.mp ha₁)
          have hb1 := expDeg_add_sub (mem_boxFinset.mp hb₁)
          omega
        calc
          ∑ b₁ ∈ boxFinset b, F.toFun a₁ b₁ m₁ m₂ *
              (if expDeg (a - a₁) + expDeg (b - b₁) ≤ L then _ else 0)
              = ∑ b₁ ∈ boxFinset b, ∑ a₂ ∈ boxFinset (a - a₁), ∑ b₂ ∈ boxFinset (b - b₁),
                  F.toFun a₁ b₁ m₁ m₂ *
                    G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
                    H.toFun (a - a₁ - a₂) (b - b₁ - b₂)
                      (m₁ + pStar B₀ (toIntVec (a₁ + a₂)))
                      (m₂ + pStar B₀ (toIntVec (b₁ + b₂))) := by
                refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
                have hs := hsub b₁ hb₁
                simp only [hs, ↓reduceIte, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
                refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
                rw [toIntVec_add, toIntVec_add, pStar_add, pStar_add, add_assoc, add_assoc,
                  mul_assoc]
          _ = ∑ a₂ ∈ boxFinset (a - a₁), ∑ b₁ ∈ boxFinset b, ∑ b₂ ∈ boxFinset (b - b₁), _ :=
                Finset.sum_comm
      have hRHS : ∑ c ∈ boxFinset a, ∑ d ∈ boxFinset b,
          (if expDeg c + expDeg d ≤ L then
            ∑ a₁ ∈ boxFinset c, ∑ b₁ ∈ boxFinset d,
              F.toFun a₁ b₁ m₁ m₂ *
                G.toFun (c - a₁) (d - b₁)
                  (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁))
          else 0) * H.toFun (a - c) (b - d)
              (m₁ + pStar B₀ (toIntVec c)) (m₂ + pStar B₀ (toIntVec d)) =
          ∑ c ∈ boxFinset a, ∑ a₁ ∈ boxFinset c,
            ∑ d ∈ boxFinset b, ∑ b₁ ∈ boxFinset d,
              F.toFun a₁ b₁ m₁ m₂ *
                G.toFun (c - a₁) (d - b₁)
                  (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
                H.toFun (a - c) (b - d)
                  (m₁ + pStar B₀ (toIntVec c)) (m₂ + pStar B₀ (toIntVec d)) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        calc
          ∑ d ∈ boxFinset b, (if expDeg c + expDeg d ≤ L then _ else 0) * _
              = ∑ d ∈ boxFinset b, ∑ a₁ ∈ boxFinset c, ∑ b₁ ∈ boxFinset d,
                  F.toFun a₁ b₁ m₁ m₂ *
                    G.toFun (c - a₁) (d - b₁) (m₁ + pStar B₀ (toIntVec a₁))
                      (m₂ + pStar B₀ (toIntVec b₁)) *
                    H.toFun (a - c) (b - d) (m₁ + pStar B₀ (toIntVec c))
                      (m₂ + pStar B₀ (toIntVec d)) := by
                refine Finset.sum_congr rfl fun d hd ↦ ?_
                have hcd : expDeg c + expDeg d ≤ L :=
                  le_trans (add_le_add (expDeg_le_of_le (mem_boxFinset.mp hc))
                    (expDeg_le_of_le (mem_boxFinset.mp hd))) hL
                simp only [hcd, ↓reduceIte, Finset.sum_mul]
          _ = ∑ a₁ ∈ boxFinset c, ∑ d ∈ boxFinset b, ∑ b₁ ∈ boxFinset d, _ := Finset.sum_comm
      rw [hLHS, hRHS]
      have hA := sum_boxFinset_assoc a fun a₁ a₂ a₃ ↦
        ∑ b₁ ∈ boxFinset b, ∑ b₂ ∈ boxFinset (b - b₁),
          F.toFun a₁ b₁ m₁ m₂ *
            G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
            H.toFun a₃ (b - b₁ - b₂)
              (m₁ + pStar B₀ (toIntVec (a₁ + a₂))) (m₂ + pStar B₀ (toIntVec (b₁ + b₂)))
      rw [hA]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
      rw [natVec_add_sub_cancel (mem_boxFinset.mp ha₁)]
      have hB := sum_boxFinset_assoc b fun b₁ b₂ b₃ ↦
        F.toFun a₁ b₁ m₁ m₂ *
          G.toFun (c - a₁) b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
          H.toFun (a - c) b₃ (m₁ + pStar B₀ (toIntVec c)) (m₂ + pStar B₀ (toIntVec (b₁ + b₂)))
      rw [hB]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
      rw [natVec_add_sub_cancel (mem_boxFinset.mp hb₁)]
    · simp [hL]
  one_mul F := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [mul_apply, one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b₁ hb₁ hne
          have hb0 : b - b₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb₁)).mp hne
          simp [hb0]
        · intro h; exact absurd (mem_boxFinset.mpr (le_refl b)) h
      · intro a₁ ha₁ hne
        have ha0 : a - a₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha₁)).mp hne
        simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl a)) h
    · simp [hL, F.zero_of_gt a b m₁ m₂ (Nat.lt_of_not_ge hL)]
  mul_one F := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [mul_apply, one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b₁ _ hb1; simp [hb1]
        · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le b)) h
      · intro a₁ _ ha1; simp [ha1]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le a)) h
    · simp [hL, F.zero_of_gt a b m₁ m₂ (Nat.lt_of_not_ge hL)]
  left_distrib F G H := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [mul_apply, add_apply, hL, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
    · simp [hL]
  right_distrib F G H := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [mul_apply, add_apply, hL, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
    · simp [hL]
  zero_mul F := by ext a b m₁ m₂; simp
  mul_zero F := by ext a b m₁ m₂; simp

/-- `ℚ`-algebra structure on `TruncOp2 B₀ L` via scalar multiples of the identity operator. -/
instance instAlgebra [DecidableEq I] : Algebra ℚ (TruncOp2 B₀ L) where
  algebraMap :=
    { toFun := fun q ↦ q • (1 : TruncOp2 B₀ L)
      map_one' := by ext a b m₁ m₂; simp
      map_mul' := fun q₁ q₂ ↦ by
        ext a b m₁ m₂
        by_cases hab : a = 0 ∧ b = 0
        · rcases hab with ⟨rfl, rfl⟩; simp [mul_comm]
        · by_cases hL : expDeg a + expDeg b ≤ L
          · simp only [mul_apply, smul_apply, one_apply, hab, hL, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
            by_cases h0 : a₁ = 0 ∧ b₁ = 0
            · rcases h0 with ⟨rfl, rfl⟩; simp [hab]
            · simp [h0]
          · simp [hL, hab]
      map_zero' := by ext a b m₁ m₂; simp
      map_add' := fun q₁ q₂ ↦ by
        ext a b m₁ m₂
        by_cases hab : a = 0 ∧ b = 0 <;> simp [hab] }
  commutes' q F := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, smul_apply,
        one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single 0,
        Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro b₁ _ hb1; simp [hb1]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le b)) h
      · intro a₁ _ ha1; simp [ha1]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le a)) h
      · intro b₁ hb₁ hne
        have hb0 : b - b₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb₁)).mp hne
        simp [hb0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl b)) h
      · intro a₁ ha₁ hne
        have ha0 : a - a₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha₁)).mp hne
        simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl a)) h
    · simp [hL]
  smul_def' q F := by
    ext a b m₁ m₂
    by_cases hL : expDeg a + expDeg b ≤ L
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, smul_apply,
        one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro b₁ hb₁ hne
        have hb0 : b - b₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb₁)).mp hne
        simp [hb0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl b)) h
      · intro a₁ ha₁ hne
        have ha0 : a - a₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha₁)).mp hne
        simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl a)) h
    · simp [hL, F.zero_of_gt a b m₁ m₂ (Nat.lt_of_not_ge hL)]

end TruncOp2

/-- Tensor embedding `A ↦ A ⊗ id` as a `ℚ`-algebra homomorphism `TruncOp1 →ₐ[ℚ] TruncOp2`. -/
def leftOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    TruncOp1 B₀ L →ₐ[ℚ] TruncOp2 B₀ L where
  toFun A :=
    ⟨fun a b m₁ _ ↦ if b = 0 then A.toFun a m₁ else 0,
     fun a b m₁ _ h ↦ by
      by_cases hb : b = 0
      · subst hb; simp [A.zero_of_gt a m₁ (by simpa using h)]
      · simp [hb]⟩
  map_one' := by
    ext a b m₁ m₂
    by_cases hb : b = 0 <;> simp [hb]
  map_mul' A B := by
    ext a b m₁ m₂
    by_cases hb : b = 0
    · subst hb
      by_cases hL : expDeg a ≤ L
      · simp [hL]
      · simp [hL]
    · by_cases hL : expDeg a + expDeg b ≤ L
      · simp only [TruncOp2.mul_apply, hL, ↓reduceIte, hb]
        symm
        refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
        by_cases hb1 : b₁ = 0
        · subst hb1; simp [hb]
        · simp [hb1]
      · simp [hL, hb]
  map_zero' := by ext a b m₁ m₂; simp
  map_add' A B := by ext a b m₁ m₂; by_cases hb : b = 0 <;> simp [hb]
  commutes' q := by
    ext a b m₁ m₂
    change (if b = 0 then (q • (1 : TruncOp1 B₀ L)).toFun a m₁ else 0) =
      (q • (1 : TruncOp2 B₀ L)).toFun a b m₁ m₂
    by_cases hb : b = 0 <;> simp [hb]

/-- Tensor embedding `A ↦ id ⊗ A` as a `ℚ`-algebra homomorphism `TruncOp1 →ₐ[ℚ] TruncOp2`. -/
def rightOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    TruncOp1 B₀ L →ₐ[ℚ] TruncOp2 B₀ L where
  toFun A :=
    ⟨fun a b _ m₂ ↦ if a = 0 then A.toFun b m₂ else 0,
     fun a b _ m₂ h ↦ by
      by_cases ha : a = 0
      · subst ha; simp [A.zero_of_gt b m₂ (by simpa using h)]
      · simp [ha]⟩
  map_one' := by
    ext a b m₁ m₂
    by_cases ha : a = 0 <;> simp [ha]
  map_mul' A B := by
    ext a b m₁ m₂
    by_cases ha : a = 0
    · subst ha
      by_cases hL : expDeg b ≤ L
      · simp [hL]
      · simp [hL]
    · by_cases hL : expDeg a + expDeg b ≤ L
      · simp only [TruncOp2.mul_apply, hL, ↓reduceIte, ha]
        symm
        refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
        by_cases ha1 : a₁ = 0
        · subst ha1; simp [ha]
        · simp [ha1]
      · simp [hL, ha]
  map_zero' := by ext a b m₁ m₂; simp
  map_add' A B := by ext a b m₁ m₂; by_cases ha : a = 0 <;> simp [ha]
  commutes' q := by
    ext a b m₁ m₂
    change (if a = 0 then (q • (1 : TruncOp1 B₀ L)).toFun b m₂ else 0) =
      (q • (1 : TruncOp2 B₀ L)).toFun a b m₁ m₂
    by_cases ha : a = 0 <;> simp [ha]

@[simp] theorem leftOp_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (leftOp A).toFun a b m₁ m₂ = if b = 0 then A.toFun a m₁ else 0 := rfl

@[simp] theorem rightOp_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (rightOp A).toFun a b m₁ m₂ = if a = 0 then A.toFun b m₂ else 0 := rfl

/-- Coefficient formula for the tensor product `leftOp A * rightOp B` in `TruncOp2 B₀ L`. -/
theorem leftOp_mul_rightOp_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (A B : TruncOp1 B₀ L) (a b : I → ℕ) (m₁ m₂ : I → ℤ) :
    (leftOp A * rightOp B).toFun a b m₁ m₂ =
      if expDeg a + expDeg b ≤ L then A.toFun a m₁ * B.toFun b m₂ else 0 := by
  by_cases hL : expDeg a + expDeg b ≤ L
  · simp only [TruncOp2.mul_apply, leftOp_apply, rightOp_apply, hL, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro b₁ hb₁ hne
        have hb0 : b - b₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb₁)).mp hne
        simp [hb0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl b)) h
    · intro a₁ _ ha1; simp [ha1]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le a)) h
  · simp [hL]

/-- Left and right tensor embeddings commute in `TruncOp2 B₀ L`. -/
theorem commute_leftOp_rightOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (A B : TruncOp1 B₀ L) :
    Commute (leftOp A) (rightOp B) := by
  ext a b m₁ m₂
  rw [leftOp_mul_rightOp_apply]
  by_cases hL : expDeg a + expDeg b ≤ L
  · simp only [TruncOp2.mul_apply, leftOp_apply, rightOp_apply, hL, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b₁ _ hb1; simp [hb1]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le b)) h
    · intro a₁ ha₁ hne
      have ha0 : a - a₁ ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha₁)).mp hne
      simp [ha0]
    · intro h; exact absurd (mem_boxFinset.mpr (le_refl a)) h
  · simp [hL]

/-- Joint nilpotency: if `A` and `B` vanish at exponent `0`, then
`(leftOp A) ^ r * (rightOp B) ^ s = 0` whenever `L < r + s`. -/
theorem leftOp_pow_mul_rightOp_pow_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} {A B : TruncOp1 B₀ L}
    (hA : ∀ m, A.toFun 0 m = 0) (hB : ∀ m, B.toFun 0 m = 0) {r s : ℕ} (hrs : L < r + s) :
    (leftOp A) ^ r * (rightOp B) ^ s = 0 := by
  rw [← map_pow, ← map_pow]
  ext a b m₁ m₂
  rw [leftOp_mul_rightOp_apply, TruncOp2.zero_apply]
  split_ifs with hL
  · by_cases h1 : expDeg a < r
    · rw [TruncOp1.pow_apply_eq_zero_of_lt hA r a m₁ h1, zero_mul]
    · have h2 : expDeg b < s := by omega
      rw [TruncOp1.pow_apply_eq_zero_of_lt hB s b m₂ h2, mul_zero]
  · rfl

namespace TruncOp12

variable {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}

/-- Zero bilinear form in `TruncOp12 B₀ L`. -/
instance instZero : Zero (TruncOp12 B₀ L) :=
  ⟨⟨fun _ _ _ ↦ 0, fun _ _ _ _ ↦ rfl⟩⟩

/-- Pointwise addition of truncated bilinear forms. -/
instance instAdd : Add (TruncOp12 B₀ L) :=
  ⟨fun Φ Ψ ↦ ⟨fun n m₁ m₂ ↦ Φ.toFun n m₁ m₂ + Ψ.toFun n m₁ m₂,
    fun n m₁ m₂ h ↦ by rw [Φ.zero_of_gt n m₁ m₂ h, Ψ.zero_of_gt n m₁ m₂ h, add_zero]⟩⟩

/-- Pointwise negation of truncated bilinear forms. -/
instance instNeg : Neg (TruncOp12 B₀ L) :=
  ⟨fun Φ ↦ ⟨fun n m₁ m₂ ↦ -Φ.toFun n m₁ m₂,
    fun n m₁ m₂ h ↦ by rw [Φ.zero_of_gt n m₁ m₂ h, neg_zero]⟩⟩

/-- Pointwise subtraction of truncated bilinear forms. -/
instance instSub : Sub (TruncOp12 B₀ L) :=
  ⟨fun Φ Ψ ↦ ⟨fun n m₁ m₂ ↦ Φ.toFun n m₁ m₂ - Ψ.toFun n m₁ m₂,
    fun n m₁ m₂ h ↦ by rw [Φ.zero_of_gt n m₁ m₂ h, Ψ.zero_of_gt n m₁ m₂ h, sub_zero]⟩⟩

/-- Rational scalar multiplication on `TruncOp12 B₀ L`. -/
instance instSMul : SMul ℚ (TruncOp12 B₀ L) :=
  ⟨fun q Φ ↦ ⟨fun n m₁ m₂ ↦ q * Φ.toFun n m₁ m₂,
    fun n m₁ m₂ h ↦ by rw [Φ.zero_of_gt n m₁ m₂ h, mul_zero]⟩⟩

@[simp] theorem zero_apply (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (0 : TruncOp12 B₀ L).toFun n m₁ m₂ = 0 := rfl

@[simp] theorem add_apply (Φ Ψ : TruncOp12 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (Φ + Ψ).toFun n m₁ m₂ = Φ.toFun n m₁ m₂ + Ψ.toFun n m₁ m₂ := rfl

@[simp] theorem neg_apply (Φ : TruncOp12 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (-Φ).toFun n m₁ m₂ = -Φ.toFun n m₁ m₂ := rfl

@[simp] theorem sub_apply (Φ Ψ : TruncOp12 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (Φ - Ψ).toFun n m₁ m₂ = Φ.toFun n m₁ m₂ - Ψ.toFun n m₁ m₂ := rfl

@[simp] theorem smul_apply (q : ℚ) (Φ : TruncOp12 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (q • Φ).toFun n m₁ m₂ = q * Φ.toFun n m₁ m₂ := rfl

/-- Additive commutative group structure on `TruncOp12 B₀ L`. -/
instance instAddCommGroup : AddCommGroup (TruncOp12 B₀ L) where
  add_assoc Φ Ψ Ω := by ext n m₁ m₂; exact add_assoc _ _ _
  zero_add Φ := by ext n m₁ m₂; exact zero_add _
  add_zero Φ := by ext n m₁ m₂; exact add_zero _
  add_comm Φ Ψ := by ext n m₁ m₂; exact add_comm _ _
  neg_add_cancel Φ := by ext n m₁ m₂; exact neg_add_cancel _
  sub_eq_add_neg Φ Ψ := by ext n m₁ m₂; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

end TruncOp12

/-- Post-composition `A ∘ Φ : R ⊗ R → R` for `A : TruncOp1 B₀ L` and `Φ : TruncOp12 B₀ L`. -/
def postComp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) : TruncOp12 B₀ L :=
  ⟨fun n m₁ m₂ ↦
      if expDeg n ≤ L then
        ∑ c ∈ boxFinset n, Φ.toFun c m₁ m₂ * A.toFun (n - c) (m₁ + m₂ + pStar B₀ (toIntVec c))
      else 0,
    fun n _ _ h ↦ by simp [not_le.mpr h]⟩

/-- Pre-composition `Φ ∘ F : R ⊗ R → R` for `Φ : TruncOp12 B₀ L` and `F : TruncOp2 B₀ L`. -/
def preComp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (F : TruncOp2 B₀ L) : TruncOp12 B₀ L :=
  ⟨fun n m₁ m₂ ↦
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a),
          F.toFun a b m₁ m₂ *
            Φ.toFun (n - a - b) (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b))
      else 0,
    fun n _ _ h ↦ by simp [not_le.mpr h]⟩

@[simp] theorem postComp_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (postComp A Φ).toFun n m₁ m₂ =
      if expDeg n ≤ L then
        ∑ c ∈ boxFinset n, Φ.toFun c m₁ m₂ * A.toFun (n - c) (m₁ + m₂ + pStar B₀ (toIntVec c))
      else 0 := rfl

@[simp] theorem preComp_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (F : TruncOp2 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (preComp Φ F).toFun n m₁ m₂ =
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a),
          F.toFun a b m₁ m₂ *
            Φ.toFun (n - a - b) (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b))
      else 0 := rfl

@[simp] theorem postComp_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) : postComp 0 Φ = 0 := by
  ext n m₁ m₂; simp

@[simp] theorem postComp_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) : postComp 1 Φ = Φ := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, TruncOp1.one_apply, hL, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro c hc hne
      have hc0 : n - c ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hc)).mp hne
      simp [hc0]
    · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
  · simp [hL, Φ.zero_of_gt n m₁ m₂ (Nat.lt_of_not_ge hL)]

@[simp] theorem postComp_add {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A B : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) :
    postComp (A + B) Φ = postComp A Φ + postComp B Φ := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, TruncOp1.add_apply, TruncOp12.add_apply, hL, ↓reduceIte,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · simp [hL]

@[simp] theorem postComp_neg {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) :
    postComp (-A) Φ = -postComp A Φ := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp [hL, Finset.sum_neg_distrib]
  · simp [hL]

@[simp] theorem postComp_sub {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A B : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) :
    postComp (A - B) Φ = postComp A Φ - postComp B Φ := by
  rw [sub_eq_add_neg, postComp_add, postComp_neg, ← sub_eq_add_neg]

@[simp] theorem postComp_smul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (q : ℚ) (A : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) :
    postComp (q • A) Φ = q • postComp A Φ := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, TruncOp1.smul_apply, TruncOp12.smul_apply, hL, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · simp [hL]

@[simp] theorem preComp_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) : preComp Φ 0 = 0 := by
  ext n m₁ m₂; simp

@[simp] theorem preComp_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) : preComp Φ 1 = Φ := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, TruncOp2.one_apply, hL, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [hb0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le _)) h
    · intro a _ ha0; simp [ha0]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
  · simp [hL, Φ.zero_of_gt n m₁ m₂ (Nat.lt_of_not_ge hL)]

@[simp] theorem preComp_add {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (F G : TruncOp2 B₀ L) :
    preComp Φ (F + G) = preComp Φ F + preComp Φ G := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, TruncOp2.add_apply, TruncOp12.add_apply, hL, ↓reduceIte,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · simp [hL]

@[simp] theorem preComp_neg {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (F : TruncOp2 B₀ L) :
    preComp Φ (-F) = -preComp Φ F := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp [hL, Finset.sum_neg_distrib]
  · simp [hL]

@[simp] theorem preComp_sub {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (F G : TruncOp2 B₀ L) :
    preComp Φ (F - G) = preComp Φ F - preComp Φ G := by
  rw [sub_eq_add_neg, preComp_add, preComp_neg, ← sub_eq_add_neg]

@[simp] theorem preComp_smul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (q : ℚ) (Φ : TruncOp12 B₀ L) (F : TruncOp2 B₀ L) :
    preComp Φ (q • F) = q • preComp Φ F := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, TruncOp2.smul_apply, TruncOp12.smul_apply, hL, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · simp [hL]

/-- Left module associativity for `postComp`: `(A * B) ∘ Φ = A ∘ (B ∘ Φ)`. -/
theorem postComp_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A B : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) :
    postComp (A * B) Φ = postComp A (postComp B Φ) := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, TruncOp1.mul_apply, hL, ↓reduceIte]
    have hLHS : ∑ c ∈ boxFinset n, Φ.toFun c m₁ m₂ *
        (if expDeg (n - c) ≤ L then
          ∑ b ∈ boxFinset (n - c), B.toFun b (m₁ + m₂ + pStar B₀ (toIntVec c)) *
            A.toFun (n - c - b) (m₁ + m₂ + pStar B₀ (toIntVec c) + pStar B₀ (toIntVec b))
        else 0) =
        ∑ c ∈ boxFinset n, ∑ b ∈ boxFinset (n - c),
          Φ.toFun c m₁ m₂ * B.toFun b (m₁ + m₂ + pStar B₀ (toIntVec c)) *
            A.toFun (n - c - b) (m₁ + m₂ + pStar B₀ (toIntVec (c + b))) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcn : c ≤ n := mem_boxFinset.mp hc
      have hsub : expDeg (n - c) ≤ L := le_trans (by rw [expDeg_sub_of_le hcn]; omega) hL
      simp only [hsub, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hvec : m₁ + m₂ + pStar B₀ (toIntVec c) + pStar B₀ (toIntVec b) =
            m₁ + m₂ + pStar B₀ (toIntVec (c + b)) := by
        rw [toIntVec_add, pStar_add]; abel
      rw [hvec, mul_assoc]
    have hRHS : ∑ d ∈ boxFinset n,
        (if expDeg d ≤ L then
          ∑ c ∈ boxFinset d, Φ.toFun c m₁ m₂ * B.toFun (d - c) (m₁ + m₂ + pStar B₀ (toIntVec c))
        else 0) * A.toFun (n - d) (m₁ + m₂ + pStar B₀ (toIntVec d)) =
        ∑ d ∈ boxFinset n, ∑ c ∈ boxFinset d,
          Φ.toFun c m₁ m₂ * B.toFun (d - c) (m₁ + m₂ + pStar B₀ (toIntVec c)) *
            A.toFun (n - d) (m₁ + m₂ + pStar B₀ (toIntVec d)) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdL : expDeg d ≤ L := le_trans (expDeg_le_of_le (mem_boxFinset.mp hd)) hL
      simp only [hdL, ↓reduceIte, Finset.sum_mul]
    rw [hLHS, hRHS]
    have h := sum_boxFinset_assoc n (fun c b e ↦
      Φ.toFun c m₁ m₂ * B.toFun b (m₁ + m₂ + pStar B₀ (toIntVec c)) *
        A.toFun e (m₁ + m₂ + pStar B₀ (toIntVec (c + b))))
    rw [h]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    rw [natVec_add_sub_cancel (mem_boxFinset.mp hc)]
  · simp [hL]

/-- Right module associativity for `preComp`: `Φ ∘ (G * F) = (Φ ∘ G) ∘ F`. -/
theorem preComp_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Φ : TruncOp12 B₀ L) (G F : TruncOp2 B₀ L) :
    preComp Φ (G * F) = preComp (preComp Φ G) F := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, TruncOp2.mul_apply, hL, ↓reduceIte]
    have hLHS : ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a),
        (if expDeg a + expDeg b ≤ L then
          ∑ a₁ ∈ boxFinset a, ∑ b₁ ∈ boxFinset b,
            F.toFun a₁ b₁ m₁ m₂ *
              G.toFun (a - a₁) (b - b₁)
                (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁))
        else 0) * Φ.toFun (n - a - b)
            (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) =
        ∑ a ∈ boxFinset n, ∑ a₁ ∈ boxFinset a,
          ∑ b ∈ boxFinset (n - a), ∑ b₁ ∈ boxFinset b,
            F.toFun a₁ b₁ m₁ m₂ *
              G.toFun (a - a₁) (b - b₁)
                (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
              Φ.toFun (n - a - b) (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      calc
        ∑ b ∈ boxFinset (n - a), (if expDeg a + expDeg b ≤ L then _ else 0) * _
            = ∑ b ∈ boxFinset (n - a), ∑ a₁ ∈ boxFinset a, ∑ b₁ ∈ boxFinset b,
                F.toFun a₁ b₁ m₁ m₂ *
                  G.toFun (a - a₁) (b - b₁) (m₁ + pStar B₀ (toIntVec a₁))
                    (m₂ + pStar B₀ (toIntVec b₁)) *
                  Φ.toFun (n - a - b) (m₁ + pStar B₀ (toIntVec a))
                    (m₂ + pStar B₀ (toIntVec b)) := by
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hab : expDeg a + expDeg b ≤ L := by
                have h1 := expDeg_add_sub (mem_boxFinset.mp ha)
                have h2 := expDeg_le_of_le (mem_boxFinset.mp hb)
                omega
              simp only [hab, ↓reduceIte, Finset.sum_mul]
        _ = ∑ a₁ ∈ boxFinset a, ∑ b ∈ boxFinset (n - a), ∑ b₁ ∈ boxFinset b, _ :=
              Finset.sum_comm
    have hRHS : ∑ a₁ ∈ boxFinset n, ∑ b₁ ∈ boxFinset (n - a₁), F.toFun a₁ b₁ m₁ m₂ *
        (if expDeg (n - a₁ - b₁) ≤ L then
          ∑ a₂ ∈ boxFinset (n - a₁ - b₁), ∑ b₂ ∈ boxFinset (n - a₁ - b₁ - a₂),
            G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
              Φ.toFun (n - a₁ - b₁ - a₂ - b₂)
                (m₁ + pStar B₀ (toIntVec a₁) + pStar B₀ (toIntVec a₂))
                (m₂ + pStar B₀ (toIntVec b₁) + pStar B₀ (toIntVec b₂))
        else 0) =
        ∑ a₁ ∈ boxFinset n, ∑ b₁ ∈ boxFinset (n - a₁),
          ∑ a₂ ∈ boxFinset (n - a₁ - b₁), ∑ b₂ ∈ boxFinset (n - a₁ - b₁ - a₂),
            F.toFun a₁ b₁ m₁ m₂ *
              G.toFun a₂ b₂ (m₁ + pStar B₀ (toIntVec a₁)) (m₂ + pStar B₀ (toIntVec b₁)) *
              Φ.toFun (n - a₁ - b₁ - a₂ - b₂)
                (m₁ + pStar B₀ (toIntVec (a₁ + a₂))) (m₂ + pStar B₀ (toIntVec (b₁ + b₂))) := by
      refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
      have hsub : expDeg (n - a₁ - b₁) ≤ L := by
        have h1 := expDeg_add_sub (mem_boxFinset.mp ha₁)
        have h2 := expDeg_add_sub (mem_boxFinset.mp hb₁)
        omega
      simp only [hsub, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [toIntVec_add, toIntVec_add, pStar_add, pStar_add, add_assoc, add_assoc, mul_assoc]
    rw [hLHS, hRHS]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
      Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ ↦ ⟨⟨⟨s.1.1.2, s.2⟩, s.1.1.1 - s.1.1.2⟩, s.1.2 - s.2⟩)
      ?_ ?_ ?_ ?_
    · intro ⟨⟨⟨a, a₁⟩, b⟩, b₁⟩ hs
      simp only [Finset.mem_sigma, mem_boxFinset] at hs ⊢
      obtain ⟨⟨⟨han, ha1a⟩, hbna⟩, hb1b⟩ := hs
      refine ⟨⟨⟨le_trans ha1a han, fun i ↦ ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · have := han i; have := ha1a i; have := hbna i; have := hb1b i
        simp only [Pi.sub_apply] at *; omega
      · have := han i; have := ha1a i; have := hbna i; have := hb1b i
        simp only [Pi.sub_apply] at *; omega
      · have := han i; have := ha1a i; have := hbna i; have := hb1b i
        simp only [Pi.sub_apply] at *; omega
    · intro ⟨⟨⟨a, a₁⟩, b⟩, b₁⟩ hs₁ ⟨⟨⟨a', a₁'⟩, b'⟩, b₁'⟩ hs₂ heq
      simp only [Finset.mem_sigma, mem_boxFinset] at hs₁ hs₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩ := heq
      subst ha1; subst hb1
      have ha_eq : a = a' := by
        ext i
        have h1 : a₁ i ≤ a i := hs₁.1.1.2 i
        have h2 : a₁ i ≤ a' i := hs₂.1.1.2 i
        have h3 := congr_fun ha2 i
        simp only [Pi.sub_apply] at h3; omega
      have hb_eq : b = b' := by
        ext i
        have h1 : b₁ i ≤ b i := hs₁.2 i
        have h2 : b₁ i ≤ b' i := hs₂.2 i
        have h3 := congr_fun hb2 i
        simp only [Pi.sub_apply] at h3; omega
      subst ha_eq; subst hb_eq; rfl
    · intro ⟨⟨⟨a₁, b₁⟩, a₂⟩, b₂⟩ ht
      simp only [Finset.mem_sigma, mem_boxFinset] at ht
      obtain ⟨⟨⟨ha1n, hb1⟩, ha2⟩, hb2⟩ := ht
      refine ⟨⟨⟨⟨a₁ + a₂, a₁⟩, b₁ + b₂⟩, b₁⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_boxFinset]
        refine ⟨⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · have := ha1n i; have := hb1 i; have := ha2 i
          simp only [Pi.sub_apply, Pi.add_apply] at *; omega
        · simp only [Pi.add_apply]; omega
        · have := ha1n i; have := hb1 i; have := ha2 i; have := hb2 i
          simp only [Pi.sub_apply, Pi.add_apply] at *; omega
        · simp only [Pi.add_apply]; omega
      · simp
    · intro ⟨⟨⟨a, a₁⟩, b⟩, b₁⟩ hs
      simp only [Finset.mem_sigma, mem_boxFinset] at hs
      have h1 : a₁ + (a - a₁) = a := natVec_add_sub_cancel hs.1.1.2
      have h2 : b₁ + (b - b₁) = b := natVec_add_sub_cancel hs.2
      have h3 : n - a₁ - b₁ - (a - a₁) - (b - b₁) = n - a - b := by
        ext i
        have := hs.1.1.1 i; have := hs.1.1.2 i; have := hs.1.2 i; have := hs.2 i
        simp only [Pi.sub_apply] at *; omega
      dsimp only
      rw [h1, h2, h3]
  · simp [hL]

/-- Bimodule associativity relating `postComp` and `preComp`:
`A ∘ (Φ ∘ F) = (A ∘ Φ) ∘ F`. -/
theorem postComp_preComp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) (Φ : TruncOp12 B₀ L) (F : TruncOp2 B₀ L) :
    postComp A (preComp Φ F) = preComp (postComp A Φ) F := by
  ext n m₁ m₂
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, preComp_apply, hL, ↓reduceIte]
    have hLHS : ∑ c ∈ boxFinset n,
        (if expDeg c ≤ L then
          ∑ a ∈ boxFinset c, ∑ b ∈ boxFinset (c - a),
            F.toFun a b m₁ m₂ *
              Φ.toFun (c - a - b) (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b))
        else 0) * A.toFun (n - c) (m₁ + m₂ + pStar B₀ (toIntVec c)) =
        ∑ c ∈ boxFinset n, ∑ a ∈ boxFinset c, ∑ b ∈ boxFinset (c - a),
          F.toFun a b m₁ m₂ *
            Φ.toFun (c - a - b) (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) *
            A.toFun (n - c) (m₁ + m₂ + pStar B₀ (toIntVec c)) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcL : expDeg c ≤ L := le_trans (expDeg_le_of_le (mem_boxFinset.mp hc)) hL
      simp only [hcL, ↓reduceIte, Finset.sum_mul]
    have hRHS : ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a), F.toFun a b m₁ m₂ *
        (if expDeg (n - a - b) ≤ L then
          ∑ d ∈ boxFinset (n - a - b),
            Φ.toFun d (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) *
              A.toFun (n - a - b - d)
                (m₁ + pStar B₀ (toIntVec a) + (m₂ + pStar B₀ (toIntVec b)) +
                  pStar B₀ (toIntVec d))
        else 0) =
        ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a), ∑ d ∈ boxFinset (n - a - b),
          F.toFun a b m₁ m₂ *
            Φ.toFun d (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) *
            A.toFun (n - a - b - d) (m₁ + m₂ + pStar B₀ (toIntVec (a + b + d))) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hsub : expDeg (n - a - b) ≤ L := by
        have h1 := expDeg_add_sub (mem_boxFinset.mp ha)
        have h2 := expDeg_add_sub (mem_boxFinset.mp hb)
        omega
      simp only [hsub, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hvec : m₁ + pStar B₀ (toIntVec a) + (m₂ + pStar B₀ (toIntVec b)) +
            pStar B₀ (toIntVec d) = m₁ + m₂ + pStar B₀ (toIntVec (a + b + d)) := by
        rw [toIntVec_add, toIntVec_add, pStar_add, pStar_add]; abel
      rw [hvec, mul_assoc]
    rw [hLHS, hRHS, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ ↦ ⟨⟨s.1.2, s.2⟩, s.1.1 - s.1.2 - s.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨c, a⟩, b⟩ hs
      simp only [Finset.mem_sigma, mem_boxFinset] at hs ⊢
      obtain ⟨⟨hcn, hac⟩, hbca⟩ := hs
      refine ⟨⟨le_trans hac hcn, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · have := hcn i; have := hac i; have := hbca i
        simp only [Pi.sub_apply] at *; omega
      · have := hcn i; have := hac i; have := hbca i
        simp only [Pi.sub_apply] at *; omega
    · intro ⟨⟨c, a⟩, b⟩ hs₁ ⟨⟨c', a'⟩, b'⟩ hs₂ heq
      simp only [Finset.mem_sigma, mem_boxFinset] at hs₁ hs₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨⟨ha, hb⟩, hd⟩ := heq
      subst ha; subst hb
      have hc : c = c' := by
        ext i
        have h1 := hs₁.1.2 i; have h2 := hs₁.2 i
        have h3 := hs₂.1.2 i; have h4 := hs₂.2 i
        have h5 := congr_fun hd i
        simp only [Pi.sub_apply] at *; omega
      subst hc; rfl
    · intro ⟨⟨a, b⟩, d⟩ ht
      simp only [Finset.mem_sigma, mem_boxFinset] at ht
      obtain ⟨⟨han, hbna⟩, hd⟩ := ht
      refine ⟨⟨⟨a + b + d, a⟩, b⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_boxFinset]
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · have := han i; have := hbna i; have := hd i
          simp only [Pi.sub_apply, Pi.add_apply] at *; omega
        · simp only [Pi.add_apply]; omega
        · simp only [Pi.sub_apply, Pi.add_apply]; omega
      · have h1 : a + b + d - a - b = d := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
        simp [h1]
    · intro ⟨⟨c, a⟩, b⟩ hs
      simp only [Finset.mem_sigma, mem_boxFinset] at hs
      have h1 : a + b + (c - a - b) = c := by
        ext i
        have := hs.1.2 i; have := hs.2 i
        simp only [Pi.sub_apply, Pi.add_apply] at *; omega
      have h2 : n - a - b - (c - a - b) = n - c := by
        ext i
        have := hs.1.1 i; have := hs.1.2 i; have := hs.2 i
        simp only [Pi.sub_apply] at *; omega
      dsimp only
      rw [h1, h2]
  · simp [hL]

/-- Bimodule closure under composition: if `A` and `B` preserve `Φ`, so does `A * B`. -/
theorem isAuto_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Φ : TruncOp12 B₀ L} {A B : TruncOp1 B₀ L}
    (hA : postComp A Φ = preComp Φ (leftOp A * rightOp A))
    (hB : postComp B Φ = preComp Φ (leftOp B * rightOp B)) :
    postComp (A * B) Φ = preComp Φ (leftOp (A * B) * rightOp (A * B)) := by
  rw [postComp_mul, hB, postComp_preComp, hA, ← preComp_mul, map_mul leftOp, map_mul rightOp]
  refine congrArg (preComp Φ) ?_
  have hcomm : rightOp A * leftOp B = leftOp B * rightOp A :=
    (commute_leftOp_rightOp B A).symm.eq
  rw [mul_assoc, ← mul_assoc (rightOp A), hcomm, mul_assoc, ← mul_assoc]

/-- Intertwining lifts from `A, F` to polynomial evaluations `aeval A p, aeval F p`. -/
theorem postComp_aeval {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Φ : TruncOp12 B₀ L} {A : TruncOp1 B₀ L} {F : TruncOp2 B₀ L}
    (h : postComp A Φ = preComp Φ F) (p : Polynomial ℚ) :
    postComp (Polynomial.aeval A p) Φ = preComp Φ (Polynomial.aeval F p) := by
  have hpow : ∀ r : ℕ, postComp (A ^ r) Φ = preComp Φ (F ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ', postComp_mul, ih, postComp_preComp, h, ← preComp_mul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, postComp_add, preComp_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, postComp_smul, preComp_smul, hpow n]

/-- Bimodule exponential lemma: any strictly positive derivation of `Φ` exponentiates to
an automorphism of `Φ`. -/
theorem isAuto_exp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Φ : TruncOp12 B₀ L} {D : TruncOp1 B₀ L}
    (h0 : ∀ m, D.toFun 0 m = 0)
    (hD : postComp D Φ = preComp Φ (leftOp D + rightOp D)) :
    postComp (TruncOp1.exp D) Φ =
      preComp Φ (leftOp (TruncOp1.exp D) * rightOp (TruncOp1.exp D)) := by
  rw [TruncOp1.exp_def, postComp_aeval hD (expPoly L)]
  refine congrArg (preComp Φ) ?_
  rw [aeval_expPoly_add (commute_leftOp_rightOp D D)
      (fun a b hab ↦ leftOp_pow_mul_rightOp_pow_eq_zero h0 h0 hab),
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]

/-- Bimodule logarithm lemma: any unipotent automorphism of `Φ` has logarithm a
derivation of `Φ`. -/
theorem isDeriv_log {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Φ : TruncOp12 B₀ L} {A : TruncOp1 B₀ L}
    (h1 : ∀ m, A.toFun 0 m = 1)
    (hA : postComp A Φ = preComp Φ (leftOp A * rightOp A)) :
    postComp (TruncOp1.log A) Φ =
      preComp Φ (leftOp (TruncOp1.log A) + rightOp (TruncOp1.log A)) := by
  set N := A - 1
  have hN0 : ∀ m, N.toFun 0 m = 0 := fun m ↦ by simp [N, h1 m]
  have hA_eq : A = 1 + N := by simp [N]
  have hN_inter : postComp N Φ =
      preComp Φ (leftOp N + rightOp N + leftOp N * rightOp N) := by
    have hprod : leftOp A * rightOp A - 1 = leftOp N + rightOp N + leftOp N * rightOp N := by
      rw [hA_eq, map_add leftOp, map_add rightOp, map_one leftOp, map_one rightOp]
      calc
        (1 + leftOp N) * (1 + rightOp N) - 1
            = (1 + rightOp N + (leftOp N + leftOp N * rightOp N)) - 1 := by
              rw [add_mul, one_mul, mul_add, mul_one]
        _ = leftOp N + rightOp N + leftOp N * rightOp N := by abel
    calc
      postComp N Φ = postComp (A - 1) Φ := rfl
      _ = postComp A Φ - postComp 1 Φ := postComp_sub A 1 Φ
      _ = preComp Φ (leftOp A * rightOp A) - preComp Φ 1 := by rw [hA, postComp_one, preComp_one]
      _ = preComp Φ (leftOp A * rightOp A - 1) := (preComp_sub Φ _ _).symm
      _ = preComp Φ (leftOp N + rightOp N + leftOp N * rightOp N) := by rw [hprod]
  rw [TruncOp1.log_def, postComp_aeval hN_inter (logPoly L)]
  congr 1
  rw [aeval_logPoly_mul (commute_leftOp_rightOp N N)
      (fun a b hab ↦ leftOp_pow_mul_rightOp_pow_eq_zero hN0 hN0 hab),
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]

/-- The degree-0 multiplication form `mulForm (n, m₁, m₂) = δ_{n, 0}`. -/
def mulForm {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ) :
    TruncOp12 B₀ L :=
  ⟨fun n _ _ ↦ if n = 0 then 1 else 0, fun n _ _ h ↦ by
    have hn : n ≠ 0 := expDeg_pos_iff.mp (by omega)
    simp [hn]⟩

/-- The degree-0 Poisson bracket form `poissonForm (n, m₁, m₂) = δ_{n, 0} * {m₁, m₂}`. -/
noncomputable def poissonForm {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ) : TruncOp12 B₀ L :=
  ⟨fun n m₁ m₂ ↦ if n = 0 then (poissonPairing B₀ d m₁ m₂ : ℚ) else 0, fun n _ _ h ↦ by
    have hn : n ≠ 0 := expDeg_pos_iff.mp (by omega)
    simp [hn]⟩

@[simp] theorem mulForm_apply {I : Type*} [Fintype I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (mulForm B₀ L).toFun n m₁ m₂ = if n = 0 then 1 else 0 := rfl

@[simp] theorem poissonForm_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (poissonForm B₀ d L).toFun n m₁ m₂ =
      if n = 0 then (poissonPairing B₀ d m₁ m₂ : ℚ) else 0 := rfl

/-- Explicit coefficient formula for post-composition of `mulForm` by `A`. -/
theorem postComp_mulForm_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (A : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (postComp A (mulForm B₀ L)).toFun n m₁ m₂ = A.toFun n (m₁ + m₂) := by
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, mulForm_apply, hL, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc0; simp [hc0]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
  · simp [hL, A.zero_of_gt n (m₁ + m₂) (Nat.lt_of_not_ge hL)]

/-- Explicit coefficient formula for post-composition of `poissonForm` by `A`. -/
theorem postComp_poissonForm_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (A : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (postComp A (poissonForm B₀ d L)).toFun n m₁ m₂ =
      poissonPairing B₀ d m₁ m₂ * A.toFun n (m₁ + m₂) := by
  by_cases hL : expDeg n ≤ L
  · simp only [postComp_apply, poissonForm_apply, hL, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc0; simp [hc0]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
  · simp [hL, A.zero_of_gt n (m₁ + m₂) (Nat.lt_of_not_ge hL)]

/-- Explicit coefficient formula for pre-composition of `mulForm` by `leftOp A * rightOp A`. -/
theorem preComp_mulForm_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (A : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (preComp (mulForm B₀ L) (leftOp A * rightOp A)).toFun n m₁ m₂ =
      if expDeg n ≤ L then ∑ a ∈ boxFinset n, A.toFun a m₁ * A.toFun (n - a) m₂ else 0 := by
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, mulForm_apply, leftOp_mul_rightOp_apply, hL, ↓reduceIte]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a ≤ n := mem_boxFinset.mp ha
    rw [Finset.sum_eq_single (n - a)]
    · have hsum : expDeg a + expDeg (n - a) ≤ L := by rw [expDeg_add_sub han]; exact hL
      simp [hsum]
    · intro b hb hne
      have h0 : n - a - b ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb)).mp hne
      simp [h0]
    · intro h; exact absurd (mem_boxFinset.mpr (le_refl (n - a))) h
  · simp [hL]

/-- Explicit coefficient formula for pre-composition of `poissonForm` by `leftOp A * rightOp A`. -/
theorem preComp_poissonForm_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (A : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (preComp (poissonForm B₀ d L) (leftOp A * rightOp A)).toFun n m₁ m₂ =
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, A.toFun a m₁ * A.toFun (n - a) m₂ *
          poissonPairing B₀ d (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec (n - a)))
      else 0 := by
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, poissonForm_apply, leftOp_mul_rightOp_apply, hL, ↓reduceIte]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a ≤ n := mem_boxFinset.mp ha
    rw [Finset.sum_eq_single (n - a)]
    · have hsum : expDeg a + expDeg (n - a) ≤ L := by rw [expDeg_add_sub han]; exact hL
      simp [hsum]
    · intro b hb hne
      have h0 : n - a - b ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb)).mp hne
      simp [h0]
    · intro h; exact absurd (mem_boxFinset.mpr (le_refl (n - a))) h
  · simp [hL]

/-- Explicit coefficient formula for pre-composition of `mulForm` by `leftOp D + rightOp D`. -/
theorem preComp_mulForm_add_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (D : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (preComp (mulForm B₀ L) (leftOp D + rightOp D)).toFun n m₁ m₂ =
      D.toFun n m₁ + D.toFun n m₂ := by
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, mulForm_apply, TruncOp2.add_apply, leftOp_apply, rightOp_apply,
      hL, ↓reduceIte]
    have hsplit : ∀ a ∈ boxFinset n,
        ∑ b ∈ boxFinset (n - a),
          ((if b = 0 then D.toFun a m₁ else 0) + (if a = 0 then D.toFun b m₂ else 0)) *
            (if n - a - b = 0 then 1 else 0) =
        (if n - a = 0 then D.toFun a m₁ else 0) + (if a = 0 then D.toFun n m₂ else 0) := by
      intro a _
      rw [Finset.sum_eq_single (n - a)]
      · by_cases ha0 : a = 0
        · subst ha0; simp
        · simp [ha0]
      · intro b hb hne
        have h0 : n - a - b ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb)).mp hne
        simp [h0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl (n - a))) h
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro a ha hne
        have h0 : n - a ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp hne
        simp [h0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha0; simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
  · simp [hL, D.zero_of_gt n m₁ (Nat.lt_of_not_ge hL), D.zero_of_gt n m₂ (Nat.lt_of_not_ge hL)]

/-- Explicit coefficient formula for pre-composition of `poissonForm` by `leftOp D + rightOp D`. -/
theorem preComp_poissonForm_add_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (D : TruncOp1 B₀ L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (preComp (poissonForm B₀ d L) (leftOp D + rightOp D)).toFun n m₁ m₂ =
      D.toFun n m₁ * poissonPairing B₀ d (m₁ + pStar B₀ (toIntVec n)) m₂ +
        D.toFun n m₂ * poissonPairing B₀ d m₁ (m₂ + pStar B₀ (toIntVec n)) := by
  by_cases hL : expDeg n ≤ L
  · simp only [preComp_apply, poissonForm_apply, TruncOp2.add_apply, leftOp_apply, rightOp_apply,
      hL, ↓reduceIte]
    have hsplit : ∀ a ∈ boxFinset n,
        ∑ b ∈ boxFinset (n - a),
          ((if b = 0 then D.toFun a m₁ else 0) + (if a = 0 then D.toFun b m₂ else 0)) *
            (if n - a - b = 0 then
              (poissonPairing B₀ d (m₁ + pStar B₀ (toIntVec a)) (m₂ + pStar B₀ (toIntVec b)) : ℚ)
            else 0) =
        (if n - a = 0 then
          D.toFun a m₁ * poissonPairing B₀ d (m₁ + pStar B₀ (toIntVec a)) m₂
        else 0) +
        (if a = 0 then
          D.toFun n m₂ * poissonPairing B₀ d m₁ (m₂ + pStar B₀ (toIntVec n))
        else 0) := by
      intro a ha
      rw [Finset.sum_eq_single (n - a)]
      · simp only [natVec_sub_self, ↓reduceIte]
        by_cases hna : n - a = 0
        · have han : a = n := (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp hna
          subst han
          by_cases ha0 : a = 0
          · subst ha0; simp [add_mul]
          · simp [ha0]
        · by_cases ha0 : a = 0
          · subst ha0
            have hn0 : n ≠ 0 := by simpa using hna
            simp [hn0]
          · simp [hna, ha0]
      · intro b hb hne
        have h0 : n - a - b ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp hb)).mp hne
        simp [h0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl (n - a))) h
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro a ha hne
        have h0 : n - a ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp hne
        simp [h0]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha0; simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
  · simp [hL, D.zero_of_gt n m₁ (Nat.lt_of_not_ge hL), D.zero_of_gt n m₂ (Nat.lt_of_not_ge hL)]

end OperatorBimoduleSection

end TauCeti
