module

public import PaperLib.Algebra.Lie.AffineA11.AffineA11Loop
public import PaperLib.Algebra.LieSuperalgebra.EnvelopingPBW

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FinCases
import TauCeti.Data.Multiset.Sort

/-!
# Affine Lie Superalgebra $\widehat{A}(1,1)$: $\alpha_0$-Triple, Parabolic Ideal, and Weight Bounds

Constructs the concrete $\mathfrak{sl}_2(\alpha_0)$-triple `(a11E0, a11F0, a11H0)` inside
`AffineA11Alg`, proves that `a11F0 ^ (n + 1)` annihilates the highest-weight generator of
`A11Irred lam p₀` whenever `(n : ℂ) = bilinearForm lam alpha0`, introduces the parabolic nilradical
ideal `a11UNeg ≤ a11NNeg` spanned by the root-vector family `uNegGen : UNegIdx → AffineA11Alg`,
establishes a PBW spanning set of `A11Irred lam p₀`, proves finiteness of the weight-space fibers
`a11FullFiber` and `a11Alpha0Fiber`, and deduces weight-space dimension upper bounds and
`HasFiniteWeightSpaces` for arbitrary `lam` (as well as the refined `a11Alpha0Fiber` bound under
integrability at $\alpha_0$). All proofs use standard Lean axioms only.

## Main declarations

- `PaperLib.Algebra.Lie.AffineA11.a11E0`, `PaperLib.Algebra.Lie.AffineA11.a11F0`,
  `PaperLib.Algebra.Lie.AffineA11.a11H0`,
  `PaperLib.Algebra.Lie.AffineA11.bracket_a11E0_a11F0`,
  `PaperLib.Algebra.Lie.AffineA11.bracket_affCartanMap_a11F0`,
  `PaperLib.Algebra.Lie.AffineA11.a11F0_pow_succ_act_irredGenerator_eq_zero`: concrete
  $\mathfrak{sl}_2(\alpha_0)$-triple and singular vector annihilation.
- `PaperLib.Algebra.Lie.AffineA11.psl22Entry01`, `PaperLib.Algebra.Lie.AffineA11.a11UNeg`,
  `PaperLib.Algebra.Lie.AffineA11.isGradedSubmodule_a11UNeg`,
  `PaperLib.Algebra.Lie.AffineA11.bracket_mem_a11UNeg`,
  `PaperLib.Algebra.Lie.AffineA11.UNegIdx`, `PaperLib.Algebra.Lie.AffineA11.uNegGen`,
  `PaperLib.Algebra.Lie.AffineA11.uNegParity`, `PaperLib.Algebra.Lie.AffineA11.uNegCoeffs`,
  `PaperLib.Algebra.Lie.AffineA11.uNegRoot`, `PaperLib.Algebra.Lie.AffineA11.span_range_uNegGen`:
  parabolic nilradical ideal and root-vector spanning family.
- `PaperLib.Algebra.Lie.AffineA11.uNegWeight`,
  `PaperLib.Algebra.Lie.AffineA11.finite_uNegWeight_fullFiber`,
  `PaperLib.Algebra.Lie.AffineA11.a11FullFiber`,
  `PaperLib.Algebra.Lie.AffineA11.mem_a11FullFiber_iff`,
  `PaperLib.Algebra.Lie.AffineA11.finite_uNegWeight_fiber`,
  `PaperLib.Algebra.Lie.AffineA11.a11Alpha0Fiber`,
  `PaperLib.Algebra.Lie.AffineA11.mem_a11Alpha0Fiber_iff`,
  `PaperLib.Algebra.Lie.AffineA11.weightEvenDim_add_weightOddDim_le_card_a11FullFiber`,
  `PaperLib.Algebra.Lie.AffineA11.hasFiniteWeightSpaces_a11Irred`,
  `PaperLib.Algebra.Lie.AffineA11.weightEvenDim_add_weightOddDim_le_card_a11Alpha0Fiber`,
  `PaperLib.Algebra.Lie.AffineA11.hasFiniteWeightSpaces_a11Irred_of_isIntegrableAt_alpha0`:
  weight-space fiber finiteness, dimension upper bounds, and `HasFiniteWeightSpaces`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.Lie.AffineA11

open Superalgebra LieSuperalgebra
open scoped DirectSum

/-! ### 1. Concrete $\mathfrak{sl}_2(\alpha_0)$-triple and singular vector -/

/-- Positive root vector $e_0 = E_{10} \otimes t \in \widehat{A}(1,1)$ of root $\alpha_0$. -/
def a11E0 : AffineA11Alg := loopGen 1 (psl22E 1 0 (by decide))

/-- Negative root vector $f_0 = E_{01} \otimes t^{-1} \in \widehat{A}(1,1)$ of root $-\alpha_0$. -/
def a11F0 : AffineA11Alg := loopGen (-1) (psl22E 0 1 (by decide))

/-- Coroot Cartan element $h_0 = h_{\alpha_0} \in \widehat{A}(1,1)$. -/
def a11H0 : AffineA11Alg := affCartanMap alpha0

theorem a11E0_def : a11E0 = loopGen 1 (psl22E 1 0 (by decide)) := (rfl)

theorem a11F0_def : a11F0 = loopGen (-1) (psl22E 0 1 (by decide)) := (rfl)

theorem a11H0_def : a11H0 = affCartanMap alpha0 := (rfl)

private lemma loopGen_mem_grading {p : ZMod 2} {n : ℤ} {x : psl22} (hx : x ∈ psl22Grading p) :
    loopGen n x ∈ affineA11Grading p := by
  rw [mem_affineA11Grading_iff, loopGen_apply]
  refine ⟨fun k ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  rw [Finsupp.single_apply]; split_ifs <;> [exact hx; exact zero_mem _]

private lemma bracket_loopGen (m n : ℤ) (x y : psl22) :
    bracket affineA11Grading (loopGen m x) (loopGen n y) =
      ⟨Finsupp.single (m + n) (bracket psl22Grading x y),
        if m + n = 0 then (m : ℂ) * psl22BilinForm x y else 0, 0⟩ :=
  AffineA11Alg.ext (by simp [affineA11_bracket_apply, loopGen_apply])
    (by simp [affineA11_bracket_apply, loopGen_apply])
    (by simp [affineA11_bracket_apply, loopGen_apply])

private lemma bracket_loopGen_of_add_ne_zero {m n : ℤ} (hmn : m + n ≠ 0) (x y : psl22) :
    bracket affineA11Grading (loopGen m x) (loopGen n y) =
      loopGen (m + n) (bracket psl22Grading x y) := by
  rw [bracket_loopGen, loopGen_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]

private lemma single_mul_single (i j k l : Fin 4) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
      if j = k then Matrix.single i l 1 else 0 := by
  ext r s; rw [Matrix.mul_apply]; split_ifs with hjk
  · subst hjk; by_cases hrl : r = i ∧ s = l
    · rcases hrl with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm]) (by simp)]; simp
    · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun ⟨hr, hs⟩ ↦ absurd ⟨hr.symm, hs.symm⟩ hrl]
      exact Finset.sum_eq_zero fun x _ ↦ by simp only [Matrix.single_apply]; split_ifs <;> simp_all
  · exact Finset.sum_eq_zero fun x _ ↦ by simp only [Matrix.single_apply]; split_ifs <;> simp_all

private lemma psl22_bracket_E_E {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (h1 : j ≠ k) (h2 : l ≠ i) :
    bracket psl22Grading (psl22E i j hij) (psl22E k l hkl) = 0 := by
  rw [psl22E_def, psl22E_def, psl22_bracket_mk, ← map_zero psl22Mk]; congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (sl22E_mem_grading i j hij) (sl22E_mem_grading k l hkl),
    supercommutator_def, sl22E_val, sl22E_val, single_mul_single, single_mul_single]
  simp [h1, h2]

private lemma psl22_bracket_E_E_pos {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    bracket psl22Grading (psl22E i j hij) (psl22E j l hjl) = psl22E i l hil := by
  rw [psl22E_def, psl22E_def, psl22E_def, psl22_bracket_mk]; congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (sl22E_mem_grading i j hij) (sl22E_mem_grading j l hjl),
    supercommutator_def, sl22E_val, sl22E_val, sl22E_val, single_mul_single, single_mul_single]
  simp [hil.symm]

private lemma psl22_bracket_E_E_neg {i j k : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (h0 : (if i.val < 2 then (0 : ZMod 2) else 1) + (if j.val < 2 then 0 else 1) = 0) :
    bracket psl22Grading (psl22E i j hij) (psl22E k i hki) = -psl22E k j hkj := by
  rw [psl22E_def, psl22E_def, psl22E_def, psl22_bracket_mk, ← map_neg]; congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (h0 ▸ sl22E_mem_grading i j hij) (sl22E_mem_grading k i hki),
    supercommutator_def, koszulSign_zero_left, one_smul, sl22E_val, sl22E_val, Submodule.coe_neg,
    sl22E_val, single_mul_single, single_mul_single]
  simp [hkj.symm]

private lemma psl22_bracket_E10_E01 :
    bracket psl22Grading (psl22E 1 0 (by decide)) (psl22E 0 1 (by decide)) =
      psl22CartanMap (-theta) := by
  rw [psl22E_def, psl22E_def, psl22_bracket_mk, psl22CartanMap_def, LinearMap.comp_apply,
    sl22CartanMap_apply, sl22DiagToPsl22_mk]; congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (sl22E_mem_grading 1 0 (by decide)) (sl22E_mem_grading 0 1 (by decide)),
    supercommutator_def, show (if (1 : Fin 4).val < 2 then (0 : ZMod 2) else 1) +
      (if (0 : Fin 4).val < 2 then 0 else 1) = 0 by decide, koszulSign_zero_left, one_smul,
    sl22E_val, sl22E_val, single_mul_single, single_mul_single]
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma psl22_bracket_E32_E23 :
    bracket psl22Grading (psl22E 3 2 (by decide)) (psl22E 2 3 (by decide)) =
      psl22CartanMap alpha2 := by
  rw [psl22E_def, psl22E_def, psl22_bracket_mk, psl22CartanMap_def, LinearMap.comp_apply,
    sl22CartanMap_apply, sl22DiagToPsl22_mk]; congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (sl22E_mem_grading 3 2 (by decide)) (sl22E_mem_grading 2 3 (by decide)),
    supercommutator_def, show (if (3 : Fin 4).val < 2 then (0 : ZMod 2) else 1) +
      (if (2 : Fin 4).val < 2 then 0 else 1) = 0 by decide, koszulSign_zero_left, one_smul,
    sl22E_val, sl22E_val, single_mul_single, single_mul_single]
  ext r s; fin_cases r <;> fin_cases s <;> simp

theorem a11E0_mem_zero : a11E0 ∈ affineA11Grading 0 :=
  loopGen_mem_grading (psl22E_mem_grading 1 0 (by decide))

theorem a11F0_mem_zero : a11F0 ∈ affineA11Grading 0 :=
  loopGen_mem_grading (psl22E_mem_grading 0 1 (by decide))

theorem a11H0_mem_zero : a11H0 ∈ affineA11Grading 0 :=
  a11Triangular.H_even (a11Triangular_H.symm ▸ mem_a11H_iff.mpr ⟨alpha0, rfl⟩)

theorem a11E0_mem_a11NPos : a11E0 ∈ a11NPos := by
  rw [mem_a11NPos_iff, a11E0_def, loopGen_apply]
  exact ⟨rfl, rfl, fun n hn ↦ Finsupp.single_eq_of_ne (by omega),
    by rw [Finsupp.single_eq_of_ne (by decide)]; exact zero_mem _⟩

theorem a11F0_mem_a11NNeg : a11F0 ∈ a11NNeg := by
  rw [mem_a11NNeg_iff, a11F0_def, loopGen_apply]
  exact ⟨rfl, rfl, fun n hn ↦ Finsupp.single_eq_of_ne (by omega),
    by rw [Finsupp.single_eq_of_ne (by decide)]; exact zero_mem _⟩

theorem a11H0_mem_a11H : a11H0 ∈ a11H := mem_a11H_iff.mpr ⟨alpha0, rfl⟩

theorem bracket_a11E0_a11F0 : bracket affineA11Grading a11E0 a11F0 = a11H0 := by
  rw [a11E0_def, a11F0_def, bracket_loopGen, psl22_bracket_E10_E01, psl22BilinForm_psl22E]
  refine AffineA11Alg.ext ?_ (by simp [a11H0_def, affCartanMap_apply])
    (by simp [a11H0_def, affCartanMap_apply])
  simp only [a11H0_def, affCartanMap_apply, add_neg_cancel]
  exact congrArg (Finsupp.single 0) <| sub_eq_zero.mp <| by
    rw [← map_sub, psl22CartanMap_eq_zero_iff]; simp

theorem bracket_affCartanMap_a11F0 (u : Cartan) :
    bracket affineA11Grading (affCartanMap u) a11F0 = bilinearForm (-alpha0) u • a11F0 := by
  rw [a11F0_def, bracket_affCartanMap_loopGen, psl22_bracket_cartan_E01, ← add_smul, map_smul]
  congr 1; simp

private lemma act_affCartanMap_pow_a11F0 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] {lam : Cartan} {v : M}
    (hvH : ∀ u : Cartan, GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) v =
      bilinearForm lam u • v) (u : Cartan) :
    ∀ m : ℕ, GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u)
        (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ m) v) =
      bilinearForm (lam - (m : ℂ) • alpha0) u •
        envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ m) v
  | 0 => by simpa using hvH u
  | m + 1 => by
    rw [pow_succ', map_mul, mul_apply_eq_comp, envelopingAct_ι]
    have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ
      (a11Triangular.H_even (a11Triangular_H.symm ▸ mem_a11H_iff.mpr ⟨u, rfl⟩))
      (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ m) v) (y := a11F0)
    rw [← sub_add_cancel (GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) _)
      (GradedLieSupermodule.act affineA11Grading ℳ a11F0 _), ← hcomm, bracket_affCartanMap_a11F0,
      act_affCartanMap_pow_a11F0 ℳ hvH u m, map_smul, LinearMap.smul_apply, map_smul, ← add_smul]
    congr 1; simp; ring

private lemma act_a11E0_pow_a11F0 (lam : Cartan) (p₀ : ZMod 2) :
    ∀ m : ℕ, GradedLieSupermodule.act affineA11Grading
        (superVermaGrading a11Triangular (a11Weight lam) p₀) a11E0
        (envelopingAct affineA11Grading (superVermaGrading a11Triangular (a11Weight lam) p₀)
          (envelopingι ℂ affineA11Grading a11F0 ^ (m + 1))
          (superVermaGenerator a11Triangular (a11Weight lam) p₀)) =
      (((m + 1 : ℕ) : ℂ) * (bilinearForm lam alpha0 - (m : ℂ))) •
        envelopingAct affineA11Grading (superVermaGrading a11Triangular (a11Weight lam) p₀)
          (envelopingι ℂ affineA11Grading a11F0 ^ m)
          (superVermaGenerator a11Triangular (a11Weight lam) p₀)
  | 0 => by
    let ℳ := superVermaGrading a11Triangular (a11Weight lam) p₀
    let v := superVermaGenerator a11Triangular (a11Weight lam) p₀
    have hv := isHighestWeightSuperVector_superVermaGenerator a11Triangular (a11Weight lam) p₀
    have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ a11E0_mem_zero v (y := a11F0)
    change GradedLieSupermodule.act affineA11Grading ℳ a11E0
      (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ 1) v) = _
    rw [pow_one, pow_zero, map_one, one_apply_eq_self, envelopingAct_ι,
      ← sub_add_cancel (GradedLieSupermodule.act affineA11Grading ℳ a11E0 _)
        (GradedLieSupermodule.act affineA11Grading ℳ a11F0 _), ← hcomm, bracket_a11E0_a11F0,
      a11H0_def, ← coe_affCartanEquiv, hv.act_H, a11Weight_apply_affCartanEquiv,
      hv.act_nPos a11E0 (a11Triangular_nPos.symm ▸ a11E0_mem_a11NPos), map_zero, add_zero]
    congr 1; simp
  | m + 1 => by
    let ℳ := superVermaGrading a11Triangular (a11Weight lam) p₀
    let v := superVermaGenerator a11Triangular (a11Weight lam) p₀
    have hv := isHighestWeightSuperVector_superVermaGenerator a11Triangular (a11Weight lam) p₀
    have hvH : ∀ u : Cartan, GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) v =
        bilinearForm lam u • v := fun u ↦ by simpa using hv.act_H (affCartanEquiv u)
    rw [pow_succ' _ (m + 1), map_mul, mul_apply_eq_comp, envelopingAct_ι]
    have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ a11E0_mem_zero
      (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ (m + 1)) v)
      (y := a11F0)
    rw [← sub_add_cancel (GradedLieSupermodule.act affineA11Grading ℳ a11E0 _)
      (GradedLieSupermodule.act affineA11Grading ℳ a11F0 _), ← hcomm, bracket_a11E0_a11F0,
      a11H0_def, act_affCartanMap_pow_a11F0 ℳ hvH alpha0 (m + 1), act_a11E0_pow_a11F0 lam p₀ m,
      map_smul, ← envelopingAct_ι (R := ℂ) (ℒ := affineA11Grading), ← mul_apply_eq_comp,
      ← map_mul, ← pow_succ', ← add_smul]
    congr 1; simp; ring

private lemma bracket_loopGen_zero_pos_a11F0 {x : psl22} (hx : x ∈ psl22PosSubmodule) :
    bracket affineA11Grading (loopGen 0 x) a11F0 = 0 := by
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero])
    (psl22PosSubmodule_mem_span_posRoots hx)
  rw [a11F0_def, bracket_loopGen_of_add_ne_zero (by decide)]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [psl22_bracket_E_E _ _ (by decide) (by decide), map_zero]

private lemma act_comm_pow_a11F0_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] {X : AffineA11Alg}
    (hX : bracket affineA11Grading X a11F0 = 0) {v : M}
    (hv : GradedLieSupermodule.act affineA11Grading ℳ X v = 0) :
    ∀ m : ℕ, GradedLieSupermodule.act affineA11Grading ℳ X
      (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ m) v) = 0
  | 0 => by simpa using hv
  | m + 1 => by
    rw [pow_succ', map_mul, mul_apply_eq_comp, envelopingAct_ι]
    have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ a11F0_mem_zero
      (envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ m) v) (y := X)
    rw [bracket_skew_of_mem_zero_left affineA11Grading a11F0_mem_zero X, hX, neg_zero, map_zero,
      LinearMap.zero_apply] at hcomm
    rw [← eq_of_sub_eq_zero hcomm.symm, act_comm_pow_a11F0_eq_zero ℳ hX hv m, map_zero]

private lemma loopGen_mem_ann_of_deg1 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] {w : M}
    (hE0 : GradedLieSupermodule.act affineA11Grading ℳ a11E0 w = 0)
    (hpos : ∀ x ∈ psl22PosSubmodule,
      GradedLieSupermodule.act affineA11Grading ℳ (loopGen 0 x) w = 0) :
    ∀ x : psl22, GradedLieSupermodule.act affineA11Grading ℳ (loopGen 1 x) w = 0 := by
  let Ann : Submodule ℂ AffineA11Alg :=
    LinearMap.ker ((GradedLieSupermodule.act affineA11Grading ℳ).flip w)
  have hstep : ∀ {i j : ZMod 2} {a b : psl22}, a ∈ psl22Grading i → b ∈ psl22Grading j →
      loopGen 1 a ∈ Ann → b ∈ psl22PosSubmodule → loopGen 1 (bracket psl22Grading a b) ∈ Ann := by
    intro i j a b ha hb h1a hbp
    have h1a' : GradedLieSupermodule.act affineA11Grading ℳ (loopGen 1 a) w = 0 :=
      LinearMap.mem_ker.mp h1a
    rw [LinearMap.mem_ker]; dsimp only [LinearMap.flip_apply]
    have h := GradedLieSupermodule.act_bracket (ℒ := affineA11Grading) (ℳ := ℳ) w
      (loopGen_mem_grading (n := 1) ha) (loopGen_mem_grading (n := 0) hb)
    rw [bracket_loopGen_of_add_ne_zero (by decide), add_zero] at h
    rw [h]; change GradedLieSupermodule.act affineA11Grading ℳ (loopGen 1 a)
      (GradedLieSupermodule.act affineA11Grading ℳ (loopGen 0 b) w) - koszulSign i j •
      GradedLieSupermodule.act affineA11Grading ℳ (loopGen 0 b)
        (GradedLieSupermodule.act affineA11Grading ℳ (loopGen 1 a) w) = 0
    rw [hpos b hbp, h1a', map_zero, map_zero, smul_zero, sub_self]
  have hp : ∀ x ∈ ({psl22E 0 2 (by decide), psl22E 2 3 (by decide), psl22E 3 1 (by decide),
      psl22E 0 3 (by decide), psl22E 2 1 (by decide), psl22E 0 1 (by decide)} : Set psl22),
      x ∈ psl22PosSubmodule := fun _ hx ↦ psl22PosSubmodule_eq_span_posRoots.symm ▸
    Submodule.subset_span hx
  have h10 : loopGen 1 (psl22E 1 0 (by decide)) ∈ Ann := hE0
  have h12 : loopGen 1 (psl22E 1 2 (by decide)) ∈ Ann :=
    psl22_bracket_E_E_pos (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide) ▸
      hstep (psl22E_mem_grading 1 0 (by decide)) (psl22E_mem_grading 0 2 (by decide))
        h10 (hp _ (by simp))
  have h13 : loopGen 1 (psl22E 1 3 (by decide)) ∈ Ann :=
    psl22_bracket_E_E_pos (i := 1) (j := 0) (l := 3) (by decide) (by decide) (by decide) ▸
      hstep (psl22E_mem_grading 1 0 (by decide)) (psl22E_mem_grading 0 3 (by decide))
        h10 (hp _ (by simp))
  have h20 : loopGen 1 (psl22E 2 0 (by decide)) ∈ Ann := neg_mem_iff.mp <| by
    have h := hstep (psl22E_mem_grading 1 0 (by decide)) (psl22E_mem_grading 2 1 (by decide))
      h10 (hp _ (by simp))
    rwa [psl22_bracket_E_E_neg (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      (by decide), map_neg] at h
  have h30 : loopGen 1 (psl22E 3 0 (by decide)) ∈ Ann := neg_mem_iff.mp <| by
    have h := hstep (psl22E_mem_grading 1 0 (by decide)) (psl22E_mem_grading 3 1 (by decide))
      h10 (hp _ (by simp))
    rwa [psl22_bracket_E_E_neg (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide)
      (by decide), map_neg] at h
  have h32 : loopGen 1 (psl22E 3 2 (by decide)) ∈ Ann :=
    psl22_bracket_E_E_pos (i := 3) (j := 0) (l := 2) (by decide) (by decide) (by decide) ▸
      hstep (psl22E_mem_grading 3 0 (by decide)) (psl22E_mem_grading 0 2 (by decide))
        h30 (hp _ (by simp))
  have hth : loopGen 1 (psl22CartanMap theta) ∈ Ann := neg_mem_iff.mp <| by
    have h := hstep (psl22E_mem_grading 1 0 (by decide)) (psl22E_mem_grading 0 1 (by decide))
      h10 (hp _ (by simp))
    rwa [psl22_bracket_E10_E01, map_neg, map_neg] at h
  have ha2 : loopGen 1 (psl22CartanMap alpha2) ∈ Ann :=
    psl22_bracket_E32_E23 ▸ hstep (psl22E_mem_grading 3 2 (by decide))
      (psl22E_mem_grading 2 3 (by decide)) h32 (hp _ (by simp))
  have hcart : ∀ (u : Cartan) (i j : Fin 4) (hij : i ≠ j),
      loopGen 1 (psl22CartanMap u) ∈ Ann → psl22E i j hij ∈ psl22PosSubmodule →
      ∀ c : ℂ, c ≠ 0 →
        bracket psl22Grading (psl22CartanMap u) (psl22E i j hij) = c • psl22E i j hij →
      loopGen 1 (psl22E i j hij) ∈ Ann := by
    intro u i j hij hu hposE c hc hbr
    have h := hstep (psl22CartanMap_mem_zero u) (psl22E_mem_grading i j hij) hu hposE
    rw [hbr, map_smul] at h; simpa [smul_smul, inv_mul_cancel₀ hc] using Ann.smul_mem c⁻¹ h
  have h02 := hcart theta 0 2 (by decide) hth (hp _ (by simp)) 1 one_ne_zero
    (by simpa using psl22_bracket_cartan_E02 theta)
  have h03 := hcart theta 0 3 (by decide) hth (hp _ (by simp)) 1 one_ne_zero
    (by simpa using psl22_bracket_cartan_E03 theta)
  have h21 := hcart theta 2 1 (by decide) hth (hp _ (by simp)) 1 one_ne_zero
    (by simpa using psl22_bracket_cartan_E21 theta)
  have h31 := hcart theta 3 1 (by decide) hth (hp _ (by simp)) 1 one_ne_zero
    (by simpa using psl22_bracket_cartan_E31 theta)
  have h01 := hcart theta 0 1 (by decide) hth (hp _ (by simp)) 2 two_ne_zero
    (by simpa using psl22_bracket_cartan_E01 theta)
  have h23 := hcart alpha2 2 3 (by decide) ha2 (hp _ (by simp)) (-2) (by norm_num)
    (by simpa using psl22_bracket_cartan_E23 alpha2)
  intro x; change loopGen 1 x ∈ Ann
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Ann.smul_mem c ha) (psl22_mem_span_gen x)
  rcases hr with (rfl | rfl) | ⟨i, j, hij, rfl⟩
  · exact hth
  · exact ha2
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

private lemma cartan_theta_diff_ne_zero {i j : Fin 4} (hij : i ≠ j)
    (h23 : ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) :
    ![theta.theta, -theta.theta, -theta.alpha2, theta.alpha2] i -
      ![theta.theta, -theta.theta, -theta.alpha2, theta.alpha2] j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all; norm_num

private lemma loopGen_mem_ann_of_pos {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] {w : M}
    (h1 : ∀ x : psl22, GradedLieSupermodule.act affineA11Grading ℳ (loopGen 1 x) w = 0) :
    ∀ (k : ℕ) (x : psl22),
      GradedLieSupermodule.act affineA11Grading ℳ (loopGen ((k + 1 : ℕ) : ℤ) x) w = 0
  | 0, x => by simpa using h1 x
  | k + 1, x => by
    let Ann : Submodule ℂ AffineA11Alg :=
      LinearMap.ker ((GradedLieSupermodule.act affineA11Grading ℳ).flip w)
    have hbr0 : ∀ (a b : psl22), a ∈ psl22Grading 0 →
        loopGen ((k + 2 : ℕ) : ℤ) (bracket psl22Grading a b) ∈ Ann := fun a b ha ↦ by
      have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ
        (loopGen_mem_grading (n := ((k + 1 : ℕ) : ℤ)) ha) w (y := loopGen 1 b)
      have heq : bracket affineA11Grading (loopGen ((k + 1 : ℕ) : ℤ) a) (loopGen 1 b) =
          loopGen ((k + 2 : ℕ) : ℤ) (bracket psl22Grading a b) := by
        rw [bracket_loopGen_of_add_ne_zero (by omega)]; rfl
      rw [LinearMap.mem_ker]; dsimp only [LinearMap.flip_apply]
      rw [← heq, hcomm, h1 b, loopGen_mem_ann_of_pos ℳ h1 k a, map_zero, map_zero, sub_self]
    change loopGen ((k + 2 : ℕ) : ℤ) x ∈ Ann
    refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Ann.smul_mem c ha) (psl22_mem_span_gen x)
    rcases hr with (rfl | rfl) | ⟨i, j, hij, rfl⟩
    · have h := hbr0 (psl22E 1 0 (by decide)) (psl22E 0 1 (by decide))
        (psl22E_mem_grading 1 0 (by decide))
      rw [psl22_bracket_E10_E01, map_neg, map_neg] at h; exact neg_mem_iff.mp h
    · exact psl22_bracket_E32_E23 ▸ hbr0 (psl22E 3 2 (by decide)) (psl22E 2 3 (by decide))
        (psl22E_mem_grading 3 2 (by decide))
    · by_cases h23 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      · have h := hbr0 (psl22CartanMap alpha2) (psl22E i j hij) (psl22CartanMap_mem_zero alpha2)
        rw [psl22_bracket_cartan_psl22E, map_smul] at h
        let c : ℂ := ![alpha2.theta, -alpha2.theta, -alpha2.alpha2, alpha2.alpha2] i -
          ![alpha2.theta, -alpha2.theta, -alpha2.alpha2, alpha2.alpha2] j
        have hc : c ≠ 0 := by
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [c]; norm_num
        have hsm := Ann.smul_mem c⁻¹ h; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
      · have h := hbr0 (psl22CartanMap theta) (psl22E i j hij) (psl22CartanMap_mem_zero theta)
        rw [psl22_bracket_cartan_psl22E, map_smul] at h
        let c : ℂ := ![theta.theta, -theta.theta, -theta.alpha2, theta.alpha2] i -
          ![theta.theta, -theta.theta, -theta.alpha2, theta.alpha2] j
        have hsm := Ann.smul_mem c⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ (cartan_theta_diff_ne_zero hij h23), one_smul] at hsm

private lemma affineA11_eq_lsum_loop {X : AffineA11Alg} (hK : X.cK = 0) (hd : X.cd = 0) :
    X = Finsupp.lsum ℂ loopGen X.loop := by
  have hall : ∀ f : ℤ →₀ psl22,
      (Finsupp.lsum ℂ loopGen f).loop = f ∧ (Finsupp.lsum ℂ loopGen f).cK = 0 ∧
        (Finsupp.lsum ℂ loopGen f).cd = 0 := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ =>
      rw [map_add, add_loop, add_cK, add_cd, h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2, add_zero]
      exact ⟨rfl, rfl, rfl⟩
    | single m q => rw [Finsupp.lsum_single, loopGen_apply]; exact ⟨rfl, rfl, rfl⟩
  exact AffineA11Alg.ext (hall X.loop).1.symm (hK.trans (hall X.loop).2.1.symm)
    (hd.trans (hall X.loop).2.2.symm)

theorem a11F0_pow_succ_act_irredGenerator_eq_zero (lam : Cartan) {n : ℕ}
    (hn : (n : ℂ) = bilinearForm lam alpha0) (p₀ : ZMod 2) :
    envelopingAct affineA11Grading (a11IrredGrading lam p₀)
      (envelopingι ℂ affineA11Grading a11F0 ^ (n + 1))
      (superIrreducibleGenerator a11Triangular (a11Weight lam) p₀) = 0 := by
  let ℳ := superVermaGrading a11Triangular (a11Weight lam) p₀
  let v := superVermaGenerator a11Triangular (a11Weight lam) p₀
  let w := envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ (n + 1)) v
  have hv := isHighestWeightSuperVector_superVermaGenerator a11Triangular (a11Weight lam) p₀
  have hvH : ∀ u : Cartan, GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) v =
      bilinearForm lam u • v := fun u ↦ by simpa using hv.act_H (affCartanEquiv u)
  have hE0w : GradedLieSupermodule.act affineA11Grading ℳ a11E0 w = 0 := by
    dsimp only [w]; rw [act_a11E0_pow_a11F0 lam p₀ n, ← hn, sub_self, mul_zero, zero_smul]
  have hpos0w : ∀ x ∈ psl22PosSubmodule,
      GradedLieSupermodule.act affineA11Grading ℳ (loopGen 0 x) w = 0 := fun x hx ↦
    act_comm_pow_a11F0_eq_zero ℳ (bracket_loopGen_zero_pos_a11F0 hx)
      (hv.act_nPos (loopGen 0 x) (a11Triangular_nPos.symm ▸ mem_a11NPos_iff.mpr <| by
        rw [loopGen_apply]
        exact ⟨rfl, rfl, fun k hk ↦ Finsupp.single_eq_of_ne (by omega), by simpa using hx⟩))
      (n + 1)
  have hposw := loopGen_mem_ann_of_pos ℳ (loopGen_mem_ann_of_deg1 ℳ hE0w hpos0w)
  have hnPosw : ∀ X ∈ a11NPos, GradedLieSupermodule.act affineA11Grading ℳ X w = 0 := fun X hX ↦ by
    obtain ⟨hK, hd, hneg, h0⟩ := mem_a11NPos_iff.mp hX
    rw [affineA11_eq_lsum_loop hK hd, Finsupp.lsum_apply, Finsupp.sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · rw [hneg m hlt, map_zero, map_zero, LinearMap.zero_apply]
    · exact hpos0w (X.loop 0) h0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      exact hposw k _
  have hw_lower : w ∈ strictLowerSpan a11Triangular ℳ (a11Weight lam) := by
    rw [strictLowerSpan_def]
    refine Submodule.mem_iSup_of_mem (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ?_
    rw [mem_shiftedEigenspace_iff, a11Triangular_gradingElem_eq, coe_affCartanEquiv,
      a11Weight_apply_affCartanEquiv]
    dsimp only [w]; rw [act_affCartanMap_pow_a11F0 ℳ hvH a11GradingCartan (n + 1)]
    congr 1; rw [a11GradingCartan_def]; simp; ring
  have hborel_w : ∀ b ∈ envelopingSubalgebra ℂ affineA11Grading a11Triangular.borelSubmodule,
      envelopingAct affineA11Grading ℳ b w ∈ Submodule.span ℂ {w} := fun b hb ↦ by
    rw [envelopingSubalgebra_def] at hb
    induction hb using Algebra.adjoin_induction with
    | mem _ hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      have hx' : x ∈ a11H ⊔ a11NPos := by
        rw [← a11Triangular_H, ← a11Triangular_nPos,
          ← SuperTriangularDecomposition.borelSubmodule_def]; exact hx
      obtain ⟨_, hh, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
      obtain ⟨u0, rfl⟩ := mem_a11H_iff.mp hh
      rw [envelopingAct_ι, map_add, LinearMap.add_apply, hnPosw y hy, add_zero,
        act_affCartanMap_pow_a11F0 ℳ hvH u0 (n + 1)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    | algebraMap r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 =>
      rw [map_mul, mul_apply_eq_comp]
      obtain ⟨c₁, hc1⟩ := Submodule.mem_span_singleton.mp h1
      obtain ⟨c₂, hc2⟩ := Submodule.mem_span_singleton.mp h2
      rw [← hc2, map_smul, ← hc1, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
  have horb_le : envelopingOrbit affineA11Grading ℳ w ≤
      strictLowerSpan a11Triangular ℳ (a11Weight lam) := by
    intro x hx; obtain ⟨u, rfl⟩ := (mem_envelopingOrbit_iff affineA11Grading ℳ).mp hx
    have hmul := envelopingSubalgebra_mul_eq_top affineA11Grading
      a11Triangular.nNeg_graded a11Triangular.nNeg_sub
      a11Triangular.borel_graded a11Triangular.borel_sub
      (a11Triangular.borelSubmodule_def ▸ a11Triangular.isCompl)
    have hu : u ∈ (envelopingSubalgebra ℂ affineA11Grading a11Triangular.nNeg).toSubmodule *
        (envelopingSubalgebra ℂ affineA11Grading a11Triangular.borelSubmodule).toSubmodule :=
      hmul.symm ▸ Submodule.mem_top
    refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_)
      (fun _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem hx hy)
    rw [map_mul, mul_apply_eq_comp]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hborel_w b hb)
    rw [← hc, map_smul]
    exact Submodule.smul_mem _ c
      (envelopingAct_nNeg_mem_strictLowerSpan a11Triangular ℳ ha hw_lower)
  have horb_ne_top : envelopingOrbit affineA11Grading ℳ w ≠ ⊤ := fun htop ↦ by
    have hv0 : v ∈ shiftedEigenspace a11Triangular ℳ (a11Weight lam) 0 := by
      rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
      exact hv.act_H a11Triangular.gradingElem
    exact superVermaGenerator_ne_zero a11Triangular (a11Weight lam) p₀ <|
      (disjoint_shiftedEigenspace_zero_strictLowerSpan a11Triangular ℳ (a11Weight lam)).le_bot
        ⟨hv0, horb_le (htop.symm ▸ Submodule.mem_top)⟩
  have horb_act : ∀ X : AffineA11Alg, ∀ m ∈ envelopingOrbit affineA11Grading ℳ w,
      GradedLieSupermodule.act affineA11Grading ℳ X m ∈ envelopingOrbit affineA11Grading ℳ w := by
    intro X m hm; obtain ⟨u, rfl⟩ := (mem_envelopingOrbit_iff affineA11Grading ℳ).mp hm
    exact (mem_envelopingOrbit_iff affineA11Grading ℳ).mpr ⟨envelopingι ℂ affineA11Grading X * u,
      by rw [map_mul, mul_apply_eq_comp, envelopingAct_ι]⟩
  change envelopingAct affineA11Grading (superIrreducibleGrading a11Triangular (a11Weight lam) p₀)
    (envelopingι ℂ affineA11Grading a11F0 ^ (n + 1))
    (superIrreducibleGenerator a11Triangular (a11Weight lam) p₀) = 0
  rw [superIrreducibleGenerator_def, superIrreducible_envelopingAct_mk,
    superIrreducibleMk_eq_zero_iff]
  exact le_superMaximalSubmodule_of_act_mem a11Triangular horb_act horb_ne_top
    (mem_envelopingOrbit_self affineA11Grading ℳ w)

/-! ### 2. Parabolic nilradical ideal `a11UNeg` and spanning root-vector family `UNegIdx` -/

/-- The $(0,1)$-matrix entry functional on $\mathfrak{psl}(2\mid 2)$, descended from
$\mathfrak{sl}(2\mid 2)$. -/
def psl22Entry01 : psl22 →ₗ[ℂ] ℂ :=
  sl22Center.liftQ
    { toFun := fun x ↦ x.1 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun x hx ↦ by
      obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hx
      change x.1 0 1 = 0; rw [hc, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero]

@[simp, grind =] theorem psl22Entry01_mk (x : sl22) : psl22Entry01 (psl22Mk x) = x.1 0 1 := by
  rw [psl22Mk_def]; exact Submodule.liftQ_apply _ _ x

private lemma psl22Entry01_psl22CartanMap (u : Cartan) : psl22Entry01 (psl22CartanMap u) = 0 := by
  rw [psl22CartanMap_def, LinearMap.comp_apply, sl22CartanMap_apply, sl22DiagToPsl22_mk,
    psl22Entry01_mk]; simp

private lemma psl22Entry01_psl22E (i j : Fin 4) (hij : i ≠ j) :
    psl22Entry01 (psl22E i j hij) = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [psl22E_def, psl22Entry01_mk, sl22E_val, Matrix.single_apply]

private lemma psl22Entry01_eq_zero_of_mem_one {q : psl22} (hq : q ∈ psl22Grading 1) :
    psl22Entry01 q = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq
  rw [psl22Entry01_mk]; exact (mem_mat22Grading_iff.mp (mem_sl22Grading_iff.mp hx)) 0 1 (by decide)

private lemma psl22Entry01_bracket_neg_left {a : psl22} (ha : a ∈ psl22NegSubmodule) (b : psl22) :
    psl22Entry01 (bracket psl22Grading a b) = 0 := by
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx])
    (psl22NegSubmodule_mem_span_negRoots ha)
  obtain ⟨y, rfl⟩ := psl22Mk_surjective b
  have hmul : ∀ i j : Fin 4, i ≠ 0 → j ≠ 1 → ∀ (hij : i ≠ j),
      psl22Entry01 (bracket psl22Grading (psl22E i j hij) (psl22Mk y)) = 0 := by
    intro i j hi0 hj1 hij
    rw [← proj_zero_add_proj_one sl22Grading y, map_add, map_add, map_add]
    have hpart : ∀ (p : ZMod 2) (z : sl22), z ∈ sl22Grading p →
        psl22Entry01 (bracket psl22Grading (psl22E i j hij) (psl22Mk z)) = 0 := by
      intro p z hz
      rw [psl22E_def, psl22_bracket_mk, psl22Entry01_mk,
        sl22_bracket_of_mem (sl22E_mem_grading i j hij) hz, supercommutator_def, sl22E_val,
        Matrix.sub_apply]
      have hA : (Matrix.single i j (1 : ℂ) * z.1) 0 1 = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
          rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi0, zero_mul]
      have hB : (z.1 * Matrix.single i j (1 : ℂ)) 0 1 = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
          rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj1, mul_zero]
      rcases Int.units_eq_one_or (koszulSign
        ((if i.val < 2 then (0 : ZMod 2) else 1) + if j.val < 2 then 0 else 1) p) with hu | hu <;>
        rw [hu] <;> simp [hA, hB]
    rw [hpart 0 _ (proj_mem sl22Grading 0 y), hpart 1 _ (proj_mem sl22Grading 1 y), add_zero]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hmul _ _ (by decide) (by decide) _

private lemma psl22Entry01_bracket_neg_right (a : psl22) {b : psl22} (hb : b ∈ psl22NegSubmodule) :
    psl22Entry01 (bracket psl22Grading a b) = 0 := by
  rw [← proj_zero_add_proj_one psl22Grading a, ← proj_zero_add_proj_one psl22Grading b]
  simp only [map_add, LinearMap.add_apply]
  have hpart : ∀ i j : ZMod 2,
      psl22Entry01 (bracket psl22Grading (proj psl22Grading i a) (proj psl22Grading j b)) = 0 := by
    intro i j; rw [bracket_skew (proj_mem psl22Grading i a) (proj_mem psl22Grading j b), map_neg]
    rcases Int.units_eq_one_or (koszulSign i j) with hu | hu <;>
      simp [hu, psl22Entry01_bracket_neg_left (isGradedSubmodule_psl22NegSubmodule j b hb)]
  rw [hpart 0 0, hpart 0 1, hpart 1 0, hpart 1 1]; simp

/-- The parabolic nilradical ideal $\widehat{\mathfrak{u}}_- \subseteq \widehat{\mathfrak{n}}_-$
consisting of elements of $\widehat{\mathfrak{n}}_-$ whose $t^{-1}$-coefficient has zero
$(0,1)$-entry. -/
def a11UNeg : Submodule ℂ AffineA11Alg where
  carrier := {X | X ∈ a11NNeg ∧ psl22Entry01 (X.loop (-1)) = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hX hY := ⟨add_mem hX.1 hY.1, by simp [hX.2, hY.2]⟩
  smul_mem' c _ hX := ⟨Submodule.smul_mem _ c hX.1, by simp [hX.2]⟩

@[grind =] theorem mem_a11UNeg_iff {X : AffineA11Alg} :
    X ∈ a11UNeg ↔ X ∈ a11NNeg ∧ psl22Entry01 (X.loop (-1)) = 0 := Iff.rfl

theorem a11UNeg_le_a11NNeg : a11UNeg ≤ a11NNeg := fun _ hX ↦ hX.1

theorem isGradedSubmodule_a11UNeg : IsGradedSubmodule affineA11Grading a11UNeg := by
  intro i X hX
  have hN : proj affineA11Grading i X ∈ a11NNeg :=
    a11Triangular_nNeg ▸ a11Triangular.nNeg_graded i X (a11Triangular_nNeg.symm ▸ hX.1)
  have h1 : psl22Entry01 ((proj affineA11Grading 1 X).loop (-1)) = 0 :=
    psl22Entry01_eq_zero_of_mem_one
      (((mem_affineA11Grading_iff.mp (proj_mem affineA11Grading 1 X)).1) (-1))
  rcases eq_zero_or_eq_one i with rfl | rfl
  · refine ⟨hN, ?_⟩
    have hsum := congrArg (fun Y : AffineA11Alg ↦ psl22Entry01 (Y.loop (-1)))
      (proj_zero_add_proj_one affineA11Grading X)
    simp only [add_loop, Finsupp.add_apply, map_add, h1, add_zero, hX.2] at hsum; exact hsum
  · exact ⟨hN, h1⟩

private def filtNonpos : (ℤ →₀ psl22) →ₗ[ℂ] (ℤ →₀ psl22) :=
  Finsupp.lsum ℂ fun n : ℤ ↦ if n ≤ 0 then Finsupp.lsingle n else 0

@[simp] private lemma filtNonpos_single (n : ℤ) (x : psl22) :
    filtNonpos (Finsupp.single n x) = if n ≤ 0 then Finsupp.single n x else 0 := by
  simp only [filtNonpos, Finsupp.lsum_single]; split_ifs <;> simp

private lemma filtNonpos_eq_self {f : ℤ →₀ psl22} (hf : ∀ n : ℤ, 0 < n → f n = 0) :
    filtNonpos f = f := by
  have happ : ∀ (g : ℤ →₀ psl22) (k : ℤ), filtNonpos g k = if k ≤ 0 then g k else 0 := fun g k ↦ by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]; split_ifs <;> simp
    | single m x =>
      rw [filtNonpos_single]; by_cases hmk : m = k
      · subst hmk; split_ifs <;> simp
      · split_ifs <;> simp [hmk]
  ext k; rw [happ]; split_ifs with hk
  · rfl
  · exact (hf k (not_le.mp hk)).symm

private lemma loopBrk_filtNonpos_neg_one (f g : ℤ →₀ psl22) :
    loopBrk (filtNonpos f) (filtNonpos g) (-1) =
      bracket psl22Grading (filtNonpos f 0) (filtNonpos g (-1)) +
        bracket psl22Grading (filtNonpos f (-1)) (filtNonpos g 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, h₁, h₂]; abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]; abel
    | single n y =>
      rw [filtNonpos_single, filtNonpos_single]; split_ifs with hm hn
      · rw [loopBrk_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
          Finsupp.single_apply, Finsupp.single_apply]
        by_cases hm0 : m = 0
        · subst hm0; by_cases hn1 : n = -1
          · subst hn1; simp
          · simp [hn1]
        · by_cases hm1 : m = -1
          · subst hm1; by_cases hn0 : n = 0
            · subst hn0; simp
            · have : ¬(-1 + n = -1) := by omega
              simp [hm0, hn0, this]
          · have : ¬(m + n = -1) := by omega
            simp [hm0, hm1, this]
      all_goals simp

theorem bracket_mem_a11UNeg {X Y : AffineA11Alg} (hX : X ∈ a11NNeg) (hY : Y ∈ a11NNeg) :
    bracket affineA11Grading X Y ∈ a11UNeg := by
  refine ⟨a11Triangular_nNeg ▸ a11Triangular.nNeg_sub X (a11Triangular_nNeg.symm ▸ hX) Y
    (a11Triangular_nNeg.symm ▸ hY), ?_⟩
  obtain ⟨_, hXd, hXpos, hX0⟩ := mem_a11NNeg_iff.mp hX
  obtain ⟨_, hYd, hYpos, hY0⟩ := mem_a11NNeg_iff.mp hY
  have hloop : (bracket affineA11Grading X Y).loop (-1) =
      bracket psl22Grading (X.loop 0) (Y.loop (-1)) +
        bracket psl22Grading (X.loop (-1)) (Y.loop 0) := by
    have hraw := loopBrk_filtNonpos_neg_one X.loop Y.loop
    rw [filtNonpos_eq_self hXpos, filtNonpos_eq_self hYpos] at hraw
    simpa [affineA11_bracket_apply, hXd, hYd] using hraw
  rw [hloop, map_add, psl22Entry01_bracket_neg_left hX0, psl22Entry01_bracket_neg_right _ hY0,
    add_zero]

/-- Index type for the root-vector spanning family of the parabolic nilradical ideal `a11UNeg`. -/
inductive UNegIdx
  | deg0 (i : Fin 6)
  | deg1 (i : Fin 13)
  | degGe2 (k : ℕ) (i : Fin 14)
  deriving DecidableEq

instance instLinearOrderUNegIdx : LinearOrder UNegIdx :=
  let key : UNegIdx → ℕ ×ₗ ℕ := fun
    | .deg0 i => toLex (0, i.val)
    | .deg1 i => toLex (1, i.val)
    | .degGe2 k i => toLex (k + 2, i.val)
  LinearOrder.lift' key fun a b h ↦ by
    cases a <;> cases b <;> simp only [key, toLex.injective.eq_iff, Prod.mk.injEq] at h <;>
      first | omega | exact congrArg UNegIdx.deg0 (Fin.ext h.2)
            | exact congrArg UNegIdx.deg1 (Fin.ext h.2)
            | exact congrArg₂ UNegIdx.degGe2 (by omega) (Fin.ext h.2)

private def psl22Gen14 : Fin 14 → psl22 :=
  ![psl22CartanMap theta, psl22CartanMap alpha2, psl22E 2 0 (by decide), psl22E 3 2 (by decide),
    psl22E 1 3 (by decide), psl22E 3 0 (by decide), psl22E 1 2 (by decide), psl22E 1 0 (by decide),
    psl22E 0 2 (by decide), psl22E 2 3 (by decide), psl22E 3 1 (by decide), psl22E 0 3 (by decide),
    psl22E 2 1 (by decide), psl22E 0 1 (by decide)]

private def psl22Gen14Root : Fin 14 → Cartan :=
  ![0, 0, -alpha1, -alpha2, -alpha3, -(alpha1 + alpha2), -(alpha2 + alpha3), -theta,
    alpha1, alpha2, alpha3, alpha1 + alpha2, alpha2 + alpha3, theta]

private lemma psl22_bracket_cartan_gen14 (u : Cartan) (i : Fin 14) :
    bracket psl22Grading (psl22CartanMap u) (psl22Gen14 i) =
      bilinearForm (psl22Gen14Root i) u • psl22Gen14 i := by
  fin_cases i
  · simp [psl22Gen14, psl22Gen14Root, psl22CartanSubmodule_bracket_eq_zero
      (psl22CartanMap_mem_psl22CartanSubmodule u) (psl22CartanMap_mem_psl22CartanSubmodule theta)]
  · simp [psl22Gen14, psl22Gen14Root, psl22CartanSubmodule_bracket_eq_zero
      (psl22CartanMap_mem_psl22CartanSubmodule u) (psl22CartanMap_mem_psl22CartanSubmodule alpha2)]
  all_goals first
    | exact psl22_bracket_cartan_E20 u | exact psl22_bracket_cartan_E32 u
    | exact psl22_bracket_cartan_E13 u | exact psl22_bracket_cartan_E30 u
    | exact psl22_bracket_cartan_E12 u | exact psl22_bracket_cartan_E10 u
    | exact psl22_bracket_cartan_E02 u | exact psl22_bracket_cartan_E23 u
    | exact psl22_bracket_cartan_E31 u | exact psl22_bracket_cartan_E03 u
    | exact psl22_bracket_cartan_E21 u | exact psl22_bracket_cartan_E01 u

private lemma psl22Gen14_mem_grading (i : Fin 14) :
    psl22Gen14 i ∈ psl22Grading (![0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0] i) := by
  fin_cases i <;> dsimp [psl22Gen14] <;> first
    | exact psl22CartanMap_mem_zero _ | exact (by convert psl22E_mem_grading _ _ _; decide)

/-- Root-vector spanning family for the parabolic nilradical ideal `a11UNeg`. -/
def uNegGen : UNegIdx → AffineA11Alg
  | .deg0 i => loopGen 0 (psl22Gen14 ⟨i.val + 2, by omega⟩)
  | .deg1 i => loopGen (-1) (psl22Gen14 ⟨i.val, by omega⟩)
  | .degGe2 k i => loopGen (-(k + 2 : ℤ)) (psl22Gen14 i)

/-- Parity in `ZMod 2` of each root-vector generator `uNegGen s`. -/
def uNegParity : UNegIdx → ZMod 2
  | .deg0 i => ![1, 0, 1, 1, 1, 0] i
  | .deg1 i => ![0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1] i
  | .degGe2 _ i => ![0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0] i

/-- Coordinates `(c₀, c₁, c₂)` of the positive root `uNegRoot s` in `(alpha0, alpha1, alpha2)`. -/
def uNegCoeffs : UNegIdx → ℕ × ℕ × ℕ
  | .deg0 i => ![(0, 1, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 1), (0, 2, 1)] i
  | .deg1 i => ![(1, 2, 1), (1, 2, 1), (1, 3, 1), (1, 2, 2), (1, 3, 1), (1, 3, 2), (1, 3, 2),
      (1, 4, 2), (1, 1, 1), (1, 2, 0), (1, 1, 1), (1, 1, 0), (1, 1, 0)] i
  | .degGe2 k i =>
      ![(k + 2, 2 * k + 4, k + 2), (k + 2, 2 * k + 4, k + 2), (k + 2, 2 * k + 5, k + 2),
        (k + 2, 2 * k + 4, k + 3), (k + 2, 2 * k + 5, k + 2), (k + 2, 2 * k + 5, k + 3),
        (k + 2, 2 * k + 5, k + 3), (k + 2, 2 * k + 6, k + 3), (k + 2, 2 * k + 3, k + 2),
        (k + 2, 2 * k + 4, k + 1), (k + 2, 2 * k + 3, k + 2), (k + 2, 2 * k + 3, k + 1),
        (k + 2, 2 * k + 3, k + 1), (k + 2, 2 * k + 2, k + 1)] i

/-- The positive root $\beta_s = c_0 \alpha_0 + c_1 \alpha_1 + c_2 \alpha_2$ negated by
`uNegGen s`. -/
def uNegRoot (s : UNegIdx) : Cartan :=
  (uNegCoeffs s).1 • alpha0 + (uNegCoeffs s).2.1 • alpha1 + (uNegCoeffs s).2.2 • alpha2

theorem uNegRoot_def (s : UNegIdx) :
    uNegRoot s =
      (uNegCoeffs s).1 • alpha0 + (uNegCoeffs s).2.1 • alpha1 + (uNegCoeffs s).2.2 • alpha2 :=
  (rfl)

theorem uNegGen_mem_a11UNeg (s : UNegIdx) : uNegGen s ∈ a11UNeg := by
  cases s with
  | deg0 i =>
    rw [mem_a11UNeg_iff, mem_a11NNeg_iff, uNegGen, loopGen_apply]
    refine ⟨⟨rfl, rfl, fun n hn ↦ Finsupp.single_eq_of_ne (by omega), ?_⟩,
      by rw [Finsupp.single_eq_of_ne (by decide), map_zero]⟩
    rw [Finsupp.single_eq_same, psl22NegSubmodule_eq_span_negRoots]
    fin_cases i <;> exact Submodule.subset_span (by simp [psl22Gen14])
  | deg1 i =>
    rw [mem_a11UNeg_iff, mem_a11NNeg_iff, uNegGen, loopGen_apply]
    refine ⟨⟨rfl, rfl, fun n hn ↦ Finsupp.single_eq_of_ne (by omega),
      by rw [Finsupp.single_eq_of_ne (by decide)]; exact zero_mem _⟩, ?_⟩
    rw [Finsupp.single_eq_same]
    fin_cases i <;> simp [psl22Gen14, psl22Entry01_psl22CartanMap, psl22Entry01_psl22E]
  | degGe2 k i =>
    rw [mem_a11UNeg_iff, mem_a11NNeg_iff, uNegGen, loopGen_apply]
    exact ⟨⟨rfl, rfl, fun n hn ↦ Finsupp.single_eq_of_ne (by omega),
      by rw [Finsupp.single_eq_of_ne (by omega)]; exact zero_mem _⟩,
      by rw [Finsupp.single_eq_of_ne (by omega), map_zero]⟩

theorem uNegGen_mem_grading (s : UNegIdx) : uNegGen s ∈ affineA11Grading (uNegParity s) := by
  cases s with
  | deg0 i =>
    have hpar : uNegParity (.deg0 i) =
        ![0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0] ⟨i.val + 2, by omega⟩ := by
      fin_cases i <;> rfl
    rw [uNegGen, hpar]; exact loopGen_mem_grading (psl22Gen14_mem_grading _)
  | deg1 i =>
    have hpar : uNegParity (.deg1 i) =
        ![0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0] ⟨i.val, by omega⟩ := by
      fin_cases i <;> rfl
    rw [uNegGen, hpar]; exact loopGen_mem_grading (psl22Gen14_mem_grading _)
  | degGe2 k i => exact loopGen_mem_grading (psl22Gen14_mem_grading i)

theorem bracket_affCartanMap_uNegGen (u : Cartan) (s : UNegIdx) :
    bracket affineA11Grading (affCartanMap u) (uNegGen s) =
      -(bilinearForm (uNegRoot s) u) • uNegGen s := by
  cases s with
  | deg0 i =>
    rw [uNegGen, bracket_affCartanMap_loopGen, psl22_bracket_cartan_gen14, Int.cast_zero,
      mul_zero, zero_smul, add_zero, map_smul]; congr 1
    fin_cases i <;> simp [uNegRoot, uNegCoeffs, psl22Gen14Root]; ring
  | deg1 i =>
    rw [uNegGen, bracket_affCartanMap_loopGen, psl22_bracket_cartan_gen14, ← add_smul,
      map_smul]; congr 1
    fin_cases i <;> simp [uNegRoot, uNegCoeffs, psl22Gen14Root] <;> ring
  | degGe2 k i =>
    rw [uNegGen, bracket_affCartanMap_loopGen, psl22_bracket_cartan_gen14, ← add_smul, map_smul]
    congr 1; fin_cases i <;> simp [uNegRoot, uNegCoeffs, psl22Gen14Root] <;> ring

private lemma psl22_mem_span_gen14 (q : psl22) : q ∈ Submodule.span ℂ (Set.range psl22Gen14) := by
  refine Submodule.span_le.mpr (fun r hr ↦ ?_) (psl22_mem_span_gen q)
  rcases hr with (rfl | rfl) | ⟨i, j, hij, rfl⟩
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact Submodule.subset_span ⟨2, rfl⟩
            | exact Submodule.subset_span ⟨3, rfl⟩ | exact Submodule.subset_span ⟨4, rfl⟩
            | exact Submodule.subset_span ⟨5, rfl⟩ | exact Submodule.subset_span ⟨6, rfl⟩
            | exact Submodule.subset_span ⟨7, rfl⟩ | exact Submodule.subset_span ⟨8, rfl⟩
            | exact Submodule.subset_span ⟨9, rfl⟩ | exact Submodule.subset_span ⟨10, rfl⟩
            | exact Submodule.subset_span ⟨11, rfl⟩ | exact Submodule.subset_span ⟨12, rfl⟩
            | exact Submodule.subset_span ⟨13, rfl⟩

private lemma psl22_mem_span_gen13_of_entry01_eq_zero {q : psl22} (hq : psl22Entry01 q = 0) :
    q ∈ Submodule.span ℂ (Set.range fun i : Fin 13 ↦ psl22Gen14 ⟨i.val, by omega⟩) := by
  have h14 : q ∈ Submodule.span ℂ (Set.range fun i : Fin 13 ↦ psl22Gen14 ⟨i.val, by omega⟩) ⊔
      Submodule.span ℂ {psl22E 0 1 (by decide)} := by
    refine Submodule.span_le.mpr (fun r hr ↦ ?_) (psl22_mem_span_gen14 q)
    obtain ⟨i, rfl⟩ := hr
    by_cases h : i.val < 13
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.val, h⟩, rfl⟩)
    · have hi13 : i = ⟨13, by decide⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp h))
      subst hi13; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨r, hr, _, hy, rfl⟩ := Submodule.mem_sup.mp h14
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hr0 : psl22Entry01 r = 0 := by
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hr
    fin_cases i <;> simp [psl22Gen14, psl22Entry01_psl22CartanMap, psl22Entry01_psl22E]
  simp only [map_add, map_smul, hr0, zero_add, psl22Entry01_psl22E, and_self, ite_true,
    smul_eq_mul, mul_one] at hq
  rw [hq, zero_smul, add_zero]; exact hr

theorem span_range_uNegGen : Submodule.span ℂ (Set.range uNegGen) = a11UNeg := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ uNegGen_mem_a11UNeg s)
    fun X hX ↦ ?_
  obtain ⟨hK, hd, hpos, h0⟩ := mem_a11NNeg_iff.mp hX.1
  rw [affineA11_eq_lsum_loop hK hd, Finsupp.lsum_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hmpos : 0 < m
  · rw [hpos m hmpos, map_zero]; exact zero_mem _
  · by_cases hm0 : m = 0
    · subst hm0
      refine Submodule.span_induction (fun _ hr ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
        (psl22NegSubmodule_mem_span_negRoots h0)
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Submodule.subset_span ⟨.deg0 0, rfl⟩
      · exact Submodule.subset_span ⟨.deg0 1, rfl⟩
      · exact Submodule.subset_span ⟨.deg0 2, rfl⟩
      · exact Submodule.subset_span ⟨.deg0 3, rfl⟩
      · exact Submodule.subset_span ⟨.deg0 4, rfl⟩
      · exact Submodule.subset_span ⟨.deg0 5, rfl⟩
    · by_cases hm1 : m = -1
      · subst hm1
        refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨.deg1 i, rfl⟩)
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
          (psl22_mem_span_gen13_of_entry01_eq_zero hX.2)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 2 : ℕ) : ℤ) := ⟨(-m - 2).toNat, by omega⟩
        refine Submodule.span_induction
          (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨.degGe2 k i, by simp [uNegGen]⟩) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
          (psl22_mem_span_gen14 (X.loop _))

theorem uNegCoeffs_pos (s : UNegIdx) : 1 ≤ (uNegCoeffs s).2.1 + (uNegCoeffs s).2.2 := by
  cases s with
  | deg0 i => fin_cases i <;> simp [uNegCoeffs]
  | deg1 i => fin_cases i <;> simp [uNegCoeffs]
  | degGe2 k i => fin_cases i <;> simp [uNegCoeffs] <;> omega

theorem uNegCoeffs_degGe2_c1 (k : ℕ) (i : Fin 14) :
    2 * (k + 1) ≤ (uNegCoeffs (.degGe2 k i)).2.1 := by
  fin_cases i <;> simp [uNegCoeffs] <;> omega

theorem uNegCoeffs_degGe2_c2 (k : ℕ) (i : Fin 14) :
    k + 1 ≤ (uNegCoeffs (.degGe2 k i)).2.2 := by
  fin_cases i <;> simp [uNegCoeffs]

theorem bilinearForm_uNegRoot_a11GradingCartan (s : UNegIdx) :
    bilinearForm (uNegRoot s) a11GradingCartan =
      ((uNegCoeffs s).1 + (uNegCoeffs s).2.1 + (uNegCoeffs s).2.2 : ℕ) := by
  rw [uNegRoot_def, a11GradingCartan_def]; simp; ring

/-! ### 3. PBW spanning, weight-space fiber finiteness, and dimension upper bound -/

/-- Weight $\lambda - j\alpha_0 - \sum_s f(s)\beta_s$ associated to a PBW monomial index `(f, j)`.
-/
def uNegWeight (lam : Cartan) (f : UNegIdx →₀ ℕ) (j : ℕ) : Cartan :=
  lam - (j : ℂ) • alpha0 - f.sum (fun s m ↦ (m : ℂ) • uNegRoot s)

theorem uNegWeight_def (lam : Cartan) (f : UNegIdx →₀ ℕ) (j : ℕ) :
    uNegWeight lam f j = lam - (j : ℂ) • alpha0 - f.sum (fun s m ↦ (m : ℂ) • uNegRoot s) :=
  (rfl)

private lemma bilinearForm_uNegWeight_a11GradingCartan (lam : Cartan) (f : UNegIdx →₀ ℕ) (j : ℕ) :
    bilinearForm (uNegWeight lam f j) a11GradingCartan =
      bilinearForm lam a11GradingCartan -
        ((j + f.sum (fun s m ↦ m * ((uNegCoeffs s).1 + (uNegCoeffs s).2.1 +
          (uNegCoeffs s).2.2)) : ℕ) : ℂ) := by
  rw [uNegWeight_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply]
  have hα0 : bilinearForm alpha0 a11GradingCartan = 1 := by
    rw [a11GradingCartan_def]; simp; norm_num
  have hsum : bilinearForm (f.sum fun s m ↦ (m : ℂ) • uNegRoot s) a11GradingCartan =
      ((f.sum fun s m ↦ m * ((uNegCoeffs s).1 + (uNegCoeffs s).2.1 +
        (uNegCoeffs s).2.2) : ℕ) : ℂ) := by
    rw [Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, bilinearForm_uNegRoot_a11GradingCartan, smul_eq_mul,
      Nat.cast_mul]
  rw [hα0, hsum, smul_eq_mul, mul_one, Nat.cast_add]; ring

theorem finite_uNegWeight_fullFiber (lam : Cartan) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    Set.Finite { p : (UNegIdx →₀ ℕ) × ℕ | a11Weight (uNegWeight lam p.1 p.2) = mu } := by
  let S := { p : (UNegIdx →₀ ℕ) × ℕ | a11Weight (uNegWeight lam p.1 p.2) = mu }
  change S.Finite
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let deg (s : UNegIdx) : ℕ := (uNegCoeffs s).1 + (uNegCoeffs s).2.1 + (uNegCoeffs s).2.2
    let N : ℕ := p₀.2 + p₀.1.sum fun s m ↦ m * deg s
    let B : Finset UNegIdx := (Finset.univ.image UNegIdx.deg0) ∪ (Finset.univ.image UNegIdx.deg1) ∪
      ((Finset.range N).biUnion fun k ↦ Finset.univ.image (UNegIdx.degGe2 k))
    have hmem_deg : ∀ p ∈ S, p.2 + p.1.sum (fun s m ↦ m * deg s) = N := fun p hp ↦ by
      have h1 := DFunLike.congr_fun hp (affCartanEquiv a11GradingCartan)
      have h0 := DFunLike.congr_fun hp₀ (affCartanEquiv a11GradingCartan)
      rw [a11Weight_apply_affCartanEquiv, bilinearForm_uNegWeight_a11GradingCartan] at h1 h0
      exact Nat.cast_injective (show ((p.2 + p.1.sum fun s m ↦ m * deg s : ℕ) : ℂ) = (N : ℂ) by
        dsimp only [N, deg]; linear_combination h0 - h1)
    let φ : S → (B → Fin (N + 1)) × Fin (N + 1) := fun p ↦
      (fun s ↦ ⟨p.1.1 s.1, Nat.lt_succ_of_le <| by
        have hN := hmem_deg p.1 p.2
        by_cases hs : s.1 ∈ p.1.1.support
        · have hdeg1 : 1 ≤ deg s.1 := by have := uNegCoeffs_pos s.1; dsimp [deg]; omega
          have := Nat.le_mul_of_pos_right (p.1.1 s.1) hdeg1
          have hle2 : p.1.1 s.1 * deg s.1 ≤ p.1.1.sum fun t m ↦ m * deg t :=
            Finset.single_le_sum (f := fun t ↦ p.1.1 t * deg t) (fun _ _ ↦ Nat.zero_le _) hs
          omega
        · rw [Finsupp.notMem_support_iff.mp hs]; exact Nat.zero_le N⟩,
       ⟨p.1.2, Nat.lt_succ_of_le <| by have hN := hmem_deg p.1 p.2; omega⟩)
    refine Set.finite_coe_iff.mp (Finite.of_injective φ fun p q hpq ↦ ?_)
    have hsup : ∀ r ∈ S, r.1.support ⊆ B := fun r hr s hs ↦ by
      have hN := hmem_deg r hr
      have hle : deg s ≤ r.1.sum fun t m ↦ m * deg t :=
        (Nat.le_mul_of_pos_left (deg s) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))).trans
          (Finset.single_le_sum (f := fun t ↦ r.1 t * deg t) (fun _ _ ↦ Nat.zero_le _) hs)
      cases s with
      | deg0 _ | deg1 _ => simp [B]
      | degGe2 k i =>
        have hc2 := uNegCoeffs_degGe2_c2 k i
        have hkN : k < N := by
          have : deg (UNegIdx.degGe2 k i) ≤ N := le_trans hle (by omega)
          dsimp only [deg] at this; omega
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkN,
          by simp⟩)
    apply Subtype.ext; apply Prod.ext
    · ext s; by_cases hs : s ∈ B
      · exact congrArg Fin.val (congrFun (Prod.mk.inj hpq).1 ⟨s, hs⟩)
      · rw [Finsupp.notMem_support_iff.mp fun h ↦ hs (hsup p.1 p.2 h),
          Finsupp.notMem_support_iff.mp fun h ↦ hs (hsup q.1 q.2 h)]
    · exact congrArg Fin.val (Prod.mk.inj hpq).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Finite set of all PBW monomial indices `(f, j)` contributing to the `mu`-weight space of
`A11Irred lam p₀`. -/
def a11FullFiber (lam : Cartan) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    Finset ((UNegIdx →₀ ℕ) × ℕ) :=
  (finite_uNegWeight_fullFiber lam mu).toFinset

@[simp, grind =] theorem mem_a11FullFiber_iff {lam : Cartan} {mu : ↥a11Triangular.H →ₗ[ℂ] ℂ}
    {p : (UNegIdx →₀ ℕ) × ℕ} :
    p ∈ a11FullFiber lam mu ↔ a11Weight (uNegWeight lam p.1 p.2) = mu :=
  Set.Finite.mem_toFinset _

theorem finite_uNegWeight_fiber (lam : Cartan) (n : ℕ) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    Set.Finite { p : (UNegIdx →₀ ℕ) × Fin (n + 1) | a11Weight (uNegWeight lam p.1 p.2) = mu } :=
  (finite_uNegWeight_fullFiber lam mu).preimage fun _ _ _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2)

/-- Finite set of PBW monomial indices `(f, j)` contributing to the `mu`-weight space of
`A11Irred lam p₀` when `(n : ℂ) = bilinearForm lam alpha0`. -/
def a11Alpha0Fiber (lam : Cartan) (n : ℕ) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    Finset ((UNegIdx →₀ ℕ) × Fin (n + 1)) :=
  (finite_uNegWeight_fiber lam n mu).toFinset

@[simp, grind =] theorem mem_a11Alpha0Fiber_iff {lam : Cartan} {n : ℕ}
    {mu : ↥a11Triangular.H →ₗ[ℂ] ℂ} {p : (UNegIdx →₀ ℕ) × Fin (n + 1)} :
    p ∈ a11Alpha0Fiber lam n mu ↔ a11Weight (uNegWeight lam p.1 p.2) = mu :=
  Set.Finite.mem_toFinset _

private def listInvs {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: l => (l.filter (fun b ↦ decide (b < a))).length + listInvs l

private lemma listInvs_swap_lt {α : Type*} [LinearOrder α] (u v : List α) {x y : α} (hyx : y < x) :
    listInvs (u ++ y :: x :: v) < listInvs (u ++ x :: y :: v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, listInvs, List.filter_cons, decide_eq_false (not_lt.mpr hyx.le),
      decide_eq_true hyx]; simp; omega
  | cons a u ih =>
    simp only [List.cons_append, listInvs]
    have hfilt : ((u ++ y :: x :: v).filter (fun b ↦ decide (b < a))).length =
        ((u ++ x :: y :: v).filter (fun b ↦ decide (b < a))).length := by
      simp only [List.filter_append, List.length_append, List.filter_cons]
      split_ifs <;> simp
    omega

private lemma exists_adj_lt_of_not_pairwise {α : Type*} [LinearOrder α] {w : List α}
    (h : ¬ w.Pairwise (· ≤ ·)) : ∃ u x y v, w = u ++ x :: y :: v ∧ y < x := by
  induction w with
  | nil => exact absurd List.Pairwise.nil h
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.pairwise_singleton _ a) h
    | cons b t' =>
      by_cases hab : a ≤ b
      · have hnot : ¬ (b :: t').Pairwise (· ≤ ·) := fun hp ↦ h <|
          List.pairwise_cons.mpr ⟨fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hab
            · exact hab.trans ((List.pairwise_cons.mp hp).1 z hz'), hp⟩
        obtain ⟨u, x, y, v, heq, hyx⟩ := ih hnot
        exact ⟨a :: u, x, y, v, by simp [heq], hyx⟩
      · exact ⟨[], a, b, t', rfl, not_le.mp hab⟩

private def uNegPBWSpan : Submodule ℂ (EnvelopingSuperalgebra ℂ affineA11Grading) :=
  Submodule.span ℂ (Set.range (pbwMonomial ℂ affineA11Grading uNegGen))

private lemma wordProd_uNeg_mem_pbwSpan :
    ∀ (d inv : ℕ) (w : List UNegIdx), w.length ≤ d → listInvs w ≤ inv →
      wordProd ℂ affineA11Grading uNegGen w ∈ uNegPBWSpan
  | 0, _, w, hd, _ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd), wordProd_nil]
    exact Submodule.subset_span ⟨0, pbwMonomial_zero ℂ affineA11Grading uNegGen⟩
  | d + 1, inv, w, hd, hinv => by
    by_cases hlen : w.length ≤ d
    · exact wordProd_uNeg_mem_pbwSpan d (listInvs w) w hlen le_rfl
    · by_cases hpw : w.Pairwise (· ≤ ·)
      · have hsort : (Multiset.toFinsupp (w : Multiset UNegIdx)).toMultiset.sort (· ≤ ·) = w := by
          rw [Multiset.toFinsupp_toMultiset]
          exact ((Multiset.eq_sort_iff (r := (· ≤ ·))).mpr ⟨hpw, rfl⟩).symm
        rw [show wordProd ℂ affineA11Grading uNegGen w =
            pbwMonomial ℂ affineA11Grading uNegGen (Multiset.toFinsupp (w : Multiset UNegIdx)) by
          rw [pbwMonomial_def, hsort]]
        exact Submodule.subset_span ⟨_, rfl⟩
      · obtain ⟨u, x, y, v, rfl, hyx⟩ := exists_adj_lt_of_not_pairwise hpw
        cases inv with
        | zero => have := listInvs_swap_lt u v hyx; omega
        | succ inv' =>
          have hcomm := sub_eq_iff_eq_add'.mp (envelopingι_supercommutator ℂ affineA11Grading
            (uNegGen_mem_grading x) (uNegGen_mem_grading y))
          have hw : wordProd ℂ affineA11Grading uNegGen (u ++ x :: y :: v) =
              koszulSign (uNegParity x) (uNegParity y) •
                wordProd ℂ affineA11Grading uNegGen (u ++ y :: x :: v) +
                wordProd ℂ affineA11Grading uNegGen u *
                  envelopingι ℂ affineA11Grading
                    (bracket affineA11Grading (uNegGen x) (uNegGen y)) *
                  wordProd ℂ affineA11Grading uNegGen v := by
            rw [wordProd_append, wordProd_append, wordProd_cons, wordProd_cons, wordProd_cons,
              wordProd_cons, ← mul_assoc (envelopingι ℂ affineA11Grading (uNegGen x)),
              ← mul_assoc (envelopingι ℂ affineA11Grading (uNegGen y)), hcomm, add_mul, mul_add]
            rcases Int.units_eq_one_or (koszulSign (uNegParity x) (uNegParity y)) with hu | hu <;>
              simp [hu, mul_assoc]
          rw [hw]; refine add_mem ?_ ?_
          · have hm := wordProd_uNeg_mem_pbwSpan (d + 1) inv' (u ++ y :: x :: v)
              (by simp at hd ⊢; omega) (by have := listInvs_swap_lt u v hyx; omega)
            rcases Int.units_eq_one_or (koszulSign (uNegParity x) (uNegParity y)) with hu | hu <;>
              [simpa [hu] using hm; simpa [hu] using neg_mem hm]
          · have hbr_mem : bracket affineA11Grading (uNegGen x) (uNegGen y) ∈
                Submodule.span ℂ (Set.range uNegGen) := span_range_uNegGen.symm ▸
              bracket_mem_a11UNeg (a11UNeg_le_a11NNeg (uNegGen_mem_a11UNeg x))
                (a11UNeg_le_a11NNeg (uNegGen_mem_a11UNeg y))
            refine Submodule.span_induction (fun _ ⟨z, hz⟩ ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [map_add, mul_add, add_mul]; exact add_mem ha hb)
              (fun c _ _ ha ↦ by
                rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
                exact Submodule.smul_mem _ c ha) hbr_mem
            subst hz
            rw [show wordProd ℂ affineA11Grading uNegGen u *
                envelopingι ℂ affineA11Grading (uNegGen z) *
                wordProd ℂ affineA11Grading uNegGen v =
              wordProd ℂ affineA11Grading uNegGen (u ++ z :: v) by
                rw [wordProd_append, wordProd_cons, mul_assoc]]
            exact wordProd_uNeg_mem_pbwSpan d (listInvs (u ++ z :: v)) (u ++ z :: v)
              (by simp at hd ⊢; omega) le_rfl

private lemma envelopingSubalgebra_a11UNeg_le_uNegPBWSpan :
    (envelopingSubalgebra ℂ affineA11Grading a11UNeg).toSubmodule ≤ uNegPBWSpan := by
  have hmul_sub : ∀ X ∈ a11UNeg, ∀ u ∈ uNegPBWSpan,
      envelopingι ℂ affineA11Grading X * u ∈ uNegPBWSpan := by
    intro X hX u hu; rw [← span_range_uNegGen] at hX
    refine Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ hs ▸ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, add_mul]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by
        rw [map_smul, Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hX
    refine Submodule.span_induction (fun _ ⟨f, hf⟩ ↦ hf ▸ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha) hu
    rw [pbwMonomial_def, ← wordProd_cons]; exact wordProd_uNeg_mem_pbwSpan _ _ _ le_rfl le_rfl
  have hmul_alg : ∀ a ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg, ∀ u ∈ uNegPBWSpan,
      a * u ∈ uNegPBWSpan := by
    intro a ha; rw [envelopingSubalgebra_def] at ha
    induction ha using Algebra.adjoin_induction with
    | mem _ hx => obtain ⟨X, hX, rfl⟩ := hx; exact hmul_sub X hX
    | algebraMap r =>
      intro u hu; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hu
    | add _ _ _ _ h1 h2 => intro u hu; rw [add_mul]; exact add_mem (h1 u hu) (h2 u hu)
    | mul _ _ _ _ h1 h2 => intro u hu; rw [mul_assoc]; exact h1 _ (h2 u hu)
  intro a ha
  simpa using hmul_alg a ha 1 (Submodule.subset_span ⟨0,
    pbwMonomial_zero ℂ affineA11Grading uNegGen⟩)

private lemma a11F0_comm_envelopingSubalgebra_a11UNeg
    {a : EnvelopingSuperalgebra ℂ affineA11Grading}
    (ha : a ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg) :
    ∃ b ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg,
      envelopingι ℂ affineA11Grading a11F0 * a = a * envelopingι ℂ affineA11Grading a11F0 + b := by
  rw [envelopingSubalgebra_def] at ha
  induction ha using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    refine ⟨envelopingι ℂ affineA11Grading (bracket affineA11Grading a11F0 Y),
      envelopingι_mem_envelopingSubalgebra ℂ affineA11Grading
        (bracket_mem_a11UNeg a11F0_mem_a11NNeg (a11UNeg_le_a11NNeg hY)), ?_⟩
    have h0 := envelopingι_supercommutator ℂ affineA11Grading a11F0_mem_zero
      (proj_mem affineA11Grading 0 Y)
    have h1 := envelopingι_supercommutator ℂ affineA11Grading a11F0_mem_zero
      (proj_mem affineA11Grading 1 Y)
    simp only [koszulSign_zero_left, one_smul] at h0 h1
    refine sub_eq_iff_eq_add'.mp ?_
    conv_lhs => rw [← proj_zero_add_proj_one affineA11Grading Y]
    conv_rhs => rw [← proj_zero_add_proj_one affineA11Grading Y]
    simp only [map_add, mul_add, add_mul]; rw [← h0, ← h1]; abel
  | algebraMap r => exact ⟨0, zero_mem _, by rw [add_zero, Algebra.commutes]⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨b₁, hb₁, h1⟩ := ih1; obtain ⟨b₂, hb₂, h2⟩ := ih2
    exact ⟨b₁ + b₂, add_mem hb₁ hb₂, by rw [mul_add, add_mul, h1, h2]; abel⟩
  | mul a₁ a₂ ha₁ ha₂ ih1 ih2 =>
    obtain ⟨b₁, hb₁, h1⟩ := ih1; obtain ⟨b₂, hb₂, h2⟩ := ih2
    have ha₁' : a₁ ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg := by
      rwa [envelopingSubalgebra_def]
    have ha₂' : a₂ ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg := by
      rwa [envelopingSubalgebra_def]
    refine ⟨a₁ * b₂ + b₁ * a₂, add_mem (mul_mem ha₁' hb₂) (mul_mem hb₁ ha₂'), ?_⟩
    calc envelopingι ℂ affineA11Grading a11F0 * (a₁ * a₂)
        = (envelopingι ℂ affineA11Grading a11F0 * a₁) * a₂ := (mul_assoc _ _ _).symm
      _ = (a₁ * envelopingι ℂ affineA11Grading a11F0 + b₁) * a₂ := by rw [h1]
      _ = a₁ * (envelopingι ℂ affineA11Grading a11F0 * a₂) + b₁ * a₂ := by rw [add_mul, mul_assoc]
      _ = a₁ * (a₂ * envelopingι ℂ affineA11Grading a11F0 + b₂) + b₁ * a₂ := by rw [h2]
      _ = a₁ * a₂ * envelopingι ℂ affineA11Grading a11F0 + (a₁ * b₂ + b₁ * a₂) := by
          rw [mul_add, ← mul_assoc, add_assoc]

private lemma envelopingSubalgebra_a11NNeg_le_right_span :
    (envelopingSubalgebra ℂ affineA11Grading a11NNeg).toSubmodule ≤
      Submodule.span ℂ { u | ∃ a ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg,
        ∃ j : ℕ, u = a * envelopingι ℂ affineA11Grading a11F0 ^ j } := by
  let R := Submodule.span ℂ { u | ∃ a ∈ envelopingSubalgebra ℂ affineA11Grading a11UNeg,
    ∃ j : ℕ, u = a * envelopingι ℂ affineA11Grading a11F0 ^ j }
  have hmul_U : ∀ Y ∈ a11UNeg, ∀ u ∈ R, envelopingι ℂ affineA11Grading Y * u ∈ R := fun Y hY u hu ↦
    Submodule.span_induction (fun _ ⟨a, ha, j, hr⟩ ↦ hr ▸ by
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨_, mul_mem (envelopingι_mem_envelopingSubalgebra ℂ _ hY) ha, j,
        rfl⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha) hu
  have hmul_F0 : ∀ u ∈ R, envelopingι ℂ affineA11Grading a11F0 * u ∈ R := fun u hu ↦
    Submodule.span_induction (fun _ ⟨a, ha, j, hr⟩ ↦ hr ▸ by
      obtain ⟨b, hb, hcomm⟩ := a11F0_comm_envelopingSubalgebra_a11UNeg ha
      rw [← mul_assoc, hcomm, add_mul, mul_assoc, ← pow_succ']
      exact add_mem (Submodule.subset_span ⟨a, ha, j + 1, rfl⟩)
        (Submodule.subset_span ⟨b, hb, j, rfl⟩))
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha) hu
  have hmul_N : ∀ X ∈ a11NNeg, ∀ u ∈ R, envelopingι ℂ affineA11Grading X * u ∈ R := by
    intro X hX u hu
    let c : ℂ := psl22Entry01 (X.loop (-1))
    have hY : X - c • a11F0 ∈ a11UNeg := ⟨sub_mem hX (Submodule.smul_mem _ c a11F0_mem_a11NNeg),
      by simp [c, a11F0_def, loopGen_apply, psl22Entry01_psl22E]⟩
    rw [show X = (X - c • a11F0) + c • a11F0 from (sub_add_cancel X _).symm, map_add, map_smul,
      add_mul, Algebra.smul_mul_assoc]
    exact add_mem (hmul_U _ hY u hu) (Submodule.smul_mem _ c (hmul_F0 u hu))
  have hmul_alg : ∀ a ∈ envelopingSubalgebra ℂ affineA11Grading a11NNeg, ∀ u ∈ R, a * u ∈ R := by
    intro a ha; rw [envelopingSubalgebra_def] at ha
    induction ha using Algebra.adjoin_induction with
    | mem _ hx => obtain ⟨X, hX, rfl⟩ := hx; exact hmul_N X hX
    | algebraMap r =>
      intro u hu; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hu
    | add _ _ _ _ h1 h2 => intro u hu; rw [add_mul]; exact add_mem (h1 u hu) (h2 u hu)
    | mul _ _ _ _ h1 h2 => intro u hu; rw [mul_assoc]; exact h1 _ (h2 u hu)
  intro a ha; simpa using hmul_alg a ha 1 (Submodule.subset_span ⟨1, one_mem _, 0, by simp⟩)

private lemma wordProd_uNeg_mem_weightSpace {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] :
    ∀ (w : List UNegIdx) (ν : Cartan) {m : M},
      m ∈ weightSpace a11Triangular ℳ (a11Weight ν) →
      envelopingAct affineA11Grading ℳ (wordProd ℂ affineA11Grading uNegGen w) m ∈
        weightSpace a11Triangular ℳ (a11Weight (ν - (w.map uNegRoot).sum))
  | [], _, _, hm => by simpa using hm
  | s :: w, ν, m, hm => by
    rw [wordProd_cons, map_mul, mul_apply_eq_comp, envelopingAct_ι, List.map_cons,
      List.sum_cons, mem_weightSpace_iff]
    have htail := (mem_weightSpace_iff a11Triangular ℳ).mp (wordProd_uNeg_mem_weightSpace ℳ w ν hm)
    intro h; obtain ⟨u, rfl⟩ := affCartanEquiv.surjective h
    have hcomm := act_bracket_of_mem_zero_left affineA11Grading ℳ
      (a11Triangular.H_even (a11Triangular_H.symm ▸ mem_a11H_iff.mpr ⟨u, rfl⟩))
      (envelopingAct affineA11Grading ℳ (wordProd ℂ affineA11Grading uNegGen w) m) (y := uNegGen s)
    have ht : GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u)
        (envelopingAct affineA11Grading ℳ (wordProd ℂ affineA11Grading uNegGen w) m) =
        bilinearForm (ν - (w.map uNegRoot).sum) u •
          envelopingAct affineA11Grading ℳ (wordProd ℂ affineA11Grading uNegGen w) m := by
      have h1 := htail (affCartanEquiv u)
      rwa [coe_affCartanEquiv, a11Weight_apply_affCartanEquiv] at h1
    rw [coe_affCartanEquiv,
      ← sub_add_cancel (GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) _)
        (GradedLieSupermodule.act affineA11Grading ℳ (uNegGen s) _), ← hcomm,
      bracket_affCartanMap_uNegGen, map_smul, LinearMap.smul_apply, ht, map_smul, ← add_smul]
    congr 1; rw [a11Weight_apply_affCartanEquiv, map_sub, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.sub_apply, LinearMap.add_apply]; ring

private lemma finsupp_sum_uNegRoot_eq_sort_sum (f : UNegIdx →₀ ℕ) :
    ((f.toMultiset.sort (· ≤ ·)).map uNegRoot).sum =
      f.sum (fun s m ↦ (m : ℂ) • uNegRoot s) := by
  rw [show ((f.toMultiset.sort (· ≤ ·)).map uNegRoot).sum = (f.toMultiset.map uNegRoot).sum by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [Nat.cast_add, add_smul])]
  | single s m =>
    rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.sum_single_index (by simp), Nat.cast_smul_eq_nsmul]

private lemma weightSpace_sum_eq_zero_of_ne {P M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule ℂ affineA11Grading ℳ] (e : P → M) (w : P → ↥a11Triangular.H →ₗ[ℂ] ℂ)
    (he : ∀ p, e p ∈ weightSpace a11Triangular ℳ (w p)) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ)
    (s : Finset P) :
    ∀ (f : P → ℂ), (∀ p ∈ s, w p ≠ mu) →
      (∑ p ∈ s, f p • e p) ∈ weightSpace a11Triangular ℳ mu → ∑ p ∈ s, f p • e p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert q s' hq ih =>
    intro f hne hmem
    have hex : ∃ h : ↥a11Triangular.H, w q h ≠ mu h := by
      by_contra hall; push Not at hall
      exact hne q (Finset.mem_insert_self q s') (LinearMap.ext hall)
    obtain ⟨h, hh⟩ := hex
    let y : M := ∑ p ∈ insert q s', f p • e p
    let y' : M := GradedLieSupermodule.act affineA11Grading ℳ (h : AffineA11Alg) y - (w q h) • y
    have hy'_eq : y' = (mu h - w q h) • y := by
      dsimp only [y']; rw [(mem_weightSpace_iff a11Triangular ℳ).mp hmem h, sub_smul]
    have hy'_sum : y' = ∑ p ∈ s', (f p * (w p h - w q h)) • e p := by
      dsimp only [y', y]
      rw [Finset.sum_insert hq, map_add, map_sum, smul_add, Finset.smul_sum, add_sub_add_comm,
        map_smul, (mem_weightSpace_iff a11Triangular ℳ).mp (he q) h, smul_smul, smul_smul,
        mul_comm (f q), sub_self, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, (mem_weightSpace_iff a11Triangular ℳ).mp (he p) h, smul_smul, smul_smul,
        ← sub_smul]; congr 1; ring
    have hy'0 : y' = 0 := hy'_sum.trans <| ih (fun p ↦ f p * (w p h - w q h))
      (fun p hp ↦ hne p (Finset.mem_insert_of_mem hp))
      (hy'_sum ▸ hy'_eq ▸ Submodule.smul_mem _ _ hmem)
    exact (smul_eq_zero.mp (hy'_eq.symm.trans hy'0)).resolve_left (sub_ne_zero.mpr hh.symm)

private def a11PBWVec (lam : Cartan) (p₀ : ZMod 2) (f : UNegIdx →₀ ℕ) (j : ℕ) :
    A11Irred lam p₀ :=
  envelopingAct affineA11Grading (a11IrredGrading lam p₀)
    (pbwMonomial ℂ affineA11Grading uNegGen f * envelopingι ℂ affineA11Grading a11F0 ^ j)
    (superIrreducibleGenerator a11Triangular (a11Weight lam) p₀)

private lemma a11PBWVec_mem_weightSpace (lam : Cartan) (p₀ : ZMod 2) (f : UNegIdx →₀ ℕ)
    (j : ℕ) :
    a11PBWVec lam p₀ f j ∈
      weightSpace a11Triangular (a11IrredGrading lam p₀) (a11Weight (uNegWeight lam f j)) := by
  let ℳ := a11IrredGrading lam p₀
  let v := superIrreducibleGenerator a11Triangular (a11Weight lam) p₀
  have hv := isHighestWeightSuperVector_superIrreducibleGenerator a11Triangular (a11Weight lam) p₀
  have hvH : ∀ u : Cartan, GradedLieSupermodule.act affineA11Grading ℳ (affCartanMap u) v =
      bilinearForm lam u • v := fun u ↦ by
    have h1 := hv.act_H (affCartanEquiv u)
    rwa [coe_affCartanEquiv, a11Weight_apply_affCartanEquiv] at h1
  dsimp only [a11PBWVec]; rw [map_mul, mul_apply_eq_comp, pbwMonomial_def]
  have hj_wt : envelopingAct affineA11Grading ℳ (envelopingι ℂ affineA11Grading a11F0 ^ j) v ∈
      weightSpace a11Triangular ℳ (a11Weight (lam - (j : ℂ) • alpha0)) := by
    rw [mem_weightSpace_iff]; intro h; obtain ⟨u, rfl⟩ := affCartanEquiv.surjective h
    rw [coe_affCartanEquiv,
      a11Weight_apply_affCartanEquiv]; exact act_affCartanMap_pow_a11F0 ℳ hvH u j
  have hpbw := wordProd_uNeg_mem_weightSpace ℳ (f.toMultiset.sort (· ≤ ·))
    (lam - (j : ℂ) • alpha0) hj_wt
  rwa [finsupp_sum_uNegRoot_eq_sort_sum, ← uNegWeight_def] at hpbw

private lemma span_a11PBWVec_eq_top (lam : Cartan) (p₀ : ZMod 2) :
    Submodule.span ℂ (Set.range fun p : (UNegIdx →₀ ℕ) × ℕ ↦ a11PBWVec lam p₀ p.1 p.2) =
      ⊤ := by
  let ℳ := a11IrredGrading lam p₀
  let _v := superIrreducibleGenerator a11Triangular (a11Weight lam) p₀
  have hv := isHighestWeightSuperVector_superIrreducibleGenerator a11Triangular (a11Weight lam) p₀
  rw [eq_top_iff]; intro x _
  obtain ⟨u, hu⟩ := (mem_envelopingOrbit_iff affineA11Grading ℳ).mp
    ((envelopingOrbit_superIrreducibleGenerator a11Triangular (a11Weight lam) p₀).symm ▸
      Submodule.mem_top (x := x))
  have hmul := envelopingSubalgebra_mul_eq_top affineA11Grading a11Triangular.nNeg_graded
    a11Triangular.nNeg_sub a11Triangular.borel_graded a11Triangular.borel_sub
    (a11Triangular.borelSubmodule_def ▸ a11Triangular.isCompl)
  have hu' : u ∈ (envelopingSubalgebra ℂ affineA11Grading a11Triangular.nNeg).toSubmodule *
      (envelopingSubalgebra ℂ affineA11Grading a11Triangular.borelSubmodule).toSubmodule :=
    hmul.symm ▸ Submodule.mem_top
  rw [← hu]
  refine Submodule.mul_induction_on hu' (fun a ha b hb ↦ ?_)
    (fun _ _ hy hz ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem hy hz)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (envelopingAct_borel_mem_span a11Triangular ℳ hv hb)
  rw [map_mul, mul_apply_eq_comp, ← hc, map_smul]; refine Submodule.smul_mem _ c ?_
  have ha' := envelopingSubalgebra_a11NNeg_le_right_span (a11Triangular_nNeg ▸ ha)
  refine Submodule.span_induction (fun _ ⟨a₀, ha₀, j, hr⟩ ↦ hr ▸ ?_) (by simp)
    (fun _ _ _ _ hy hz ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem hy hz)
    (fun s _ _ hy ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ s hy) ha'
  refine Submodule.span_induction
    (fun _ ⟨f, hf⟩ ↦ hf ▸ Submodule.subset_span ⟨(f, j), rfl⟩) (by simp)
    (fun _ _ _ _ hy hz ↦ by rw [add_mul, map_add, LinearMap.add_apply]; exact add_mem hy hz)
    (fun s _ _ hy ↦ by
      rw [Algebra.smul_mul_assoc, map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ s hy)
    (envelopingSubalgebra_a11UNeg_le_uNegPBWSpan ha₀)

private lemma weightSpace_le_span_of_top {P : Type*} (lam : Cartan) (p₀ : ZMod 2)
    (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) (F : Finset P) (fOf : P → UNegIdx →₀ ℕ) (jOf : P → ℕ)
    (hF : ∀ p, p ∈ F ↔ a11Weight (uNegWeight lam (fOf p) (jOf p)) = mu)
    (htop : Submodule.span ℂ (Set.range fun p ↦ a11PBWVec lam p₀ (fOf p) (jOf p)) = ⊤) :
    weightSpace a11Triangular (a11IrredGrading lam p₀) mu ≤
      Submodule.span ℂ ((fun p ↦ a11PBWVec lam p₀ (fOf p) (jOf p)) '' (F : Set P)) := by
  classical
  let ℳ := a11IrredGrading lam p₀
  let e : P → A11Irred lam p₀ := fun p ↦ a11PBWVec lam p₀ (fOf p) (jOf p)
  intro x hx
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (htop.symm ▸ Submodule.mem_top (x := x))
  rw [← hc] at hx ⊢
  let A := c.support.filter fun p ↦ a11Weight (uNegWeight lam (fOf p) (jOf p)) = mu
  let B := c.support.filter fun p ↦ a11Weight (uNegWeight lam (fOf p) (jOf p)) ≠ mu
  have hsplit : c.sum (fun p r ↦ r • e p) = (∑ p ∈ A, c p • e p) + (∑ p ∈ B, c p • e p) := by
    rw [Finsupp.sum]; simpa [A, B] using (Finset.sum_filter_add_sum_filter_not c.support
      (fun p ↦ a11Weight (uNegWeight lam (fOf p) (jOf p)) = mu) (fun p ↦ c p • e p)).symm
  have hA_wt : (∑ p ∈ A, c p • e p) ∈ weightSpace a11Triangular ℳ mu :=
    Submodule.sum_mem _ fun p hp ↦
    Submodule.smul_mem _ _ ((Finset.mem_filter.mp hp).2 ▸ a11PBWVec_mem_weightSpace lam p₀ _ _)
  have hB0 : ∑ p ∈ B, c p • e p = 0 := weightSpace_sum_eq_zero_of_ne ℳ e
    (fun p ↦ a11Weight (uNegWeight lam (fOf p) (jOf p)))
      (fun p ↦ a11PBWVec_mem_weightSpace lam p₀ _ _)
    mu B (fun p ↦ c p) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (by have h := sub_mem hx hA_wt; rwa [hsplit, add_sub_cancel_left] at h)
  rw [hsplit, hB0, add_zero]
  exact Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
    ⟨p, (hF p).mpr (Finset.mem_filter.mp hp).2, rfl⟩

private lemma weightSpace_le_span_a11FullFiber (lam : Cartan) (p₀ : ZMod 2)
    (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    weightSpace a11Triangular (a11IrredGrading lam p₀) mu ≤
      Submodule.span ℂ ((fun p : (UNegIdx →₀ ℕ) × ℕ ↦ a11PBWVec lam p₀ p.1 p.2) ''
        (a11FullFiber lam mu : Set _)) :=
  weightSpace_le_span_of_top lam p₀ mu (a11FullFiber lam mu) Prod.fst Prod.snd
    (fun _ ↦ mem_a11FullFiber_iff) (span_a11PBWVec_eq_top lam p₀)

private lemma weightSpace_le_span_a11Alpha0Fiber (lam : Cartan) {n : ℕ}
    (hn : (n : ℂ) = bilinearForm lam alpha0) (p₀ : ZMod 2) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    weightSpace a11Triangular (a11IrredGrading lam p₀) mu ≤
      Submodule.span ℂ ((fun p : (UNegIdx →₀ ℕ) × Fin (n + 1) ↦
        a11PBWVec lam p₀ p.1 (p.2 : ℕ)) '' (a11Alpha0Fiber lam n mu : Set _)) := by
  refine weightSpace_le_span_of_top lam p₀ mu (a11Alpha0Fiber lam n mu) Prod.fst (fun p ↦ p.2)
    (fun _ ↦ mem_a11Alpha0Fiber_iff) ?_
  rw [eq_top_iff, ← span_a11PBWVec_eq_top lam p₀]
  refine Submodule.span_le.mpr fun _ ⟨⟨f, j⟩, hj⟩ ↦ hj ▸ ?_
  by_cases hjlt : j < n + 1
  · exact Submodule.subset_span ⟨(f, ⟨j, hjlt⟩), rfl⟩
  · have hpow : envelopingι ℂ affineA11Grading a11F0 ^ j =
        envelopingι ℂ affineA11Grading a11F0 ^ (j - (n + 1)) *
          envelopingι ℂ affineA11Grading a11F0 ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (not_lt.mp hjlt)]
    dsimp only [a11PBWVec]
    rw [hpow, ← mul_assoc, map_mul, mul_apply_eq_comp,
      a11F0_pow_succ_act_irredGenerator_eq_zero lam hn p₀, map_zero]
    exact zero_mem _

private lemma finite_weightSpace_and_finrank_le {P : Type*} (lam : Cartan) (p₀ : ZMod 2)
    (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) (F : Finset P) (fOf : P → UNegIdx →₀ ℕ) (jOf : P → ℕ)
    (hle0 : weightSpace a11Triangular (a11IrredGrading lam p₀) mu ≤
      Submodule.span ℂ ((fun p ↦ a11PBWVec lam p₀ (fOf p) (jOf p)) '' (F : Set P))) :
    Module.Finite ℂ ↥(weightSpace a11Triangular (a11IrredGrading lam p₀) mu) ∧
      weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu +
        weightOddDim a11Triangular (a11IrredGrading lam p₀) mu ≤ F.card := by
  classical
  let ℳ := a11IrredGrading lam p₀
  let W := weightSpace a11Triangular ℳ mu
  let e : P → A11Irred lam p₀ := fun p ↦ a11PBWVec lam p₀ (fOf p) (jOf p)
  let S : Submodule ℂ (A11Irred lam p₀) := Submodule.span ℂ ((F.image e : Finset _) : Set _)
  have hle : W ≤ S := by rwa [← Finset.coe_image] at hle0
  have : Module.Finite ℂ ↥S := Module.Finite.span_of_finite ℂ (F.image e).finite_toSet
  have hW_fin : Module.Finite ℂ ↥W :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  have hW_rank : Module.finrank ℂ ↥W ≤ F.card :=
    (Submodule.finrank_mono hle).trans
      ((finrank_span_finset_le_card (R := ℂ) (F.image e)).trans Finset.card_image_le)
  have : Module.Finite ℂ ↥(W ⊓ ℳ 0) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective inf_le_left)
  have : Module.Finite ℂ ↥(W ⊓ ℳ 1) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective inf_le_left)
  have hsup : (W ⊓ ℳ 0) ⊔ (W ⊓ ℳ 1) = W := le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦
    proj_zero_add_proj_one ℳ x ▸ Submodule.add_mem_sup
      ⟨isGradedSubmodule_weightSpace a11Triangular ℳ mu 0 x hx, proj_mem ℳ 0 x⟩
      ⟨isGradedSubmodule_weightSpace a11Triangular ℳ mu 1 x hx, proj_mem ℳ 1 x⟩
  have hinf : (W ⊓ ℳ 0) ⊓ (W ⊓ ℳ 1) = ⊥ := eq_bot_iff.mpr fun _ ⟨⟨_, hx0⟩, ⟨_, hx1⟩⟩ ↦
    (Submodule.mem_bot ℂ).mpr (eq_zero_of_mem_of_mem_add_one ℳ hx0 (by simpa using hx1))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ ℳ 0) (W ⊓ ℳ 1)
  rw [hsup, hinf, finrank_bot, add_zero] at hadd; rw [weightEvenDim_def, weightOddDim_def]
  exact ⟨hW_fin, by
    change Module.finrank ℂ ↥(W ⊓ ℳ 0) + Module.finrank ℂ ↥(W ⊓ ℳ 1) ≤ F.card
    change Module.finrank ℂ ↥W ≤ F.card at hW_rank; omega⟩

theorem weightEvenDim_add_weightOddDim_le_card_a11FullFiber (lam : Cartan) (p₀ : ZMod 2)
    (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu +
        weightOddDim a11Triangular (a11IrredGrading lam p₀) mu ≤
      (a11FullFiber lam mu).card :=
  (finite_weightSpace_and_finrank_le lam p₀ mu (a11FullFiber lam mu) Prod.fst Prod.snd
    (weightSpace_le_span_a11FullFiber lam p₀ mu)).2

theorem hasFiniteWeightSpaces_a11Irred (lam : Cartan) (p₀ : ZMod 2) :
    HasFiniteWeightSpaces a11Triangular (a11IrredGrading lam p₀) :=
  (hasFiniteWeightSpaces_def a11Triangular (a11IrredGrading lam p₀)).mpr fun mu ↦
    (finite_weightSpace_and_finrank_le lam p₀ mu (a11FullFiber lam mu) Prod.fst Prod.snd
      (weightSpace_le_span_a11FullFiber lam p₀ mu)).1

theorem weightEvenDim_add_weightOddDim_le_card_a11Alpha0Fiber (lam : Cartan) {n : ℕ}
    (hn : (n : ℂ) = bilinearForm lam alpha0) (p₀ : ZMod 2) (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu +
        weightOddDim a11Triangular (a11IrredGrading lam p₀) mu ≤
      (a11Alpha0Fiber lam n mu).card :=
  (finite_weightSpace_and_finrank_le lam p₀ mu (a11Alpha0Fiber lam n mu) Prod.fst (fun p ↦ p.2)
    (weightSpace_le_span_a11Alpha0Fiber lam hn p₀ mu)).2

theorem hasFiniteWeightSpaces_a11Irred_of_isIntegrableAt_alpha0 (lam : Cartan)
    (hα0 : IsIntegrableAt lam alpha0) (p₀ : ZMod 2) :
    HasFiniteWeightSpaces a11Triangular (a11IrredGrading lam p₀) := by
  rw [hasFiniteWeightSpaces_def]
  obtain ⟨_, n, hn⟩ := (isIntegrableAt_iff (u := lam) (α := alpha0)).mp hα0
  have hn' : (n : ℂ) = bilinearForm lam alpha0 := by
    rw [show bilinearForm alpha0 alpha0 = 2 by simp] at hn; linear_combination hn
  exact fun mu ↦ (finite_weightSpace_and_finrank_le lam p₀ mu (a11Alpha0Fiber lam n mu) Prod.fst
    (fun p ↦ p.2) (weightSpace_le_span_a11Alpha0Fiber lam hn' p₀ mu)).1

end PaperLib.Algebra.Lie.AffineA11
