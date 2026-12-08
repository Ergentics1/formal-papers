module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Staircase Young Diagrams and the Harris–Tu Skew-Symmetric Pfaffian Degree Formula

This module develops the closed hook-length theory of staircase Young diagrams $\delta_p =
(p, p - 1, \dots, 1)$ and studies the closed-form $\mathbb{N}$-valued Harris–Tu degree formula
associated to skew-symmetric matrices of rank at most $2 r$ in $\mathbb{P}^{\binom{n}{2} - 1}$:

1. **Staircase Young diagrams and hook lengths** (`YoungDiagram.staircase`): `(i, j) ∈ staircase p
   ↔ i + j < p`, self-conjugacy, closed row/column lengths and cell count $\binom{p + 1}{2}$, exact
   hook length $2 (p - i - j) - 1$, specialization of `TauCeti.card_boundedSSYT_mul_prod_hookLength`
   and `TauCeti.eval_one_diagramSchurPoly_eq_prod_div`, and $2$-adic divisibility
   `YoungDiagram.two_pow_choose_dvd_prod_content_staircase`.
2. **Harris–Tu Pfaffian degree formula**: closed-form $\mathbb{N}$ formulas for the ambient
   projective dimension `skewSymProjectiveDim`, expected codimension `skewSymDegeneracyCodim`
   $\binom{n - 2 r}{2}$, and Harris–Tu degree `skewSymDegeneracyDegree`, proved to be an exact
   integer quotient in $\mathbb{N}$ via the $2^{\binom{n - 2 r}{2}}$ bridge to
   `TauCeti.BoundedSSYT` and `TauCeti.diagramSchurPoly`.
3. **Specializations and threefold numerics**: evaluations of `skewSymDegeneracyDegree` at $r = 0$
   (value $1$), $r = 1$ (Catalan specialization `catalan (n - 2)`), corank $k \le 3$ ($n / 2$,
   $(n - 1) n (n + 1) / 24$, and values $5, 42, 14$ at $(5, 1), (7, 1), (7, 2)$), Rødland and
   Kanazawa–Miura numerical identities, and `[Nontrivial]` / `[CharZero]` witnesses.

## Main declarations

- `YoungDiagram.cells_staircase`, `YoungDiagram.mem_staircase_iff`,
  `YoungDiagram.staircase_transpose`, `YoungDiagram.rowLen_staircase`,
  `YoungDiagram.colLen_staircase`, `YoungDiagram.card_staircase_eq_choose`,
  `YoungDiagram.hookLength_staircase`,
  `YoungDiagram.card_boundedSSYT_staircase_mul_prod_hookLength`,
  `YoungDiagram.eval_one_diagramSchurPoly_staircase_eq_prod_div`,
  `YoungDiagram.card_boundedSSYT_staircase_mul_prod_choose`,
  `YoungDiagram.two_pow_choose_dvd_prod_content_staircase`,
  `YoungDiagram.two_pow_choose_dvd_card_boundedSSYT_staircase`
- `AlgebraicGeometry.skewSymProjectiveDim`, `AlgebraicGeometry.skewSymDegeneracyCodim`,
  `AlgebraicGeometry.skewSymDegeneracyDegree`,
  `AlgebraicGeometry.prod_central_choose_dvd_prod_choose`,
  `AlgebraicGeometry.skewSymDegeneracyDegree_mul_prod_choose`,
  `AlgebraicGeometry.cast_skewSymDegeneracyDegree_mul_prod_choose`,
  `AlgebraicGeometry.skewSymDegeneracyDegree_eq_prod_div`,
  `AlgebraicGeometry.two_pow_mul_skewSymDegeneracyDegree_eq_card_boundedSSYT`,
  `AlgebraicGeometry.cast_two_pow_mul_skewSymDegeneracyDegree_eq_eval_one_diagramSchurPoly`
- Specializations and witnesses: `skewSymDegeneracyDegree_zero_right`,
  `skewSymDegeneracyDegree_one_right`, `skewSymDegeneracyDegree_of_sub_eq_two`,
  `skewSymDegeneracyDegree_of_sub_eq_three`, `rodland_pfaffian_calabiYau_numerics`,
  `kanazawaMiura_completeIntersection_numerics`, `skewSymDegeneracyDegree_witness_nontrivial`,
  `skewSymDegeneracyDegree_witness_charZero`
-/

@[expose] public section

/-! ### Staircase Young diagrams and closed hook-length identities -/

namespace YoungDiagram

open Finset Nat

/-- The `i`-th row of `YoungDiagram.staircase p` has length `p - i`. -/
@[simp, grind =]
theorem rowLen_staircase (p i : ℕ) : (staircase p).rowLen i = p - i := by
  rw [staircase_def, rowLen_shiftedStaircase, zero_add]
  split_ifs <;> omega

/-- Membership in `YoungDiagram.staircase p` is characterized by `c.1 + c.2 < p`. -/
@[simp, grind =]
theorem mem_staircase_iff {p : ℕ} {c : ℕ × ℕ} : c ∈ staircase p ↔ c.1 + c.2 < p := by
  rw [mem_iff_lt_rowLen, rowLen_staircase]; omega

/-- Cells of `YoungDiagram.staircase p` as a filtered finite product. -/
theorem cells_staircase (p : ℕ) :
    (staircase p).cells = (Finset.range p ×ˢ Finset.range p).filter fun c ↦ c.1 + c.2 < p := by
  ext c
  simp only [mem_cells, mem_staircase_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The staircase Young diagram is self-conjugate: `(staircase p).transpose = staircase p`. -/
@[simp]
theorem staircase_transpose (p : ℕ) : (staircase p).transpose = staircase p := by
  ext c; simp [add_comm]

/-- The `j`-th column of `YoungDiagram.staircase p` has length `p - j`. -/
@[simp, grind =]
theorem colLen_staircase (p j : ℕ) : (staircase p).colLen j = p - j := by
  rw [← rowLen_transpose, staircase_transpose, rowLen_staircase]

private lemma sum_range_add_one_eq_choose (p : ℕ) :
    ∑ i ∈ Finset.range p, (i + 1) = (p + 1).choose 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (p + 1) 1, Nat.choose_one_right]; ring

/-- The staircase Young diagram `YoungDiagram.staircase p` has `(p + 1).choose 2` cells. -/
theorem card_staircase_eq_choose (p : ℕ) : (staircase p).card = (p + 1).choose 2 :=
  card_staircase p

/-- Monotonicity of `YoungDiagram.staircase` in the order `p`. -/
theorem staircase_mono {p q : ℕ} (hpq : p ≤ q) : staircase p ≤ staircase q := fun _ hc ↦
  mem_staircase_iff.mpr (lt_of_lt_of_le (mem_staircase_iff.mp hc) hpq)

/-- Exact hook length on `YoungDiagram.staircase p`: every cell `c ∈ staircase p` has odd hook
length `2 * (p - c.1 - c.2) - 1`. -/
theorem hookLength_staircase {p : ℕ} {c : ℕ × ℕ} (hc : c ∈ staircase p) :
    (staircase p).hookLength c = 2 * (p - c.1 - c.2) - 1 := by
  rw [mem_staircase_iff] at hc
  rw [hookLength_def, armLength_def, legLength_def, rowLen_staircase, colLen_staircase]; omega

/-- Every hook length of `YoungDiagram.staircase p` is odd, so their product is odd. -/
theorem odd_prod_hookLength_staircase (p : ℕ) :
    Odd (∏ c ∈ (staircase p).cells, (staircase p).hookLength c) := by
  refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun c hc ↦ ?_
  have hcm : c ∈ staircase p := (mem_cells c).mp hc
  have hlt : c.1 + c.2 < p := mem_staircase_iff.mp hcm
  rw [hookLength_staircase hcm]; exact ⟨p - c.1 - c.2 - 1, by omega⟩

/-- Specialization of `TauCeti.card_boundedSSYT_mul_prod_hookLength` to
`YoungDiagram.staircase p`. -/
theorem card_boundedSSYT_staircase_mul_prod_hookLength {n p : ℕ} (hp : p ≤ n) :
    Nat.card (TauCeti.BoundedSSYT n (staircase p)) *
        ∏ c ∈ (staircase p).cells, (2 * (p - c.1 - c.2) - 1) =
      ∏ c ∈ (staircase p).cells, (n + c.2 - c.1) := by
  have hcol : (staircase p).colLen 0 ≤ n := by rw [colLen_staircase, Nat.sub_zero]; exact hp
  have hhook : ∏ c ∈ (staircase p).cells, (staircase p).hookLength c =
      ∏ c ∈ (staircase p).cells, (2 * (p - c.1 - c.2) - 1) :=
    Finset.prod_congr rfl fun c hc ↦ hookLength_staircase ((mem_cells c).mp hc)
  rw [← hhook]
  exact TauCeti.card_boundedSSYT_mul_prod_hookLength hcol

/-- Specialization of `TauCeti.eval_one_diagramSchurPoly_eq_prod_div` to
`YoungDiagram.staircase p`. -/
theorem eval_one_diagramSchurPoly_staircase_eq_prod_div {K : Type*} [Field K] [CharZero K]
    {n p : ℕ} (hp : p ≤ n) :
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K (staircase p)) =
      ∏ c ∈ (staircase p).cells,
        (((n : K) + c.2 - c.1) / ((2 * (p - c.1 - c.2) - 1 : ℕ) : K)) := by
  have hcol : (staircase p).colLen 0 ≤ n := by rw [colLen_staircase, Nat.sub_zero]; exact hp
  rw [TauCeti.eval_one_diagramSchurPoly_eq_prod_div hcol]
  exact Finset.prod_congr rfl fun c hc ↦ by rw [hookLength_staircase ((mem_cells c).mp hc)]

private theorem two_mul_factorial_eq_mul_prod_odd (m : ℕ) :
    Nat.factorial (2 * m) = Nat.factorial m * 2 ^ m * ∏ j ∈ Finset.range m, (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_add, Nat.mul_one, Nat.factorial_succ, Nat.factorial_succ, ih,
      Finset.prod_range_succ, Nat.factorial_succ, pow_succ]; ring

private theorem factorial_mul_central_choose (m : ℕ) :
    Nat.factorial m * (2 * m).choose m = 2 ^ m * ∏ j ∈ Finset.range m, (2 * j + 1) := by
  refine Nat.mul_right_cancel (Nat.factorial_pos m) ?_
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega, two_mul_factorial_eq_mul_prod_odd] at hch
  linarith [hch]

/-- Exact identity relating the central binomial product `∏_{i=0}^{p-1} \binom{2i+2}{i+1}` and the
hook-length product of `YoungDiagram.staircase p`. -/
theorem prod_hookLength_staircase_mul_pow_two (p : ℕ) :
    (∏ j ∈ Finset.range p, Nat.factorial (p - j)) *
        (∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1)) =
      2 ^ (p + 1).choose 2 * ∏ c ∈ (staircase p).cells, (staircase p).hookLength c := by
  have hfac : ∏ j ∈ Finset.range p, Nat.factorial (p - j) =
      ∏ i ∈ Finset.range p, Nat.factorial (i + 1) := by
    rw [← Finset.prod_range_reflect (fun i ↦ Nat.factorial (i + 1)) p]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have hi' : i < p := Finset.mem_range.mp hi; rw [show p - 1 - i + 1 = p - i by omega]
  have hpow : ∏ i ∈ Finset.range p, 2 ^ (i + 1) = 2 ^ (p + 1).choose 2 := by
    rw [Finset.prod_pow_eq_pow_sum, sum_range_add_one_eq_choose]
  have hhook : ∏ c ∈ (staircase p).cells, (staircase p).hookLength c =
      ∏ i ∈ Finset.range p, ∏ j ∈ Finset.range (i + 1), (2 * j + 1) := by
    rw [prod_cells_eq_prod_range (staircase p) (by rw [colLen_staircase, Nat.sub_zero]),
      ← Finset.prod_range_reflect (fun i ↦ ∏ j ∈ Finset.range (i + 1), (2 * j + 1)) p]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < p := Finset.mem_range.mp hi
    rw [rowLen_staircase, show p - 1 - i + 1 = p - i by omega,
      ← Finset.prod_range_reflect (fun j ↦ 2 * j + 1) (p - i)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < p - i := Finset.mem_range.mp hj
    rw [hookLength_staircase (mem_staircase_iff.mpr (by omega))]; omega
  have hstep : ∏ i ∈ Finset.range p, Nat.factorial (i + 1) * (2 * i + 2).choose (i + 1) =
      ∏ i ∈ Finset.range p, 2 ^ (i + 1) * ∏ j ∈ Finset.range (i + 1), (2 * j + 1) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simpa [Nat.mul_add, Nat.mul_one] using factorial_mul_central_choose (i + 1)
  rw [hfac, ← Finset.prod_mul_distrib, hstep, Finset.prod_mul_distrib, hpow, hhook]

/-- Column-wise factorization of the shifted contents on `YoungDiagram.staircase p`. -/
theorem prod_content_staircase (n p : ℕ) :
    ∏ c ∈ (staircase p).cells, (n + c.2 - c.1) =
      (∏ j ∈ Finset.range p, Nat.factorial (p - j)) *
        ∏ j ∈ Finset.range p, (n + j).choose (p - j) := by
  have hswap : ∏ c ∈ (staircase p).cells, (n + c.2 - c.1) =
      ∏ c ∈ (staircase p).cells, (n + c.1 - c.2) :=
    Finset.prod_equiv (Equiv.prodComm ℕ ℕ)
      (fun c ↦ by simp [mem_staircase_iff, add_comm]) (fun _ _ ↦ rfl)
  rw [hswap, prod_cells_eq_prod_range (staircase p) (by rw [colLen_staircase, Nat.sub_zero]),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [rowLen_staircase]; dsimp only; rw [← Nat.descFactorial_eq_prod_range]
  exact Nat.descFactorial_eq_factorial_mul_choose (n + j) (p - j)

/-- Binomial-product identity for bounded semistandard Young tableaux of staircase shape
`YoungDiagram.staircase p` when `p ≤ n`. -/
theorem card_boundedSSYT_staircase_mul_prod_choose {n p : ℕ} (hp : p ≤ n) :
    Nat.card (TauCeti.BoundedSSYT n (staircase p)) *
        ∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1) =
      2 ^ (p + 1).choose 2 * ∏ i ∈ Finset.range p, (n + i).choose (p - i) := by
  refine Nat.mul_left_cancel
    (Finset.prod_pos (s := Finset.range p) fun j _ ↦ Nat.factorial_pos (p - j)) ?_
  have hcol : (staircase p).colLen 0 ≤ n := by rw [colLen_staircase, Nat.sub_zero]; exact hp
  have h1 := prod_hookLength_staircase_mul_pow_two p
  have h2 := TauCeti.card_boundedSSYT_mul_prod_hookLength hcol
  have h3 := prod_content_staircase n p
  calc
    (∏ j ∈ Finset.range p, Nat.factorial (p - j)) *
        (Nat.card (TauCeti.BoundedSSYT n (staircase p)) *
          ∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1))
      = 2 ^ (p + 1).choose 2 *
          (Nat.card (TauCeti.BoundedSSYT n (staircase p)) *
            ∏ c ∈ (staircase p).cells, (staircase p).hookLength c) := by
        rw [mul_left_comm, h1]; ring
    _ = (∏ j ∈ Finset.range p, Nat.factorial (p - j)) *
          (2 ^ (p + 1).choose 2 * ∏ j ∈ Finset.range p, (n + j).choose (p - j)) := by
        rw [h2, h3]; ring

private lemma prod_mul_prod_dvd_prod_of_disjoint_images {α β : Type*}
    (s₁ s₂ : Finset α) {S : Finset β} (f₁ f₂ : α → β) (g : β → ℕ)
    (hf₁ : Set.InjOn f₁ s₁) (hf₂ : Set.InjOn f₂ s₂)
    (hs₁ : ∀ x ∈ s₁, f₁ x ∈ S) (hs₂ : ∀ x ∈ s₂, f₂ x ∈ S)
    (hdisj : ∀ x ∈ s₁, ∀ y ∈ s₂, f₁ x ≠ f₂ y) :
    (∏ x ∈ s₁, g (f₁ x)) * (∏ x ∈ s₂, g (f₂ x)) ∣ ∏ y ∈ S, g y := by
  classical
  have hdisj_img : Disjoint (s₁.image f₁) (s₂.image f₂) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h2
    exact hdisj x hx y hy heq.symm
  have hsub : s₁.image f₁ ∪ s₂.image f₂ ⊆ S :=
    Finset.union_subset (Finset.image_subset_iff.mpr hs₁) (Finset.image_subset_iff.mpr hs₂)
  rw [← Finset.prod_image hf₁, ← Finset.prod_image hf₂, ← Finset.prod_union hdisj_img,
    ← Finset.prod_sdiff hsub]
  exact dvd_mul_left _ _

private lemma prod_content_sub_dvd {a b k : ℕ} (hab : a ≤ b) :
    ∏ c ∈ (staircase a).cells, (k + c.2 - c.1) ∣ ∏ c ∈ (staircase b).cells, (k + c.2 - c.1) := by
  rw [← Finset.prod_sdiff (cells_subset_iff.mpr (staircase_mono hab))]; exact dvd_mul_left _ _

private lemma two_mul_choose_two_succ (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (m + 1) m,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd, Nat.mul_comm]

private lemma prod_staircase_scale_two (q n m : ℕ) (f : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ c ∈ (staircase q).cells, n + (f c).2 - (f c).1 = 2 * (m + c.2 - c.1)) :
    ∏ c ∈ (staircase q).cells, (n + (f c).2 - (f c).1) =
      2 ^ (q + 1).choose 2 * ∏ c ∈ (staircase q).cells, (m + c.2 - c.1) := by
  rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const,
    ← card_staircase_eq_choose]

private lemma dvd_staircase_affine_step {a b p m₁ m₂ e₁ e₂ : ℕ} (n u₁ v₁ u₂ v₂ : ℕ)
    (hne : u₁ ≠ u₂) (hu₁ : u₁ ≤ 1) (hu₂ : u₂ ≤ 1)
    (hs₁ : ∀ c ∈ (staircase a).cells, (2 * c.1 + u₁, 2 * c.2 + v₁) ∈ (staircase p).cells)
    (hs₂ : ∀ c ∈ (staircase b).cells, (2 * c.1 + u₂, 2 * c.2 + v₂) ∈ (staircase p).cells)
    (hscale₁ : ∀ c ∈ (staircase a).cells,
      n + (2 * c.2 + v₁) - (2 * c.1 + u₁) = 2 * (m₁ + c.2 - c.1))
    (hscale₂ : ∀ c ∈ (staircase b).cells,
      n + (2 * c.2 + v₂) - (2 * c.1 + u₂) = 2 * (m₂ + c.2 - c.1))
    (hd₁ : 2 ^ e₁ ∣ ∏ c ∈ (staircase a).cells, (m₁ + c.2 - c.1))
    (hd₂ : 2 ^ e₂ ∣ ∏ c ∈ (staircase b).cells, (m₂ + c.2 - c.1))
    (hexp : (p + 1).choose 2 ≤ (a + 1).choose 2 + (b + 1).choose 2 + (e₁ + e₂)) :
    2 ^ (p + 1).choose 2 ∣ ∏ c ∈ (staircase p).cells, (n + c.2 - c.1) := by
  let f₁ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (2 * c.1 + u₁, 2 * c.2 + v₁)
  let f₂ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (2 * c.1 + u₂, 2 * c.2 + v₂)
  have hdvd_prod := prod_mul_prod_dvd_prod_of_disjoint_images (staircase a).cells
    (staircase b).cells f₁ f₂ (fun c ↦ n + c.2 - c.1)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [f₁, Prod.mk.injEq] at h; ext <;> omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [f₂, Prod.mk.injEq] at h; ext <;> omega)
    hs₁ hs₂ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [f₁, f₂, Prod.mk.injEq] at h; omega)
  refine (Nat.pow_dvd_pow 2 hexp).trans (dvd_trans ?_ hdvd_prod)
  rw [prod_staircase_scale_two a n m₁ f₁ hscale₁, prod_staircase_scale_two b n m₂ f₂ hscale₂,
    pow_add, pow_add, pow_add]
  have hmul : 2 ^ (a + 1).choose 2 * 2 ^ (b + 1).choose 2 * (2 ^ e₁ * 2 ^ e₂) ∣
      2 ^ (a + 1).choose 2 * 2 ^ (b + 1).choose 2 *
        ((∏ c ∈ (staircase a).cells, (m₁ + c.2 - c.1)) *
          (∏ c ∈ (staircase b).cells, (m₂ + c.2 - c.1))) :=
    mul_dvd_mul_left _ (mul_dvd_mul hd₁ hd₂)
  convert hmul using 1; ring

/-- Exact $2$-adic divisibility of the shifted-content product on `YoungDiagram.staircase p`:
whenever `p + 1 ≤ n` and `n - (p + 1)` is even, `2 ^ (p + 1).choose 2` divides
`∏ c ∈ (staircase p).cells, (n + c.2 - c.1)`. -/
theorem two_pow_choose_dvd_prod_content_staircase :
    ∀ p n : ℕ, p + 1 ≤ n → Even (n - (p + 1)) →
      2 ^ (p + 1).choose 2 ∣ ∏ c ∈ (staircase p).cells, (n + c.2 - c.1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro n hpn hpar
    rcases p with _ | _ | p'
    · simp
    · have hcells : (staircase 1).cells = {(0, 0)} := by
        ext ⟨i, j⟩
        simp only [mem_cells, mem_staircase_iff, Finset.mem_singleton, Prod.mk.injEq]; omega
      rw [hcells, Finset.prod_singleton]
      have hev : Even n := by rw [show n = n - 2 + 2 by omega]; exact hpar.add even_two
      simpa using hev.two_dvd
    · rcases Nat.even_or_odd' p' with ⟨q, rfl | rfl⟩
      · obtain ⟨r, hr⟩ := hpar
        obtain rfl : n = 2 * (q + 1 + r) + 1 := by omega
        set m : ℕ := q + 1 + r
        have hexp : (2 * q + 2 + 1).choose 2 ≤
            (q + 1 + 1).choose 2 + (q + 1 + 1).choose 2 +
              ((q + 1 + 1).choose 2 + (q + 1).choose 2) := by
          have h1 := two_mul_choose_two_succ (q + 1); have h2 := two_mul_choose_two_succ q
          have h3 := two_mul_choose_two_succ (2 * q + 2); nlinarith
        have hstep {e₁ e₂ : ℕ}
            (hd₁ : 2 ^ e₁ ∣ ∏ c ∈ (staircase (q + 1)).cells, (m + 1 + c.2 - c.1))
            (hd₂ : 2 ^ e₂ ∣ ∏ c ∈ (staircase (q + 1)).cells, (m + c.2 - c.1))
            (he : (2 * q + 2 + 1).choose 2 ≤
              (q + 1 + 1).choose 2 + (q + 1 + 1).choose 2 + (e₁ + e₂)) :=
          dvd_staircase_affine_step (2 * m + 1) 0 1 1 0 (by omega) (by omega) (by omega)
            (fun c hc ↦ by rw [mem_cells, mem_staircase_iff] at hc ⊢; omega)
            (fun c hc ↦ by rw [mem_cells, mem_staircase_iff] at hc ⊢; omega)
            (fun c hc ↦ by have hcm := mem_staircase_iff.mp ((mem_cells c).mp hc); omega)
            (fun c hc ↦ by have hcm := mem_staircase_iff.mp ((mem_cells c).mp hc); omega)
            hd₁ hd₂ he
        by_cases hm : Even (m - (q + 1))
        · exact hstep
            (ih (q + 1) (by omega) (m + 1) (by omega)
              (by simpa [show m + 1 - (q + 1 + 1) = m - (q + 1) by omega] using hm))
            ((ih q (by omega) m (by omega) hm).trans (prod_content_sub_dvd (Nat.le_succ q))) hexp
        · have hodd : Odd (m - (q + 1)) := Nat.not_even_iff_odd.mp hm
          have h1lt : 1 ≤ m - (q + 1) := hodd.pos
          exact hstep
            ((ih q (by omega) (m + 1) (by omega) (by
              rw [show m + 1 - (q + 1) = m - (q + 1) + 1 by omega]; exact hodd.add_one)).trans
              (prod_content_sub_dvd (Nat.le_succ q)))
            (ih (q + 1) (by omega) m (by omega) (by rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩))
            (by rw [add_comm ((q + 1).choose 2)]; exact hexp)
      · obtain ⟨r, hr⟩ := hpar
        obtain rfl : n = 2 * (q + 2 + r) := by omega
        set m : ℕ := q + 2 + r
        have hstep {e₁ e₂ : ℕ}
            (hd₁ : 2 ^ e₁ ∣ ∏ c ∈ (staircase (q + 2)).cells, (m + c.2 - c.1))
            (hd₂ : 2 ^ e₂ ∣ ∏ c ∈ (staircase (q + 1)).cells, (m + c.2 - c.1))
            (he : (2 * q + 1 + 2 + 1).choose 2 ≤
              (q + 2 + 1).choose 2 + (q + 1 + 1).choose 2 + (e₁ + e₂)) :=
          dvd_staircase_affine_step (2 * m) 0 0 1 1 (by omega) (by omega) (by omega)
            (fun c hc ↦ by rw [mem_cells, mem_staircase_iff] at hc ⊢; omega)
            (fun c hc ↦ by rw [mem_cells, mem_staircase_iff] at hc ⊢; omega)
            (fun c hc ↦ by have hcm := mem_staircase_iff.mp ((mem_cells c).mp hc); omega)
            (fun c hc ↦ by have hcm := mem_staircase_iff.mp ((mem_cells c).mp hc); omega)
            hd₁ hd₂ he
        by_cases hm : Even (m - (q + 2))
        · exact hstep
            ((ih (q + 1) (by omega) m (by omega) hm).trans (prod_content_sub_dvd (Nat.le_succ _)))
            (ih (q + 1) (by omega) m (by omega) hm)
            (by
              have h1 := two_mul_choose_two_succ (q + 2); have h2 := two_mul_choose_two_succ (q + 1)
              have h3 := two_mul_choose_two_succ (2 * q + 3)
              rw [show 2 * q + 1 + 2 + 1 = 2 * q + 3 + 1 by omega]; nlinarith)
        · have hodd : Odd (m - (q + 2)) := Nat.not_even_iff_odd.mp hm
          have h1lt : 1 ≤ m - (q + 2) := hodd.pos
          exact hstep
            (ih (q + 2) (by omega) m (by omega) (by rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩))
            ((ih q (by omega) m (by omega) (by
              rw [show m - (q + 1) = m - (q + 2) + 1 by omega]; exact hodd.add_one)).trans
              (prod_content_sub_dvd (Nat.le_succ q)))
            (by
              have h1 := two_mul_choose_two_succ (q + 2); have h2 := two_mul_choose_two_succ (q + 1)
              have h3 := two_mul_choose_two_succ q; have h4 := two_mul_choose_two_succ (2 * q + 3)
              rw [show 2 * q + 1 + 2 + 1 = 2 * q + 3 + 1 by omega]; nlinarith)

/-- Whenever `p + 1 ≤ n` and `n - (p + 1)` is even, `2 ^ (p + 1).choose 2` divides
`Nat.card (TauCeti.BoundedSSYT n (staircase p))`. -/
theorem two_pow_choose_dvd_card_boundedSSYT_staircase {p n : ℕ} (hpn : p + 1 ≤ n)
    (hpar : Even (n - (p + 1))) :
    2 ^ (p + 1).choose 2 ∣ Nat.card (TauCeti.BoundedSSYT n (staircase p)) := by
  have hcol : (staircase p).colLen 0 ≤ n := by
    rw [colLen_staircase, Nat.sub_zero]; exact (Nat.le_succ p).trans hpn
  have hcop : Nat.Coprime (2 ^ (p + 1).choose 2)
      (∏ c ∈ (staircase p).cells, (staircase p).hookLength c) :=
    (odd_prod_hookLength_staircase p).coprime_two_right.symm.pow_left _
  have hdvd := two_pow_choose_dvd_prod_content_staircase p n hpn hpar
  rw [← TauCeti.card_boundedSSYT_mul_prod_hookLength hcol] at hdvd
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Positive and negative membership witnesses on `YoungDiagram.staircase 2`. -/
theorem staircase_two_mem_and_notMem :
    (0, 0) ∈ staircase 2 ∧ (1, 1) ∉ staircase 2 ∧ staircase 2 ≠ ⊥ := by
  refine ⟨by simp, by simp, fun h ↦ notMem_bot _ (h ▸ (by simp : (0, 0) ∈ staircase 2))⟩

end YoungDiagram

/-! ### Harris–Tu skew-symmetric degeneracy locus degree formula -/

namespace AlgebraicGeometry

open Finset

/-- Closed-form formula `\binom{n}{2} - 1` for the projective dimension of
`\mathbb{P}(\bigwedge^2 K^n)`. -/
def skewSymProjectiveDim (n : ℕ) : ℕ := n.choose 2 - 1

/-- Unfolds `AlgebraicGeometry.skewSymProjectiveDim`. -/
theorem skewSymProjectiveDim_def (n : ℕ) : skewSymProjectiveDim n = n.choose 2 - 1 := (rfl)

/-- The ambient skew-symmetric projective dimension vanishes at `n = 0`. -/
@[simp, grind =]
theorem skewSymProjectiveDim_zero : skewSymProjectiveDim 0 = 0 := by simp [skewSymProjectiveDim_def]

/-- The ambient skew-symmetric projective dimension vanishes at `n = 1`. -/
@[simp, grind =]
theorem skewSymProjectiveDim_one : skewSymProjectiveDim 1 = 0 := by simp [skewSymProjectiveDim_def]

/-- For `2 ≤ n`, `skewSymProjectiveDim n + 1 = n.choose 2`. -/
theorem skewSymProjectiveDim_add_one {n : ℕ} (hn : 2 ≤ n) :
    skewSymProjectiveDim n + 1 = n.choose 2 := by
  have hpos : 1 ≤ n.choose 2 := Nat.choose_pos hn; rw [skewSymProjectiveDim_def]; omega

/-- Closed-form formula `\binom{n - 2 r}{2}` for the expected codimension of the degeneracy
locus of `n × n` skew-symmetric matrices of rank at most `2 r`. -/
def skewSymDegeneracyCodim (n r : ℕ) : ℕ := (n - 2 * r).choose 2

/-- Unfolds `AlgebraicGeometry.skewSymDegeneracyCodim`. -/
theorem skewSymDegeneracyCodim_def (n r : ℕ) :
    skewSymDegeneracyCodim n r = (n - 2 * r).choose 2 := (rfl)

/-- The skew-symmetric degeneracy codimension vanishes whenever `n ≤ 2 * r + 1`. -/
@[simp, grind =]
theorem skewSymDegeneracyCodim_eq_zero_of_le {n r : ℕ} (h : n ≤ 2 * r + 1) :
    skewSymDegeneracyCodim n r = 0 := by
  rw [skewSymDegeneracyCodim_def, Nat.choose_eq_zero_of_lt (by omega)]

/-- At `r = 0`, the skew-symmetric degeneracy codimension equals `n.choose 2`. -/
@[simp, grind =]
theorem skewSymDegeneracyCodim_zero_right (n : ℕ) :
    skewSymDegeneracyCodim n 0 = n.choose 2 := by simp [skewSymDegeneracyCodim_def]

/-- For `n = 2 * r + 2`, `skewSymDegeneracyCodim (2 * r + 2) r = 1`. -/
@[simp, grind =]
theorem skewSymDegeneracyCodim_two_mul_add_two (r : ℕ) :
    skewSymDegeneracyCodim (2 * r + 2) r = 1 := by
  rw [skewSymDegeneracyCodim_def, show 2 * r + 2 - 2 * r = 2 by omega]; decide

/-- For `n = 2 * r + 3`, `skewSymDegeneracyCodim (2 * r + 3) r = 3`. -/
@[simp, grind =]
theorem skewSymDegeneracyCodim_two_mul_add_three (r : ℕ) :
    skewSymDegeneracyCodim (2 * r + 3) r = 3 := by
  rw [skewSymDegeneracyCodim_def, show 2 * r + 3 - 2 * r = 3 by omega]; decide

/-- The skew-symmetric degeneracy codimension is positive iff `2 * r + 2 ≤ n`. -/
@[simp, grind =]
theorem skewSymDegeneracyCodim_pos_iff {n r : ℕ} :
    0 < skewSymDegeneracyCodim n r ↔ 2 * r + 2 ≤ n := by
  rw [skewSymDegeneracyCodim_def]
  refine ⟨fun h ↦ by
    by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega)] at h; exact Nat.lt_irrefl 0 h,
    fun h ↦ Nat.choose_pos (by omega)⟩

/-- Closed-form **Harris–Tu degree formula** in `ℕ` for the degeneracy locus of `n × n`
skew-symmetric matrices of rank at most `2 r`, guarded to `0` when `n < 2 * r`. -/
def skewSymDegeneracyDegree (n r : ℕ) : ℕ :=
  if 2 * r ≤ n then
    let k := n - 2 * r
    (∏ i ∈ Finset.range (k - 1), (n + i).choose (k - 1 - i)) /
      (∏ i ∈ Finset.range (k - 1), (2 * i + 2).choose (i + 1))
  else 0

/-- Unfolds `AlgebraicGeometry.skewSymDegeneracyDegree`. -/
theorem skewSymDegeneracyDegree_def (n r : ℕ) :
    skewSymDegeneracyDegree n r =
      if 2 * r ≤ n then
        let k := n - 2 * r
        (∏ i ∈ Finset.range (k - 1), (n + i).choose (k - 1 - i)) /
          (∏ i ∈ Finset.range (k - 1), (2 * i + 2).choose (i + 1))
      else 0 := (rfl)

/-- Out-of-range guard: `skewSymDegeneracyDegree n r = 0` whenever `n < 2 * r`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_eq_zero_of_lt {n r : ℕ} (h : n < 2 * r) :
    skewSymDegeneracyDegree n r = 0 := by
  rw [skewSymDegeneracyDegree_def, ite_eq_right]; intro hle; omega

private lemma prod_central_choose_pos (m : ℕ) :
    0 < ∏ i ∈ Finset.range m, (2 * i + 2).choose (i + 1) :=
  Finset.prod_pos fun i _ ↦ Nat.choose_pos (by omega)

/-- Exact divisibility in the Harris–Tu formula for `2 * r ≤ n`. -/
theorem prod_central_choose_dvd_prod_choose {n r : ℕ} (h : 2 * r ≤ n) :
    (∏ i ∈ Finset.range (n - 2 * r - 1), (2 * i + 2).choose (i + 1)) ∣
      (∏ i ∈ Finset.range (n - 2 * r - 1), (n + i).choose (n - 2 * r - 1 - i)) := by
  by_cases h1 : n - 2 * r ≤ 1
  · simp [show n - 2 * r - 1 = 0 by omega]
  · set p : ℕ := n - 2 * r - 1
    obtain ⟨M, hM⟩ := YoungDiagram.two_pow_choose_dvd_card_boundedSSYT_staircase (p := p) (n := n)
      (by omega) ⟨r, by omega⟩
    have hid := YoungDiagram.card_boundedSSYT_staircase_mul_prod_choose (by omega : p ≤ n)
    rw [hM] at hid
    refine ⟨M, Nat.mul_left_cancel (pow_pos Nat.two_pos ((p + 1).choose 2)) ?_⟩
    calc
      2 ^ (p + 1).choose 2 * ∏ i ∈ Finset.range p, (n + i).choose (p - i)
        = (2 ^ (p + 1).choose 2 * M) * ∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1) :=
          hid.symm
      _ = 2 ^ (p + 1).choose 2 * ((∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1)) * M) := by ring

/-- Exact multiplicative Harris–Tu formula in `ℕ` for `2 * r ≤ n`. -/
theorem skewSymDegeneracyDegree_mul_prod_choose {n r : ℕ} (h : 2 * r ≤ n) :
    skewSymDegeneracyDegree n r *
        ∏ i ∈ Finset.range (n - 2 * r - 1), (2 * i + 2).choose (i + 1) =
      ∏ i ∈ Finset.range (n - 2 * r - 1), (n + i).choose (n - 2 * r - 1 - i) := by
  rw [skewSymDegeneracyDegree_def, ite_eq_left h]
  exact Nat.div_mul_cancel (prod_central_choose_dvd_prod_choose h)

/-- Multiplicative Harris–Tu identity cast into any commutative semiring `R` (in particular `ℚ`). -/
theorem cast_skewSymDegeneracyDegree_mul_prod_choose {R : Type*} [CommSemiring R] {n r : ℕ}
    (h : 2 * r ≤ n) :
    (skewSymDegeneracyDegree n r : R) *
        ∏ i ∈ Finset.range (n - 2 * r - 1), ((2 * i + 2).choose (i + 1) : R) =
      ∏ i ∈ Finset.range (n - 2 * r - 1), ((n + i).choose (n - 2 * r - 1 - i) : R) := by
  have hnat := congrArg (Nat.cast : ℕ → R) (skewSymDegeneracyDegree_mul_prod_choose h)
  simpa only [Nat.cast_mul, Nat.cast_prod] using hnat

/-- Quotient form of the Harris–Tu formula over any characteristic-zero field `K`. -/
theorem skewSymDegeneracyDegree_eq_prod_div {K : Type*} [Field K] [CharZero K] {n r : ℕ}
    (h : 2 * r ≤ n) :
    (skewSymDegeneracyDegree n r : K) =
      (∏ i ∈ Finset.range (n - 2 * r - 1), ((n + i).choose (n - 2 * r - 1 - i) : K)) /
        ∏ i ∈ Finset.range (n - 2 * r - 1), ((2 * i + 2).choose (i + 1) : K) := by
  have hden_ne : (∏ i ∈ Finset.range (n - 2 * r - 1), ((2 * i + 2).choose (i + 1) : K)) ≠ 0 := by
    rw [← Nat.cast_prod]; exact Nat.cast_ne_zero.mpr (prod_central_choose_pos _).ne'
  exact eq_div_of_mul_eq hden_ne (cast_skewSymDegeneracyDegree_mul_prod_choose h)

/-- `skewSymDegeneracyDegree n r` is strictly positive if and only if `2 * r ≤ n`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_pos_iff {n r : ℕ} :
    0 < skewSymDegeneracyDegree n r ↔ 2 * r ≤ n := by
  refine ⟨fun hpos ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt; rw [skewSymDegeneracyDegree_eq_zero_of_lt (not_le.mp hlt)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · have hnum_pos :
        0 < ∏ i ∈ Finset.range (n - 2 * r - 1), (n + i).choose (n - 2 * r - 1 - i) :=
      Finset.prod_pos fun i hi ↦ Nat.choose_pos (by have hi' := Finset.mem_range.mp hi; omega)
    rw [← skewSymDegeneracyDegree_mul_prod_choose hle] at hnum_pos
    exact Nat.pos_of_mul_pos_right hnum_pos

/-- **Tableau bridge in `ℕ`**: for `2 * r ≤ n`,
`2 ^ (n - 2 * r).choose 2 * skewSymDegeneracyDegree n r =
Nat.card (BoundedSSYT n (staircase (n - 2 * r - 1)))`. -/
theorem two_pow_mul_skewSymDegeneracyDegree_eq_card_boundedSSYT {n r : ℕ} (h : 2 * r ≤ n) :
    2 ^ (n - 2 * r).choose 2 * skewSymDegeneracyDegree n r =
      Nat.card (TauCeti.BoundedSSYT n (YoungDiagram.staircase (n - 2 * r - 1))) := by
  set p : ℕ := n - 2 * r - 1
  have hchoose : (p + 1).choose 2 = (n - 2 * r).choose 2 := by
    by_cases h0 : n - 2 * r = 0
    · simp [p, h0]
    · rw [show p + 1 = n - 2 * r by omega]
  refine Nat.mul_right_cancel (prod_central_choose_pos p) ?_
  rw [mul_assoc, skewSymDegeneracyDegree_mul_prod_choose h, ← hchoose,
    YoungDiagram.card_boundedSSYT_staircase_mul_prod_choose (by omega : p ≤ n)]

/-- **Schur-polynomial bridge**: over any commutative semiring `R` (in particular `ℚ`), for
`2 * r ≤ n`, evaluating `diagramSchurPoly n R (staircase (n - 2 * r - 1))` at `1` gives
`2 ^ (n - 2 * r).choose 2 * skewSymDegeneracyDegree n r`. -/
theorem cast_two_pow_mul_skewSymDegeneracyDegree_eq_eval_one_diagramSchurPoly
    {R : Type*} [CommSemiring R] {n r : ℕ} (h : 2 * r ≤ n) :
    ((2 ^ (n - 2 * r).choose 2 * skewSymDegeneracyDegree n r : ℕ) : R) =
      MvPolynomial.eval (fun _ ↦ (1 : R))
        (TauCeti.diagramSchurPoly n R (YoungDiagram.staircase (n - 2 * r - 1))) := by
  rw [TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT,
    two_pow_mul_skewSymDegeneracyDegree_eq_card_boundedSSYT h]

/-! ### Classical specializations and enumerative threefold numerics -/

/-- At `n = 2 * r`, `skewSymDegeneracyDegree (2 * r) r = 1`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_two_mul (r : ℕ) :
    skewSymDegeneracyDegree (2 * r) r = 1 := by simp [skewSymDegeneracyDegree_def]

/-- At `n = 2 * r + 1`, `skewSymDegeneracyDegree (2 * r + 1) r = 1`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_two_mul_add_one (r : ℕ) :
    skewSymDegeneracyDegree (2 * r + 1) r = 1 := by simp [skewSymDegeneracyDegree_def]

private lemma prod_factorial_reflect (p : ℕ) :
    ∏ i ∈ Finset.range p, Nat.factorial (p - i) = ∏ i ∈ Finset.range p, Nat.factorial (i + 1) := by
  rw [← Finset.prod_range_reflect (fun i ↦ Nat.factorial (i + 1)) p]
  exact Finset.prod_congr rfl fun i hi ↦ by
    have hi' : i < p := Finset.mem_range.mp hi; rw [show p - 1 - i + 1 = p - i by omega]

private lemma prod_central_choose_mul_factorial_sq (p : ℕ) :
    (∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1)) *
        (∏ i ∈ Finset.range p, Nat.factorial (i + 1)) *
        (∏ i ∈ Finset.range p, Nat.factorial (i + 1)) =
      ∏ i ∈ Finset.range p, Nat.factorial (2 * i + 2) := by
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : i + 1 ≤ 2 * i + 2)
  rw [show 2 * i + 2 - (i + 1) = i + 1 by omega] at hch; simpa [mul_assoc] using hch

private lemma prod_choose_shifted_mul_factorial (a p : ℕ) :
    (∏ i ∈ Finset.range p, (p + a + i).choose (p - i)) *
        (∏ i ∈ Finset.range p, Nat.factorial (i + 1)) *
        (∏ i ∈ Finset.range p, Nat.factorial (2 * i + a)) =
      ∏ i ∈ Finset.range p, Nat.factorial (p + a + i) := by
  rw [← prod_factorial_reflect, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < p := Finset.mem_range.mp hi
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : p - i ≤ p + a + i)
  rw [show p + a + i - (p - i) = 2 * i + a by omega] at hch; simpa [mul_assoc] using hch

private lemma prod_even_mul_odd_range (f : ℕ → ℕ) (p : ℕ) :
    (∏ i ∈ Finset.range p, f (2 * i)) * (∏ i ∈ Finset.range p, f (2 * i + 1)) =
      ∏ t ∈ Finset.range (2 * p), f t := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      ← ih]; ring

/-- At `r = 0`, `skewSymDegeneracyDegree n 0 = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_zero_right (n : ℕ) : skewSymDegeneracyDegree n 0 = 1 := by
  rcases n with _ | p
  · exact skewSymDegeneracyDegree_two_mul 0
  · refine Nat.mul_right_cancel (prod_central_choose_pos p) ?_
    have hmul := skewSymDegeneracyDegree_mul_prod_choose (by omega : 2 * 0 ≤ p + 1)
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_one_sub_one] at hmul
    rw [hmul, one_mul]
    let F : ℕ := ∏ i ∈ Finset.range p, Nat.factorial (i + 1)
    let O : ℕ := ∏ i ∈ Finset.range p, Nat.factorial (2 * i + 1)
    have hpos : 0 < F * F * O := Nat.mul_pos
      (Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    have hsplit : ∏ t ∈ Finset.range (2 * p), Nat.factorial (t + 1) =
        F * ∏ i ∈ Finset.range p, Nat.factorial (p + 1 + i) := by
      rw [show 2 * p = p + p by omega, Finset.prod_range_add]
      exact congrArg (F * ·) (Finset.prod_congr rfl fun i _ ↦ by congr 1; omega)
    have heven : O * ∏ i ∈ Finset.range p, Nat.factorial (2 * i + 2) =
        ∏ t ∈ Finset.range (2 * p), Nat.factorial (t + 1) := by
      simpa [O] using prod_even_mul_odd_range (fun t ↦ Nat.factorial (t + 1)) p
    refine Nat.mul_right_cancel hpos ?_
    have hlhs : (∏ i ∈ Finset.range p, (p + 1 + i).choose (p - i)) * (F * F * O) =
        F * ∏ i ∈ Finset.range p, Nat.factorial (p + 1 + i) := by
      rw [← prod_choose_shifted_mul_factorial 1 p]; ring
    have hrhs : (∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1)) * (F * F * O) =
        O * ∏ i ∈ Finset.range p, Nat.factorial (2 * i + 2) := by
      rw [← prod_central_choose_mul_factorial_sq p]; ring
    rw [hlhs, hrhs, ← hsplit, heven]

private lemma catalan_mul_factorial_mul_factorial (m : ℕ) :
    catalan m * (Nat.factorial m * Nat.factorial (m + 1)) = Nat.factorial (2 * m) := by
  have hcb : m.centralBinom * (Nat.factorial m * Nat.factorial m) = Nat.factorial (2 * m) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega, mul_assoc] at hch; exact hch
  rw [Nat.factorial_succ m, ← hcb, ← succ_mul_catalan_eq_centralBinom]; ring

/-- **Catalan specialization** (corresponding to the Plücker degree of `Gr(2, n)`): for
`2 ≤ n`, `skewSymDegeneracyDegree n 1 = catalan (n - 2)`. -/
theorem skewSymDegeneracyDegree_one_right {n : ℕ} (hn : 2 ≤ n) :
    skewSymDegeneracyDegree n 1 = catalan (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using skewSymDegeneracyDegree_two_mul 1
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
    rw [show p + 3 - 2 = p + 1 by omega]
    have hfac_pos : 0 < Nat.factorial (p + 1) * Nat.factorial (p + 2) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hcat : catalan (p + 1) * (Nat.factorial (p + 1) * Nat.factorial (p + 2)) =
        Nat.factorial (2 * p + 2) := by
      simpa [Nat.mul_add, Nat.mul_one] using catalan_mul_factorial_mul_factorial (p + 1)
    let F : ℕ := ∏ i ∈ Finset.range p, Nat.factorial (i + 1)
    let E : ℕ := ∏ i ∈ Finset.range p, Nat.factorial (2 * i + 3)
    have hFE_pos : 0 < F * F * E := Nat.mul_pos
      (Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    have hshift : Nat.factorial (p + 1) * F = ∏ t ∈ Finset.range p, Nat.factorial (t + 2) := by
      rw [mul_comm, ← Finset.prod_range_succ, Finset.prod_range_succ', Nat.zero_add,
        Nat.factorial_one, mul_one]
    have hsplit : ∏ t ∈ Finset.range (2 * p + 1), Nat.factorial (t + 2) =
        (∏ t ∈ Finset.range p, Nat.factorial (t + 2)) * Nat.factorial (p + 2) *
          ∏ i ∈ Finset.range p, Nat.factorial (p + 3 + i) := by
      rw [show 2 * p + 1 = p + 1 + p by omega, Finset.prod_range_add, Finset.prod_range_succ]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by congr 1; omega
    have heven : (∏ i ∈ Finset.range p, Nat.factorial (2 * i + 2)) * E =
        ∏ t ∈ Finset.range (2 * p), Nat.factorial (t + 2) := by
      simpa [E] using prod_even_mul_odd_range (fun t ↦ Nat.factorial (t + 2)) p
    have hid : (Nat.factorial (p + 1) * Nat.factorial (p + 2)) *
          (∏ i ∈ Finset.range p, (p + 3 + i).choose (p - i)) =
        Nat.factorial (2 * p + 2) * ∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1) := by
      refine Nat.mul_right_cancel hFE_pos ?_
      have hlhs : ((Nat.factorial (p + 1) * Nat.factorial (p + 2)) *
            (∏ i ∈ Finset.range p, (p + 3 + i).choose (p - i))) * (F * F * E) =
          ∏ t ∈ Finset.range (2 * p + 1), Nat.factorial (t + 2) := by
        rw [hsplit, ← hshift, ← prod_choose_shifted_mul_factorial 3 p]; ring
      have hrhs : (Nat.factorial (2 * p + 2) * ∏ i ∈ Finset.range p, (2 * i + 2).choose (i + 1)) *
            (F * F * E) = ∏ t ∈ Finset.range (2 * p + 1), Nat.factorial (t + 2) := by
        rw [Finset.prod_range_succ, ← heven, ← prod_central_choose_mul_factorial_sq p]; ring
      exact hlhs.trans hrhs.symm
    refine Nat.mul_right_cancel (Nat.mul_pos (prod_central_choose_pos p) hfac_pos) ?_
    have hmul := skewSymDegeneracyDegree_mul_prod_choose (n := p + 3) (r := 1) (by omega)
    rw [show p + 3 - 2 * 1 - 1 = p by omega] at hmul
    rw [← mul_assoc, hmul, mul_comm _ (Nat.factorial (p + 1) * Nat.factorial (p + 2)), hid, ← hcat]
    ring

/-- For `n = 2 * r + 2`, `skewSymDegeneracyDegree (2 * r + 2) r = r + 1`. -/
@[simp, grind =]
theorem skewSymDegeneracyDegree_two_mul_add_two (r : ℕ) :
    skewSymDegeneracyDegree (2 * r + 2) r = r + 1 := by
  have h := skewSymDegeneracyDegree_mul_prod_choose (n := 2 * r + 2) (r := r) (by omega)
  rw [show 2 * r + 2 - 2 * r - 1 = 1 by omega, Finset.prod_range_one, Finset.prod_range_one] at h
  simp only [Nat.mul_zero, Nat.zero_add, add_zero, Nat.sub_zero, Nat.choose_one_right] at h; omega

/-- For `n - 2 * r = 2` with `2 * r ≤ n`, `skewSymDegeneracyDegree n r = n / 2`. -/
theorem skewSymDegeneracyDegree_of_sub_eq_two {n r : ℕ} (h : 2 * r ≤ n) (hk : n - 2 * r = 2) :
    skewSymDegeneracyDegree n r = n / 2 := by
  obtain rfl : n = 2 * r + 2 := by omega
  rw [skewSymDegeneracyDegree_two_mul_add_two]; omega

/-- For `n = 2 * r + 3`, `skewSymDegeneracyDegree (2 * r + 3) r` equals
`(2 * r + 2) * (2 * r + 3) * (2 * r + 4) / 24`. -/
theorem skewSymDegeneracyDegree_two_mul_add_three (r : ℕ) :
    skewSymDegeneracyDegree (2 * r + 3) r = (2 * r + 2) * (2 * r + 3) * (2 * r + 4) / 24 := by
  have h := skewSymDegeneracyDegree_mul_prod_choose (n := 2 * r + 3) (r := r) (by omega)
  rw [show 2 * r + 3 - 2 * r - 1 = 2 by omega, Finset.prod_range_succ, Finset.prod_range_one,
    Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [add_zero, Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at h
  rw [show (2 : ℕ).choose 1 = 2 by decide, show (4 : ℕ).choose 2 = 6 by decide,
    show 2 * r + 3 + 1 = 2 * r + 4 by omega, Nat.choose_one_right,
    Nat.choose_two_right, show 2 * r + 3 - 1 = 2 * r + 2 by omega] at h
  have hdiv : 2 ∣ (2 * r + 3) * (2 * r + 2) := ⟨(2 * r + 3) * (r + 1), by ring⟩
  have h24 : 24 * skewSymDegeneracyDegree (2 * r + 3) r =
      (2 * r + 2) * (2 * r + 3) * (2 * r + 4) := by
    have hmul2 : 2 * (skewSymDegeneracyDegree (2 * r + 3) r * (2 * 6)) =
        2 * ((2 * r + 3) * (2 * r + 2) / 2) * (2 * r + 4) := by rw [h]; ring
    rw [Nat.mul_div_cancel' hdiv] at hmul2; linarith
  exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < 24) h24.symm).symm

/-- For `n - 2 * r = 3` with `2 * r ≤ n`, `skewSymDegeneracyDegree n r` equals
`(n - 1) * n * (n + 1) / 24`. -/
theorem skewSymDegeneracyDegree_of_sub_eq_three {n r : ℕ} (h : 2 * r ≤ n) (hk : n - 2 * r = 3) :
    skewSymDegeneracyDegree n r = (n - 1) * n * (n + 1) / 24 := by
  obtain rfl : n = 2 * r + 3 := by omega
  exact skewSymDegeneracyDegree_two_mul_add_three r

/-- Evaluation at `(5, 1)` (matching `deg Gr(2, 5)`): `skewSymDegeneracyDegree 5 1 = 5`. -/
@[simp]
theorem skewSymDegeneracyDegree_five_one : skewSymDegeneracyDegree 5 1 = 5 := by
  rw [skewSymDegeneracyDegree_one_right (by omega), show (5 - 2 : ℕ) = 3 by decide, catalan_three]

/-- Evaluation at `(7, 1)` (matching `deg Gr(2, 7)`): `skewSymDegeneracyDegree 7 1 = 42`. -/
@[simp]
theorem skewSymDegeneracyDegree_seven_one : skewSymDegeneracyDegree 7 1 = 42 := by
  rw [skewSymDegeneracyDegree_one_right (by omega), show (7 - 2 : ℕ) = 5 by decide,
    catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide

/-- Evaluation at `(7, 2)` (matching `deg Pfaff(7)`): `skewSymDegeneracyDegree 7 2 = 14`. -/
@[simp]
theorem skewSymDegeneracyDegree_seven_two : skewSymDegeneracyDegree 7 2 = 14 := by
  rw [skewSymDegeneracyDegree_two_mul_add_three 2]

/-- **Rødland Pfaffian Calabi–Yau threefold numerics**: at `(n, r) = (7, 2)`, the closed-form
formulas give ambient dimension `20`, codimension `3`, expected dimension `17`, degree `14`,
and `17 - 14 = 3` (whereas `17 - 7 ≠ 3`). -/
theorem rodland_pfaffian_calabiYau_numerics :
    skewSymProjectiveDim 7 = 20 ∧ skewSymDegeneracyCodim 7 2 = 3 ∧
      skewSymProjectiveDim 7 - skewSymDegeneracyCodim 7 2 = 17 ∧
      skewSymProjectiveDim 7 - skewSymDegeneracyCodim 7 2 - 14 = 3 ∧
      skewSymProjectiveDim 7 - skewSymDegeneracyCodim 7 2 - 7 ≠ 3 ∧
      skewSymDegeneracyDegree 7 2 = 14 := by
  have hdim : skewSymProjectiveDim 7 = 20 := by rw [skewSymProjectiveDim_def]; decide
  have hcod : skewSymDegeneracyCodim 7 2 = 3 := skewSymDegeneracyCodim_two_mul_add_three 2
  refine ⟨hdim, hcod, ?_, ?_, ?_, skewSymDegeneracyDegree_seven_two⟩ <;> omega

/-- **Kanazawa–Miura complete intersection numerics**: at `(n, r) = (5, 1)`, the closed-form
formulas give ambient dimension `9`, codimension `3`, expected dimension `6`, self-intersection
expected dimension `2 * 6 - 9 = 3`, and degree product `5 * 5 = 25`. -/
theorem kanazawaMiura_completeIntersection_numerics :
    skewSymProjectiveDim 5 = 9 ∧ skewSymDegeneracyCodim 5 1 = 3 ∧
      skewSymProjectiveDim 5 - skewSymDegeneracyCodim 5 1 = 6 ∧
      2 * (skewSymProjectiveDim 5 - skewSymDegeneracyCodim 5 1) - skewSymProjectiveDim 5 = 3 ∧
      skewSymDegeneracyDegree 5 1 * skewSymDegeneracyDegree 5 1 = 25 := by
  have hdim : skewSymProjectiveDim 5 = 9 := by rw [skewSymProjectiveDim_def]; decide
  have hcod : skewSymDegeneracyCodim 5 1 = 3 := skewSymDegeneracyCodim_two_mul_add_three 1
  refine ⟨hdim, hcod, by omega, by omega, by rw [skewSymDegeneracyDegree_five_one]⟩

/-- Non-vacuity and out-of-range separation witnesses over any nontrivial commutative ring `R`. -/
theorem skewSymDegeneracyDegree_witness_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    (skewSymDegeneracyDegree 2 1 : R) ≠ 0 ∧ (skewSymDegeneracyDegree 1 1 : R) = 0 ∧
      MvPolynomial.eval (fun _ ↦ (1 : R))
        (TauCeti.diagramSchurPoly 5 R (YoungDiagram.staircase 2)) = 40 ∧
      TauCeti.diagramSchurPoly 1 R (YoungDiagram.staircase 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [skewSymDegeneracyDegree_two_mul 1, Nat.cast_one]; exact one_ne_zero
  · rw [skewSymDegeneracyDegree_eq_zero_of_lt (by omega), Nat.cast_zero]
  · have h := cast_two_pow_mul_skewSymDegeneracyDegree_eq_eval_one_diagramSchurPoly (R := R)
      (n := 5) (r := 1) (by omega)
    rw [show 5 - 2 * 1 = 3 by omega, show (3 : ℕ) - 1 = 2 by omega,
      show (3 : ℕ).choose 2 = 3 by decide, skewSymDegeneracyDegree_five_one] at h
    simp [← h]
  · exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen
      (by rw [YoungDiagram.colLen_staircase, Nat.sub_zero]; omega)

/-- Separation witness over any characteristic-zero field `K`: `skewSymDegeneracyDegree 7 2`
equals `14 ≠ 42 = skewSymDegeneracyDegree 7 1`, while `skewSymDegeneracyDegree 3 2 = 0`. -/
theorem skewSymDegeneracyDegree_witness_charZero (K : Type*) [Field K] [CharZero K] :
    (skewSymDegeneracyDegree 7 2 : K) = 14 ∧ (skewSymDegeneracyDegree 7 1 : K) = 42 ∧
      (skewSymDegeneracyDegree 7 2 : K) ≠ (skewSymDegeneracyDegree 7 1 : K) ∧
      (skewSymDegeneracyDegree 3 2 : K) = 0 := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  simp only [skewSymDegeneracyDegree_seven_two, skewSymDegeneracyDegree_seven_one]; norm_num

end AlgebraicGeometry
