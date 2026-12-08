module

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey

import PaperLib.Geometry.RealAlgebraic.CollinsCADBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.RealAlgebraic.SignInvariant

/-!
# Multicolor Ramsey Bounds for `2`- and `3`-Uniform Semi-Algebraic Hypergraphs

This module proves polynomial and polylogarithmic multicolor Ramsey bounds for covering
semi-algebraic colorings on `TauCeti.UniformHypergraph` under standard Lean axioms:

1. **APPRS05 polynomial multicolor bound for graphs (`r = 2`)**
   (`exists_multicolorSemiAlgRamsey_two_le_pow`, `exists_multicolor_two_clique_rpow`):
   for every complexity `(d, D, m)` and number of colors `p`, there exists `K ≥ 1` such that
   `multicolorSemiAlgRamsey 2 d D m p n ≤ n ^ K` for all `n ≥ 2`, and every covering
   semi-algebraic `p`-coloring of complexity `(d, D, m)` on `Fin N` (`N ≥ 2`, `p ≥ 1`) contains a
   monochromatic clique of size at least `N ^ (1 / K)`.
2. **CFPSS14 polylogarithmic multicolor bound for `3`-graphs (`r = 3`)**
   (`exists_multicolor_three_clique_rpow_log`): combining `IsSemiAlg.isSemiAlgOrder`,
   `exists_monochromatic_clique_stepDown`, and `exists_multicolor_two_clique_rpow`, for every
   complexity `(d, D, m)` and `p ≥ 1`, there exists `δ > 0` such that every covering
   semi-algebraic `p`-coloring of complexity `(d, D, m)` on `Fin N` contains a monochromatic clique
   of size at least `(Real.log N) ^ δ`.
3. **Concrete witness** (`exists_nontrivial_multicolor_two_witness`).

## Main declarations

- `TauCeti.UniformHypergraph.exists_multicolorSemiAlgRamsey_two_le_pow`
- `TauCeti.UniformHypergraph.exists_multicolor_two_clique_rpow`
- `TauCeti.UniformHypergraph.exists_multicolor_three_clique_rpow_log`
- `TauCeti.UniformHypergraph.exists_nontrivial_multicolor_two_witness`
-/

public section

open Finset MvPolynomial SignType

namespace TauCeti.UniformHypergraph

section BipartiteAndTwoColor

private lemma exists_bipartite_homog_step (d D m p : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ (N : ℕ) (F : Fin p → UniformHypergraph 2 (Fin N)),
      IsSemiAlgCoveringColoring d D m F → ∀ U V : Finset (Fin N),
      Disjoint U V → U.Nonempty → V.Nonempty →
      ∃ U' ⊆ U, ∃ V' ⊆ V, ∃ c₀ : Fin p,
        #U ≤ T * #U' ∧ #V ≤ T * #V' ∧
        ∀ u ∈ U', ∀ v ∈ V', ({u, v} : Finset (Fin N)) ∈ (F c₀).edges := by
  classical
  let d₁ := d + 1
  let D₁ := max D 1
  let m₁ := 2 * (2 * m + 1)
  let d_all := p * d₁ + 1
  let m_all := p * m₁ + p * m₁ + 1
  obtain ⟨c_bip, hc_bip, hbip⟩ := MvPolynomial.exists_signInvariant_bipartite d_all D₁ m_all
  let T : ℕ := max 1 (Nat.ceil (1 / c_bip))
  have h1T : 1 ≤ T := le_max_left 1 _
  have hcT : (1 : ℝ) / (T : ℝ) ≤ c_bip := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast h1T
    have hceil : 1 / c_bip ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / c_bip)))
    exact (div_le_iff₀ hTpos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hc_bip).mp hceil)
  refine ⟨T, h1T, fun N F ⟨hcov, hsa⟩ U V hdisj hUne hVne ↦ ?_⟩
  have hrob : ∀ c : Fin p, (F c).IsRobustSemiAlgOrder d₁ D₁ m₁ := fun c ↦
    (hsa c).isSemiAlgOrder_two.isRobustSemiAlgOrder
  choose P f Φ hdeg hrob_w hEq using hrob
  let κ : (Fin p × Fin d₁) ⊕ Fin 1 ≃ Fin d_all :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let P_all : Fin N → Fin d_all → ℝ := fun u k ↦ match κ.symm k with
    | Sum.inl (c, j) => P c u j
    | Sum.inr _ => (u.1 : ℝ)
  have hP_inj : Function.Injective P_all := fun u v huv ↦ Fin.ext <| by
    have h0 := congrFun huv (κ (Sum.inr 0))
    simpa [P_all] using h0
  let embFwd (c : Fin p) : Fin 2 × Fin d₁ → Fin d_all ⊕ Fin d_all := fun q ↦
    if q.1 = 0 then Sum.inl (κ (Sum.inl (c, q.2))) else Sum.inr (κ (Sum.inl (c, q.2)))
  let embRev (c : Fin p) : Fin 2 × Fin d₁ → Fin d_all ⊕ Fin d_all := fun q ↦
    if q.1 = 0 then Sum.inr (κ (Sum.inl (c, q.2))) else Sum.inl (κ (Sum.inl (c, q.2)))
  let κPoly : ((Fin p × Fin m₁) ⊕ (Fin p × Fin m₁)) ⊕ Fin 1 ≃ Fin m_all :=
    (Equiv.sumCongr (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) (Equiv.refl (Fin 1))).trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))) |>.trans finSumFinEquiv
  let g : Fin m_all → MvPolynomial (Fin d_all ⊕ Fin d_all) ℝ := fun ℓ ↦
    match κPoly.symm ℓ with
    | Sum.inl (Sum.inl (c, j)) => MvPolynomial.rename (embFwd c) (f c j)
    | Sum.inl (Sum.inr (c, j)) => MvPolynomial.rename (embRev c) (f c j)
    | Sum.inr _ => MvPolynomial.X (Sum.inl (κ (Sum.inr 0))) -
        MvPolynomial.X (Sum.inr (κ (Sum.inr 0)))
  have hg_deg : ∀ ℓ, (g ℓ).totalDegree ≤ D₁ := fun ℓ ↦ by
    dsimp only [g]; cases κPoly.symm ℓ with
    | inl s => cases s with
      | inl x => exact (MvPolynomial.totalDegree_rename_le _ _).trans (hdeg x.1 x.2)
      | inr x => exact (MvPolynomial.totalDegree_rename_le _ _).trans (hdeg x.1 x.2)
    | inr _ =>
      exact (totalDegree_sub_le _ _).trans
        (by simp [MvPolynomial.totalDegree_X, D₁, le_max_right D 1])
  have heval_fwd : ∀ (c : Fin p) (j : Fin m₁) (u v : Fin N),
      MvPolynomial.bipartitePolyEval (MvPolynomial.rename (embFwd c) (f c j))
        (P_all u) (P_all v) = semiAlgEval (P c) (f c j) ![u, v] := fun c j u v ↦ by
    rw [MvPolynomial.bipartitePolyEval_def, MvPolynomial.eval_rename, semiAlgEval_def]
    refine congrArg (fun x ↦ MvPolynomial.eval x (f c j)) (funext fun ⟨a, b⟩ ↦ ?_)
    fin_cases a <;> simp [embFwd, P_all]
  have heval_rev : ∀ (c : Fin p) (j : Fin m₁) (u v : Fin N),
      MvPolynomial.bipartitePolyEval (MvPolynomial.rename (embRev c) (f c j))
        (P_all u) (P_all v) = semiAlgEval (P c) (f c j) ![v, u] := fun c j u v ↦ by
    rw [MvPolynomial.bipartitePolyEval_def, MvPolynomial.eval_rename, semiAlgEval_def]
    refine congrArg (fun x ↦ MvPolynomial.eval x (f c j)) (funext fun ⟨a, b⟩ ↦ ?_)
    fin_cases a <;> simp [embRev, P_all]
  have heval_cmp : ∀ u v : Fin N,
      MvPolynomial.bipartitePolyEval
        (MvPolynomial.X (Sum.inl (κ (Sum.inr 0))) -
          MvPolynomial.X (Sum.inr (κ (Sum.inr 0))) : MvPolynomial (Fin d_all ⊕ Fin d_all) ℝ)
        (P_all u) (P_all v) = (u.1 : ℝ) - (v.1 : ℝ) := fun u v ↦ by
    simp [MvPolynomial.bipartitePolyEval_sub, MvPolynomial.bipartitePolyEval_X_inl,
      MvPolynomial.bipartitePolyEval_X_inr, P_all]
  let A : Finset (Fin d_all → ℝ) := U.image P_all
  let B : Finset (Fin d_all → ℝ) := V.image P_all
  have hgnz : ∀ ℓ, ∀ x ∈ A, ∀ y ∈ B,
      MvPolynomial.bipartitePolyEval (g ℓ) x y ≠ 0 := fun ℓ x hx y hy ↦ by
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    dsimp only [g]; cases κPoly.symm ℓ with
    | inl s => cases s with
      | inl x' => rw [heval_fwd]; exact hrob_w x'.1 x'.2 u v
      | inr x' => rw [heval_rev]; exact hrob_w x'.1 x'.2 v u
    | inr _ =>
      rw [heval_cmp]; exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne
        (fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv))))
  obtain ⟨A', hA'A, B', hB'B, hA'c, hB'c, hsign⟩ := hbip g A B hg_deg hgnz
  let U' : Finset (Fin N) := U.filter fun u ↦ P_all u ∈ A'
  let V' : Finset (Fin N) := V.filter fun v ↦ P_all v ∈ B'
  have hU'_img : U'.image P_all = A' := by
    ext x; simp only [U', mem_image, mem_filter]
    constructor
    · rintro ⟨u, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp (hA'A hx); exact ⟨u, ⟨hu, hx⟩, rfl⟩
  have hV'_img : V'.image P_all = B' := by
    ext y; simp only [V', mem_image, mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hy; obtain ⟨v, hv, rfl⟩ := mem_image.mp (hB'B hy); exact ⟨v, ⟨hv, hy⟩, rfl⟩
  have hU_card : #U ≤ T * #U' := by
    have hA_card : #A = #U := card_image_of_injective U hP_inj
    have hA'_card : #A' = #U' := hU'_img ▸ card_image_of_injective U' hP_inj
    have hR : (#U : ℝ) ≤ (T : ℝ) * (#U' : ℝ) := by
      have hTpos : (0 : ℝ) ≤ (T : ℝ) := by positivity
      calc (#U : ℝ) = (#A : ℝ) := by rw [hA_card]
        _ = (T : ℝ) * ((1 / (T : ℝ)) * (#A : ℝ)) := by
            field_simp [(by positivity : (T : ℝ) ≠ 0)]
        _ ≤ (T : ℝ) * (c_bip * (#A : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcT (Nat.cast_nonneg _)) hTpos
        _ ≤ (T : ℝ) * (#A' : ℝ) := mul_le_mul_of_nonneg_left hA'c hTpos
        _ = (T : ℝ) * (#U' : ℝ) := by rw [hA'_card]
    exact_mod_cast hR
  have hV_card : #V ≤ T * #V' := by
    have hB_card : #B = #V := card_image_of_injective V hP_inj
    have hB'_card : #B' = #V' := hV'_img ▸ card_image_of_injective V' hP_inj
    have hR : (#V : ℝ) ≤ (T : ℝ) * (#V' : ℝ) := by
      have hTpos : (0 : ℝ) ≤ (T : ℝ) := by positivity
      calc (#V : ℝ) = (#B : ℝ) := by rw [hB_card]
        _ = (T : ℝ) * ((1 / (T : ℝ)) * (#B : ℝ)) := by
            field_simp [(by positivity : (T : ℝ) ≠ 0)]
        _ ≤ (T : ℝ) * (c_bip * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcT (Nat.cast_nonneg _)) hTpos
        _ ≤ (T : ℝ) * (#B' : ℝ) := mul_le_mul_of_nonneg_left hB'c hTpos
        _ = (T : ℝ) * (#V' : ℝ) := by rw [hB'_card]
    exact_mod_cast hR
  have hU'ne : U'.Nonempty := card_pos.mp (by
    have := hUne.card_pos; by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hU_card; omega)
  have hV'ne : V'.Nonempty := card_pos.mp (by
    have := hVne.card_pos; by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hV_card; omega)
  obtain ⟨u₀, hu₀⟩ := hU'ne
  obtain ⟨v₀, hv₀⟩ := hV'ne
  have huv₀ : u₀ ≠ v₀ := fun heq ↦ Finset.disjoint_left.mp hdisj
    (filter_subset _ U hu₀) (heq ▸ filter_subset _ V hv₀)
  obtain ⟨c₀, hc₀⟩ := hcov {u₀, v₀} (card_pair huv₀)
  refine ⟨U', filter_subset _ U, V', filter_subset _ V, c₀, hU_card, hV_card, fun u hu v hv ↦ ?_⟩
  have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj
    (filter_subset _ U hu) (heq ▸ filter_subset _ V hv)
  have hPair_mem : ∀ {x y : Fin N}, x ∈ U' → y ∈ V' →
      ((P_all x, P_all y) ∈ (A' : Set (Fin d_all → ℝ)) ×ˢ (B' : Set (Fin d_all → ℝ))) :=
    fun hx hy ↦ ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
  have hsi_cmp : SignType.sign ((u.1 : ℝ) - (v.1 : ℝ)) =
      SignType.sign ((u₀.1 : ℝ) - (v₀.1 : ℝ)) := by
    have hs := TauCeti.signInvariant_def.1 (hsign (κPoly (Sum.inr 0)))
      (P_all u, P_all v) (hPair_mem hu hv) (P_all u₀, P_all v₀) (hPair_mem hu₀ hv₀)
    have hg0 : g (κPoly (Sum.inr 0)) = MvPolynomial.X (Sum.inl (κ (Sum.inr 0))) -
        MvPolynomial.X (Sum.inr (κ (Sum.inr 0))) := by
      dsimp only [g]; rw [Equiv.symm_apply_apply]
    simpa only [hg0, heval_cmp] using hs
  have hord_pair : ∀ {a b : Fin N} (hab : a < b),
      (({a, b} : Finset (Fin N)).orderEmbOfFin (card_pair hab.ne) : Fin 2 → Fin N) =
        ![a, b] := fun hab ↦ (orderEmbOfFin_unique (card_pair hab.ne)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hab
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _))).symm
  have hord_rev : ∀ {a b : Fin N} (hba : b < a) (hne : a ≠ b),
      (({a, b} : Finset (Fin N)).orderEmbOfFin (card_pair hne) : Fin 2 → Fin N) =
        ![b, a] := fun hba hne ↦ (orderEmbOfFin_unique (card_pair hne)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hba
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _))).symm
  rw [hEq c₀] at hc₀ ⊢
  rw [mem_semiAlgHypergraph_edges_of_card (card_pair huv)]
  rw [mem_semiAlgHypergraph_edges_of_card (card_pair huv₀)] at hc₀
  have hsgn_eq : semiAlgSignVec (P c₀) (f c₀) (({u, v} : Finset (Fin N)).orderEmbOfFin
      (card_pair huv)) = semiAlgSignVec (P c₀) (f c₀) (({u₀, v₀} : Finset (Fin N)).orderEmbOfFin
      (card_pair huv₀)) := funext fun j ↦ by
    rcases lt_or_gt_of_ne huv₀ with hlt₀ | hgt₀
    · have hsub_neg : (u₀.1 : ℝ) - (v₀.1 : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hlt₀)
      have hsub_u : SignType.sign ((u.1 : ℝ) - (v.1 : ℝ)) = -1 :=
        hsi_cmp.trans (_root_.sign_neg hsub_neg)
      have hlt : u < v := Fin.mk_lt_mk.mpr (Nat.cast_lt.mp (sub_neg.mp
        (_root_.sign_eq_neg_one_iff.mp hsub_u)))
      have he1 : ({u, v} : Finset (Fin N)).orderEmbOfFin (card_pair huv) =
          ({u, v} : Finset (Fin N)).orderEmbOfFin (card_pair hlt.ne) := rfl
      have he2 : ({u₀, v₀} : Finset (Fin N)).orderEmbOfFin (card_pair huv₀) =
          ({u₀, v₀} : Finset (Fin N)).orderEmbOfFin (card_pair hlt₀.ne) := rfl
      rw [semiAlgSignVec_apply, semiAlgSignVec_apply, he1, he2, hord_pair hlt, hord_pair hlt₀]
      have hs := TauCeti.signInvariant_def.1 (hsign (κPoly (Sum.inl (Sum.inl (c₀, j)))))
        (P_all u, P_all v) (hPair_mem hu hv) (P_all u₀, P_all v₀) (hPair_mem hu₀ hv₀)
      have hgf : g (κPoly (Sum.inl (Sum.inl (c₀, j)))) =
          MvPolynomial.rename (embFwd c₀) (f c₀ j) := by
        dsimp only [g]; rw [Equiv.symm_apply_apply]
      simpa only [hgf, heval_fwd] using hs
    · have hsub_pos : 0 < (u₀.1 : ℝ) - (v₀.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt₀)
      have hsub_u : SignType.sign ((u.1 : ℝ) - (v.1 : ℝ)) = 1 :=
        hsi_cmp.trans (_root_.sign_pos hsub_pos)
      have hgt : v < u := Fin.mk_lt_mk.mpr (Nat.cast_lt.mp (sub_pos.mp
        (_root_.sign_eq_one_iff.mp hsub_u)))
      rw [semiAlgSignVec_apply, semiAlgSignVec_apply, hord_rev hgt huv, hord_rev hgt₀ huv₀]
      have hs := TauCeti.signInvariant_def.1 (hsign (κPoly (Sum.inl (Sum.inr (c₀, j)))))
        (P_all u, P_all v) (hPair_mem hu hv) (P_all u₀, P_all v₀) (hPair_mem hu₀ hv₀)
      have hgr : g (κPoly (Sum.inl (Sum.inr (c₀, j)))) =
          MvPolynomial.rename (embRev c₀) (f c₀ j) := by
        dsimp only [g]; rw [Equiv.symm_apply_apply]
      simpa only [hgr, heval_rev] using hs
  rw [hsgn_eq]; exact hc₀

private lemma exists_clique_of_potential_le {d D m p T N : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T)
    (hstep : ∀ (F : Fin p → UniformHypergraph 2 (Fin N)),
      IsSemiAlgCoveringColoring d D m F → ∀ U V : Finset (Fin N),
      Disjoint U V → U.Nonempty → V.Nonempty →
      ∃ U' ⊆ U, ∃ V' ⊆ V, ∃ c₀ : Fin p,
        #U ≤ T * #U' ∧ #V ≤ T * #V' ∧
        ∀ u ∈ U', ∀ v ∈ V', ({u, v} : Finset (Fin N)) ∈ (F c₀).edges)
    {F : Fin p → UniformHypergraph 2 (Fin N)} (hF : IsSemiAlgCoveringColoring d D m F) :
    ∀ (E : ℕ) (ℓ : Fin p → ℕ), (∑ c : Fin p, ℓ c) = E →
      ∀ S : Finset (Fin N), (4 * T) ^ E ≤ #S →
      ∃ c : Fin p, ∃ C ⊆ S, (F c).IsClique C ∧ #C = 2 ^ (ℓ c) := by
  intro E; induction E with
  | zero =>
    intro ℓ hsum S hS
    have hℓ0 : ℓ ⟨0, hp⟩ = 0 := by
      have hle := Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ (⟨0, hp⟩ : Fin p))
      omega
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [pow_zero] at hS; omega : 0 < #S)
    refine ⟨⟨0, hp⟩, {x}, singleton_subset_iff.mpr hx,
      (F ⟨0, hp⟩).isClique_of_card_lt (by simp), by simp [hℓ0]⟩
  | succ E ih =>
    intro ℓ hsum S hS
    by_cases hzero : ∃ c : Fin p, ℓ c = 0
    · obtain ⟨c, hc0⟩ := hzero
      have hSpos : 0 < #S := lt_of_lt_of_le (Nat.pow_pos (by omega)) hS
      obtain ⟨x, hx⟩ := card_pos.mp hSpos
      exact ⟨c, {x}, singleton_subset_iff.mpr hx,
        (F c).isClique_of_card_lt (by simp), by simp [hc0]⟩
    · push Not at hzero
      have h4pos : 4 ≤ #S := le_trans (by
        have h4 : 4 * T ≤ (4 * T) ^ (E + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero E) (4 * T)
        omega) hS
      obtain ⟨U, hUS, hUc⟩ := exists_subset_card_eq (show #S / 2 ≤ #S from Nat.div_le_self _ 2)
      let V : Finset (Fin N) := S \ U
      have hVc : #V = #S - #S / 2 := by rw [card_sdiff_of_subset hUS, hUc]
      have hUne : U.Nonempty := card_pos.mp (by omega)
      have hVne : V.Nonempty := card_pos.mp (by omega)
      obtain ⟨U', hU'U, V', hV'V, c₀, hU', hV', hhom⟩ :=
        hstep F hF U V disjoint_sdiff_self_right hUne hVne
      let X := (4 * T) ^ E
      have h1X : (4 * T) ^ (E + 1) = 4 * T * X := by dsimp [X]; rw [pow_succ]; ring
      have h2X : 2 * (2 * T * X) ≤ #S := by linarith
      have hU_ge : 2 * T * X ≤ #U := by
        rw [hUc]; exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
      have hU'pow : X ≤ #U' := by
        have h2 : T * (2 * X) ≤ T * #U' := by linarith
        exact (Nat.le_of_mul_le_mul_left h2 hT).trans' (by omega)
      have hV'pow : X ≤ #V' := by
        have hV_ge : 2 * T * X ≤ #V := hU_ge.trans (by omega)
        have h2 : T * (2 * X) ≤ T * #V' := by linarith
        exact (Nat.le_of_mul_le_mul_left h2 hT).trans' (by omega)
      let ℓ' : Fin p → ℕ := Function.update ℓ c₀ (ℓ c₀ - 1)
      have hc₀_pos : 1 ≤ ℓ c₀ := Nat.pos_of_ne_zero (hzero c₀)
      have hsum' : (∑ c : Fin p, ℓ' c) = E := by
        have h1 := Finset.add_sum_erase (univ : Finset (Fin p)) ℓ (mem_univ c₀)
        have h2 := Finset.add_sum_erase (univ : Finset (Fin p)) ℓ' (mem_univ c₀)
        have herase : ∑ c ∈ univ.erase c₀, ℓ' c = ∑ c ∈ univ.erase c₀, ℓ c :=
          Finset.sum_congr rfl fun c hc ↦ Function.update_of_ne (mem_erase.mp hc).1 _ ℓ
        dsimp only [ℓ'] at h2 ⊢
        rw [herase, Function.update_self] at h2; omega
      obtain ⟨c₁, C₁, hC₁U', hcl₁, hc₁_card⟩ := ih ℓ' hsum' U' hU'pow
      by_cases h1 : c₁ = c₀
      · subst h1
        obtain ⟨c₂, C₂, hC₂V', hcl₂, hc₂_card⟩ := ih ℓ' hsum' V' hV'pow
        by_cases h2 : c₂ = c₁
        · subst h2
          have hdisjC : Disjoint C₁ C₂ := disjoint_sdiff_self_right.mono
            (hC₁U'.trans hU'U) (hC₂V'.trans hV'V)
          refine ⟨c₂, C₁ ∪ C₂, union_subset (hC₁U'.trans (hU'U.trans hUS))
            (hC₂V'.trans (hV'V.trans sdiff_subset)), ?_, ?_⟩
          · refine isClique_iff.mpr fun e he heU ↦ ?_
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
            have hxU := heU (mem_insert_self x {y})
            have hyU := heU (mem_insert_of_mem (mem_singleton_self y))
            rcases mem_union.mp hxU with hx1 | hx2 <;>
              rcases mem_union.mp hyU with hy1 | hy2
            · exact hcl₁ (card_pair hxy) (insert_subset hx1 (singleton_subset_iff.mpr hy1))
            · exact hhom x (hC₁U' hx1) y (hC₂V' hy2)
            · rw [pair_comm]; exact hhom y (hC₁U' hy1) x (hC₂V' hx2)
            · exact hcl₂ (card_pair hxy) (insert_subset hx2 (singleton_subset_iff.mpr hy2))
          · dsimp only [ℓ'] at hc₁_card hc₂_card
            rw [card_union_of_disjoint hdisjC, hc₁_card, hc₂_card, Function.update_self,
              ← two_mul, ← pow_succ', Nat.sub_add_cancel hc₀_pos]
        · dsimp only [ℓ'] at hc₂_card
          rw [Function.update_of_ne h2] at hc₂_card
          exact ⟨c₂, C₂, hC₂V'.trans (hV'V.trans sdiff_subset), hcl₂, hc₂_card⟩
      · dsimp only [ℓ'] at hc₁_card
        rw [Function.update_of_ne h1] at hc₁_card
        exact ⟨c₁, C₁, hC₁U'.trans (hU'U.trans hUS), hcl₁, hc₁_card⟩

/-- **APPRS05 polynomial multicolor bound for `2`-uniform semi-algebraic hypergraphs**:
for every `(d, D, m, p)`, there exists `K ≥ 1` such that `multicolorSemiAlgRamsey 2 d D m p n ≤
n ^ K` for all `2 ≤ n`. -/
theorem exists_multicolorSemiAlgRamsey_two_le_pow (d D m p : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → multicolorSemiAlgRamsey 2 d D m p n ≤ n ^ K := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, le_rfl, fun n hn ↦ multicolorSemiAlgRamsey_le_iff.mpr fun F hcov ↦ ?_⟩
    have hn1 : 1 < n ^ 1 := by simp; omega
    have h01 : ({⟨0, by omega⟩, ⟨1, hn1⟩} : Finset (Fin (n ^ 1))).card = 2 :=
      card_pair (Fin.ne_of_val_ne (by simp))
    exact Fin.elim0 (hcov.1 _ h01).choose
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    obtain ⟨T, hT, hstep⟩ := exists_bipartite_homog_step d D m p
    let M : ℕ := Nat.clog 2 (4 * T)
    have hM1 : 1 ≤ M := by
      by_contra! h0
      have h0' : M = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) (4 * T)
      rw [← show M = Nat.clog 2 (4 * T) from rfl, h0', pow_zero] at hle; omega
    let K : ℕ := max (2 * M * p) 1
    refine ⟨K, le_max_right _ 1, fun n hn ↦ multicolorSemiAlgRamsey_le_iff.mpr fun F hF ↦ ?_⟩
    let a : ℕ := Nat.clog 2 n
    have ha_le : n ≤ 2 ^ a := Nat.le_pow_clog (by decide : 1 < 2) n
    have ha_pos : 1 ≤ a := by
      by_contra! h0
      have h0' : a = 0 := by omega
      rw [h0', pow_zero] at ha_le; omega
    have h2a_lt : 2 ^ a < n ^ 2 := by
      have hlt : 2 ^ (a - 1) < n := lt_of_not_ge fun h ↦ by
        have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
        dsimp [a] at ha_pos; omega
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
      have hlt2n : 2 ^ a < 2 * n := by omega
      have hn2 : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
      omega
    have hT_pow : (4 * T) ^ (p * a) ≤ n ^ K := by
      have h4T : 4 * T ≤ 2 ^ M := Nat.le_pow_clog (by decide : 1 < 2) (4 * T)
      calc (4 * T) ^ (p * a)
          ≤ (2 ^ M) ^ (p * a) := Nat.pow_le_pow_left h4T _
        _ = (2 ^ a) ^ (M * p) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (n ^ 2) ^ (M * p) := Nat.pow_le_pow_left h2a_lt.le _
        _ = n ^ (2 * M * p) := by rw [← pow_mul]; congr 1; ring
        _ ≤ n ^ K := Nat.pow_le_pow_right (by omega) (le_max_left _ 1)
    have hcard_univ : (4 * T) ^ (p * a) ≤ #(univ : Finset (Fin (n ^ K))) := by
      simpa only [card_univ, Fintype.card_fin] using hT_pow
    obtain ⟨c, C, -, hcl, hCc⟩ := exists_clique_of_potential_le hp1 hT
      (fun F' hF' ↦ hstep (n ^ K) F' hF') hF (p * a) (fun _ ↦ a) (by simp)
      univ hcard_univ
    exact ⟨c, ha_le.trans (hCc ▸ hcl.card_le_cliqueNum)⟩

/-- **Clique-size form of the APPRS05 multicolor polynomial bound** (`r = 2`): for every
`(d, D, m, p)`, there exists `K ≥ 1` such that every semi-algebraic covering `p`-coloring `F`
on `Fin N` (`2 ≤ N`) admits a color class `c` with `N ^ (1 / K) ≤ (F c).cliqueNum`. -/
theorem exists_multicolor_two_clique_rpow (d D m p : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (N : ℕ) (F : Fin p → UniformHypergraph 2 (Fin N)),
      IsSemiAlgCoveringColoring d D m F → 2 ≤ N →
      ∃ c : Fin p, (N : ℝ) ^ (1 / (K : ℝ)) ≤ ((F c).cliqueNum : ℝ) := by
  obtain ⟨K₀, hK₀, hram⟩ := exists_multicolorSemiAlgRamsey_two_le_pow d D m p
  let K : ℕ := 2 * K₀
  refine ⟨K, by omega, fun N F hF hN2 ↦ ?_⟩
  let x : ℝ := (N : ℝ) ^ (1 / (K : ℝ))
  by_cases hx : x ≤ 2
  · have h01 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)).card = 2 :=
      card_pair (Fin.ne_of_val_ne (by simp))
    obtain ⟨c, hc⟩ := hF.1 _ h01
    have hcl : (F c).IsClique ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) :=
      fun e he heS ↦ by rwa [eq_of_subset_of_card_le heS (by rw [he, h01])]
    exact ⟨c, hx.trans (by exact_mod_cast (h01 ▸ hcl.card_le_cliqueNum))⟩
  · push Not at hx
    let n : ℕ := Nat.ceil x
    have hn3 : 3 ≤ n := by
      have h2lt : (2 : ℝ) < (n : ℝ) := hx.trans_le (Nat.le_ceil x)
      by_contra! hle
      have : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      linarith
    have hm_lt : ((n - 1 : ℕ) : ℝ) < x := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      change ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 at hlt; linarith
    have hmK_lt : (((n - 1 : ℕ) ^ K : ℕ) : ℝ) < (N : ℝ) := by
      have hpow : ((n - 1 : ℕ) : ℝ) ^ K < x ^ K :=
        pow_lt_pow_left₀ hm_lt (Nat.cast_nonneg _) (by omega)
      have hxK : x ^ K = (N : ℝ) := by
        rw [← Real.rpow_natCast x K, show x = (N : ℝ) ^ (1 / (K : ℝ)) from rfl,
          ← Real.rpow_mul (Nat.cast_nonneg N), one_div,
          inv_mul_cancel₀ (by positivity : (K : ℝ) ≠ 0), Real.rpow_one]
      rw [hxK] at hpow
      simpa only [Nat.cast_pow] using hpow
    have hm2 : 2 ≤ n - 1 := by omega
    have hn_sq : n ≤ (n - 1) ^ 2 := by
      have h2m : n ≤ 2 * (n - 1) := by omega
      exact h2m.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hm2)
    have hnK_le : n ^ K₀ ≤ N := by
      have hmKN : (n - 1) ^ K ≤ N := by exact_mod_cast hmK_lt.le
      calc n ^ K₀ ≤ ((n - 1) ^ 2) ^ K₀ := Nat.pow_le_pow_left hn_sq K₀
        _ = (n - 1) ^ K := by rw [← pow_mul]
        _ ≤ N := hmKN
    obtain ⟨c, hc⟩ := multicolorSemiAlgRamsey_le_iff.mp
      ((hram n (by omega)).trans hnK_le) F hF
    exact ⟨c, (Nat.le_ceil x).trans (by exact_mod_cast hc)⟩

end BipartiteAndTwoColor

section CFPSSThreeColor

/-- **CFPSS14 polylogarithmic multicolor bound for `3`-uniform semi-algebraic hypergraphs**:
for any `(d, D, m)` and `1 ≤ p`, there exists `δ > 0` such that every covering semi-algebraic
`p`-coloring `F` of complexity `(d, D, m)` on `Fin N` contains a monochromatic clique of size at
least `(Real.log N) ^ δ`. -/
theorem exists_multicolor_three_clique_rpow_log (d D m p : ℕ) (hp : 1 ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (F : Fin p → UniformHypergraph 3 (Fin N)),
      IsSemiAlgCoveringColoring d D m F →
      ∃ c : Fin p, (Real.log (N : ℝ)) ^ δ ≤ ((F c).cliqueNum : ℝ) := by
  let d₂ := d + 1
  let D₂ := max D 1
  let m₂ := Nat.factorial 3 * m + 3 * 3
  obtain ⟨K, hK, htwo⟩ := exists_multicolor_two_clique_rpow d₂ D₂ m₂ p
  let B : ℕ := 16 * (p + 1)
  let D₀ : ℕ := max (4 * K) ((p + 1) * (B + 1) ^ 2)
  let N₀ : ℕ := 2 ^ ((p + 1) * (B + 1) ^ 2)
  let δ : ℝ := 1 / (D₀ : ℝ)
  have hD₀_pos : 1 ≤ D₀ := le_trans (by omega : 1 ≤ 4 * K) (le_max_left _ _)
  have hδ_pos : 0 < δ := one_div_pos.mpr (by exact_mod_cast hD₀_pos)
  refine ⟨δ, hδ_pos, fun N F ⟨hcov, hsa⟩ ↦ ?_⟩
  rcases le_or_gt N 1 with hN1 | hN2
  · have hlog0 : Real.log (N : ℝ) = 0 := by
      rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> simp
    rw [hlog0, Real.zero_rpow hδ_pos.ne']
    exact ⟨⟨0, hp⟩, Nat.cast_nonneg _⟩
  · by_cases hsmall : N < N₀
    · have hcl2 : 2 ≤ ((F ⟨0, hp⟩).cliqueNum : ℝ) := by
        exact_mod_cast (by
          simpa [show min N (3 - 1) = 2 by omega] using
            (F ⟨0, hp⟩).min_card_sub_one_le_cliqueNum (by decide : 1 ≤ 3))
      have hN_pow : (N : ℝ) ≤ (2 : ℝ) ^ (D₀ : ℝ) := by
        have h1 : N ≤ N₀ := hsmall.le
        have h2 : N₀ ≤ 2 ^ D₀ := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
        have hR : (N : ℝ) ≤ ((2 ^ D₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        simpa [Nat.cast_pow, Real.rpow_natCast] using hR
      have hlog_le : (Real.log (N : ℝ)) ^ δ ≤ 2 := by
        by_cases hlog1 : Real.log (N : ℝ) ≤ 1
        · have hnonneg : 0 ≤ Real.log (N : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          exact (Real.rpow_le_one hnonneg hlog1 hδ_pos.le).trans (by norm_num)
        · push Not at hlog1
          have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) :=
            (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < N))).trans (by linarith)
          calc (Real.log (N : ℝ)) ^ δ
              ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by linarith) hlogN hδ_pos.le
            _ ≤ ((2 : ℝ) ^ (D₀ : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hN_pow hδ_pos.le
            _ = 2 := by
                rw [← Real.rpow_mul (by norm_num), show (D₀ : ℝ) * δ = 1 by
                  dsimp only [δ]; field_simp [(by positivity : (D₀ : ℝ) ≠ 0)], Real.rpow_one]
      exact ⟨⟨0, hp⟩, hlog_le.trans hcl2⟩
    · push Not at hsmall
      let q : ℕ := Nat.log 2 N / (p + 1)
      let M : ℕ := Nat.sqrt q
      have hN_log : (p + 1) * (B + 1) ^ 2 ≤ Nat.log 2 N :=
        Nat.le_log_of_pow_le (by decide : 1 < 2) hsmall
      have hq_ge : (B + 1) ^ 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [mul_comm]; exact hN_log)
      have hMB1 : B + 1 ≤ M := Nat.le_sqrt.mpr (by simpa only [sq] using hq_ge)
      have hM_sub : B ≤ M - 1 := by omega
      have hN_step : M * 2 ^ (p * M ^ 2) ≤ N := by
        have hM_le_sq : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
        have hM_pow : M ≤ 2 ^ (M ^ 2) := (Nat.lt_two_pow_self).le.trans
          (Nat.pow_le_pow_right (by decide) hM_le_sq)
        have h2pow : (p + 1) * M ^ 2 ≤ Nat.log 2 N :=
          (Nat.mul_le_mul_left (p + 1) (by simpa only [sq] using Nat.sqrt_le q)).trans
            (Nat.mul_div_le _ _)
        calc M * 2 ^ (p * M ^ 2)
            ≤ 2 ^ (M ^ 2) * 2 ^ (p * M ^ 2) := Nat.mul_le_mul_right _ hM_pow
          _ = 2 ^ ((p + 1) * M ^ 2) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (Nat.log 2 N) := Nat.pow_le_pow_right (by decide) h2pow
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hF_ord : IsSemiAlgCoveringColoringOrder d₂ D₂ m₂ F :=
        ⟨hcov, fun c ↦ (hsa c).isSemiAlgOrder⟩
      obtain ⟨ι, G, hG_ord, hG_lift⟩ := exists_monochromatic_clique_stepDown (by decide : 1 ≤ 2)
        (by omega : 1 ≤ M) hN_step hF_ord
      obtain ⟨c, hGc⟩ := htwo (M - 1) G ⟨hG_ord.1, fun c' ↦ (hG_ord.2 c').isSemiAlg⟩
        (by omega : 2 ≤ M - 1)
      obtain ⟨C, hC⟩ := (G c).exists_isNClique_cliqueNum (by decide : 1 ≤ 2)
      let liftEmb : Fin (M - 1) ↪ Fin N :=
        ⟨fun i ↦ ι ⟨i.1, by omega⟩, fun _ _ h ↦
          Fin.ext (by have := congrArg Fin.val (ι.injective h); simpa using this)⟩
      have hC_lift : (F c).IsClique (C.map liftEmb) := hG_lift c C hC.1
      have hcl_le : (G c).cliqueNum ≤ (F c).cliqueNum := by
        have hle := hC_lift.card_le_cliqueNum
        rwa [card_map, hC.2] at hle
      have hlog_le_pow : Real.log (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) ^ 4 := by
        have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1 : ℕ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
        have hlog_lt : Real.log (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_lt_log (by positivity) hN_lt
          rw [Real.log_pow] at h1
          have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          have h0 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          nlinarith
        have hnat_log : Nat.log 2 N + 1 ≤ 8 * (p + 1) * (M - 1) ^ 2 := by
          let m' := M - 1
          have hm1 : 16 ≤ m' := by dsimp [m', B] at hM_sub ⊢; omega
          have hMeq : M = m' + 1 := by dsimp [m']; omega
          have hq_lt : q < (M + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt q
          have hdiv := Nat.div_add_mod (Nat.log 2 N) (p + 1)
          have hmod := Nat.mod_lt (Nat.log 2 N) (by omega : 0 < p + 1)
          have hdiv_lt : Nat.log 2 N < (p + 1) * (q + 1) := by
            change (p + 1) * q + Nat.log 2 N % (p + 1) = Nat.log 2 N at hdiv
            nlinarith
          have hM_sq : (M + 1) ^ 2 + 1 ≤ 4 * m' ^ 2 := by rw [hMeq]; nlinarith
          have hq1 : q + 1 ≤ (M + 1) ^ 2 + 1 := by omega
          have hp_lt : Nat.log 2 N ≤ (p + 1) * (4 * m' ^ 2) :=
            le_of_lt (lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left _ (hq1.trans hM_sq)))
          calc Nat.log 2 N + 1 ≤ (p + 1) * (4 * m' ^ 2) + 1 := Nat.succ_le_succ hp_lt
            _ ≤ (p + 1) * (4 * m' ^ 2) + (p + 1) * (4 * m' ^ 2) := by
                have : 1 ≤ (p + 1) * (4 * m' ^ 2) := by nlinarith
                omega
            _ = 8 * (p + 1) * m' ^ 2 := by ring
        have hreal : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) ^ 3 := by
          have hnat : Nat.log 2 N + 1 ≤ (M - 1) ^ 3 := by
            have h8 : 8 * (p + 1) ≤ M - 1 := by dsimp [B] at hM_sub; omega
            calc Nat.log 2 N + 1 ≤ 8 * (p + 1) * (M - 1) ^ 2 := hnat_log
              _ ≤ (M - 1) * (M - 1) ^ 2 := Nat.mul_le_mul_right _ h8
              _ = (M - 1) ^ 3 := by ring
          exact_mod_cast hnat
        have hpow34 : ((M - 1 : ℕ) : ℝ) ^ 3 ≤ ((M - 1 : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M - 1)) (by decide : 3 ≤ 4)
        linarith
      have hlog1 : 1 ≤ Real.log (N : ℝ) := by
        have hexp : Real.exp 1 ≤ (N : ℝ) := by
          have h4 : 4 ≤ N₀ := by
            have h1 : 2 ≤ (p + 1) * (B + 1) ^ 2 := by dsimp [B]; nlinarith
            exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) h1)
          have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast (h4.trans hsmall)]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp
      have hδ_le : δ ≤ 1 / (4 * (K : ℝ)) := by
        dsimp only [δ]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_left (4 * K) _)
      refine ⟨c, ?_⟩
      calc (Real.log (N : ℝ)) ^ δ
          ≤ (Real.log (N : ℝ)) ^ (1 / (4 * (K : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 hδ_le
        _ ≤ (((M - 1 : ℕ) : ℝ) ^ (4 : ℝ)) ^ (1 / (4 * (K : ℝ))) := by
            refine Real.rpow_le_rpow (by linarith) ?_ (by positivity)
            simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              using hlog_le_pow
        _ = ((M - 1 : ℕ) : ℝ) ^ (1 / (K : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _),
              show (4 : ℝ) * (1 / (4 * (K : ℝ))) = 1 / (K : ℝ) by
                field_simp [(by positivity : (K : ℝ) ≠ 0)]]
        _ ≤ ((G c).cliqueNum : ℝ) := hGc
        _ ≤ ((F c).cliqueNum : ℝ) := by exact_mod_cast hcl_le

end CFPSSThreeColor

section Witness

/-- Concrete nontrivial covering `2`-coloring witness for `2`-uniform hypergraphs of complexity
`(1, 1, 1)` on `Fin 3`, together with a concrete `1`-color polynomial upper-bound verification. -/
theorem exists_nontrivial_multicolor_two_witness :
    ∃ F : Fin 2 → UniformHypergraph 2 (Fin 3),
      IsSemiAlgCoveringColoring 1 1 1 F ∧
      HasMonoClique F 2 ∧
      ¬ HasMonoClique F 3 ∧
      ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → multicolorSemiAlgRamsey 2 1 1 1 2 n ≤ n ^ K := by
  let F : Fin 2 → UniformHypergraph 2 (Fin 3) := ![singlePairFin3, singlePairFin3.edgeCompl]
  have hsa : singlePairFin3.IsSemiAlg 1 1 1 :=
    singlePairFin3_isRobustSemiAlgOrder.isSemiAlgOrder.isSemiAlg
  obtain ⟨K, hK, hram⟩ := exists_multicolorSemiAlgRamsey_two_le_pow 1 1 1 2
  refine ⟨F, ⟨fun e he ↦ ?_, fun c ↦ ?_⟩, ⟨0, ?_⟩, ?_, K, hK, hram⟩
  · by_cases hm : e ∈ singlePairFin3.edges
    · exact ⟨0, hm⟩
    · exact ⟨1, mem_edgeCompl_edges_iff.mpr ⟨he, hm⟩⟩
  · fin_cases c
    · exact hsa
    · exact isSemiAlg_compl_iff.mpr hsa
  · have hcl : singlePairFin3.IsClique {0, 1} := fun e he heS ↦ by
      rw [eq_of_subset_of_card_le heS (by rw [he]; decide), mem_singlePairFin3_edges_iff]
    simpa [F] using hcl.card_le_cliqueNum
  · rintro ⟨c, hc⟩; fin_cases c
    · have hle : singlePairFin3.cliqueNum ≤ 2 := cliqueNum_le_iff.mpr fun C hC ↦ by
        by_contra! hgt
        have hCeq : C = univ := eq_univ_of_card C
          (by have := card_le_univ C; rw [Fintype.card_fin] at this ⊢; omega)
        have h02 := hC (by decide : #({0, 2} : Finset (Fin 3)) = 2)
          (by rw [hCeq]; exact subset_univ _)
        rw [mem_singlePairFin3_edges_iff] at h02; exact absurd h02 (by decide)
      dsimp [F] at hc; omega
    · have hle : singlePairFin3.indepNum ≤ 2 := indepNum_le_iff.mpr fun I hI ↦ by
        by_contra! hgt
        have hIeq : I = univ := eq_univ_of_card I
          (by have := card_le_univ I; rw [Fintype.card_fin] at this ⊢; omega)
        exact isWeakIndep_iff.mp hI {0, 1} (mem_singlePairFin3_edges_iff.mpr rfl)
          (by rw [hIeq]; exact subset_univ _)
      dsimp [F] at hc; rw [cliqueNum_compl] at hc; omega

end Witness

end TauCeti.UniformHypergraph
