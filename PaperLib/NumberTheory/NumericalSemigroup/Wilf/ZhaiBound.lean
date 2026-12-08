module

public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.TypeBound

import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zhai's Apéry-Sum and Conductor Bounds for Numerical Semigroups

This module proves **Zhai's Apéry-sum inequality** and **Zhai's asymptotic Wilf density bound**
(A. Zhai, *"An asymptotic result concerning a question of Wilf"*) under standard Lean axioms for
numerical semigroups `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`).

Given a proper numerical semigroup `S ≠ ⊤` of multiplicity `m = m(S)` and embedding dimension
`e = e(S) ≥ 2`, enumerating `S.minimalGenerators \ {m}` as `d = e - 1` positive atoms and choosing
the lexicographically minimal coordinate representation in `Fin d →₀ ℕ` for each `w ∈ Ap(S, m)`
identifies `Ap(S, m)` with a finite downward-closed order ideal `L ⊆ (Fin d →₀ ℕ)` of cardinality
`m`. Reversing summation along each `i`-th coordinate slice of `L` bounds the coordinate weight sum
by `∑ x ∈ L, x i * a i ≤ m * w* - ∑ x ∈ L, ℓ(x)`, and summing over `i : Fin d` yields Zhai's sharp
Apéry-sum inequality `e * ∑ w ∈ Ap(S, m), w ≤ (e - 1) * m * w*` (which also holds with equality
`0 ≤ 0` at `S = ⊤`). Combining this with Selmer's genus and Frobenius formulas produces Zhai's
conductor inequality `2 * c(S) ≤ 2 * e(S) * n(S) + (e(S) - 2) * (m(S) - 1)` and rational / real
sporadic-density lower bounds.

## Main declarations

- `AddSubmonoid.IsNumericalSemigroup.mul_sum_aperySet_le_zhai`: Zhai's Apéry-sum inequality
  `e(S) * ∑ w ∈ Ap(S, m(S)), w ≤ (e(S) - 1) * m(S) * sSup Ap(S, m(S))` for every numerical
  semigroup `S` (including `S = ⊤`).
- `AddSubmonoid.IsNumericalSemigroup.mul_sum_aperySet_le_zhai_add`: Frobenius-conductor form
  `e(S) * ∑ w ∈ Ap(S, m(S)), w ≤ (e(S) - 1) * m(S) * (c(S) + m(S) - 1)` for any `S`.
- `AddSubmonoid.IsNumericalSemigroup.two_mul_numericalConductor_le_zhai`,
  `AddSubmonoid.IsNumericalSemigroup.two_mul_numericalConductor_le_zhai_int`,
  `AddSubmonoid.IsNumericalSemigroup.two_mul_numericalEmbeddingDim_mul_numericalGenus_le_zhai`:
  Zhai's conductor and genus inequalities in `ℕ` and `ℤ`.
- `AddSubmonoid.IsNumericalSemigroup.zhai_wilf_density_bound_rat`,
  `AddSubmonoid.IsNumericalSemigroup.zhai_wilf_density_bound_real`,
  `AddSubmonoid.IsNumericalSemigroup.zhai_frobenius_density_bound_real`: rational and real
  sporadic-density lower bounds `1 / e - (m - 1) / c * ((e - 2) / (2 * e)) ≤ n / c`.
- `AddSubmonoid.zhai_bound_top`,
  `AddSubmonoid.zhai_equality_closure_two_three`,
  `AddSubmonoid.zhai_strict_closure_three_four_five`: boundary and sharpness witnesses at `⊤`,
  `⟨2, 3⟩` (equality), and `⟨3, 4, 5⟩` (strict inequality).
-/

public section

namespace AddSubmonoid

section SelmerHelpers

private lemma selmer_frobenius_eq_sSup_sub {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius = ((sSup (S.aperySet d) : ℕ) : ℤ) - d := by
  by_cases htop : S = ⊤
  · subst htop
    have hsSup : sSup ((⊤ : AddSubmonoid ℕ).aperySet d) = d - 1 := by
      rw [aperySet_top]
      apply le_antisymm
      · refine csSup_le ⟨0, by simp [hd_pos]⟩ fun x hx ↦ ?_
        rw [Set.mem_Iio] at hx; omega
      · exact le_csSup (Set.finite_lt_nat d).bddAbove (by simp only [Set.mem_Iio]; omega)
    rw [numericalFrobenius_top, hsSup]
    omega
  · have hm_mem : S.numericalFrobenius.toNat + d ∈ S.aperySet d := by
      rw [mem_aperySet_iff_sub]
      refine ⟨mem_of_numericalFrobenius_lt hS (by omega), fun _ ↦ ?_⟩
      simpa using numericalFrobenius_toNat_notMem hS htop
    have hm_le : S.numericalFrobenius.toNat + d ≤ sSup (S.aperySet d) :=
      le_csSup (hS.finite_aperySet (n := d)).bddAbove hm_mem
    have hsup_mem : sSup (S.aperySet d) ∈ S.aperySet d :=
      Nat.sSup_mem ⟨0, zero_mem_aperySet hd_pos.ne'⟩ (hS.finite_aperySet (n := d)).bddAbove
    have hsub_not : sSup (S.aperySet d) - d ∉ S :=
      (mem_aperySet_iff_sub.mp hsup_mem).2 (by omega)
    have hsub_le : sSup (S.aperySet d) - d ≤ S.numericalFrobenius.toNat := by
      by_contra! hgt
      exact hsub_not (mem_of_numericalFrobenius_lt hS (by omega))
    have hnf_nonneg := numericalFrobenius_nonneg hS htop
    omega

private noncomputable def selmerGapEquiv {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalGaps ≃ Σ w : (hS.finite_aperySet (n := d)).toFinset, Fin (w.1 / d) := by
  classical
  let w_of : ℕ → ℕ := fun g ↦ (hS.aperySetEquivFin hd hd_pos).symm ⟨g % d, Nat.mod_lt g hd_pos⟩
  have hw_mem : ∀ g, w_of g ∈ S.aperySet d := fun g ↦
    ((hS.aperySetEquivFin hd hd_pos).symm ⟨g % d, Nat.mod_lt g hd_pos⟩).2
  have hw_mod : ∀ g, w_of g ≡ g [MOD d] := fun g ↦ by
    obtain ⟨w, ⟨hw_ap, hw_m⟩, _⟩ := existsUnique_aperySet_mem_modEq hS hd hd_pos (g % d)
    have hmem : (⟨g % d, Nat.mod_lt g hd_pos⟩ : Fin d) =
        hS.aperySetEquivFin hd hd_pos ⟨w, hw_ap⟩ := by
      ext
      simp only [IsNumericalSemigroup.aperySetEquivFin_apply]
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt g hd_pos)] at hw_m
      exact hw_m.symm
    have hsub : (hS.aperySetEquivFin hd hd_pos).symm ⟨g % d, Nat.mod_lt g hd_pos⟩ =
        ⟨w, hw_ap⟩ := by
      rw [hmem, Equiv.symm_apply_apply]
    have hw_eq : w_of g = w := congrArg Subtype.val hsub
    rw [hw_eq]
    exact hw_m.trans (Nat.mod_modEq g d)
  have hg_lt_w : ∀ g ∈ S.numericalGaps, g < w_of g := fun g hg ↦ by
    rw [mem_numericalGaps] at hg
    by_contra! hle
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp (hw_mod g)
    exact hg (by
      rw [show g = w_of g + d * k by omega, mul_comm d k]
      exact S.add_mem (aperySet_subset (hw_mem g)) (S.nsmul_mem hd k))
  have hdiv_lt : ∀ g ∈ S.numericalGaps, g / d < w_of g / d := fun g hg ↦ by
    have hlt := hg_lt_w g hg
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp (hw_mod g).symm
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · rw [show w_of g = g + d * k by omega, Nat.add_mul_div_left g k hd_pos]; omega
  refine
    { toFun := fun g ↦
        ⟨⟨w_of g.1, (hS.finite_aperySet (n := d)).mem_toFinset.mpr (hw_mem g.1)⟩,
          ⟨g.1 / d, hdiv_lt g.1 g.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1 * d + p.1.1 % d, by
        rw [mem_numericalGaps]
        intro hmem
        have hw_ap : p.1.1 ∈ S.aperySet d := (hS.finite_aperySet (n := d)).mem_toFinset.mp p.1.2
        have hleast := (mem_aperySet_iff_isLeast hd hd_pos).mp hw_ap
        have hmod : p.2.1 * d + p.1.1 % d ≡ p.1.1 [MOD d] := by simp [Nat.ModEq, Nat.add_mod]
        have hle : p.1.1 ≤ p.2.1 * d + p.1.1 % d := hleast.2 ⟨hmem, hmod⟩
        have hde : p.1.1 = (p.1.1 / d) * d + p.1.1 % d := by
          rw [mul_comm]; exact (Nat.div_add_mod p.1.1 d).symm
        have hlt_q : p.2.1 < p.1.1 / d := p.2.2
        have hmul : (p.2.1 + 1) * d ≤ (p.1.1 / d) * d := Nat.mul_le_mul_right d hlt_q
        rw [add_mul, one_mul] at hmul
        omega⟩
      left_inv := fun g ↦ by
        ext
        dsimp only
        have hmod : g.1 % d = w_of g.1 % d := (hw_mod g.1).symm
        rw [← hmod, mul_comm]
        exact Nat.div_add_mod g.1 d
      right_inv := fun ⟨⟨w, hw⟩, ⟨q, hq⟩⟩ ↦ by
        have hw_ap : w ∈ S.aperySet d := (hS.finite_aperySet (n := d)).mem_toFinset.mp hw
        have hmod : (q * d + w % d) % d = w % d := by simp [Nat.add_mod]
        have hfin : (⟨(q * d + w % d) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
            hS.aperySetEquivFin hd hd_pos ⟨w, hw_ap⟩ := by ext; simp [hmod]
        have hsub : (hS.aperySetEquivFin hd hd_pos).symm
            ⟨(q * d + w % d) % d, Nat.mod_lt _ hd_pos⟩ = ⟨w, hw_ap⟩ := by
          rw [hfin, Equiv.symm_apply_apply]
        have hw_eq : w_of (q * d + w % d) = w := congrArg Subtype.val hsub
        have hq_eq : (q * d + w % d) / d = q := by
          rw [add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hd_pos),
            zero_add]
        apply Sigma.ext (Subtype.ext hw_eq)
        refine (Fin.heq_ext_iff (by simp [hw_eq])).mpr ?_
        simpa using hq_eq }

private lemma selmer_two_mul_genus_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    2 * d * S.numericalGenus + d * (d - 1) =
      2 * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w := by
  have hg_eq : S.numericalGenus = ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w / d := by
    rw [numericalGenus_def, ← Nat.card_coe_set_eq,
      Nat.card_congr (selmerGapEquiv hS hd hd_pos), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (hS.finite_aperySet (n := d)).toFinset fun w ↦ w / d
  have hsum_w :
      d * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w / d +
        ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w % d =
        ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ Nat.div_add_mod w d
  have hsum_mod :
      2 * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w % d = d * (d - 1) := by
    let eFin : (hS.finite_aperySet (n := d)).toFinset ≃ Fin d :=
      (Equiv.subtypeEquivRight fun _ ↦ (hS.finite_aperySet (n := d)).mem_toFinset).trans
        (hS.aperySetEquivFin hd hd_pos)
    have hsort :
        ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w % d =
          ∑ w : (hS.finite_aperySet (n := d)).toFinset, w.1 % d :=
      (Finset.sum_coe_sort (hS.finite_aperySet (n := d)).toFinset fun w ↦ w % d).symm
    have hfin : ∑ w : (hS.finite_aperySet (n := d)).toFinset, w.1 % d = ∑ r : Fin d, r.1 := by
      refine Fintype.sum_equiv eFin _ _ fun x ↦ ?_
      simp [eFin]
    rw [hsort, hfin, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) d,
      mul_comm 2 _, Finset.sum_range_id_mul_two d]
  rw [hg_eq]
  linarith

end SelmerHelpers

section OrderIdealWeightBound

/-- Translation invariance of the lexicographic order on `Fin d →₀ ℕ`. -/
private lemma toLex_add_le_iff {d : ℕ} {f g z : Fin d →₀ ℕ} :
    toLex (f + z) ≤ toLex (g + z) ↔ toLex f ≤ toLex g := by
  suffices ∀ u v : Fin d →₀ ℕ, toLex (u + z) < toLex (v + z) ↔ toLex u < toLex v by
    rw [← not_lt, ← not_lt, this]
  intro u v
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨i, hlt_eq, hlt⟩ ↦ ⟨i, fun k hk ↦ ?_, ?_⟩,
    fun ⟨i, hlt_eq, hlt⟩ ↦ ⟨i, fun k hk ↦ ?_, ?_⟩⟩
  · have h : (u + z) k = (v + z) k := hlt_eq k hk
    rw [Finsupp.add_apply, Finsupp.add_apply] at h
    exact Nat.add_right_cancel h
  · have h : (u + z) i < (v + z) i := hlt
    rw [Finsupp.add_apply, Finsupp.add_apply] at h
    exact Nat.lt_of_add_lt_add_right h
  · change (u + z) k = (v + z) k
    rw [Finsupp.add_apply, Finsupp.add_apply, show u k = v k from hlt_eq k hk]
  · change (u + z) i < (v + z) i
    have h : u i < v i := hlt
    rw [Finsupp.add_apply, Finsupp.add_apply]
    exact Nat.add_lt_add_right h (z i)

/-- Updating coordinate `i` of `u` (where `u i = 0`) by `t` agrees with adding
`Finsupp.single i t`. -/
private lemma add_single_eq_of_apply_zero {d : ℕ} {u : Fin d →₀ ℕ} {i : Fin d}
    (hu : u i = 0) (t : ℕ) :
    (u + Finsupp.single i t) i = t ∧
      ∀ j : Fin d, j ≠ i → (u + Finsupp.single i t) j = u j := by
  refine ⟨by simp [hu], fun j hj ↦ ?_⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]

/-- Every `x : Fin d →₀ ℕ` decomposes uniquely into its `i`-erased base `x - single i (x i)` and
`single i (x i)`. -/
private lemma erase_coord_add_single {d : ℕ} (x : Fin d →₀ ℕ) (i : Fin d) :
    (x - Finsupp.single i (x i)) + Finsupp.single i (x i) = x := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

/-- **Zhai's order-ideal linear-weight lemma**: let `L : Finset (Fin d →₀ ℕ)` be a finite
downward-closed subset of `ℕ^d` (`y ≤ x ∈ L → y ∈ L`), let `a : Fin d → ℕ` be nonnegative weights,
let `ℓ x = ∑ i, x i * a i`, and suppose `ℓ x ≤ M` for every `x ∈ L`. Then
`(d + 1) * ∑ x ∈ L, ℓ x ≤ d * L.card * M`. -/
private lemma mul_sum_weight_le_of_downwardClosed {d : ℕ} (L : Finset (Fin d →₀ ℕ))
    (hdown : ∀ ⦃x y : Fin d →₀ ℕ⦄, x ∈ L → y ≤ x → y ∈ L)
    (a : Fin d → ℕ) {M : ℕ}
    (hM : ∀ x ∈ L, (∑ j : Fin d, x j * a j) ≤ M) :
    (d + 1) * ∑ x ∈ L, (∑ j : Fin d, x j * a j) ≤ d * L.card * M := by
  classical
  let wt (x : Fin d →₀ ℕ) : ℕ := ∑ j : Fin d, x j * a j
  have hwt_add_single : ∀ (u : Fin d →₀ ℕ) (i : Fin d) (t : ℕ),
      wt (u + Finsupp.single i t) = wt u + t * a i := by
    intro u i t
    simp only [wt, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Finsupp.single_eq_of_ne hj, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  -- Coordinatewise inequality: for each i : Fin d, ∑ x ∈ L, x i * a i ≤ ∑ x ∈ L, (M - wt x)
  have hcoord : ∀ i : Fin d,
      ∑ x ∈ L, x i * a i ≤ ∑ x ∈ L, (M - wt x) := by
    intro i
    let proj (x : Fin d →₀ ℕ) : Fin d →₀ ℕ := x - Finsupp.single i (x i)
    let P_i : Finset (Fin d →₀ ℕ) := L.filter fun u ↦ u i = 0
    have hproj_zero : ∀ x : Fin d →₀ ℕ, (proj x) i = 0 := by
      intro x; simp [proj]
    have hproj_mem : ∀ x ∈ L, proj x ∈ P_i := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hdown hx ?_, hproj_zero x⟩
      intro j; simp [proj]
    -- Boundedness of each slice {t | u + single i t ∈ L}
    let B : ℕ := L.sup (fun x ↦ x i) + 1
    have hslice_lt_B : ∀ u ∈ P_i, ∀ t : ℕ, u + Finsupp.single i t ∈ L → t < B := by
      intro u hu t hmem
      have hu0 : u i = 0 := (Finset.mem_filter.mp hu).2
      have hval : (u + Finsupp.single i t) i = t := (add_single_eq_of_apply_zero hu0 t).1
      have hle : (u + Finsupp.single i t) i ≤ L.sup (fun x ↦ x i) :=
        Finset.le_sup (f := fun x : Fin d →₀ ℕ ↦ x i) hmem
      omega
    -- Slice length s(u) = min {t ≤ B | u + single i t ∉ L} ≥ 1
    let sliceLen (u : Fin d →₀ ℕ) : ℕ :=
      ((Finset.range (B + 1)).filter fun t ↦ u + Finsupp.single i t ∉ L).min' ⟨B, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hmem ↦ ?_⟩
        by_cases huL : u ∈ P_i
        · exact Nat.lt_irrefl B (hslice_lt_B u huL B hmem)
        · have hu_not : ¬ (u ∈ L ∧ u i = 0) := by simpa [P_i] using huL
          by_cases hui0 : u i = 0
          · exact hu_not ⟨hdown hmem (by intro j; simp), hui0⟩
          · have hle : (u + Finsupp.single i B) i ≤ L.sup (fun x ↦ x i) :=
              Finset.le_sup (f := fun x : Fin d →₀ ℕ ↦ x i) hmem
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
            omega⟩
    have hslice_iff : ∀ u ∈ P_i, ∀ t : ℕ,
        u + Finsupp.single i t ∈ L ↔ t < sliceLen u := by
      intro u hu t
      let badSet := (Finset.range (B + 1)).filter fun k ↦ u + Finsupp.single i k ∉ L
      have hbad_ne : badSet.Nonempty := ⟨B, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), fun hmem ↦ Nat.lt_irrefl B (hslice_lt_B u hu B hmem)⟩⟩
      have hmin_mem : sliceLen u ∈ badSet := Finset.min'_mem badSet hbad_ne
      have hmin_notL : u + Finsupp.single i (sliceLen u) ∉ L := (Finset.mem_filter.mp hmin_mem).2
      constructor
      · intro hmem
        by_contra hge
        have hle_t : sliceLen u ≤ t := Nat.not_lt.mp hge
        exact hmin_notL (hdown hmem fun j ↦ by
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega)
      · intro hlt
        have ht_B : t < B + 1 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1; omega
        by_contra hnotL
        exact not_le_of_gt hlt (Finset.min'_le badSet t
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_B, hnotL⟩))
    have hslice_pos : ∀ u ∈ P_i, 1 ≤ sliceLen u := by
      intro u hu
      have huL : u ∈ L := (Finset.mem_filter.mp hu).1
      have h0 : u + Finsupp.single i 0 ∈ L := by simpa using huL
      exact (hslice_iff u hu 0).mp h0
    -- Fiber partition L = P_i.biUnion (fun u ↦ (range (sliceLen u)).image (u + single i ·))
    let fiber (u : Fin d →₀ ℕ) : Finset (Fin d →₀ ℕ) :=
      (Finset.range (sliceLen u)).image fun t ↦ u + Finsupp.single i t
    have hL_eq_biUnion : L = P_i.biUnion fiber := by
      ext x
      simp only [Finset.mem_biUnion, fiber, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        refine ⟨proj x, hproj_mem x hx, x i, ?_, erase_coord_add_single x i⟩
        exact (hslice_iff (proj x) (hproj_mem x hx) (x i)).mp
          ((erase_coord_add_single x i).symm ▸ hx)
      · rintro ⟨u, hu, t, ht, rfl⟩
        exact (hslice_iff u hu t).mpr ht
    have hpw_disj : (P_i : Set (Fin d →₀ ℕ)).PairwiseDisjoint fiber := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨t₂, _, h₂⟩ := Finset.mem_image.mp hx₂
      have hu₁0 : u₁ i = 0 := (Finset.mem_filter.mp hu₁).2
      have hu₂0 : u₂ i = 0 := (Finset.mem_filter.mp hu₂).2
      apply hne
      ext j
      by_cases hji : j = i
      · subst hji; omega
      · have h_eq := congrArg (fun f : Fin d →₀ ℕ ↦ f j) h₂
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hji,
          Finsupp.single_eq_of_ne hji, add_zero, add_zero] at h_eq
        exact h_eq.symm
    have hfiber_inj : ∀ u ∈ P_i,
        Set.InjOn (fun t : ℕ ↦ u + Finsupp.single i t) (Finset.range (sliceLen u)) := by
      intro u hu t₁ _ t₂ _ heq
      have hu0 : u i = 0 := (Finset.mem_filter.mp hu).2
      have h_eq := congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
      simpa [hu0] using h_eq
    -- Bound on each fiber by reversing t ↦ sliceLen u - 1 - t
    have hfiber_le : ∀ u ∈ P_i,
        ∑ x ∈ fiber u, x i * a i ≤ ∑ x ∈ fiber u, (M - wt x) := by
      intro u hu
      have hu0 : u i = 0 := (Finset.mem_filter.mp hu).2
      have hs_pos : 1 ≤ sliceLen u := hslice_pos u hu
      rw [Finset.sum_image (hfiber_inj u hu), Finset.sum_image (hfiber_inj u hu)]
      have hlhs_simp : ∑ t ∈ Finset.range (sliceLen u), (u + Finsupp.single i t) i * a i =
          ∑ t ∈ Finset.range (sliceLen u), t * a i :=
        Finset.sum_congr rfl fun t _ ↦ by simp [hu0]
      rw [hlhs_simp, ← Finset.sum_range_reflect (fun t ↦ t * a i) (sliceLen u)]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hend_mem : u + Finsupp.single i (sliceLen u - 1) ∈ L :=
        (hslice_iff u hu (sliceLen u - 1)).mpr (by omega)
      have hend_le : wt (u + Finsupp.single i (sliceLen u - 1)) ≤ M := hM _ hend_mem
      rw [hwt_add_single] at hend_le
      rw [hwt_add_single]
      have hmul_sub : (sliceLen u - 1 - t) * a i + t * a i = (sliceLen u - 1) * a i := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    conv_lhs => rw [hL_eq_biUnion]
    conv_rhs => rw [hL_eq_biUnion]
    rw [Finset.sum_biUnion hpw_disj, Finset.sum_biUnion hpw_disj]
    exact Finset.sum_le_sum hfiber_le
  -- Sum the coordinatewise inequality over i : Fin d
  have hsum_coord :
      ∑ i : Fin d, ∑ x ∈ L, x i * a i ≤ ∑ i : Fin d, ∑ x ∈ L, (M - wt x) :=
    Finset.sum_le_sum fun i _ ↦ hcoord i
  rw [Finset.sum_comm] at hsum_coord
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_coord
  have hsub_sum : ∑ x ∈ L, (M - wt x) + ∑ x ∈ L, wt x = L.card * M := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x ∈ L, (M - wt x + wt x) = ∑ _x ∈ L, M :=
        Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hM x hx)
      _ = L.card * M := by simp
  change (d + 1) * ∑ x ∈ L, wt x ≤ d * L.card * M
  have hwt_def : ∑ x ∈ L, ∑ i : Fin d, x i * a i = ∑ x ∈ L, wt x := rfl
  rw [hwt_def] at hsum_coord
  have hmul_eq : d * ∑ x ∈ L, (M - wt x) + d * ∑ x ∈ L, wt x = d * L.card * M := by
    rw [← mul_add, hsub_sum, mul_assoc]
  linarith

end OrderIdealWeightBound

section ZhaiBound

variable {S : AddSubmonoid ℕ}

/-- Every element of `closure (insert m G)` admits a decomposition `q * m + ∑ i, x i * g i` where
`g : Fin d ≃ G` enumerates the finite set `G`. -/
private lemma exists_apery_finsupp_rep {m d : ℕ} {G : Finset ℕ} (enumG : Fin d ≃ G)
    (hclos : closure (insert m (G : Set ℕ)) = S) {w : ℕ} (hw : w ∈ S.aperySet m) :
    ∃ x : Fin d →₀ ℕ, ∑ i : Fin d, x i * (enumG i).1 = w := by
  suffices ∀ s ∈ S, ∃ q : ℕ, ∃ x : Fin d →₀ ℕ, q * m + ∑ i : Fin d, x i * (enumG i).1 = s by
    obtain ⟨q, x, hqx⟩ := this w (aperySet_subset hw)
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨x, by simpa using hqx⟩
    · exfalso
      have hrestS : (q - 1) * m + ∑ i : Fin d, x i * (enumG i).1 ∈ S := by
        rw [← hclos]
        refine add_mem (by rw [← smul_eq_mul]; exact nsmul_mem (subset_closure (by simp)) _) ?_
        have hsum_mem : ∀ A : Finset (Fin d),
            ∑ i ∈ A, x i * (enumG i).1 ∈ closure (insert m (G : Set ℕ)) := by
          intro A
          classical
          induction A using Finset.induction_on with
          | empty => simp
          | insert j A hj ih =>
            rw [Finset.sum_insert hj]
            refine add_mem ?_ ih
            rw [← smul_eq_mul]
            exact nsmul_mem (subset_closure (Set.mem_insert_of_mem m (enumG j).2)) (x j)
        exact hsum_mem Finset.univ
      exact (mem_aperySet_iff.mp hw).2 _ hrestS (by
        have hqm : (q - 1) * m + m = q * m := by
          have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)
          calc (q - 1) * m + m = (q - 1 + 1) * m := by ring
            _ = q * m := by rw [hq1]
        omega)
  intro s hs
  rw [← hclos] at hs
  induction hs using closure_induction with
  | mem u hu =>
    rcases Set.mem_insert_iff.mp hu with rfl | huG
    · exact ⟨1, 0, by simp⟩
    · let idx : Fin d := enumG.symm ⟨u, huG⟩
      refine ⟨0, Finsupp.single idx 1, ?_⟩
      simp only [zero_mul, zero_add]
      rw [Finset.sum_eq_single idx]
      · simp [idx]
      · intro j _ hj; rw [Finsupp.single_eq_of_ne hj, zero_mul]
      · intro h; exact (h (Finset.mem_univ idx)).elim
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨q₁, x₁, rfl⟩ := ih1
    obtain ⟨q₂, x₂, rfl⟩ := ih2
    refine ⟨q₁ + q₂, x₁ + x₂, ?_⟩
    simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    ring

/-- **Zhai's Apéry-sum inequality**: for every numerical semigroup `S` (including `S = ⊤`), with
multiplicity `m = S.numericalMultiplicity` and embedding dimension `e = S.numericalEmbeddingDim`,
`e * ∑ w ∈ Ap(S, m), w ≤ (e - 1) * m * sSup Ap(S, m)`. -/
theorem IsNumericalSemigroup.mul_sum_aperySet_le_zhai (hS : S.IsNumericalSemigroup) :
    S.numericalEmbeddingDim *
        ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w ≤
      (S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
        sSup (S.aperySet S.numericalMultiplicity) := by
  classical
  by_cases htop : S = ⊤
  · subst htop
    simp
  · let m := S.numericalMultiplicity
    let e := S.numericalEmbeddingDim
    let M := sSup (S.aperySet m)
    have hm_pos : 0 < m := numericalMultiplicity_pos hS
    have hm_mem : m ∈ S := numericalMultiplicity_mem hS
    have hm_gen : m ∈ S.minimalGenerators := hS.multiplicity_mem_minimalGenerators
    have he_ge2 : 2 ≤ e := hS.two_le_numericalEmbeddingDim_of_ne_top htop
    let d := e - 1
    have hd_succ : d + 1 = e := by omega
    let Gset : Set ℕ := S.minimalGenerators \ {m}
    have hfin_G : Gset.Finite := S.finite_minimalGenerators.sdiff
    let G : Finset ℕ := hfin_G.toFinset
    have hG_card : G.card = d := by
      rw [← Set.ncard_eq_toFinset_card Gset hfin_G, Set.ncard_sdiff_singleton_of_mem hm_gen]
      rfl
    let enumG : Fin d ≃ G := (Fintype.equivFinOfCardEq (by simp [hG_card])).symm
    have hclos : closure (insert m (G : Set ℕ)) = S := by
      have hins : insert m (G : Set ℕ) = S.minimalGenerators := by
        rw [Set.Finite.coe_toFinset]
        ext z; by_cases hzm : z = m
        · subst hzm; simp [hm_gen]
        · simp [Gset, hzm]
      rw [hins, S.closure_minimalGenerators]
    have ha_pos : ∀ i : Fin d, 1 ≤ (enumG i).1 := by
      intro i
      have hi_mem : (enumG i).1 ∈ S.minimalGenerators :=
        (hfin_G.mem_toFinset.mp (enumG i).2).1
      exact ((isMinimalGenerator_iff S _).mp ((mem_minimalGenerators_iff S).mp hi_mem)).2.1
    let wt (x : Fin d →₀ ℕ) : ℕ := ∑ i : Fin d, x i * (enumG i).1
    have hwt_add : ∀ x y : Fin d →₀ ℕ, wt (x + y) = wt x + wt y := by
      intro x y
      simp only [wt, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    have hwt_mem_S : ∀ x : Fin d →₀ ℕ, wt x ∈ S := by
      intro x
      rw [← hclos]
      have hsum_mem : ∀ A : Finset (Fin d),
          ∑ i ∈ A, x i * (enumG i).1 ∈ closure (insert m (G : Set ℕ)) := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | insert j A hj ih =>
          rw [Finset.sum_insert hj]
          refine add_mem ?_ ih
          rw [← smul_eq_mul]
          exact nsmul_mem (subset_closure (Set.mem_insert_of_mem m (enumG j).2)) (x j)
      exact hsum_mem Finset.univ
    -- Finite fiber R(w) = {x : Fin d →₀ ℕ | wt x = w} via coordinate bound x i ≤ w
    let box (w : ℕ) : Finset (Fin d →₀ ℕ) :=
      Fintype.piFinset (fun _ : Fin d ↦ Finset.range (w + 1)) |>.map
        ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
    have hmem_box_of_wt_eq : ∀ w : ℕ, ∀ x : Fin d →₀ ℕ, wt x = w → x ∈ box w := by
      intro w x hxw
      simp only [box, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨x, fun i ↦ ?_, by simp⟩
      have hsingle : x i * (enumG i).1 ≤ wt x :=
        Finset.single_le_sum (f := fun j ↦ x j * (enumG j).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have h1 : x i ≤ x i * (enumG i).1 := Nat.le_mul_of_pos_right _ (ha_pos i)
      omega
    let fib (w : ℕ) : Finset (Fin d →₀ ℕ) := (box w).filter fun x ↦ wt x = w
    have hmem_fib_iff : ∀ w x, x ∈ fib w ↔ wt x = w := fun w x ↦
      ⟨fun h ↦ (Finset.mem_filter.mp h).2,
        fun h ↦ Finset.mem_filter.mpr ⟨hmem_box_of_wt_eq w x h, h⟩⟩
    have hfib_ne : ∀ w ∈ S.aperySet m, (fib w).Nonempty := by
      intro w hw
      obtain ⟨x, hxw⟩ := exists_apery_finsupp_rep enumG hclos hw
      exact ⟨x, (hmem_fib_iff w x).mpr hxw⟩
    -- Lexicographically minimal representation minRep(w) ∈ fib(w)
    let minRep (w : ℕ) : Fin d →₀ ℕ :=
      if h : (fib w).Nonempty then
        ofLex (((fib w).image toLex).min' (h.image toLex))
      else 0
    have hminRep_spec : ∀ w, (h : (fib w).Nonempty) →
        wt (minRep w) = w ∧ ∀ y : Fin d →₀ ℕ, wt y = w → toLex (minRep w) ≤ toLex y := by
      intro w h
      have hmem_img := Finset.min'_mem ((fib w).image toLex) (h.image toLex)
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.mem_image.mp hmem_img
      have hm_eq : minRep w = x₀ := by
        simp only [minRep, h, ↓reduceDIte]; rw [← hx₀_eq]; rfl
      refine ⟨(hmem_fib_iff w _).mp (hm_eq ▸ hx₀), fun y hy ↦ ?_⟩
      simp only [minRep, h, ↓reduceDIte, toLex_ofLex]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem toLex ((hmem_fib_iff w y).mpr hy))
    let ApFin : Finset ℕ := (hS.finite_aperySet (n := m)).toFinset
    let L : Finset (Fin d →₀ ℕ) := ApFin.image minRep
    have hminRep_inj : Set.InjOn minRep (ApFin : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h₁ :=
        (hminRep_spec w₁ (hfib_ne w₁ ((hS.finite_aperySet (n := m)).mem_toFinset.mp hw₁))).1
      have h₂ :=
        (hminRep_spec w₂ (hfib_ne w₂ ((hS.finite_aperySet (n := m)).mem_toFinset.mp hw₂))).1
      rw [← h₁, ← h₂, heq]
    have hL_card : L.card = m := by
      rw [Finset.card_image_of_injOn hminRep_inj, hS.card_toFinset_aperySet hm_mem]
    have hL_sum : ∑ x ∈ L, wt x = ∑ w ∈ ApFin, w := by
      rw [Finset.sum_image hminRep_inj]
      exact Finset.sum_congr rfl fun w hw ↦
        (hminRep_spec w (hfib_ne w ((hS.finite_aperySet (n := m)).mem_toFinset.mp hw))).1
    have hL_le_M : ∀ x ∈ L, wt x ≤ M := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hw_ap : w ∈ S.aperySet m := (hS.finite_aperySet (n := m)).mem_toFinset.mp hw
      rw [(hminRep_spec w (hfib_ne w hw_ap)).1]
      exact le_csSup (hS.finite_aperySet (n := m)).bddAbove hw_ap
    -- Downward closure of L under coordinatewise order
    have hL_down : ∀ ⦃x y : Fin d →₀ ℕ⦄, x ∈ L → y ≤ x → y ∈ L := by
      intro x y hx hyx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hw_ap : w ∈ S.aperySet m := (hS.finite_aperySet (n := m)).mem_toFinset.mp hw
      obtain ⟨hw_wt, hw_min⟩ := hminRep_spec w (hfib_ne w hw_ap)
      let z : Fin d →₀ ℕ := minRep w - y
      have hyz : y + z = minRep w := by
        ext i; simp only [z, Finsupp.add_apply, Finsupp.tsub_apply]
        exact Nat.add_sub_of_le (hyx i)
      have hy_ap : wt y ∈ S.aperySet m := by
        refine mem_aperySet_iff.mpr ⟨hwt_mem_S y, fun s' hs' heq_s ↦ ?_⟩
        have hw_decomp : (s' + wt z) + m = w := by
          have := congrArg wt hyz
          rw [hwt_add, hw_wt, ← heq_s] at this
          omega
        exact (mem_aperySet_iff.mp hw_ap).2 (s' + wt z) (S.add_mem hs' (hwt_mem_S z)) hw_decomp
      have hy_eq_min : y = minRep (wt y) := by
        obtain ⟨hm_wt, hm_le⟩ := hminRep_spec (wt y) (hfib_ne (wt y) hy_ap)
        apply toLex.injective
        refine le_antisymm ?_ (hm_le y rfl)
        rw [← toLex_add_le_iff (z := z), hyz]
        exact hw_min (minRep (wt y) + z) (by
          have := congrArg wt hyz
          rw [hwt_add, hm_wt]
          rwa [hwt_add, hw_wt] at this)
      rw [hy_eq_min]
      exact Finset.mem_image_of_mem minRep ((hS.finite_aperySet (n := m)).mem_toFinset.mpr hy_ap)
    have hbound := mul_sum_weight_le_of_downwardClosed L hL_down (fun i ↦ (enumG i).1) hL_le_M
    rw [hd_succ, hL_sum, hL_card] at hbound
    exact hbound

/-- Integer Frobenius form of **Zhai's Apéry-sum inequality** for proper numerical semigroups
`S ≠ ⊤`:
`e(S) * ∑ w ∈ Ap(S, m(S)), w ≤ (e(S) - 1) * m(S) * (F(S) + m(S))` in `ℤ`. -/
theorem IsNumericalSemigroup.mul_sum_aperySet_le_zhai_int
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.numericalEmbeddingDim : ℤ) *
        ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, (w : ℤ) ≤
      ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalMultiplicity : ℤ) *
        (S.numericalFrobenius + S.numericalMultiplicity) := by
  have he2 : 2 ≤ S.numericalEmbeddingDim := hS.two_le_numericalEmbeddingDim_of_ne_top hne
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hm_mem : S.numericalMultiplicity ∈ S := numericalMultiplicity_mem hS
  have hsel := selmer_frobenius_eq_sSup_sub hS hm_mem hm_pos
  have hnat :
      ((S.numericalEmbeddingDim *
          ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w : ℕ) : ℤ) ≤
        (((S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
          sSup (S.aperySet S.numericalMultiplicity) : ℕ) : ℤ) := by
    exact_mod_cast hS.mul_sum_aperySet_le_zhai
  have he1 : 1 ≤ S.numericalEmbeddingDim := by omega
  push_cast [he1] at hnat
  have hfm : S.numericalFrobenius + S.numericalMultiplicity =
      ((sSup (S.aperySet S.numericalMultiplicity) : ℕ) : ℤ) := by omega
  rw [hfm]
  exact hnat

/-- Embedding-dimension specialization (`2 ≤ e(S)`) of **Zhai's integer Apéry-sum inequality**. -/
theorem IsNumericalSemigroup.mul_sum_aperySet_le_zhai_int_of_two_le
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    (S.numericalEmbeddingDim : ℤ) *
        ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, (w : ℤ) ≤
      ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalMultiplicity : ℤ) *
        (S.numericalFrobenius + S.numericalMultiplicity) :=
  hS.mul_sum_aperySet_le_zhai_int fun htop ↦ by subst htop; simp at he

/-- Conductor form of **Zhai's Apéry-sum inequality**: for any numerical semigroup `S`,
`e(S) * ∑ w ∈ Ap(S, m(S)), w ≤ (e(S) - 1) * m(S) * (c(S) + m(S) - 1)`. -/
theorem IsNumericalSemigroup.mul_sum_aperySet_le_zhai_add (hS : S.IsNumericalSemigroup) :
    S.numericalEmbeddingDim *
        ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w ≤
      (S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
        (S.numericalConductor + S.numericalMultiplicity - 1) := by
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hm_mem : S.numericalMultiplicity ∈ S := numericalMultiplicity_mem hS
  have hsel := selmer_frobenius_eq_sSup_sub hS hm_mem hm_pos
  have hcond := numericalFrobenius_add_one S
  have hsSup_eq : sSup (S.aperySet S.numericalMultiplicity) =
      S.numericalConductor + S.numericalMultiplicity - 1 := by omega
  rw [← hsSup_eq]
  exact hS.mul_sum_aperySet_le_zhai

/-- **Zhai's genus-conductor inequality**: for every numerical semigroup `S`,
`2 * e(S) * g(S) + e(S) * (m(S) - 1) ≤ 2 * (e(S) - 1) * (c(S) + m(S) - 1)`. -/
theorem IsNumericalSemigroup.two_mul_numericalEmbeddingDim_mul_numericalGenus_le_zhai
    (hS : S.IsNumericalSemigroup) :
    2 * S.numericalEmbeddingDim * S.numericalGenus +
        S.numericalEmbeddingDim * (S.numericalMultiplicity - 1) ≤
      2 * (S.numericalEmbeddingDim - 1) *
        (S.numericalConductor + S.numericalMultiplicity - 1) := by
  let m := S.numericalMultiplicity
  let e := S.numericalEmbeddingDim
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hsel := selmer_two_mul_genus_add hS hm_mem hm_pos
  have hzhai := hS.mul_sum_aperySet_le_zhai_add
  have hmul_m :
      m * (2 * e * S.numericalGenus + e * (m - 1)) ≤
        m * (2 * (e - 1) * (S.numericalConductor + m - 1)) := by
    have h1 : m * (2 * e * S.numericalGenus + e * (m - 1)) =
        e * (2 * m * S.numericalGenus + m * (m - 1)) := by ring
    have h2 : e * (2 * m * S.numericalGenus + m * (m - 1)) =
        2 * (e * ∑ w ∈ (hS.finite_aperySet (n := m)).toFinset, w) := by
      rw [hsel]; ring
    have h3 : m * (2 * (e - 1) * (S.numericalConductor + m - 1)) =
        2 * ((e - 1) * m * (S.numericalConductor + m - 1)) := by ring
    rw [h1, h2, h3]
    exact Nat.mul_le_mul_left 2 hzhai
  exact Nat.le_of_mul_le_mul_left hmul_m hm_pos

/-- **Zhai's conductor / left-card inequality** in `ℕ`: for every numerical semigroup `S`
(including `S = ⊤`), `2 * c(S) ≤ 2 * e(S) * n(S) + (e(S) - 2) * (m(S) - 1)`. -/
theorem IsNumericalSemigroup.two_mul_numericalConductor_le_zhai (hS : S.IsNumericalSemigroup) :
    2 * S.numericalConductor ≤
      2 * S.numericalEmbeddingDim * S.numericalLeftCard +
        (S.numericalEmbeddingDim - 2) * (S.numericalMultiplicity - 1) := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have he2 : 2 ≤ S.numericalEmbeddingDim := hS.two_le_numericalEmbeddingDim_of_ne_top htop
    have hm1 : 1 ≤ S.numericalMultiplicity := numericalMultiplicity_pos hS
    have hpart := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
    have hgen := hS.two_mul_numericalEmbeddingDim_mul_numericalGenus_le_zhai
    obtain ⟨k, hk⟩ : ∃ k, S.numericalEmbeddingDim = k + 2 := ⟨S.numericalEmbeddingDim - 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, S.numericalMultiplicity = r + 1 := ⟨S.numericalMultiplicity - 1, by omega⟩
    rw [hk, hr, hpart] at hgen ⊢
    have hk1 : k + 2 - 1 = k + 1 := by omega
    have hk2 : k + 2 - 2 = k := by omega
    have hr1 : r + 1 - 1 = r := by omega
    have hsub : S.numericalGenus + S.numericalLeftCard + (r + 1) - 1 =
        S.numericalGenus + S.numericalLeftCard + r := by omega
    rw [hk1, hr1, hsub] at hgen
    rw [hk2, hr1]
    nlinarith

/-- Integer form of **Zhai's conductor inequality** for proper numerical semigroups `S ≠ ⊤`:
`2 * c(S) ≤ 2 * e(S) * n(S) + (e(S) - 2) * (m(S) - 1)` in `ℤ`. -/
theorem IsNumericalSemigroup.two_mul_numericalConductor_le_zhai_int
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    2 * (S.numericalConductor : ℤ) ≤
      2 * (S.numericalEmbeddingDim : ℤ) * (S.numericalLeftCard : ℤ) +
        ((S.numericalEmbeddingDim : ℤ) - 2) * ((S.numericalMultiplicity : ℤ) - 1) := by
  have he2 : 2 ≤ S.numericalEmbeddingDim := hS.two_le_numericalEmbeddingDim_of_ne_top hne
  have hm1 : 1 ≤ S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hnat :
      ((2 * S.numericalConductor : ℕ) : ℤ) ≤
        ((2 * S.numericalEmbeddingDim * S.numericalLeftCard +
          (S.numericalEmbeddingDim - 2) * (S.numericalMultiplicity - 1) : ℕ) : ℤ) := by
    exact_mod_cast hS.two_mul_numericalConductor_le_zhai
  push_cast [he2, hm1] at hnat
  exact hnat

/-- Rational sporadic-density form of **Zhai's theorem**: for every proper numerical semigroup
`S ≠ ⊤`, `1 / e(S) - ((m(S) - 1) / c(S)) * ((e(S) - 2) / (2 * e(S))) ≤ n(S) / c(S)` in `ℚ`. -/
theorem IsNumericalSemigroup.zhai_wilf_density_bound_rat
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    1 / (S.numericalEmbeddingDim : ℚ) -
        ((S.numericalMultiplicity : ℚ) - 1) / (S.numericalConductor : ℚ) *
          (((S.numericalEmbeddingDim : ℚ) - 2) / (2 * (S.numericalEmbeddingDim : ℚ))) ≤
      (S.numericalLeftCard : ℚ) / (S.numericalConductor : ℚ) := by
  have he_pos : (0 : ℚ) < S.numericalEmbeddingDim :=
    Nat.cast_pos.mpr hS.numericalEmbeddingDim_pos
  have hc_pos : (0 : ℚ) < S.numericalConductor := by
    have hF_nonneg := numericalFrobenius_nonneg hS hne
    have hadd := numericalFrobenius_add_one S
    exact Nat.cast_pos.mpr (by omega)
  have hint := hS.two_mul_numericalConductor_le_zhai_int hne
  have hrat :
      2 * (S.numericalConductor : ℚ) ≤
        2 * (S.numericalEmbeddingDim : ℚ) * (S.numericalLeftCard : ℚ) +
          ((S.numericalEmbeddingDim : ℚ) - 2) * ((S.numericalMultiplicity : ℚ) - 1) := by
    exact_mod_cast hint
  have h2ec_pos : (0 : ℚ) < 2 * (S.numericalEmbeddingDim : ℚ) * (S.numericalConductor : ℚ) := by
    positivity
  rw [← mul_le_mul_iff_right₀ h2ec_pos]
  have he_ne : (S.numericalEmbeddingDim : ℚ) ≠ 0 := he_pos.ne'
  have hc_ne : (S.numericalConductor : ℚ) ≠ 0 := hc_pos.ne'
  field_simp
  linarith

/-- Embedding-dimension form (`2 ≤ e(S)`) of **Zhai's rational sporadic-density bound** in `ℚ`. -/
theorem IsNumericalSemigroup.zhai_wilf_density_bound_rat_of_two_le
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    1 / (S.numericalEmbeddingDim : ℚ) -
        ((S.numericalMultiplicity : ℚ) - 1) / (S.numericalConductor : ℚ) *
          (((S.numericalEmbeddingDim : ℚ) - 2) / (2 * (S.numericalEmbeddingDim : ℚ))) ≤
      (S.numericalLeftCard : ℚ) / (S.numericalConductor : ℚ) :=
  hS.zhai_wilf_density_bound_rat fun htop ↦ by subst htop; simp at he

/-- Real sporadic-density form of **Zhai's theorem**: for every proper numerical semigroup `S ≠ ⊤`,
`1 / e(S) - ((m(S) - 1) / c(S)) * ((e(S) - 2) / (2 * e(S))) ≤ n(S) / c(S)` in `ℝ`. -/
theorem IsNumericalSemigroup.zhai_wilf_density_bound_real
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    1 / (S.numericalEmbeddingDim : ℝ) -
        ((S.numericalMultiplicity : ℝ) - 1) / (S.numericalConductor : ℝ) *
          (((S.numericalEmbeddingDim : ℝ) - 2) / (2 * (S.numericalEmbeddingDim : ℝ))) ≤
      (S.numericalLeftCard : ℝ) / (S.numericalConductor : ℝ) := by
  have he_pos : (0 : ℝ) < S.numericalEmbeddingDim :=
    Nat.cast_pos.mpr hS.numericalEmbeddingDim_pos
  have hc_pos : (0 : ℝ) < S.numericalConductor := by
    have hF_nonneg := numericalFrobenius_nonneg hS hne
    have hadd := numericalFrobenius_add_one S
    exact Nat.cast_pos.mpr (by omega)
  have hint := hS.two_mul_numericalConductor_le_zhai_int hne
  have hreal :
      2 * (S.numericalConductor : ℝ) ≤
        2 * (S.numericalEmbeddingDim : ℝ) * (S.numericalLeftCard : ℝ) +
          ((S.numericalEmbeddingDim : ℝ) - 2) * ((S.numericalMultiplicity : ℝ) - 1) := by
    exact_mod_cast hint
  have h2ec_pos : (0 : ℝ) < 2 * (S.numericalEmbeddingDim : ℝ) * (S.numericalConductor : ℝ) := by
    positivity
  rw [← mul_le_mul_iff_right₀ h2ec_pos]
  have he_ne : (S.numericalEmbeddingDim : ℝ) ≠ 0 := he_pos.ne'
  have hc_ne : (S.numericalConductor : ℝ) ≠ 0 := hc_pos.ne'
  field_simp
  linarith

/-- Frobenius-genus density form of **Zhai's theorem** in `ℝ`: for every proper numerical semigroup
`S ≠ ⊤`,
`1 / e(S) - ((m(S) - 1) / (F(S) + 1)) * ((e(S) - 2) / (2 * e(S))) ≤ (F(S) + 1 - g(S)) / (F(S) + 1)`.
-/
theorem IsNumericalSemigroup.zhai_frobenius_density_bound_real
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    1 / (S.numericalEmbeddingDim : ℝ) -
        ((S.numericalMultiplicity : ℝ) - 1) / ((S.numericalFrobenius : ℝ) + 1) *
          (((S.numericalEmbeddingDim : ℝ) - 2) / (2 * (S.numericalEmbeddingDim : ℝ))) ≤
      ((S.numericalFrobenius : ℝ) + 1 - (S.numericalGenus : ℝ)) /
        ((S.numericalFrobenius : ℝ) + 1) := by
  have hc_eq : (S.numericalFrobenius : ℝ) + 1 = (S.numericalConductor : ℝ) := by
    exact_mod_cast numericalFrobenius_add_one S
  have hn_eq :
      (S.numericalConductor : ℝ) - (S.numericalGenus : ℝ) = (S.numericalLeftCard : ℝ) := by
    have hpart : (S.numericalConductor : ℝ) =
        (S.numericalGenus : ℝ) + (S.numericalLeftCard : ℝ) := by
      exact_mod_cast hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
    linarith
  rw [hc_eq, hn_eq]
  exact hS.zhai_wilf_density_bound_real hne

end ZhaiBound

section BenchmarkWitnesses

/-- **Boundary check on `⊤ = ℕ`**: at `S = ⊤`, `e = 1`, `m = 1`, `c = 0`, `n = 0`, and
`Ap(⊤, 1) = {0}`, so both Zhai's Apéry-sum inequality (`0 = 0`) and Zhai's conductor inequality
(`0 = 0`) hold with equality. -/
theorem zhai_bound_top :
    let S : AddSubmonoid ℕ := ⊤
    S.numericalEmbeddingDim = 1 ∧ S.numericalMultiplicity = 1 ∧ S.numericalConductor = 0 ∧
      S.numericalLeftCard = 0 ∧
      S.numericalEmbeddingDim *
          ∑ w ∈ (isNumericalSemigroup_top.finite_aperySet
            (n := S.numericalMultiplicity)).toFinset, w =
        (S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
          sSup (S.aperySet S.numericalMultiplicity) ∧
      2 * S.numericalConductor =
        2 * S.numericalEmbeddingDim * S.numericalLeftCard +
          (S.numericalEmbeddingDim - 2) * (S.numericalMultiplicity - 1) := by
  simp

/-- **Equality witness on `⟨2, 3⟩`**: `⟨2, 3⟩` has `m = 2`, `e = 2`, `c = 2`, `g = 1`, `n = 1`,
`Ap(⟨2, 3⟩, 2) = {0, 3}`, and `w* = 3`, attaining exact equality in both Zhai's Apéry-sum
inequality (`2 * 3 = 6 = 1 * 2 * 3`) and Zhai's conductor inequality (`2 * 2 = 4 = 2 * 2 * 1 + 0`).
-/
theorem zhai_equality_closure_two_three :
    let S := closure ({2, 3} : Set ℕ)
    let hS := isNumericalSemigroup_closure_two_three
    S.numericalMultiplicity = 2 ∧ S.numericalEmbeddingDim = 2 ∧ S.numericalConductor = 2 ∧
      S.numericalLeftCard = 1 ∧ sSup (S.aperySet S.numericalMultiplicity) = 3 ∧
      S.numericalEmbeddingDim *
          ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w =
        (S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
          sSup (S.aperySet S.numericalMultiplicity) ∧
      2 * S.numericalConductor =
        2 * S.numericalEmbeddingDim * S.numericalLeftCard +
          (S.numericalEmbeddingDim - 2) * (S.numericalMultiplicity - 1) := by
  intro S hS₀
  have hS : S.IsNumericalSemigroup := hS₀
  have hm : S.numericalMultiplicity = 2 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hm_mem : S.numericalMultiplicity = 0 ∨ 2 ≤ S.numericalMultiplicity :=
      (mem_closure_two_three_iff S.numericalMultiplicity).mp (numericalMultiplicity_mem hS)
    have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
    rcases hm_mem with h0 | h2
    · omega
    · exact h2
  have he : S.numericalEmbeddingDim = 2 :=
    numericalEmbeddingDim_closure_coprime_pair (by decide) (by decide) (by decide)
  have hF : S.numericalFrobenius = (1 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_closure_two_three_iff]
    exact ⟨by omega, fun k hk ↦ (mem_closure_two_three_iff k).mpr (Or.inr (by omega))⟩
  have hc : S.numericalConductor = 2 := by
    have h1 := numericalFrobenius_add_one S; omega
  have hg : S.numericalGenus = 1 := by
    rw [numericalGenus_def, numericalGaps_closure_two_three, Set.ncard_singleton]
  have hn : S.numericalLeftCard = 1 := by
    have hp : S.numericalConductor = S.numericalGenus + S.numericalLeftCard :=
      hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
    omega
  have hw_max : sSup (S.aperySet S.numericalMultiplicity) = 3 := by
    have hsel : S.numericalFrobenius =
        ((sSup (S.aperySet S.numericalMultiplicity) : ℕ) : ℤ) - S.numericalMultiplicity :=
      selmer_frobenius_eq_sSup_sub hS (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)
    omega
  have hsum :
      ∑ w ∈ (hS₀.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w = 3 := by
    have hsel := selmer_two_mul_genus_add hS₀ (numericalMultiplicity_mem hS)
      (numericalMultiplicity_pos hS)
    have h2 :
        2 * ∑ w ∈ (hS₀.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w = 2 * 3 := by
      rw [← hsel, hm, hg]
    exact Nat.mul_left_cancel Nat.zero_lt_two h2
  refine ⟨hm, he, hc, hn, hw_max, ?_, ?_⟩
  · rw [hsum, hw_max, he, hm]
  · rw [hc, he, hn, hm]

/-- **Strictness witness on `⟨3, 4, 5⟩`**: `⟨3, 4, 5⟩` has `m = 3`, `e = 3`, `c = 3`, `g = 2`,
`n = 1`, `Ap(⟨3, 4, 5⟩, 3) = {0, 4, 5}`, and `w* = 5`, giving strict inequality in Zhai's Apéry-sum
bound (`27 < 30`) and Zhai's conductor bound (`6 < 8`) while attaining equality in Wilf's
inequality (`3 * 2 = 6 = 2 * 3`). -/
theorem zhai_strict_closure_three_four_five :
    let S := closure ({3, 4, 5} : Set ℕ)
    let hS := isNumericalSemigroup_closure_three_four_five
    S.numericalMultiplicity = 3 ∧ S.numericalEmbeddingDim = 3 ∧ S.numericalConductor = 3 ∧
      S.numericalLeftCard = 1 ∧ sSup (S.aperySet S.numericalMultiplicity) = 5 ∧
      S.numericalEmbeddingDim *
          ∑ w ∈ (hS.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w <
        (S.numericalEmbeddingDim - 1) * S.numericalMultiplicity *
          sSup (S.aperySet S.numericalMultiplicity) ∧
      2 * S.numericalConductor <
        2 * S.numericalEmbeddingDim * S.numericalLeftCard +
          (S.numericalEmbeddingDim - 2) * (S.numericalMultiplicity - 1) := by
  intro S hS₀
  have hS : S.IsNumericalSemigroup := hS₀
  have htight := wilf_tightness_closure_three_four_five
  dsimp only at htight
  obtain ⟨_, he0, _, hn0, _, _⟩ := htight
  have he : S.numericalEmbeddingDim = 3 := he0
  have hn : S.numericalLeftCard = 1 := hn0
  have hm : S.numericalMultiplicity = 3 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hm_mem : S.numericalMultiplicity = 0 ∨ 3 ≤ S.numericalMultiplicity :=
      (mem_closure_three_four_five_iff S.numericalMultiplicity).mp (numericalMultiplicity_mem hS)
    have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
    rcases hm_mem with h0 | h3
    · omega
    · exact h3
  have hc : S.numericalConductor = 3 := numericalConductor_closure_three_four_five
  have hg : S.numericalGenus = 2 := numericalGenus_closure_three_four_five
  have hF : S.numericalFrobenius = 2 := by
    have h1 := numericalFrobenius_add_one S; omega
  have hw_max : sSup (S.aperySet S.numericalMultiplicity) = 5 := by
    have hsel : S.numericalFrobenius =
        ((sSup (S.aperySet S.numericalMultiplicity) : ℕ) : ℤ) - S.numericalMultiplicity :=
      selmer_frobenius_eq_sSup_sub hS (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)
    omega
  have hsum :
      ∑ w ∈ (hS₀.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w = 9 := by
    have hsel := selmer_two_mul_genus_add hS₀ (numericalMultiplicity_mem hS)
      (numericalMultiplicity_pos hS)
    have h2 :
        2 * ∑ w ∈ (hS₀.finite_aperySet (n := S.numericalMultiplicity)).toFinset, w = 2 * 9 := by
      rw [← hsel, hm, hg]
    exact Nat.mul_left_cancel Nat.zero_lt_two h2
  refine ⟨hm, he, hc, hn, hw_max, ?_, ?_⟩
  · rw [hsum, hw_max, he, hm]; decide
  · rw [hc, he, hn, hm]; decide

end BenchmarkWitnesses

end AddSubmonoid
