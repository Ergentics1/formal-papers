module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Selmer's Formulas, Pseudo-Frobenius Numbers, Type, and Wilf's Conjecture

This module develops Selmer's Apéry-set formulas for the Frobenius number and genus of a numerical
semigroup, embedding dimension, factorization length sets and homogeneity, affine closure maps,
the semigroup partial order `SemigroupLE`, the pseudo-Frobenius set `PF(S)` and semigroup type
`t(S)`, the Rosales–García-Sánchez characterization of `PF(S)` via maximal Apéry elements, the
sporadic element count `n(S)` and Fröberg–Gottlieb–Häggkvist bound `F(S) ≤ (t(S) + 1) n(S) - 1`,
and Wilf's inequality and open conjecture `AddSubmonoid.WilfConjecture`.

## Main declarations

- `AddSubmonoid.numericalFrobenius_eq_max'_aperySet_sub`,
  `AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub`,
  `AddSubmonoid.numericalGenus_eq_sum_aperySet_div`,
  `AddSubmonoid.two_mul_mul_numericalGenus_add`,
  `AddSubmonoid.numericalGenus_cast_rat_eq`: Selmer's Frobenius and genus formulas via Apéry sets.
- `AddSubmonoid.embeddingDimension`, `AddSubmonoid.lengthSet`, `AddSubmonoid.minimalLength`,
  `AddSubmonoid.IsHomogeneousNumerical`: embedding dimension `e(S)`, minimal-generator
  factorization length sets, minimal length `m_S(s)`, and homogeneity of a numerical semigroup.
- `AddSubmonoid.IsClosedUnderAffineMap`, `AddSubmonoid.IsClosedUnderAffine`: invariance of nonzero
  elements under nontrivial affine maps `x ↦ α x + β` (`0 < α`, `(α, β) ≠ (1, 0)`).
- `AddSubmonoid.SemigroupLE`, `AddSubmonoid.semigroupMaximals`,
  `AddSubmonoid.pseudoFrobeniusSet`, `AddSubmonoid.numericalType`,
  `AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet`: semigroup order `≤_S`,
  pseudo-Frobenius numbers `PF(S)`, semigroup type `t(S)`, and Rosales–García-Sánchez's
  maximals-of-Apéry characterization.
- `AddSubmonoid.sporadicSet`, `AddSubmonoid.sporadicCount`,
  `AddSubmonoid.numericalGenus_le_numericalType_mul_sporadicCount`,
  `AddSubmonoid.numericalFrobenius_le_mul_sporadicCount`: sporadic elements below the conductor and
  the Fröberg–Gottlieb–Häggkvist bound `F(S) ≤ (t(S) + 1) n(S) - 1`.
- `AddSubmonoid.IsWilfNumerical`, `AddSubmonoid.WilfConjecture`,
  `AddSubmonoid.IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension`,
  `AddSubmonoid.isWilfNumerical_of_isSymmetricNumerical`: Wilf's inequality, sufficient
  type-embedding-dimension and symmetry criteria, Wilf's open conjecture, and concrete witnesses.
-/

@[expose] public section

namespace AddSubmonoid

section SelmerFormulas

private lemma sSup_aperySet_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd_pos : 0 < d) : sSup (S.aperySet d) ∈ S.aperySet d :=
  Nat.sSup_mem ⟨0, zero_mem_aperySet hd_pos.ne'⟩ (hS.finite_aperySet (n := d)).bddAbove

private lemma sSup_aperySet_eq_max' {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd_pos : 0 < d) :
    sSup (S.aperySet d) =
      (hS.finite_aperySet (n := d)).toFinset.max' ⟨0, by simp [zero_mem_aperySet hd_pos.ne']⟩ := by
  have hne_fin : (hS.finite_aperySet (n := d)).toFinset.Nonempty :=
    ⟨0, by simp [zero_mem_aperySet hd_pos.ne']⟩
  apply le_antisymm
  · exact csSup_le ⟨0, zero_mem_aperySet hd_pos.ne'⟩ fun x hx ↦
      Finset.le_max' _ _ ((hS.finite_aperySet (n := d)).mem_toFinset.mpr hx)
  · exact le_csSup (hS.finite_aperySet (n := d)).bddAbove
      ((hS.finite_aperySet (n := d)).mem_toFinset.mp (Finset.max'_mem _ hne_fin))

/-- **Selmer's Frobenius formula**: for any numerical semigroup `S` (including `⊤`) and positive
element `d ∈ S`, `S.numericalFrobenius = sSup (S.aperySet d) - d` in `ℤ`. -/
theorem numericalFrobenius_eq_sSup_aperySet_sub {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius = ((sSup (S.aperySet d) : ℕ) : ℤ) - d := by
  by_cases htop : S = ⊤
  · subst htop
    have hsSup : sSup ((⊤ : AddSubmonoid ℕ).aperySet d) = d - 1 := by
      rw [aperySet_top]
      apply le_antisymm
      · refine csSup_le ⟨0, by simp [hd_pos]⟩ fun x hx ↦ ?_
        rw [Set.mem_Iio] at hx
        omega
      · exact le_csSup (Set.finite_lt_nat d).bddAbove (by simp only [Set.mem_Iio]; omega)
    rw [numericalFrobenius_top, hsSup]
    omega
  · have hm_mem : S.numericalFrobenius.toNat + d ∈ S.aperySet d := by
      rw [mem_aperySet_iff_sub]
      refine ⟨mem_of_numericalFrobenius_lt hS (by omega), fun _ ↦ ?_⟩
      simpa using numericalFrobenius_toNat_notMem hS htop
    have hm_le : S.numericalFrobenius.toNat + d ≤ sSup (S.aperySet d) :=
      le_csSup (hS.finite_aperySet (n := d)).bddAbove hm_mem
    have hsup_mem : sSup (S.aperySet d) ∈ S.aperySet d := sSup_aperySet_mem hS hd_pos
    have hsub_not : sSup (S.aperySet d) - d ∉ S :=
      (mem_aperySet_iff_sub.mp hsup_mem).2 (by omega)
    have hsub_le : sSup (S.aperySet d) - d ≤ S.numericalFrobenius.toNat := by
      by_contra! hgt
      exact hsub_not (mem_of_numericalFrobenius_lt hS (by omega))
    have hnf_nonneg := numericalFrobenius_nonneg hS htop
    omega

/-- Finset-maximum form of **Selmer's Frobenius formula**: for any numerical semigroup `S` and
`d ∈ S` with `0 < d`, `S.numericalFrobenius = (max' Ap(S, d) : ℤ) - d`. -/
theorem numericalFrobenius_eq_max'_aperySet_sub {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius =
      (((hS.finite_aperySet (n := d)).toFinset.max'
          ⟨0, by simp [zero_mem_aperySet hd_pos.ne']⟩ : ℕ) : ℤ) - d := by
  rw [← sSup_aperySet_eq_max' hS hd_pos]
  exact numericalFrobenius_eq_sSup_aperySet_sub hS hd hd_pos

private noncomputable def aperyGapEquiv {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalGaps ≃ Σ w : (hS.finite_aperySet (n := d)).toFinset, Fin (w.1 / d) := by
  classical
  let w_of : ℕ → ℕ := fun g ↦ (hS.aperySetEquivFin hd hd_pos).symm ⟨g % d, Nat.mod_lt g hd_pos⟩
  have hw_mem : ∀ g, w_of g ∈ S.aperySet d := fun g ↦
    ((hS.aperySetEquivFin hd hd_pos).symm ⟨g % d, Nat.mod_lt g hd_pos⟩).2
  have hw_mod : ∀ g, w_of g ≡ g [MOD d] := fun g ↦ by
    obtain ⟨w, ⟨hw_ap, hw_m⟩, hw_uniq⟩ :=
      existsUnique_aperySet_mem_modEq hS hd hd_pos (g % d)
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
    have hgS : g ∈ S := by
      rw [show g = w_of g + d * k by omega, mul_comm d k]
      exact S.add_mem (aperySet_subset (hw_mem g)) (S.nsmul_mem hd k)
    exact hg hgS
  have hdiv_lt : ∀ g ∈ S.numericalGaps, g / d < w_of g / d := fun g hg ↦ by
    have hlt := hg_lt_w g hg
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp (hw_mod g).symm
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · have hdk : w_of g = g + d * k := by omega
      rw [hdk, Nat.add_mul_div_left g k hd_pos]
      omega
  refine
    { toFun := fun g ↦
        ⟨⟨w_of g.1, (hS.finite_aperySet (n := d)).mem_toFinset.mpr (hw_mem g.1)⟩,
          ⟨g.1 / d, hdiv_lt g.1 g.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1 * d + p.1.1 % d, by
        rw [mem_numericalGaps]
        intro hmem
        have hw_ap : p.1.1 ∈ S.aperySet d := (hS.finite_aperySet (n := d)).mem_toFinset.mp p.1.2
        have hleast := (mem_aperySet_iff_isLeast hd hd_pos).mp hw_ap
        have hmod : p.2.1 * d + p.1.1 % d ≡ p.1.1 [MOD d] := by
          simp [Nat.ModEq, Nat.add_mod]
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
            hS.aperySetEquivFin hd hd_pos ⟨w, hw_ap⟩ := by
          ext; simp [hmod]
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

/-- **Selmer's floor-division genus formula**: for any numerical semigroup `S` and `d ∈ S` with
`0 < d`, `S.numericalGenus = ∑ w ∈ Ap(S, d), w / d`. -/
theorem numericalGenus_eq_sum_aperySet_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalGenus = ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w / d := by
  rw [numericalGenus_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (aperyGapEquiv hS hd hd_pos), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (hS.finite_aperySet (n := d)).toFinset fun w ↦ w / d

/-- Natural-number form of **Selmer's genus formula**: for any numerical semigroup `S` and `d ∈ S`
with `0 < d`, `2 * d * g(S) + d * (d - 1) = 2 * ∑ w ∈ Ap(S, d), w`. -/
theorem two_mul_mul_numericalGenus_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    2 * d * S.numericalGenus + d * (d - 1) =
      2 * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w := by
  have hdiv : ∀ w ∈ (hS.finite_aperySet (n := d)).toFinset, d * (w / d) + w % d = w :=
    fun w _ ↦ Nat.div_add_mod w d
  have hsum_w :
      d * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w / d +
        ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w % d =
        ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hdiv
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
  rw [numericalGenus_eq_sum_aperySet_div hS hd hd_pos]
  linarith

/-- Rational **Selmer's genus formula**: for any numerical semigroup `S` and `d ∈ S` with
`0 < d`, `g(S) = (∑ w ∈ Ap(S, d), w) / d - (d - 1) / 2` in `ℚ`. -/
theorem numericalGenus_cast_rat_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    (S.numericalGenus : ℚ) =
      (∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, (w : ℚ)) / (d : ℚ) - ((d : ℚ) - 1) / 2 := by
  have hmul :
      ((2 * d * S.numericalGenus + d * (d - 1) : ℕ) : ℚ) =
        ((2 * ∑ w ∈ (hS.finite_aperySet (n := d)).toFinset, w : ℕ) : ℚ) := by
    rw [two_mul_mul_numericalGenus_add hS hd hd_pos]
  have hd_le : 1 ≤ d := hd_pos
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  push_cast [hd_le] at hmul
  field_simp
  linarith

end SelmerFormulas

section EmbeddingAndHomogeneous

variable (S : AddSubmonoid ℕ)

/-- The *embedding dimension* `e(S)` of `S : AddSubmonoid ℕ`, defined as the cardinality of its
minimal generating set `S.minimalGenerators`. -/
noncomputable def embeddingDimension : ℕ := S.minimalGenerators.ncard

/-- Definitional unfolding of `AddSubmonoid.embeddingDimension`. -/
theorem embeddingDimension_def : S.embeddingDimension = S.minimalGenerators.ncard := rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` has embedding dimension `1`. -/
@[simp, grind =]
theorem embeddingDimension_top : (⊤ : AddSubmonoid ℕ).embeddingDimension = 1 := by
  rw [embeddingDimension_def, minimalGenerators_top, Set.ncard_singleton]

variable {S}

/-- The embedding dimension never exceeds the multiplicity: `e(S) ≤ m(S)`. -/
theorem embeddingDimension_le_numericalMultiplicity (hS : S.IsNumericalSemigroup) :
    S.embeddingDimension ≤ S.numericalMultiplicity := by
  rw [embeddingDimension_def]
  exact ncard_minimalGenerators_le_numericalMultiplicity hS

/-- For a numerical semigroup `S`, `e(S) = 1` if and only if `S = ⊤`. -/
theorem embeddingDimension_eq_one_iff_eq_top (hS : S.IsNumericalSemigroup) :
    S.embeddingDimension = 1 ↔ S = ⊤ := by
  constructor
  · intro he
    rw [embeddingDimension_def] at he
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp he
    have hm1 : g = 1 := by
      have hclos : closure {g} = S := by rw [← hg, closure_minimalGenerators]
      have hgcd : Nat.setGcd {g} = 1 := by
        rw [← isNumericalSemigroup_closure_iff, hclos]
        exact hS
      have hg_dvd : g ∣ Nat.setGcd {g} :=
        Nat.dvd_setGcd_iff.mpr fun m hm ↦ by subst hm; exact dvd_rfl
      rw [hgcd] at hg_dvd
      exact Nat.dvd_one.mp hg_dvd
    subst hm1
    have h1mem : (1 : ℕ) ∈ S := by
      have : (1 : ℕ) ∈ closure ({1} : Set ℕ) := subset_closure rfl
      rwa [← hg, closure_minimalGenerators] at this
    exact top_unique fun n _ ↦ by simpa using S.nsmul_mem h1mem n
  · rintro rfl
    exact embeddingDimension_top

/-- Every proper numerical semigroup `S ≠ ⊤` has embedding dimension at least `2`. -/
theorem two_le_embeddingDimension (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    2 ≤ S.embeddingDimension := by
  have he0 : S.embeddingDimension ≠ 0 := by
    intro h0
    rw [embeddingDimension_def, Set.ncard_eq_zero S.finite_minimalGenerators] at h0
    have hbot : S = ⊥ := by
      rw [← closure_minimalGenerators S, h0, closure_empty]
    obtain ⟨n, hnS, hnpos⟩ := hS.exists_pos
    rw [hbot, mem_bot] at hnS
    omega
  have he1 : S.embeddingDimension ≠ 1 := (embeddingDimension_eq_one_iff_eq_top hS).not.mpr hne
  omega

variable (S)

/-- The set of factorization lengths `L_S(s)` of `s : ℕ` with respect to the minimal generators
`S.minimalGenerators`. -/
def lengthSet (s : ℕ) : Set ℕ :=
  {l : ℕ | ∃ u : ℕ →₀ ℕ,
    (u.support : Set ℕ) ⊆ S.minimalGenerators ∧
      u.sum (fun _ c ↦ c) = l ∧ u.sum (fun x c ↦ c * x) = s}

/-- Definitional unfolding of `AddSubmonoid.lengthSet`. -/
theorem lengthSet_def (s : ℕ) :
    S.lengthSet s =
      {l : ℕ | ∃ u : ℕ →₀ ℕ,
        (u.support : Set ℕ) ⊆ S.minimalGenerators ∧
          u.sum (fun _ c ↦ c) = l ∧ u.sum (fun x c ↦ c * x) = s} :=
  rfl

/-- Membership characterization for `AddSubmonoid.lengthSet`. -/
@[simp, grind =]
theorem mem_lengthSet_iff {S : AddSubmonoid ℕ} {s l : ℕ} :
    l ∈ S.lengthSet s ↔
      ∃ u : ℕ →₀ ℕ,
        (u.support : Set ℕ) ⊆ S.minimalGenerators ∧
          u.sum (fun _ c ↦ c) = l ∧ u.sum (fun x c ↦ c * x) = s :=
  Iff.rfl

/-- Every element `s : ℕ` of `⊤` has length set `{s}` (unique generator `1`). -/
@[simp, grind =]
theorem lengthSet_top (s : ℕ) : (⊤ : AddSubmonoid ℕ).lengthSet s = {s} := by
  ext l
  rw [mem_lengthSet_iff, Set.mem_singleton_iff, minimalGenerators_top]
  constructor
  · rintro ⟨u, hsupp, rfl, hs⟩
    rw [← hs]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x = 1 := Set.mem_singleton_iff.mp (hsupp (Finset.mem_coe.mpr hx))
    simp [hx1]
  · rintro rfl
    refine ⟨Finsupp.single 1 l, fun x hx ↦ ?_, by simp, by simp⟩
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hx))

/-- The unique factorization length of `0` is `0`. -/
@[simp, grind =]
theorem lengthSet_zero : S.lengthSet 0 = {0} := by
  ext l
  rw [mem_lengthSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hsupp, rfl, hsum⟩
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmem := (isMinimalGenerator_iff S x).mp (hsupp (Finset.mem_coe.mpr hx))
    have hxpos : 0 < x := hmem.2.1
    have hmul0 : u x * x = 0 := Finset.sum_eq_zero_iff.mp hsum x hx
    exact (mul_eq_zero.mp hmul0).resolve_right hxpos.ne'
  · rintro rfl
    exact ⟨0, by simp, by simp, by simp⟩

/-- `S.lengthSet s` is nonempty if and only if `s ∈ S`. -/
theorem lengthSet_nonempty_iff {s : ℕ} : (S.lengthSet s).Nonempty ↔ s ∈ S := by
  constructor
  · rintro ⟨l, u, hsupp, -, rfl⟩
    rw [Finsupp.sum]
    refine S.sum_mem fun x hx ↦ ?_
    simpa [smul_eq_mul] using S.nsmul_mem ((isMinimalGenerator_iff S x).mp (hsupp hx)).1 (u x)
  · intro hs
    rw [← closure_minimalGenerators S] at hs
    induction hs using closure_induction with
    | mem x hx =>
      refine ⟨1, Finsupp.single x 1, fun y hy ↦ ?_, by simp, by simp⟩
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hy))]
      exact hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨lx, ux, hxsupp, hxl, hxs⟩ := ihx
      obtain ⟨ly, uy, hysupp, hyl, hys⟩ := ihy
      refine ⟨lx + ly, ux + uy, ?_, ?_, ?_⟩
      · exact fun z hz ↦ (Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hz))).elim
          (fun hz' ↦ hxsupp hz') (fun hz' ↦ hysupp hz')
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hxl, hyl]
      · rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), hxs, hys]

variable {S}

/-- Indexed-tuple characterization of `S.lengthSet s` relative to any injective enumeration
`a : ι → ℕ` of `S.minimalGenerators` over a finite index type `ι`. -/
theorem mem_lengthSet_iff_of_range_eq {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (ha_inj : Function.Injective a) (ha_range : Set.range a = S.minimalGenerators)
    (s l : ℕ) :
    l ∈ S.lengthSet s ↔ ∃ u : ι → ℕ, ∑ i, u i = l ∧ ∑ i, u i * a i = s := by
  classical
  constructor
  · rintro ⟨u, hsupp, rfl, rfl⟩
    have hsub : u.support ⊆ Finset.univ.image a := fun x hx ↦ by
      obtain ⟨i, hi⟩ := ha_range ▸ hsupp (Finset.mem_coe.mpr hx)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    refine ⟨fun i ↦ u (a i), ?_, ?_⟩
    · rw [Finsupp.sum, Finset.sum_subset hsub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
        Finset.sum_image (fun i _ j _ hij ↦ ha_inj hij)]
    · rw [Finsupp.sum, Finset.sum_subset hsub (fun x _ hx ↦ by
        simp [Finsupp.notMem_support_iff.mp hx]),
        Finset.sum_image (fun i _ j _ hij ↦ ha_inj hij)]
  · rintro ⟨u, rfl, rfl⟩
    let v : ℕ →₀ ℕ := ∑ i : ι, Finsupp.single (a i) (u i)
    refine ⟨v, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finset.mem_coe.mp hx))
      have hxi : x = a i := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
      exact ha_range ▸ ⟨i, hxi.symm⟩
    · simp only [v]
      rw [← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finsupp.sum_single_index]
    · simp only [v]
      rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finsupp.sum_single_index]

variable (S)

/-- Minimal factorization length `m_S(s) = inf L_S(s)` (returning `0` when `s ∉ S`). -/
noncomputable def minimalLength (s : ℕ) : ℕ := sInf (S.lengthSet s)

/-- Definitional unfolding of `AddSubmonoid.minimalLength`. -/
theorem minimalLength_def (s : ℕ) : S.minimalLength s = sInf (S.lengthSet s) := rfl

/-- The minimal length of `0` is `0`. -/
@[simp, grind =]
theorem minimalLength_zero : S.minimalLength 0 = 0 := by
  rw [minimalLength_def, lengthSet_zero, csInf_singleton]

variable {S}

/-- Whenever `s ∈ S`, its minimal length `S.minimalLength s` belongs to `S.lengthSet s`. -/
theorem minimalLength_mem_lengthSet {s : ℕ} (hs : s ∈ S) :
    S.minimalLength s ∈ S.lengthSet s :=
  Nat.sInf_mem (S.lengthSet_nonempty_iff.mpr hs)

/-- For any factorization length `l ∈ S.lengthSet s`, `S.minimalLength s ≤ l`. -/
theorem minimalLength_le_of_mem_lengthSet {s l : ℕ} (hl : l ∈ S.lengthSet s) :
    S.minimalLength s ≤ l :=
  Nat.sInf_le hl

variable (S)

/-- A numerical semigroup `S` is *homogeneous* (in the sense of Jafari–Zarzuela Armengou) if
every Apéry-set element `ω ∈ Ap(S, m(S))` has a unique factorization length. -/
def IsHomogeneousNumerical : Prop :=
  S.IsNumericalSemigroup ∧ ∀ ω ∈ S.aperySet S.numericalMultiplicity, ∃! l : ℕ, l ∈ S.lengthSet ω

/-- Unfolding characterization of `AddSubmonoid.IsHomogeneousNumerical`. -/
@[grind =]
theorem isHomogeneousNumerical_iff :
    S.IsHomogeneousNumerical ↔
      S.IsNumericalSemigroup ∧
        ∀ ω ∈ S.aperySet S.numericalMultiplicity, ∃! l : ℕ, l ∈ S.lengthSet ω :=
  Iff.rfl

/-- Subsingleton characterization of `AddSubmonoid.IsHomogeneousNumerical`. -/
theorem isHomogeneousNumerical_iff_subsingleton :
    S.IsHomogeneousNumerical ↔
      S.IsNumericalSemigroup ∧
        ∀ ω ∈ S.aperySet S.numericalMultiplicity, (S.lengthSet ω).Subsingleton := by
  rw [isHomogeneousNumerical_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ω hω ↦ ?_
  constructor
  · rintro ⟨l, -, huniq⟩ a ha b hb
    exact (huniq a ha).trans (huniq b hb).symm
  · intro hsub
    obtain ⟨l, hl⟩ := S.lengthSet_nonempty_iff.mpr (aperySet_subset hω)
    exact ⟨l, hl, fun k hk ↦ hsub hk hl⟩

variable {S}

/-- In a homogeneous numerical semigroup, any two lengths of `ω ∈ Ap(S, m(S))` coincide. -/
theorem IsHomogeneousNumerical.unique_length (h : S.IsHomogeneousNumerical) {ω l₁ l₂ : ℕ}
    (hω : ω ∈ S.aperySet S.numericalMultiplicity) (hl₁ : l₁ ∈ S.lengthSet ω)
    (hl₂ : l₂ ∈ S.lengthSet ω) : l₁ = l₂ :=
  ((isHomogeneousNumerical_iff_subsingleton S).mp h).2 ω hω hl₁ hl₂

/-- In a homogeneous numerical semigroup, any length of `ω ∈ Ap(S, m(S))` equals
`S.minimalLength ω`. -/
theorem IsHomogeneousNumerical.eq_minimalLength (h : S.IsHomogeneousNumerical) {ω l : ℕ}
    (hω : ω ∈ S.aperySet S.numericalMultiplicity) (hl : l ∈ S.lengthSet ω) :
    l = S.minimalLength ω :=
  h.unique_length hω hl (minimalLength_mem_lengthSet (aperySet_subset hω))

/-- In a homogeneous numerical semigroup, `S.lengthSet ω = {S.minimalLength ω}` for all
`ω ∈ Ap(S, m(S))`. -/
theorem IsHomogeneousNumerical.lengthSet_eq_singleton (h : S.IsHomogeneousNumerical) {ω : ℕ}
    (hω : ω ∈ S.aperySet S.numericalMultiplicity) :
    S.lengthSet ω = {S.minimalLength ω} := by
  ext l
  rw [Set.mem_singleton_iff]
  exact ⟨h.eq_minimalLength hω, fun hl ↦ hl ▸ minimalLength_mem_lengthSet (aperySet_subset hω)⟩

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is homogeneous. -/
theorem isHomogeneousNumerical_top : (⊤ : AddSubmonoid ℕ).IsHomogeneousNumerical := by
  rw [isHomogeneousNumerical_iff]
  refine ⟨isNumericalSemigroup_top, fun ω _ ↦ ?_⟩
  simp

end EmbeddingAndHomogeneous

section AffineClosure

variable (S : AddSubmonoid ℕ)

/-- An additive submonoid `S ≤ ℕ` is *closed (invariant) under the nontrivial affine map*
`x ↦ α * x + β` (`0 < α`, `(α, β) ≠ (1, 0)`, `β : ℤ`) if for every nonzero `x : ℕ`, `x ∈ S` if
and only if `α * x + β` is represented by an element of `S` (combining forward closure
`S \ {0} → S` with backward invariance on `ℕ \ {0}`). -/
def IsClosedUnderAffineMap (α : ℕ) (β : ℤ) : Prop :=
  0 < α ∧ (α ≠ 1 ∨ β ≠ 0) ∧
    ∀ x : ℕ, x ≠ 0 → (x ∈ S ↔ ∃ t ∈ S, (t : ℤ) = (α : ℤ) * (x : ℤ) + β)

/-- Characterization of `AddSubmonoid.IsClosedUnderAffineMap`. -/
@[simp, grind =]
theorem isClosedUnderAffineMap_iff {S : AddSubmonoid ℕ} {α : ℕ} {β : ℤ} :
    S.IsClosedUnderAffineMap α β ↔
      0 < α ∧ (α ≠ 1 ∨ β ≠ 0) ∧
        ∀ x : ℕ, x ≠ 0 → (x ∈ S ↔ ∃ t ∈ S, (t : ℤ) = (α : ℤ) * (x : ℤ) + β) :=
  Iff.rfl

/-- No additive submonoid `S ≤ ℕ` is closed under the trivial identity affine map `x ↦ x`. -/
theorem not_isClosedUnderAffineMap_one_zero : ¬ S.IsClosedUnderAffineMap 1 0 := by
  rintro ⟨-, hne, -⟩
  simp at hne

/-- Forward-closure projection for `AddSubmonoid.IsClosedUnderAffineMap`: every nonzero `s ∈ S`
maps to an element of `S`. -/
theorem IsClosedUnderAffineMap.mem_image {S : AddSubmonoid ℕ} {α : ℕ} {β : ℤ}
    (h : S.IsClosedUnderAffineMap α β) {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∃ t ∈ S, (t : ℤ) = (α : ℤ) * (s : ℤ) + β :=
  (h.2.2 s hs0).mp hs

/-- Backward-invariance projection for `AddSubmonoid.IsClosedUnderAffineMap`: any nonzero `x : ℕ`
whose affine image lies in `S` belongs to `S`. -/
theorem IsClosedUnderAffineMap.mem_of_image {S : AddSubmonoid ℕ} {α : ℕ} {β : ℤ}
    (h : S.IsClosedUnderAffineMap α β) {x t : ℕ} (hx0 : x ≠ 0) (ht : t ∈ S)
    (heq : (t : ℤ) = (α : ℤ) * (x : ℤ) + β) : x ∈ S :=
  (h.2.2 x hx0).mpr ⟨t, ht, heq⟩

/-- An additive submonoid `S ≤ ℕ` is *closed under a nontrivial affine map* if there exist
`α : ℕ` and `β : ℤ` witnessing `S.IsClosedUnderAffineMap α β`. -/
def IsClosedUnderAffine (S : AddSubmonoid ℕ) : Prop :=
  ∃ (α : ℕ) (β : ℤ), S.IsClosedUnderAffineMap α β

/-- Characterization of `AddSubmonoid.IsClosedUnderAffine`. -/
@[grind =]
theorem isClosedUnderAffine_iff (S : AddSubmonoid ℕ) :
    S.IsClosedUnderAffine ↔ ∃ (α : ℕ) (β : ℤ), S.IsClosedUnderAffineMap α β :=
  Iff.rfl

/-- Constructor for `AddSubmonoid.IsClosedUnderAffine`. -/
theorem IsClosedUnderAffineMap.isClosedUnderAffine {S : AddSubmonoid ℕ} {α : ℕ} {β : ℤ}
    (h : S.IsClosedUnderAffineMap α β) : S.IsClosedUnderAffine :=
  ⟨α, β, h⟩

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is closed under `x ↦ x + 1`. -/
theorem isClosedUnderAffineMap_top : (⊤ : AddSubmonoid ℕ).IsClosedUnderAffineMap 1 1 :=
  ⟨one_pos, Or.inr one_ne_zero, fun x _ ↦ ⟨fun _ ↦ ⟨x + 1, trivial, by omega⟩, fun _ ↦ trivial⟩⟩

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is closed under a nontrivial affine map. -/
theorem isClosedUnderAffine_top : (⊤ : AddSubmonoid ℕ).IsClosedUnderAffine :=
  isClosedUnderAffineMap_top.isClosedUnderAffine

end AffineClosure

section SemigroupOrderAndPseudoFrobenius

variable (S : AddSubmonoid ℕ)

/-- The semigroup partial order `y ≤_S x` on `ℤ`, defined by `∃ s ∈ S, (s : ℤ) = x - y`. -/
def SemigroupLE (y x : ℤ) : Prop := ∃ s ∈ S, (s : ℤ) = x - y

/-- Characterization of `AddSubmonoid.SemigroupLE`. -/
@[simp, grind =]
theorem semigroupLE_iff {S : AddSubmonoid ℕ} {y x : ℤ} :
    S.SemigroupLE y x ↔ ∃ s ∈ S, (s : ℤ) = x - y :=
  Iff.rfl

/-- Reflexivity of `S.SemigroupLE`. -/
theorem SemigroupLE.refl (x : ℤ) : S.SemigroupLE x x :=
  ⟨0, S.zero_mem, by simp⟩

variable {S}

/-- Transitivity of `S.SemigroupLE`. -/
theorem SemigroupLE.trans {x y z : ℤ} (hxy : S.SemigroupLE x y) (hyz : S.SemigroupLE y z) :
    S.SemigroupLE x z := by
  obtain ⟨s₁, hs₁, h1⟩ := hxy
  obtain ⟨s₂, hs₂, h2⟩ := hyz
  exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, by omega⟩

/-- Antisymmetry of `S.SemigroupLE`. -/
theorem SemigroupLE.antisymm {x y : ℤ} (hxy : S.SemigroupLE x y) (hyx : S.SemigroupLE y x) :
    x = y := by
  obtain ⟨s₁, -, h1⟩ := hxy
  obtain ⟨s₂, -, h2⟩ := hyx
  omega

/-- On `⊤ : AddSubmonoid ℕ`, `SemigroupLE` coincides with standard order `≤` on `ℤ`. -/
@[grind =]
theorem semigroupLE_top_iff {y x : ℤ} : (⊤ : AddSubmonoid ℕ).SemigroupLE y x ↔ y ≤ x := by
  rw [semigroupLE_iff]
  refine ⟨fun ⟨s, _, hs⟩ ↦ by omega, fun hle ↦ ⟨(x - y).toNat, trivial, by omega⟩⟩

variable (S)

/-- The set of `≤_S`-maximal elements of a subset `A ⊆ ℕ`. -/
def semigroupMaximals (A : Set ℕ) : Set ℕ :=
  {x ∈ A | ∀ y ∈ A, S.SemigroupLE (x : ℤ) (y : ℤ) → y = x}

/-- Definitional unfolding of `AddSubmonoid.semigroupMaximals`. -/
theorem semigroupMaximals_def (A : Set ℕ) :
    S.semigroupMaximals A = {x ∈ A | ∀ y ∈ A, S.SemigroupLE (x : ℤ) (y : ℤ) → y = x} :=
  rfl

/-- Membership characterization for `AddSubmonoid.semigroupMaximals`. -/
@[simp, grind =]
theorem mem_semigroupMaximals_iff {S : AddSubmonoid ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ S.semigroupMaximals A ↔ x ∈ A ∧ ∀ y ∈ A, S.SemigroupLE (x : ℤ) (y : ℤ) → y = x :=
  Iff.rfl

/-- Subtraction characterization of `S.semigroupMaximals A`: `x` lies in `A` and `y - x ∉ S`
for every larger `y ∈ A`. -/
theorem mem_semigroupMaximals_iff_lt_notMem {S : AddSubmonoid ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ S.semigroupMaximals A ↔ x ∈ A ∧ ∀ y ∈ A, x < y → y - x ∉ S := by
  rw [mem_semigroupMaximals_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hlt hyx ↦ ?_, fun h y hy ⟨s, hs, hseq⟩ ↦ ?_⟩
  · have hle : S.SemigroupLE (x : ℤ) (y : ℤ) := ⟨y - x, hyx, by omega⟩
    have hyx_eq := h y hy hle
    omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hyx | hxy
    · omega
    · have hsub : y - x = s := by omega
      exact h y hy hxy (hsub ▸ hs)

/-- Maximal elements of `Set.Iio d` (`0 < d`) under `≤_⊤` equal `{d - 1}`. -/
@[simp]
theorem semigroupMaximals_Iio {d : ℕ} (hd : 0 < d) :
    (⊤ : AddSubmonoid ℕ).semigroupMaximals (Set.Iio d) = {d - 1} := by
  ext x
  simp only [mem_semigroupMaximals_iff, Set.mem_Iio, semigroupLE_top_iff, Nat.cast_le,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, fun rfl ↦ ⟨by omega, fun y hy hxy ↦ by omega⟩⟩
  by_contra hne
  have hy := hmax (d - 1) (by omega) (by omega)
  omega

/-- The set `PF(S)` of *pseudo-Frobenius numbers* of `S`: integers `x ∉ S` such that `x + s ∈ S`
for every nonzero `s ∈ S` (giving `{-1}` for `⊤`). -/
def pseudoFrobeniusSet : Set ℤ :=
  {x : ℤ | (∀ s ∈ S, (s : ℤ) ≠ x) ∧ ∀ s ∈ S, s ≠ 0 → ∃ t ∈ S, (t : ℤ) = x + (s : ℤ)}

/-- Definitional unfolding of `AddSubmonoid.pseudoFrobeniusSet`. -/
theorem pseudoFrobeniusSet_def :
    S.pseudoFrobeniusSet =
      {x : ℤ | (∀ s ∈ S, (s : ℤ) ≠ x) ∧ ∀ s ∈ S, s ≠ 0 → ∃ t ∈ S, (t : ℤ) = x + (s : ℤ)} :=
  rfl

/-- Membership characterization for `AddSubmonoid.pseudoFrobeniusSet`. -/
@[simp, grind =]
theorem mem_pseudoFrobeniusSet_iff {S : AddSubmonoid ℕ} {x : ℤ} :
    x ∈ S.pseudoFrobeniusSet ↔
      (∀ s ∈ S, (s : ℤ) ≠ x) ∧ ∀ s ∈ S, s ≠ 0 → ∃ t ∈ S, (t : ℤ) = x + (s : ℤ) :=
  Iff.rfl

/-- For `⊤ : AddSubmonoid ℕ`, the pseudo-Frobenius set is `{-1}`. -/
@[simp, grind =]
theorem pseudoFrobeniusSet_top : (⊤ : AddSubmonoid ℕ).pseudoFrobeniusSet = {-1} := by
  ext x
  rw [mem_pseudoFrobeniusSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hnot, hadd⟩ ↦ ?_, fun rfl ↦ ⟨fun s _ ↦ by omega, fun s _ hs0 ↦ ?_⟩⟩
  · have hxneg : x < 0 := by
      by_contra hge
      exact hnot x.toNat trivial (Int.toNat_of_nonneg (by omega))
    obtain ⟨t, -, ht⟩ := hadd 1 trivial one_ne_zero
    omega
  · exact ⟨s - 1, trivial, by omega⟩

variable {S}

/-- Every pseudo-Frobenius number of a proper numerical semigroup `S ≠ ⊤` is strictly positive. -/
theorem pos_of_mem_pseudoFrobeniusSet (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {x : ℤ}
    (hx : x ∈ S.pseudoFrobeniusSet) : 0 < x := by
  by_contra! hxle
  set m := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hm_eq1 : m = 1 := by omega
    have h1 : (1 : ℕ) ∈ S := hm_eq1 ▸ hm_mem
    exact hne (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1 n)
  rcases lt_trichotomy x (-(m : ℤ)) with hxlt | rfl | hxgt
  · obtain ⟨t, -, ht⟩ := hx.2 m hm_mem hm_pos.ne'
    omega
  · obtain ⟨w, ⟨hw_ap, hw_mod⟩, -⟩ := existsUnique_aperySet_mem_modEq hS hm_mem hm_pos 1
    have hw_mod1 : w % m = 1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m)] at hw_mod
      exact hw_mod
    have hw_pos : 0 < w := by
      by_contra hw0
      have h0 : w = 0 := by omega
      simp [h0] at hw_mod1
    have hm_le_w : m ≤ w := numericalMultiplicity_le (aperySet_subset hw_ap) hw_pos
    have hsub_not : w - m ∉ S := (mem_aperySet_iff_sub.mp hw_ap).2 hm_le_w
    obtain ⟨t, htS, ht⟩ := hx.2 w (aperySet_subset hw_ap) hw_pos.ne'
    have htw : t = w - m := by omega
    exact hsub_not (htw ▸ htS)
  · rcases eq_or_lt_of_le hxle with rfl | hxneg
    · exact hx.1 0 S.zero_mem rfl
    · obtain ⟨t, htS, ht⟩ := hx.2 m hm_mem hm_pos.ne'
      have htpos : 0 < t := by omega
      have htle : m ≤ t := numericalMultiplicity_le htS htpos
      omega

/-- Every pseudo-Frobenius number of a numerical semigroup `S` is at most `S.numericalFrobenius`.
-/
theorem le_numericalFrobenius_of_mem_pseudoFrobeniusSet (hS : S.IsNumericalSemigroup) {x : ℤ}
    (hx : x ∈ S.pseudoFrobeniusSet) : x ≤ S.numericalFrobenius := by
  by_contra! hgt
  by_cases htop : S = ⊤
  · subst htop
    rw [pseudoFrobeniusSet_top, Set.mem_singleton_iff] at hx
    rw [hx, numericalFrobenius_top] at hgt
    exact lt_irrefl _ hgt
  · have hxpos := pos_of_mem_pseudoFrobeniusSet hS htop hx
    exact hx.1 x.toNat (mem_of_numericalFrobenius_lt hS (by omega)) (Int.toNat_of_nonneg hxpos.le)

/-- For any numerical semigroup `S`, `S.pseudoFrobeniusSet` is finite. -/
theorem finite_pseudoFrobeniusSet (hS : S.IsNumericalSemigroup) :
    S.pseudoFrobeniusSet.Finite := by
  by_cases htop : S = ⊤
  · subst htop
    rw [pseudoFrobeniusSet_top]
    exact Set.finite_singleton _
  · refine (Set.finite_Icc (1 : ℤ) S.numericalFrobenius).subset fun x hx ↦ ?_
    exact ⟨pos_of_mem_pseudoFrobeniusSet hS htop hx,
      le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hx⟩

/-- For any numerical semigroup `S`, `S.numericalFrobenius` belongs to `S.pseudoFrobeniusSet`. -/
theorem numericalFrobenius_mem_pseudoFrobeniusSet (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius ∈ S.pseudoFrobeniusSet := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have hnf_nonneg := numericalFrobenius_nonneg hS htop
    refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
    · have hst : s = S.numericalFrobenius.toNat := by omega
      exact numericalFrobenius_toNat_notMem hS htop (hst ▸ hs)
    · refine ⟨S.numericalFrobenius.toNat + s, mem_of_numericalFrobenius_lt hS (by omega), ?_⟩
      omega

variable (S)

/-- The *type* `t(S)` of `S : AddSubmonoid ℕ`, defined as the cardinality of `S.pseudoFrobeniusSet`.
-/
noncomputable def numericalType : ℕ := S.pseudoFrobeniusSet.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalType`. -/
theorem numericalType_def : S.numericalType = S.pseudoFrobeniusSet.ncard := rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` has type `1`. -/
@[simp, grind =]
theorem numericalType_top : (⊤ : AddSubmonoid ℕ).numericalType = 1 := by
  rw [numericalType_def, pseudoFrobeniusSet_top, Set.ncard_singleton]

variable {S}

/-- Every numerical semigroup `S` has positive type (`0 < t(S)`). -/
theorem numericalType_pos (hS : S.IsNumericalSemigroup) : 0 < S.numericalType := by
  rw [numericalType_def]
  exact Set.ncard_pos (finite_pseudoFrobeniusSet hS) |>.mpr
    ⟨S.numericalFrobenius, numericalFrobenius_mem_pseudoFrobeniusSet hS⟩

/-- **Rosales–García-Sánchez characterization of pseudo-Frobenius numbers**: for any additive
submonoid `S ≤ ℕ` and positive element `d ∈ S`,
`PF(S) = { ω - d | ω ∈ Maximals_{≤_S} Ap(S, d) }`. -/
theorem pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet {S : AddSubmonoid ℕ}
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.pseudoFrobeniusSet =
      (fun ω : ℕ ↦ (ω : ℤ) - d) '' S.semigroupMaximals (S.aperySet d) := by
  ext x
  rw [mem_pseudoFrobeniusSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hnot, hadd⟩
    obtain ⟨ω, hωS, hω_eq⟩ := hadd d hd hd_pos.ne'
    have hω_ap : ω ∈ S.aperySet d :=
      mem_aperySet_iff.mpr ⟨hωS, fun t htS heq ↦ hnot t htS (by omega)⟩
    refine ⟨ω, mem_semigroupMaximals_iff.mpr ⟨hω_ap, fun y hy_ap ⟨s, hsS, hs_eq⟩ ↦ ?_⟩, ?_⟩
    · by_contra hne
      have hs0 : s ≠ 0 := fun h0 ↦ hne (by omega)
      obtain ⟨t, htS, ht_eq⟩ := hadd s hsS hs0
      exact (mem_aperySet_iff.mp hy_ap).2 t htS (by omega)
    · omega
  · rintro ⟨ω, ⟨hω_ap, hω_max⟩, rfl⟩
    refine ⟨fun t htS heq ↦ (mem_aperySet_iff.mp hω_ap).2 t htS (by omega), fun s hsS hs0 ↦ ?_⟩
    have hu_not : ω + s ∉ S.aperySet d := fun hu_ap ↦ by
      have hle : S.SemigroupLE (ω : ℤ) ((ω + s : ℕ) : ℤ) := ⟨s, hsS, by omega⟩
      have heq := hω_max (ω + s) hu_ap hle
      omega
    rw [mem_aperySet_iff] at hu_not
    push Not at hu_not
    obtain ⟨t, htS, ht_eq⟩ := hu_not (S.add_mem (aperySet_subset hω_ap) hsS)
    exact ⟨t, htS, by omega⟩

end SemigroupOrderAndPseudoFrobenius

section SporadicAndWilf

variable (S : AddSubmonoid ℕ)

/-- The set of *sporadic* elements of `S`, consisting of `s ∈ S` strictly below the conductor
`S.numericalConductor` (equivalently `< S.numericalFrobenius` when `S` is numerical). -/
noncomputable def sporadicSet : Set ℕ := (S : Set ℕ) ∩ Set.Iio S.numericalConductor

/-- Definitional unfolding of `AddSubmonoid.sporadicSet`. -/
theorem sporadicSet_def : S.sporadicSet = (S : Set ℕ) ∩ Set.Iio S.numericalConductor := rfl

/-- Membership characterization for `AddSubmonoid.sporadicSet`. -/
@[simp, grind =]
theorem mem_sporadicSet_iff {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ S.sporadicSet ↔ s ∈ S ∧ s < S.numericalConductor :=
  Iff.rfl

/-- For `S = ⊤`, the sporadic set is empty. -/
@[simp, grind =]
theorem sporadicSet_top : (⊤ : AddSubmonoid ℕ).sporadicSet = ∅ := by
  ext s
  simp [sporadicSet_def]

variable {S}

/-- Equivalence between `s < S.numericalConductor` and `(s : ℤ) < S.numericalFrobenius` on
elements `s ∈ S` of a numerical semigroup `S`. -/
theorem mem_sporadicSet_iff_lt_numericalFrobenius (hS : S.IsNumericalSemigroup) {s : ℕ} :
    s ∈ S.sporadicSet ↔ s ∈ S ∧ (s : ℤ) < S.numericalFrobenius := by
  rw [mem_sporadicSet_iff]
  refine and_congr_right fun hsS ↦ ?_
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have hnf_nonneg := numericalFrobenius_nonneg hS htop
    have hneq : (s : ℤ) ≠ S.numericalFrobenius := fun heq ↦ by
      have hst : s = S.numericalFrobenius.toNat := by omega
      exact numericalFrobenius_toNat_notMem hS htop (hst ▸ hsS)
    have hadd := numericalFrobenius_add_one S
    omega

/-- The sporadic set `S.sporadicSet` is always finite. -/
theorem finite_sporadicSet (S : AddSubmonoid ℕ) : S.sporadicSet.Finite :=
  (Set.finite_lt_nat S.numericalConductor).subset Set.inter_subset_right

variable (S)

/-- The *sporadic count* `n(S) = |{s ∈ S | s < F(S)}|` (with `n(⊤) = 0`). -/
noncomputable def sporadicCount : ℕ := S.sporadicSet.ncard

/-- Definitional unfolding of `AddSubmonoid.sporadicCount`. -/
theorem sporadicCount_def : S.sporadicCount = S.sporadicSet.ncard := rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` has sporadic count `0`. -/
@[simp, grind =]
theorem sporadicCount_top : (⊤ : AddSubmonoid ℕ).sporadicCount = 0 := by
  rw [sporadicCount_def, sporadicSet_top, Set.ncard_empty]

variable {S}

/-- Identity `g(S) + n(S) = c(S)` (equivalently `F(S) + 1`) for any numerical semigroup `S`. -/
theorem numericalGenus_add_sporadicCount (hS : S.IsNumericalSemigroup) :
    S.numericalGenus + S.sporadicCount = S.numericalConductor := by
  rw [sporadicCount_def, sporadicSet_def]
  exact (numericalConductor_eq_numericalGenus_add_ncard hS).symm

/-- **Fröberg–Gottlieb–Häggkvist inequality (genus form)**: for every numerical semigroup `S`,
`g(S) ≤ t(S) * n(S)`. -/
theorem numericalGenus_le_numericalType_mul_sporadicCount (hS : S.IsNumericalSemigroup) :
    S.numericalGenus ≤ S.numericalType * S.sporadicCount := by
  have hwit : ∀ g : S.numericalGaps,
      ∃ p : S.pseudoFrobeniusSet × S.sporadicSet, (p.1.1 : ℤ) = (g.1 : ℤ) + (p.2.1 : ℤ) := by
    rintro ⟨g, hg⟩
    let A : Set ℕ := {s ∈ S | g + s ∉ S}
    have hA_ne : A.Nonempty := ⟨0, S.zero_mem, by simpa using (mem_numericalGaps _).mp hg⟩
    have hA_bdd : BddAbove A := by
      refine ⟨S.numericalConductor, fun s ⟨_, hnot⟩ ↦ ?_⟩
      by_contra! hgt
      exact hnot (mem_of_numericalConductor_le hS (by omega))
    let s₀ : ℕ := sSup A
    have hs₀_mem : s₀ ∈ A := Nat.sSup_mem hA_ne hA_bdd
    have hs₀_spor : s₀ ∈ S.sporadicSet := by
      rw [mem_sporadicSet_iff]
      refine ⟨hs₀_mem.1, ?_⟩
      by_contra! hge
      exact hs₀_mem.2 (mem_of_numericalConductor_le hS (by omega))
    have hpf : (g + s₀ : ℤ) ∈ S.pseudoFrobeniusSet := by
      rw [mem_pseudoFrobeniusSet_iff]
      refine ⟨fun t ht heq ↦ hs₀_mem.2 (show g + s₀ ∈ S from (by omega : g + s₀ = t) ▸ ht),
        fun t ht ht0 ↦ ?_⟩
      have hst_not : s₀ + t ∉ A := fun hmem ↦ by
        have hle := le_csSup hA_bdd hmem
        omega
      have hmem_add : g + (s₀ + t) ∈ S := by
        by_contra hnot
        exact hst_not ⟨S.add_mem hs₀_mem.1 ht, hnot⟩
      exact ⟨g + (s₀ + t), hmem_add, by omega⟩
    exact ⟨(⟨(g + s₀ : ℤ), hpf⟩, ⟨s₀, hs₀_spor⟩), rfl⟩
  choose f hf using hwit
  have hinj : Function.Injective f := by
    intro g₁ g₂ hfeq
    have h1 := hf g₁
    have h2 := hf g₂
    have hp1 : ((f g₁).1.1 : ℤ) = ((f g₂).2.1 : ℤ) + g₂.1 := by
      rw [congrArg Prod.fst hfeq]
      omega
    have hs12 : ((f g₁).2.1 : ℕ) = (f g₂).2.1 := congrArg (fun p ↦ p.2.1) hfeq
    ext
    omega
  have hfin_pf : Finite S.pseudoFrobeniusSet := (finite_pseudoFrobeniusSet hS).to_subtype
  have hfin_sp : Finite S.sporadicSet := (finite_sporadicSet S).to_subtype
  calc S.numericalGenus = S.numericalGaps.ncard := numericalGenus_def S
    _ = Nat.card S.numericalGaps := (Nat.card_coe_set_eq S.numericalGaps).symm
    _ ≤ Nat.card (S.pseudoFrobeniusSet × S.sporadicSet) := Nat.card_le_card_of_injective f hinj
    _ = Nat.card S.pseudoFrobeniusSet * Nat.card S.sporadicSet := Nat.card_prod _ _
    _ = S.numericalType * S.sporadicCount := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, numericalType_def, sporadicCount_def]

/-- **Fröberg–Gottlieb–Häggkvist Frobenius bound (`[FGH87, Theorem 20]`)**: for every numerical
semigroup `S`, `F(S) ≤ (t(S) + 1) * n(S) - 1` (valid including `S = ⊤`). -/
theorem numericalFrobenius_le_mul_sporadicCount (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius ≤ ((S.numericalType : ℤ) + 1) * (S.sporadicCount : ℤ) - 1 := by
  have hpart := numericalGenus_add_sporadicCount hS
  have hle := numericalGenus_le_numericalType_mul_sporadicCount hS
  have hadd := numericalFrobenius_add_one S
  have hnat : S.numericalConductor ≤ (S.numericalType + 1) * S.sporadicCount := by nlinarith
  have hint : (S.numericalConductor : ℤ) ≤ ((S.numericalType : ℤ) + 1) * (S.sporadicCount : ℤ) := by
    exact_mod_cast hnat
  linarith

variable (S)

/-- A numerical semigroup `S` satisfies **Wilf's inequality** (`S.IsWilfNumerical`) if
`F(S) ≤ e(S) * n(S) - 1` (equivalently `c(S) ≤ e(S) * n(S)`). -/
def IsWilfNumerical : Prop :=
  S.IsNumericalSemigroup ∧ S.numericalFrobenius ≤ (S.embeddingDimension : ℤ) * S.sporadicCount - 1

/-- Unfolding characterization of `AddSubmonoid.IsWilfNumerical`. -/
@[grind =]
theorem isWilfNumerical_iff :
    S.IsWilfNumerical ↔
      S.IsNumericalSemigroup ∧
        S.numericalFrobenius ≤ (S.embeddingDimension : ℤ) * S.sporadicCount - 1 :=
  Iff.rfl

/-- Conductor form of `AddSubmonoid.IsWilfNumerical`: `c(S) ≤ e(S) * n(S)`. -/
theorem isWilfNumerical_iff_conductor :
    S.IsWilfNumerical ↔
      S.IsNumericalSemigroup ∧ S.numericalConductor ≤ S.embeddingDimension * S.sporadicCount := by
  rw [isWilfNumerical_iff]
  refine and_congr_right fun _ ↦ ?_
  have hadd := numericalFrobenius_add_one S
  constructor <;> intro h
  · have : (S.numericalConductor : ℤ) ≤ (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by
      linarith
    exact_mod_cast this
  · have : (S.numericalConductor : ℤ) ≤ (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by
      exact_mod_cast h
    linarith

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is Wilf. -/
theorem isWilfNumerical_top : (⊤ : AddSubmonoid ℕ).IsWilfNumerical := by
  rw [isWilfNumerical_iff]
  exact ⟨isNumericalSemigroup_top, by simp⟩

variable {S}

/-- Sufficient criterion for Wilf's inequality via the Fröberg–Gottlieb–Häggkvist bound: any
numerical semigroup satisfying `t(S) + 1 ≤ e(S)` is Wilf. -/
theorem IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension
    (hS : S.IsNumericalSemigroup) (h : S.numericalType + 1 ≤ S.embeddingDimension) :
    S.IsWilfNumerical := by
  refine ⟨hS, le_trans (numericalFrobenius_le_mul_sporadicCount hS) ?_⟩
  have hmul : ((S.numericalType : ℤ) + 1) * (S.sporadicCount : ℤ) ≤
      (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  linarith

/-- Every symmetric numerical semigroup satisfies Wilf's inequality. -/
theorem isWilfNumerical_of_isSymmetricNumerical (h : S.IsSymmetricNumerical) :
    S.IsWilfNumerical := by
  rw [isWilfNumerical_iff_conductor]
  have h_sym := (isSymmetricNumerical_iff S).mp h
  have hS : S.IsNumericalSemigroup := h_sym.1
  have hc : S.numericalConductor = 2 * S.numericalGenus := h_sym.2
  have hpart := numericalGenus_add_sporadicCount hS
  have hn : S.sporadicCount = S.numericalGenus := by omega
  refine ⟨hS, ?_⟩
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have he := two_le_embeddingDimension hS htop
    rw [hc, hn]
    exact Nat.mul_le_mul_right _ he

/-- **Wilf's Conjecture** (open problem): every numerical semigroup `S : AddSubmonoid ℕ` satisfies
`F(S) ≤ e(S) * n(S) - 1`. -/
def WilfConjecture : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → S.IsWilfNumerical

/-- Definitional unfolding of `AddSubmonoid.WilfConjecture`. -/
theorem wilfConjecture_def :
    WilfConjecture = ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → S.IsWilfNumerical :=
  rfl

/-- Characterization of `AddSubmonoid.WilfConjecture` in terms of `F(S) ≤ e(S) n(S) - 1`. -/
theorem wilfConjecture_iff :
    WilfConjecture ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
        S.numericalFrobenius ≤ (S.embeddingDimension : ℤ) * S.sporadicCount - 1 := by
  refine forall₂_congr fun S hS ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hS, h⟩⟩

/-- Conditional specialization of `AddSubmonoid.WilfConjecture` to any numerical semigroup `S`. -/
theorem WilfConjecture.isWilfNumerical (hW : WilfConjecture) {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.IsWilfNumerical :=
  hW S hS

end SporadicAndWilf

section Witnesses

private theorem minimalGenerators_closure_two_three :
    (closure ({2, 3} : Set ℕ)).minimalGenerators = {2, 3} := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  intro x hx
  rcases hx with rfl | rfl <;>
    exact (isMinimalGenerator_iff _ _).mpr
      ⟨subset_closure (by simp), by decide, fun a ha b hb _ _ _ ↦ by
        rw [mem_closure_two_three_iff] at ha hb
        omega⟩

/-- Witness: `⟨2, 3⟩` is symmetric and Wilf (`F = 1`, `e = 2`, `n = 1`, `t = 1`). -/
theorem isWilfNumerical_closure_two_three :
    (closure ({2, 3} : Set ℕ)).IsWilfNumerical :=
  isWilfNumerical_of_isSymmetricNumerical <| (isSymmetricNumerical_iff _).mpr <| by
    refine ⟨isNumericalSemigroup_closure_two_three, ?_⟩
    have hF : (closure ({2, 3} : Set ℕ)).numericalFrobenius = (1 : ℕ) := by
      rw [numericalFrobenius_eq_natCast_iff, mem_closure_two_three_iff]
      exact ⟨by omega, fun k hk ↦ (mem_closure_two_three_iff k).mpr (Or.inr (by omega))⟩
    have hc : (closure ({2, 3} : Set ℕ)).numericalConductor = 2 := by
      have h1 := numericalFrobenius_add_one (closure ({2, 3} : Set ℕ))
      omega
    have hg : (closure ({2, 3} : Set ℕ)).numericalGenus = 1 := by
      rw [numericalGenus_def, numericalGaps_closure_two_three, Set.ncard_singleton]
    omega

private theorem minimalGenerators_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).minimalGenerators = {3, 4, 5} := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  intro x hx
  rcases hx with rfl | rfl | rfl <;>
    exact (isMinimalGenerator_iff _ _).mpr
      ⟨subset_closure (by simp), by decide, fun a ha b hb _ _ _ ↦ by
        rw [mem_closure_three_four_five_iff] at ha hb
        omega⟩

/-- Non-symmetric Wilf witness: `⟨3, 4, 5⟩` satisfies `PF = {1, 2}`, `t = 2`, `e = 3`, `n = 1`,
illustrating the criterion `t(S) + 1 ≤ e(S)`. -/
theorem isWilfNumerical_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsWilfNumerical ∧
      (closure ({3, 4, 5} : Set ℕ)).pseudoFrobeniusSet = {1, 2} ∧
      (closure ({3, 4, 5} : Set ℕ)).numericalType = 2 ∧
      (closure ({3, 4, 5} : Set ℕ)).embeddingDimension = 3 := by
  have he : (closure ({3, 4, 5} : Set ℕ)).embeddingDimension = 3 := by
    rw [embeddingDimension_def, minimalGenerators_closure_three_four_five]
    norm_num
  have hne : closure ({3, 4, 5} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ closure ({3, 4, 5} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_three_four_five_iff] at h1
    omega
  have hpf : (closure ({3, 4, 5} : Set ℕ)).pseudoFrobeniusSet = {1, 2} := by
    ext x
    rw [mem_pseudoFrobeniusSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hpos : 0 < x :=
        pos_of_mem_pseudoFrobeniusSet isNumericalSemigroup_closure_three_four_five hne hx
      have hle2 : x ≤ 2 := by
        by_contra! hgt
        exact hx.1 x.toNat ((mem_closure_three_four_five_iff _).mpr (Or.inr (by omega)))
          (Int.toNat_of_nonneg hpos.le)
      omega
    · rintro (rfl | rfl)
      · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
        · rw [mem_closure_three_four_five_iff] at hs; omega
        · rw [mem_closure_three_four_five_iff] at hs
          exact ⟨1 + s, (mem_closure_three_four_five_iff _).mpr (Or.inr (by omega)), by omega⟩
      · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
        · rw [mem_closure_three_four_five_iff] at hs; omega
        · rw [mem_closure_three_four_five_iff] at hs
          exact ⟨2 + s, (mem_closure_three_four_five_iff _).mpr (Or.inr (by omega)), by omega⟩
  have ht : (closure ({3, 4, 5} : Set ℕ)).numericalType = 2 := by
    rw [numericalType_def, hpf]
    norm_num
  have hW : (closure ({3, 4, 5} : Set ℕ)).IsWilfNumerical :=
    IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension
      isNumericalSemigroup_closure_three_four_five (by omega)
  exact ⟨hW, hpf, ht, he⟩

/-- Concrete Selmer Frobenius check on `⟨3, 4, 5⟩`: `sSup Ap(⟨3, 4, 5⟩, 3) - 3 = 2 = F`. -/
example :
    (closure ({3, 4, 5} : Set ℕ)).numericalFrobenius =
      ((sSup ((closure ({3, 4, 5} : Set ℕ)).aperySet 3) : ℕ) : ℤ) - 3 :=
  numericalFrobenius_eq_sSup_aperySet_sub isNumericalSemigroup_closure_three_four_five
    (subset_closure (by simp)) (by decide)

/-- Non-numerical negative witness: `⟨2, 4⟩` is not a numerical semigroup, hence not Wilf. -/
theorem not_isWilfNumerical_closure_two_four :
    ¬ (closure ({2, 4} : Set ℕ)).IsWilfNumerical := by
  intro h
  have hnot : ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_closure_pair_iff]
    decide
  exact hnot h.1

/-- Positive affine-invariance witness: `⟨2, 3⟩` is invariant under `x ↦ 2 * x - 1`. -/
theorem isClosedUnderAffineMap_closure_two_three :
    (closure ({2, 3} : Set ℕ)).IsClosedUnderAffineMap 2 (-1) := by
  refine ⟨by decide, Or.inl (by decide), fun x hx0 ↦ ?_⟩
  rw [mem_closure_two_three_iff]
  constructor
  · intro hx
    exact ⟨2 * x - 1, (mem_closure_two_three_iff _).mpr (Or.inr (by omega)), by omega⟩
  · rintro ⟨t, ht, hteq⟩
    rw [mem_closure_two_three_iff] at ht
    omega

/-- Positive witness: `⟨2, 3⟩` is closed under a nontrivial affine map. -/
theorem isClosedUnderAffine_closure_two_three :
    (closure ({2, 3} : Set ℕ)).IsClosedUnderAffine :=
  isClosedUnderAffineMap_closure_two_three.isClosedUnderAffine

/-- Positive affine-invariance witness: `⟨3, 4, 5⟩` is invariant under `x ↦ 2 * x - 3`. -/
theorem isClosedUnderAffineMap_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsClosedUnderAffineMap 2 (-3) := by
  refine ⟨by decide, Or.inl (by decide), fun x hx0 ↦ ?_⟩
  rw [mem_closure_three_four_five_iff]
  constructor
  · intro hx
    exact ⟨2 * x - 3, (mem_closure_three_four_five_iff _).mpr (Or.inr (by omega)), by omega⟩
  · rintro ⟨t, ht, hteq⟩
    rw [mem_closure_three_four_five_iff] at ht
    omega

/-- Positive witness: `⟨3, 4, 5⟩` is closed under a nontrivial affine map. -/
theorem isClosedUnderAffine_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsClosedUnderAffine :=
  isClosedUnderAffineMap_closure_three_four_five.isClosedUnderAffine

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · intro hn
    have h3 : (3 : ℕ) ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
    have h5 : (5 : ℕ) ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
    rcases hn with rfl | rfl | rfl | rfl | hge
    · exact zero_mem _
    · exact h3
    · exact h5
    · simpa using add_mem h3 h3
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < 11
        · rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10) with rfl | rfl | rfl
          · simpa using add_mem h3 h5
          · simpa using add_mem (add_mem h3 h3) h3
          · simpa using add_mem h5 h5
        · have hprev : k - 3 ∈ closure ({3, 5} : Set ℕ) := ih (k - 3) (by omega) (by omega)
          have heq : k - 3 + 3 = k := by omega
          exact heq ▸ add_mem hprev h3

/-- Non-degeneracy witness: the numerical semigroup `⟨3, 5⟩` is not closed under any nontrivial
affine map. -/
theorem not_isClosedUnderAffine_closure_three_five :
    ¬ (closure ({3, 5} : Set ℕ)).IsClosedUnderAffine := by
  rintro ⟨α, β, hα_pos, hne, hiff⟩
  have h3 : (3 : ℕ) ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∉ closure ({3, 5} : Set ℕ) := by
    rw [mem_closure_three_five_iff]
    omega
  obtain ⟨t₃, ht₃, ht₃_eq⟩ := (hiff 3 (by decide)).mp h3
  by_cases hα1 : α = 1
  · subst hα1
    have hβ0 : β ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    rcases lt_or_gt_of_ne hβ0 with hβneg | hβpos
    · rw [mem_closure_three_five_iff] at ht₃
      have hβ3 : β = -3 := by omega
      obtain ⟨t₅, ht₅, ht₅_eq⟩ := (hiff 5 (by decide)).mp h5
      rw [mem_closure_three_five_iff] at ht₅
      omega
    · have h7mem : (7 : ℕ) ∈ closure ({3, 5} : Set ℕ) :=
        (hiff 7 (by decide)).mpr ⟨(7 + β).toNat,
          (mem_closure_three_five_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
          by omega⟩
      exact h7 h7mem
  · have hα2 : 2 ≤ α := by omega
    have h7mem : (7 : ℕ) ∈ closure ({3, 5} : Set ℕ) :=
      (hiff 7 (by decide)).mpr ⟨((α : ℤ) * 7 + β).toNat,
        (mem_closure_three_five_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
        by omega⟩
    exact h7 h7mem

end Witnesses

end AddSubmonoid
