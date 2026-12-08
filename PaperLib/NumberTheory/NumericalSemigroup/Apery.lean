module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.HilbertSeries
public import TauCeti.NumberTheory.NumericalSemigroup.Apery

/-!
# Apéry Sets, Small Examples, and Fel Coefficient Formulas for Numerical Semigroups

This module develops the Apéry-set theory of numerical semigroups and completes the foundations
of Hilbert numerators and Fel syzygy coefficients from `NumericalSemigroup.HilbertSeries`.
It establishes the decomposition `S = Ap(S, d) ⊔ (S + d)` and residue-class minimality for
Apéry sets `Ap(S, d)`, proves the Apéry polynomial and geometric-sum forms of `(1 - X^d) * H_S(X)`,
characterizes `hilbertDenominator` and `hilbertNumerator` under reindexing, disjoint unions, and
appending generators, computes explicit gap polynomials and Hilbert numerators for `⟨2, 3⟩` and
`⟨3, 4, 5⟩`, derives the general exponential-series formula for `K_p(S)` and evaluates `K_0(S)`,
and computes `Ap(⟨a, b⟩, a)` together with Sylvester's genus formula.

## Main declarations

- `AddSubmonoid.aperySet_def`, `AddSubmonoid.mem_aperySet_iff`,
  `AddSubmonoid.mem_aperySet_iff_sub`, `AddSubmonoid.addShiftEquiv`,
  `AddSubmonoid.mem_aperySet_iff_isLeast`, `AddSubmonoid.existsUnique_aperySet_decomp`,
  `AddSubmonoid.IsNumericalSemigroup.aperySetEquivFin`,
  `AddSubmonoid.IsNumericalSemigroup.aperySetEquivZMod`,
  `AddSubmonoid.IsNumericalSemigroup.natCard_aperySet`: shift bijection, residue-class
  minimality, unique decomposition, and `|Ap(S, d)| = d` for `AddSubmonoid.aperySet`.
- `AddSubmonoid.one_sub_X_pow_mul_hilbertSeries_eq_sub`,
  `AddSubmonoid.one_sub_X_pow_mul_hilbertSeries_eq_apery`: `(1 - X^d) * H_S(X)` identities.
- `AddSubmonoid.hilbertNumerator_comp_equiv`, `AddSubmonoid.hilbertNumerator_sum`,
  `AddSubmonoid.hilbertNumerator_snoc`, `AddSubmonoid.hilbertDenominator_mul_hilbertNumerator_eq`:
  reindexing invariance, generator redundancy, and independence of `Q_{S, d} / P_d`.
- `AddSubmonoid.hilbertNumerator_two_three`, `AddSubmonoid.hilbertNumerator_three_four_five`:
  explicit gap polynomials, Apéry sets, and Hilbert numerators for `⟨2, 3⟩` and `⟨3, 4, 5⟩`.
- `AddSubmonoid.felSyzygyCoeff_eq`, `AddSubmonoid.felSyzygyCoeff_zero_eq_gapPowerSum_add`:
  series formula for `K_p(S)` and explicit evaluation `K_0(S) = G_0(S) + (∑ d_i - 1) / 2`.
- `AddSubmonoid.aperySet_closure_pair`, `AddSubmonoid.gapPowerSum_zero_closure_pair`,
  `AddSubmonoid.numericalGenus_closure_pair`: `Ap(⟨a, b⟩, a)` and Sylvester's genus formula.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace PowerSeries

/-- The linear coefficient `[X¹] felShiftedGenSeries d` equals `(∑ i, d i - 1) / 2`. -/
theorem coeff_one_felShiftedGenSeries {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] (d : ι → R) :
    coeff 1 (PaperLib.PowerSeries.felShiftedGenSeries d) =
      algebraMap ℚ R (1 / 2) * ((∑ i, d i) - 1) := by
  have h1 := PaperLib.FelPolynomial.eval_deltaSeq_powerSum 1 d
  rw [PaperLib.FelPolynomial.eval_one, PaperLib.FelPolynomial.deltaSeq_def,
    Nat.factorial_one, Nat.cast_one] at h1
  simp only [pow_one] at h1
  have hhalf : IsUnit (algebraMap ℚ R (1 / 2)) :=
    IsUnit.map _ (isUnit_iff_ne_zero.mpr (by norm_num))
  exact hhalf.mul_left_cancel h1.symm

end PowerSeries

namespace AddSubmonoid

section AperySet

/-- Definitional unfolding of `AddSubmonoid.aperySet`. -/
theorem aperySet_def (S : AddSubmonoid ℕ) (d : ℕ) :
    S.aperySet d = {s ∈ S | ∀ s' ∈ S, s' + d ≠ s} := by
  ext s
  exact mem_aperySet

/-- Membership characterization of `S.aperySet d`. -/
@[simp, grind =]
theorem mem_aperySet_iff {S : AddSubmonoid ℕ} {d s : ℕ} :
    s ∈ S.aperySet d ↔ s ∈ S ∧ ∀ s' ∈ S, s' + d ≠ s :=
  mem_aperySet

/-- Subtraction characterization of `S.aperySet d`:
`s ∈ S.aperySet d ↔ s ∈ S ∧ (d ≤ s → s - d ∉ S)`. -/
theorem mem_aperySet_iff_sub {S : AddSubmonoid ℕ} {d s : ℕ} :
    s ∈ S.aperySet d ↔ s ∈ S ∧ (d ≤ s → s - d ∉ S) :=
  mem_aperySet_iff_sub_notMem

/-- Disjunction characterization of `S.aperySet d`:
`s ∈ S.aperySet d ↔ s ∈ S ∧ (s < d ∨ s - d ∉ S)`. -/
theorem mem_aperySet_iff_lt_or_sub {S : AddSubmonoid ℕ} {d s : ℕ} :
    s ∈ S.aperySet d ↔ s ∈ S ∧ (s < d ∨ s - d ∉ S) := by
  rw [mem_aperySet_iff_sub]
  exact and_congr_right fun _ ↦ imp_iff_not_or.trans (by rw [not_le])

/-- Set-difference identity `Ap(S, d) = S \ (S + d)`. -/
theorem aperySet_eq_sdiff_image (S : AddSubmonoid ℕ) (d : ℕ) :
    S.aperySet d = (S : Set ℕ) \ ((· + d) '' (S : Set ℕ)) := by
  ext s
  simp [mem_aperySet_iff]

/-- Disjointness of `Ap(S, d)` and the shifted set `S + d`. -/
theorem aperySet_disjoint_add_image (S : AddSubmonoid ℕ) (d : ℕ) :
    Disjoint (S.aperySet d) ((· + d) '' (S : Set ℕ)) := by
  rw [aperySet_eq_sdiff_image]
  exact disjoint_sdiff_self_left

/-- Union decomposition `Ap(S, d) ∪ (S + d) = S` whenever `d ∈ S`. -/
theorem aperySet_union_add_image {S : AddSubmonoid ℕ} {d : ℕ} (hd : d ∈ S) :
    S.aperySet d ∪ ((· + d) '' (S : Set ℕ)) = S := by
  rw [aperySet_eq_sdiff_image, Set.sdiff_union_of_subset]
  rintro _ ⟨s, hs, rfl⟩
  exact S.add_mem hs hd

/-- Explicit bijection `s ↦ s + d` from `S` onto `(· + d) '' S`. -/
def addShiftEquiv (S : AddSubmonoid ℕ) (d : ℕ) :
    (S : Set ℕ) ≃ ((· + d) '' (S : Set ℕ)) where
  toFun s := ⟨s.1 + d, ⟨s.1, s.2, rfl⟩⟩
  invFun t := ⟨t.1 - d, by
    rcases t.2 with ⟨s, hs_mem, hs_eq⟩
    dsimp only at hs_eq
    rwa [← hs_eq, Nat.add_sub_cancel]⟩
  left_inv s := by ext; simp
  right_inv t := by
    ext
    rcases t.2 with ⟨s, _, hs_eq⟩
    dsimp only at *
    rw [← hs_eq, Nat.add_sub_cancel]

/-- Forward evaluation of `AddSubmonoid.addShiftEquiv`. -/
@[grind =]
theorem addShiftEquiv_apply (S : AddSubmonoid ℕ) (d : ℕ) (s : (S : Set ℕ)) :
    (S.addShiftEquiv d s : ℕ) = s.1 + d := rfl

/-- Inverse evaluation of `AddSubmonoid.addShiftEquiv`. -/
@[grind =]
theorem addShiftEquiv_symm_apply (S : AddSubmonoid ℕ) (d : ℕ) (t : ((· + d) '' (S : Set ℕ))) :
    ((S.addShiftEquiv d).symm t : ℕ) = t.1 - d := rfl

/-- For a numerical semigroup `S` and `0 < d`, every residue class modulo `d` contains an
element of `S`. -/
theorem exists_mem_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd_pos : 0 < d) (r : ℕ) :
    ∃ s ∈ S, s ≡ r [MOD d] := by
  refine ⟨S.numericalConductor * d + r, mem_of_numericalConductor_le hS ?_, ?_⟩
  · have hle : S.numericalConductor ≤ S.numericalConductor * d := Nat.le_mul_of_pos_right _ hd_pos
    omega
  · rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]

/-- For a numerical semigroup `S` and `0 < d`, every residue class modulo `d` contains a unique
least element in `S`. -/
theorem exists_isLeast_mem_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd_pos : 0 < d) (r : ℕ) :
    ∃ w, IsLeast {s ∈ S | s ≡ r [MOD d]} w :=
  ⟨sInf {s ∈ S | s ≡ r [MOD d]}, Nat.sInf_mem (exists_mem_modEq hS hd_pos r),
    fun _ hs ↦ Nat.sInf_le hs⟩

/-- Characterization of `Ap(S, d)` as the minimum element of `S` in its residue class modulo `d`
whenever `d ∈ S` and `0 < d`. -/
theorem mem_aperySet_iff_isLeast {S : AddSubmonoid ℕ} {d s : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    s ∈ S.aperySet d ↔ IsLeast {t ∈ S | t ≡ s [MOD d]} s := by
  constructor
  · intro hs
    refine ⟨⟨aperySet_subset hs, rfl⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
    by_contra! hlt
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp htmod
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hdk : d ≤ d * k := Nat.le_mul_of_pos_right d hk_pos
      have hdk1 : d * k = (k - 1) * d + d := by
        rw [mul_comm d k]
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, add_mul, one_mul]
      have hmem_sub : s - d ∈ S := by
        rw [show s - d = t + (k - 1) * d by omega]
        exact S.add_mem htS (S.nsmul_mem hd (k - 1))
      exact (mem_aperySet_iff_sub.mp hs).2 (by omega) hmem_sub
  · rintro ⟨⟨hsS, _⟩, hmin⟩
    refine mem_aperySet_iff_sub.mpr ⟨hsS, fun hle hsub ↦ ?_⟩
    have hmod : s - d ≡ s [MOD d] := by
      conv_rhs => rw [← Nat.sub_add_cancel hle]
      rw [Nat.ModEq, Nat.add_mod_right]
    have hle_min : s ≤ s - d := hmin ⟨hsub, hmod⟩
    omega

private lemma isLeast_of_mem_aperySet_modEq {S : AddSubmonoid ℕ} {d w r : ℕ} (hd : d ∈ S)
    (hd_pos : 0 < d) (hw_ap : w ∈ S.aperySet d) (hw_mod : w ≡ r [MOD d]) :
    IsLeast {t ∈ S | t ≡ r [MOD d]} w := by
  have hmin := (mem_aperySet_iff_isLeast hd hd_pos).mp hw_ap
  refine ⟨⟨aperySet_subset hw_ap, hw_mod⟩,
    fun t ⟨htS, htmod⟩ ↦ hmin.2 ⟨htS, htmod.trans hw_mod.symm⟩⟩

/-- For a numerical semigroup `S`, `d ∈ S`, and `0 < d`, each residue class modulo `d` contains a
unique element of `S.aperySet d`. -/
theorem existsUnique_aperySet_mem_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : d ∈ S) (hd_pos : 0 < d) (r : ℕ) :
    ∃! w ∈ S.aperySet d, w ≡ r [MOD d] := by
  obtain ⟨w, hw⟩ := exists_isLeast_mem_modEq hS hd_pos r
  have hwmod : w ≡ r [MOD d] := hw.1.2
  have hset : {t ∈ S | t ≡ w [MOD d]} = {t ∈ S | t ≡ r [MOD d]} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.trans hwmod, fun h ↦ h.trans hwmod.symm⟩
  have hw_ap : w ∈ S.aperySet d := (mem_aperySet_iff_isLeast hd hd_pos).mpr (hset ▸ hw)
  refine ⟨w, ⟨hw_ap, hwmod⟩, fun w' ⟨hw'_ap, hw'_mod⟩ ↦ ?_⟩
  exact (isLeast_of_mem_aperySet_modEq hd hd_pos hw'_ap hw'_mod).unique hw

/-- Unique quotient-remainder decomposition in `S`: for `d ∈ S` with `0 < d`, every `s ∈ S`
writes uniquely as `s = q * d + a` with `q : ℕ` and `a ∈ S.aperySet d`. -/
theorem existsUnique_aperySet_decomp {S : AddSubmonoid ℕ} {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    {s : ℕ} (hs : s ∈ S) :
    ∃! p : ℕ × ℕ, p.2 ∈ S.aperySet d ∧ s = p.1 * d + p.2 := by
  have hex : ∀ n ∈ S, ∃ q a, a ∈ S.aperySet d ∧ n = q * d + a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnS
      by_cases hnap : n ∈ S.aperySet d
      · exact ⟨0, n, hnap, by simp⟩
      · have hsub := mem_aperySet_iff_sub.not.mp hnap
        push Not at hsub
        obtain ⟨hle, hsubS⟩ := hsub hnS
        obtain ⟨q, a, ha, heq⟩ := ih (n - d) (Nat.sub_lt_self hd_pos hle) hsubS
        refine ⟨q + 1, a, ha, ?_⟩
        rw [add_mul, one_mul]
        omega
  obtain ⟨q, a, ha, heq⟩ := hex s hs
  refine ⟨(q, a), ⟨ha, heq⟩, ?_⟩
  rintro ⟨q', a'⟩ ⟨ha', heq'⟩
  have hmod : a' ≡ a [MOD d] := by
    have h1 : q' * d + a' ≡ a' [MOD d] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    have h2 : q * d + a ≡ a [MOD d] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    rw [← heq', heq] at h1
    exact h1.symm.trans h2
  have ha_eq : a' = a :=
    (isLeast_of_mem_aperySet_modEq hd hd_pos ha' hmod).unique
      (isLeast_of_mem_aperySet_modEq hd hd_pos ha rfl)
  have hq_eq : q' = q := by
    dsimp only at heq'
    rw [ha_eq] at heq'
    exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_right_cancel (heq'.symm.trans heq))
  ext <;> simp [hq_eq, ha_eq]

/-- Bijection between `S.aperySet d` and `Fin d` via `s ↦ s % d` when `S` is a numerical
semigroup, `d ∈ S`, and `0 < d`. -/
noncomputable def IsNumericalSemigroup.aperySetEquivFin {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.aperySet d ≃ Fin d where
  toFun s := ⟨s.1 % d, Nat.mod_lt _ hd_pos⟩
  invFun r := ⟨sInf {s ∈ S | s ≡ r.1 [MOD d]}, by
    obtain ⟨w, ⟨hw_ap, hw_mod⟩, _⟩ := existsUnique_aperySet_mem_modEq hS hd hd_pos r.1
    rwa [(isLeast_of_mem_aperySet_modEq hd hd_pos hw_ap hw_mod).csInf_eq]⟩
  left_inv s := by
    ext
    exact (isLeast_of_mem_aperySet_modEq hd hd_pos s.2 (Nat.mod_modEq s.1 d).symm).csInf_eq
  right_inv r := by
    ext
    obtain ⟨w, ⟨hw_ap, hw_mod⟩, _⟩ := existsUnique_aperySet_mem_modEq hS hd hd_pos r.1
    dsimp only
    rw [(isLeast_of_mem_aperySet_modEq hd hd_pos hw_ap hw_mod).csInf_eq]
    rw [Nat.ModEq, Nat.mod_eq_of_lt r.2] at hw_mod
    exact hw_mod

/-- Forward evaluation of `IsNumericalSemigroup.aperySetEquivFin`. -/
@[simp, grind =]
theorem IsNumericalSemigroup.aperySetEquivFin_apply {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (s : S.aperySet d) :
    hS.aperySetEquivFin hd hd_pos s = ⟨s.1 % d, Nat.mod_lt _ hd_pos⟩ := rfl

/-- Inverse evaluation of `IsNumericalSemigroup.aperySetEquivFin`. -/
@[simp, grind =]
theorem IsNumericalSemigroup.aperySetEquivFin_symm_apply {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (r : Fin d) :
    ((hS.aperySetEquivFin hd hd_pos).symm r : ℕ) = sInf {s ∈ S | s ≡ r.1 [MOD d]} := rfl

/-- The minimal Apéry-set element in residue class `0 mod d` is `0` (`w_0 = 0`). -/
theorem IsNumericalSemigroup.aperySetEquivFin_symm_zero {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    ((hS.aperySetEquivFin hd hd_pos).symm ⟨0, hd_pos⟩ : ℕ) = 0 := by
  have h0 : hS.aperySetEquivFin hd hd_pos ⟨0, zero_mem_aperySet hd_pos.ne'⟩ = ⟨0, hd_pos⟩ := by
    ext; simp
  rw [← h0, Equiv.symm_apply_apply]

/-- Bijection between `S.aperySet d` and `ZMod d` via residue classes modulo `d`. -/
noncomputable def IsNumericalSemigroup.aperySetEquivZMod {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.aperySet d ≃ ZMod d :=
  have : NeZero d := ⟨hd_pos.ne'⟩
  (hS.aperySetEquivFin hd hd_pos).trans (ZMod.finEquiv d).toEquiv

/-- Forward evaluation of `IsNumericalSemigroup.aperySetEquivZMod`. -/
@[simp, grind =]
theorem IsNumericalSemigroup.aperySetEquivZMod_apply {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (s : S.aperySet d) :
    hS.aperySetEquivZMod hd hd_pos s = (s.1 : ZMod d) := by
  rcases d with _ | d
  · exact absurd hd_pos (Nat.lt_irrefl 0)
  · apply ZMod.val_injective
    simp [IsNumericalSemigroup.aperySetEquivZMod, ZMod.finEquiv, ZMod.val_natCast]
    rfl

/-- Cardinality of the Apéry set: `Nat.card (S.aperySet d) = d` for any numerical semigroup `S`
and `d ∈ S`. -/
theorem IsNumericalSemigroup.natCard_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) :
    Nat.card (S.aperySet d) = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · rw [Nat.card_congr (hS.aperySetEquivFin hd hd_pos), Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- Finset cardinality of `(hS.finite_aperySet (n := d)).toFinset` equals `d` for any numerical
semigroup `S` and `d ∈ S`. -/
theorem IsNumericalSemigroup.card_toFinset_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) :
    (hS.finite_aperySet (n := d)).toFinset.card = d := by
  rw [← Set.ncard_eq_toFinset_card _ (hS.finite_aperySet (n := d)),
    ← Nat.card_coe_set_eq, hS.natCard_aperySet hd]

end AperySet

section HilbertSeriesApery

/-- Geometric-sum and gap-polynomial formula for `(1 - X^d) * H_S(X)` over any commutative
ring `R`. -/
theorem one_sub_X_pow_mul_hilbertSeries_eq_sub (R : Type*) [CommRing R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (d : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ d) * S.hilbertSeries R =
      (((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j -
        (1 - Polynomial.X ^ d) * S.gapPolynomial R) : R[X]) : R⟦X⟧) := by
  have hgeom : (1 - (Polynomial.X : R[X]) ^ d) =
      (1 - Polynomial.X) * ∑ j ∈ Finset.range d, Polynomial.X ^ j := by
    have h := mul_geom_sum (Polynomial.X : R[X]) d
    linear_combination h
  have hgeom_ps : (1 - (PowerSeries.X : R⟦X⟧) ^ d) =
      (1 - PowerSeries.X) * ((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) := by
    have h := congrArg (Polynomial.toPowerSeries (R := R)) hgeom
    simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_mul] using h
  calc
    (1 - (PowerSeries.X : R⟦X⟧) ^ d) * S.hilbertSeries R
      = ((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) *
          ((1 - PowerSeries.X) * S.hilbertSeries R) := by rw [hgeom_ps]; ring
    _ = ((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) *
          (1 - (1 - PowerSeries.X) * (S.gapPolynomial R : R⟦X⟧)) := by
        rw [one_sub_X_mul_hilbertSeries hS]
    _ = ((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) -
          (1 - (PowerSeries.X : R⟦X⟧) ^ d) * (S.gapPolynomial R : R⟦X⟧) := by
        rw [hgeom_ps]; ring
    _ = (((∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j -
          (1 - Polynomial.X ^ d) * S.gapPolynomial R) : R[X]) : R⟦X⟧) := by
        simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one,
          Polynomial.coe_X]

/-- Expanded positive-degree form of `(1 - X^d) * H_S(X)`:
`1 + ∑ j ∈ Ico 1 d, X^j - (1 - X^d) * Φ_S(X)`. -/
theorem one_sub_X_pow_mul_hilbertSeries_eq_Ico (R : Type*) [CommRing R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd_pos : 0 < d) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ d) * S.hilbertSeries R =
      (((1 + ∑ j ∈ Finset.Ico 1 d, (Polynomial.X : R[X]) ^ j -
        (1 - Polynomial.X ^ d) * S.gapPolynomial R) : R[X]) : R⟦X⟧) := by
  rw [one_sub_X_pow_mul_hilbertSeries_eq_sub R hS d]
  have hsum : (∑ j ∈ Finset.range d, (Polynomial.X : R[X]) ^ j) =
      1 + ∑ j ∈ Finset.Ico 1 d, Polynomial.X ^ j := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hd_pos, pow_zero]
  rw [hsum]

/-- Apéry polynomial identity for `(1 - X^d) * H_S(X)` over any commutative ring `R`:
`(1 - X^d) * H_S(X) = ∑_{s ∈ Ap(S, d)} X^s`. -/
theorem one_sub_X_pow_mul_hilbertSeries_eq_apery (R : Type*) [CommRing R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ d) * S.hilbertSeries R =
      ↑(∑ s ∈ (hS.finite_aperySet (n := d)).toFinset, (Polynomial.X : R[X]) ^ s) := by
  ext n
  classical
  have hcoeff_sum : ∀ (k : ℕ) (t : Finset ℕ),
      (∑ s ∈ t, (Polynomial.X : R[X]) ^ s).coeff k =
        ∑ s ∈ t, ((Polynomial.X : R[X]) ^ s).coeff k := fun k t ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [Polynomial.coeff_coe, hcoeff_sum, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_X_pow_mul', coeff_hilbertSeries, coeff_hilbertSeries]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  by_cases hnS : n ∈ S
  · by_cases hdn : d ≤ n
    · by_cases hsub : n - d ∈ S
      · have hnot : n ∉ S.aperySet d := fun h ↦ (mem_aperySet_iff_sub.mp h).2 hdn hsub
        simp [hnS, hdn, hsub, hnot]
      · have hap : n ∈ S.aperySet d := mem_aperySet_iff_sub.mpr ⟨hnS, fun _ ↦ hsub⟩
        simp [hnS, hdn, hsub, hap]
    · have hap : n ∈ S.aperySet d := mem_aperySet_iff_sub.mpr ⟨hnS, fun h ↦ absurd h hdn⟩
      simp [hnS, hdn, hap]
  · have hnot : n ∉ S.aperySet d := fun h ↦ hnS (aperySet_subset h)
    by_cases hdn : d ≤ n
    · have hsub : n - d ∉ S := fun hmem ↦
        hnS (by rw [← Nat.sub_add_cancel hdn]; exact S.add_mem hmem hd)
      simp [hnS, hdn, hsub, hnot]
    · simp [hnS, hdn, hnot]

end HilbertSeriesApery

section GeneratorOperations

/-- Reindexing `hilbertDenominator` by an equivalence leaves it unchanged. -/
theorem hilbertDenominator_comp_equiv (R : Type*) [CommRing R] {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (e : ι' ≃ ι) (d : ι → ℕ) :
    hilbertDenominator R (d ∘ e) = hilbertDenominator R d := by
  simp only [hilbertDenominator_def, Function.comp_apply]
  exact Equiv.prod_comp e fun i ↦ (1 - Polynomial.X ^ d i : Polynomial R)

/-- Reindexing `hilbertNumerator` by an equivalence leaves it unchanged. -/
theorem hilbertNumerator_comp_equiv (S : AddSubmonoid ℕ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (d : ι → ℕ) :
    S.hilbertNumerator (d ∘ e) = S.hilbertNumerator d := by
  rw [hilbertNumerator_def, hilbertNumerator_def, hilbertDenominator_comp_equiv]

/-- `hilbertDenominator` turns disjoint sums of index types into products. -/
theorem hilbertDenominator_sum (R : Type*) [CommRing R] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (d : ι → ℕ) (d' : ι' → ℕ) :
    hilbertDenominator R (Sum.elim d d') =
      hilbertDenominator R d * hilbertDenominator R d' := by
  simp [hilbertDenominator_def, Fintype.prod_sum_type]

/-- Appending an extra degree `c` multiplies `hilbertDenominator` by `1 - X^c`. -/
theorem hilbertDenominator_snoc (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ) (c : ℕ) :
    hilbertDenominator R (Fin.snoc d c) = hilbertDenominator R d * (1 - Polynomial.X ^ c) := by
  simp [hilbertDenominator_def, Fin.prod_univ_castSucc]

private theorem one_sub_X_ne_zero : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  simp at hev

private theorem hilbertNumerator_eq_of_denominator_mul {S : AddSubmonoid ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂] (d₁ : ι₁ → ℕ) (d₂ : ι₂ → ℕ)
    (P : Polynomial ℤ) (hP : hilbertDenominator ℤ d₁ = P * hilbertDenominator ℤ d₂) :
    S.hilbertNumerator d₁ = P * S.hilbertNumerator d₂ := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  calc
    (1 - Polynomial.X) * S.hilbertNumerator d₁
      = hilbertDenominator ℤ d₁ * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ) :=
        one_sub_X_mul_hilbertNumerator S d₁
    _ = P * (hilbertDenominator ℤ d₂ * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ)) := by
        rw [hP]; ring
    _ = (1 - Polynomial.X) * (P * S.hilbertNumerator d₂) := by
        rw [← one_sub_X_mul_hilbertNumerator S d₂]; ring

/-- Appending a family `d'` of degrees multiplies `hilbertNumerator` by `hilbertDenominator ℤ d'`.
-/
theorem hilbertNumerator_sum (S : AddSubmonoid ℕ) {ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] (d : ι → ℕ) (d' : ι' → ℕ) :
    S.hilbertNumerator (Sum.elim d d') = hilbertDenominator ℤ d' * S.hilbertNumerator d :=
  hilbertNumerator_eq_of_denominator_mul (Sum.elim d d') d (hilbertDenominator ℤ d')
    (by rw [hilbertDenominator_sum, mul_comm])

/-- Appending a redundant degree `c` to a nonempty tuple `d : Fin (m + 1) → ℕ` multiplies
`S.hilbertNumerator` by `1 - X^c`. -/
theorem hilbertNumerator_snoc (S : AddSubmonoid ℕ) {m : ℕ} (d : Fin (m + 1) → ℕ) (c : ℕ) :
    S.hilbertNumerator (Fin.snoc d c) = (1 - Polynomial.X ^ c) * S.hilbertNumerator d :=
  hilbertNumerator_eq_of_denominator_mul (Fin.snoc d c) d (1 - Polynomial.X ^ c)
    (by rw [hilbertDenominator_snoc, mul_comm])

/-- Rational-function independence: for any two nonempty degree families `d₁, d₂`,
`P_{d₂} * Q_{S, d₁} = P_{d₁} * Q_{S, d₂}`. -/
theorem hilbertDenominator_mul_hilbertNumerator_eq (S : AddSubmonoid ℕ) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂] (d₁ : ι₁ → ℕ) (d₂ : ι₂ → ℕ) :
    hilbertDenominator ℤ d₂ * S.hilbertNumerator d₁ =
      hilbertDenominator ℤ d₁ * S.hilbertNumerator d₂ := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  calc
    (1 - Polynomial.X) * (hilbertDenominator ℤ d₂ * S.hilbertNumerator d₁)
      = hilbertDenominator ℤ d₂ *
          (hilbertDenominator ℤ d₁ * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ)) := by
        rw [mul_left_comm, one_sub_X_mul_hilbertNumerator S d₁]
    _ = (1 - Polynomial.X) * (hilbertDenominator ℤ d₁ * S.hilbertNumerator d₂) := by
        rw [mul_left_comm (1 - Polynomial.X), one_sub_X_mul_hilbertNumerator S d₂]; ring

end GeneratorOperations

section SmallExamples

private lemma toFinset_numericalGaps_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {t : Finset ℕ} (ht : S.numericalGaps = t) :
    hS.finite_numericalGaps.toFinset = t := by
  ext n; simp [ht]

/-- Membership characterization for `⟨2, 3⟩`: `n ∈ closure {2, 3} ↔ n = 0 ∨ 2 ≤ n`. -/
theorem mem_closure_two_three_iff (n : ℕ) :
    n ∈ closure ({2, 3} : Set ℕ) ↔ n = 0 ∨ 2 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 3 with hk3 | hk3
        · interval_cases k <;> exact subset_closure (by simp)
        · have hmem := add_mem (ih (k - 2) (by omega) (by omega))
            (subset_closure (by simp : 2 ∈ ({2, 3} : Set ℕ)))
          simpa [Nat.sub_add_cancel (by omega : 2 ≤ k)] using hmem

/-- The gap set of `⟨2, 3⟩` is `{1}`. -/
@[simp]
theorem numericalGaps_closure_two_three :
    (closure ({2, 3} : Set ℕ)).numericalGaps = {1} := by
  ext n
  rw [mem_numericalGaps, mem_closure_two_three_iff]
  simp only [Set.mem_singleton_iff]
  omega

/-- `⟨2, 3⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_two_three :
    (closure ({2, 3} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)

/-- The gap polynomial of `⟨2, 3⟩` over any semiring `R` is `X`. -/
@[simp]
theorem gapPolynomial_closure_two_three (R : Type*) [Semiring R] :
    (closure ({2, 3} : Set ℕ)).gapPolynomial R = Polynomial.X := by
  rw [gapPolynomial_of_isNumericalSemigroup R isNumericalSemigroup_closure_two_three,
    toFinset_numericalGaps_eq isNumericalSemigroup_closure_two_three (t := {1}) (by simp)]
  simp

/-- Every gap power sum `G_r(⟨2, 3⟩)` equals `1`. -/
@[simp]
theorem gapPowerSum_closure_two_three (r : ℕ) :
    (closure ({2, 3} : Set ℕ)).gapPowerSum r = 1 := by
  rw [gapPowerSum_eq_sum isNumericalSemigroup_closure_two_three,
    toFinset_numericalGaps_eq isNumericalSemigroup_closure_two_three (t := {1}) (by simp)]
  simp

/-- The Apéry set of `⟨2, 3⟩` with respect to `2` is `{0, 3}`. -/
@[simp]
theorem aperySet_closure_two_three :
    (closure ({2, 3} : Set ℕ)).aperySet 2 = {0, 3} := by
  ext s
  rw [mem_aperySet_iff_sub, mem_closure_two_three_iff, mem_closure_two_three_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- The Hilbert numerator of `⟨2, 3⟩` relative to `![2, 3]` is `1 - X^6`. -/
theorem hilbertNumerator_two_three :
    (closure ({2, 3} : Set ℕ)).hilbertNumerator ![2, 3] = 1 - Polynomial.X ^ 6 :=
  hilbertNumerator_closure_pair (a := 2) (b := 3) (by decide) (by decide) (by decide)

/-- Membership characterization for `⟨3, 4, 5⟩`: `n ∈ closure {3, 4, 5} ↔ n = 0 ∨ 3 ≤ n`. -/
theorem mem_closure_three_four_five_iff (n : ℕ) :
    n ∈ closure ({3, 4, 5} : Set ℕ) ↔ n = 0 ∨ 3 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 5 with hk5 | hk5
        · interval_cases k <;> exact subset_closure (by simp)
        · have hmem := add_mem (ih (k - 3) (by omega) (by omega))
            (subset_closure (by simp : 3 ∈ ({3, 4, 5} : Set ℕ)))
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ k)] using hmem

/-- The gap set of `⟨3, 4, 5⟩` is `{1, 2}`. -/
@[simp]
theorem numericalGaps_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).numericalGaps = {1, 2} := by
  ext n
  rw [mem_numericalGaps, mem_closure_three_four_five_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- The gap polynomial of `⟨3, 4, 5⟩` over any semiring `R` is `X + X^2`. -/
@[simp]
theorem gapPolynomial_closure_three_four_five (R : Type*) [Semiring R] :
    (closure ({3, 4, 5} : Set ℕ)).gapPolynomial R = Polynomial.X + Polynomial.X ^ 2 := by
  rw [gapPolynomial_of_isNumericalSemigroup R isNumericalSemigroup_closure_three_four_five,
    toFinset_numericalGaps_eq isNumericalSemigroup_closure_three_four_five
      (t := {1, 2}) (by simp), Finset.sum_pair (by decide)]
  simp

/-- The `r`-th gap power sum of `⟨3, 4, 5⟩` is `1 + 2^r`. -/
@[simp]
theorem gapPowerSum_closure_three_four_five (r : ℕ) :
    (closure ({3, 4, 5} : Set ℕ)).gapPowerSum r = 1 + 2 ^ r := by
  rw [gapPowerSum_eq_sum isNumericalSemigroup_closure_three_four_five,
    toFinset_numericalGaps_eq isNumericalSemigroup_closure_three_four_five
      (t := {1, 2}) (by simp), Finset.sum_pair (by decide), one_pow]

/-- The Apéry set of `⟨3, 4, 5⟩` with respect to `3` is `{0, 4, 5}`. -/
@[simp]
theorem aperySet_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).aperySet 3 = {0, 4, 5} := by
  ext s
  rw [mem_aperySet_iff_sub, mem_closure_three_four_five_iff, mem_closure_three_four_five_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- The Hilbert numerator of `⟨3, 4, 5⟩` relative to `![3, 4, 5]` is
`1 - X^8 - X^9 - X^10 + X^13 + X^14`. -/
theorem hilbertNumerator_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).hilbertNumerator ![3, 4, 5] =
      1 - Polynomial.X ^ 8 - Polynomial.X ^ 9 - Polynomial.X ^ 10 +
        Polynomial.X ^ 13 + Polynomial.X ^ 14 := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  rw [one_sub_X_mul_hilbertNumerator, hilbertDenominator_def, Fin.prod_univ_three,
    gapPolynomial_closure_three_four_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end SmallExamples

section FelCoefficients

/-- **Series formula for normalized Fel syzygy coefficients**: for any nonempty family of
positive degrees `d : ι → ℕ` and any `p : ℕ`,
`K_p(S, d) = p! * [X^{p+1}] B_d(X) + p! * [X^p] (A_d(X) * Φ_S(e^X))`. -/
theorem felSyzygyCoeff_eq (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) (p : ℕ) :
    S.felSyzygyCoeff d p =
      (Nat.factorial p : ℚ) *
          PowerSeries.coeff (p + 1)
            (PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) +
        (Nat.factorial p : ℚ) *
          PowerSeries.coeff p
            (PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
              Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hc := congrArg (PowerSeries.coeff (Fintype.card ι + p))
    (one_sub_hilbertNumerator_exp_eq S d)
  rw [coeff_one_sub_hilbertNumerator_exp] at hc
  have hne0 : Fintype.card ι + p ≠ 0 := by omega
  simp only [map_add, PowerSeries.coeff_one, hne0, ↓reduceIte, zero_add] at hc
  have hC : (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) =
      PowerSeries.C ((-1 : ℚ) ^ Fintype.card ι * ∏ i, (d i : ℚ)) := by simp [map_mul, map_pow]
  rw [hC, mul_assoc, PowerSeries.coeff_C_mul, map_add] at hc
  have hB : PowerSeries.coeff (Fintype.card ι + p)
      (PowerSeries.X ^ (Fintype.card ι - 1) *
        PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) =
      PowerSeries.coeff (p + 1)
        (PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) := by
    rw [show Fintype.card ι + p = (Fintype.card ι - 1) + (p + 1) by omega,
      PowerSeries.coeff_X_pow_mul']; simp
  have hA : PowerSeries.coeff (Fintype.card ι + p)
      (PowerSeries.X ^ Fintype.card ι *
        (PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
          Polynomial.expSubst ℚ (S.gapPolynomial ℚ))) =
      PowerSeries.coeff p
        (PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
          Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  rw [hB, hA, alternatingSyzygyPowerSum_add_eq_felSyzygyCoeff S hd p] at hc
  have hprod_ne : (∏ i, (d i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hd i).ne'
  have hcoef_ne : (-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hprod_ne
  have hLHS :
      (-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
          ((Nat.factorial (Fintype.card ι + p) : ℚ) / (Nat.factorial p : ℚ)) *
          S.felSyzygyCoeff d p / (Nat.factorial (Fintype.card ι + p) : ℚ) =
        (-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
          (S.felSyzygyCoeff d p / (Nat.factorial p : ℚ)) := by
    field_simp
  rw [hLHS] at hc
  have hdiv := mul_left_cancel₀ hcoef_ne hc
  field_simp at hdiv
  linear_combination hdiv

/-- **Evaluation of `K_0`**: for any nonempty family of positive degrees `d : ι → ℕ`,
`K_0(S, d) = G_0(S) + (∑ i, d i - 1) / 2`. -/
theorem felSyzygyCoeff_zero_eq_gapPowerSum_add (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    S.felSyzygyCoeff d 0 = (S.gapPowerSum 0 : ℚ) + ((∑ i, (d i : ℚ)) - 1) / 2 := by
  rw [felSyzygyCoeff_eq S hd 0, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, zero_add,
    PowerSeries.coeff_one_felShiftedGenSeries, Algebra.algebraMap_self, RingHom.id_apply]
  have hgap :
      PowerSeries.coeff 0
          (PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) =
        (S.gapPowerSum 0 : ℚ) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PaperLib.PowerSeries.constantCoeff_felGenSeries, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    by_cases hS : S.IsNumericalSemigroup
    · rw [coeff_gapPolynomial_exp hS 0, Nat.factorial_zero, Nat.cast_one, div_one]
    · simp [gapPolynomial_of_not_isNumericalSemigroup ℚ hS,
        gapPowerSum_of_not_isNumericalSemigroup hS 0]
  rw [hgap]; ring

/-- For a numerical semigroup `S`, `K_0(S, d) = S.numericalGenus + (∑ i, d i - 1) / 2`. -/
theorem felSyzygyCoeff_zero_eq_numericalGenus {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    S.felSyzygyCoeff d 0 = (S.numericalGenus : ℚ) + ((∑ i, (d i : ℚ)) - 1) / 2 := by
  rw [felSyzygyCoeff_zero_eq_gapPowerSum_add S hd, gapPowerSum_zero hS]

end FelCoefficients

section TwoGeneratorAperyAndSylvester

/-- For coprime `a, b : ℕ`, the Apéry set of `⟨a, b⟩` with respect to `a` is
`{0, b, 2 * b, ..., (a - 1) * b}`. -/
theorem aperySet_closure_pair {a b : ℕ} (hab : a.Coprime b) :
    (closure ({a, b} : Set ℕ)).aperySet a = (fun k ↦ k * b) '' Set.Iio a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    have htop : closure ({1, 0} : Set ℕ) = ⊤ := eq_top_iff.mpr fun n _ ↦ by
      simpa using nsmul_mem (subset_closure (by simp : (1 : ℕ) ∈ ({1, 0} : Set ℕ))) n
    rw [htop, aperySet_top]; ext s; simp
  ext n
  simp only [mem_aperySet_iff_sub, mem_closure_pair, smul_eq_mul, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨⟨x, y, rfl⟩, hsub⟩
    have hx0 : x = 0 := by
      by_contra hx
      have hle : a ≤ x * a + y * b :=
        le_trans (by simpa using Nat.mul_le_mul_right a (Nat.pos_of_ne_zero hx))
          (Nat.le_add_right _ _)
      apply hsub hle
      refine ⟨x - 1, y, ?_⟩
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
      have hxa : (x - 1) * a + a = x * a := by rw [← add_one_mul, Nat.sub_add_cancel hx1]
      omega
    subst hx0
    rw [zero_mul, zero_add] at hsub ⊢
    refine ⟨y, ?_, rfl⟩
    by_contra! hya
    have hle : a ≤ y * b := (Nat.le_mul_of_pos_right a hb).trans (Nat.mul_le_mul_right b hya)
    apply hsub hle
    refine ⟨b - 1, y - a, ?_⟩
    have hb1 : 1 ≤ b := hb
    have h2 : (b - 1) * a + a = a * b := by
      rw [mul_comm (b - 1) a, ← mul_add_one, Nat.sub_add_cancel hb1]
    have h3 : a * b + (y - a) * b = y * b := by rw [← add_mul, Nat.add_sub_cancel' hya]
    omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨0, k, by simp⟩, fun hle ⟨x, y, hxy⟩ ↦ ?_⟩
    have heq : (x + 1) * a + y * b = k * b := by rw [add_mul, one_mul]; omega
    have hmod : y * b ≡ k * b [MOD a] := by
      rw [← heq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    have hyk : y ≡ k [MOD a] := by
      rw [mul_comm y b, mul_comm k b] at hmod
      exact Nat.ModEq.cancel_left_of_coprime hab hmod
    have hle_ky : k ≤ y := by
      calc k = k % a := (Nat.mod_eq_of_lt hk).symm
        _ = y % a := hyk.symm
        _ ≤ y := Nat.mod_le y a
    have hkb : k * b ≤ y * b := Nat.mul_le_mul_right b hle_ky
    have hpos : 0 < (x + 1) * a := Nat.mul_pos (Nat.succ_pos x) ha
    omega

/-- Finset form of `aperySet_closure_pair` when
`hS : (closure ({a, b} : Set ℕ)).IsNumericalSemigroup` (i.e. when `a.Coprime b`). -/
theorem toFinset_aperySet_closure_pair {a b : ℕ} (hab : a.Coprime b) :
    ((isNumericalSemigroup_closure_pair_iff a b).mpr hab |>.finite_aperySet (n := a)).toFinset =
      (Finset.range a).image (· * b) := by
  ext n; simp [aperySet_closure_pair hab]

/-- **Sylvester's genus formula** (via `K_0`): for positive coprime integers `a, b`,
`(closure {a, b}).gapPowerSum 0 = (a - 1) * (b - 1) / 2`. -/
theorem gapPowerSum_zero_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (closure ({a, b} : Set ℕ)).gapPowerSum 0 = (a - 1) * (b - 1) / 2 := by
  have hk_pair := felSyzygyCoeff_closure_pair ha hb hab 0
  have hk_zero := felSyzygyCoeff_zero_eq_gapPowerSum_add (closure ({a, b} : Set ℕ))
    (d := ![a, b]) fun i ↦ by fin_cases i <;> assumption
  have hsum : (∑ i : Fin 2, (![a, b] i : ℚ)) = (a : ℚ) + (b : ℚ) := by
    rw [Fin.sum_univ_two]; simp
  rw [hsum] at hk_zero
  have hq : ((closure ({a, b} : Set ℕ)).gapPowerSum 0 : ℚ) =
      (((a : ℚ) - 1) * ((b : ℚ) - 1)) / 2 := by
    have heq := hk_zero.symm.trans hk_pair
    norm_num at heq; linarith
  have hmul : 2 * (closure ({a, b} : Set ℕ)).gapPowerSum 0 = (a - 1) * (b - 1) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast [ha, hb]; linarith
  omega

/-- **Sylvester's genus formula** for `numericalGenus`: for positive coprime integers `a, b`,
`(closure {a, b}).numericalGenus = (a - 1) * (b - 1) / 2`. -/
theorem numericalGenus_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) / 2 := by
  rw [← gapPowerSum_zero ((isNumericalSemigroup_closure_pair_iff a b).mpr hab),
    gapPowerSum_zero_closure_pair ha hb hab]

end TwoGeneratorAperyAndSylvester

section Witnesses

/-- Positive witness: for `⟨3, 5⟩` at `d = 3`, `aperySet = {0, 5, 10}` and its cardinality is `3`.
-/
example :
    (closure ({3, 5} : Set ℕ)).aperySet 3 = {0, 5, 10} ∧
      ((isNumericalSemigroup_closure_pair_iff 3 5).mpr
        (by decide) |>.finite_aperySet (n := 3)).toFinset.card = 3 := by
  refine ⟨?_, ((isNumericalSemigroup_closure_pair_iff 3 5).mpr
    (by decide)).card_toFinset_aperySet (subset_closure (by simp))⟩
  rw [aperySet_closure_pair (by decide)]
  ext n
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst h; interval_cases k <;> simp
  · rcases h with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩

/-- Negative witness: for `⟨3, 5⟩` at `d = 0`, `aperySet 0 = ∅` since `s + 0 = s`. -/
example : (closure ({3, 5} : Set ℕ)).aperySet 0 = ∅ := aperySet_zero

/-- Negative non-numerical witness: `⟨2, 4⟩` is not a numerical semigroup and its Apéry set
with respect to `3` is infinite. -/
example :
    ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup ∧
      ¬ ((closure ({2, 4} : Set ℕ)).aperySet 3).Finite := by
  refine ⟨(isNumericalSemigroup_closure_pair_iff 2 4).not.mpr (by decide), fun hfin ↦ ?_⟩
  have hsub : Set.range (fun k : ℕ ↦ 2 * k) ⊆ (closure ({2, 4} : Set ℕ)).aperySet 3 := by
    rintro _ ⟨k, rfl⟩
    have hmem : 2 * k ∈ closure ({2, 4} : Set ℕ) := by
      rw [show 2 * k = k • 2 by rw [smul_eq_mul, mul_comm]]
      exact nsmul_mem (subset_closure (by simp)) k
    refine mem_aperySet_iff.mpr ⟨hmem, fun s' hs' heq ↦ ?_⟩
    have heven : 2 ∣ s' := by
      clear heq
      induction hs' using closure_induction with
      | mem x hx => rcases hx with rfl | rfl <;> decide
      | zero => exact dvd_zero 2
      | add x y _ _ ihx ihy => exact dvd_add ihx ihy
    obtain ⟨m, hm⟩ := heven; rw [hm] at heq; dsimp only at heq; omega
  exact Set.infinite_range_of_injective (fun a b h ↦ by omega) (hfin.subset hsub)

/-- Concrete `K_0` witness on `⟨3, 4, 5⟩`: `K_0 = 2 + (3 + 4 + 5 - 1) / 2 = 15 / 2`. -/
example : (closure ({3, 4, 5} : Set ℕ)).felSyzygyCoeff ![3, 4, 5] 0 = 15 / 2 := by
  rw [felSyzygyCoeff_zero_eq_gapPowerSum_add _ (fun i ↦ by fin_cases i <;> decide),
    gapPowerSum_closure_three_four_five, Fin.sum_univ_three]
  norm_num

end Witnesses

end AddSubmonoid
