module

public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import PaperLib.NumberTheory.NumericalSemigroup.Quotient
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# Apéry Residue Minima, Frobenius Invariants, and Polynomial Differential Identities

This module develops the quantitative invariant theory of numerical semigroups `S : AddSubmonoid ℕ`
via their Apéry residue minima `S.aperyMin d r = sInf {s ∈ S | s ≡ r [MOD d]}` and associated
polynomial and rational-function generating invariants:
- complete API for `AddSubmonoid.aperyMin` (membership, congruence, minimality, uniqueness,
  bijection with `S.aperySet d`, coprime scaling permutation, and closure reduction);
- the gap-decomposition theorem expressing `∑ g ∉ S, f g` in terms of `S.aperyMin d r`, yielding
  the Brauer–Shockley Frobenius formula, Selmer's genus formula, Tripathi's linear gap-sum formula,
  Komatsu's arbitrary-order Bernoulli gap power-sum formula, and Shockley's generator-scaling
  formulas;
- the Apéry polynomial `AddSubmonoid.aperyPolynomial`, its rational-function decomposition
  `Φ_S(X) = (1 - X)⁻¹ - A_{S, d}(X) / (1 - X^d)` in `RatFunc K`, the weighted gap power sum
  `AddSubmonoid.gapWeightedPowerSum`, the binomial gap moment `AddSubmonoid.gapBinomialMoment`, and
  Stirling–derivative identities via both `Polynomial.derivative` and `RatFunc.derivation`/`evalAt`.

## Main declarations

- `AddSubmonoid.aperyMin`, `AddSubmonoid.aperyMin_def`, `AddSubmonoid.aperyMin_mem`,
  `AddSubmonoid.aperyMin_modEq`, `AddSubmonoid.isLeast_aperyMin`, `AddSubmonoid.aperyMin_eq_iff`,
  `AddSubmonoid.toFinset_aperySet_eq_image_aperyMin`,
  `AddSubmonoid.existsUnique_aperySet_decomp_aperyMin`, `AddSubmonoid.sum_aperyMin_mul`,
  `AddSubmonoid.sup_aperyMin_mul`, `AddSubmonoid.aperyMin_closure_insert_eq_sInf`:
  residue-class minima in `S`, Apéry-set correspondence, coprime permutation, and closure reduction.
- `AddSubmonoid.sum_numericalGaps_eq_sum_aperyMin`,
  `AddSubmonoid.numericalFrobenius_eq_sup_aperyMin`,
  `AddSubmonoid.numericalFrobenius_eq_sup_aperySet`,
  `AddSubmonoid.numericalGenus_eq_sum_aperyMin`,
  `AddSubmonoid.gapPowerSum_one_eq_sum_aperyMin`,
  `AddSubmonoid.gapPowerSum_eq_sum_bernoulli_aperyMin`,
  `AddSubmonoid.numericalFrobenius_closure_insert_image_mul`:
  gap decomposition, Brauer–Shockley, Selmer, Tripathi, Komatsu, and Shockley scaling identities.
- `AddSubmonoid.aperyPolynomial`, `AddSubmonoid.one_sub_X_mul_aperyPolynomial_add`,
  `AddSubmonoid.gapPolynomial_eq_ratFunc_sub_aperyPolynomial`,
  `AddSubmonoid.gapWeightedPowerSum`, `AddSubmonoid.gapBinomialMoment`,
  `AddSubmonoid.gapWeightedPowerSum_eq_sum_stirlingSecond`,
  `AddSubmonoid.gapPowerSum_eq_sum_stirlingSecond`,
  `AddSubmonoid.sum_aperyMin_pow_eq_sum_stirlingSecond`,
  `AddSubmonoid.factorial_mul_gapBinomialMoment_eq_eval_one_iterate_derivative`,
  `AddSubmonoid.evalAt_iterate_derivation_algebraMap`:
  Apéry polynomial, rational-function decomposition, weighted and binomial gap moments, and
  iterated-derivative Stirling identities.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace AddSubmonoid

section AperyMin

/-- Any element `s ∈ S` satisfying `s ≡ r [MOD d]` bounds `S.aperyMin d r` from above. -/
theorem aperyMin_le {S : AddSubmonoid ℕ} {d r s : ℕ} (hs : s ∈ S) (hmod : s ≡ r [MOD d]) :
    S.aperyMin d r ≤ s :=
  aperyMin_le_of_mem_of_modEq hs hmod

/-- Characterization of `S.aperyMin d r = w` via `IsLeast` for a numerical semigroup `S` and
`0 < d`. -/
theorem aperyMin_eq_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : 0 < d)
    (r w : ℕ) :
    S.aperyMin d r = w ↔ IsLeast {s ∈ S | s ≡ r [MOD d]} w :=
  ⟨fun h ↦ h ▸ isLeast_aperyMin hS hd r, fun h ↦ (isLeast_aperyMin hS hd r).unique h⟩

/-- Congruence invariance of `S.aperyMin d` in the residue argument. -/
theorem aperyMin_congr (S : AddSubmonoid ℕ) {d r₁ r₂ : ℕ} (h : r₁ ≡ r₂ [MOD d]) :
    S.aperyMin d r₁ = S.aperyMin d r₂ :=
  S.aperyMin_congr_modEq h

/-- Periodicity of `S.aperyMin d` under shifts by multiples of `d`. -/
theorem aperyMin_add_mul (S : AddSubmonoid ℕ) (d r k : ℕ) :
    S.aperyMin d (r + k * d) = S.aperyMin d r :=
  aperyMin_congr S (Nat.modEq_add_mul_modulus_iff.mpr rfl).symm

/-- For `S = ⊤` and `r < d`, `(⊤ : AddSubmonoid ℕ).aperyMin d r = r`. -/
@[simp]
theorem aperyMin_top_of_lt {d r : ℕ} (hr : r < d) :
    (⊤ : AddSubmonoid ℕ).aperyMin d r = r := by
  refine le_antisymm (aperyMin_le trivial rfl) ?_
  have hd : 0 < d := Nat.zero_lt_of_lt hr
  have hmod : (⊤ : AddSubmonoid ℕ).aperyMin d r ≡ r [MOD d] :=
    aperyMin_modEq isNumericalSemigroup_top hd r
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
  conv_lhs => rw [← hmod]
  exact Nat.mod_le _ d

/-- Comparison between `IsNumericalSemigroup.aperySetEquivFin` inverse and `aperyMin`. -/
theorem aperySetEquivFin_symm_eq_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (r : Fin d) :
    ((hS.aperySetEquivFin hd hd_pos).symm r : ℕ) = S.aperyMin d r.1 := by
  rw [IsNumericalSemigroup.aperySetEquivFin_symm_apply, aperyMin_def]

/-- For a numerical semigroup `S`, `d ∈ S`, and `0 < d`, `(hS.finite_aperySet (n := d)).toFinset`
equals the image of `Finset.range d` under `S.aperyMin d`. -/
theorem toFinset_aperySet_eq_image_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    (hS.finite_aperySet (n := d)).toFinset = (Finset.range d).image (S.aperyMin d) := by
  ext s
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hs
    refine ⟨s % d, Nat.mod_lt s hd_pos, ?_⟩
    rw [aperyMin_mod_eq]
    have hmin := (mem_aperySet_iff_isLeast hd hd_pos).mp hs
    exact (aperyMin_eq_iff hS hd_pos s s).mpr hmin
  · rintro ⟨r, _, rfl⟩
    exact aperyMin_mem_aperySet hS hd hd_pos r

/-- `S.aperyMin d` is injective on `Finset.range d` whenever `S` is a numerical semigroup and
`0 < d`. -/
theorem injOn_aperyMin_range {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : 0 < d) :
    Set.InjOn (S.aperyMin d) (Finset.range d) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have h1 := aperyMin_modEq hS hd r₁
  have h2 := aperyMin_modEq hS hd r₂
  rw [heq] at h1
  exact (h1.symm.trans h2).eq_of_lt_of_lt hr₁ hr₂

/-- Unique quotient-remainder decomposition in terms of `aperyMin`: for `d ∈ S` with `0 < d`,
every `s ∈ S` decomposes uniquely as `s = q * d + S.aperyMin d r` with `r < d`. -/
theorem existsUnique_aperySet_decomp_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) {s : ℕ} (hs : s ∈ S) :
    ∃! p : ℕ × ℕ, p.2 < d ∧ s = p.1 * d + S.aperyMin d p.2 := by
  obtain ⟨⟨q, a⟩, ⟨ha, hqa⟩, huniq⟩ := existsUnique_aperySet_decomp hd hd_pos hs
  have ha_mem : a ∈ (Finset.range d).image (S.aperyMin d) := by
    rw [← toFinset_aperySet_eq_image_aperyMin hS hd hd_pos, Set.Finite.mem_toFinset]
    exact ha
  obtain ⟨r, hr_mem, har⟩ := Finset.mem_image.mp ha_mem
  rw [Finset.mem_range] at hr_mem
  refine ⟨(q, r), ⟨hr_mem, by simpa [har] using hqa⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hr', hqr'⟩
  have ha' : S.aperyMin d r' ∈ S.aperySet d := aperyMin_mem_aperySet hS hd hd_pos r'
  have hp_eq := huniq (q', S.aperyMin d r') ⟨ha', hqr'⟩
  have hq_eq : q' = q := congrArg Prod.fst hp_eq
  have ha_eq : S.aperyMin d r' = a := congrArg Prod.snd hp_eq
  have hr_eq : r' = r :=
    injOn_aperyMin_range hS hd_pos (Finset.mem_range.mpr hr') (Finset.mem_range.mpr hr_mem)
      (ha_eq.trans har.symm)
  exact Prod.ext hq_eq hr_eq

private lemma image_mul_mod_range_eq {d k : ℕ} (hd : 0 < d) (hk : d.Coprime k) :
    (Finset.range d).image (fun r ↦ (k * r) % d) = Finset.range d := by
  have hsub : (Finset.range d).image (fun r ↦ (k * r) % d) ⊆ Finset.range d := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hinj : Set.InjOn (fun r ↦ (k * r) % d) (Finset.range d) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hmod : k * r₁ ≡ k * r₂ [MOD d] := heq
    exact (Nat.ModEq.cancel_left_of_coprime hk hmod).eq_of_lt_of_lt hr₁ hr₂
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])

/-- Residue permutation under coprime scaling for sums over `Finset.range d`. -/
theorem sum_aperyMin_mul (S : AddSubmonoid ℕ) {d k : ℕ}
    (hd : 0 < d) (hk : d.Coprime k) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.range d, f (S.aperyMin d (k * r)) =
      ∑ r ∈ Finset.range d, f (S.aperyMin d r) := by
  have hinj : Set.InjOn (fun r ↦ (k * r) % d) (Finset.range d) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    exact (Nat.ModEq.cancel_left_of_coprime hk heq).eq_of_lt_of_lt hr₁ hr₂
  calc
    ∑ r ∈ Finset.range d, f (S.aperyMin d (k * r))
      = ∑ r ∈ Finset.range d, f (S.aperyMin d ((k * r) % d)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [aperyMin_mod_eq]
    _ = ∑ r ∈ (Finset.range d).image (fun r ↦ (k * r) % d), f (S.aperyMin d r) := by
        rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hinj hr₁ hr₂ h)]
    _ = ∑ r ∈ Finset.range d, f (S.aperyMin d r) := by
        rw [image_mul_mod_range_eq hd hk]

/-- Residue permutation under coprime scaling for suprema over `Finset.range d`. -/
theorem sup_aperyMin_mul (S : AddSubmonoid ℕ) {d k : ℕ}
    (hd : 0 < d) (hk : d.Coprime k) :
    (Finset.range d).sup (fun r ↦ S.aperyMin d (k * r)) =
      (Finset.range d).sup (S.aperyMin d) := by
  calc
    (Finset.range d).sup (fun r ↦ S.aperyMin d (k * r))
      = (Finset.range d).sup (fun r ↦ S.aperyMin d ((k * r) % d)) := by
        refine Finset.sup_congr rfl fun r _ ↦ ?_
        rw [aperyMin_mod_eq]
    _ = ((Finset.range d).image (fun r ↦ (k * r) % d)).sup (S.aperyMin d) := by
        rw [Finset.sup_image]; rfl
    _ = (Finset.range d).sup (S.aperyMin d) := by
        rw [image_mul_mod_range_eq hd hk]

private lemma exists_mul_add_closure_of_mem_closure_insert {a : ℕ} {B : Set ℕ} {s : ℕ}
    (hs : s ∈ closure (insert a B)) :
    ∃ k : ℕ, ∃ b ∈ closure B, s = k * a + b := by
  induction hs using closure_induction with
  | mem x hx =>
    rcases hx with rfl | hxB
    · exact ⟨1, 0, zero_mem _, by simp⟩
    · exact ⟨0, x, subset_closure hxB, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨k₁, b₁, hb₁, rfl⟩ := ihx
    obtain ⟨k₂, b₂, hb₂, rfl⟩ := ihy
    exact ⟨k₁ + k₂, b₁ + b₂, add_mem hb₁ hb₂, by ring⟩

private lemma aperyMin_closure_insert_mem_closure {a : ℕ} (ha : 0 < a) {B : Set ℕ}
    (hS : (closure (insert a B)).IsNumericalSemigroup) (r : ℕ) :
    (closure (insert a B)).aperyMin a r ∈ closure B := by
  have hw_mem := aperyMin_mem hS ha r
  have hw_mod := aperyMin_modEq hS ha r
  obtain ⟨k, b, hbB, hwb⟩ := exists_mul_add_closure_of_mem_closure_insert hw_mem
  have hb_in : b ∈ closure (insert a B) := closure_mono (Set.subset_insert a B) hbB
  have hb_mod : b ≡ r [MOD a] := by
    have h1 : b ≡ k * a + b [MOD a] := by
      simp [Nat.ModEq]
    rw [← hwb] at h1
    exact h1.trans hw_mod
  have hle : (closure (insert a B)).aperyMin a r ≤ b := aperyMin_le hb_in hb_mod
  have hwb_eq : (closure (insert a B)).aperyMin a r = b := by omega
  rwa [hwb_eq]

/-- For `0 < a` and a numerical semigroup `closure (insert a B)`, every residue class modulo `a`
meets `closure B`. -/
theorem aperyMin_closure_insert_nonempty {a : ℕ} (ha : 0 < a) {B : Set ℕ}
    (hS : (closure (insert a B)).IsNumericalSemigroup) (r : ℕ) :
    {s ∈ closure B | s ≡ r [MOD a]}.Nonempty :=
  ⟨(closure (insert a B)).aperyMin a r,
    aperyMin_closure_insert_mem_closure ha hS r, aperyMin_modEq hS ha r⟩

/-- `IsLeast` characterization of `(closure (insert a B)).aperyMin a r` inside `closure B`. -/
theorem isLeast_aperyMin_closure_insert {a : ℕ} (ha : 0 < a) {B : Set ℕ}
    (hS : (closure (insert a B)).IsNumericalSemigroup) (r : ℕ) :
    IsLeast {s ∈ closure B | s ≡ r [MOD a]} ((closure (insert a B)).aperyMin a r) := by
  refine ⟨⟨aperyMin_closure_insert_mem_closure ha hS r, aperyMin_modEq hS ha r⟩, ?_⟩
  rintro s ⟨hsB, hsmod⟩
  exact aperyMin_le (closure_mono (Set.subset_insert a B) hsB) hsmod

/-- Reduction of `(closure (insert a B)).aperyMin a r` to `sInf {s ∈ closure B | s ≡ r [MOD a]}`.
-/
theorem aperyMin_closure_insert_eq_sInf {a : ℕ} (ha : 0 < a) {B : Set ℕ}
    (hS : (closure (insert a B)).IsNumericalSemigroup) (r : ℕ) :
    (closure (insert a B)).aperyMin a r = sInf {s ∈ closure B | s ≡ r [MOD a]} :=
  (isLeast_aperyMin_closure_insert ha hS r).csInf_eq.symm

end AperyMin

section FrobeniusAndPowerSums

private lemma range_eq_insert_Ico {d : ℕ} (hd : 0 < d) :
    Finset.range d = insert 0 (Finset.Ico 1 d) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
  omega

private lemma mem_iff_aperyMin_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : d ∈ S) (hd_pos : 0 < d) {q r : ℕ} :
    q * d + r ∈ S ↔ S.aperyMin d r ≤ q * d + r := by
  constructor
  · intro hmem
    refine aperyMin_le hmem ?_
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  · intro hle
    have hmod_w := aperyMin_modEq hS hd_pos r
    have hmod_qr : q * d + r ≡ r [MOD d] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    have hdvd : d ∣ q * d + r - S.aperyMin d r :=
      (Nat.modEq_iff_dvd' hle).mp (hmod_w.trans hmod_qr.symm)
    obtain ⟨k, hk⟩ := hdvd
    have heq : q * d + r = S.aperyMin d r + k * d := by
      rw [mul_comm k d, ← hk, Nat.add_sub_cancel' hle]
    rw [heq]
    exact S.add_mem (aperyMin_mem hS hd_pos r) (S.nsmul_mem hd k)

private lemma aperyMin_eq_div_mul_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd_pos : 0 < d) {r : ℕ} (hr : r < d) :
    S.aperyMin d r = (S.aperyMin d r / d) * d + r := by
  have hmod : S.aperyMin d r % d = r := by
    have h := aperyMin_modEq hS hd_pos r
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
  have hdiv := Nat.div_add_mod (S.aperyMin d r) d
  rw [mul_comm, hmod] at hdiv
  exact hdiv.symm

private lemma notMem_iff_lt_aperyMin_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) {q r : ℕ} (hr : r < d) :
    q * d + r ∉ S ↔ q < S.aperyMin d r / d := by
  have hw := aperyMin_eq_div_mul_add hS hd_pos hr
  rw [mem_iff_aperyMin_le hS hd hd_pos, not_le]
  constructor
  · intro hlt
    by_contra! hge
    have hle : S.aperyMin d r ≤ q * d + r := by
      rw [hw]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right d hge) r
    omega
  · intro hlt
    rw [hw]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt hd_pos) r

/-- **Gap-decomposition formula**: for a numerical semigroup `S` and positive `d ∈ S`, summing any
function `f` over the gaps of `S` decomposes along residue classes modulo `d` as
`∑ r ∈ range d, ∑ q ∈ range (S.aperyMin d r / d), f (q * d + r)`. -/
theorem sum_numericalGaps_eq_sum_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ g ∈ hS.finite_numericalGaps.toFinset, f g =
      ∑ r ∈ Finset.range d, ∑ q ∈ Finset.range (S.aperyMin d r / d), f (q * d + r) := by
  trans ∑ p ∈ (Finset.range d).sigma (fun r ↦ Finset.range (S.aperyMin d r / d)),
      f (p.2 * d + p.1)
  swap
  · rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun g _ ↦ ⟨g % d, g / d⟩) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Set.Finite.mem_toFinset, mem_numericalGaps] at hg
    have hr : g % d < d := Nat.mod_lt g hd_pos
    have hdiv : g / d * d + g % d = g := by
      rw [mul_comm (g / d) d, Nat.div_add_mod]
    have hnot : g / d * d + g % d ∉ S := hdiv.symm ▸ hg
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    exact ⟨hr, (notMem_iff_lt_aperyMin_div hS hd hd_pos hr).mp hnot⟩
  · intro g₁ _ g₂ _ heq
    have hmod : g₁ % d = g₂ % d := congrArg Sigma.fst heq
    have hdiv : g₁ / d = g₂ / d := congrArg Sigma.snd heq
    rw [← Nat.div_add_mod g₁ d, ← Nat.div_add_mod g₂ d, hdiv, hmod]
  · rintro ⟨r, q⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hmem
    rcases hmem with ⟨hr, hq⟩
    refine ⟨q * d + r, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, mem_numericalGaps]
      exact (notMem_iff_lt_aperyMin_div hS hd hd_pos hr).mpr hq
    · have hmod : (q * d + r) % d = r := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      have hdiv : (q * d + r) / d = q := by
        rw [mul_comm q d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hr, add_zero]
      exact Sigma.ext hmod (heq_of_eq hdiv)
  · intro g _
    have hdiv : g / d * d + g % d = g := by
      rw [mul_comm (g / d) d, Nat.div_add_mod]
    simp [hdiv]

/-- **Brauer–Shockley Frobenius formula**: for any numerical semigroup `S` and positive `d ∈ S`,
`S.numericalFrobenius = ((Finset.range d).sup (S.aperyMin d) : ℤ) - d`. -/
theorem numericalFrobenius_eq_sup_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius = (((Finset.range d).sup (S.aperyMin d) : ℕ) : ℤ) - (d : ℤ) := by
  by_cases htop : S = ⊤
  · subst htop
    have hsup : (Finset.range d).sup ((⊤ : AddSubmonoid ℕ).aperyMin d) = d - 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [aperyMin_top_of_lt hr]
        omega
      · have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
        calc
          d - 1 = (⊤ : AddSubmonoid ℕ).aperyMin d (d - 1) :=
            (aperyMin_top_of_lt (by omega)).symm
          _ ≤ (Finset.range d).sup ((⊤ : AddSubmonoid ℕ).aperyMin d) := Finset.le_sup hmem
    rw [numericalFrobenius_top, hsup, Int.ofNat_sub hd_pos]
    push_cast
    ring
  · have hd_ge : 2 ≤ d := by
      by_contra! hd1
      have hd_eq : d = 1 := by omega
      subst hd_eq
      exact htop (top_unique fun n _ ↦ by simpa using S.nsmul_mem hd n)
    set M := (Finset.range d).sup (S.aperyMin d)
    have hM_ge : d + 1 ≤ M := by
      have h1_not : 1 ∉ S := fun h1 ↦
        htop (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1 n)
      have hw1_mem := aperyMin_mem hS hd_pos 1
      have hw1_eq := aperyMin_eq_div_mul_add hS hd_pos (by omega : 1 < d)
      have hw1_div : 1 ≤ S.aperyMin d 1 / d := by
        by_contra! h0
        have hdiv0 : S.aperyMin d 1 / d = 0 := Nat.lt_one_iff.mp h0
        rw [hdiv0, zero_mul, zero_add] at hw1_eq
        exact h1_not (hw1_eq ▸ hw1_mem)
      have hle_M : S.aperyMin d 1 ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      calc
        d + 1 = 1 * d + 1 := by ring
        _ ≤ (S.aperyMin d 1 / d) * d + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right d hw1_div) 1
        _ = S.aperyMin d 1 := hw1_eq.symm
        _ ≤ M := hle_M
    have hM_att : ∃ r ∈ Finset.range d, S.aperyMin d r = M := by
      have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
      obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range d) hne (S.aperyMin d)
      exact ⟨r, hr, hmax.symm⟩
    obtain ⟨r₀, _, hr₀_eq⟩ := hM_att
    have hfrob : S.numericalFrobenius = ((M - d : ℕ) : ℤ) := by
      rw [numericalFrobenius_eq_natCast_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · have hap : M ∈ S.aperySet d := hr₀_eq ▸ aperyMin_mem_aperySet hS hd hd_pos r₀
        exact (mem_aperySet_iff_sub.mp hap).2 (by omega)
      · by_contra hk_not
        set r := k % d
        have hr_lt : r < d := Nat.mod_lt k hd_pos
        have hdiv_k : (k / d) * d + r = k := by
          rw [mul_comm (k / d) d, Nat.div_add_mod]
        have hlt_w : k < S.aperyMin d r := by
          rw [← hdiv_k, mem_iff_aperyMin_le hS hd hd_pos, not_le] at hk_not
          rwa [hdiv_k] at hk_not
        have hmod : k ≡ S.aperyMin d r [MOD d] :=
          (Nat.mod_modEq k d).symm.trans (aperyMin_modEq hS hd_pos r).symm
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt_w.le).mp hmod
        have ht_pos : 1 ≤ t := by
          by_contra! ht0
          have ht_eq : t = 0 := Nat.lt_one_iff.mp ht0
          rw [ht_eq, mul_zero] at ht
          omega
        have hle_M : S.aperyMin d r ≤ M := Finset.le_sup (Finset.mem_range.mpr hr_lt)
        have hkd : k + d ≤ S.aperyMin d r := by
          have hdt : d ≤ d * t := Nat.le_mul_of_pos_right d ht_pos
          omega
        omega
    rw [hfrob, Int.ofNat_sub (by omega)]

/-- Brauer–Shockley Frobenius formula over positive residues `Finset.Ico 1 d` (including `d = 1`,
where the empty supremum in `ℕ` is `0` and `0 - 1 = -1`). -/
theorem numericalFrobenius_eq_sup_Ico_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius = (((Finset.Ico 1 d).sup (S.aperyMin d) : ℕ) : ℤ) - (d : ℤ) := by
  rw [numericalFrobenius_eq_sup_aperyMin hS hd hd_pos, range_eq_insert_Ico hd_pos,
    Finset.sup_insert, aperyMin_zero_right, Nat.zero_max]

/-- Brauer–Shockley Frobenius formula directly in terms of `S.aperySet d`. -/
theorem numericalFrobenius_eq_sup_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.numericalFrobenius =
      (((hS.finite_aperySet (n := d)).toFinset.sup id : ℕ) : ℤ) - (d : ℤ) := by
  rw [numericalFrobenius_eq_sup_aperyMin hS hd hd_pos,
    toFinset_aperySet_eq_image_aperyMin hS hd hd_pos, Finset.sup_image, Function.id_comp]

/-- **Selmer's genus formula**: for any numerical semigroup `S` and positive `d ∈ S`,
`S.numericalGenus = (∑ r ∈ range d, S.aperyMin d r) / d - (d - 1) / 2` in `ℚ`. -/
theorem numericalGenus_eq_sum_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : d ∈ S) (hd_pos : 0 < d) :
    (S.numericalGenus : ℚ) =
      (∑ r ∈ Finset.range d, (S.aperyMin d r : ℚ)) / (d : ℚ) - ((d : ℚ) - 1) / 2 := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hgenus : (S.numericalGenus : ℚ) =
      ∑ r ∈ Finset.range d, ((S.aperyMin d r / d : ℕ) : ℚ) := by
    rw [numericalGenus_def, Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    simp_rw [Nat.cast_one]
    rw [sum_numericalGaps_eq_sum_aperyMin hS hd hd_pos (fun _ ↦ (1 : ℚ))]
    simp
  have hsum_w : ∑ r ∈ Finset.range d, (S.aperyMin d r : ℚ) =
      (d : ℚ) * (∑ r ∈ Finset.range d, ((S.aperyMin d r / d : ℕ) : ℚ)) +
        ∑ r ∈ Finset.range d, (r : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hw := aperyMin_eq_div_mul_add hS hd_pos (Finset.mem_range.mp hr)
    have hq := congrArg (Nat.cast : ℕ → ℚ) hw
    push_cast at hq
    linarith
  have hsum_r : ∑ r ∈ Finset.range d, (r : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
    have hid := congrArg (Nat.cast : ℕ → ℚ) (Finset.sum_range_id_mul_two d)
    push_cast [hd_pos] at hid
    linarith
  rw [hgenus, hsum_w, hsum_r]
  field_simp [hd0]
  ring

/-- Selmer's genus formula summed over positive residues `Finset.Ico 1 d`. -/
theorem numericalGenus_eq_sum_Ico_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    (S.numericalGenus : ℚ) =
      (∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ)) / (d : ℚ) - ((d : ℚ) - 1) / 2 := by
  rw [numericalGenus_eq_sum_aperyMin hS hd hd_pos, range_eq_insert_Ico hd_pos,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d), aperyMin_zero_right, Nat.cast_zero,
    zero_add]

/-- **Komatsu's arbitrary-order Bernoulli gap power-sum formula**: for any numerical semigroup `S`,
positive `d ∈ S`, and `μ : ℕ`, `G_μ(S)` is expressed explicitly in terms of Bernoulli numbers and
the power sums `∑ r ∈ Ico 1 d, (S.aperyMin d r)^(μ + 1 - k)`. -/
theorem gapPowerSum_eq_sum_bernoulli_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (μ : ℕ) :
    (S.gapPowerSum μ : ℚ) =
      ((μ + 1 : ℚ)⁻¹) * ∑ k ∈ Finset.range (μ + 1),
        (((μ + 1).choose k : ℚ) * bernoulli k * (d : ℚ) ^ ((k : ℤ) - 1) *
          ∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ (μ + 1 - k)) +
        bernoulli (μ + 1) / (μ + 1 : ℚ) * ((d : ℚ) ^ (μ + 1) - 1) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hmu0 : (μ + 1 : ℚ) ≠ 0 := by positivity
  have hgap : (S.gapPowerSum μ : ℚ) =
      ∑ r ∈ Finset.Ico 1 d, ∑ q ∈ Finset.range (S.aperyMin d r / d),
        ((q : ℚ) * d + r) ^ μ := by
    rw [gapPowerSum_eq_sum hS, Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    rw [sum_numericalGaps_eq_sum_aperyMin hS hd hd_pos (fun g ↦ (g : ℚ) ^ μ),
      range_eq_insert_Ico hd_pos, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d),
      aperyMin_zero_right]
    simp
  have hinner : ∀ r ∈ Finset.Ico 1 d,
      ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) * d + r) ^ μ =
        ((μ + 1 : ℚ)⁻¹) * (d : ℚ) ^ μ *
          ((Polynomial.bernoulli (μ + 1)).eval ((S.aperyMin d r : ℚ) / d) -
            (Polynomial.bernoulli (μ + 1)).eval ((r : ℚ) / d)) := by
    intro r hr
    have hr_lt : r < d := (Finset.mem_Ico.mp hr).2
    have hscale : ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) * d + r) ^ μ =
        (d : ℚ) ^ μ *
          ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) + (r : ℚ) / d) ^ μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show (q : ℚ) * d + r = d * ((q : ℚ) + (r : ℚ) / d) by field_simp [hd0], mul_pow]
    have htel : (μ + 1 : ℚ) *
        ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) + (r : ℚ) / d) ^ μ =
        (Polynomial.bernoulli (μ + 1)).eval ((S.aperyMin d r : ℚ) / d) -
          (Polynomial.bernoulli (μ + 1)).eval ((r : ℚ) / d) := by
      rw [Finset.mul_sum]
      have hdiff : ∀ q : ℕ, (μ + 1 : ℚ) * ((q : ℚ) + (r : ℚ) / d) ^ μ =
          (Polynomial.bernoulli (μ + 1)).eval (((q + 1 : ℕ) : ℚ) + (r : ℚ) / d) -
            (Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (r : ℚ) / d) := by
        intro q
        have hq1 : ((q + 1 : ℕ) : ℚ) + (r : ℚ) / d = 1 + ((q : ℚ) + (r : ℚ) / d) := by
          push_cast; ring
        rw [hq1, Polynomial.bernoulli_eval_one_add]
        simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
        ring
      simp_rw [hdiff]
      rw [Finset.sum_range_sub (fun q ↦ (Polynomial.bernoulli (μ + 1)).eval
        ((q : ℚ) + (r : ℚ) / d))]
      have hw : (((S.aperyMin d r / d : ℕ) : ℚ) + (r : ℚ) / d) = (S.aperyMin d r : ℚ) / d := by
        have hnat := congrArg (Nat.cast : ℕ → ℚ) (aperyMin_eq_div_mul_add hS hd_pos hr_lt)
        push_cast at hnat
        field_simp [hd0]
        linarith
      rw [hw, Nat.cast_zero, zero_add]
    rw [hscale, ← htel]
    rw [show (d : ℚ) ^ μ * ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) + (r : ℚ) / d) ^ μ =
      ((μ + 1 : ℚ)⁻¹) * (d : ℚ) ^ μ * ((μ + 1 : ℚ) *
        ∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) + (r : ℚ) / d) ^ μ) by
      have : ((μ + 1 : ℚ)⁻¹) * (μ + 1 : ℚ) = 1 := inv_mul_cancel₀ hmu0
      linear_combination (d : ℚ) ^ μ *
        (∑ q ∈ Finset.range (S.aperyMin d r / d), ((q : ℚ) + (r : ℚ) / d) ^ μ) * this.symm]
  have hbern_eval : ∀ x : ℚ,
      (Polynomial.bernoulli (μ + 1)).eval x =
        (∑ k ∈ Finset.range (μ + 1),
          ((μ + 1).choose k : ℚ) * bernoulli k * x ^ (μ + 1 - k)) + bernoulli (μ + 1) := by
    intro x
    rw [Polynomial.bernoulli_def (μ + 1)]
    have hev : (∑ i ∈ Finset.range (μ + 2),
        Polynomial.monomial i (bernoulli (μ + 1 - i) * ((μ + 1).choose i : ℚ))).eval x =
        ∑ i ∈ Finset.range (μ + 2),
          bernoulli (μ + 1 - i) * ((μ + 1).choose i : ℚ) * x ^ i := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.eval_monomial]
    rw [hev, ← Finset.sum_range_reflect]
    have hcong : ∑ j ∈ Finset.range (μ + 2),
        bernoulli (μ + 1 - (μ + 2 - 1 - j)) * ((μ + 1).choose (μ + 2 - 1 - j) : ℚ) *
          x ^ (μ + 2 - 1 - j) =
        ∑ k ∈ Finset.range (μ + 2),
          ((μ + 1).choose k : ℚ) * bernoulli k * x ^ (μ + 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ μ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show μ + 2 - 1 - k = μ + 1 - k by omega, Nat.sub_sub_self hk_le,
        Nat.choose_symm hk_le]
      ring
    rw [hcong, Finset.sum_range_succ]
    simp
  have hraabe : ∑ r ∈ Finset.Ico 1 d, (Polynomial.bernoulli (μ + 1)).eval ((r : ℚ) / d) =
      ((d : ℚ) ^ (1 - ((μ + 1 : ℕ) : ℤ)) - 1) * bernoulli (μ + 1) := by
    have hrab := Polynomial.bernoulli_eval_raabe (μ + 1) d hd_pos 0
    simp only [zero_add, mul_zero, Polynomial.bernoulli_eval_zero] at hrab
    rw [range_eq_insert_Ico hd_pos, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d),
      Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hrab
    linarith
  rw [hgap, Finset.sum_congr rfl hinner]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hraabe]
  have hsum_w :
      ∑ r ∈ Finset.Ico 1 d,
          (Polynomial.bernoulli (μ + 1)).eval ((S.aperyMin d r : ℚ) / d) =
        (∑ k ∈ Finset.range (μ + 1),
          ((μ + 1).choose k : ℚ) * bernoulli k *
            ∑ r ∈ Finset.Ico 1 d, ((S.aperyMin d r : ℚ) / d) ^ (μ + 1 - k)) +
          ((d : ℚ) - 1) * bernoulli (μ + 1) := by
    simp_rw [hbern_eval, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    · rw [Nat.cast_sub hd_pos, Nat.cast_one]
  rw [hsum_w]
  have hpow_zpow : ∀ k ∈ Finset.range (μ + 1),
      ((d : ℚ) ^ μ * (((μ + 1).choose k : ℚ) * bernoulli k *
          ∑ r ∈ Finset.Ico 1 d, ((S.aperyMin d r : ℚ) / d) ^ (μ + 1 - k))) =
        ((μ + 1).choose k : ℚ) * bernoulli k * (d : ℚ) ^ ((k : ℤ) - 1) *
          ∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ (μ + 1 - k) := by
    intro k hk
    have hk_le : k ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiv_pow : ∀ r : ℕ, ((S.aperyMin d r : ℚ) / d) ^ (μ + 1 - k) =
        (S.aperyMin d r : ℚ) ^ (μ + 1 - k) / (d : ℚ) ^ (μ + 1 - k) := fun r ↦ div_pow _ _ _
    simp_rw [hdiv_pow, ← Finset.sum_div]
    have hdz : (d : ℚ) ^ μ / (d : ℚ) ^ (μ + 1 - k) = (d : ℚ) ^ ((k : ℤ) - 1) := by
      rw [← zpow_natCast (d : ℚ) μ, ← zpow_natCast (d : ℚ) (μ + 1 - k), ← zpow_sub₀ hd0,
        show (μ : ℤ) - ↑(μ + 1 - k) = ↑k - 1 by omega]
    rw [show (d : ℚ) ^ μ * (((μ + 1).choose k : ℚ) * bernoulli k *
        ((∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ (μ + 1 - k)) /
          (d : ℚ) ^ (μ + 1 - k))) =
        ((μ + 1).choose k : ℚ) * bernoulli k * ((d : ℚ) ^ μ / (d : ℚ) ^ (μ + 1 - k)) *
          ∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ (μ + 1 - k) by ring, hdz]
  have hd_cancel : (d : ℚ) ^ μ * (d : ℚ) ^ (1 - ((μ + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast (d : ℚ) μ, ← zpow_add₀ hd0,
      show (μ : ℤ) + (1 - ((μ + 1 : ℕ) : ℤ)) = 0 by omega, zpow_zero]
  set S_A := ∑ k ∈ Finset.range (μ + 1),
    ((μ + 1).choose k : ℚ) * bernoulli k *
      ∑ r ∈ Finset.Ico 1 d, ((S.aperyMin d r : ℚ) / d) ^ (μ + 1 - k)
  have hS_A : (d : ℚ) ^ μ * S_A = ∑ k ∈ Finset.range (μ + 1),
      ((μ + 1).choose k : ℚ) * bernoulli k * (d : ℚ) ^ ((k : ℤ) - 1) *
        ∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ (μ + 1 - k) := by
    dsimp only [S_A]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hpow_zpow
  linear_combination ((μ + 1 : ℚ)⁻¹) * hS_A +
    ((μ + 1 : ℚ)⁻¹) * bernoulli (μ + 1) * hd_cancel.symm +
    (bernoulli (μ + 1) / (μ + 1 : ℚ) * (pow_succ (d : ℚ) μ).symm)

/-- **Tripathi's linear gap power-sum formula** over `Finset.Ico 1 d`. -/
theorem gapPowerSum_one_eq_sum_Ico_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    (S.gapPowerSum 1 : ℚ) =
      (∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ) ^ 2) / (2 * (d : ℚ)) -
        (∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : ℚ)) / 2 + ((d : ℚ) ^ 2 - 1) / 12 := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hk := gapPowerSum_eq_sum_bernoulli_aperyMin hS hd hd_pos 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hk
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two] at hk
  rw [hk]
  field_simp [hd0]
  ring

/-- **Tripathi's linear gap power-sum formula** over `Finset.range d`:
`G_1(S) = (∑ r ∈ range d, w_r^2) / (2 * d) - (∑ r ∈ range d, w_r) / 2 + (d^2 - 1) / 12`. -/
theorem gapPowerSum_one_eq_sum_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    (S.gapPowerSum 1 : ℚ) =
      (∑ r ∈ Finset.range d, (S.aperyMin d r : ℚ) ^ 2) / (2 * (d : ℚ)) -
        (∑ r ∈ Finset.range d, (S.aperyMin d r : ℚ)) / 2 + ((d : ℚ) ^ 2 - 1) / 12 := by
  rw [gapPowerSum_one_eq_sum_Ico_aperyMin hS hd hd_pos, range_eq_insert_Ico hd_pos,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d),
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d), aperyMin_zero_right]
  simp

/-- **Shockley scaling (numerical semigroup preservation)**: when `a` and `d` are coprime,
`closure (insert a ((d * ·) '' B))` is a numerical semigroup if and only if
`closure (insert a B)` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_insert_image_mul_iff {a d : ℕ} (had : a.Coprime d)
    (B : Set ℕ) :
    (closure (insert a ((d * ·) '' B))).IsNumericalSemigroup ↔
      (closure (insert a B)).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_closure_iff, isNumericalSemigroup_closure_iff]
  set g₁ := Nat.setGcd (insert a ((d * ·) '' B))
  set g₂ := Nat.setGcd (insert a B)
  have hg_eq : g₁ = g₂ := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
      rcases hx with rfl | hxB
      · exact Nat.setGcd_dvd_of_mem (Set.mem_insert x _)
      · have hdvd_prod : g₁ ∣ d * x :=
          Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a ⟨x, hxB, rfl⟩)
        have hcop : g₁.Coprime d :=
          had.coprime_dvd_left (Nat.setGcd_dvd_of_mem (Set.mem_insert a _))
        exact hcop.dvd_of_dvd_mul_left hdvd_prod
    · refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
      rcases hx with rfl | ⟨b, hbB, rfl⟩
      · exact Nat.setGcd_dvd_of_mem (Set.mem_insert x _)
      · exact dvd_mul_of_dvd_right (Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a hbB)) d
  rw [hg_eq]

private lemma mem_closure_image_mul_iff {d : ℕ} {B : Set ℕ} {s : ℕ} :
    s ∈ closure ((d * ·) '' B) ↔ ∃ t ∈ closure B, s = d * t := by
  constructor
  · intro hs
    induction hs using closure_induction with
    | mem x hx =>
      obtain ⟨b, hbB, rfl⟩ := hx
      exact ⟨b, subset_closure hbB, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨t₁, ht₁, rfl⟩ := ihx
      obtain ⟨t₂, ht₂, rfl⟩ := ihy
      exact ⟨t₁ + t₂, add_mem ht₁ ht₂, by ring⟩
  · rintro ⟨t, ht, rfl⟩
    induction ht using closure_induction with
    | mem b hb => exact subset_closure ⟨b, hb, rfl⟩
    | zero => simp [zero_mem]
    | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact add_mem ihx ihy

/-- **Shockley scaling (`aperyMin`)**: for positive `a` with `a.Coprime d` and
`closure (insert a B)` a numerical semigroup,
`(closure (insert a ((d * ·) '' B))).aperyMin a (d * r) = d * (closure (insert a B)).aperyMin a r`.
-/
theorem aperyMin_closure_insert_image_mul {a d : ℕ} (ha : 0 < a) (had : a.Coprime d)
    {B : Set ℕ} (hS : (closure (insert a B)).IsNumericalSemigroup) (r : ℕ) :
    (closure (insert a ((d * ·) '' B))).aperyMin a (d * r) =
      d * (closure (insert a B)).aperyMin a r := by
  have hS' : (closure (insert a ((d * ·) '' B))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_insert_image_mul_iff had B).mpr hS
  have hmin := isLeast_aperyMin_closure_insert ha hS r
  have hmin' := isLeast_aperyMin_closure_insert ha hS' (d * r)
  have hleast : IsLeast {s ∈ closure ((d * ·) '' B) | s ≡ d * r [MOD a]}
      (d * (closure (insert a B)).aperyMin a r) := by
    refine ⟨⟨mem_closure_image_mul_iff.mpr ⟨_, hmin.1.1, rfl⟩, hmin.1.2.mul_left d⟩, ?_⟩
    rintro s ⟨hs, hsmod⟩
    obtain ⟨t, htB, rfl⟩ := mem_closure_image_mul_iff.mp hs
    have htmod : t ≡ r [MOD a] := Nat.ModEq.cancel_left_of_coprime had hsmod
    exact Nat.mul_le_mul_left d (hmin.2 ⟨htB, htmod⟩)
  exact hmin'.unique hleast

/-- **Shockley scaling (Frobenius number)**: for `a.Coprime d` and `closure (insert a B)` a
numerical semigroup, `F(⟨a, d * B⟩) = d * F(⟨a, B⟩) + (d - 1) * a`. -/
theorem numericalFrobenius_closure_insert_image_mul {a d : ℕ} (had : a.Coprime d)
    {B : Set ℕ} (hS : (closure (insert a B)).IsNumericalSemigroup) :
    (closure (insert a ((d * ·) '' B))).numericalFrobenius =
      (d : ℤ) * (closure (insert a B)).numericalFrobenius + ((d : ℤ) - 1) * (a : ℤ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hd1 : d = 1 := by simpa using had
    subst hd1
    simp
  · have hS' : (closure (insert a ((d * ·) '' B))).IsNumericalSemigroup :=
      (isNumericalSemigroup_closure_insert_image_mul_iff had B).mpr hS
    have ha_mem : a ∈ closure (insert a B) := subset_closure (Set.mem_insert a B)
    have ha_mem' : a ∈ closure (insert a ((d * ·) '' B)) :=
      subset_closure (Set.mem_insert a _)
    rw [numericalFrobenius_eq_sup_aperyMin hS' ha_mem' ha,
      numericalFrobenius_eq_sup_aperyMin hS ha_mem ha,
      ← sup_aperyMin_mul _ ha had]
    have hsup_mul :
        (Finset.range a).sup (fun r ↦ (closure (insert a ((d * ·) '' B))).aperyMin a (d * r)) =
          d * (Finset.range a).sup ((closure (insert a B)).aperyMin a) := by
      have hcongr :
          (Finset.range a).sup (fun r ↦ (closure (insert a ((d * ·) '' B))).aperyMin a (d * r)) =
            (Finset.range a).sup (fun r ↦ d * (closure (insert a B)).aperyMin a r) :=
        Finset.sup_congr rfl fun r _ ↦ aperyMin_closure_insert_image_mul ha had hS r
      rw [hcongr]
      exact (Finset.apply_sup_eq_sup_comp (d * ·)
        (fun x y ↦ Monotone.map_sup (fun _ _ h ↦ Nat.mul_le_mul_left d h) x y)
        (mul_zero d)).symm
    rw [hsup_mul]
    push_cast
    ring

end FrobeniusAndPowerSums

section AperyPolynomialAndMoments

/-- The Apéry polynomial `A_{S, d}(X) = ∑_{s ∈ Ap(S, d)} X^s` of a numerical semigroup `S` with
respect to `d : ℕ`, guarded to `0` when `S` is not a numerical semigroup. -/
noncomputable def aperyPolynomial (S : AddSubmonoid ℕ) (R : Type*) [Semiring R] (d : ℕ) :
    Polynomial R :=
  by classical exact
    if h : S.IsNumericalSemigroup then
      ∑ s ∈ (h.finite_aperySet (n := d)).toFinset, Polynomial.X ^ s
    else 0

/-- Unfolding `AddSubmonoid.aperyPolynomial` when `S` is a numerical semigroup. -/
theorem aperyPolynomial_of_isNumericalSemigroup (R : Type*) [Semiring R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (d : ℕ) :
    S.aperyPolynomial R d = ∑ s ∈ (hS.finite_aperySet (n := d)).toFinset, Polynomial.X ^ s := by
  classical
  simp [aperyPolynomial, hS]

/-- Unfolding `AddSubmonoid.aperyPolynomial` when `S` is not a numerical semigroup. -/
theorem aperyPolynomial_of_not_isNumericalSemigroup (R : Type*) [Semiring R] {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) (d : ℕ) :
    S.aperyPolynomial R d = 0 := by
  classical
  simp [aperyPolynomial, hS]

/-- Definitional characterization of `AddSubmonoid.aperyPolynomial`. -/
theorem aperyPolynomial_def (S : AddSubmonoid ℕ) (R : Type*) [Semiring R] (d : ℕ) :
    S.aperyPolynomial R d =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun h ↦ ∑ s ∈ (h.finite_aperySet (n := d)).toFinset, Polynomial.X ^ s) (fun _ ↦ 0) :=
  rfl

/-- Representation of `S.aperyPolynomial R d` indexed by `Finset.range d` via `S.aperyMin d`. -/
theorem aperyPolynomial_eq_sum_range (R : Type*) [Semiring R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    S.aperyPolynomial R d = ∑ r ∈ Finset.range d, Polynomial.X ^ S.aperyMin d r := by
  rw [aperyPolynomial_of_isNumericalSemigroup R hS d,
    toFinset_aperySet_eq_image_aperyMin hS hd hd_pos]
  exact Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦
    injOn_aperyMin_range hS hd_pos hr₁ hr₂ heq

/-- Coefficient formula for `S.aperyPolynomial R d` when `S` is a numerical semigroup. -/
@[simp, grind =]
theorem coeff_aperyPolynomial {R : Type*} [Semiring R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (d n : ℕ) [Decidable (n ∈ S.aperySet d)] :
    (S.aperyPolynomial R d).coeff n = if n ∈ S.aperySet d then 1 else 0 := by
  rw [aperyPolynomial_of_isNumericalSemigroup R hS d, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hn : n ∈ S.aperySet d
  · have hmem : n ∈ (hS.finite_aperySet (n := d)).toFinset := (Set.Finite.mem_toFinset _).mpr hn
    simp [hn, hmem]
  · have hnot : n ∉ (hS.finite_aperySet (n := d)).toFinset := by simpa using hn
    simp [hn, hnot]

/-- For `d = 0`, `S.aperyPolynomial R 0 = 0`. -/
@[simp]
theorem aperyPolynomial_zero (S : AddSubmonoid ℕ) (R : Type*) [Semiring R] :
    S.aperyPolynomial R 0 = 0 := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [aperyPolynomial_of_isNumericalSemigroup R hS 0]
    simp
  · exact aperyPolynomial_of_not_isNumericalSemigroup R hS 0

/-- Base change commutes with `aperyPolynomial`. -/
theorem map_aperyPolynomial {R A : Type*} [Semiring R] [Semiring A] (f : R →+* A)
    (S : AddSubmonoid ℕ) (d : ℕ) :
    (S.aperyPolynomial R d).map f = S.aperyPolynomial A d := by
  by_cases hS : S.IsNumericalSemigroup
  · simp [aperyPolynomial_of_isNumericalSemigroup, hS, Polynomial.map_sum]
  · simp [aperyPolynomial_of_not_isNumericalSemigroup, hS]

/-- Evaluating `S.aperyPolynomial R d` at `1` yields `d` whenever `S` is a numerical semigroup and
`d ∈ S`. -/
theorem eval_one_aperyPolynomial {R : Type*} [Semiring R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) :
    (S.aperyPolynomial R d).eval 1 = (d : R) := by
  let evalOne : Polynomial R →+ R :=
    { toFun := Polynomial.eval 1
      map_zero' := Polynomial.eval_zero
      map_add' := fun p q ↦ Polynomial.eval_add }
  rw [aperyPolynomial_of_isNumericalSemigroup R hS d]
  change evalOne (∑ s ∈ (hS.finite_aperySet (n := d)).toFinset, Polynomial.X ^ s) = _
  rw [map_sum]
  simp [evalOne, Polynomial.eval_X_pow, hS.card_toFinset_aperySet hd]

/-- Coercing `S.aperyPolynomial R d` into `R⟦X⟧` equals `(1 - X^d) * S.hilbertSeries R`. -/
theorem coe_aperyPolynomial_eq_one_sub_pow_mul_hilbertSeries (R : Type*) [CommRing R]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) :
    ((S.aperyPolynomial R d : Polynomial R) : R⟦X⟧) =
      (1 - (PowerSeries.X : R⟦X⟧) ^ d) * S.hilbertSeries R := by
  rw [aperyPolynomial_of_isNumericalSemigroup R hS d,
    one_sub_X_pow_mul_hilbertSeries_eq_apery R hS hd]

/-- Fundamental polynomial identity relating `aperyPolynomial` and `gapPolynomial`:
`(1 - X^d) - (1 - X) * A_{S, d}(X) = (1 - X) * (1 - X^d) * Φ_S(X)`. -/
theorem one_sub_X_mul_aperyPolynomial_add (R : Type*) [CommRing R] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) :
    (1 - Polynomial.X ^ d) - (1 - Polynomial.X) * S.aperyPolynomial R d =
      (1 - Polynomial.X) * (1 - Polynomial.X ^ d) * S.gapPolynomial R := by
  apply Polynomial.coe_injective R
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, coe_aperyPolynomial_eq_one_sub_pow_mul_hilbertSeries R hS hd]
  have h1 := one_sub_X_mul_hilbertSeries (R := R) hS
  calc
    (1 - (PowerSeries.X : R⟦X⟧) ^ d) -
        (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ d) * S.hilbertSeries R)
      = (1 - PowerSeries.X ^ d) -
          (1 - PowerSeries.X ^ d) * ((1 - PowerSeries.X) * S.hilbertSeries R) := by
        ring
    _ = (1 - PowerSeries.X ^ d) - (1 - PowerSeries.X ^ d) *
          (1 - (1 - PowerSeries.X) * (S.gapPolynomial R : R⟦X⟧)) := by rw [h1]
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ d) * (S.gapPolynomial R : R⟦X⟧) := by ring

/-- Rational-function decomposition of `Φ_S(X)` in `RatFunc K` for any field `K` and positive
`d ∈ S`: `Φ_S(X) = (1 - X)⁻¹ - A_{S, d}(X) / (1 - X^d)`. -/
theorem gapPolynomial_eq_ratFunc_sub_aperyPolynomial {K : Type*} [Field K] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) :
    algebraMap K[X] (RatFunc K) (S.gapPolynomial K) =
      (1 - RatFunc.X)⁻¹ -
        algebraMap K[X] (RatFunc K) (S.aperyPolynomial K d) / (1 - RatFunc.X ^ d) := by
  have h1X_poly : (1 - Polynomial.X : K[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp at hev
  have h1Xd_poly : (1 - Polynomial.X ^ d : K[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (fun P : K[X] ↦ P.coeff 0) h0
    simp [hd_pos.ne] at hev
  have h1X : (1 - RatFunc.X : RatFunc K) ≠ 0 := by
    rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_sub]
    exact RatFunc.algebraMap_ne_zero h1X_poly
  have h1Xd : (1 - RatFunc.X ^ d : RatFunc K) ≠ 0 := by
    rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
    exact RatFunc.algebraMap_ne_zero h1Xd_poly
  have hpoly := congrArg (algebraMap K[X] (RatFunc K))
    (one_sub_X_mul_aperyPolynomial_add K hS hd)
  simp only [map_sub, map_mul, map_one, map_pow, RatFunc.algebraMap_X] at hpoly
  field_simp [h1X, h1Xd]
  linear_combination -hpoly

/-- The `μ`-th weighted gap power sum `G_μ(S; w) = ∑_{g ∉ S} w^g * g^μ`, guarded to `0` when `S`
is not a numerical semigroup. -/
noncomputable def gapWeightedPowerSum (S : AddSubmonoid ℕ) {R : Type*} [Semiring R] (μ : ℕ)
    (w : R) : R :=
  by classical exact
    if h : S.IsNumericalSemigroup then
      ∑ g ∈ h.finite_numericalGaps.toFinset, w ^ g * (g : R) ^ μ
    else 0

/-- Definitional characterization of `AddSubmonoid.gapWeightedPowerSum`. -/
theorem gapWeightedPowerSum_def (S : AddSubmonoid ℕ) {R : Type*} [Semiring R] (μ : ℕ) (w : R) :
    S.gapWeightedPowerSum μ w =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun h ↦ ∑ g ∈ h.finite_numericalGaps.toFinset, w ^ g * (g : R) ^ μ) (fun _ ↦ 0) :=
  rfl

/-- Unfolding `S.gapWeightedPowerSum μ w` as a finite sum over `S.numericalGaps` when `S` is a
numerical semigroup. -/
theorem gapWeightedPowerSum_eq_sum {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {R : Type*} [Semiring R] (μ : ℕ) (w : R) :
    S.gapWeightedPowerSum μ w = ∑ g ∈ hS.finite_numericalGaps.toFinset, w ^ g * (g : R) ^ μ := by
  classical
  simp [gapWeightedPowerSum, hS]

/-- When `S` is not a numerical semigroup, `S.gapWeightedPowerSum μ w` defaults to `0`. -/
theorem gapWeightedPowerSum_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) {R : Type*} [Semiring R] (μ : ℕ) (w : R) :
    S.gapWeightedPowerSum μ w = 0 := by
  classical
  simp [gapWeightedPowerSum, hS]

/-- Evaluating `S.gapWeightedPowerSum μ` at `w = 1` recovers `(S.gapPowerSum μ : R)`. -/
@[simp, grind =]
theorem gapWeightedPowerSum_one (S : AddSubmonoid ℕ) {R : Type*} [Semiring R] (μ : ℕ) :
    S.gapWeightedPowerSum μ (1 : R) = (S.gapPowerSum μ : R) := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [gapWeightedPowerSum_eq_sum hS, gapPowerSum_eq_sum hS, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp
  · simp [gapWeightedPowerSum_of_not_isNumericalSemigroup hS,
      gapPowerSum_of_not_isNumericalSemigroup hS]

/-- At exponent `μ = 0`, `S.gapWeightedPowerSum 0 w` equals `(S.gapPolynomial R).eval w`. -/
@[simp]
theorem gapWeightedPowerSum_zero_exp (S : AddSubmonoid ℕ) {R : Type*} [Semiring R] (w : R) :
    S.gapWeightedPowerSum 0 w = (S.gapPolynomial R).eval w := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [gapWeightedPowerSum_eq_sum hS, gapPolynomial_of_isNumericalSemigroup R hS]
    let evalW : Polynomial R →+ R :=
      { toFun := Polynomial.eval w
        map_zero' := Polynomial.eval_zero
        map_add' := fun p q ↦ Polynomial.eval_add }
    change ∑ g ∈ hS.finite_numericalGaps.toFinset, w ^ g * (g : R) ^ 0 =
      evalW (∑ g ∈ hS.finite_numericalGaps.toFinset, Polynomial.X ^ g)
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [evalW, Polynomial.eval_X_pow]
  · simp [gapWeightedPowerSum_of_not_isNumericalSemigroup hS,
      gapPolynomial_of_not_isNumericalSemigroup R hS]

/-- Every weighted gap power sum of `⊤ : AddSubmonoid ℕ` vanishes. -/
@[simp]
theorem gapWeightedPowerSum_top {R : Type*} [Semiring R] (μ : ℕ) (w : R) :
    (⊤ : AddSubmonoid ℕ).gapWeightedPowerSum μ w = 0 := by
  rw [gapWeightedPowerSum_eq_sum isNumericalSemigroup_top]
  simp

private lemma sum_stirlingSecond_eval_iterate_derivative {R : Type*} [CommSemiring R]
    (T : Finset ℕ) (μ : ℕ) (w : R) :
    ∑ g ∈ T, w ^ g * (g : R) ^ μ =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) * w ^ k *
          ((Polynomial.derivative^[k]) (∑ g ∈ T, (Polynomial.X : R[X]) ^ g)).eval w := by
  have hderiv_sum : ∀ k : ℕ,
      ((Polynomial.derivative^[k]) (∑ g ∈ T, (Polynomial.X : R[X]) ^ g)).eval w =
        ∑ g ∈ T, (g.descFactorial k : R) * w ^ (g - k) := by
    intro k
    rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
    simp
  simp_rw [hderiv_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hpow : (g : R) ^ μ = ∑ k ∈ Finset.range (μ + 1),
      (Nat.stirlingSecond μ k : R) * (g.descFactorial k : R) := by
    have hnat := congrArg (Nat.cast : ℕ → R) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial g μ)
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hnat
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkg : k ≤ g
  · have hwg : w ^ k * w ^ (g - k) = w ^ g := by
      rw [← pow_add, Nat.add_sub_cancel' hkg]
    calc
      w ^ g * ((Nat.stirlingSecond μ k : R) * (g.descFactorial k : R))
        = (Nat.stirlingSecond μ k : R) * (g.descFactorial k : R) * w ^ g := by ring
      _ = (Nat.stirlingSecond μ k : R) * (g.descFactorial k : R) * (w ^ k * w ^ (g - k)) := by
          rw [hwg]
      _ = (Nat.stirlingSecond μ k : R) * w ^ k * ((g.descFactorial k : R) * w ^ (g - k)) := by
          ring
  · have hdesc : g.descFactorial k = 0 := Nat.descFactorial_of_lt (Nat.lt_of_not_ge hkg)
    simp [hdesc]

/-- **Stirling–derivative identity for weighted gap power sums**: over any commutative semiring `R`,
`S.gapWeightedPowerSum μ w = ∑ k ∈ range (μ + 1), stirlingSecond μ k * w^k * (D^k Φ_S)(w)`. -/
theorem gapWeightedPowerSum_eq_sum_stirlingSecond {R : Type*} [CommSemiring R]
    (S : AddSubmonoid ℕ) (μ : ℕ) (w : R) :
    S.gapWeightedPowerSum μ w =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) * w ^ k *
          ((Polynomial.derivative^[k]) (S.gapPolynomial R)).eval w := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [gapWeightedPowerSum_eq_sum hS, gapPolynomial_of_isNumericalSemigroup R hS]
    exact sum_stirlingSecond_eval_iterate_derivative hS.finite_numericalGaps.toFinset μ w
  · simp [gapWeightedPowerSum_of_not_isNumericalSemigroup hS,
      gapPolynomial_of_not_isNumericalSemigroup R hS]

/-- **Stirling–derivative identity for gap power sums**: over any commutative semiring `R`,
`(S.gapPowerSum μ : R) = ∑ k ∈ range (μ + 1), stirlingSecond μ k * (D^k Φ_S)(1)`. -/
theorem gapPowerSum_eq_sum_stirlingSecond {R : Type*} [CommSemiring R] (S : AddSubmonoid ℕ)
    (μ : ℕ) :
    (S.gapPowerSum μ : R) =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) *
          ((Polynomial.derivative^[k]) (S.gapPolynomial R)).eval 1 := by
  simpa using gapWeightedPowerSum_eq_sum_stirlingSecond S μ (1 : R)

/-- **Stirling–derivative identity for Apéry power sums**: for a numerical semigroup `S` and
positive `d ∈ S`, `∑ r ∈ range d, (S.aperyMin d r)^μ = ∑ k, stirlingSecond μ k * (D^k A_{S, d})(1)`.
-/
theorem sum_aperyMin_pow_eq_sum_stirlingSecond {R : Type*} [CommSemiring R]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) :
    ∑ r ∈ Finset.range d, (S.aperyMin d r : R) ^ μ =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) *
          ((Polynomial.derivative^[k]) (S.aperyPolynomial R d)).eval 1 := by
  have hsum : ∑ r ∈ Finset.range d, (S.aperyMin d r : R) ^ μ =
      ∑ s ∈ (hS.finite_aperySet (n := d)).toFinset, (1 : R) ^ s * (s : R) ^ μ := by
    simp_rw [one_pow, one_mul]
    rw [toFinset_aperySet_eq_image_aperyMin hS hd hd_pos,
      Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq ↦ injOn_aperyMin_range hS hd_pos hr₁ hr₂ heq)]
  rw [hsum, aperyPolynomial_of_isNumericalSemigroup R hS d]
  simpa using
    sum_stirlingSecond_eval_iterate_derivative (hS.finite_aperySet (n := d)).toFinset μ (1 : R)

/-- Positive-residue `Finset.Ico 1 d` variant of `sum_aperyMin_pow_eq_sum_stirlingSecond` for
`1 ≤ μ`. -/
theorem sum_Ico_aperyMin_pow_eq_sum_stirlingSecond {R : Type*} [CommSemiring R]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    {μ : ℕ} (hμ : 1 ≤ μ) :
    ∑ r ∈ Finset.Ico 1 d, (S.aperyMin d r : R) ^ μ =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) *
          ((Polynomial.derivative^[k]) (S.aperyPolynomial R d)).eval 1 := by
  rw [← sum_aperyMin_pow_eq_sum_stirlingSecond hS hd hd_pos μ, range_eq_insert_Ico hd_pos,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d), aperyMin_zero_right, Nat.cast_zero,
    zero_pow (by omega), zero_add]

/-- The `μ`-th binomial gap moment `B_μ(S) = ∑_{g ∉ S} g.choose μ` of a numerical semigroup `S`,
guarded to `0` when `S` is not a numerical semigroup. -/
noncomputable def gapBinomialMoment (S : AddSubmonoid ℕ) (μ : ℕ) : ℕ :=
  by classical exact
    if h : S.IsNumericalSemigroup then
      ∑ g ∈ h.finite_numericalGaps.toFinset, g.choose μ
    else 0

/-- Definitional characterization of `AddSubmonoid.gapBinomialMoment`. -/
theorem gapBinomialMoment_def (S : AddSubmonoid ℕ) (μ : ℕ) :
    S.gapBinomialMoment μ =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun h ↦ ∑ g ∈ h.finite_numericalGaps.toFinset, g.choose μ) (fun _ ↦ 0) :=
  rfl

/-- Unfolding `S.gapBinomialMoment μ` as a finite sum over `S.numericalGaps` when `S` is a
numerical semigroup. -/
theorem gapBinomialMoment_eq_sum {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (μ : ℕ) :
    S.gapBinomialMoment μ = ∑ g ∈ hS.finite_numericalGaps.toFinset, g.choose μ := by
  classical
  simp [gapBinomialMoment, hS]

/-- When `S` is not a numerical semigroup, `S.gapBinomialMoment μ` defaults to `0`. -/
theorem gapBinomialMoment_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) (μ : ℕ) :
    S.gapBinomialMoment μ = 0 := by
  classical
  simp [gapBinomialMoment, hS]

/-- The `0`-th binomial gap moment `B_0(S)` of a numerical semigroup `S` equals its genus
`S.numericalGenus`. -/
@[simp]
theorem gapBinomialMoment_zero {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.gapBinomialMoment 0 = S.numericalGenus := by
  rw [gapBinomialMoment_eq_sum hS, numericalGenus_def,
    Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps]
  simp

/-- Every binomial gap moment of `⊤ : AddSubmonoid ℕ` vanishes. -/
@[simp]
theorem gapBinomialMoment_top (μ : ℕ) : (⊤ : AddSubmonoid ℕ).gapBinomialMoment μ = 0 := by
  rw [gapBinomialMoment_eq_sum isNumericalSemigroup_top]
  simp

/-- **Iterated-derivative binomial moment identity**: over any semiring `R`,
`μ! * S.gapBinomialMoment μ = ((Polynomial.derivative^[μ]) (S.gapPolynomial R)).eval 1`. -/
theorem factorial_mul_gapBinomialMoment_eq_eval_one_iterate_derivative {R : Type*} [Semiring R]
    (S : AddSubmonoid ℕ) (μ : ℕ) :
    (Nat.factorial μ : R) * (S.gapBinomialMoment μ : R) =
      ((Polynomial.derivative^[μ]) (S.gapPolynomial R)).eval 1 := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [gapBinomialMoment_eq_sum hS, gapPolynomial_of_isNumericalSemigroup R hS,
      Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hX : (Polynomial.X ^ g : R[X]) = (Polynomial.X ^ g : ℕ[X]).map (Nat.castRingHom R) := by
      simp
    rw [hX, Polynomial.iterate_derivative_map,
      Polynomial.iterate_derivative_X_pow_eq_natCast_mul (R := ℕ) g μ]
    simp [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  · simp [gapBinomialMoment_of_not_isNumericalSemigroup hS,
      gapPolynomial_of_not_isNumericalSemigroup R hS]

/-- Compatibility of `RatFunc.evalAt` and iterated `RatFunc.derivation` with `Polynomial.eval`
and iterated `Polynomial.derivative` on embedded polynomials. -/
theorem evalAt_iterate_derivation_algebraMap {K : Type*} [Field K] (P : Polynomial K) (k : ℕ)
    (c : K) :
    RatFunc.evalAt c (((RatFunc.derivation K)^[k]) (algebraMap K[X] (RatFunc K) P)) =
      ((Polynomial.derivative^[k]) P).eval c := by
  have hiter : ∀ (m : ℕ) (Q : Polynomial K),
      ((RatFunc.derivation K)^[m]) (algebraMap K[X] (RatFunc K) Q) =
        algebraMap K[X] (RatFunc K) ((Polynomial.derivative^[m]) Q) := by
    intro m
    induction m with
    | zero => intro Q; rfl
    | succ m ih =>
      intro Q
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, RatFunc.derivation_algebraMap,
        ih]
  rw [hiter k P, RatFunc.evalAt_algebraMap]

/-- `RatFunc` derivative form of `gapWeightedPowerSum_eq_sum_stirlingSecond`. -/
theorem gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc {K : Type*} [Field K]
    (S : AddSubmonoid ℕ) (μ : ℕ) (w : K) :
    S.gapWeightedPowerSum μ w =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : K) * w ^ k *
          RatFunc.evalAt w
            (((RatFunc.derivation K)^[k]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) := by
  rw [gapWeightedPowerSum_eq_sum_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalAt_iterate_derivation_algebraMap]

/-- `RatFunc` derivative form of `sum_aperyMin_pow_eq_sum_stirlingSecond`. -/
theorem sum_aperyMin_pow_eq_sum_stirlingSecond_ratFunc {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) :
    ∑ r ∈ Finset.range d, (S.aperyMin d r : K) ^ μ =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : K) *
          RatFunc.evalAt 1
            (((RatFunc.derivation K)^[k])
              (algebraMap K[X] (RatFunc K) (S.aperyPolynomial K d))) := by
  rw [sum_aperyMin_pow_eq_sum_stirlingSecond hS hd hd_pos]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalAt_iterate_derivation_algebraMap]

/-- `RatFunc` derivative form of `factorial_mul_gapBinomialMoment_eq_eval_one_iterate_derivative`.
-/
theorem factorial_mul_gapBinomialMoment_eq_evalAt_ratFunc {K : Type*} [Field K]
    (S : AddSubmonoid ℕ) (μ : ℕ) :
    (Nat.factorial μ : K) * (S.gapBinomialMoment μ : K) =
      RatFunc.evalAt 1
        (((RatFunc.derivation K)^[μ]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) := by
  rw [factorial_mul_gapBinomialMoment_eq_eval_one_iterate_derivative,
    evalAt_iterate_derivation_algebraMap]

end AperyPolynomialAndMoments

section Witnesses

private lemma isNumericalSemigroup_three_five :
    (closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)

private lemma numericalGaps_three_five :
    (closure ({3, 5} : Set ℕ)).numericalGaps = {1, 2, 4, 7} := by
  ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 7
  · simp only [mem_numericalGaps, mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first
      | omega
      | exact ⟨1, 0, rfl⟩
      | exact ⟨0, 1, rfl⟩
      | exact ⟨2, 0, rfl⟩
  · have hmem := hf.2 n (by omega)
    simp only [mem_numericalGaps, hmem, not_true, Set.mem_insert_iff, Set.mem_singleton_iff,
      false_iff]
    omega

private lemma toFinset_numericalGaps_three_five :
    isNumericalSemigroup_three_five.finite_numericalGaps.toFinset = {1, 2, 4, 7} := by
  ext n
  simp [numericalGaps_three_five]

private lemma gapBinomialMoment_two_three_five :
    (closure ({3, 5} : Set ℕ)).gapBinomialMoment 2 = 28 := by
  rw [gapBinomialMoment_eq_sum isNumericalSemigroup_three_five, toFinset_numericalGaps_three_five]
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.choose_succ_self, Nat.reduceEqDiff,
    Nat.choose_self, Finset.sum_singleton, zero_add]
  decide

/-- Positive witnesses on `⟨3, 5⟩`: Frobenius number `7`, genus `4`, `G_1 = 14`, Apéry minima
`[0, 10, 5]` modulo `3`, weighted gap sum `G_1(⟨3, 5⟩; -1) = -2`, and `B_2(⟨3, 5⟩) = 28`. -/
example :
    (closure ({3, 5} : Set ℕ)).numericalFrobenius = 7 ∧
      (closure ({3, 5} : Set ℕ)).numericalGenus = 4 ∧
      (closure ({3, 5} : Set ℕ)).gapPowerSum 1 = 14 ∧
      (closure ({3, 5} : Set ℕ)).aperyMin 3 0 = 0 ∧
      (closure ({3, 5} : Set ℕ)).aperyMin 3 1 = 10 ∧
      (closure ({3, 5} : Set ℕ)).aperyMin 3 2 = 5 ∧
      (closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℤ) = -2 ∧
      (closure ({3, 5} : Set ℕ)).gapBinomialMoment 2 = 28 := by
  have hS := isNumericalSemigroup_three_five
  have h3 : 3 ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have hap0 : (closure ({3, 5} : Set ℕ)).aperyMin 3 0 = 0 := aperyMin_zero_right _ 3
  have hap1 : (closure ({3, 5} : Set ℕ)).aperyMin 3 1 = 10 := by
    refine (aperyMin_eq_iff hS (by decide) 1 10).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · simpa [smul_eq_mul] using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2
    · rintro s ⟨hs, hsmod⟩
      by_contra! hlt
      have hnot : s ∉ closure ({3, 5} : Set ℕ) := by
        have hmem : s ∈ (closure ({3, 5} : Set ℕ)).numericalGaps := by
          rw [numericalGaps_three_five]
          have hs0 : s ≠ 0 := by
            intro h0; subst h0; simp [Nat.ModEq] at hsmod
          have hs3 : s % 3 = 1 := hsmod
          rcases show s = 1 ∨ s = 4 ∨ s = 7 by omega with rfl | rfl | rfl <;> simp
        rw [mem_numericalGaps] at hmem
        exact hmem
      exact hnot hs
  have hap2 : (closure ({3, 5} : Set ℕ)).aperyMin 3 2 = 5 := by
    refine (aperyMin_eq_iff hS (by decide) 2 5).mpr ⟨⟨subset_closure (by simp), by decide⟩, ?_⟩
    rintro s ⟨hs, hsmod⟩
    by_contra! hlt
    have hnot : s ∉ closure ({3, 5} : Set ℕ) := by
      have hmem : s ∈ (closure ({3, 5} : Set ℕ)).numericalGaps := by
        rw [numericalGaps_three_five]
        have hs2 : s % 3 = 2 := hsmod
        have h2 : s = 2 := by omega
        subst h2; simp
      rw [mem_numericalGaps] at hmem
      exact hmem
    exact hnot hs
  have hfrob : (closure ({3, 5} : Set ℕ)).numericalFrobenius = 7 := by
    rw [numericalFrobenius_eq_sup_aperyMin hS h3 (by decide)]
    have hsup : (Finset.range 3).sup ((closure ({3, 5} : Set ℕ)).aperyMin 3) = 10 := by
      rw [show Finset.range 3 = {0, 1, 2} by decide, Finset.sup_insert, Finset.sup_insert,
        Finset.sup_singleton, hap0, hap1, hap2]
      decide
    rw [hsup]
    norm_num
  have hgen : (closure ({3, 5} : Set ℕ)).numericalGenus = 4 := by
    have hq := numericalGenus_eq_sum_aperyMin hS h3 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hap0, hap1, hap2] at hq
    norm_num at hq
    exact Nat.cast_injective hq
  have hgp1 : (closure ({3, 5} : Set ℕ)).gapPowerSum 1 = 14 := by
    have hq := gapPowerSum_one_eq_sum_aperyMin hS h3 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hap0, hap1, hap2] at hq
    norm_num at hq
    exact Nat.cast_injective hq
  have hwg : (closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℤ) = -2 := by
    rw [gapWeightedPowerSum_eq_sum hS, toFinset_numericalGaps_three_five]
    norm_num [Finset.sum_insert]
  exact ⟨hfrob, hgen, hgp1, hap0, hap1, hap2, hwg, gapBinomialMoment_two_three_five⟩

/-- Negative `d = 0` witness on `⟨3, 5⟩`: `aperyPolynomial ℤ 0 = 0`, `{s ∈ S | s ≡ 1 [MOD 0]} = ∅`,
and `aperyMin 0 1 = 0` (violating `0 ≡ 1 [MOD 0]`). -/
example :
    (closure ({3, 5} : Set ℕ)).aperyPolynomial ℤ 0 = 0 ∧
      (closure ({3, 5} : Set ℕ)).aperyMin 0 1 = 0 ∧
      ¬ ((closure ({3, 5} : Set ℕ)).aperyMin 0 1 ≡ 1 [MOD 0]) := by
  have h1_not : 1 ∉ closure ({3, 5} : Set ℕ) := by
    have hmem : 1 ∈ (closure ({3, 5} : Set ℕ)).numericalGaps := by
      rw [numericalGaps_three_five]; simp
    rw [mem_numericalGaps] at hmem
    exact hmem
  have hemp : {s ∈ closure ({3, 5} : Set ℕ) | s ≡ 1 [MOD 0]} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_zero, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hs heq
    exact h1_not (heq ▸ hs)
  have hap : (closure ({3, 5} : Set ℕ)).aperyMin 0 1 = 0 := by
    rw [aperyMin_def, hemp, Nat.sInf_empty]
  refine ⟨aperyPolynomial_zero _ _, hap, ?_⟩
  rw [hap]
  decide

/-- Negative non-numerical witness on `⟨2, 4⟩`: it is not a numerical semigroup and its guarded
Apéry and gap invariants vanish, while `aperyMin 2 1 = 0` fails `0 ≡ 1 [MOD 2]`. -/
example :
    ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup ∧
      (closure ({2, 4} : Set ℕ)).aperyMin 2 1 = 0 ∧
      (closure ({2, 4} : Set ℕ)).aperyPolynomial ℤ 2 = 0 ∧
      (closure ({2, 4} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℤ) = 0 ∧
      (closure ({2, 4} : Set ℕ)).gapBinomialMoment 2 = 0 := by
  have hnot : ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 2 4).not.mpr (by decide)
  have hemp : {s ∈ closure ({2, 4} : Set ℕ) | s ≡ 1 [MOD 2]} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Nat.ModEq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs hmod
    have heven : 2 ∣ s := by
      clear hmod
      induction hs using closure_induction with
      | mem x hx => rcases hx with rfl | rfl <;> decide
      | zero => exact dvd_zero 2
      | add x y _ _ ihx ihy => exact dvd_add ihx ihy
    omega
  exact ⟨hnot, by rw [aperyMin_def, hemp, Nat.sInf_empty],
    aperyPolynomial_of_not_isNumericalSemigroup ℤ hnot 2,
    gapWeightedPowerSum_of_not_isNumericalSemigroup hnot 1 (-1),
    gapBinomialMoment_of_not_isNumericalSemigroup hnot 2⟩

/-- Positive Shockley scaling and `RatFunc` derivative witnesses:
`⟨3, 2 * 5⟩` has `numericalFrobenius = 17`, and `2! * B_2(⟨3, 5⟩) = 56` equals `evalAt 1` of
the second `RatFunc` derivation of `Φ_{⟨3, 5⟩}`. -/
example :
    (closure ({3, 10} : Set ℕ)).numericalFrobenius = 17 ∧
      RatFunc.evalAt 1
        (((RatFunc.derivation ℚ)^[2])
          (algebraMap ℚ[X] (RatFunc ℚ) ((closure ({3, 5} : Set ℕ)).gapPolynomial ℚ))) = 56 := by
  have hS35 : (closure (insert 3 ({5} : Set ℕ))).IsNumericalSemigroup :=
    isNumericalSemigroup_three_five
  have hfrob35 : (closure (insert 3 ({5} : Set ℕ))).numericalFrobenius = 7 := by
    rw [show insert (3 : ℕ) ({5} : Set ℕ) = ({3, 5} : Set ℕ) by rfl,
      show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, ?_⟩
    · have hmem : 7 ∈ (closure ({3, 5} : Set ℕ)).numericalGaps := by
        rw [numericalGaps_three_five]; simp
      rwa [mem_numericalGaps] at hmem
    · intro k hk
      exact (frobeniusNumber_iff.mp
        (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))).2 k (by omega)
  have hshock := numericalFrobenius_closure_insert_image_mul (a := 3) (d := 2) (by decide) hS35
  rw [hfrob35] at hshock
  have hrat := factorial_mul_gapBinomialMoment_eq_evalAt_ratFunc (K := ℚ)
    (closure ({3, 5} : Set ℕ)) 2
  rw [gapBinomialMoment_two_three_five] at hrat
  rw [show ((Nat.factorial 2 : ℕ) : ℚ) * ((28 : ℕ) : ℚ) = 56 by norm_num] at hrat
  norm_num at hshock
  exact ⟨hshock, hrat.symm⟩

end Witnesses

end AddSubmonoid
