module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import TauCeti.Analysis.Meromorphic.Counting.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic

/-!
# Foundations for Global Hecke–Tate Continuation and Größencharacter Prime Sums

proved under standard Lean axioms arithmetic bounds, prime-ideal character sum infrastructure, and
base-case/sharpness
witnesses supporting global Hecke `L`-function continuation and prime-ideal cancellation:
1. Real Galois characters (`IsRealGaloisChar`), Minkowski discriminant bounds, canonical
   `maxConductorNorm`, and unconditional Hasse conductor–discriminant bounds.
2. Prime-ideal Dirichlet convergence (`summable_primeIdeal_rpow_neg_iff`), prime-ideal character
   sums (`primeIdealHeckeCharVal`, `primeIdealHeckeSum`), norm-section criterion, and finite-order
   ray-class prime-ideal cancellation.
3. Base-case witnesses (`ℚ` via `riemannZetaData`, quadratic fields via `dedekindZetaC`) and
   sharpness counterexamples (`s = 1` pole, trivial character `ψ = 1`).

The paired global Hecke–Tate continuation and Größencharacter prime ideal megatheorem and
corollaries are exported by `PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit`.

## Main declarations

- `TauCeti.ClassFieldTheory.IsRealGaloisChar`, `TauCeti.ClassFieldTheory.maxConductorNorm`,
  `TauCeti.ClassFieldTheory.natAbs_discr_le_mul_maxConductorNorm_pow`,
  `TauCeti.ClassFieldTheory.summable_primeIdeal_rpow_neg_iff`.
- `TauCeti.GlobalNumberFields.primeIdealHeckeCharVal`,
  `TauCeti.GlobalNumberFields.primeIdealHeckeSum`,
  `TauCeti.GlobalNumberFields.not_eq_normPow_of_trivial_on_ideleNormSection`,
  `TauCeti.GlobalNumberFields.isLittleO_primeIdealHeckeSum_ofRayClassCharacter`.
- `TauCeti.LFunctions.heckeTate_witness_rat`,
  `TauCeti.LFunctions.analyticOnNhd_dedekindZetaC_compl_one_of_finrank_eq_two`,
  `TauCeti.LFunctions.not_analyticAt_dedekindZetaC_rat_one`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NNReal NumberField symmDiff Topology

/-! ### 1. Foundations (under standard Lean axioms): Real Characters, Minkowski Bounds, Hasse
Conductor Bounds -/

namespace TauCeti.ClassFieldTheory

/-- A complex multiplicative character `χ : G →* ℂˣ` is real when `χ ^ 2 = 1`. -/
def IsRealGaloisChar {G : Type*} [Monoid G] (χ : G →* ℂˣ) : Prop := χ ^ 2 = 1

/-- Definitional unfolding of `IsRealGaloisChar`: `χ ^ 2 = 1`. -/
@[simp, grind =]
theorem isRealGaloisChar_iff {G : Type*} [Monoid G] (χ : G →* ℂˣ) :
    IsRealGaloisChar χ ↔ χ ^ 2 = 1 := Iff.rfl

/-- A character `χ : G →* ℂˣ` of a group is real if and only if `χ⁻¹ = χ`. -/
theorem isRealGaloisChar_iff_inv_eq {G : Type*} [Group G] (χ : G →* ℂˣ) :
    IsRealGaloisChar χ ↔ χ⁻¹ = χ := by
  rw [isRealGaloisChar_iff, sq, mul_eq_one_iff_inv_eq]

/-- Every value of a real character `χ : G →* ℂˣ` equals `1` or `-1` in `ℂ`. -/
theorem IsRealGaloisChar.apply_eq_one_or_neg_one {G : Type*} [Monoid G] {χ : G →* ℂˣ}
    (hχ : IsRealGaloisChar χ) (g : G) :
    ((χ g : ℂˣ) : ℂ) = 1 ∨ ((χ g : ℂˣ) : ℂ) = -1 := by
  have h1 : (χ ^ 2) g = 1 := by rw [hχ, MonoidHom.one_apply]
  exact sq_eq_one_iff.mp (by simpa [sq] using congrArg (Units.val : ℂˣ → ℂ) h1)

private def zmodChar (n : ℕ) [NeZero n] : Multiplicative (ZMod n) →* ℂˣ where
  toFun x := Circle.toUnits (ZMod.toCircle (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, AddChar.map_add_eq_mul]

/-- Positive witness for `IsRealGaloisChar`: the sign character on `Multiplicative (ZMod 2)`. -/
theorem exists_nontrivial_isRealGaloisChar :
    ∃ χ : Multiplicative (ZMod 2) →* ℂˣ, χ ≠ 1 ∧ IsRealGaloisChar χ := by
  refine ⟨zmodChar 2, fun h1 ↦ ?_, MonoidHom.ext fun x ↦ ?_⟩
  · have hc : ZMod.toCircle (1 : ZMod 2) = ZMod.toCircle (0 : ZMod 2) := by
      ext; simpa [zmodChar] using
        congrArg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun h1 (Multiplicative.ofAdd 1))
    exact absurd (ZMod.injective_toCircle hc) (by decide)
  · obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have ha : a + a = (0 : ZMod 2) := by fin_cases a <;> decide
    ext; simp [zmodChar, sq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ha]

/-- Negative witness for `IsRealGaloisChar`: a non-real character on `Multiplicative (ZMod 3)`. -/
theorem exists_not_isRealGaloisChar :
    ∃ χ : Multiplicative (ZMod 3) →* ℂˣ, ¬ IsRealGaloisChar χ := by
  refine ⟨zmodChar 3, fun hsq ↦ ?_⟩
  have h3 : (ZMod.toCircle (1 : ZMod 3)) ^ 2 = 1 := by
    ext; simpa [zmodChar, sq] using congrArg (Units.val : ℂˣ → ℂ)
      (by rw [hsq, MonoidHom.one_apply] : (zmodChar 3 ^ 2) (Multiplicative.ofAdd 1) = 1)
  have h2 : ZMod.toCircle (2 : ZMod 3) = ZMod.toCircle (0 : ZMod 3) := by
    rw [ZMod.toCircle.map_zero_eq_one, ← h3, sq, ← AddChar.map_add_eq_mul]; norm_num
  exact absurd (ZMod.injective_toCircle h2) (by decide)

/-- **Minkowski's lower bound on nontrivial discriminants**: `1 < [K : ℚ] → 3 ≤ |d_K|`. -/
theorem three_le_natAbs_discr_of_one_lt_finrank {K : Type*} [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) : 3 ≤ (NumberField.discr K).natAbs := by
  have hgt := NumberField.abs_discr_gt_two hK
  rw [← Int.natCast_natAbs] at hgt; omega

/-- **Minkowski's degree–discriminant inequality**: `1 < [K : ℚ] → [K : ℚ] ≤ 3 * log |d_K|`. -/
theorem finrank_le_three_mul_log_natAbs_discr {K : Type*} [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) :
    (Module.finrank ℚ K : ℝ) ≤ 3 * Real.log ((NumberField.discr K).natAbs : ℝ) := by
  set n := Module.finrank ℚ K
  have hpow : (3 / 2 : ℝ) ^ n ≤ ((NumberField.discr K).natAbs : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hge := NumberField.abs_discr_ge hK
    rw [← Int.natCast_natAbs, Int.cast_natCast] at hge
    calc (3 / 2 : ℝ) ^ n ≤ (3 / 2 : ℝ) ^ (2 * m + 2) := by
          rw [hm]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n := by
          rw [hm, pow_add, show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring
      _ ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_gt_three]) n) (by positivity)
      _ ≤ ((NumberField.discr K).natAbs : ℝ) := hge
  have hlog : (n : ℝ) * Real.log (3 / 2) ≤ Real.log ((NumberField.discr K).natAbs : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_exp (1 / 3 : ℝ)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have hneg : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have h1 : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hneg (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  linarith [mul_le_mul_of_nonneg_left hlog32 (Nat.cast_nonneg (α := ℝ) n)]

section MaxConductorNorm

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **Canonical maximum Artin conductor norm** `max_{χ : Gal(L/K) →* ℂˣ} N(𝔣_χ)`. -/
def maxConductorNorm : ℕ :=
  Finset.univ.sup fun χ : Gal(L/K) →* ℂˣ ↦
    Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart

/-- Definitional expansion of `maxConductorNorm K L`. -/
theorem maxConductorNorm_def :
    maxConductorNorm K L = Finset.univ.sup fun χ : Gal(L/K) →* ℂˣ ↦
      Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart := (rfl)

/-- `maxConductorNorm K L ≤ B` if and only if every Artin character conductor norm is at most
`B`. -/
@[grind =]
theorem maxConductorNorm_le_iff {B : ℕ} :
    maxConductorNorm K L ≤ B ↔ ∀ χ : Gal(L/K) →* ℂˣ,
      Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart ≤ B := by
  simp [maxConductorNorm_def]

/-- Every Artin character conductor norm is bounded above by `maxConductorNorm K L`. -/
theorem absNorm_conductor_primitiveArtinCharacter_le_maxConductorNorm (χ : Gal(L/K) →* ℂˣ) :
    Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart ≤ maxConductorNorm K L :=
  (maxConductorNorm_le_iff K L).mp le_rfl χ

/-- For every finite abelian extension `L / K`, `1 ≤ maxConductorNorm K L`. -/
theorem one_le_maxConductorNorm : 1 ≤ maxConductorNorm K L := by
  simpa using absNorm_conductor_primitiveArtinCharacter_le_maxConductorNorm K L 1

private theorem absNorm_relDiscr_eq_prod_primitiveArtinCharacter :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) =
      ∏ χ : Gal(L/K) →* ℂˣ,
        Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart := by
  rw [relDiscr_eq_prod_finiteConductor_artinHeckeCharacter, map_prod]
  exact Finset.prod_congr rfl fun χ _ ↦ by
    rw [finiteConductor_artinHeckeCharacter, conductor_primitiveArtinCharacter]

open scoped IsMulCommutative in
private theorem card_galoisChar_eq_finrank :
    Fintype.card (Gal(L/K) →* ℂˣ) = Module.finrank K L := by
  have : NeZero (Monoid.exponent Gal(L/K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(L/K)) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ,
    IsGalois.card_aut_eq_finrank]

/-- **Unconditional Hasse discriminant–conductor upper bound**:
`|d_L| ≤ (|d_K| * maxConductorNorm K L) ^ [L : K]`. -/
theorem natAbs_discr_le_mul_maxConductorNorm_pow :
    (NumberField.discr L).natAbs ≤
      ((NumberField.discr K).natAbs * maxConductorNorm K L) ^ Module.finrank K L := by
  rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K L,
    absNorm_relDiscr_eq_prod_primitiveArtinCharacter K L, mul_pow]
  refine Nat.mul_le_mul_left _ ?_
  calc ∏ χ : Gal(L/K) →* ℂˣ, Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart
      ≤ ∏ _χ : Gal(L/K) →* ℂˣ, maxConductorNorm K L := Finset.prod_le_prod fun χ _ ↦
        absNorm_conductor_primitiveArtinCharacter_le_maxConductorNorm K L χ
    _ = maxConductorNorm K L ^ Module.finrank K L := by
        rw [Finset.prod_const, Finset.card_univ, card_galoisChar_eq_finrank K L]

private theorem card_faithful_galoisChar_of_isCyclic [IsCyclic Gal(L/K)] :
    Nat.card {χ : Gal(L/K) →* ℂˣ // χ.ker = ⊥} = Nat.totient (Module.finrank K L) := by
  open scoped IsMulCommutative in
  have : NeZero (Nat.card Gal(L/K)) := ⟨Nat.card_pos.ne'⟩
  have : HasEnoughRootsOfUnity ℂ (Nat.card Gal(L/K)) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self Gal(L/K) ℂ
  obtain ⟨g, hg⟩ := ‹IsCyclic Gal(L/K)›.exists_generator
  have hord_g : orderOf g = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg
  have hker (χ : Gal(L/K) →* ℂˣ) : χ.ker = ⊥ ↔ orderOf (e χ) = Nat.card Gal(L/K) := by
    rw [show e χ = e.toMonoidHom χ from rfl, orderOf_injective e.toMonoidHom e.injective]
    refine ⟨fun hbot ↦ Nat.dvd_antisymm (Nat.card_congr e.toEquiv ▸ orderOf_dvd_natCard χ)
      (hord_g ▸ orderOf_dvd_iff_pow_eq_one.mpr ((MonoidHom.ker_eq_bot_iff χ).mp hbot (by
        rw [map_pow, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply, map_one]))),
      fun hord ↦ ?_⟩
    have hord_χg : orderOf (χ g) = Nat.card Gal(L/K) :=
      Nat.dvd_antisymm (hord_g ▸ orderOf_map_dvd χ g) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr
        (MonoidHom.ext fun x ↦ by
          obtain ⟨k, rfl⟩ := hg x
          rw [MonoidHom.pow_apply, MonoidHom.one_apply, map_zpow, ← zpow_natCast, ← zpow_mul,
            mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]))
    rw [Subgroup.eq_bot_iff_forall]; intro x hx
    obtain ⟨k, rfl⟩ := hg x
    obtain ⟨q, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr
      (by simpa [map_zpow] using MonoidHom.mem_ker.mp hx : (χ g) ^ k = 1)
    dsimp only; rw [hord_χg, ← hord_g, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have heq_card : Nat.card {χ : Gal(L/K) →* ℂˣ // χ.ker = ⊥} =
      Nat.card {x : Gal(L/K) // orderOf x = Fintype.card Gal(L/K)} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun χ : Gal(L/K) →* ℂˣ ↦ χ.ker = ⊥)
      (q := fun x : Gal(L/K) ↦ orderOf x = Nat.card Gal(L/K)) hker)
  rw [heq_card, ← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (α := Gal(L/K)) (d := Fintype.card Gal(L/K)) (dvd_refl _)

/-- **Unconditional cyclic Hasse conductor–discriminant lower bound**: in a cyclic extension
`L / K`, `maxConductorNorm K L ^ φ([L : K]) * |d_K| ^ [L : K] ≤ |d_L|`. -/
theorem maxConductorNorm_pow_totient_mul_le_natAbs_discr_of_isCyclic [IsCyclic Gal(L/K)] :
    maxConductorNorm K L ^ Nat.totient (Module.finrank K L) *
        (NumberField.discr K).natAbs ^ Module.finrank K L ≤
      (NumberField.discr L).natAbs := by
  classical
  have hmax_eq (χ : Gal(L/K) →* ℂˣ) (hχ : χ.ker = ⊥) :
      Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart =
        maxConductorNorm K L := by
    refine le_antisymm (absNorm_conductor_primitiveArtinCharacter_le_maxConductorNorm K L χ)
      ((maxConductorNorm_le_iff K L).mpr fun ψ ↦ ?_)
    have hψ_dvd : (primitiveArtinCharacter K L ψ).conductor ∣ abelianConductor K L := by
      simpa [conductor_primitiveArtinCharacter] using
        (abelianConductor_dvd_iff_forall_conductor_artinHeckeCharacter_dvd
          (K := K) (L := L)).mp ⟨dvd_refl _, fun _ h ↦ h⟩ ψ
    obtain ⟨J, hJ⟩ : (primitiveArtinCharacter K L ψ).conductor.finitePart ∣
        (primitiveArtinCharacter K L χ).conductor.finitePart :=
      (conductor_primitiveArtinCharacter_of_injective
        ((MonoidHom.ker_eq_bot_iff χ).mp hχ)).symm ▸ hψ_dvd.1
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (primitiveArtinCharacter K L χ).conductor.finitePart_ne_zero))
      ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
  let S : Finset (Gal(L/K) →* ℂˣ) := Finset.univ.filter fun χ ↦ χ.ker = ⊥
  have hScard : S.card = Nat.totient (Module.finrank K L) := by
    rw [← card_faithful_galoisChar_of_isCyclic K L, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K L,
    absNorm_relDiscr_eq_prod_primitiveArtinCharacter K L, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  calc maxConductorNorm K L ^ Nat.totient (Module.finrank K L)
      = ∏ χ ∈ S, Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart := by
        rw [← hScard, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun χ hχ ↦ (hmax_eq χ (Finset.mem_filter.mp hχ).2).symm
    _ ≤ ∏ χ ∈ Finset.univ, Ideal.absNorm (primitiveArtinCharacter K L χ).conductor.finitePart :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun ψ _ _ ↦
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (primitiveArtinCharacter K L ψ).conductor.finitePart_ne_zero)

end MaxConductorNorm

/-- **Prime-ideal reciprocal-power convergence/divergence** (under standard Lean axioms):
`∑_𝔭 N(𝔭)^{-β}` converges if and only if `1 < β`. -/
theorem summable_primeIdeal_rpow_neg_iff (K : Type*) [Field K] [NumberField K] {β : ℝ} :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) ↔
      1 < β := by
  refine ⟨fun hsum ↦ ?_, TauCeti.summable_absNorm_rpow_primes_of_one_lt⟩
  by_contra hle; push Not at hle
  have hbd (s : ℝ) (hs : 1 < s) :
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s ≤
        ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-β) := by
    rw [NumberField.Set.primeIdealZetaSum_univ]
    exact Summable.tsum_le_tsum (fun v ↦
      Real.rpow_le_rpow_of_exponent_le (by linarith [TauCeti.two_le_absNorm_asIdeal_real v])
        (by linarith)) (TauCeti.summable_absNorm_rpow_primes_of_one_lt hs) hsum
  obtain ⟨s, hs_ge, hs_gt⟩ := ((tendsto_atTop.mp (TauCeti.tendsto_primeIdealZetaSum_univ_atTop
    (K := K)) ((∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) + 1)).and
    self_mem_nhdsWithin).exists
  linarith [hbd s hs_gt]

end TauCeti.ClassFieldTheory

/-! ### 2. standard Lean axioms Prime-Ideal Hecke Character Sums and Norm-Section Criterion -/

namespace TauCeti.GlobalNumberFields

section PrimeIdealHeckeSums

variable {K : Type*} [Field K] [NumberField K]

/-- **Prime-ideal value of a Hecke character**: `ψ.finiteComponent v π` at unramified primes
(`ψ.conductorExponent v = 0`, independent of uniformizer `π`), and `0` at ramified primes. -/
def primeIdealHeckeCharVal (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  if ψ.conductorExponent v = 0 then
    (ψ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose : ℂ)
  else 0

/-- Definitional expansion of `primeIdealHeckeCharVal ψ v`. -/
theorem primeIdealHeckeCharVal_def (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    primeIdealHeckeCharVal ψ v = if ψ.conductorExponent v = 0 then
      (ψ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose : ℂ)
    else 0 := (rfl)

/-- At a prime ideal `v` dividing `ψ.finiteConductor`, `primeIdealHeckeCharVal ψ v = 0`. -/
@[simp]
theorem primeIdealHeckeCharVal_of_dvd {ψ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ ψ.finiteConductor) : primeIdealHeckeCharVal ψ v = 0 := by
  simp [primeIdealHeckeCharVal_def, (ψ.dvd_finiteConductor_iff v).mp hv]

/-- **Uniformizer independence of `primeIdealHeckeCharVal`** at unramified primes. -/
theorem primeIdealHeckeCharVal_eq_of_isUniformizer {ψ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ ψ.finiteConductor)
    {π : (v.adicCompletion K)ˣ} (hπ : TauCeti.IsUniformizer (v.adicCompletion K) π) :
    primeIdealHeckeCharVal ψ v = (ψ.finiteComponent v π : ℂ) := by
  have hexp : ψ.conductorExponent v = 0 := not_ne_iff.mp (mt (ψ.dvd_finiteConductor_iff v).mpr hv)
  simp only [primeIdealHeckeCharVal_def, hexp, ↓reduceIte]
  set ϖ := (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose
  have h1 : ψ.finiteComponent v (ϖ * π⁻¹) = 1 := (ψ.conductorExponent_eq_zero_iff v).mp hexp _
    (TauCeti.mul_inv_mem_unitFiltration_zero
      ((TauCeti.isUniformizer_def ϖ).mp
        (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose_spec)
      ((TauCeti.isUniformizer_def π).mp hπ))
  exact congrArg Units.val (by
    calc ψ.finiteComponent v ϖ = ψ.finiteComponent v ((ϖ * π⁻¹) * π) := by simp
      _ = ψ.finiteComponent v (ϖ * π⁻¹) * ψ.finiteComponent v π := map_mul _ _ _
      _ = ψ.finiteComponent v π := by rw [h1, one_mul])

/-- The trivial Hecke character takes value `1` at every height-one prime `v`. -/
@[simp]
theorem primeIdealHeckeCharVal_one (v : HeightOneSpectrum (𝓞 K)) :
    primeIdealHeckeCharVal (1 : HeckeCharacter K) v = 1 := by
  have hv : ¬ v.asIdeal ∣ (1 : HeckeCharacter K).finiteConductor := by
    rw [HeckeCharacter.finiteConductor_one]
    exact fun hdvd ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd))
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  simp [primeIdealHeckeCharVal_eq_of_isUniformizer hv hπ]

/-- Every unitary Hecke character (`ψ.shift = 0`) has `‖primeIdealHeckeCharVal ψ v‖ ≤ 1`. -/
theorem norm_primeIdealHeckeCharVal_le_one {ψ : HeckeCharacter K} (hunit : ψ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) : ‖primeIdealHeckeCharVal ψ v‖ ≤ 1 := by
  simp only [primeIdealHeckeCharVal_def]
  split_ifs
  · rw [HeckeCharacter.finiteComponent_apply, (HeckeCharacter.shift_eq_zero_iff ψ).mp hunit]
  · simp

/-- **Prime-ideal character sum** `∑_{v ∉ S, N(v) ≤ x} primeIdealHeckeCharVal ψ v`. -/
def primeIdealHeckeSum (ψ : HeckeCharacter K) (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℂ :=
  TauCeti.primeSummatory K (Sᶜ.indicator (primeIdealHeckeCharVal ψ)) x

/-- Definitional expansion of `primeIdealHeckeSum ψ S x`. -/
theorem primeIdealHeckeSum_def (ψ : HeckeCharacter K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : ℝ) : primeIdealHeckeSum ψ S x =
      TauCeti.primeSummatory K (Sᶜ.indicator (primeIdealHeckeCharVal ψ)) x := (rfl)

/-- For the trivial Hecke character `1`, `primeIdealHeckeSum 1 S x` equals the prime-ideal
counting function `primeCount K Sᶜ x`. -/
@[simp]
theorem primeIdealHeckeSum_one (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeIdealHeckeSum (1 : HeckeCharacter K) S x = (TauCeti.primeCount K Sᶜ x : ℂ) := by
  rw [primeIdealHeckeSum_def, TauCeti.primeSummatory_apply, TauCeti.primeCount_apply,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ Sᶜ <;> simp [hv]

/-- **Finite symmetric-difference invariance of `o(x / log x)` cancellation**. -/
theorem isLittleO_primeIdealHeckeSum_iff_of_finite_symmDiff {ψ : HeckeCharacter K}
    (hunit : ψ.shift = 0) {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : (S ∆ T).Finite) :
    ((fun x : ℝ ↦ primeIdealHeckeSum ψ S x) =o[atTop] fun x : ℝ ↦ x / Real.log x) ↔
      ((fun x : ℝ ↦ primeIdealHeckeSum ψ T x) =o[atTop] fun x : ℝ ↦ x / Real.log x) := by
  have hdiff_bound (x : ℝ) :
      ‖primeIdealHeckeSum ψ S x - primeIdealHeckeSum ψ T x‖ ≤ (hST.toFinset.card : ℝ) := by
    classical
    rw [primeIdealHeckeSum_def, primeIdealHeckeSum_def, TauCeti.primeSummatory_apply,
      TauCeti.primeSummatory_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun v ↦ if v ∈ hST.toFinset then (1 : ℝ) else 0) fun v _ ↦ ?_).trans ?_)
    · by_cases hv : v ∈ S ∆ T
      · have hmem : v ∈ hST.toFinset := hST.mem_toFinset.mpr hv
        rcases hv with ⟨hS, hT⟩ | ⟨hT, hS⟩ <;>
          simp [hmem, Set.mem_compl_iff, hS, hT, norm_primeIdealHeckeCharVal_le_one hunit v]
      · have hnot : v ∉ hST.toFinset := mt hST.mem_toFinset.mp hv
        have hiff : v ∈ S ↔ v ∈ T := by
          simpa [Set.mem_symmDiff, not_or, not_and, not_not, iff_iff_implies_and_implies] using hv
        by_cases hS : v ∈ S
        · simp [hnot, hS, hiff.mp hS]
        · simp [hnot, hS, mt hiff.mpr hS]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hdiff : (fun x : ℝ ↦ primeIdealHeckeSum ψ S x - primeIdealHeckeSum ψ T x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
    (IsBigO.of_bound (hST.toFinset.card : ℝ) (Eventually.of_forall fun x ↦ by
      simpa using hdiff_bound x)).trans_isLittleO (TauCeti.Real.isLittleO_const_div_log 1)
  exact ⟨fun h ↦ (h.sub hdiff).congr_left fun x ↦ by ring,
    fun h ↦ (h.add hdiff).congr_left fun x ↦ by ring⟩

/-- **Norm-section criterion refuting norm-power Hecke characters**: if `ψ ≠ 1` is trivial on
`ideleNormSection K w`, then `ψ ≠ HeckeCharacter.normPow K s` for every `s : ℂ`. -/
theorem not_eq_normPow_of_trivial_on_ideleNormSection {w : InfinitePlace K}
    {ψ : HeckeCharacter K} (hψ : ψ ≠ 1)
    (htriv : ∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (ideleNormSection K w t)) = 1) (s : ℂ) :
    ψ ≠ HeckeCharacter.normPow K s := fun heq ↦ hψ <| ContinuousMonoidHom.ext fun c ↦
  Units.ext <| by
    let t : ℝ≥0ˣ := ideleClassNorm c
    have hnorm : ideleClassNorm (QuotientGroup.mk (ideleNormSection K w t) :
        IdeleClassGroup (𝓞 K) K) = ideleClassNorm c := by
      rw [ideleClassNorm_mk, ideleNorm_ideleNormSection]
    have hval := htriv t; rw [heq] at hval ⊢
    simpa [HeckeCharacter.normPow_apply, hnorm] using congrArg (Units.val : ℂˣ → ℂ) hval

end PrimeIdealHeckeSums

/-- At an unramified prime `v`, `primeIdealHeckeCharVal ψ v = ψ (primeIdeleClass K v)`. -/
theorem primeIdealHeckeCharVal_eq_apply_primeIdeleClass {K : Type} [Field K] [NumberField K]
    {ψ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ ψ.finiteConductor) :
    primeIdealHeckeCharVal ψ v = (ψ (ClassFieldTheory.primeIdeleClass K v) : ℂ) := by
  obtain ⟨π, hπ, hcl⟩ := ClassFieldTheory.exists_isUniformizer_primeIdeleClass_eq K v
  rw [hcl, primeIdealHeckeCharVal_eq_of_isUniformizer hv hπ, HeckeCharacter.finiteComponent_apply]

end TauCeti.GlobalNumberFields

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-- **Under standard Lean axioms, identification of `dedekindZetaC ℚ` with
`riemannZetaData.lFunction`**. -/
theorem dedekindZetaC_rat_eq_riemannZetaData_lFunction :
    dedekindZetaC ℚ = lFunction riemannZetaData := by
  rw [dedekindZetaC_def]
  refine TauCeti.meromorphicContinuation_eq (meromorphicNFOn_lFunction riemannZetaData)
    fun s hs ↦ ?_
  rw [riemannZetaData_lFunction_eq_of_ne_one (by rintro rfl; norm_num at hs),
    TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, ← LSeries_one_eq_riemannZeta hs]
  exact (LSeries_congr (fun {n} _ ↦ by simp) s).symm

/-- **Under standard Lean axioms, evaluation of `dedekindZetaC ℚ` on `ℂ \ {1}`**. -/
theorem dedekindZetaC_rat_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC ℚ s = riemannZeta s := by
  rw [dedekindZetaC_rat_eq_riemannZetaData_lFunction]
  exact riemannZetaData_lFunction_eq_of_ne_one hs

/-- **Base-case Hecke–Tate witness over `ℚ` (under standard Lean axioms)**: `riemannZetaData`
satisfies all
requirements of the Hecke–Tate continuation megatheorem for the trivial character of `ℚ`. -/
theorem heckeTate_witness_rat :
    ∃ d : AnalyticLFunctionData,
      d.degree = Module.finrank ℚ ℚ ∧
      (d.conductor : ℕ) = (NumberField.discr ℚ).natAbs *
        Ideal.absNorm (1 : PrimitiveRayClassCharacter ℚ).conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff ℚ
        (1 : PrimitiveRayClassCharacter ℚ).character.toUnitaryIdealWeight.toIdealArithmeticFunction
      ∧ (∀ s : ℂ, 0 < s.re → d.gammaFactor s ≠ 0) ∧
      d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
  refine ⟨riemannZetaData, by simp, by simp, ?_,
    fun s hs ↦ by simpa using Complex.Gammaℝ_ne_zero_of_re_pos hs, riemannZetaData_polarOrder,
    riemannZetaData_hasDirichletAgreement, riemannZetaData_hasMeromorphicContinuation,
    riemannZetaData_hasFunctionalEquation, riemannZetaData_isFiniteOrder,
    fun s hs ↦ analyticAt_riemannZetaData_lFunction hs⟩
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [riemannZetaData_coeff]
  · simp [riemannZetaData_coeff, hn, PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one]

/-- **Base-case quadratic continuation witness (under standard Lean axioms)**: for `[K : ℚ] = 2`,
`dedekindZetaC K`
is analytic on `ℂ \ {1}`. -/
theorem analyticOnNhd_dedekindZetaC_compl_one_of_finrank_eq_two {K : Type*} [Field K]
    [NumberField K] (hK : Module.finrank ℚ K = 2) :
    AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ := fun s hs ↦ by
  refine ((analyticOn_riemannZeta s hs).mul
    ((DirichletCharacter.differentiable_LFunction
      (TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)).analyticAt
      s)).congr ?_
  filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hs] with z hz
  exact (dedekindZetaC_eq_riemannZeta_mul_LFunction hK hz).symm

/-- **Hypothesis-sharpness counterexample for Hecke–Tate entireness (in Lean with standard
axioms)**: `dedekindZetaC ℚ`
is NOT analytic at `s = 1`, showing `χ.character ≠ 1` cannot be dropped for entireness. -/
theorem not_analyticAt_dedekindZetaC_rat_one : ¬ AnalyticAt ℂ (dedekindZetaC ℚ) 1 := by
  rw [dedekindZetaC_rat_eq_riemannZetaData_lFunction]
  intro ha
  have h0 := ha.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_riemannZetaData_lFunction_one] at h0
  exact absurd (WithTop.coe_le_coe.mp h0) (by decide)

end TauCeti.LFunctions

namespace TauCeti.GlobalNumberFields

/-- **Base-case witness for Hecke prime-ideal cancellation (under standard Lean axioms)**: every
nontrivial ray class
character `η : RayClassCharacter 𝔪` satisfies `primeIdealHeckeSum = o(x / log x)`. -/
theorem isLittleO_primeIdealHeckeSum_ofRayClassCharacter {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {η : RayClassCharacter 𝔪} (hη : η ≠ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (fun x : ℝ ↦ primeIdealHeckeSum (HeckeCharacter.ofRayClassCharacter 𝔪 η) S x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  set ψ := HeckeCharacter.ofRayClassCharacter 𝔪 η
  rw [isLittleO_primeIdealHeckeSum_iff_of_finite_symmDiff
    (HeckeCharacter.shift_ofRayClassCharacter η)
    ((hS.union 𝔪.support.finite_toSet).subset symmDiff_le_sup)]
  have hsum_eq (x : ℝ) :
      primeIdealHeckeSum ψ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) x =
        ∑ c : RayClassGroup 𝔪, ((η c : ℂˣ) : ℂ) *
          ((TauCeti.primeCount K (ClassFieldTheory.rayClassPrimeSet 𝔪 c) x : ℝ) -
            (Nat.card (RayClassGroup 𝔪) : ℝ)⁻¹ * TauCeti.Real.logIntegral x : ℝ) := by
    have horth : ∑ c : RayClassGroup 𝔪, ((η c : ℂˣ) : ℂ) = 0 := by
      simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp η)
        (fun h1 ↦ hη (MonoidHom.ext fun c ↦ Units.ext (DFunLike.congr_fun h1 c)))
    have hmain : ∑ c : RayClassGroup 𝔪, ((η c : ℂˣ) : ℂ) *
        (((Nat.card (RayClassGroup 𝔪) : ℝ)⁻¹ * TauCeti.Real.logIntegral x : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, horth, zero_mul]
    simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, hmain, sub_zero]
    rw [primeIdealHeckeSum_def, TauCeti.primeSummatory_apply]
    simp_rw [TauCeti.primeCount_apply, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
    · rw [Set.indicator_of_notMem (by simp [hv])]
      exact (Finset.sum_eq_zero fun c _ ↦ by
        rw [Set.indicator_of_notMem (ClassFieldTheory.notMem_rayClassPrimeSet_of_mem_support
          (Finset.mem_coe.mp hv))]; simp).symm
    · have hv_not : v ∉ 𝔪.support := fun h ↦ hv (Finset.mem_coe.mpr h)
      have hndvd : ¬ v.asIdeal ∣ ψ.finiteConductor := by
        rw [← HeckeCharacter.finitePart_conductor
            (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η),
          HeckeCharacter.conductor_ofRayClassCharacter]
        exact fun hdvd ↦ hv_not (Modulus.support_mono η.conductor_dvd
          ((Modulus.mem_support_iff _ v).mpr hdvd))
      obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      rw [Set.indicator_of_mem (by simp [hv]), primeIdealHeckeCharVal_eq_of_isUniformizer hndvd hπ,
        HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv_not hπ,
        RayClassCharacter.onIdeals_apply]
      set c₀ : RayClassGroup 𝔪 := idealClass 𝔪 ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
        (ClassFieldTheory.isCoprimeTo_asIdeal_iff_notMem_support.mpr hv_not)⟩
      symm; rw [Finset.sum_eq_single c₀]
      · rw [Set.indicator_of_mem
          ((ClassFieldTheory.mem_rayClassPrimeSet_iff_of_notMem_support hv_not).mpr rfl)]; simp
      · intro c _ hc
        rw [Set.indicator_of_notMem (fun hmem ↦ hc
          ((ClassFieldTheory.mem_rayClassPrimeSet_iff_of_notMem_support hv_not).mp hmem).symm)]
        simp
      · exact fun hc ↦ absurd (Finset.mem_univ c₀) hc
  have hfin : (∑ c ∈ (Finset.univ : Finset (RayClassGroup 𝔪)), fun x : ℝ ↦ ((η c : ℂˣ) : ℂ) *
      (((TauCeti.primeCount K (ClassFieldTheory.rayClassPrimeSet 𝔪 c) x : ℝ) -
        (Nat.card (RayClassGroup 𝔪) : ℝ)⁻¹ * TauCeti.Real.logIntegral x : ℝ) : ℂ)) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := IsLittleO.sum fun c _ ↦ (Asymptotics.isLittleO_iff.mpr
    fun ε hε ↦ (Asymptotics.isLittleO_iff.mp
      (ClassFieldTheory.primeCount_rayClassPrimeSet_sub_mul_logIntegral_isLittleO 𝔪 c) hε).mono
      fun _ hx ↦ by simpa only [Complex.norm_real, one_div] using hx).const_mul_left _
  exact hfin.congr_left fun x ↦ by rw [Finset.sum_apply, ← hsum_eq x]

/-- **Concrete `[Nontrivial]` witness under standard Lean axioms for Hecke prime-ideal
cancellation** over `ℚ`. -/
theorem exists_nontrivial_rayClass_primeIdealHeckeSum_isLittleO :
    ∃ ψ : HeckeCharacter ℚ,
      ψ.shift = 0 ∧ (∀ t : ℝ, ψ ≠ HeckeCharacter.normPow ℚ (Complex.I * t)) ∧
      (fun x : ℝ ↦ primeIdealHeckeSum ψ ∅ x) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let η : RayClassCharacter (ratModulus 4 four_ne_zero) :=
    (ratDirichletEquiv 4 four_ne_zero).symm χ₄
  have hη : η ≠ 1 := fun h1 ↦ by
    have hval := DFunLike.congr_fun (congrArg (ratDirichletEquiv 4 four_ne_zero) h1) (-1 : ZMod 4)
    have hneg : ZMod.χ₄ (-1 : ZMod 4) = -1 := by
      simpa using ZMod.χ₄_int_three_mod_four (n := -1) (by decide)
    rw [MulEquiv.apply_symm_apply, map_one] at hval
    have h1' : (-1 : ℂ) = 1 := by simpa [χ₄, hneg, MulChar.one_apply isUnit_one.neg] using hval
    norm_num at h1'
  refine ⟨HeckeCharacter.ofRayClassCharacter _ η, HeckeCharacter.shift_ofRayClassCharacter η,
    fun t ht ↦ ?_, isLittleO_primeIdealHeckeSum_ofRayClassCharacter hη Set.finite_empty⟩
  obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp
    (ht ▸ HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)
  by_cases ht0 : t = 0
  · rw [ht0, Complex.ofReal_zero, mul_zero, HeckeCharacter.normPow_zero] at ht
    exact hη (HeckeCharacter.ofRayClassCharacter_eq_one_iff.mp ht)
  · have hpi : (0 : ℝ) < Real.exp (Real.pi / (n * t)) := Real.exp_pos _
    let r : ℝ≥0 := ⟨Real.exp (Real.pi / (n * t)), hpi.le⟩
    obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := ℚ)
      (Units.mk0 r (NNReal.coe_ne_zero.mp hpi.ne'))
    have h1 := congrArg (Units.val : ℂˣ → ℂ) (hpow c)
    rw [Units.val_pow_eq_pow_val, HeckeCharacter.normPow_apply, hc, Units.val_mk0,
      Units.val_one] at h1
    change (((Real.exp (Real.pi / (n * t)) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) ^ n = 1 at h1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne'),
      ← Complex.ofReal_log hpi.le, Real.log_exp, ← Complex.exp_nat_mul] at h1
    have harg : (n : ℂ) * ((Real.pi / (n * t) : ℝ) * (Complex.I * (t : ℂ))) =
        Real.pi * Complex.I := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne', Complex.ofReal_ne_zero.mpr ht0]
    rw [harg, Complex.exp_pi_mul_I] at h1; norm_num at h1

/-- **Hypothesis-sharpness counterexample for Hecke prime-ideal cancellation (in Lean with standard
axioms)**:
for every number field `K`, `ψ = 1 = HeckeCharacter.normPow K 0` fails `o(x / log x)`. -/
theorem not_isLittleO_primeIdealHeckeSum_one (K : Type*) [Field K] [NumberField K] :
    ¬ ((fun x : ℝ ↦ primeIdealHeckeSum (1 : HeckeCharacter K) ∅ x) =o[atTop]
        fun x : ℝ ↦ x / Real.log x) := fun ho ↦ by
  have hnz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp
    (TauCeti.primeCount_univ_isEquivalent_div_log K)
  have h0 : Tendsto (fun x : ℝ ↦ TauCeti.primeCount K Set.univ x / (x / Real.log x))
      atTop (𝓝 0) := ho.norm_norm.tendsto_div_nhds_zero.congr' <|
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ by
      rw [primeIdealHeckeSum_one, Set.compl_empty, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.primeCount_nonneg Set.univ x),
        Real.norm_of_nonneg (div_nonneg (by linarith) (Real.log_pos hx).le)]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end TauCeti.GlobalNumberFields

/-! ### 4. standard Lean axioms Conductors, Critical-Strip Boxes, Zero Counts, and Contour
Weights -/

namespace TauCeti.LFunctions

section AbelianAnalyticConductor
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **Abelian analytic conductor** `Q(L/K) = |d_K| * maxConductorNorm K L * [K : ℚ] ^ [K : ℚ]`. -/
def abelianAnalyticConductor : ℕ :=
  (NumberField.discr K).natAbs * ClassFieldTheory.maxConductorNorm K L *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)

/-- Definitional expansion of `abelianAnalyticConductor K L`. -/
theorem abelianAnalyticConductor_def :
    abelianAnalyticConductor K L = (NumberField.discr K).natAbs *
      ClassFieldTheory.maxConductorNorm K L * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) := (rfl)

/-- For every finite abelian extension `L / K`, `1 ≤ abelianAnalyticConductor K L`. -/
theorem one_le_abelianAnalyticConductor : 1 ≤ abelianAnalyticConductor K L :=
  Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
    (ClassFieldTheory.one_le_maxConductorNorm K L)) (Nat.one_le_pow _ _ Module.finrank_pos)

/-- Whenever `1 < [L : ℚ]`, `2 ≤ abelianAnalyticConductor K L`. -/
theorem two_le_abelianAnalyticConductor_of_one_lt_finrank (hL : 1 < Module.finrank ℚ L) :
    2 ≤ abelianAnalyticConductor K L := by
  by_contra hlt
  have heq1 : abelianAnalyticConductor K L = 1 := by
    have := one_le_abelianAnalyticConductor K L; omega
  rw [abelianAnalyticConductor_def] at heq1
  have hm := Nat.eq_one_of_mul_eq_one_right heq1
  have hDL_le : (NumberField.discr L).natAbs ≤ 1 := by
    simpa [Nat.eq_one_of_mul_eq_one_right hm, Nat.eq_one_of_mul_eq_one_left hm] using
      ClassFieldTheory.natAbs_discr_le_mul_maxConductorNorm_pow K L
  have := ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank hL; omega
end AbelianAnalyticConductor

/-- For `ℚ / ℚ`, `abelianAnalyticConductor ℚ ℚ = 1`. -/
@[simp, grind =] theorem abelianAnalyticConductor_rat_self : abelianAnalyticConductor ℚ ℚ = 1 := by
  have hmax : ClassFieldTheory.maxConductorNorm ℚ ℚ = 1 :=
    le_antisymm ((ClassFieldTheory.maxConductorNorm_le_iff ℚ ℚ).mpr fun χ ↦ by
      have hχ : χ = 1 := MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one]
      simp [hχ]) (ClassFieldTheory.one_le_maxConductorNorm ℚ ℚ)
  simp [abelianAnalyticConductor_def, hmax]

/-- Open critical strip `{s : ℂ | 0 < s.re ∧ s.re < 1}`. -/
def criticalStrip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}

/-- Membership characterization for `criticalStrip`. -/
@[simp, grind =] theorem mem_criticalStrip_iff (s : ℂ) :
    s ∈ criticalStrip ↔ 0 < s.re ∧ s.re < 1 := Iff.rfl

/-- Zero-counting rectangle `{s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}`. -/
def zeroBox (σ T : ℝ) : Set ℂ := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}

/-- Membership characterization for `zeroBox σ T`. -/
@[simp, grind =] theorem mem_zeroBox_iff (σ T : ℝ) (s : ℂ) :
    s ∈ zeroBox σ T ↔ σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T := Iff.rfl

/-- Horizontal critical-strip band `{s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im - t| ≤ T}`. -/
def criticalHorizontalBand (t T : ℝ) : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im - t| ≤ T}

/-- Membership characterization for `criticalHorizontalBand t T`. -/
@[simp, grind =] theorem mem_criticalHorizontalBand_iff (t T : ℝ) (s : ℂ) :
    s ∈ criticalHorizontalBand t T ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im - t| ≤ T := Iff.rfl

/-- The point `1 / 2` lies in the open critical strip `criticalStrip`. -/
theorem half_mem_criticalStrip : (1 / 2 : ℂ) ∈ criticalStrip := ⟨by norm_num, by norm_num⟩

/-- The point `1` lies in the degenerate box `zeroBox 1 0`. -/
theorem one_mem_zeroBox_one : (1 : ℂ) ∈ zeroBox 1 0 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- Every zero-counting rectangle `zeroBox σ T` is bounded in `ℂ`. -/
theorem isBounded_zeroBox (σ T : ℝ) : Bornology.IsBounded (zeroBox σ T) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max |σ| 1 + max T 0, fun z ⟨hσ, h1, him⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    (abs_le.mpr ⟨by linarith [neg_abs_le σ, le_max_left |σ| 1], h1.trans (le_max_right |σ| 1)⟩)
    (him.trans (le_max_left T 0)))

section CriticalStripAndZeroCounts
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **Canonical primitive Hecke `L`-function** attached to `χ : Gal(L/K) →* ℂˣ`. -/
def abelianHeckeL (χ : Gal(L/K) →* ℂˣ) : ℂ → ℂ :=
  heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character

/-- Definitional expansion of `abelianHeckeL K L χ`. -/
theorem abelianHeckeL_def (χ : Gal(L/K) →* ℂˣ) : abelianHeckeL K L χ =
    heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character := (rfl)

/-- For `χ = 1`, `abelianHeckeL K L 1 = dedekindZetaC K`. -/
@[simp] theorem abelianHeckeL_one : abelianHeckeL K L 1 = dedekindZetaC K := by
  rw [abelianHeckeL_def, ClassFieldTheory.primitiveArtinCharacter_one,
    PrimitiveRayClassCharacter.character_one, heckeLFunctionC_def, dedekindZetaC_def,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- Multiplicity-weighted zero count of `abelianHeckeL K L χ` in `zeroBox σ T`. -/
def heckeZeroCount (χ : Gal(L/K) →* ℂˣ) (σ T : ℝ) : ℕ :=
  TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (zeroBox σ T)

/-- Definitional expansion of `heckeZeroCount K L χ σ T`. -/
theorem heckeZeroCount_def (χ : Gal(L/K) →* ℂˣ) (σ T : ℝ) : heckeZeroCount K L χ σ T =
    TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (zeroBox σ T) := (rfl)

/-- Multiplicity-weighted zero count of `abelianHeckeL K L χ` in `criticalHorizontalBand t T`. -/
def heckeBandZeroCount (χ : Gal(L/K) →* ℂˣ) (t T : ℝ) : ℕ :=
  TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (criticalHorizontalBand t T)

/-- Definitional expansion of `heckeBandZeroCount K L χ t T`. -/
theorem heckeBandZeroCount_def (χ : Gal(L/K) →* ℂˣ) (t T : ℝ) : heckeBandZeroCount K L χ t T =
    TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (criticalHorizontalBand t T) := (rfl)

/-- Family-summed zero count `∑ χ, heckeZeroCount K L χ σ T`. -/
def abelianFamilyZeroCount (σ T : ℝ) : ℕ := ∑ᶠ χ : Gal(L/K) →* ℂˣ, heckeZeroCount K L χ σ T

/-- Definitional expansion of `abelianFamilyZeroCount K L σ T`. -/
theorem abelianFamilyZeroCount_def (σ T : ℝ) :
    abelianFamilyZeroCount K L σ T = ∑ᶠ χ : Gal(L/K) →* ℂˣ, heckeZeroCount K L χ σ T := (rfl)

/-- Family-summed zero count excluding a designated real-zero pair `(χ₁, β₁)`. -/
def abelianFamilyZeroCountExcept (χ₁ : Gal(L/K) →* ℂˣ) (β₁ σ T : ℝ) : ℕ := by
  classical
  exact ∑ᶠ χ : Gal(L/K) →* ℂˣ,
    if χ = χ₁ then TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
    else heckeZeroCount K L χ σ T

/-- Definitional expansion of `abelianFamilyZeroCountExcept K L χ₁ β₁ σ T`. -/
theorem abelianFamilyZeroCountExcept_def [DecidableEq (Gal(L/K) →* ℂˣ)]
    (χ₁ : Gal(L/K) →* ℂˣ) (β₁ σ T : ℝ) :
    abelianFamilyZeroCountExcept K L χ₁ β₁ σ T = ∑ᶠ χ : Gal(L/K) →* ℂˣ,
      if χ = χ₁ then TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
      else heckeZeroCount K L χ σ T := by
  classical
  change (∑ᶠ χ : Gal(L/K) →* ℂˣ, _) = _
  congr!

/-- Under standard Lean axioms, zero-count decomposition excluding a single simple real zero `(χ₁,
β₁)`:
whenever `abelianHeckeL K L χ₁` has finite zero-divisor support on `zeroBox σ T` and divisor order
at most `1` at `β₁`, we have
`abelianFamilyZeroCount K L σ T ≤ abelianFamilyZeroCountExcept K L χ₁ β₁ σ T + 1`. -/
theorem abelianFamilyZeroCount_le_except_add_one
    (χ₁ : Gal(L/K) →* ℂˣ) (β₁ σ T : ℝ)
    (hfin : (zeroBox σ T ∩ Function.support
      (fun z ↦ (MeromorphicOn.divisor (abelianHeckeL K L χ₁) Set.univ z).toNat)).Finite)
    (hord : (MeromorphicOn.divisor (abelianHeckeL K L χ₁) Set.univ (β₁ : ℂ)).toNat ≤ 1) :
    abelianFamilyZeroCount K L σ T ≤ abelianFamilyZeroCountExcept K L χ₁ β₁ σ T + 1 := by
  classical
  have hsingle : heckeZeroCount K L χ₁ σ T ≤
      TauCeti.zeroCount (abelianHeckeL K L χ₁) Set.univ (zeroBox σ T \ {(β₁ : ℂ)}) + 1 := by
    rw [heckeZeroCount_def]
    by_cases hmem : (β₁ : ℂ) ∈ zeroBox σ T
    · have hsplit := TauCeti.zeroCount_add_sdiff (Set.singleton_subset_iff.mpr hmem) hfin
      have hsing : TauCeti.zeroCount (abelianHeckeL K L χ₁) Set.univ {(β₁ : ℂ)} =
          (MeromorphicOn.divisor (abelianHeckeL K L χ₁) Set.univ (β₁ : ℂ)).toNat := by
        rw [TauCeti.zeroCount_def, finsum_mem_singleton]
      omega
    · rw [Set.sdiff_singleton_eq_self hmem]; omega
  rw [abelianFamilyZeroCount_def, abelianFamilyZeroCountExcept_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hsum :
      ∑ χ : Gal(L/K) →* ℂˣ, heckeZeroCount K L χ σ T ≤
        ∑ χ : Gal(L/K) →* ℂˣ,
          ((if χ = χ₁ then TauCeti.zeroCount (abelianHeckeL K L χ) Set.univ
              (zeroBox σ T \ {(β₁ : ℂ)})
            else heckeZeroCount K L χ σ T) + if χ = χ₁ then 1 else 0) :=
    Finset.sum_le_sum fun χ _ ↦ by
      by_cases hχ : χ = χ₁
      · subst hχ; simpa using hsingle
      · simp [hχ]
  simpa [Finset.sum_add_distrib] using hsum

/-- **Canonical Hecke logarithmic-derivative coefficient sequence**
`a_χ(n) = ∑_{N(𝔞) = n} ψ_χ(𝔞) Λ(𝔞)`. -/
def heckeLogDerivCoeff (χ : Gal(L/K) →* ℂˣ) (n : ℕ) : ℂ :=
  TauCeti.normCoeff K ((ClassFieldTheory.primitiveArtinCharacter K L
    χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform) n

/-- Definitional expansion of `heckeLogDerivCoeff K L χ n`. -/
theorem heckeLogDerivCoeff_def (χ : Gal(L/K) →* ℂˣ) (n : ℕ) :
    heckeLogDerivCoeff K L χ n = TauCeti.normCoeff K ((ClassFieldTheory.primitiveArtinCharacter K L
      χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform) n := (rfl)
end CriticalStripAndZeroCounts

/-- Single-variable zero-free optimization functional
`η(x) = inf_{t ≥ 3} (c log x / log(Q t^n) + log t)`. -/
def classicalZeroFreeEta (c : ℝ) (Q n : ℕ) (x : ℝ) : ℝ :=
  ⨅ t : {t : ℝ // 3 ≤ t}, (c * Real.log x / Real.log ((Q : ℝ) * (t : ℝ) ^ n) + Real.log (t : ℝ))

/-- Definitional expansion of `classicalZeroFreeEta c Q n x`. -/
theorem classicalZeroFreeEta_def (c : ℝ) (Q n : ℕ) (x : ℝ) : classicalZeroFreeEta c Q n x =
    ⨅ t : {t : ℝ // 3 ≤ t},
      (c * Real.log x / Real.log ((Q : ℝ) * (t : ℝ) ^ n) + Real.log (t : ℝ)) := (rfl)

/-- **De la Vallée Poussin optimization bound (under standard Lean axioms)**. -/
theorem exp_neg_classicalZeroFreeEta_le {c x : ℝ} {Q n : ℕ}
    (hc : 0 < c) (hQ : 2 ≤ Q) (hn : 1 ≤ n) (hx : 2 ≤ x) :
    Real.exp (-classicalZeroFreeEta c Q n x) ≤
      Real.exp (-c * Real.log x / Real.log (Q : ℝ)) +
        Real.exp (-Real.sqrt (c * Real.log x / (n : ℝ))) := by
  set A : ℝ := c * Real.log x; set B : ℝ := Real.log (Q : ℝ); set nr : ℝ := (n : ℝ)
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := Nat.ofNat_le_cast.mpr hQ
  have hA : 0 < A := mul_pos hc (Real.log_pos (by linarith))
  have hB : 0 < B := Real.log_pos (by linarith); have hnr : 0 < nr := Nat.cast_pos.mpr hn
  have hphi (u : ℝ) (hu : 0 ≤ u) :
      min (A / B) (Real.sqrt (A / nr)) ≤ A / (B + nr * u) + u := by
    have hd : 0 < B + nr * u := by positivity
    by_cases hcase : A * nr ≤ B ^ 2
    · have hdiff : A / (B + nr * u) + u - A / B =
          u * (B ^ 2 - A * nr + B * nr * u) / (B * (B + nr * u)) := by field_simp; ring
      have hnum : 0 ≤ B ^ 2 - A * nr + B * nr * u := by
        nlinarith [mul_nonneg (mul_nonneg hB.le hnr.le) hu]
      have hge := div_nonneg (mul_nonneg hu hnum) (mul_pos hB hd).le
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hcase; set s : ℝ := Real.sqrt (A / nr)
      have hsq : nr * s ^ 2 = A := by
        rw [Real.sq_sqrt (div_nonneg hA.le hnr.le), mul_div_cancel₀ _ hnr.ne']
      have hBn : B / nr ≤ s := by
        simpa [Real.sqrt_sq (div_nonneg hB.le hnr.le)] using Real.sqrt_le_sqrt
          (show (B / nr) ^ 2 ≤ A / nr by
            rw [div_pow, div_le_div_iff₀ (pow_pos hnr 2) hnr]; nlinarith)
      have hdiff : A / (B + nr * u) + (B / nr + u) - 2 * s =
          (B + nr * u - nr * s) ^ 2 / ((B + nr * u) * nr) := by rw [← hsq]; field_simp; ring
      exact le_trans (min_le_right _ _)
        (by linarith [div_nonneg (sq_nonneg (B + nr * u - nr * s)) (mul_pos hd hnr).le])
  have : Nonempty {t : ℝ // 3 ≤ t} := ⟨⟨3, le_rfl⟩⟩
  have heta : min (A / B) (Real.sqrt (A / nr)) ≤ classicalZeroFreeEta c Q n x :=
    le_ciInf fun ⟨t, ht⟩ ↦ by
      rw [Real.log_mul (by linarith) (pow_pos (by linarith) n).ne', Real.log_pow]
      exact hphi (Real.log t) (Real.log_nonneg (by linarith))
  have hexp := Real.exp_le_exp.mpr (neg_le_neg heta)
  rcases min_cases (A / B) (Real.sqrt (A / nr)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, show -(A / B) = -c * Real.log x / Real.log (Q : ℝ) by ring] at hexp
    linarith [Real.exp_pos (-Real.sqrt (c * Real.log x / nr))]
  · rw [hmin] at hexp; linarith [Real.exp_pos (-c * Real.log x / Real.log (Q : ℝ))]

/-- **Dyadic Siegel-repulsion decay bound (under standard Lean axioms)**. -/
theorem siegelRepulsionFactor_mul_rpow_neg_quarter_le {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (hQ : 2 ≤ abelianAnalyticConductor K L) {β₁ T : ℝ} (hβ₁ : β₁ < 1) (hT : 1 ≤ T) :
    min 1 ((1 - β₁) * Real.log ((abelianAnalyticConductor K L : ℝ) *
      T ^ Module.finrank ℚ K)) * T ^ (-(1 / 4 : ℝ)) ≤
      7 * (1 - β₁) * Real.log (abelianAnalyticConductor K L : ℝ) := by
  set Q : ℝ := (abelianAnalyticConductor K L : ℝ); set nK : ℕ := Module.finrank ℚ K
  have hQ2 : (2 : ℝ) ≤ Q := Nat.ofNat_le_cast.mpr hQ; have hQ_pos : 0 < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith); have hT_pos : 0 < T := by linarith
  have hrpow : 0 < T ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hT_pos _
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT : Real.log T * T ^ (-(1 / 4 : ℝ)) ≤ 4 := by
    have hq := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (1 / 4 : ℝ))).trans
      (by linarith : T ^ (1 / 4 : ℝ) - 1 ≤ T ^ (1 / 4 : ℝ))
    rw [Real.log_rpow hT_pos] at hq
    exact (mul_le_mul_of_nonneg_right (by linarith : Real.log T ≤ 4 * T ^ (1 / 4 : ℝ))
      hrpow.le).trans_eq (by rw [mul_assoc, ← Real.rpow_add hT_pos]; norm_num)
  have hnK_le : (nK : ℝ) ≤ (3 / 2 : ℝ) * Real.log Q := by
    by_cases hn1 : nK = 1
    · rw [hn1, Nat.cast_one]; linarith [hlog2, Real.log_le_log (by norm_num) hQ2]
    · have hn2 : 2 ≤ nK := by have := Module.finrank_pos (R := ℚ) (M := K); omega
      have hpow : nK ^ nK ≤ abelianAnalyticConductor K L := by
        rw [abelianAnalyticConductor_def]
        exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_le_mul
          (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
          (ClassFieldTheory.one_le_maxConductorNorm K L))
      have hlp : (nK : ℝ) * Real.log nK ≤ Real.log Q := by
        rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by positivity) nK)
          (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hpow)
      have hl := hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ nK))
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg nK)]
  calc min 1 ((1 - β₁) * Real.log (Q * T ^ nK)) * T ^ (-(1 / 4 : ℝ))
      ≤ ((1 - β₁) * Real.log (Q * T ^ nK)) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hrpow.le
    _ = (1 - β₁) * (Real.log Q * T ^ (-(1 / 4 : ℝ)) +
          (nK : ℝ) * (Real.log T * T ^ (-(1 / 4 : ℝ)))) := by
          rw [Real.log_mul hQ_pos.ne' (pow_pos hT_pos nK).ne', Real.log_pow]; ring
    _ ≤ (1 - β₁) * (Real.log Q * 1 + (nK : ℝ) * 4) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)) hlogQ.le)
        (mul_le_mul_of_nonneg_left hlogT (Nat.cast_nonneg nK))) (by linarith)
    _ ≤ 7 * (1 - β₁) * Real.log Q := by nlinarith

/-- **Bilateral Laplace transform** `F(s) = ∫ u : ℝ, f(u) * exp(-s * u) du`. -/
def bilatLaplace (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ u : ℝ, (f u : ℂ) * Complex.exp (-s * (u : ℂ))

/-- Definitional expansion of `bilatLaplace f s`. -/
theorem bilatLaplace_def (f : ℝ → ℝ) (s : ℂ) :
    bilatLaplace f s = ∫ u : ℝ, (f u : ℂ) * Complex.exp (-s * (u : ℂ)) := (rfl)

/-- Value of the bilateral Laplace transform `bilatLaplace f` at `0`. -/
@[simp, grind =] theorem bilatLaplace_zero (f : ℝ → ℝ) :
    bilatLaplace f 0 = ∫ u : ℝ, (f u : ℂ) := by simp [bilatLaplace_def]

/-- **Admissible contour weight**: continuous real weight supported in `[0, 1]` whose bilateral
Laplace transform satisfies `‖bilatLaplace f s‖ ≤ C / (1 + ‖s‖)^2` on `|Re(s)| ≤ 2`. -/
def IsAdmissibleContourWeight (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ u : ℝ, u ∉ Set.Icc 0 1 → f u = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → ‖bilatLaplace f s‖ ≤ C / (1 + ‖s‖) ^ 2

/-- Characterization of `IsAdmissibleContourWeight f` in terms of continuity, support in `[0, 1]`,
and quadratic bilateral-Laplace decay on the strip `|Re(s)| ≤ 2`. -/
@[grind =] theorem isAdmissibleContourWeight_iff (f : ℝ → ℝ) :
    IsAdmissibleContourWeight f ↔ Continuous f ∧ (∀ u : ℝ, u ∉ Set.Icc 0 1 → f u = 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → ‖bilatLaplace f s‖ ≤ C / (1 + ‖s‖) ^ 2 := Iff.rfl

/-- Every admissible contour weight vanishes at `0`. -/
theorem IsAdmissibleContourWeight.apply_zero {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) :
    f 0 = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [neg_zero] using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg
  have hzero (n : ℕ) : f (-(((n : ℝ) + 1)⁻¹)) = 0 :=
    hf.2.1 _ fun hm ↦ by linarith [hm.1, (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  exact tendsto_nhds_unique ((hf.1.tendsto 0).comp hlim) (by simp [Function.comp_def, hzero])

/-- Canonical tent contour weight `f(u) = max 0 (1 - |2 u - 1|)` on `[0, 1]`. -/
def tentContourWeight (u : ℝ) : ℝ := max 0 (1 - |2 * u - 1|)

/-- Definitional expansion of `tentContourWeight u`. -/
theorem tentContourWeight_def (u : ℝ) : tentContourWeight u = max 0 (1 - |2 * u - 1|) := (rfl)

/-- The canonical tent contour weight `tentContourWeight` is nonzero. -/
theorem tentContourWeight_ne_zero : tentContourWeight ≠ 0 := fun h ↦ by
  have h1 := congrFun h (1 / 2); norm_num [tentContourWeight_def] at h1

private lemma tentContourWeight_zero_out {u : ℝ} (hu : u ∉ Set.Icc 0 1) :
    tentContourWeight u = 0 := by
  simp only [tentContourWeight, max_eq_left_iff]; rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h0 | h1
  · linarith [abs_of_neg (by linarith : 2 * u - 1 < 0)]
  · linarith [abs_of_pos (by linarith : 0 < 2 * u - 1)]

private lemma continuous_tentContourWeight : Continuous tentContourWeight := by
  simpa [funext tentContourWeight_def] using
    (continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).sub
      continuous_const).abs))

/-- Closed-form bilateral Laplace transform of `tentContourWeight` for `s ≠ 0`. -/
theorem bilatLaplace_tentContourWeight {s : ℂ} (hs : s ≠ 0) :
    bilatLaplace tentContourWeight s =
      (2 - 4 * Complex.exp (-s / 2) + 2 * Complex.exp (-s)) / s ^ 2 := by
  let g : ℝ → ℂ := fun u ↦ (tentContourWeight u : ℂ) * Complex.exp (-s * (u : ℂ))
  have hint : MeasureTheory.Integrable g :=
    ((Complex.continuous_ofReal.comp continuous_tentContourWeight).mul
      (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [tentContourWeight_zero_out hnot]))
  have hlin (a b c d : ℝ) (hab : a ≤ b)
      (hfg : ∀ u ∈ Set.Icc a b, tentContourWeight u = c * u + d) :
      ∫ u in a..b, g u =
        (-((c * (b : ℂ) + d) / s + c / s ^ 2) * Complex.exp (-s * (b : ℂ))) -
        (-((c * (a : ℂ) + d) / s + c / s ^ 2) * Complex.exp (-s * (a : ℂ))) := by
    rw [intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ ((c : ℂ) * (x : ℂ) + (d : ℂ)) * Complex.exp (-s * (x : ℂ)))
      fun u hu ↦ by rw [Set.uIcc_of_le hab] at hu; dsimp only [g]; rw [hfg u hu]; push_cast; rfl]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -((c * (x : ℂ) + d) / s + c / s ^ 2)) (-(c / s)) u :=
        ((((((Complex.ofRealCLM.hasDerivAt).const_mul (c : ℂ)).add_const (d : ℂ)).div_const
          s).add_const ((c : ℂ) / s ^ 2)).fun_neg).congr_deriv (by simp)
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
          ((-s) * Complex.exp (-s * (u : ℂ))) u := by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul (-s)).cexp
      exact (h1.mul h2).congr_deriv (by
        have hcoeff :
            -(↑c / s) + -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s) = ↑c * ↑u + ↑d := by
          field_simp [hs]
          ring
        calc
          -(↑c / s) * Complex.exp (-s * ↑u) +
              -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s * Complex.exp (-s * ↑u))
            = (-(↑c / s) + -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s)) *
                Complex.exp (-s * ↑u) := by ring
          _ = (↑c * ↑u + ↑d) * Complex.exp (-s * ↑u) := by rw [hcoeff]))
      ((by fun_prop : Continuous _).intervalIntegrable a b)
  rw [bilatLaplace_def, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [tentContourWeight_zero_out hu]),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      hint.intervalIntegrable hint.intervalIntegrable,
    hlin 0 (1 / 2) 2 0 (by norm_num) (fun u hu ↦ by
      rw [tentContourWeight_def, abs_of_nonpos (by linarith [hu.2] : 2 * u - 1 ≤ 0),
        max_eq_right (by linarith [hu.1] : (0 : ℝ) ≤ 1 - -(2 * u - 1))]; ring),
    hlin (1 / 2) 1 (-2) 2 (by norm_num) (fun u hu ↦ by
      rw [tentContourWeight_def, abs_of_nonneg (by linarith [hu.1] : 0 ≤ 2 * u - 1),
        max_eq_right (by linarith [hu.2] : (0 : ℝ) ≤ 1 - (2 * u - 1))]; ring)]
  push_cast; rw [show -s * (1 / 2 : ℂ) = -s / 2 by ring]
  simp only [mul_zero, Complex.exp_zero, mul_one]; field_simp [hs]; ring

/-- **Positive witness for `IsAdmissibleContourWeight` (under standard Lean axioms)**. -/
theorem isAdmissibleContourWeight_tentContourWeight :
    IsAdmissibleContourWeight tentContourWeight := by
  refine ⟨continuous_tentContourWeight, fun _ hu ↦ tentContourWeight_zero_out hu,
    32 * Real.exp 2, by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  by_cases hnorm : 1 ≤ ‖s‖
  · rw [bilatLaplace_tentContourWeight (fun h ↦ by subst h; norm_num at hnorm), norm_div, norm_pow]
    have he1 : ‖Complex.exp (-s / 2)‖ ≤ Real.exp 2 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp; linarith)
    have he2 : ‖Complex.exp (-s)‖ ≤ Real.exp 2 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp; linarith)
    have h1e : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hnum : ‖2 - 4 * Complex.exp (-s / 2) + 2 * Complex.exp (-s)‖ ≤ 8 * Real.exp 2 := by
      have h1 := norm_add_le (2 - 4 * Complex.exp (-s / 2)) (2 * Complex.exp (-s))
      have h2 := norm_sub_le (2 : ℂ) (4 * Complex.exp (-s / 2))
      simp only [norm_mul, Complex.norm_ofNat] at h1 h2; linarith
    exact (div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith : (1 + ‖s‖) ^ 2 / 4 ≤
      ‖s‖ ^ 2)).trans_eq (by field_simp; ring)
  · push Not at hnorm
    have hbd (u : ℝ) : ‖(tentContourWeight u : ℂ) * Complex.exp (-s * (u : ℂ))‖ ≤
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ Real.exp 2) u := by
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp]
        have hnn : 0 ≤ tentContourWeight u := le_max_left _ _
        have hle : tentContourWeight u ≤ 1 :=
          max_le (by norm_num) (by linarith [abs_nonneg (2 * u - 1)])
        simpa using mul_le_mul (abs_le.mpr ⟨by linarith, hle⟩)
          (Real.exp_le_exp.mpr (by simp; nlinarith [hu.1, hu.2]) :
            Real.exp ((-s * (u : ℂ)).re) ≤ Real.exp 2) (Real.exp_nonneg _) zero_le_one
      · rw [Set.indicator_of_notMem hu, tentContourWeight_zero_out hu]; simp
    have hint : ‖bilatLaplace tentContourWeight s‖ ≤ Real.exp 2 :=
      (MeasureTheory.norm_integral_le_of_norm_le ((MeasureTheory.integrableOn_const
        (hs := by simp)).integrable_indicator measurableSet_Icc)
        (Eventually.of_forall hbd)).trans_eq
        (by rw [MeasureTheory.integral_indicator measurableSet_Icc]; simp)
    exact (by linarith [hint, Real.exp_pos 2] : ‖bilatLaplace tentContourWeight s‖ ≤
      (32 * Real.exp 2) / 4).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [norm_nonneg s]))

/-- **Negative witness for `IsAdmissibleContourWeight` (under standard Lean axioms)**. -/
theorem not_isAdmissibleContourWeight_const_one :
    ¬ IsAdmissibleContourWeight (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦ by
  have h1 := h.2.1 2 (by norm_num); norm_num at h1

end TauCeti.LFunctions
