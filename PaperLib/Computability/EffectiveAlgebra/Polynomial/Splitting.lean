module

public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Computability.RE

/-!
# Rational Root Decidability and Rabin's Splitting Algorithm

Gauss--Kronecker effective root-decidability theorems over finite semirings, `ℤ`, and `ℚ`,
together with Rabin's splitting algorithm characterization, computable monic irreducible
factorization over computable fields, finite-field instances, and positive/negative witnesses.

## Main declarations

- `Polynomial.HasRoot`, `Polynomial.rePred_hasRoot`, `Polynomial.computablePred_hasRoot_of_finite`,
  `Polynomial.computablePred_hasRoot_int`, `Polynomial.computablePred_hasRoot_rat`:
  c.e. root existence and Gauss--Kronecker root decidability over finite semirings, `ℤ`, and `ℚ`.
- `Polynomial.HasSplittingAlgorithm`, `RingEquiv.hasSplittingAlgorithm`,
  `RingEquiv.hasSplittingAlgorithm_iff`, `Polynomial.computablePred_isUnit`,
  `Polynomial.rePred_reducible`, `Polynomial.rePred_not_irreducible`,
  `Polynomial.hasSplittingAlgorithm_iff_rePred_irreducible`,
  `Polynomial.monicIrreducibleFactors`, `Polynomial.computable_monicIrreducibleFactors`,
  `Polynomial.leadingCoeff_mul_prod_monicIrreducibleFactors`,
  `Polynomial.computablePred_hasRoot_of_hasSplittingAlgorithm`,
  `Polynomial.instHasSplittingAlgorithmOfFinite`,
  `Polynomial.exists_hasRoot_and_hasSplittingAlgorithm_witnesses`,
  `Polynomial.exists_field_not_hasSplittingAlgorithm`: Rabin's splitting criterion, computable
  monic irreducible factorization, root decidability, finite-field instances, and witnesses.
-/

public section

open Encodable Polynomial

namespace Polynomial

/-! ### Gauss--Kronecker effective root decidability -/

section Roots

/-- Root-existence predicate on `R[X]`: `f.HasRoot` holds when `∃ a : R, f.IsRoot a`. -/
def HasRoot {R : Type*} [Semiring R] (f : R[X]) : Prop := ∃ a : R, f.IsRoot a

/-- Definitional unfolding of `Polynomial.HasRoot`. -/
theorem hasRoot_def {R : Type*} [Semiring R] (f : R[X]) : f.HasRoot ↔ ∃ a : R, f.IsRoot a :=
  Iff.rfl

/-- `f.HasRoot` holds iff `f.eval a = 0` for some `a : R`. -/
@[simp, grind =] theorem hasRoot_iff {R : Type*} [Semiring R] {f : R[X]} :
    f.HasRoot ↔ ∃ a : R, f.eval a = 0 := Iff.rfl

/-- The zero polynomial has a root in every semiring (`0`). -/
theorem hasRoot_zero {R : Type*} [Semiring R] : (0 : R[X]).HasRoot := ⟨0, eval_zero⟩

/-- Push a polynomial root forward along any semiring homomorphism `φ : R →+* S`. -/
theorem HasRoot.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {f : R[X]}
    (hf : f.HasRoot) : (f.map φ).HasRoot := by
  rcases hf with ⟨a, ha⟩
  exact ⟨φ a, by rw [IsRoot.def, eval_map, eval₂_hom, ha, map_zero]⟩

/-- `Polynomial.HasRoot` is invariant under pushing coefficients along any `R ≃+* S`. -/
@[grind =] theorem hasRoot_mapEquiv_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {f : R[X]} : (mapEquiv e f).HasRoot ↔ f.HasRoot :=
  ⟨fun h ↦ by
    have h' := h.map (e.symm : S →+* R)
    rwa [mapEquiv_apply, map_map, RingEquiv.symm_comp, map_id] at h',
    fun h ↦ h.map (e : R →+* S)⟩

/-- Over every computable semiring `R`, `Polynomial.HasRoot : R[X] → Prop` is c.e. -/
theorem rePred_hasRoot {R : Type*} [Semiring R] [Primcodable R] [IsComputableSemiring R] :
    REPred (HasRoot : R[X] → Prop) :=
  PaperLib.REPred.exists_primcodable
    ((computable₂_eval.comp Computable.snd Computable.fst).computablePred_eq
      (Computable.const 0)).to_re

/-- Over every finite computable semiring `R`, `Polynomial.HasRoot : R[X] → Prop` is computable. -/
theorem computablePred_hasRoot_of_finite {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] [Finite R] : ComputablePred (HasRoot : R[X] → Prop) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  exact (PaperLib.ComputablePred.exists_mem_list (Computable.const Finset.univ.toList)
    ((computable₂_eval.comp Computable.snd Computable.fst).computablePred_eq
      (Computable.const 0))).of_eq fun _ ↦ by simp

private def intCandidates (b : ℕ) : List ℤ :=
  (List.range (b + 1)).map Int.ofNat ++ (List.range b).map Int.negSucc

private lemma mem_intCandidates_iff {z : ℤ} {b : ℕ} : z ∈ intCandidates b ↔ z.natAbs ≤ b := by
  dsimp only [intCandidates]; rw [List.mem_append, List.mem_map, List.mem_map]
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, List.mem_range, Int.natAbs_natCast]
    refine ⟨?_, fun hn ↦ Or.inl ⟨n, by omega, rfl⟩⟩
    rintro (⟨m, hm, hmn⟩ | ⟨_, _, hmn⟩)
    · have : m = n := by exact_mod_cast hmn
      omega
    · cases hmn
  | negSucc n =>
    simp only [List.mem_range, Int.natAbs_negSucc]
    refine ⟨?_, fun hn ↦ Or.inr ⟨n, by omega, rfl⟩⟩
    rintro (⟨_, _, hmn⟩ | ⟨m, hm, hmn⟩) <;> [cases hmn; (injection hmn with hmn'; omega)]

private lemma primrec_intCandidates : Primrec intCandidates :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
      (Computability.primrec_int_ofNat.comp Primrec.snd).to₂)
    (Primrec.list_map Primrec.list_range
      (Computability.primrec_int_negSucc.comp Primrec.snd).to₂)

/-- **Gauss--Kronecker Integer Root Decidability**: `Polynomial.HasRoot : ℤ[X] → Prop` is
computable. -/
theorem computablePred_hasRoot_int : ComputablePred (HasRoot : ℤ[X] → Prop) := by
  have hcands : Computable fun f : ℤ[X] ↦ intCandidates (f.eval 0).natAbs :=
    primrec_intCandidates.to_comp.comp (Computability.primrec_int_natAbs.to_comp.comp
      (computable₂_eval.comp (Computable.const 0) Computable.id))
  refine (PaperLib.ComputablePred.exists_mem_list hcands
    ((computable₂_eval.comp Computable.snd Computable.fst).computablePred_eq
      (Computable.const 0))).of_eq fun f ↦ ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  by_cases hf0 : f.eval 0 = 0
  · exact ⟨0, mem_intCandidates_iff.mpr (by simp), hf0⟩
  · have hdvd : z ∣ f.eval z - f.eval 0 := by simpa using sub_dvd_eval_sub z 0 f
    rw [hz, zero_sub, dvd_neg] at hdvd
    exact ⟨z, mem_intCandidates_iff.mpr (Int.natAbs_le_of_dvd_ne_zero hdvd hf0), hz⟩

/-- **Gauss--Kronecker Rational Root Decidability**: `Polynomial.HasRoot : ℚ[X] → Prop` is
computable. -/
theorem computablePred_hasRoot_rat : ComputablePred (HasRoot : ℚ[X] → Prop) := by
  rw [ComputablePred.computable_iff_re_compl_re']; refine ⟨rePred_hasRoot, ?_⟩
  have hcastPoly : Computable fun F : ℤ[X] ↦ F.map (Int.castRingHom ℚ) :=
    computable_map (Computability.computable_rat_ofInt.of_eq fun _ ↦ rfl)
  have hcands : Primrec fun F : ℤ[X] ↦ intCandidates (F.coeff 0).natAbs :=
    primrec_intCandidates.comp (Computability.primrec_int_natAbs.comp
      (primrec₂_coeff.comp Primrec.id (Primrec.const 0)))
  have hdlist : Primrec fun F : ℤ[X] ↦ intCandidates F.leadingCoeff.natAbs :=
    primrec_intCandidates.comp (Computability.primrec_int_natAbs.comp primrec_leadingCoeff)
  have hpair : Primrec fun F : ℤ[X] ↦ (intCandidates (F.coeff 0).natAbs).flatMap fun u ↦
      (intCandidates F.leadingCoeff.natAbs).map (u, ·) :=
    Primrec.list_flatMap hcands (Primrec.list_map (hdlist.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  have hM0 : ComputablePred fun x : ℚ[X] × (ℤ × ℤ[X]) ↦ x.2.1 ≠ 0 :=
    ((Computable.fst.comp Computable.snd).computablePred_eq (Computable.const 0)).not
  have hscale : ComputablePred fun x : ℚ[X] × (ℤ × ℤ[X]) ↦
      x.2.2.map (Int.castRingHom ℚ) = x.2.1 • x.1 :=
    (hcastPoly.comp (Computable.snd.comp Computable.snd)).computablePred_eq
      ((Computable.fst.comp Computable.snd).zsmul Computable.fst)
  have hF0 : ComputablePred fun x : ℚ[X] × (ℤ × ℤ[X]) ↦ x.2.2.coeff 0 ≠ 0 :=
    ((computable₂_coeff.comp (Computable.snd.comp Computable.snd)
      (Computable.const 0)).computablePred_eq (Computable.const 0)).not
  have hno_cand : ComputablePred fun x : ℚ[X] × (ℤ × ℤ[X]) ↦
      ∀ uv ∈ (intCandidates (x.2.2.coeff 0).natAbs).flatMap (fun u ↦
        (intCandidates x.2.2.leadingCoeff.natAbs).map (u, ·)),
          x.1.eval (Rat.divInt uv.1 uv.2) ≠ 0 :=
    ComputablePred.forall_mem_list (hpair.to_comp.comp (Computable.snd.comp Computable.snd))
      (((computable₂_eval.comp (Computability.computable_divInt.comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (Computable.fst.comp Computable.fst)).computablePred_eq (Computable.const 0)).not)
  refine (PaperLib.REPred.exists_primcodable
    (hM0.and (hscale.and (hF0.and hno_cand))).to_re).of_eq fun f ↦ ⟨?_, fun hno ↦ ?_⟩
  · rintro ⟨⟨M, F⟩, _, hMF, hF0_ne, hall⟩ ⟨q, hq⟩
    dsimp only at hMF hF0_ne hall
    have ha : aeval q F = 0 := by
      rw [aeval_def, ← eval_map, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hMF,
        eval_smul, zsmul_eq_mul, hq, mul_zero]
    have hFlc_ne : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h ↦ hF0_ne (by simp [h])
    have hu := Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root ha) hF0_ne
    have hv := Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root ha) hFlc_ne
    have hmem : (IsFractionRing.num ℤ q, (IsFractionRing.den ℤ q : ℤ)) ∈
        (intCandidates (F.coeff 0).natAbs).flatMap (fun u ↦
          (intCandidates F.leadingCoeff.natAbs).map (u, ·)) :=
      List.mem_flatMap.mpr ⟨IsFractionRing.num ℤ q, mem_intCandidates_iff.mpr hu,
        List.mem_map.mpr ⟨(IsFractionRing.den ℤ q : ℤ), mem_intCandidates_iff.mpr hv, rfl⟩⟩
    refine hall _ hmem ?_
    dsimp only; rw [Rat.divInt_eq_div]
    have hmk : (IsFractionRing.num ℤ q : ℚ) / (IsFractionRing.den ℤ q : ℤ) = q :=
      IsFractionRing.mk'_num_den' ℤ q
    rwa [hmk]
  · let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
    obtain ⟨b, hbM, hbf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
    have hb0 : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbM
    refine ⟨(b, F), hb0, hbf, fun hc0 ↦ hno ⟨0, ?_⟩, fun uv _ hq ↦ hno ⟨_, hq⟩⟩
    have h0 : (F.map (Int.castRingHom ℚ)).eval 0 = 0 := by
      rw [eval_map, eval₂_at_zero, hc0, map_zero]
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hbf, eval_smul, zsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hb0)

end Roots

/-! ### Rabin's splitting algorithm characterization and computable factorization -/

section SplittingAlgorithm

/-- A computable field `K` possesses a splitting algorithm when `Irreducible : K[X] → Prop` is
computable on `K[X]`. -/
class HasSplittingAlgorithm (K : Type*) [Field K] [Primcodable K] : Prop where
  /-- Irreducibility of univariate polynomials over `K` is a computable predicate. -/
  computablePred_irreducible : ComputablePred (Irreducible : K[X] → Prop)

/-- Characterization of `HasSplittingAlgorithm K` by computability of `Irreducible` on `K[X]`. -/
@[simp, grind =] theorem hasSplittingAlgorithm_iff {K : Type*} [Field K] [Primcodable K] :
    HasSplittingAlgorithm K ↔ ComputablePred (Irreducible : K[X] → Prop) :=
  ⟨fun h ↦ h.computablePred_irreducible, fun h ↦ ⟨h⟩⟩

/-- Extract `ComputablePred (Irreducible : K[X] → Prop)` from `[HasSplittingAlgorithm K]`. -/
theorem computablePred_irreducible {K : Type*} [Field K] [Primcodable K]
    [HasSplittingAlgorithm K] : ComputablePred (Irreducible : K[X] → Prop) :=
  HasSplittingAlgorithm.computablePred_irreducible

/-- Transport `Polynomial.HasSplittingAlgorithm` forward along a computable field isomorphism. -/
theorem _root_.RingEquiv.hasSplittingAlgorithm {K L : Type*} [Field K] [Primcodable K]
    [Field L] [Primcodable L] [HasSplittingAlgorithm K] (e : K ≃+* L) (he : _root_.Computable e) :
    HasSplittingAlgorithm L := by
  have hsymm : _root_.Computable (e.symm : L →+* K) :=
    Equiv.computable_symm_of_computable (e := e.toEquiv) he
  refine ⟨(ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (computable_map hsymm)) computablePred_irreducible).of_eq fun f ↦ ?_⟩
  simpa [mapEquiv_apply] using (MulEquiv.irreducible_iff (mapEquiv e.symm) (x := f))

/-- Computable field isomorphisms preserve `Polynomial.HasSplittingAlgorithm` in both directions. -/
theorem _root_.RingEquiv.hasSplittingAlgorithm_iff {K L : Type*} [Field K] [Primcodable K]
    [Field L] [Primcodable L] (e : K ≃+* L) (he : _root_.Computable e) :
    HasSplittingAlgorithm K ↔ HasSplittingAlgorithm L :=
  ⟨fun h ↦ @RingEquiv.hasSplittingAlgorithm K L _ _ _ _ h e he, fun h ↦
    @RingEquiv.hasSplittingAlgorithm L K _ _ _ _ h e.symm
      (Equiv.computable_symm_of_computable (e := e.toEquiv) he)⟩

/-- Over any `Primcodable` field `K`, `IsUnit : K[X] → Prop` is computable. -/
theorem computablePred_isUnit {K : Type*} [Field K] [Primcodable K] :
    ComputablePred (IsUnit : K[X] → Prop) :=
  ((Primrec.eq.comp primrec_degree (Primrec.const (0 : WithBot ℕ))).computablePred).of_eq
    fun _ ↦ isUnit_iff_degree_eq_zero.symm

/-- Over any computable field `K`, the nonconstant reducibility set
`{f : K[X] | f ≠ 0 ∧ ¬ IsUnit f ∧ ¬ Irreducible f}` is computably enumerable. -/
theorem rePred_reducible {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    REPred fun f : K[X] ↦ f ≠ 0 ∧ ¬ IsUnit f ∧ ¬ Irreducible f := by
  have hu1 := ComputablePred.computable_of_manyOneReducible (α := K[X] × (K[X] × K[X]))
    (ManyOneReducible.mk _ (Computable.fst.comp Computable.snd)) computablePred_isUnit
  have hu2 := ComputablePred.computable_of_manyOneReducible (α := K[X] × (K[X] × K[X]))
    (ManyOneReducible.mk _ (Computable.snd.comp Computable.snd)) computablePred_isUnit
  have hmul : ComputablePred fun p : K[X] × (K[X] × K[X]) ↦ p.2.1 * p.2.2 = p.1 :=
    ((Computable.fst.comp Computable.snd).mul
      (Computable.snd.comp Computable.snd)).computablePred_eq Computable.fst
  have hnz : ComputablePred fun f : K[X] ↦ f ≠ 0 :=
    (Computable.id.computablePred_eq (Computable.const 0)).not
  refine (hnz.to_re.and (computablePred_isUnit.not.to_re.and
    (PaperLib.REPred.exists_primcodable (hu1.not.and (hu2.not.and hmul)).to_re))).of_eq fun f ↦
    ⟨fun ⟨hf0, hnu, ⟨g, h⟩, hg, hh, hgh⟩ ↦ ⟨hf0, hnu, fun hirr ↦
      (hirr.isUnit_or_isUnit hgh.symm).elim hg hh⟩,
    fun ⟨hf0, hnu, hnirr⟩ ↦ ⟨hf0, hnu, ?_⟩⟩
  rw [irreducible_iff, not_and_or] at hnirr
  rcases hnirr with h1 | h2
  · exact (h1 hnu).elim
  · push Not at h2; obtain ⟨g, h, hgh, hg, hh⟩ := h2; exact ⟨(g, h), hg, hh, hgh.symm⟩

/-- Over any computable field `K`, `fun f : K[X] ↦ ¬ Irreducible f` is computably enumerable. -/
theorem rePred_not_irreducible {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    REPred fun f : K[X] ↦ ¬ Irreducible f := by
  refine ((PaperLib.ComputablePred.or (Computable.id.computablePred_eq (Computable.const 0))
    computablePred_isUnit).to_re.or rePred_reducible).of_eq fun f ↦ ⟨fun h ↦ ?_, fun hnirr ↦ ?_⟩
  · rcases h with (rfl | hu) | ⟨_, _, hnirr⟩
    · exact not_irreducible_zero
    · exact fun hirr ↦ hirr.not_isUnit hu
    · exact hnirr
  · by_cases hf0 : f = 0 <;> [exact Or.inl (Or.inl hf0); skip]
    by_cases hu : IsUnit f <;> [exact Or.inl (Or.inr hu); exact Or.inr ⟨hf0, hu, hnirr⟩]

/-- **Rabin's Splitting Algorithm Characterization**: over any computable field `K`,
`HasSplittingAlgorithm K ↔ REPred (Irreducible : K[X] → Prop)`. -/
theorem hasSplittingAlgorithm_iff_rePred_irreducible {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] : HasSplittingAlgorithm K ↔ REPred (Irreducible : K[X] → Prop) := by
  rw [hasSplittingAlgorithm_iff, ComputablePred.computable_iff_re_compl_re']
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rePred_not_irreducible⟩⟩

private noncomputable def factorSelectorRel {K : Type*} [Field K]
    (f : K[X]) (L : List K[X]) : Prop :=
  (f = 0 ∧ L = []) ∨
  (f ≠ 0 ∧ (∀ p ∈ L, p.leadingCoeff = 1 ∧ Irreducible p) ∧ C f.leadingCoeff * L.prod = f)

private lemma exists_computable_monicIrreducibleFactors {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] :
    ∃ F : K[X] → List K[X], Computable F ∧ ∀ f : K[X], factorSelectorRel f (F f) := by
  have hf0 : ComputablePred fun p : K[X] × List K[X] ↦ p.1 = 0 :=
    Computable.fst.computablePred_eq (Computable.const 0)
  have hL0 : ComputablePred fun p : K[X] × List K[X] ↦ p.2 = [] :=
    Computable.snd.computablePred_eq (Computable.const [])
  have hall : ComputablePred fun p : K[X] × List K[X] ↦
      ∀ q ∈ p.2, q.leadingCoeff = 1 ∧ Irreducible q :=
    ComputablePred.forall_mem_list Computable.snd
      (((computable_leadingCoeff.comp Computable.snd).computablePred_eq (Computable.const 1)).and
        (ComputablePred.computable_of_manyOneReducible
          (ManyOneReducible.mk _ Computable.snd) computablePred_irreducible))
  have hprod : ComputablePred fun p : K[X] × List K[X] ↦ C p.1.leadingCoeff * p.2.prod = p.1 :=
    ((computable_C.comp (computable_leadingCoeff.comp Computable.fst)).mul
      (Computable.list_prod Computable.snd)).computablePred_eq Computable.fst
  obtain ⟨sel, hsel, hsound, hdom⟩ := PaperLib.REPred.exists_partrec_selector
    (R := factorSelectorRel (K := K))
    (PaperLib.ComputablePred.or (hf0.and hL0) (hf0.not.and (hall.and hprod))).to_re
  have htot : ∀ f : K[X], (sel f).Dom := fun f ↦ (hdom f).mpr <| by
    classical
    by_cases hf : f = 0
    · exact ⟨[], Or.inl ⟨hf, rfl⟩⟩
    · refine ⟨(UniqueFactorizationMonoid.normalizedFactors f).toList, Or.inr ⟨hf, ?_, ?_⟩⟩
      · intro p hp
        rw [Multiset.mem_toList, Polynomial.mem_normalizedFactors_iff hf] at hp
        exact ⟨hp.2.1, hp.1⟩
      · rw [Multiset.prod_toList]; exact leadingCoeff_mul_prod_normalizedFactors f
  exact ⟨fun f ↦ (sel f).get (htot f), hsel.of_eq fun f ↦ Part.eq_some_iff.mpr (Part.get_mem _),
    fun f ↦ hsound f _ (Part.get_mem (htot f))⟩

/-- Canonical computable monic irreducible factorization map `K[X] → List K[X]` over `[Field K]`
with `[HasSplittingAlgorithm K]`. -/
noncomputable def monicIrreducibleFactors {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] (f : K[X]) : List K[X] :=
  exists_computable_monicIrreducibleFactors.choose f

/-- Complete dichotomy specification of `Polynomial.monicIrreducibleFactors`. -/
theorem monicIrreducibleFactors_def {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] (f : K[X]) :
    (f = 0 ∧ monicIrreducibleFactors f = []) ∨
      (f ≠ 0 ∧ (∀ p ∈ monicIrreducibleFactors f, p.Monic ∧ Irreducible p) ∧
        C f.leadingCoeff * (monicIrreducibleFactors f).prod = f) :=
  exists_computable_monicIrreducibleFactors.choose_spec.2 f

/-- `monicIrreducibleFactors` is computable when `K` has a splitting algorithm. -/
theorem computable_monicIrreducibleFactors {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] :
    Computable (monicIrreducibleFactors : K[X] → List K[X]) :=
  exists_computable_monicIrreducibleFactors.choose_spec.1

/-- The monic irreducible factor list of `0 : K[X]` is empty. -/
@[simp, grind =] theorem monicIrreducibleFactors_zero {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] :
    monicIrreducibleFactors (0 : K[X]) = [] := by
  rcases monicIrreducibleFactors_def (0 : K[X]) with ⟨_, hL⟩ | ⟨h0, _⟩ <;>
    [exact hL; exact (h0 rfl).elim]

/-- Every member of `monicIrreducibleFactors f` is monic and irreducible. -/
theorem mem_monicIrreducibleFactors {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] {f p : K[X]}
    (hp : p ∈ monicIrreducibleFactors f) : p.Monic ∧ Irreducible p := by
  rcases monicIrreducibleFactors_def f with ⟨_, hL⟩ | ⟨_, hall, _⟩
  · rw [hL] at hp; cases hp
  · exact hall p hp

/-- For every polynomial `f : K[X]`, `C f.leadingCoeff * (monicIrreducibleFactors f).prod = f`. -/
@[simp, grind =] theorem leadingCoeff_mul_prod_monicIrreducibleFactors {K : Type*} [Field K]
    [Primcodable K] [IsComputableRing K] [HasSplittingAlgorithm K] (f : K[X]) :
    C f.leadingCoeff * (monicIrreducibleFactors f).prod = f := by
  rcases monicIrreducibleFactors_def f with ⟨rfl, hL⟩ | ⟨_, _, hprod⟩ <;> [simp [hL]; exact hprod]

/-- A nonzero polynomial `f : K[X]` has a root in `K` if and only if `monicIrreducibleFactors f`
contains a degree-`1` factor. -/
theorem hasRoot_iff_exists_degree_one_mem_monicIrreducibleFactors {K : Type*} [Field K]
    [Primcodable K] [IsComputableRing K] [HasSplittingAlgorithm K] {f : K[X]} (hf : f ≠ 0) :
    f.HasRoot ↔ ∃ p ∈ monicIrreducibleFactors f, p.degree = 1 := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨p, hpL, hp1⟩ ↦ ?_⟩
  · have hdvd : (X - C a) ∣ C f.leadingCoeff * (monicIrreducibleFactors f).prod := by
      rw [leadingCoeff_mul_prod_monicIrreducibleFactors]; exact dvd_iff_isRoot.mpr ha
    have hprime : Prime (X - C a) := prime_of_degree_eq_one (degree_X_sub_C a)
    rcases hprime.dvd_or_dvd hdvd with hC | hLp
    · have hu := isUnit_of_dvd_unit hC (isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hf)))
      rw [isUnit_iff_degree_eq_zero, degree_X_sub_C] at hu; exact absurd hu (by decide)
    · obtain ⟨p, hpL, hxp⟩ := hprime.dvd_prod_iff.mp hLp
      obtain ⟨hpm, hpi⟩ := mem_monicIrreducibleFactors hpL
      have heq := eq_of_monic_of_associated (monic_X_sub_C a) hpm
        (associated_of_dvd_dvd hxp (hprime.irreducible.dvd_symm hpi hxp))
      exact ⟨p, hpL, heq ▸ degree_X_sub_C a⟩
  · obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one hp1
    exact ⟨a, ha.dvd (leadingCoeff_mul_prod_monicIrreducibleFactors f ▸
      (List.dvd_prod hpL).trans (dvd_mul_left _ _))⟩

/-- Whenever `K` has a splitting algorithm, `Polynomial.HasRoot : K[X] → Prop` is computable. -/
theorem computablePred_hasRoot_of_hasSplittingAlgorithm {K : Type*} [Field K] [Primcodable K]
    [IsComputableRing K] [HasSplittingAlgorithm K] :
    ComputablePred (HasRoot : K[X] → Prop) := by
  have hhas1 : ComputablePred fun f : K[X] ↦
      ∃ p ∈ monicIrreducibleFactors f, p.degree = 1 :=
    PaperLib.ComputablePred.exists_mem_list computable_monicIrreducibleFactors
      ((computable_degree.comp Computable.snd).computablePred_eq
        (Computable.const (1 : WithBot ℕ)))
  refine (PaperLib.ComputablePred.or (Computable.id.computablePred_eq (Computable.const 0))
    hhas1).of_eq fun f ↦ ?_
  by_cases hf : f = 0
  · subst hf; exact ⟨fun _ ↦ hasRoot_zero, fun _ ↦ Or.inl rfl⟩
  · rw [← hasRoot_iff_exists_degree_one_mem_monicIrreducibleFactors hf]
    exact ⟨fun h ↦ h.resolve_left hf, Or.inr⟩

/-- Every finite computable field possesses a splitting algorithm. -/
instance instHasSplittingAlgorithmOfFinite {K : Type*} [Field K] [Primcodable K] [Finite K] :
    HasSplittingAlgorithm K where
  computablePred_irreducible := by
    classical
    let _ : Fintype K := Fintype.ofFinite K
    have _ : IsComputableRing K :=
      { computable_add := (Primrec.dom_finite (Function.uncurry ((· + ·) : K → K → K))).to₂.to_comp
        computable_neg := (Primrec.dom_finite (Neg.neg : K → K)).to_comp
        computable_mul :=
          (Primrec.dom_finite (Function.uncurry ((· * ·) : K → K → K))).to₂.to_comp }
    let C : ℕ := Finset.univ.sup (encode : K → ℕ)
    let bound : ℕ → ℕ := fun d ↦ Nat.rec 0 (fun _ b ↦ Nat.pair C b + 1) d
    have hbound_mono : Monotone bound := monotone_nat_of_le_succ fun n ↦
      (Nat.right_le_pair C (bound n)).trans (Nat.le_succ _)
    have hbound_list : ∀ L : List K, encode L ≤ bound L.length := fun L ↦ by
      induction L with
      | nil => simp [bound]
      | cons a s ih =>
        rw [encode_list_cons, List.length_cons]
        change (encode a).pair (encode s) + 1 ≤ C.pair (bound s.length) + 1
        have ha : encode a ≤ C := Finset.le_sup (Finset.mem_univ a)
        generalize bound s.length = B at ih ⊢
        dsimp only [Nat.pair]; split_ifs <;> nlinarith
    have hbound_prim : Primrec bound := Primrec.nat_rec' Primrec.id (Primrec.const 0)
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const C)
        (Primrec.snd.comp Primrec.snd))).to₂
    have hcands : Primrec fun f : K[X] ↦
        (List.range (bound (natDegree f) + 1)).filterMap (decode (α := K[X])) :=
      Primrec.listFilterMap
        (Primrec.list_range.comp (Primrec.succ.comp (hbound_prim.comp primrec_natDegree)))
        (Primrec.decode.comp Primrec.snd).to₂
    have hisUnit2 : ComputablePred fun pq : K[X] × K[X] ↦ IsUnit pq.2 :=
      ComputablePred.computable_of_manyOneReducible
        (ManyOneReducible.mk _ Computable.snd) computablePred_isUnit
    have hdvd21 : ComputablePred fun pq : K[X] × K[X] ↦ pq.2 ∣ pq.1 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.snd.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_dvd
    have hprop : ComputablePred fun pq : K[X] × K[X] ↦
        pq.2 ≠ 0 ∧ ¬ IsUnit pq.2 ∧ natDegree pq.2 < natDegree pq.1 ∧ pq.2 ∣ pq.1 :=
      ((Computable.snd.computablePred_eq (Computable.const 0)).not).and
        (hisUnit2.not.and
          (((Primrec.nat_lt.comp (primrec_natDegree.comp Primrec.snd)
            (primrec_natDegree.comp Primrec.fst)).computablePred).and hdvd21))
    have hnz : ComputablePred fun f : K[X] ↦ f ≠ 0 :=
      (Computable.id.computablePred_eq (Computable.const 0)).not
    refine (hnz.and (computablePred_isUnit.not.and
      (PaperLib.ComputablePred.exists_mem_list hcands.to_comp hprop).not)).of_eq fun f ↦
      ⟨?_, fun hirr ↦ ?_⟩
    · rintro ⟨hf0, hnu, hnone⟩; refine ⟨hnu, fun a b hab ↦ ?_⟩
      by_contra! h; obtain ⟨ha, hb⟩ := h
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
      have hbp := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hb0 hb)
      have hdeg := congrArg natDegree hab; rw [natDegree_mul ha0 hb0] at hdeg
      have henc : encode a ≤ bound (natDegree f) := by
        rw [encode_eq_encode_toNormalizedList]
        exact (hbound_list _).trans
          (hbound_mono (by rw [length_toNormalizedList_of_ne_zero ha0]; omega))
      exact hnone ⟨a, List.mem_filterMap.mpr ⟨encode a, List.mem_range.mpr (by omega), encodek a⟩,
        ha0, ha, (by dsimp only; omega), ⟨b, hab⟩⟩
    · refine ⟨hirr.ne_zero, hirr.not_isUnit, ?_⟩
      rintro ⟨q, -, hq0_p, hqu, hlt_p, r, hr⟩
      dsimp only at hq0_p hqu hlt_p hr
      rcases hirr.isUnit_or_isUnit hr with hu | hu
      · exact hqu hu
      · have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hirr.ne_zero)
        have hr_nd : natDegree r = 0 :=
          natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
        have hdeg := congrArg natDegree hr
        rw [natDegree_mul hq0_p hr0, hr_nd] at hdeg; omega

/-! ### Nontrivial positive and negative witnesses -/

/-- Positive and negative witnesses for `Polynomial.HasRoot` over `ℤ` and `ℚ`, together with a
concrete nontrivial field (`ZMod 2`) possessing a splitting algorithm. -/
theorem exists_hasRoot_and_hasSplittingAlgorithm_witnesses :
    ((X - 1 : ℤ[X]).HasRoot ∧ ¬ (2 * X - 1 : ℤ[X]).HasRoot) ∧
      ((X - 1 : ℚ[X]).HasRoot ∧ ¬ (X ^ 2 + 1 : ℚ[X]).HasRoot) ∧
      (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; HasSplittingAlgorithm (ZMod 2)) := by
  refine ⟨⟨⟨1, by simp⟩, ?_⟩, ⟨⟨1, by simp⟩, ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩
    rw [IsRoot.def, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one] at hz; omega
  · rintro ⟨q, hq⟩
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hq
    nlinarith [sq_nonneg q]
  · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact inferInstance

private def posSeq (n : ℕ) : ℚ := (n : ℚ) + 2

private def negSqSeq (n : ℕ) : ℚ := -(((n : ℚ) + 1) ^ 2)

private lemma posSeq_injective : Function.Injective posSeq := fun m n h ↦ by
  exact_mod_cast (by dsimp only [posSeq] at h; linarith : (m : ℚ) = n)

private lemma negSqSeq_injective : Function.Injective negSqSeq := fun m n h ↦ by
  have h1 : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  exact_mod_cast (by dsimp only [negSqSeq] at h; nlinarith : (m : ℚ) = n)

private lemma posSeq_ne_negSqSeq (m n : ℕ) : posSeq m ≠ negSqSeq n := by
  dsimp only [posSeq, negSqSeq]; intro h; nlinarith [sq_nonneg ((n : ℚ) + 1)]

private noncomputable def ratSplitFun (A : Set ℕ) (q : ℚ) : ℚ := by
  classical
  exact if h : ∃ n ∈ A, q = posSeq n then negSqSeq h.choose
    else if h : ∃ n ∈ A, q = negSqSeq n then posSeq h.choose
    else q

private lemma ratSplitFun_posSeq_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    ratSplitFun A (posSeq n) = negSqSeq n := by
  classical
  have hex : ∃ k ∈ A, posSeq n = posSeq k := ⟨n, hn, rfl⟩
  simp only [ratSplitFun, hex, ↓reduceDIte]
  exact congrArg negSqSeq (posSeq_injective hex.choose_spec.2).symm

private lemma ratSplitFun_negSqSeq_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    ratSplitFun A (negSqSeq n) = posSeq n := by
  classical
  have hno : ¬ ∃ k ∈ A, negSqSeq n = posSeq k := fun ⟨k, _, hk⟩ ↦ posSeq_ne_negSqSeq k n hk.symm
  have hex : ∃ k ∈ A, negSqSeq n = negSqSeq k := ⟨n, hn, rfl⟩
  simp only [ratSplitFun, hno, hex, ↓reduceDIte]
  exact congrArg posSeq (negSqSeq_injective hex.choose_spec.2).symm

private lemma ratSplitFun_posSeq_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    ratSplitFun A (posSeq n) = posSeq n := by
  classical
  have h1 : ¬ ∃ k ∈ A, posSeq n = posSeq k := fun ⟨k, hkA, hk⟩ ↦ hn (posSeq_injective hk ▸ hkA)
  have h2 : ¬ ∃ k ∈ A, posSeq n = negSqSeq k := fun ⟨k, _, hk⟩ ↦ posSeq_ne_negSqSeq n k hk
  simp only [ratSplitFun, h1, h2, ↓reduceDIte]

private lemma ratSplitFun_involutive (A : Set ℕ) : Function.Involutive (ratSplitFun A) := by
  intro q; classical
  by_cases h1 : ∃ n ∈ A, q = posSeq n
  · obtain ⟨n, hn, rfl⟩ := h1
    rw [ratSplitFun_posSeq_of_mem hn, ratSplitFun_negSqSeq_of_mem hn]
  · by_cases h2 : ∃ n ∈ A, q = negSqSeq n
    · obtain ⟨n, hn, rfl⟩ := h2
      rw [ratSplitFun_negSqSeq_of_mem hn, ratSplitFun_posSeq_of_mem hn]
    · have hfix : ratSplitFun A q = q := by simp only [ratSplitFun, h1, h2, ↓reduceDIte]
      rw [hfix, hfix]

private structure RatSplitCopy (A : Set ℕ) where
  ofRaw ::
  raw : ℚ

private def RatSplitCopy.equivRaw (A : Set ℕ) : RatSplitCopy A ≃ ℚ :=
  ⟨RatSplitCopy.raw, RatSplitCopy.ofRaw, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

private instance instPrimcodableRatSplitCopy (A : Set ℕ) : Primcodable (RatSplitCopy A) :=
  Primcodable.ofEquiv ℚ (RatSplitCopy.equivRaw A)

private noncomputable def RatSplitCopy.equivRat (A : Set ℕ) : RatSplitCopy A ≃ ℚ :=
  (RatSplitCopy.equivRaw A).trans
    ⟨ratSplitFun A, ratSplitFun A, ratSplitFun_involutive A, ratSplitFun_involutive A⟩

private noncomputable instance instFieldRatSplitCopy (A : Set ℕ) : Field (RatSplitCopy A) :=
  (RatSplitCopy.equivRat A).field

private noncomputable def RatSplitCopy.ringEquivRat (A : Set ℕ) : RatSplitCopy A ≃+* ℚ :=
  (RatSplitCopy.equivRat A).ringEquiv

private lemma irreducible_X_sq_add_C_of_pos {c : ℚ} (hc : 0 < c) :
    Irreducible (X ^ 2 + C c) := by
  have hd : (X ^ 2 + C c).natDegree = 2 := by compute_degree!
  have h0 : (X ^ 2 + C c) ≠ 0 := by intro h; simp [h] at hd
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  by_contra! h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ h0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ h0)
  have ha1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit ha0 h.1)
  have hb1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hb0 h.2)
  have hdeg : 2 = a.natDegree + b.natDegree := by rw [← hd, hab, natDegree_mul ha0 hb0]
  obtain ⟨q, hq⟩ := exists_root_of_degree_eq_one
    (by rw [degree_eq_natDegree ha0]; exact_mod_cast (by omega : a.natDegree = 1))
  have hev : (X ^ 2 + C c).eval q = 0 := by rw [hab, eval_mul, hq.eq_zero, zero_mul]
  rw [eval_add, eval_pow, eval_X, eval_C] at hev
  nlinarith [sq_nonneg q]

private lemma not_irreducible_X_sq_sub_C_sq (r : ℚ) :
    ¬ Irreducible (X ^ 2 + C (-(r ^ 2))) := by
  intro hirr
  have hfac : X ^ 2 + C (-(r ^ 2)) = (X - C r) * (X + C r) := by rw [C_neg, C_pow]; ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
    rw [isUnit_iff_degree_eq_zero] at hu
  · rw [degree_X_sub_C] at hu; exact absurd hu (by decide)
  · rw [degree_X_add_C] at hu; exact absurd hu (by decide)

/-- Negative witness for `Polynomial.HasSplittingAlgorithm` on a nontrivial `Primcodable` field
isomorphic to `ℚ`. -/
theorem exists_field_not_hasSplittingAlgorithm :
    ∃ (K : Type) (_ : Field K) (_ : Primcodable K),
      Nonempty (K ≃+* ℚ) ∧ ¬ HasSplittingAlgorithm K := by
  let A := Nat.Partrec.diagonalHaltingSet
  let K := RatSplitCopy A
  refine ⟨K, inferInstance, inferInstance, ⟨RatSplitCopy.ringEquivRat A⟩, fun hSplit ↦ ?_⟩
  let P (n : ℕ) : K[X] := ofList [RatSplitCopy.ofRaw (posSeq n), 0, 1]
  have hof : Computable (RatSplitCopy.ofRaw (A := A)) :=
    (Primrec.of_equiv_symm (e := RatSplitCopy.equivRaw A)).to_comp
  have hpos : Computable posSeq :=
    (Computable.natCast Computable.id).add (Computable.const (2 : ℚ))
  have hP : Computable P := computable_ofList.comp
    (Computable.list_cons.comp (hof.comp hpos) (Computable.const [0, 1]))
  have hmem : ComputablePred (· ∈ A) :=
    (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk _ hP)
      (@computablePred_irreducible K _ _ hSplit).not).of_eq fun n ↦ by
      have hp_eq : P n = X ^ 2 + C (RatSplitCopy.ofRaw (posSeq n)) := by
        simp only [P, ofList_cons, ofList_nil, map_zero, map_one]; ring
      have hmap : mapEquiv (RatSplitCopy.ringEquivRat A) (P n) =
          X ^ 2 + C (ratSplitFun A (posSeq n)) := by
        simp only [hp_eq, map_add, map_pow, mapEquiv_apply, map_X, map_C]; rfl
      rw [← MulEquiv.irreducible_iff (mapEquiv (RatSplitCopy.ringEquivRat A)), hmap]
      by_cases hn : n ∈ A
      · rw [ratSplitFun_posSeq_of_mem hn]
        exact ⟨fun _ ↦ hn, fun _ ↦ not_irreducible_X_sq_sub_C_sq ((n : ℚ) + 1)⟩
      · rw [ratSplitFun_posSeq_of_notMem hn]
        have hirr :=
          irreducible_X_sq_add_C_of_pos (c := posSeq n) (by dsimp only [posSeq]; positivity)
        exact ⟨fun hni ↦ (hni hirr).elim, fun h ↦ (hn h).elim⟩
  exact PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet hmem

end SplittingAlgorithm

end Polynomial

end
