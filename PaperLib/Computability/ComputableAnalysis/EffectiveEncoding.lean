module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Computability.RE
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Constructions
public import TauCeti.Computability.Partrec.List

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Computability.Enumeration.Serialization
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Simple.Post

import all Mathlib.Basic.Denumerable

/-!
# Effective Encodings, Binary Trees, and Enumerations for Computable Analysis

Reusable effective-encoding, binary-tree compactness, and c.e.-enumeration infrastructure:
1. **Effective arithmetic**: primitive-recursive `ℤ`
   ring operations, computability of `ℚ` field/order/power operations under `Rat.instDenumerable`,
   and computable rational coefficient-list linear combinations.
2. **Dyadic binary words, König's lemma, and Cantor compactness**: primitive-recursive bijection
   `binaryWordEquiv : ℕ ≃ List Bool`, level words `allBinaryWords`, prefix-closed trees
   `IsBinaryTree`, path space `infinitePaths`, König's lemma, and uniform open-cover truncation.
3. **Injective computable enumerations**: every infinite c.e. subset of `ℕ` is the range of an
   injective computable sequence `ℕ → ℕ`, witnessed non-computably via Post's simple set.

## Main declarations

- `primrec_intEquivNatSumNat`, `primrec_int_ofNat`, `primrec_int_negSucc`, `primrec_int_natAbs`,
  `primrec_int_neg`, `primrec_int_add`, `primrec_int_sub`, `primrec_int_mul`.
- `computable_rat_num`, `computable_rat_den`, `computable_divInt`, `computable_rat_ofInt`,
  `computable_rat_ofNat`, `computable_rat_neg`, `computable_rat_add`, `computable_rat_sub`,
  `computable_rat_mul`, `computable_rat_inv`, `computable_rat_div`, `computable_rat_abs`,
  `computable_rat_pow`, `computable_rat_zpow`, `computablePred_rat_le`, `computablePred_rat_lt`.
- `ratCombAdd`, `ratCombSMul`, `ratCombNeg`, `ratCombSub`, `ratCombBasis`,
  `computable_ratCombAdd`, `computable_ratCombSMul`, `computable_ratCombNeg`,
  `computable_ratCombSub`, `computable_ratCombBasis`.
- `binaryWordEquiv`, `primrec_binaryWordEquiv`, `primrec_binaryWordEquiv_symm`,
  `computable_binaryWordEquiv`, `computable_binaryWordEquiv_symm`, `allBinaryWords`,
  `mem_allBinaryWords_iff`, `primrec_allBinaryWords`.
- `IsBinaryTree`, `infinitePaths`, `IsBinaryTree.mem_of_infinite_extensions`,
  `IsBinaryTree.infinite_extensions_append_false_or_true`,
  `IsBinaryTree.forall_depth_exists_ext_of_infinite`, `exists_depth_no_ext_of_finite`,
  `IsBinaryTree.nonempty_infinitePaths`, `isClosed_infinitePaths`, `isCompact_infinitePaths`,
  `IsBinaryTree.exists_level_subset_of_infinitePaths_subset_isOpen`, `exists_isBinaryTree`,
  `exists_not_isBinaryTree`.
- `exists_computable_injective_range_of_rePred_infinite`,
  `exists_computable_injective_not_computablePred_range`.
-/

public section

namespace Computability

private lemma primrec₂_mk {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} {g : α × β → σ} (hg : Primrec g)
    (hfg : ∀ a b, g (a, b) = f a b) : Primrec₂ f :=
  Primrec₂.mk (hg.of_eq fun p ↦ hfg p.1 p.2)

/-! ### Effective arithmetic on `ℕ` and `ℤ` -/

section NatIntArithmetic

/-- The canonical bijection `Equiv.intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ` is primitive recursive. -/
theorem primrec_intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun z ↦ by cases z <;> rfl

private lemma primrec_intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun s ↦ by rcases s with n | n <;> rfl

/-- The canonical constructor `Int.ofNat : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_ofNat : Primrec Int.ofNat :=
  (primrec_intEquivNatSumNat_symm.comp Primrec.sumInl).of_eq fun _ ↦ rfl

/-- The negative-successor constructor `Int.negSucc : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_negSucc : Primrec Int.negSucc :=
  (primrec_intEquivNatSumNat_symm.comp Primrec.sumInr).of_eq fun _ ↦ rfl

/-- Integer absolute value `Int.natAbs : ℤ → ℕ` is primitive recursive. -/
theorem primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.sumCasesOn primrec_intEquivNatSumNat Primrec.snd.to₂
    (Primrec.succ.comp Primrec.snd).to₂).of_eq fun z ↦ by cases z <;> rfl

/-- Integer negation `(- ·) : ℤ → ℤ` is primitive recursive. -/
theorem primrec_int_neg : Primrec ((- ·) : ℤ → ℤ) := by
  have hpos := Primrec.nat_casesOn (α := ℤ × ℕ) Primrec.snd (Primrec.const (Int.ofNat 0))
    (primrec_int_negSucc.comp Primrec.snd).to₂
  have hneg : Primrec fun p : ℤ × ℕ ↦ Int.ofNat (p.2 + 1) :=
    primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd)
  refine (Primrec.sumCasesOn primrec_intEquivNatSumNat hpos.to₂ hneg.to₂).of_eq fun z ↦ ?_
  rcases z with (_ | n) | n <;> rfl

private def subNatToInt (m n : ℕ) : ℤ :=
  if n ≤ m then Int.ofNat (m - n) else Int.negSucc (n - m - 1)

private lemma subNatToInt_eq (m n : ℕ) : subNatToInt m n = (m : ℤ) - (n : ℤ) := by
  simp only [subNatToInt, Int.ofNat_eq_natCast]; split_ifs <;> omega

private lemma primrec_subNatToInt : Primrec₂ subNatToInt :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp
      (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).to₂

private lemma intEquivNatSumNat_natCast (m : ℕ) :
    Equiv.intEquivNatSumNat (m : ℤ) = Sum.inl m := rfl

private lemma intEquivNatSumNat_negSucc (m : ℕ) :
    Equiv.intEquivNatSumNat (Int.negSucc m) = Sum.inr m := rfl

/-- Integer addition `(· + ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hll : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.ofNat (p.1.2 + p.2) :=
    primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hlr : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ subNatToInt p.1.2 (p.2 + 1) :=
    primrec_subNatToInt.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
  have hrl : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ subNatToInt p.2 (p.1.2 + 1) :=
    primrec_subNatToInt.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have hrr : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.negSucc (p.1.2 + p.2 + 1) :=
    primrec_int_negSucc.comp
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hleft := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hll.to₂ hlr.to₂
  have hright := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hrl.to₂ hrr.to₂
  refine primrec₂_mk
    (Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp Primrec.fst) hleft.to₂ hright.to₂)
    fun a b ↦ ?_
  rcases a with m | m <;> rcases b with n | n
  · rfl
  · simp only [Int.ofNat_eq_natCast, intEquivNatSumNat_natCast, intEquivNatSumNat_negSucc,
      subNatToInt_eq]; omega
  · simp only [Int.ofNat_eq_natCast, intEquivNatSumNat_natCast, intEquivNatSumNat_negSucc,
      subNatToInt_eq]; omega
  · rfl

/-- Integer subtraction `(· - ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  primrec₂_mk (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd))
    fun a b ↦ (sub_eq_add_neg a b).symm

private lemma primrecPred_int_nonneg : PrimrecPred fun z : ℤ ↦ 0 ≤ z :=
  ((Primrec.sumCasesOn primrec_intEquivNatSumNat
    (Primrec.const true).to₂ (Primrec.const false).to₂).of_eq
    fun z ↦ by cases z <;> rfl).primrecPred

private lemma primrecRel_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (primrecPred_int_nonneg.comp (primrec_int_sub.comp Primrec.snd Primrec.fst)).primrecRel.of_eq
    fun _ _ ↦ sub_nonneg

/-- Integer multiplication `(· * ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hmag : Primrec fun p : ℤ × ℤ ↦ Int.ofNat (p.1.natAbs * p.2.natAbs) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have hsame : PrimrecPred fun p : ℤ × ℤ ↦ (0 ≤ p.1 ↔ 0 ≤ p.2) :=
    (Primrec.eq.comp (primrecPred_int_nonneg.decide.comp Primrec.fst)
      (primrecPred_int_nonneg.decide.comp Primrec.snd)).of_eq fun _ ↦ by simp
  refine primrec₂_mk (Primrec.ite hsame hmag (primrec_int_neg.comp hmag)) fun a b ↦ ?_
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · simp [ha, hb, Int.ofNat_eq_natCast, Nat.cast_mul,
      Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb]
  · simp [ha, not_le.mpr hb, Int.ofNat_eq_natCast, Nat.cast_mul,
      Int.natAbs_of_nonneg ha, Int.ofNat_natAbs_of_nonpos hb.le]
  · simp [not_le.mpr ha, hb, Int.ofNat_eq_natCast, Nat.cast_mul,
      Int.ofNat_natAbs_of_nonpos ha.le, Int.natAbs_of_nonneg hb]
  · simp [not_le.mpr ha, not_le.mpr hb, Int.ofNat_eq_natCast, Nat.cast_mul,
      Int.ofNat_natAbs_of_nonpos ha.le, Int.ofNat_natAbs_of_nonpos hb.le]

end NatIntArithmetic

/-! ### Effective arithmetic on `ℚ` via `Rat.instDenumerable` -/

section RatArithmetic

private lemma int_ofNat_encode (z : ℤ) :
    Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable z) = z :=
  Equiv.intEquivNat.symm_apply_apply z

private lemma int_encode_ofNat (k : ℕ) :
    @Encodable.encode ℤ Int.encodable (Denumerable.ofNat ℤ k) = k :=
  Equiv.intEquivNat.apply_symm_apply k

private abbrev ratRawEncode (q : ℚ) : ℕ := @Encodable.encode ℚ Rat.instEncodable q

private lemma ratRawEncode_eq (q : ℚ) :
    ratRawEncode q = Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den := rfl

private def isRatRawCode (k : ℕ) : Prop :=
  0 < k.unpair.2 ∧ (Denumerable.ofNat ℤ k.unpair.1).natAbs.Coprime k.unpair.2

private instance instDecidablePredIsRatRawCode : DecidablePred isRatRawCode := fun k ↦ by
  dsimp only [isRatRawCode]; infer_instance

private lemma mem_range_ratRawEncode_iff {k : ℕ} :
    k ∈ Set.range ratRawEncode ↔ isRatRawCode k := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨hpos, hcop⟩ ↦ ?_⟩
  · subst hq; simp only [ratRawEncode_eq, isRatRawCode, Nat.unpair_pair, int_ofNat_encode]
    exact ⟨q.den_pos, q.reduced⟩
  · refine ⟨⟨Denumerable.ofNat ℤ k.unpair.1, k.unpair.2, Nat.ne_of_gt hpos, hcop⟩, ?_⟩
    simp only [ratRawEncode_eq, int_encode_ofNat, Nat.pair_unpair]

private lemma primrecPred_isRatRawCode : PrimrecPred isRatRawCode := by
  have hpos : PrimrecPred fun k : ℕ ↦ 0 < k.unpair.2 :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)
  have hcop : PrimrecPred fun k : ℕ ↦
      (Denumerable.ofNat ℤ k.unpair.1).natAbs.Coprime k.unpair.2 :=
    Primrec.nat_coprime.comp
      (primrec_int_natAbs.comp ((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)
  exact hpos.and hcop

private def countRawCodesBelow (k : ℕ) : ℕ :=
  (List.range k).countP fun j ↦ decide (isRatRawCode j)

private lemma primrec_countRawCodesBelow : Primrec countRawCodesBelow :=
  (Primrec.list_length.comp
    ((Primrec.listFilter primrecPred_isRatRawCode).comp Primrec.list_range)).of_eq
    fun _ ↦ List.countP_eq_length_filter.symm

private lemma rat_encode_eq_countRawCodesBelow (q : ℚ) :
    @Encodable.encode ℚ Primcodable.toEncodable q = countRawCodesBelow (ratRawEncode q) := by
  change (List.range (ratRawEncode q)).countP
      (fun j ↦ @decide (j ∈ Set.range ratRawEncode) (Encodable.decidableRangeEncode ℚ j)) =
    (List.range (ratRawEncode q)).countP (fun j ↦ decide (isRatRawCode j))
  congr 1; funext j; simp only [mem_range_ratRawEncode_iff]

private lemma countRawCodesBelow_lt_of_lt {k₁ k₂ : ℕ}
    (h₁ : isRatRawCode k₁) (hlt : k₁ < k₂) :
    countRawCodesBelow k₁ < countRawCodesBelow k₂ := by
  have hle : k₁ + 1 ≤ k₂ := Nat.succ_le_of_lt hlt; clear hlt
  induction k₂, hle using Nat.le_induction with
  | base => simp [countRawCodesBelow, List.range_succ, h₁]
  | succ m _ ih => exact ih.trans_le (by simp [countRawCodesBelow, List.range_succ])

private lemma eq_of_isRatRawCode_of_countRawCodesBelow_eq {k₁ k₂ : ℕ}
    (h₁ : isRatRawCode k₁) (h₂ : isRatRawCode k₂)
    (heq : countRawCodesBelow k₁ = countRawCodesBelow k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (countRawCodesBelow_lt_of_lt h₁ hlt).ne
  · rfl
  · exact absurd heq.symm (countRawCodesBelow_lt_of_lt h₂ hgt).ne

private lemma exists_ratRawCode_of_rat (q : ℚ) :
    ∃ k : ℕ, isRatRawCode k ∧
      countRawCodesBelow k = @Encodable.encode ℚ Primcodable.toEncodable q :=
  ⟨ratRawEncode q, mem_range_ratRawEncode_iff.mp ⟨q, rfl⟩,
    (rat_encode_eq_countRawCodesBelow q).symm⟩

private lemma computable_ratRawEncode : Computable ratRawEncode := by
  have hpred : PrimrecPred fun p : ℚ × ℕ ↦
      isRatRawCode p.2 ∧
        countRawCodesBelow p.2 = @Encodable.encode ℚ Primcodable.toEncodable p.1 :=
    (primrecPred_isRatRawCode.comp Primrec.snd).and
      (Primrec.eq.comp (primrec_countRawCodesBelow.comp Primrec.snd)
        (Primrec.encode.comp Primrec.fst))
  refine (Computable.find hpred.computablePred exists_ratRawCode_of_rat).of_eq fun q ↦ ?_
  obtain ⟨hraw, hcnt⟩ := Nat.find_spec (exists_ratRawCode_of_rat q)
  exact eq_of_isRatRawCode_of_countRawCodesBelow_eq hraw
    (mem_range_ratRawEncode_iff.mp ⟨q, rfl⟩) (hcnt.trans (rat_encode_eq_countRawCodesBelow q))

/-- Extracting the reduced numerator `Rat.num : ℚ → ℤ` is computable. -/
theorem computable_rat_num : Computable Rat.num :=
  ((Primrec.ofNat ℤ).to_comp.comp
    (Computable.fst.comp (Computable.unpair.comp computable_ratRawEncode))).of_eq fun q ↦ by
    simp only [ratRawEncode_eq, Nat.unpair_pair, int_ofNat_encode]

/-- Extracting the reduced positive denominator `Rat.den : ℚ → ℕ` is computable. -/
theorem computable_rat_den : Computable Rat.den :=
  (Computable.snd.comp (Computable.unpair.comp computable_ratRawEncode)).of_eq fun q ↦ by
    simp only [ratRawEncode_eq, Nat.unpair_pair]

private def ratDenInt (q : ℚ) : ℤ := q.den

private lemma ratDenInt_eq (q : ℚ) : ratDenInt q = (q.den : ℤ) := rfl

private lemma computable_ratDenInt : Computable ratDenInt :=
  primrec_int_ofNat.to_comp.comp computable_rat_den

private def divIntEqBool (p : (ℤ × ℤ) × ℕ) : Bool :=
  let q := Denumerable.ofNat ℚ p.2
  if p.1.2 = 0 then decide (q.num = 0) else decide (q.num * p.1.2 = p.1.1 * ratDenInt q)

private lemma divIntEqBool_eq_true_iff (p : (ℤ × ℤ) × ℕ) :
    divIntEqBool p = true ↔ Denumerable.ofNat ℚ p.2 = Rat.divInt p.1.1 p.1.2 := by
  dsimp only [divIntEqBool]; set q := Denumerable.ofNat ℚ p.2
  by_cases hb0 : p.1.2 = 0
  · simp [hb0, Rat.num_eq_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hb0 h).elim, decide_eq_true_eq, ratDenInt_eq]
    conv_rhs => rw [← Rat.num_divInt_den q]
    exact (Rat.divInt_eq_divInt_iff (Nat.cast_ne_zero.mpr q.den_nz) hb0).symm

private lemma computable_divIntEqBool : Computable divIntEqBool := by
  have hq : Computable fun p : (ℤ × ℤ) × ℕ ↦ Denumerable.ofNat ℚ p.2 :=
    (Computable.ofNat ℚ).comp Computable.snd
  have hnum := computable_rat_num.comp hq
  have hden := computable_ratDenInt.comp hq
  have hb0 : Computable fun p : (ℤ × ℤ) × ℕ ↦ decide (p.1.2 = 0) :=
    (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (0 : ℤ))).to_comp
  have hzero := Primrec.eq.decide.to_comp.comp hnum (Computable.const (0 : ℤ))
  have hcross := Primrec.eq.decide.to_comp.comp
    (primrec_int_mul.to_comp.comp hnum (Computable.snd.comp Computable.fst))
    (primrec_int_mul.to_comp.comp (Computable.fst.comp Computable.fst) hden)
  refine (Computable.cond hb0 hzero hcross).of_eq fun p ↦ ?_
  dsimp only [divIntEqBool]; by_cases h : p.1.2 = 0 <;> simp [h]

private lemma exists_divIntEqBool (ab : ℤ × ℤ) : ∃ m : ℕ, divIntEqBool (ab, m) = true :=
  ⟨@Encodable.encode ℚ Primcodable.toEncodable (Rat.divInt ab.1 ab.2),
    (divIntEqBool_eq_true_iff _).mpr (Denumerable.ofNat_encode _)⟩

/-- Constructing a rational `Rat.divInt : ℤ → ℤ → ℚ` from numerator and denominator is
computable. -/
theorem computable_divInt : Computable₂ Rat.divInt := by
  have hmap := (Partrec.rfind computable_divIntEqBool.to₂.partrec₂).map
    ((Computable.ofNat ℚ).comp Computable.snd).to₂
  refine Computable₂.mk <| hmap.of_eq_tot fun ab ↦ ?_
  obtain ⟨m, hm⟩ := exists_divIntEqBool ab
  obtain ⟨k, hk, _⟩ := Nat.rfind_min' (p := fun j ↦ divIntEqBool (ab, j)) hm
  have htrue : divIntEqBool (ab, k) = true := (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
  exact (divIntEqBool_eq_true_iff (ab, k)).mp htrue ▸ Part.mem_map _ hk

/-- Integer coercion `(Int.cast : ℤ → ℚ)` is computable. -/
theorem computable_rat_ofInt : Computable (Int.cast : ℤ → ℚ) :=
  (computable_divInt.comp Computable.id (Computable.const 1)).of_eq fun z ↦
    (Rat.intCast_eq_divInt z).symm

/-- Natural-number coercion `(Nat.cast : ℕ → ℚ)` is computable. -/
theorem computable_rat_ofNat : Computable (Nat.cast : ℕ → ℚ) :=
  (computable_rat_ofInt.comp primrec_int_ofNat.to_comp).of_eq fun _ ↦ rfl

/-- Rational negation `(- ·) : ℚ → ℚ` is computable. -/
theorem computable_rat_neg : Computable ((- ·) : ℚ → ℚ) :=
  (computable_divInt.comp (primrec_int_neg.to_comp.comp computable_rat_num)
    computable_ratDenInt).of_eq fun q ↦ by
    rw [ratDenInt_eq]; conv_rhs => rw [← Rat.num_divInt_den q, Rat.neg_divInt]

private def ratCrossMul (p : ℚ × ℚ) : ℤ := p.1.num * ratDenInt p.2

private lemma ratCrossMul_eq (p : ℚ × ℚ) : ratCrossMul p = p.1.num * (p.2.den : ℤ) := rfl

private lemma computable_ratCrossMul : Computable ratCrossMul :=
  primrec_int_mul.to_comp.comp (computable_rat_num.comp Computable.fst)
    (computable_ratDenInt.comp Computable.snd)

/-- Rational addition `(· + ·) : ℚ → ℚ → ℚ` is computable. -/
theorem computable_rat_add : Computable₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  have hnum := primrec_int_add.to_comp.comp computable_ratCrossMul
    (computable_ratCrossMul.comp (Computable.snd.pair Computable.fst))
  have hden := primrec_int_mul.to_comp.comp (computable_ratDenInt.comp Computable.fst)
    (computable_ratDenInt.comp Computable.snd)
  refine Computable₂.mk <| (computable_divInt.comp hnum hden).of_eq fun ⟨p, q⟩ ↦ ?_
  rw [ratCrossMul_eq, ratCrossMul_eq, ratDenInt_eq, ratDenInt_eq]
  conv_rhs => rw [← Rat.num_divInt_den p, ← Rat.num_divInt_den q]
  exact (Rat.divInt_add_divInt _ _ (Nat.cast_ne_zero.mpr p.den_nz)
    (Nat.cast_ne_zero.mpr q.den_nz)).symm

/-- Rational subtraction `(· - ·) : ℚ → ℚ → ℚ` is computable. -/
theorem computable_rat_sub : Computable₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  Computable₂.mk <|
    (computable_rat_add.comp Computable.fst (computable_rat_neg.comp Computable.snd)).of_eq
      fun p ↦ (sub_eq_add_neg p.1 p.2).symm

/-- Rational multiplication `(· * ·) : ℚ → ℚ → ℚ` is computable. -/
theorem computable_rat_mul : Computable₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  have hnum := primrec_int_mul.to_comp.comp (computable_rat_num.comp Computable.fst)
    (computable_rat_num.comp Computable.snd)
  have hden := primrec_int_mul.to_comp.comp (computable_ratDenInt.comp Computable.fst)
    (computable_ratDenInt.comp Computable.snd)
  refine Computable₂.mk <| (computable_divInt.comp hnum hden).of_eq fun ⟨p, q⟩ ↦ ?_
  rw [ratDenInt_eq, ratDenInt_eq]
  conv_rhs => rw [← Rat.num_divInt_den p, ← Rat.num_divInt_den q, Rat.divInt_mul_divInt]

/-- Totalized rational inversion `(·⁻¹) : ℚ → ℚ` (with `0⁻¹ = 0`) is computable. -/
theorem computable_rat_inv : Computable ((·⁻¹) : ℚ → ℚ) :=
  (computable_divInt.comp computable_ratDenInt computable_rat_num).of_eq fun q ↦
    (Rat.inv_def q).symm

/-- Totalized rational division `(· / ·) : ℚ → ℚ → ℚ` (`p / 0 = 0`) is computable. -/
theorem computable_rat_div : Computable₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  Computable₂.mk <|
    (computable_rat_mul.comp Computable.fst (computable_rat_inv.comp Computable.snd)).of_eq
      fun p ↦ (div_eq_mul_inv p.1 p.2).symm

private def intLeBool (x y : ℤ) : Bool := decide (x ≤ y)

private lemma primrec_intLeBool : Primrec₂ intLeBool := primrecRel_int_le.decide

private def ratLeBool (p : ℚ × ℚ) : Bool := intLeBool (ratCrossMul p) (ratCrossMul (p.2, p.1))

private lemma computable_ratLeBool : Computable ratLeBool :=
  primrec_intLeBool.to_comp.comp computable_ratCrossMul
    (computable_ratCrossMul.comp (Computable.snd.pair Computable.fst))

private lemma ratLeBool_eq_true_iff (p : ℚ × ℚ) : ratLeBool p = true ↔ p.1 ≤ p.2 := by
  rw [ratLeBool, intLeBool, decide_eq_true_eq, ratCrossMul_eq, ratCrossMul_eq]
  have hp : (0 : ℤ) < p.1.den := Nat.cast_pos.mpr p.1.den_pos
  have hq : (0 : ℤ) < p.2.den := Nat.cast_pos.mpr p.2.den_pos
  conv_rhs => rw [← Rat.num_divInt_den p.1, ← Rat.num_divInt_den p.2]
  exact (Rat.divInt_le_divInt hp hq).symm

/-- The non-strict rational order `p.1 ≤ p.2` is a computable predicate on `ℚ × ℚ`. -/
theorem computablePred_rat_le : ComputablePred fun p : ℚ × ℚ ↦ p.1 ≤ p.2 :=
  ComputablePred.computable_iff.mpr
    ⟨ratLeBool, computable_ratLeBool, funext fun p ↦ propext (ratLeBool_eq_true_iff p).symm⟩

/-- The strict rational order `p.1 < p.2` is a computable predicate on `ℚ × ℚ`. -/
theorem computablePred_rat_lt : ComputablePred fun p : ℚ × ℚ ↦ p.1 < p.2 := by
  refine ComputablePred.computable_iff.mpr
    ⟨fun p : ℚ × ℚ ↦ !ratLeBool (p.2, p.1),
      Primrec.not.to_comp.comp (computable_ratLeBool.comp (Computable.snd.pair Computable.fst)),
      funext fun p ↦ propext ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, ratLeBool_eq_true_iff]; exact not_le.symm

/-- Rational absolute value `abs : ℚ → ℚ` is computable. -/
theorem computable_rat_abs : Computable (abs : ℚ → ℚ) := by
  have hnonneg : Computable fun q : ℚ ↦ ratLeBool (0, q) :=
    computable_ratLeBool.comp ((Computable.const (0 : ℚ)).pair Computable.id)
  refine (Computable.cond hnonneg Computable.id computable_rat_neg).of_eq fun q ↦ ?_
  cases h : ratLeBool (0, q)
  · simp [abs_of_neg (not_le.mp (mt (ratLeBool_eq_true_iff (0, q)).mpr (by simp [h])))]
  · simp [abs_of_nonneg ((ratLeBool_eq_true_iff (0, q)).mp h)]

/-- Natural-number exponentiation `(· ^ ·) : ℚ → ℕ → ℚ` is computable. -/
theorem computable_rat_pow : Computable₂ ((· ^ ·) : ℚ → ℕ → ℚ) := by
  have hrec := Computable.nat_rec (α := ℚ × ℕ) Computable.snd (Computable.const (1 : ℚ))
    (computable_rat_mul.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨q, n⟩ ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Integer exponentiation `(· ^ ·) : ℚ → ℤ → ℚ` is computable. -/
theorem computable_rat_zpow : Computable₂ ((· ^ ·) : ℚ → ℤ → ℚ) := by
  have hpos : Computable fun p : (ℚ × ℤ) × ℕ ↦ p.1.1 ^ p.2 :=
    computable_rat_pow.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hneg : Computable fun p : (ℚ × ℤ) × ℕ ↦ (p.1.1 ^ (p.2 + 1))⁻¹ :=
    computable_rat_inv.comp
      (computable_rat_pow.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp Computable.snd))
  exact Computable₂.mk <|
    (Computable.sumCasesOn (primrec_intEquivNatSumNat.to_comp.comp Computable.snd)
      hpos.to₂ hneg.to₂).of_eq fun ⟨_, z⟩ ↦ by cases z <;> rfl

end RatArithmetic

/-! ### Coefficient-list linear combinations on `List ℚ` -/

section RatComb

/-- Coordinatewise addition of rational coefficient lists, padding shorter lists with `0`. -/
def ratCombAdd : List ℚ → List ℚ → List ℚ
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a :: l₁, b :: l₂ => (a + b) :: ratCombAdd l₁ l₂

/-- Adding the empty coefficient list on the left leaves a list unchanged. -/
@[simp, grind =] theorem ratCombAdd_nil_left (l : List ℚ) : ratCombAdd [] l = l := by
  cases l <;> rfl

/-- Adding the empty coefficient list on the right leaves a list unchanged. -/
@[simp, grind =] theorem ratCombAdd_nil_right (l : List ℚ) : ratCombAdd l [] = l := by
  cases l <;> rfl

/-- Coordinatewise addition of two nonempty rational coefficient lists adds their heads and
recurses on their tails. -/
@[simp, grind =] theorem ratCombAdd_cons_cons (a b : ℚ) (l₁ l₂ : List ℚ) :
    ratCombAdd (a :: l₁) (b :: l₂) = (a + b) :: ratCombAdd l₁ l₂ := by rfl

/-- The length of `ratCombAdd l₁ l₂` is the maximum of the lengths of `l₁` and `l₂`. -/
@[simp, grind =] theorem length_ratCombAdd (l₁ l₂ : List ℚ) :
    (ratCombAdd l₁ l₂).length = max l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih => cases l₂ <;> simp [ih, Nat.succ_max_succ]

/-- The `i`-th entry (defaulting to `0`) of `ratCombAdd l₁ l₂` equals the sum of the `i`-th
entries of `l₁` and `l₂`. -/
@[grind =] theorem getD_ratCombAdd (l₁ l₂ : List ℚ) (i : ℕ) :
    (ratCombAdd l₁ l₂).getD i 0 = l₁.getD i 0 + l₂.getD i 0 := by
  induction l₁ generalizing l₂ i with
  | nil => simp
  | cons a l₁ ih =>
    rcases l₂ with _ | ⟨b, l₂⟩
    · simp
    · cases i; · simp
      simpa using ih l₂ _

/-- Closed-form indexing characterization of `ratCombAdd`. -/
theorem ratCombAdd_def (l₁ l₂ : List ℚ) :
    ratCombAdd l₁ l₂ =
      (List.range (max l₁.length l₂.length)).map fun i ↦ l₁.getD i 0 + l₂.getD i 0 := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hget : (ratCombAdd l₁ l₂).getD i 0 = (ratCombAdd l₁ l₂)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]; rfl
    rw [List.getElem_map, List.getElem_range, ← hget, getD_ratCombAdd]

/-- Coordinatewise scalar multiplication of a rational coefficient list by `r : ℚ`. -/
def ratCombSMul (r : ℚ) (c : List ℚ) : List ℚ := c.map (r * ·)

/-- Unfolded list-map definition of `ratCombSMul`. -/
theorem ratCombSMul_def (r : ℚ) (c : List ℚ) : ratCombSMul r c = c.map (r * ·) := by rfl

/-- Scaling the empty rational coefficient list produces the empty list. -/
@[simp, grind =] theorem ratCombSMul_nil (r : ℚ) : ratCombSMul r [] = [] := by rfl

/-- Scaling a nonempty rational coefficient list multiplies its head by `r` and recurses on its
tail. -/
@[simp, grind =] theorem ratCombSMul_cons (r a : ℚ) (c : List ℚ) :
    ratCombSMul r (a :: c) = (r * a) :: ratCombSMul r c := by rfl

/-- Coordinatewise negation of a rational coefficient list. -/
def ratCombNeg (c : List ℚ) : List ℚ := c.map (- ·)

/-- Unfolded list-map definition of `ratCombNeg`. -/
theorem ratCombNeg_def (c : List ℚ) : ratCombNeg c = c.map (- ·) := by rfl

/-- Negating the empty rational coefficient list produces the empty list. -/
@[simp, grind =] theorem ratCombNeg_nil : ratCombNeg [] = [] := by rfl

/-- Negating a nonempty rational coefficient list negates its head and recurses on its tail. -/
@[simp, grind =] theorem ratCombNeg_cons (a : ℚ) (c : List ℚ) :
    ratCombNeg (a :: c) = (-a) :: ratCombNeg c := by rfl

/-- Coordinatewise subtraction of rational coefficient lists. -/
def ratCombSub (c₁ c₂ : List ℚ) : List ℚ := ratCombAdd c₁ (ratCombNeg c₂)

/-- Definition of `ratCombSub` in terms of `ratCombAdd` and `ratCombNeg`. -/
@[simp, grind =] theorem ratCombSub_def (c₁ c₂ : List ℚ) :
    ratCombSub c₁ c₂ = ratCombAdd c₁ (ratCombNeg c₂) := by rfl

/-- The `k`-th standard basis coefficient list `0, …, 0, 1` with `1` at index `k`. -/
def ratCombBasis (k : ℕ) : List ℚ := List.replicate k 0 ++ [1]

/-- Unfolded definition of `ratCombBasis`. -/
theorem ratCombBasis_def (k : ℕ) : ratCombBasis k = List.replicate k 0 ++ [1] := by rfl

/-- The `0`-th standard basis coefficient list is `[1]`. -/
@[simp, grind =] theorem ratCombBasis_zero : ratCombBasis 0 = [1] := by rfl

/-- The `(k + 1)`-st standard basis coefficient list prepends `0` to `ratCombBasis k`. -/
@[simp, grind =] theorem ratCombBasis_succ (k : ℕ) :
    ratCombBasis (k + 1) = 0 :: ratCombBasis k := by rfl

/-- Coordinatewise addition `ratCombAdd` on `List ℚ` is computable. -/
theorem computable_ratCombAdd : Computable₂ ratCombAdd := by
  have hrange : Primrec fun p : List ℚ × List ℚ ↦ List.range (max p.1.length p.2.length) :=
    Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
  have hget1 : Computable fun q : (List ℚ × List ℚ) × ℕ ↦ q.1.1.getD q.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hget2 : Computable fun q : (List ℚ × List ℚ) × ℕ ↦ q.1.2.getD q.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  exact Computable₂.mk <|
    (Computable.list_map hrange.to_comp (computable_rat_add.comp hget1 hget2).to₂).of_eq
      fun p ↦ (ratCombAdd_def p.1 p.2).symm

/-- Scalar multiplication `ratCombSMul` on `List ℚ` is computable. -/
theorem computable_ratCombSMul : Computable₂ ratCombSMul :=
  Computable₂.mk <| Computable.list_map Computable.snd
    (computable_rat_mul.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

/-- Coordinatewise negation `ratCombNeg` on `List ℚ` is computable. -/
theorem computable_ratCombNeg : Computable ratCombNeg :=
  Computable.list_map Computable.id (computable_rat_neg.comp Computable.snd).to₂

/-- Coordinatewise subtraction `ratCombSub` on `List ℚ` is computable. -/
theorem computable_ratCombSub : Computable₂ ratCombSub :=
  (computable_ratCombAdd.comp Computable.fst (computable_ratCombNeg.comp Computable.snd)).to₂

/-- The basis coefficient list map `ratCombBasis : ℕ → List ℚ` is computable. -/
theorem computable_ratCombBasis : Computable ratCombBasis :=
  (Computable.list_concat.comp
    (Computable.list_map Primrec.list_range.to_comp (Computable.const (0 : ℚ)).to₂)
    (Computable.const (1 : ℚ))).of_eq fun k ↦ by simp [ratCombBasis_def, List.map_const']

end RatComb

/-! ### Dyadic binary word bijection, König's lemma, and compactness -/

section BinaryWordsAndTrees

private def natToBinaryWord : ℕ → List Bool
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToBinaryWord (n / 2)

private def binaryWordToNat : List Bool → ℕ
  | [] => 0
  | b :: w => if b then 2 * binaryWordToNat w + 2 else 2 * binaryWordToNat w + 1

private lemma binaryWordToNat_natToBinaryWord (n : ℕ) :
    binaryWordToNat (natToBinaryWord n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [natToBinaryWord, binaryWordToNat]
    | succ k =>
      rw [natToBinaryWord, binaryWordToNat, ih (k / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk] <;> omega

private lemma natToBinaryWord_binaryWordToNat (w : List Bool) :
    natToBinaryWord (binaryWordToNat w) = w := by
  induction w with
  | nil => rw [binaryWordToNat, natToBinaryWord]
  | cons b w ih =>
    cases b
    · change natToBinaryWord ((2 * binaryWordToNat w) + 1) = false :: w
      rw [natToBinaryWord]; simp [Nat.mul_mod_right, ih]
    · change natToBinaryWord ((2 * binaryWordToNat w + 1) + 1) = true :: w
      have hmod : (2 * binaryWordToNat w + 1) % 2 = 1 := by omega
      have hdiv : (2 * binaryWordToNat w + 1) / 2 = binaryWordToNat w := by omega
      rw [natToBinaryWord]; simp [hmod, hdiv, ih]

/-- Explicit dyadic bijection between `ℕ` and finite binary words `List Bool`, sending `0` to
`[]`, `2 * m + 1` to `false :: w`, and `2 * m + 2` to `true :: w`. -/
def binaryWordEquiv : ℕ ≃ List Bool where
  toFun := natToBinaryWord
  invFun := binaryWordToNat
  left_inv := binaryWordToNat_natToBinaryWord
  right_inv := natToBinaryWord_binaryWordToNat

/-- Step equation for `binaryWordEquiv` on `n`. -/
theorem binaryWordEquiv_def (n : ℕ) :
    binaryWordEquiv n =
      match n with | 0 => [] | k + 1 => (k % 2 == 1) :: binaryWordEquiv (k / 2) := by
  cases n <;> simp [binaryWordEquiv, natToBinaryWord]

/-- `binaryWordEquiv` sends `0` to the empty binary word `[]`. -/
@[simp, grind =] theorem binaryWordEquiv_zero : binaryWordEquiv 0 = [] := by
  simp [binaryWordEquiv, natToBinaryWord]

/-- `binaryWordEquiv` sends `2 * m + 1` to `false :: binaryWordEquiv m`. -/
@[simp, grind =] theorem binaryWordEquiv_two_mul_add_one (m : ℕ) :
    binaryWordEquiv (2 * m + 1) = false :: binaryWordEquiv m := by
  rw [binaryWordEquiv_def (2 * m + 1)]; simp [Nat.mul_mod_right]

/-- `binaryWordEquiv` sends `2 * m + 2` to `true :: binaryWordEquiv m`. -/
@[simp, grind =] theorem binaryWordEquiv_two_mul_add_two (m : ℕ) :
    binaryWordEquiv (2 * m + 2) = true :: binaryWordEquiv m := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [binaryWordEquiv_def (2 * m + 1 + 1)]; simp [hmod, hdiv]

/-- The inverse of `binaryWordEquiv` sends the empty binary word `[]` to `0`. -/
@[simp, grind =] theorem binaryWordEquiv_symm_nil : binaryWordEquiv.symm [] = 0 := by
  simp [binaryWordEquiv, binaryWordToNat]

/-- Recursive formula for `binaryWordEquiv.symm` on a nonempty binary word `b :: w`. -/
@[simp, grind =] theorem binaryWordEquiv_symm_cons (b : Bool) (w : List Bool) :
    binaryWordEquiv.symm (b :: w) =
      if b then 2 * binaryWordEquiv.symm w + 2 else 2 * binaryWordEquiv.symm w + 1 := by
  simp [binaryWordEquiv, binaryWordToNat]

private def binaryWordStep (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 = 0 then p else ((p.1 - 1) / 2, ((p.1 - 1) % 2 == 1) :: p.2)

private lemma binaryWordStep_inv (p : ℕ × List Bool) :
    (binaryWordStep p).2.reverse ++ binaryWordEquiv (binaryWordStep p).1 =
      p.2.reverse ++ binaryWordEquiv p.1 := by
  rcases p with ⟨n, l⟩; cases n with
  | zero => rfl
  | succ k =>
    dsimp only [binaryWordStep]; rw [binaryWordEquiv_def (k + 1)]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private lemma binaryWordStep_iterate_inv (t : ℕ) (p : ℕ × List Bool) :
    (binaryWordStep^[t] p).2.reverse ++ binaryWordEquiv (binaryWordStep^[t] p).1 =
      p.2.reverse ++ binaryWordEquiv p.1 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, binaryWordStep_inv]

private lemma binaryWordStep_iterate_fst_eq_zero (t : ℕ) (p : ℕ × List Bool) (hp : p.1 ≤ t) :
    (binaryWordStep^[t] p).1 = 0 := by
  induction t generalizing p with
  | zero => simpa using hp
  | succ t ih =>
    rw [Function.iterate_succ_apply]; apply ih; dsimp only [binaryWordStep]; split_ifs <;> omega

/-- Decoding natural numbers to finite binary words via `binaryWordEquiv` is primitive
recursive. -/
theorem primrec_binaryWordEquiv : Primrec binaryWordEquiv := by
  have hbit : Primrec fun p : ℕ × List Bool ↦ ((p.1 - 1) % 2 == 1) :=
    Primrec.beq.comp
      (Primrec.nat_mod.comp (Primrec.pred.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 1)
  have hstep : Primrec binaryWordStep :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      ((Primrec.nat_div2.comp (Primrec.pred.comp Primrec.fst)).pair
        (Primrec.list_cons.comp hbit Primrec.snd))).of_eq fun p ↦ by
      dsimp only [binaryWordStep]; split_ifs <;> simp [Nat.div2_val]
  refine (Primrec.list_reverse.comp (Primrec.snd.comp
    (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
      (hstep.comp Primrec.snd).to₂))).of_eq fun n ↦ ?_
  simpa [binaryWordStep_iterate_fst_eq_zero n (n, []) le_rfl] using
    binaryWordStep_iterate_inv n (n, [])

/-- Encoding finite binary words to natural numbers via `binaryWordEquiv.symm` is primitive
recursive. -/
theorem primrec_binaryWordEquiv_symm : Primrec binaryWordEquiv.symm := by
  have hstep : Primrec fun p : List Bool × (Bool × ℕ) ↦
      if p.2.1 then 2 * p.2.2 + 2 else 2 * p.2.2 + 1 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd))).of_eq fun p ↦ by
      cases p.2.1 <;> rfl
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun w ↦ ?_
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simpa [ih]

/-- Decoding natural numbers via `binaryWordEquiv` is computable. -/
theorem computable_binaryWordEquiv : Computable binaryWordEquiv := primrec_binaryWordEquiv.to_comp

/-- Encoding finite binary words via `binaryWordEquiv.symm` is computable. -/
theorem computable_binaryWordEquiv_symm : Computable binaryWordEquiv.symm :=
  primrec_binaryWordEquiv_symm.to_comp

/-- Exhaustive list of all binary words of exact length `d`. -/
def allBinaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBinaryWords d).map (false :: ·) ++ (allBinaryWords d).map (true :: ·)

/-- The only binary word of length `0` is the empty word `[]`. -/
@[simp, grind =] theorem allBinaryWords_zero : allBinaryWords 0 = [[]] := by rfl

/-- Recursive step for `allBinaryWords` on `d + 1`. -/
theorem allBinaryWords_succ (d : ℕ) :
    allBinaryWords (d + 1) =
      (allBinaryWords d).map (false :: ·) ++ (allBinaryWords d).map (true :: ·) := by rfl

/-- A finite binary word belongs to `allBinaryWords d` if and only if its length is `d`. -/
@[simp, grind =] theorem mem_allBinaryWords_iff {w : List Bool} {d : ℕ} :
    w ∈ allBinaryWords d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [List.length_eq_zero_iff]
  | succ d ih =>
    rw [allBinaryWords_succ, List.mem_append, List.mem_map, List.mem_map]
    cases w with
    | nil => simp
    | cons b u => cases b <;> simp [ih]

/-- Listing all binary words of length `d` is primitive recursive. -/
theorem primrec_allBinaryWords : Primrec allBinaryWords := by
  have hf := Primrec.list_map (α := ℕ × List (List Bool)) Primrec.snd
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂
  have ht := Primrec.list_map (α := ℕ × List (List Bool)) Primrec.snd
    (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂
  exact (Primrec.nat_rec₁ [[]] (Primrec.list_append.comp hf ht).to₂).of_eq fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => simp [allBinaryWords_succ, ih]

/-- A set of finite binary words `T : Set (List Bool)` is a binary tree when it is closed under
initial prefixes. -/
def IsBinaryTree (T : Set (List Bool)) : Prop :=
  ∀ ⦃u v : List Bool⦄, u <+: v → v ∈ T → u ∈ T

/-- Unfolded prefix-closure characterization of `IsBinaryTree`. -/
theorem isBinaryTree_def (T : Set (List Bool)) :
    IsBinaryTree T ↔ ∀ ⦃u v : List Bool⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- A set of binary words is a binary tree iff it is closed under initial prefixes. -/
@[simp, grind =] theorem isBinaryTree_iff {T : Set (List Bool)} :
    IsBinaryTree T ↔ ∀ ⦃u v : List Bool⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- The set of infinite binary sequences `X : ℕ → Bool` all of whose finite prefixes belong to
`T`. -/
def infinitePaths (T : Set (List Bool)) : Set (ℕ → Bool) :=
  {X : ℕ → Bool | ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ X i) ∈ T}

/-- Unfolded set-builder definition of `infinitePaths`. -/
theorem infinitePaths_def (T : Set (List Bool)) :
    infinitePaths T =
      {X : ℕ → Bool | ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ X i) ∈ T} := by rfl

/-- An infinite binary sequence belongs to `infinitePaths T` iff all of its finite prefixes belong
to `T`. -/
@[simp, grind =] theorem mem_infinitePaths_iff {T : Set (List Bool)} {X : ℕ → Bool} :
    X ∈ infinitePaths T ↔ ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ X i) ∈ T := Iff.rfl

/-- Any word admitting infinitely many extensions in a prefix-closed binary tree `T` belongs to
`T`. -/
theorem IsBinaryTree.mem_of_infinite_extensions {T : Set (List Bool)} {w : List Bool}
    (hT : IsBinaryTree T) (hinf : {v ∈ T | w <+: v}.Infinite) : w ∈ T :=
  let ⟨_, hvT, hwv⟩ := hinf.nonempty; hT hwv hvT

/-- Pigeonhole branching step: if `w` has infinitely many extensions in `T`, then at least one of
its immediate children `w ++ [false]` or `w ++ [true]` also has infinitely many extensions in
`T`. -/
theorem IsBinaryTree.infinite_extensions_append_false_or_true
    {T : Set (List Bool)} {w : List Bool} (hinf : {v ∈ T | w <+: v}.Infinite) :
    {v ∈ T | (w ++ [false]) <+: v}.Infinite ∨ {v ∈ T | (w ++ [true]) <+: v}.Infinite := by
  by_contra h; push Not at h; obtain ⟨hf, ht⟩ := h
  refine hinf ((hf.union ht).insert w |>.subset ?_)
  rintro v ⟨hvT, ⟨r, rfl⟩⟩; rcases r with _ | ⟨b, r⟩
  · simp
  · cases b
    · exact Set.mem_insert_of_mem _ (Or.inl ⟨hvT, r, by simp⟩)
    · exact Set.mem_insert_of_mem _ (Or.inr ⟨hvT, r, by simp⟩)

/-- If `w` has infinitely many extensions in a binary tree `T`, then at every relative depth `d`
there is an extension `w ++ u ∈ T` with `u ∈ allBinaryWords d`. -/
theorem IsBinaryTree.forall_depth_exists_ext_of_infinite {T : Set (List Bool)} {w : List Bool}
    (hT : IsBinaryTree T) (hinf : {v ∈ T | w <+: v}.Infinite) (d : ℕ) :
    ∃ u ∈ allBinaryWords d, w ++ u ∈ T := by
  induction d generalizing w with
  | zero => exact ⟨[], by simp, by simpa using hT.mem_of_infinite_extensions hinf⟩
  | succ d ih =>
    rcases IsBinaryTree.infinite_extensions_append_false_or_true hinf with hfalse | htrue
    · obtain ⟨u, hu, hwu⟩ := ih hfalse
      exact ⟨false :: u, mem_allBinaryWords_iff.mpr (by simp [mem_allBinaryWords_iff.mp hu]),
        by simpa using hwu⟩
    · obtain ⟨u, hu, hwu⟩ := ih htrue
      exact ⟨true :: u, mem_allBinaryWords_iff.mpr (by simp [mem_allBinaryWords_iff.mp hu]),
        by simpa using hwu⟩

/-- If `w` has only finitely many extensions in `T`, then beyond some relative depth `d` no word
of length `d` extends `w` inside `T`. -/
theorem exists_depth_no_ext_of_finite {T : Set (List Bool)} {w : List Bool}
    (hfin : {v ∈ T | w <+: v}.Finite) :
    ∃ d : ℕ, ∀ u ∈ allBinaryWords d, w ++ u ∉ T := by
  refine ⟨hfin.toFinset.sup List.length + 1, fun u hu hwu ↦ ?_⟩
  have hle := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr ⟨hwu, ⟨u, rfl⟩⟩)
  have hlen := mem_allBinaryWords_iff.mp hu
  rw [List.length_append, hlen] at hle; omega

/-- **König's lemma for binary trees**: every infinite prefix-closed binary tree `T` admits at
least one infinite path in `ℕ → Bool`. -/
theorem IsBinaryTree.nonempty_infinitePaths {T : Set (List Bool)}
    (hT : IsBinaryTree T) (hinf : T.Infinite) : (infinitePaths T).Nonempty := by
  classical
  let ExtInf (u : List Bool) : Prop := {v ∈ T | u <+: v}.Infinite
  let nextBit (u : {w : List Bool // ExtInf w}) : Bool := !decide (ExtInf (u.1 ++ [false]))
  let nextNode (u : {w : List Bool // ExtInf w}) : {w : List Bool // ExtInf w} :=
    if h : ExtInf (u.1 ++ [false]) then ⟨u.1 ++ [false], h⟩
    else ⟨u.1 ++ [true],
      (IsBinaryTree.infinite_extensions_append_false_or_true u.2).resolve_left h⟩
  have hroot : ExtInf [] := by simpa [ExtInf] using hinf
  let nodeSeq (n : ℕ) : {w : List Bool // ExtInf w} := nextNode^[n] ⟨[], hroot⟩
  let X (n : ℕ) : Bool := nextBit (nodeSeq n)
  have hstep (n : ℕ) : (nodeSeq (n + 1)).1 = (nodeSeq n).1 ++ [X n] := by
    dsimp only [nodeSeq, X]; rw [Function.iterate_succ_apply']
    dsimp only [nextNode, nextBit]; split_ifs with h <;> simp [h]
  have hofFn (n : ℕ) : List.ofFn (fun i : Fin n ↦ X i) = (nodeSeq n).1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append, ih, hstep]
  refine ⟨X, mem_infinitePaths_iff.mpr fun n ↦ ?_⟩
  rw [hofFn]; exact hT.mem_of_infinite_extensions (nodeSeq n).2

private lemma isClosed_levelCylinder (T : Set (List Bool)) (n : ℕ) :
    IsClosed {X : ℕ → Bool | List.ofFn (fun i : Fin n ↦ X i) ∈ T} := by
  have hcont : Continuous (fun (X : ℕ → Bool) (i : Fin n) ↦ X i) :=
    continuous_pi fun i ↦ continuous_apply (i : ℕ)
  exact (isClosed_discrete {f : Fin n → Bool | List.ofFn f ∈ T}).preimage hcont

/-- The set `infinitePaths T` of infinite paths through `T` is closed in the product topology on
Cantor space `ℕ → Bool`. -/
theorem isClosed_infinitePaths (T : Set (List Bool)) : IsClosed (infinitePaths T) := by
  have heq : infinitePaths T =
      ⋂ n : ℕ, {X : ℕ → Bool | List.ofFn (fun i : Fin n ↦ X i) ∈ T} := by ext X; simp
  exact heq ▸ isClosed_iInter (isClosed_levelCylinder T)

/-- The set `infinitePaths T` of infinite paths through `T` is compact in Cantor space
`ℕ → Bool`. -/
theorem isCompact_infinitePaths (T : Set (List Bool)) : IsCompact (infinitePaths T) :=
  (isClosed_infinitePaths T).isCompact

private lemma ofFn_prefix_of_le (X : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    List.ofFn (fun i : Fin m ↦ X i) <+: List.ofFn (fun i : Fin n ↦ X i) := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih =>
    simp only [List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
    exact ih.trans (List.prefix_append _ _)

/-- Compactness of Cantor space produces a uniform finite truncation depth `N` whenever an open
set `U ⊆ (ℕ → Bool)` covers `infinitePaths T` for a prefix-closed binary tree `T`. -/
theorem IsBinaryTree.exists_level_subset_of_infinitePaths_subset_isOpen {T : Set (List Bool)}
    (hT : IsBinaryTree T) {U : Set (ℕ → Bool)} (hU : IsOpen U) (hsub : infinitePaths T ⊆ U) :
    ∃ N : ℕ, {X : ℕ → Bool | List.ofFn (fun i : Fin N ↦ X i) ∈ T} ⊆ U := by
  let C (n : ℕ) : Set (ℕ → Bool) :=
    {X : ℕ → Bool | List.ofFn (fun i : Fin n ↦ X i) ∈ T}
  have hcover : Uᶜ ⊆ ⋃ n : ℕ, (C n)ᶜ := fun X hX ↦ by
    by_contra hmem
    have hall : ∀ n : ℕ, X ∈ C n := by simpa [Set.mem_iUnion] using hmem
    exact hX (hsub (mem_infinitePaths_iff.mpr hall))
  obtain ⟨s, hs⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover (fun n ↦ (C n)ᶜ)
    (fun n ↦ (isClosed_levelCylinder T n).isOpen_compl) hcover
  refine ⟨s.sup id, fun X hXN ↦ ?_⟩
  by_contra hXU; obtain ⟨n, hns, hXn⟩ := Set.mem_iUnion₂.mp (hs hXU)
  exact hXn (hT (ofFn_prefix_of_le X (Finset.le_sup (f := id) hns)) hXN)

/-- Non-vacuity witness: there exists an infinite prefix-closed binary tree. -/
theorem exists_isBinaryTree :
    ∃ T : Set (List Bool), Nontrivial (Set (List Bool)) ∧ T.Infinite ∧ IsBinaryTree T :=
  ⟨Set.univ, inferInstance, Set.infinite_univ, by simp⟩

/-- Non-tautology witness: there exists a nonempty set of binary words that is not a binary tree. -/
theorem exists_not_isBinaryTree :
    ∃ T : Set (List Bool), Nontrivial (Set (List Bool)) ∧ T.Nonempty ∧ ¬ IsBinaryTree T := by
  refine ⟨{[true]}, inferInstance, Set.singleton_nonempty [true], fun h ↦ ?_⟩
  have hmem := h List.nil_prefix (Set.mem_singleton [true]); simp at hmem

end BinaryWordsAndTrees

/-! ### Injective computable enumerations of infinite c.e. sets -/

section InjectiveEnumeration

private lemma exists_index_of_strictMono {st : ℕ → ℕ} (hstMono : StrictMono st)
    {p : ℕ → Prop} (hmin0 : ∀ s < st 0, ¬ p s)
    (hminSucc : ∀ n s, st n < s → s < st (n + 1) → ¬ p s) {s : ℕ} (hs : p s) :
    ∃ n : ℕ, st n = s := by
  classical
  have hex : ∃ k : ℕ, s < st k :=
    ⟨s + 1, (Nat.lt_succ_self s).trans_le (hstMono.id_le (s + 1))⟩
  have hk_spec : s < st (Nat.find hex) := Nat.find_spec hex
  rcases hk : Nat.find hex with _ | n
  · rw [hk] at hk_spec; exact (hmin0 s hk_spec hs).elim
  · rcases (not_lt.mp (Nat.find_min hex (m := n) (by omega))).eq_or_lt with rfl | hlt
    · exact ⟨n, rfl⟩
    · rw [hk] at hk_spec; exact (hminSucc n s hlt hk_spec hs).elim

/-- Every infinite computably enumerable set `A : Set ℕ` is the range of an injective total
computable function `a : ℕ → ℕ`. -/
theorem exists_computable_injective_range_of_rePred_infinite {A : Set ℕ}
    (hA : REPred (· ∈ A)) (hinf : A.Infinite) :
    ∃ a : ℕ → ℕ, Computable a ∧ Function.Injective a ∧ Set.range a = A := by
  obtain ⟨S, hmono, hzero, hcard, hcomp, hlim⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_serialized_stages.mp hA
  let c (s : ℕ) : ℕ := Finset.equivBitIndices.symm (S s)
  let fCode (s : ℕ) : ℕ := Nat.ldiff (c (s + 1)) (c s)
  let e (s : ℕ) : Option ℕ := Nat.leastBitIndex (fCode s)
  have he : Computable e :=
    Primrec.nat_leastBitIndex.to_comp.comp
      (Primrec.nat_ldiff.to_comp.comp (hcomp.comp Computable.succ) hcomp)
  have hfresh_eq (s : ℕ) : Finset.equivBitIndices (fCode s) = TauCeti.Enumeration.fresh S s := by
    ext x; rw [Finset.equivBitIndices_ldiff, TauCeti.Enumeration.mem_fresh, Finset.mem_sdiff]
    simp [c]
  have he_some_iff (s x : ℕ) : e s = some x ↔ x ∈ TauCeti.Enumeration.fresh S s := by
    dsimp only [e]; rw [Nat.leastBitIndex_eq_some_iff, hfresh_eq]
    exact ⟨fun h ↦ h.1,
      fun hx ↦ ⟨hx, fun y hy ↦ (Finset.card_le_one.mp (hcard s) y hy x hx).ge⟩⟩
  have hmemA_iff (x : ℕ) : x ∈ A ↔ ∃ s, e s = some x := by
    have hlim' : x ∈ A ↔ x ∈ TauCeti.Enumeration.stageLimit S := by
      simpa using (Set.ext_iff.mp hlim x).symm
    rw [hlim']; refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦
      TauCeti.Enumeration.mem_stageLimit_of_mem_fresh ((he_some_iff s x).mp hs)⟩
    obtain ⟨s, hs⟩ :=
      TauCeti.Enumeration.exists_mem_fresh_of_mem_stageLimit hx (by simp [hzero])
    exact ⟨s, (he_some_iff s x).mpr hs⟩
  have hValidInf : {s : ℕ | (e s).isSome = true}.Infinite := fun hfin ↦
    hinf ((hfin.image fun s ↦ (e s).getD 0).subset fun x hx ↦ by
      obtain ⟨s, hs⟩ := (hmemA_iff x).mp hx; exact ⟨s, by simp [hs], by simp [hs]⟩)
  have hExistsGe (m : ℕ) : ∃ s : ℕ, m ≤ s ∧ (e s).isSome = true :=
    let ⟨s, hs, hgt⟩ := hValidInf.exists_gt m; ⟨s, hgt.le, hs⟩
  let validBool (p : ℕ × ℕ) : Bool := decide (p.1 ≤ p.2) && (e p.2).isSome
  have hPredComp : ComputablePred fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ (e p.2).isSome = true :=
    ComputablePred.computable_iff.mpr ⟨validBool,
      Primrec.and.to_comp.comp ((Primrec.nat_le.decide.comp Primrec.fst Primrec.snd).to_comp)
        (Primrec.option_isSome.to_comp.comp (he.comp Computable.snd)),
      funext fun p ↦ propext (by simp [validBool])⟩
  let nextStage (m : ℕ) : ℕ := Nat.find (hExistsGe m)
  let st : ℕ → ℕ := fun n ↦ Nat.rec (nextStage 0) (fun _ prev ↦ nextStage (prev + 1)) n
  have hstComp : Computable st :=
    Computable.nat_rec Computable.id (Computable.const (nextStage 0))
      ((Computable.find hPredComp hExistsGe).comp
        (Computable.succ.comp (Computable.snd.comp Computable.snd))).to₂
  have hstMono : StrictMono st :=
    strictMono_nat_of_lt_succ fun n ↦ (Nat.find_spec (hExistsGe (st n + 1))).1
  have hstSome (n : ℕ) : (e (st n)).isSome = true := by
    cases n <;> exact (Nat.find_spec (hExistsGe _)).2
  let a (n : ℕ) : ℕ := (e (st n)).getD 0
  have haComp : Computable a :=
    Primrec.option_getD.to_comp.comp (he.comp hstComp) (Computable.const 0)
  have he_st (n : ℕ) : e (st n) = some (a n) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hstSome n); simp [a, hx]
  refine ⟨a, haComp, fun m n hmn ↦ ?_, ?_⟩
  · exact hstMono.injective (TauCeti.Enumeration.unique_entry_stage hmono
      ((he_some_iff _ _).mp (he_st m)) ((he_some_iff _ _).mp (hmn ▸ he_st n)))
  · ext y; simp only [Set.mem_range, hmemA_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨st n, hn ▸ he_st n⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := exists_index_of_strictMono hstMono
      (fun t ht hts ↦ Nat.find_min (hExistsGe 0) ht ⟨Nat.zero_le t, hts⟩)
      (fun n t hgt hlt hts ↦
        Nat.find_min (hExistsGe (st n + 1)) hlt ⟨Nat.succ_le_of_lt hgt, hts⟩)
      (Option.isSome_iff_exists.mpr ⟨y, hs⟩)
    exact ⟨n, Option.some.inj ((he_st n).symm.trans hs)⟩

/-- There exists a non-computable c.e. set `A : Set ℕ` (`¬ ComputablePred`) that is the range of
an injective total computable function `a : ℕ → ℕ`. -/
theorem exists_computable_injective_not_computablePred_range :
    ∃ A : Set ℕ, REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧
      ∃ a : ℕ → ℕ, Computable a ∧ Function.Injective a ∧ Set.range a = A := by
  have hsimple : TauCeti.postSimpleSet.Simple := TauCeti.simple_postSimpleSet
  have hinf : TauCeti.postSimpleSet.Infinite := fun hfin ↦ by
    let code : ℕ := Finset.equivBitIndices.symm hfin.toFinset
    exact hsimple.not_computablePred
      ((Primrec.mem_equivBitIndices.comp (Primrec.const code) Primrec.id).computablePred.of_eq
        fun x ↦ by simp [code])
  exact ⟨TauCeti.postSimpleSet, hsimple.rePred, hsimple.not_computablePred,
    exists_computable_injective_range_of_rePred_infinite hsimple.rePred hinf⟩

end InjectiveEnumeration

end Computability
