module

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

/-!
# Numerical Semigroups of Small Embedding Dimension

This module establishes the classical structure, type, and Wilf-conjecture theorems for
numerical semigroups `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`) of embedding dimension
`e(S) ≤ 3`:

1. **Embedding dimension at most two**: every numerical semigroup with `e(S) = 2` (or `e(S) ≤ 2`)
   is symmetric (`c(S) = 2 g(S)`), every numerical semigroup is symmetric if and only if its type is
   `t(S) = 1`, and hence `e(S) ≤ 2` implies `t(S) = 1`.
2. **Herzog's type-two theorem for embedding dimension three**: via the minimal generator relations
   `c_b * b = x_a * a + x_c * c` and `c_c * c = y_a * a + y_b * b`, either some ordering yields an
   `L`-shaped Apéry parametrization of `Ap(S, a)` with at most two `≤_S`-maximals, or all three
   cyclic orderings satisfy `x_a = y_a = 0` (`a = gcd(a, c) * gcd(a, b)`, rectangular Apéry set
   with a unique maximal element), proving `t(S) ≤ 2` whenever `e(S) ≤ 3`.
3. **Wilf's conjecture for `e(S) ≤ 3`**: combining symmetry for `e(S) ≤ 2` with the
   Fröberg–Gottlieb–Häggkvist bound `F(S) ≤ (t(S) + 1) n(S) - 1` and `t(S) + 1 ≤ 3 = e(S)` yields
   `S.IsWilfNumerical` unconditionally for all numerical semigroups with `e(S) ≤ 3`.
4. **Witnesses and sharpness at `e(S) = 4`**: concrete verification on `⟨3, 5⟩` (`e = 2, t = 1`),
   `⟨4, 5, 7⟩` (`e = 3, t = 2`), and the sharpness counterexample `⟨4, 5, 6, 7⟩`
   (`e = 4, t = 3 > 2`).

## Main declarations

- `AddSubmonoid.embeddingDimension_pos`,
  `AddSubmonoid.isSymmetricNumerical_of_embeddingDimension_eq_two`,
  `AddSubmonoid.isSymmetricNumerical_of_embeddingDimension_le_two`,
  `AddSubmonoid.pseudoFrobeniusSet_eq_singleton_of_isSymmetricNumerical`,
  `AddSubmonoid.numericalType_eq_one_of_isSymmetricNumerical`,
  `AddSubmonoid.isSymmetricNumerical_iff_numericalType_eq_one`,
  `AddSubmonoid.numericalType_eq_one_of_embeddingDimension_le_two`: symmetry and type `1` for
  embedding dimension at most `2`.
- `AddSubmonoid.exists_mem_minimalGenerators_ncard_semigroupMaximals_le_two`,
  `AddSubmonoid.numericalType_le_two_of_embeddingDimension_le_three`: Herzog's /
  Fröberg–Gottlieb–Häggkvist type-2 bound for embedding dimension at most `3`.
- `AddSubmonoid.IsWilfNumerical.of_embeddingDimension_le_three`: Wilf's inequality for embedding
  dimension at most `3`.
- `AddSubmonoid.embeddingDimension_closure_three_five`,
  `AddSubmonoid.embeddingDimension_closure_four_five_seven`,
  `AddSubmonoid.numericalType_closure_four_five_seven`,
  `AddSubmonoid.isWilfNumerical_closure_four_five_seven`,
  `AddSubmonoid.embeddingDimension_closure_four_five_six_seven`,
  `AddSubmonoid.numericalType_closure_four_five_six_seven`,
  `AddSubmonoid.exists_embeddingDimension_four_two_lt_numericalType`: positive witnesses and
  sharpness counterexample at `e = 4`.
-/

@[expose] public section

namespace AddSubmonoid

section EmbeddingDimAtMostTwo

/-- Every numerical semigroup has strictly positive embedding dimension (`0 < e(S)`). -/
theorem embeddingDimension_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    0 < S.embeddingDimension := by
  by_cases htop : S = ⊤
  · subst htop
    rw [embeddingDimension_top]
    decide
  · exact lt_of_lt_of_le (by decide) (two_le_embeddingDimension hS htop)

/-- Every numerical semigroup of embedding dimension `2` is symmetric (`c(S) = 2 g(S)`). -/
theorem isSymmetricNumerical_of_embeddingDimension_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension = 2) : S.IsSymmetricNumerical := by
  rw [embeddingDimension_def] at he
  obtain ⟨a, b, hab_ne, hmin⟩ := Set.ncard_eq_two.mp he
  have hclos : closure ({a, b} : Set ℕ) = S := by rw [← hmin, closure_minimalGenerators]
  have hcop : a.Coprime b := (isNumericalSemigroup_closure_pair_iff a b).mp (hclos ▸ hS)
  have ha_mem : a ∈ S.minimalGenerators := hmin ▸ Set.mem_insert a {b}
  have hb_mem : b ∈ S.minimalGenerators := hmin ▸ Set.mem_insert_of_mem a rfl
  have ha0 : 0 < a := ((isMinimalGenerator_iff S a).mp ha_mem).2.1
  have hb0 : 0 < b := ((isMinimalGenerator_iff S b).mp hb_mem).2.1
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have h1 : S.embeddingDimension = 1 := htop ▸ embeddingDimension_top
    rw [embeddingDimension_def] at h1
    omega
  have ha1 : 1 < a := by
    by_contra! hle
    have ha_eq : a = 1 := by omega
    have h1S : (1 : ℕ) ∈ S := ha_eq ▸ minimalGenerators_subset S ha_mem
    exact hne_top (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1S n)
  have hb1 : 1 < b := by
    by_contra! hle
    have hb_eq : b = 1 := by omega
    have h1S : (1 : ℕ) ∈ S := hb_eq ▸ minimalGenerators_subset S hb_mem
    exact hne_top (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1S n)
  have hF : S.numericalFrobenius = ((a * b - a - b : ℕ) : ℤ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    simpa [hclos] using frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha1 hb1)
  have hc : S.numericalConductor = a * b - a - b + 1 := by
    have h1 := numericalFrobenius_add_one S
    rw [hF] at h1
    omega
  have hg : S.numericalGenus = (a - 1) * (b - 1) / 2 := by
    rw [← hclos, numericalGenus_closure_pair ha0 hb0 hcop]
  have heven : 2 ∣ (a - 1) * (b - 1) := by
    have hnot_even : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨h2a, h2b⟩ ↦ by
      have hd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hcop.gcd_eq_one] at hd
      omega
    by_cases h2a : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := fun h2b ↦ hnot_even ⟨h2a, h2b⟩
      exact dvd_mul_of_dvd_right ⟨b / 2, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ _
  have hmul_eq : (a - 1) * (b - 1) = a * b - a - b + 1 := by
    have hle : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
    have hsub : (a - 1) * (b - 1) + (a + b) = a * b + 1 := by
      zify [ha1.le, hb1.le]
      ring
    omega
  have h2g : 2 * S.numericalGenus = S.numericalConductor := by
    rw [hg, Nat.mul_div_cancel' heven, hmul_eq, hc]
  exact (isSymmetricNumerical_iff S).mpr ⟨hS, h2g.symm⟩

/-- Every numerical semigroup of embedding dimension at most `2` is symmetric. -/
theorem isSymmetricNumerical_of_embeddingDimension_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 2) : S.IsSymmetricNumerical := by
  have hpos := embeddingDimension_pos hS
  rcases eq_or_lt_of_le he with he2 | he1
  · exact isSymmetricNumerical_of_embeddingDimension_eq_two hS he2
  · have h1 : S.embeddingDimension = 1 := by omega
    rw [(embeddingDimension_eq_one_iff_eq_top hS).mp h1]
    exact isSymmetricNumerical_top

/-- For a symmetric numerical semigroup `S`, `PF(S) = {F(S)}`. -/
theorem pseudoFrobeniusSet_eq_singleton_of_isSymmetricNumerical {S : AddSubmonoid ℕ}
    (h : S.IsSymmetricNumerical) : S.pseudoFrobeniusSet = {S.numericalFrobenius} := by
  have hS := ((isSymmetricNumerical_iff S).mp h).1
  by_cases htop : S = ⊤
  · subst htop
    rw [pseudoFrobeniusSet_top, numericalFrobenius_top]
  · ext x
    rw [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxpos := pos_of_mem_pseudoFrobeniusSet hS htop hx
      have hxle := le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hx
      by_contra hne
      have hxlt : x < S.numericalFrobenius := lt_of_le_of_ne hxle hne
      have h1 := numericalFrobenius_add_one S
      have hltc : x.toNat < S.numericalConductor := by omega
      have hx_not : x.toNat ∉ S := fun hm ↦ hx.1 x.toNat hm (Int.toNat_of_nonneg hxpos.le)
      have hdual := (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp h x.toNat hltc
      have hy_mem : S.numericalConductor - 1 - x.toNat ∈ S := by
        by_contra hy_not
        exact hx_not (hdual.mpr hy_not)
      have hy_ne : S.numericalConductor - 1 - x.toNat ≠ 0 := by omega
      obtain ⟨t, htS, ht_eq⟩ := hx.2 _ hy_mem hy_ne
      have ht_frob : t = S.numericalFrobenius.toNat := by omega
      exact numericalFrobenius_toNat_notMem hS htop (ht_frob ▸ htS)
    · rintro rfl
      exact numericalFrobenius_mem_pseudoFrobeniusSet hS

/-- Every symmetric numerical semigroup has type `t(S) = 1`. -/
theorem numericalType_eq_one_of_isSymmetricNumerical {S : AddSubmonoid ℕ}
    (h : S.IsSymmetricNumerical) : S.numericalType = 1 := by
  rw [numericalType_def, pseudoFrobeniusSet_eq_singleton_of_isSymmetricNumerical h,
    Set.ncard_singleton]

/-- A numerical semigroup `S` is symmetric if and only if it has type `t(S) = 1`. -/
theorem isSymmetricNumerical_iff_numericalType_eq_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.IsSymmetricNumerical ↔ S.numericalType = 1 := by
  constructor
  · exact numericalType_eq_one_of_isSymmetricNumerical
  · intro ht
    by_cases htop : S = ⊤
    · subst htop
      exact isSymmetricNumerical_top
    · have hpf_eq : S.pseudoFrobeniusSet = {S.numericalFrobenius} := by
        rw [numericalType_def] at ht
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp ht
        have hf : S.numericalFrobenius ∈ ({a} : Set ℤ) :=
          ha ▸ numericalFrobenius_mem_pseudoFrobeniusSet hS
        rw [Set.mem_singleton_iff] at hf
        rwa [← hf] at ha
      refine (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mpr fun n hn ↦ ?_
      constructor
      · intro hnS hsub
        have hsum : n + (S.numericalConductor - 1 - n) = S.numericalConductor - 1 := by omega
        exact numericalConductor_sub_one_notMem hS htop (hsum ▸ S.add_mem hnS hsub)
      · intro hm_not
        set m : ℕ := S.numericalConductor - 1 - n
        let A : Set ℕ := {s ∈ S | m + s ∉ S}
        have hA_ne : A.Nonempty := ⟨0, S.zero_mem, by simpa using hm_not⟩
        have hA_bdd : BddAbove A := by
          refine ⟨S.numericalConductor, fun s ⟨_, hnot⟩ ↦ ?_⟩
          by_contra! hgt
          exact hnot (mem_of_numericalConductor_le hS (by omega))
        let s₀ : ℕ := sSup A
        have hs₀_mem : s₀ ∈ A := Nat.sSup_mem hA_ne hA_bdd
        have hpf : (m + s₀ : ℤ) ∈ S.pseudoFrobeniusSet := by
          rw [mem_pseudoFrobeniusSet_iff]
          refine ⟨fun t ht heq ↦ hs₀_mem.2 (show m + s₀ ∈ S from (by omega : m + s₀ = t) ▸ ht),
            fun t ht _ ↦ ?_⟩
          have hst_not : s₀ + t ∉ A := fun hmem ↦ by
            have hle := le_csSup hA_bdd hmem
            omega
          have hmem_add : m + (s₀ + t) ∈ S := by
            by_contra hnot
            exact hst_not ⟨S.add_mem hs₀_mem.1 ht, hnot⟩
          exact ⟨m + (s₀ + t), hmem_add, by omega⟩
        rw [hpf_eq, Set.mem_singleton_iff] at hpf
        have h1 := numericalFrobenius_add_one S
        have hn_eq : n = s₀ := by omega
        exact hn_eq ▸ hs₀_mem.1

/-- Every numerical semigroup of embedding dimension at most `2` has type `t(S) = 1`. -/
theorem numericalType_eq_one_of_embeddingDimension_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 2) : S.numericalType = 1 :=
  numericalType_eq_one_of_isSymmetricNumerical
    (isSymmetricNumerical_of_embeddingDimension_le_two hS he)

end EmbeddingDimAtMostTwo

section EmbeddingDimThreeHelpers

private lemma mem_closure_three_iff {a b c w : ℕ} :
    w ∈ closure ({a, b, c} : Set ℕ) ↔ ∃ q u v : ℕ, w = q * a + u * b + v * c := by
  constructor
  · intro hw
    induction hw using closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨q₁, u₁, v₁, rfl⟩ := ihx
      obtain ⟨q₂, u₂, v₂, rfl⟩ := ihy
      exact ⟨q₁ + q₂, u₁ + u₂, v₁ + v₂, by ring⟩
  · rintro ⟨q, u, v, rfl⟩
    have ha : a ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    have hb : b ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    have hc : c ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    simpa [smul_eq_mul] using add_mem (add_mem (nsmul_mem ha q) (nsmul_mem hb u)) (nsmul_mem hc v)

private lemma mem_closure_pair_mul_iff {p r x : ℕ} :
    x ∈ closure ({p, r} : Set ℕ) ↔ ∃ u v : ℕ, u * p + v * r = x := by
  simp [mem_closure_pair, smul_eq_mul]

private lemma isMinimalGenerator_of_mem_set {S : AddSubmonoid ℕ} {G : Set ℕ}
    (hmin : S.minimalGenerators = G) {x : ℕ} (hx : x ∈ G) : S.IsMinimalGenerator x :=
  (mem_minimalGenerators_iff S).mp (hmin ▸ hx)

private lemma notMem_closure_pair_of_minimalGenerators {S : AddSubmonoid ℕ} {a b c : ℕ}
    (hmin : S.minimalGenerators = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) :
    a ∉ closure ({b, c} : Set ℕ) := by
  intro ha
  obtain ⟨u, v, huv⟩ := mem_closure_pair_mul_iff.mp ha
  have ha_mg := (isMinimalGenerator_iff S a).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert a {b, c}))
  have hb_mg := (isMinimalGenerator_iff S b).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert_of_mem a (Set.mem_insert b _)))
  have hc_mg := (isMinimalGenerator_iff S c).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)))
  rcases u with _ | u
  · rcases v with _ | v
    · omega
    · rcases v with _ | v
      · exact hac (by omega)
      · exact ha_mg.2.2 c hc_mg.1 ((v + 1) * c) (S.nsmul_mem hc_mg.1 (v + 1)) hc_mg.2.1
          (Nat.mul_pos (Nat.succ_pos v) hc_mg.2.1) (by rw [← huv]; ring)
  · rcases u with _ | u
    · rcases v with _ | v
      · exact hab (by omega)
      · exact ha_mg.2.2 b hb_mg.1 ((v + 1) * c) (S.nsmul_mem hc_mg.1 (v + 1)) hb_mg.2.1
          (Nat.mul_pos (Nat.succ_pos v) hc_mg.2.1) (by rw [← huv]; ring)
    · exact ha_mg.2.2 b hb_mg.1 ((u + 1) * b + v * c)
        (S.add_mem (S.nsmul_mem hb_mg.1 (u + 1)) (S.nsmul_mem hc_mg.1 v))
        hb_mg.2.1 (by have := hb_mg.2.1; nlinarith) (by rw [← huv]; ring)

private noncomputable def relOrder (p q r : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k * q ∈ closure ({p, r} : Set ℕ)}

private noncomputable def relTail (p q r : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ u : ℕ, relOrder p q r * q = u * p + v * r}

private noncomputable def relHead (p q r : ℕ) : ℕ :=
  (relOrder p q r * q - relTail p q r * r) / p

private lemma relOrder_nonempty {p q r : ℕ} (hp : 0 < p) :
    {k : ℕ | 0 < k ∧ k * q ∈ closure ({p, r} : Set ℕ)}.Nonempty :=
  ⟨p, hp, mem_closure_pair_mul_iff.mpr ⟨q, 0, by simp [mul_comm]⟩⟩

private lemma relOrder_pos {p q r : ℕ} (hp : 0 < p) : 0 < relOrder p q r :=
  (Nat.sInf_mem (relOrder_nonempty (q := q) (r := r) hp)).1

private lemma relOrder_mul_mem {p q r : ℕ} (hp : 0 < p) :
    relOrder p q r * q ∈ closure ({p, r} : Set ℕ) :=
  (Nat.sInf_mem (relOrder_nonempty (q := q) (r := r) hp)).2

private lemma relOrder_le {p q r k : ℕ} (hk : 0 < k) (hmem : k * q ∈ closure ({p, r} : Set ℕ)) :
    relOrder p q r ≤ k :=
  Nat.sInf_le ⟨hk, hmem⟩

private lemma two_le_relOrder {p q r : ℕ} (hp : 0 < p) (hq_not : q ∉ closure ({p, r} : Set ℕ)) :
    2 ≤ relOrder p q r := by
  have hpos := relOrder_pos (q := q) (r := r) hp
  have hmem := relOrder_mul_mem (q := q) (r := r) hp
  by_contra! hlt
  have heq : relOrder p q r = 1 := by omega
  rw [heq, one_mul] at hmem
  exact hq_not hmem

private lemma relOrder_swap (p q r : ℕ) : relOrder p q r = relOrder r q p := by
  simp only [relOrder, Set.pair_comm p r]

private lemma relTail_set_nonempty {p q r : ℕ} (hp : 0 < p) :
    {v : ℕ | ∃ u : ℕ, relOrder p q r * q = u * p + v * r}.Nonempty := by
  obtain ⟨u, v, huv⟩ := mem_closure_pair_mul_iff.mp (relOrder_mul_mem (q := q) (r := r) hp)
  exact ⟨v, u, huv.symm⟩

private lemma relHead_mul_add_relTail_mul {p q r : ℕ} (hp : 0 < p) :
    relOrder p q r * q = relHead p q r * p + relTail p q r * r := by
  obtain ⟨u, hu⟩ := Nat.sInf_mem (relTail_set_nonempty (q := q) (r := r) hp)
  have htail : sInf {v : ℕ | ∃ u : ℕ, relOrder p q r * q = u * p + v * r} = relTail p q r := rfl
  rw [htail] at hu
  have hhead : relHead p q r = u := by
    rw [relHead, hu, Nat.add_sub_cancel, Nat.mul_div_cancel u hp]
  rwa [hhead]

private lemma relTail_le {p q r u v : ℕ} (h : relOrder p q r * q = u * p + v * r) :
    relTail p q r ≤ v :=
  Nat.sInf_le ⟨u, h⟩

private lemma relTail_lt_of_pos_relHead {a b c : ℕ} (ha : 0 < a) (hxa : 1 ≤ relHead a b c) :
    relTail a c b < relOrder a b c ∧ relTail a b c < relOrder a c b := by
  have hcb_pos : 0 < relOrder a b c := relOrder_pos ha
  have hcc_pos : 0 < relOrder a c b := relOrder_pos ha
  have h1 : relOrder a b c * b = relHead a b c * a + relTail a b c * c :=
    relHead_mul_add_relTail_mul ha
  have h2 : relOrder a c b * c = relHead a c b * a + relTail a c b * b :=
    relHead_mul_add_relTail_mul ha
  have hyb_lt : relTail a c b < relOrder a b c := by
    by_contra! hle
    have hexp : relOrder a c b * c =
        (relHead a c b + relHead a b c) * a + (relTail a c b - relOrder a b c) * b +
          relTail a b c * c := by
      zify [hle] at h1 h2 ⊢
      linarith
    by_cases hxc : relOrder a c b ≤ relTail a b c
    · have ha_pos : 0 < (relHead a c b + relHead a b c) * a := Nat.mul_pos (by omega) ha
      have hc_le : relOrder a c b * c ≤ relTail a b c * c := Nat.mul_le_mul_right c hxc
      omega
    · have hlt : relTail a b c < relOrder a c b := Nat.lt_of_not_ge hxc
      have hsub : (relOrder a c b - relTail a b c) * c =
          (relHead a c b + relHead a b c) * a + (relTail a c b - relOrder a b c) * b := by
        zify [hle, hlt.le] at hexp ⊢
        linarith
      have hmem : (relOrder a c b - relTail a b c) * c ∈ closure ({a, b} : Set ℕ) :=
        mem_closure_pair_mul_iff.mpr
          ⟨relHead a c b + relHead a b c, relTail a c b - relOrder a b c, hsub.symm⟩
      have hle_cc := relOrder_le (by omega) hmem
      have hxc0 : relTail a b c = 0 := by omega
      rw [hxc0, zero_mul, add_zero] at hexp
      have hyb_le := relTail_le hexp
      omega
  have hxc_lt : relTail a b c < relOrder a c b := by
    by_contra! hle
    have hsub : (relOrder a b c - relTail a c b) * b =
        (relHead a b c + relHead a c b) * a + (relTail a b c - relOrder a c b) * c := by
      zify [hyb_lt.le, hle] at h1 h2 ⊢
      linarith
    have hmem : (relOrder a b c - relTail a c b) * b ∈ closure ({a, c} : Set ℕ) :=
      mem_closure_pair_mul_iff.mpr
        ⟨relHead a b c + relHead a c b, relTail a b c - relOrder a c b, hsub.symm⟩
    have hle_cb := relOrder_le (by omega) hmem
    have hyb0 : relTail a c b = 0 := by omega
    have h1' : relOrder a b c * b =
        (relHead a b c + relHead a c b) * a + (relTail a b c - relOrder a c b) * c := by
      rw [hyb0, Nat.sub_zero] at hsub
      exact hsub
    have hxc_le := relTail_le h1'
    omega
  exact ⟨hyb_lt, hxc_lt⟩

private lemma aperySet_subset_LShape_of_pos_relHead {S : AddSubmonoid ℕ} {a b c : ℕ}
    (hclos : closure ({a, b, c} : Set ℕ) = S)
    (ha : 0 < a) (hcc_ge : 2 ≤ relOrder a c b) (hxa : 1 ≤ relHead a b c)
    (hyb_lt : relTail a c b < relOrder a b c) (hxc_lt : relTail a b c < relOrder a c b) :
    S.aperySet a ⊆
      (fun p : ℕ × ℕ ↦ p.1 * b + p.2 * c) ''
        {p : ℕ × ℕ | p.1 < relOrder a b c ∧ p.2 < relOrder a c b ∧
          (p.1 < relOrder a b c - relTail a c b ∨ p.2 < relOrder a c b - relTail a b c)} := by
  have h1 : relOrder a b c * b = relHead a b c * a + relTail a b c * c :=
    relHead_mul_add_relTail_mul ha
  have h2 : relOrder a c b * c = relHead a c b * a + relTail a c b * b :=
    relHead_mul_add_relTail_mul ha
  have hdiag : (relOrder a b c - relTail a c b) * b + (relOrder a c b - relTail a b c) * c =
      (relHead a b c + relHead a c b) * a := by
    zify [hyb_lt.le, hxc_lt.le] at h1 h2 ⊢
    linarith
  have hap_not_sub : ∀ w ∈ S.aperySet a, ∀ q u v : ℕ,
      1 ≤ q → w = q * a + u * b + v * c → False := by
    intro w hw q u v hq hw_eq
    have ha_le_w : a ≤ w := by
      have : 1 * a ≤ q * a := Nat.mul_le_mul_right a hq
      omega
    have hsub_mem : w - a ∈ S := by
      have hsub_eq : w - a = (q - 1) * a + u * b + v * c := by
        have hq1 : (q - 1) * a + a = q * a := by rw [← add_one_mul, Nat.sub_add_cancel hq]
        omega
      rw [hsub_eq, ← hclos]
      exact mem_closure_three_iff.mpr ⟨q - 1, u, v, rfl⟩
    exact (mem_aperySet_iff_sub.mp hw).2 ha_le_w hsub_mem
  intro w hw
  have hw_clos : w ∈ closure ({a, b, c} : Set ℕ) := hclos.symm ▸ aperySet_subset hw
  obtain ⟨q, u₀, v₀, hquv⟩ := mem_closure_three_iff.mp hw_clos
  have hq0 : q = 0 := by
    by_contra hq
    exact hap_not_sub w hw q u₀ v₀ (Nat.pos_of_ne_zero hq) hquv
  rw [hq0, zero_mul, zero_add] at hquv
  let V : Set ℕ := {v : ℕ | ∃ u : ℕ, w = u * b + v * c}
  have hV_ne : V.Nonempty := ⟨v₀, u₀, hquv⟩
  let v : ℕ := sInf V
  obtain ⟨u, huv⟩ := Nat.sInf_mem hV_ne
  have hu_lt : u < relOrder a b c := by
    by_contra! hcb_le
    have hw_eq : w = relHead a b c * a + (u - relOrder a b c) * b + (v + relTail a b c) * c := by
      zify [hcb_le] at h1 huv ⊢
      linarith
    exact hap_not_sub w hw (relHead a b c) (u - relOrder a b c) (v + relTail a b c) hxa hw_eq
  have hv_lt : v < relOrder a c b := by
    by_contra! hcc_le
    by_cases hya : 1 ≤ relHead a c b
    · have hw_eq : w = relHead a c b * a + (u + relTail a c b) * b + (v - relOrder a c b) * c := by
        zify [hcc_le] at h2 huv ⊢
        linarith
      exact hap_not_sub w hw (relHead a c b) (u + relTail a c b) (v - relOrder a c b) hya hw_eq
    · have hya0 : relHead a c b = 0 := by omega
      have hw_eq : w = (u + relTail a c b) * b + (v - relOrder a c b) * c := by
        rw [hya0, zero_mul, zero_add] at h2
        zify [hcc_le] at h2 huv ⊢
        linarith
      have hv_le : v ≤ v - relOrder a c b := Nat.sInf_le ⟨u + relTail a c b, hw_eq⟩
      omega
  have hL : u < relOrder a b c - relTail a c b ∨ v < relOrder a c b - relTail a b c := by
    by_contra hnot
    push Not at hnot
    have hw_eq : w = (relHead a b c + relHead a c b) * a +
        (u - (relOrder a b c - relTail a c b)) * b +
        (v - (relOrder a c b - relTail a b c)) * c := by
      zify [hnot.1, hnot.2] at hdiag huv ⊢
      linarith
    exact hap_not_sub w hw (relHead a b c + relHead a c b)
      (u - (relOrder a b c - relTail a c b)) (v - (relOrder a c b - relTail a b c))
      (by omega) hw_eq
  exact ⟨(u, v), ⟨hu_lt, hv_lt, hL⟩, huv.symm⟩

private lemma semigroupLE_mul_add_mul {S : AddSubmonoid ℕ} {b c u v A B : ℕ}
    (hb : b ∈ S) (hc : c ∈ S) (hu : u ≤ A) (hv : v ≤ B) :
    S.SemigroupLE ((u * b + v * c : ℕ) : ℤ) ((A * b + B * c : ℕ) : ℤ) := by
  rw [semigroupLE_iff]
  refine ⟨(A - u) * b + (B - v) * c, S.add_mem (S.nsmul_mem hb _) (S.nsmul_mem hc _), ?_⟩
  have hu1 : u + (A - u) = A := Nat.add_sub_cancel' hu
  have hv1 : v + (B - v) = B := Nat.add_sub_cancel' hv
  have hsum : u * b + v * c + ((A - u) * b + (B - v) * c) = A * b + B * c := by
    calc u * b + v * c + ((A - u) * b + (B - v) * c)
        = (u + (A - u)) * b + (v + (B - v)) * c := by ring
      _ = A * b + B * c := by rw [hu1, hv1]
  omega

private lemma modEq_injOn_LShape {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hyb_lt : relTail a c b < relOrder a b c) (hxc_lt : relTail a b c < relOrder a c b) :
    let R : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | p.1 < relOrder a b c ∧ p.2 < relOrder a c b ∧
        (p.1 < relOrder a b c - relTail a c b ∨ p.2 < relOrder a c b - relTail a b c)}
    ∀ p ∈ R, ∀ q ∈ R, p.1 * b + p.2 * c ≡ q.1 * b + q.2 * c [MOD a] → p = q := by
  intro R ⟨u₁, v₁⟩ hp ⟨u₂, v₂⟩ hq hmod
  wlog hv : v₂ ≤ v₁ generalizing u₁ v₁ u₂ v₂
  · exact (this u₂ v₂ hq u₁ v₁ hp hmod.symm (by omega)).symm
  obtain ⟨hu₁, hv₁, hL₁⟩ := hp
  obtain ⟨hu₂, hv₂, hL₂⟩ := hq
  dsimp only at hu₁ hv₁ hL₁ hu₂ hv₂ hL₂
  have h1 : relOrder a b c * b = relHead a b c * a + relTail a b c * c :=
    relHead_mul_add_relTail_mul ha
  have h2 : relOrder a c b * c = relHead a c b * a + relTail a c b * b :=
    relHead_mul_add_relTail_mul ha
  by_cases hu : u₂ ≤ u₁
  · set b₀ := u₁ - u₂
    set c₀ := v₁ - v₂
    have hle_sum : u₂ * b + v₂ * c ≤ u₁ * b + v₁ * c := by nlinarith
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle_sum).mp hmod.symm
    have hk_eq : b₀ * b + c₀ * c = k * a := by
      dsimp only [b₀, c₀]
      zify [hu, hv, hle_sum] at hk ⊢
      linarith
    have hb₀_lt : b₀ < relOrder a b c := by omega
    have hc₀_lt : c₀ < relOrder a c b := by omega
    have hL₀ : b₀ < relOrder a b c - relTail a c b ∨ c₀ < relOrder a c b - relTail a b c := by
      rcases hL₁ with hp1 | hp2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases Nat.eq_zero_or_pos b₀ with hb₀_0 | hb₀_pos
    · rcases Nat.eq_zero_or_pos c₀ with hc₀_0 | hc₀_pos
      · ext <;> omega
      · exfalso
        rw [hb₀_0, zero_mul, zero_add] at hk_eq
        have hmem : c₀ * c ∈ closure ({a, b} : Set ℕ) :=
          mem_closure_pair_mul_iff.mpr ⟨k, 0, by simp [hk_eq]⟩
        exact absurd (relOrder_le hc₀_pos hmem) (not_le_of_gt hc₀_lt)
    · rcases Nat.eq_zero_or_pos c₀ with hc₀_0 | hc₀_pos
      · exfalso
        rw [hc₀_0, zero_mul, add_zero] at hk_eq
        have hmem : b₀ * b ∈ closure ({a, c} : Set ℕ) :=
          mem_closure_pair_mul_iff.mpr ⟨k, 0, by simp [hk_eq]⟩
        exact absurd (relOrder_le hb₀_pos hmem) (not_le_of_gt hb₀_lt)
      · exfalso
        rcases hL₀ with hb₀_cut | hc₀_cut
        · have heq : (b₀ + relTail a c b) * b + relHead a c b * a =
              k * a + (relOrder a c b - c₀) * c := by
            zify [hc₀_lt.le] at h2 hk_eq ⊢
            linarith
          by_cases hya : relHead a c b ≤ k
          · have hsub : (b₀ + relTail a c b) * b =
                (k - relHead a c b) * a + (relOrder a c b - c₀) * c := by
              zify [hya, hc₀_lt.le] at heq ⊢
              linarith
            have hmem : (b₀ + relTail a c b) * b ∈ closure ({a, c} : Set ℕ) :=
              mem_closure_pair_mul_iff.mpr
                ⟨k - relHead a c b, relOrder a c b - c₀, hsub.symm⟩
            exact absurd (relOrder_le (by omega) hmem) (not_le_of_gt (by omega))
          · have hlt : k < relHead a c b := Nat.lt_of_not_ge hya
            have hsub : (relOrder a c b - c₀) * c =
                (relHead a c b - k) * a + (b₀ + relTail a c b) * b := by
              zify [hlt.le, hc₀_lt.le] at heq ⊢
              linarith
            have hmem : (relOrder a c b - c₀) * c ∈ closure ({a, b} : Set ℕ) :=
              mem_closure_pair_mul_iff.mpr
                ⟨relHead a c b - k, b₀ + relTail a c b, hsub.symm⟩
            exact absurd (relOrder_le (by omega) hmem) (not_le_of_gt (by omega))
        · have heq : (c₀ + relTail a b c) * c + relHead a b c * a =
              k * a + (relOrder a b c - b₀) * b := by
            zify [hb₀_lt.le] at h1 hk_eq ⊢
            linarith
          by_cases hxa : relHead a b c ≤ k
          · have hsub : (c₀ + relTail a b c) * c =
                (k - relHead a b c) * a + (relOrder a b c - b₀) * b := by
              zify [hxa, hb₀_lt.le] at heq ⊢
              linarith
            have hmem : (c₀ + relTail a b c) * c ∈ closure ({a, b} : Set ℕ) :=
              mem_closure_pair_mul_iff.mpr
                ⟨k - relHead a b c, relOrder a b c - b₀, hsub.symm⟩
            exact absurd (relOrder_le (by omega) hmem) (not_le_of_gt (by omega))
          · have hlt : k < relHead a b c := Nat.lt_of_not_ge hxa
            have hsub : (relOrder a b c - b₀) * b =
                (relHead a b c - k) * a + (c₀ + relTail a b c) * c := by
              zify [hlt.le, hb₀_lt.le] at heq ⊢
              linarith
            have hmem : (relOrder a b c - b₀) * b ∈ closure ({a, c} : Set ℕ) :=
              mem_closure_pair_mul_iff.mpr
                ⟨relHead a b c - k, c₀ + relTail a b c, hsub.symm⟩
            exact absurd (relOrder_le (by omega) hmem) (not_le_of_gt (by omega))
  · exfalso
    have hu_lt : u₁ < u₂ := Nat.lt_of_not_ge hu
    set b₀ := u₂ - u₁
    set c₀ := v₁ - v₂
    have hb₀_pos : 0 < b₀ := by omega
    have hb₀_lt : b₀ < relOrder a b c := by omega
    have hc₀_lt : c₀ < relOrder a c b := by omega
    by_cases hle : b₀ * b ≤ c₀ * c
    · have hmod' : b₀ * b ≡ c₀ * c [MOD a] := by
        rw [Nat.modEq_iff_dvd]
        have hz : ((c₀ * c : ℕ) : ℤ) - ((b₀ * b : ℕ) : ℤ) =
            ((u₁ * b + v₁ * c : ℕ) : ℤ) - ((u₂ * b + v₂ * c : ℕ) : ℤ) := by
          dsimp only [b₀, c₀]
          zify [hu_lt.le, hv]
          ring
        rw [hz]
        exact Nat.modEq_iff_dvd.mp hmod.symm
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod'
      have hc₀_eq : c₀ * c = k * a + b₀ * b := by
        zify [hle] at hk ⊢
        linarith
      have hc₀_pos : 0 < c₀ := by
        by_contra! hc₀0
        have h0 : c₀ = 0 := by omega
        rw [h0, zero_mul] at hc₀_eq
        have hpos : 0 < b₀ * b := Nat.mul_pos hb₀_pos hb
        omega
      have hmem : c₀ * c ∈ closure ({a, b} : Set ℕ) :=
        mem_closure_pair_mul_iff.mpr ⟨k, b₀, hc₀_eq.symm⟩
      exact absurd (relOrder_le hc₀_pos hmem) (not_le_of_gt hc₀_lt)
    · have hle' : c₀ * c ≤ b₀ * b := by omega
      have hmod' : c₀ * c ≡ b₀ * b [MOD a] := by
        rw [Nat.modEq_iff_dvd]
        have hz : ((b₀ * b : ℕ) : ℤ) - ((c₀ * c : ℕ) : ℤ) =
            ((u₂ * b + v₂ * c : ℕ) : ℤ) - ((u₁ * b + v₁ * c : ℕ) : ℤ) := by
          dsimp only [b₀, c₀]
          zify [hu_lt.le, hv]
          ring
        rw [hz]
        exact Nat.modEq_iff_dvd.mp hmod
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle').mp hmod'
      have hb₀_eq : b₀ * b = k * a + c₀ * c := by
        zify [hle'] at hk ⊢
        linarith
      have hmem : b₀ * b ∈ closure ({a, c} : Set ℕ) :=
        mem_closure_pair_mul_iff.mpr ⟨k, c₀, hb₀_eq.symm⟩
      exact absurd (relOrder_le hb₀_pos hmem) (not_le_of_gt hb₀_lt)

private lemma ncard_semigroupMaximals_aperySet_le_two_case1 {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a b c : ℕ} (hclos : closure ({a, b, c} : Set ℕ) = S)
    (ha : 0 < a) (hb : 0 < b) (hc_not : c ∉ closure ({a, b} : Set ℕ))
    (hxa : 1 ≤ relHead a b c) :
    (S.semigroupMaximals (S.aperySet a)).ncard ≤ 2 := by
  have hcb_pos : 0 < relOrder a b c := relOrder_pos ha
  have hcc_ge : 2 ≤ relOrder a c b := two_le_relOrder ha hc_not
  obtain ⟨hyb_lt, hxc_lt⟩ := relTail_lt_of_pos_relHead ha hxa
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * b + p.2 * c
  let R : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1 < relOrder a b c ∧ p.2 < relOrder a c b ∧
      (p.1 < relOrder a b c - relTail a c b ∨ p.2 < relOrder a c b - relTail a b c)}
  have hap_sub : S.aperySet a ⊆ f '' R :=
    aperySet_subset_LShape_of_pos_relHead hclos ha hcc_ge hxa hyb_lt hxc_lt
  have haS : a ∈ S := hclos ▸ subset_closure (by simp)
  have hbS : b ∈ S := hclos ▸ subset_closure (by simp)
  have hcS : c ∈ S := hclos ▸ subset_closure (by simp)
  have hR_sub : f '' R ⊆ S.aperySet a := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, ⟨hw_ap, hw_mod⟩, -⟩ := existsUnique_aperySet_mem_modEq hS haS ha (f p)
    obtain ⟨q, hq, hfq⟩ := hap_sub hw_ap
    have hmod_pq : f q ≡ f p [MOD a] := hfq.symm ▸ hw_mod
    have hqp : q = p := modEq_injOn_LShape ha hb hyb_lt hxc_lt q hq p hp hmod_pq
    rw [← hqp, hfq]
    exact hw_ap
  have hap_eq : S.aperySet a = f '' R := Set.Subset.antisymm hap_sub hR_sub
  let m₁ : ℕ := (relOrder a b c - relTail a c b - 1) * b + (relOrder a c b - 1) * c
  let m₂ : ℕ := (relOrder a b c - 1) * b + (relOrder a c b - relTail a b c - 1) * c
  have hm₁_ap : m₁ ∈ S.aperySet a := by
    rw [hap_eq]
    refine ⟨(relOrder a b c - relTail a c b - 1, relOrder a c b - 1), ?_, rfl⟩
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  have hm₂_ap : m₂ ∈ S.aperySet a := by
    rw [hap_eq]
    refine ⟨(relOrder a b c - 1, relOrder a c b - relTail a b c - 1), ?_, rfl⟩
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
  have hmax_sub : S.semigroupMaximals (S.aperySet a) ⊆ {m₁, m₂} := by
    intro w hw
    rw [mem_semigroupMaximals_iff] at hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv, hL⟩, hw_eq⟩ := hap_eq ▸ hw.1
    dsimp only [f] at hw_eq
    dsimp only at hu hv hL
    rcases hL with hu_cut | hv_cut
    · have hle : S.SemigroupLE (w : ℤ) (m₁ : ℤ) :=
        hw_eq ▸ semigroupLE_mul_add_mul hbS hcS (by omega) (by omega)
      exact Or.inl (hw.2 m₁ hm₁_ap hle).symm
    · have hle : S.SemigroupLE (w : ℤ) (m₂ : ℤ) :=
        hw_eq ▸ semigroupLE_mul_add_mul hbS hcS (by omega) (by omega)
      exact Or.inr (hw.2 m₂ hm₂_ap hle).symm
  have hle2 : ({m₁, m₂} : Set ℕ).ncard ≤ 2 := by
    have h1 := Set.ncard_insert_le m₁ ({m₂} : Set ℕ)
    rw [Set.ncard_singleton] at h1
    exact h1
  exact (Set.ncard_le_ncard hmax_sub (Set.toFinite {m₁, m₂})).trans hle2

private lemma relOrder_eq_div_gcd_of_relHead_eq_zero {p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hhead : relHead p q r = 0) :
    relOrder p q r = r / Nat.gcd q r := by
  have h1 : relOrder p q r * q = relHead p q r * p + relTail p q r * r :=
    relHead_mul_add_relTail_mul hp
  rw [hhead, zero_mul, zero_add] at h1
  set d := Nat.gcd q r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq
  have hd_q : d ∣ q := Nat.gcd_dvd_left q r
  have hd_r : d ∣ r := Nat.gcd_dvd_right q r
  set q' := q / d
  set r' := r / d
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hd_q).symm
  have hr_eq : r = d * r' := (Nat.mul_div_cancel' hd_r).symm
  have hcop : q'.Coprime r' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd hr hd_r) hd_pos
  have hle : relOrder p q r ≤ r' := by
    have hmem : r' * q ∈ closure ({p, r} : Set ℕ) := by
      refine mem_closure_pair_mul_iff.mpr ⟨0, q', ?_⟩
      simp only [zero_mul, zero_add]
      calc q' * r = q' * (d * r') := by rw [hr_eq]
        _ = r' * (d * q') := by ring
        _ = r' * q := by rw [← hq_eq]
    exact relOrder_le hr'_pos hmem
  have hdvd : r' ∣ relOrder p q r := by
    have hmul : d * (relOrder p q r * q') = d * (relTail p q r * r') := by
      calc d * (relOrder p q r * q') = relOrder p q r * (d * q') := by ring
        _ = relOrder p q r * q := by rw [← hq_eq]
        _ = relTail p q r * r := h1
        _ = relTail p q r * (d * r') := by rw [← hr_eq]
        _ = d * (relTail p q r * r') := by ring
    have hcancel := Nat.eq_of_mul_eq_mul_left hd_pos hmul
    exact hcop.symm.dvd_of_dvd_mul_right ⟨relTail p q r, hcancel.trans (mul_comm _ _)⟩
  exact le_antisymm hle (Nat.le_of_dvd (relOrder_pos hp) hdvd)

private lemma ncard_semigroupMaximals_aperySet_le_two_case2 {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a b c : ℕ} (hclos : closure ({a, b, c} : Set ℕ) = S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : relHead a b c = 0) (h2 : relHead a c b = 0)
    (h3 : relHead b c a = 0) (h5 : relHead c b a = 0) :
    (S.semigroupMaximals (S.aperySet a)).ncard ≤ 2 := by
  set d₁ := Nat.gcd b c
  set d₂ := Nat.gcd a c
  set d₃ := Nat.gcd a b
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left c hb
  have hc_b : relOrder a b c = c / d₁ := relOrder_eq_div_gcd_of_relHead_eq_zero ha hb hc h1
  have hc_c : relOrder a c b = b / d₁ := by
    rw [relOrder_eq_div_gcd_of_relHead_eq_zero ha hc hb h2, Nat.gcd_comm]
  have hc_ba : relOrder c b a = a / d₃ := by
    rw [relOrder_eq_div_gcd_of_relHead_eq_zero hc hb ha h5, Nat.gcd_comm]
  have hc_ca : relOrder b c a = a / d₂ := by
    rw [relOrder_eq_div_gcd_of_relHead_eq_zero hb hc ha h3, Nat.gcd_comm]
  have heq_cb : c / d₁ = a / d₃ := by rw [← hc_b, relOrder_swap, hc_ba]
  have heq_cc : b / d₁ = a / d₂ := by rw [← hc_c, relOrder_swap, hc_ca]
  have hsetGcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1 := by
    rw [← isNumericalSemigroup_closure_iff, hclos]
    exact hS
  have hd₂₃_cop : d₂.Coprime d₃ := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one, ← hsetGcd, Nat.dvd_setGcd_iff]
    intro m hm
    have hg_d₂ : Nat.gcd d₂ d₃ ∣ d₂ := Nat.gcd_dvd_left d₂ d₃
    have hg_d₃ : Nat.gcd d₂ d₃ ∣ d₃ := Nat.gcd_dvd_right d₂ d₃
    rcases hm with hm | hm | hm
    · exact hm ▸ hg_d₂.trans (Nat.gcd_dvd_left a c)
    · exact hm ▸ hg_d₃.trans (Nat.gcd_dvd_right a b)
    · exact hm ▸ hg_d₂.trans (Nat.gcd_dvd_right a c)
  have hdvd_a : d₂ * d₃ ∣ a := hd₂₃_cop.mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left a b)
  obtain ⟨k, hk_a⟩ := hdvd_a
  have hk_one : k = 1 := by
    have hk_b : k ∣ b := by
      have ha_div_d₂ : a / d₂ = d₃ * k := by
        rw [hk_a, show d₂ * d₃ * k = d₂ * (d₃ * k) by ring]
        exact Nat.mul_div_right _ (Nat.gcd_pos_of_pos_left c ha)
      have hb_eq : b = d₁ * (b / d₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
      rw [heq_cc, ha_div_d₂] at hb_eq
      exact ⟨d₁ * d₃, by rw [hb_eq]; ring⟩
    have hk_c : k ∣ c := by
      have ha_div_d₃ : a / d₃ = d₂ * k := by
        rw [hk_a, show d₂ * d₃ * k = d₃ * (d₂ * k) by ring]
        exact Nat.mul_div_right _ (Nat.gcd_pos_of_pos_left b ha)
      have hc_eq : c = d₁ * (c / d₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
      rw [heq_cb, ha_div_d₃] at hc_eq
      exact ⟨d₁ * d₂, by rw [hc_eq]; ring⟩
    have hk_dvd : k ∣ 1 := by
      rw [← hsetGcd, Nat.dvd_setGcd_iff]
      rintro m (rfl | rfl | rfl)
      · exact ⟨d₂ * d₃, by rw [hk_a]; ring⟩
      · exact hk_b
      · exact hk_c
    exact Nat.dvd_one.mp hk_dvd
  have ha_prod : a = d₂ * d₃ := by rw [hk_a, hk_one, mul_one]
  have hcb_eq : relOrder a b c = d₂ := by
    rw [hc_b, heq_cb, ha_prod, mul_comm d₂ d₃,
      Nat.mul_div_right d₂ (Nat.gcd_pos_of_pos_left b ha)]
  have hcc_eq : relOrder a c b = d₃ := by
    rw [hc_c, heq_cc, ha_prod, Nat.mul_div_right d₃ (Nat.gcd_pos_of_pos_left c ha)]
  have hcb_mul_b : d₂ * b = d₁ * a := by
    have hb_eq : b = d₁ * (b / d₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
    calc d₂ * b = d₂ * (d₁ * d₃) := by rw [hb_eq, heq_cc, ha_prod,
          Nat.mul_div_right d₃ (Nat.gcd_pos_of_pos_left c ha)]
      _ = d₁ * (d₂ * d₃) := by ring
      _ = d₁ * a := by rw [← ha_prod]
  have hcc_mul_c : d₃ * c = d₁ * a := by
    have hc_eq : c = d₁ * (c / d₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
    calc d₃ * c = d₃ * (d₁ * d₂) := by rw [hc_eq, heq_cb, ha_prod, mul_comm d₂ d₃,
          Nat.mul_div_right d₂ (Nat.gcd_pos_of_pos_left b ha)]
      _ = d₁ * (d₂ * d₃) := by ring
      _ = d₁ * a := by rw [← ha_prod]
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * b + p.2 * c
  let R₀ : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 < d₂ ∧ p.2 < d₃}
  have hap_sub : S.aperySet a ⊆ f '' R₀ := by
    intro w hw
    obtain ⟨q, u, v, hquv⟩ := mem_closure_three_iff.mp (hclos.symm ▸ aperySet_subset hw)
    have hap_no : ∀ q' u' v' : ℕ, 1 ≤ q' → w = q' * a + u' * b + v' * c → False := by
      intro q' u' v' hq' hw_eq
      have ha_le : a ≤ w := by
        have := Nat.mul_le_mul_right a hq'
        omega
      refine (mem_aperySet_iff_sub.mp hw).2 ha_le ?_
      have hsub : w - a = (q' - 1) * a + u' * b + v' * c := by
        have hq1 : (q' - 1) * a + a = q' * a := by rw [← add_one_mul, Nat.sub_add_cancel hq']
        omega
      rw [hsub, ← hclos]
      exact mem_closure_three_iff.mpr ⟨q' - 1, u', v', rfl⟩
    have hq0 : q = 0 := by
      by_contra hq
      exact hap_no q u v (Nat.pos_of_ne_zero hq) hquv
    rw [hq0, zero_mul, zero_add] at hquv
    have hu_lt : u < d₂ := by
      by_contra! hle
      have hw_eq : w = d₁ * a + (u - d₂) * b + v * c := by
        zify [hle] at hcb_mul_b hquv ⊢
        linarith
      exact hap_no d₁ (u - d₂) v hd₁_pos hw_eq
    have hv_lt : v < d₃ := by
      by_contra! hle
      have hw_eq : w = d₁ * a + u * b + (v - d₃) * c := by
        zify [hle] at hcc_mul_c hquv ⊢
        linarith
      exact hap_no d₁ u (v - d₃) hd₁_pos hw_eq
    exact ⟨(u, v), ⟨hu_lt, hv_lt⟩, hquv.symm⟩
  have hR₀_fin : R₀ = ↑(Finset.range d₂ ×ˢ Finset.range d₃) := by
    ext ⟨u, v⟩
    simp [R₀]
  have hR₀_finite : R₀.Finite := hR₀_fin ▸ Finset.finite_toSet _
  have hR₀_card : R₀.ncard = a := by
    rw [hR₀_fin, Set.ncard_coe_finset, Finset.card_product, Finset.card_range, Finset.card_range,
      ha_prod]
  have haS : a ∈ S := hclos ▸ subset_closure (by simp)
  have hbS : b ∈ S := hclos ▸ subset_closure (by simp)
  have hcS : c ∈ S := hclos ▸ subset_closure (by simp)
  have hap_card : (S.aperySet a).ncard = a := by
    rw [← Nat.card_coe_set_eq, hS.natCard_aperySet haS]
  have hap_eq : S.aperySet a = f '' R₀ := by
    refine Set.eq_of_subset_of_ncard_le hap_sub ?_ (hR₀_finite.image f)
    rw [hap_card, ← hR₀_card]
    exact Set.ncard_image_le hR₀_finite
  have hd₂_pos : 0 < d₂ := Nat.gcd_pos_of_pos_left c ha
  have hd₃_pos : 0 < d₃ := Nat.gcd_pos_of_pos_left b ha
  let m : ℕ := (d₂ - 1) * b + (d₃ - 1) * c
  have hm_ap : m ∈ S.aperySet a := by
    rw [hap_eq]
    exact ⟨(d₂ - 1, d₃ - 1), ⟨Nat.sub_lt hd₂_pos one_pos, Nat.sub_lt hd₃_pos one_pos⟩, rfl⟩
  have hmax_sub : S.semigroupMaximals (S.aperySet a) ⊆ {m} := by
    intro w hw
    rw [mem_semigroupMaximals_iff] at hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hw_eq⟩ := hap_eq ▸ hw.1
    dsimp only [f] at hw_eq
    have hle : S.SemigroupLE (w : ℤ) (m : ℤ) :=
      hw_eq ▸ semigroupLE_mul_add_mul hbS hcS (by omega) (by omega)
    exact Set.mem_singleton_iff.mpr (hw.2 m hm_ap hle).symm
  exact (Set.ncard_le_ncard hmax_sub (Set.finite_singleton m)).trans
    (by rw [Set.ncard_singleton]; decide)

end EmbeddingDimThreeHelpers

section EmbeddingDimThreeMain

/-- In any numerical semigroup `S` with three pairwise distinct minimal generators `{a, b, c}`,
at least one generator `g ∈ S.minimalGenerators` satisfies
`(S.semigroupMaximals (S.aperySet g)).ncard ≤ 2`. -/
theorem exists_mem_minimalGenerators_ncard_semigroupMaximals_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmin : S.minimalGenerators = {a, b, c}) :
    ∃ g ∈ S.minimalGenerators, (S.semigroupMaximals (S.aperySet g)).ncard ≤ 2 := by
  have hclos : closure ({a, b, c} : Set ℕ) = S := by rw [← hmin, closure_minimalGenerators]
  have ha_mg := (isMinimalGenerator_iff S a).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert a {b, c}))
  have hb_mg := (isMinimalGenerator_iff S b).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert_of_mem a (Set.mem_insert b _)))
  have hc_mg := (isMinimalGenerator_iff S c).mp
    (isMinimalGenerator_of_mem_set hmin (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)))
  have ha := ha_mg.2.1
  have hb := hb_mg.2.1
  have hc := hc_mg.2.1
  have ha_not : a ∉ closure ({b, c} : Set ℕ) :=
    notMem_closure_pair_of_minimalGenerators hmin hab hac
  have hb_not : b ∉ closure ({a, c} : Set ℕ) :=
    notMem_closure_pair_of_minimalGenerators (by rw [hmin]; ext x; simp; tauto) hab.symm hbc
  have hc_not : c ∉ closure ({a, b} : Set ℕ) :=
    notMem_closure_pair_of_minimalGenerators (by rw [hmin]; ext x; simp; tauto) hac.symm hbc.symm
  by_cases h1 : 1 ≤ relHead a b c
  · exact ⟨a, hmin ▸ Set.mem_insert a {b, c},
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos ha hb hc_not h1⟩
  by_cases h2 : 1 ≤ relHead a c b
  · have hclos' : closure ({a, c, b} : Set ℕ) = S := by
      rwa [show ({a, c, b} : Set ℕ) = {a, b, c} by ext x; simp; tauto]
    exact ⟨a, hmin ▸ Set.mem_insert a {b, c},
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos' ha hc hb_not h2⟩
  by_cases h3 : 1 ≤ relHead b c a
  · have hclos' : closure ({b, c, a} : Set ℕ) = S := by
      rwa [show ({b, c, a} : Set ℕ) = {a, b, c} by ext x; simp; tauto]
    exact ⟨b, hmin ▸ Set.mem_insert_of_mem a (Set.mem_insert b {c}),
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos' hb hc ha_not h3⟩
  by_cases h4 : 1 ≤ relHead b a c
  · have hclos' : closure ({b, a, c} : Set ℕ) = S := by
      rwa [show ({b, a, c} : Set ℕ) = {a, b, c} by ext x; simp; tauto]
    exact ⟨b, hmin ▸ Set.mem_insert_of_mem a (Set.mem_insert b {c}),
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos' hb ha
        (by rwa [Set.pair_comm]) h4⟩
  by_cases h5 : 1 ≤ relHead c a b
  · have hclos' : closure ({c, a, b} : Set ℕ) = S := by
      rwa [show ({c, a, b} : Set ℕ) = {a, b, c} by ext x; simp; tauto]
    exact ⟨c, hmin ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl),
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos' hc ha
        (by rwa [Set.pair_comm]) h5⟩
  by_cases h6 : 1 ≤ relHead c b a
  · have hclos' : closure ({c, b, a} : Set ℕ) = S := by
      rwa [show ({c, b, a} : Set ℕ) = {a, b, c} by ext x; simp; tauto]
    exact ⟨c, hmin ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl),
      ncard_semigroupMaximals_aperySet_le_two_case1 hS hclos' hc hb
        (by rwa [Set.pair_comm]) h6⟩
  have h10 : relHead a b c = 0 := by omega
  have h20 : relHead a c b = 0 := by omega
  have h30 : relHead b c a = 0 := by omega
  have h60 : relHead c b a = 0 := by omega
  exact ⟨a, hmin ▸ Set.mem_insert a {b, c},
    ncard_semigroupMaximals_aperySet_le_two_case2 hS hclos ha hb hc h10 h20 h30 h60⟩

/-- **Fröberg–Gottlieb–Häggkvist / Herzog type-2 theorem**: every numerical semigroup `S` of
embedding dimension at most `3` has type `t(S) ≤ 2`. -/
theorem numericalType_le_two_of_embeddingDimension_le_three {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 3) : S.numericalType ≤ 2 := by
  rcases eq_or_lt_of_le he with he3 | he2
  · rw [embeddingDimension_def] at he3
    obtain ⟨a, b, c, hab, hac, hbc, hmin⟩ := Set.ncard_eq_three.mp he3
    obtain ⟨g, hg_mem, hg_le⟩ :=
      exists_mem_minimalGenerators_ncard_semigroupMaximals_le_two hS hab hac hbc hmin
    have hg_mg := (isMinimalGenerator_iff S g).mp hg_mem
    rw [numericalType_def, pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet hg_mg.1 hg_mg.2.1]
    have hfin : (S.semigroupMaximals (S.aperySet g)).Finite :=
      (hS.finite_aperySet (n := g)).subset fun _ h ↦ h.1
    exact (Set.ncard_image_le hfin).trans hg_le
  · have ht1 := numericalType_eq_one_of_embeddingDimension_le_two hS (by omega)
    omega

/-- **Wilf's conjecture in embedding dimension at most `3`**: every numerical semigroup `S` with
`e(S) ≤ 3` satisfies Wilf's inequality `F(S) ≤ e(S) n(S) - 1`. -/
theorem IsWilfNumerical.of_embeddingDimension_le_three {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension ≤ 3) : S.IsWilfNumerical := by
  by_cases he2 : S.embeddingDimension ≤ 2
  · exact isWilfNumerical_of_isSymmetricNumerical
      (isSymmetricNumerical_of_embeddingDimension_le_two hS he2)
  · have he3 : S.embeddingDimension = 3 := by omega
    have ht2 := numericalType_le_two_of_embeddingDimension_le_three hS he
    exact IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension hS (by omega)

end EmbeddingDimThreeMain

section Witnesses

private lemma mem_closure_of_ge {s : Set ℕ} {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ closure s) {n : ℕ} (hn : c ≤ n) : n ∈ closure s := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k (c + a) with hk | hk
    · exact hbase k hn hk
    · simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using
        add_mem (ih (k - a) (by omega) (by omega)) (subset_closure ha)

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · rw [show (6 : ℕ) = 3 + 3 by decide]
      exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
    · refine mem_closure_of_ge (a := 3) (c := 8) (by simp) (by decide) (fun k hlo hhi ↦ ?_) hn
      interval_cases k
      · rw [show (8 : ℕ) = 3 + 5 by decide]
        exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
      · simpa using nsmul_mem (subset_closure (by simp : (3 : ℕ) ∈ ({3, 5} : Set ℕ))) 3
      · simpa using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2

/-- Positive `e = 2` witness: `⟨3, 5⟩` has embedding dimension `2`. -/
theorem embeddingDimension_closure_three_five :
    (closure ({3, 5} : Set ℕ)).embeddingDimension = 2 := by
  have hmin : (closure ({3, 5} : Set ℕ)).minimalGenerators = {3, 5} := by
    apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
    intro x hx
    rcases hx with rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_three_five_iff] at ha hb; omega⟩
  rw [embeddingDimension_def, hmin, Set.ncard_pair (by decide)]

/-- Positive `e = 2` witness: `⟨3, 5⟩` has type `1` (being symmetric). -/
theorem numericalType_closure_three_five :
    (closure ({3, 5} : Set ℕ)).numericalType = 1 :=
  numericalType_eq_one_of_embeddingDimension_le_two
    ((isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide))
    (by rw [embeddingDimension_closure_three_five])

/-- Positive `e = 2` witness: `⟨3, 5⟩` satisfies Wilf's inequality. -/
theorem isWilfNumerical_closure_three_five :
    (closure ({3, 5} : Set ℕ)).IsWilfNumerical :=
  IsWilfNumerical.of_embeddingDimension_le_three
    ((isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide))
    (by rw [embeddingDimension_closure_three_five]; decide)

private lemma mem_closure_four_five_seven_iff (n : ℕ) :
    n ∈ closure ({4, 5, 7} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 5 ∨ 7 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · refine mem_closure_of_ge (a := 4) (c := 7) (by simp) (by decide) (fun k hlo hhi ↦ ?_) hn
      interval_cases k
      · exact subset_closure (by simp)
      · simpa using nsmul_mem (subset_closure (by simp : (4 : ℕ) ∈ ({4, 5, 7} : Set ℕ))) 2
      · rw [show (9 : ℕ) = 4 + 5 by decide]
        exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
      · simpa using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({4, 5, 7} : Set ℕ))) 2

private lemma isNumericalSemigroup_closure_four_five_seven :
    (closure ({4, 5, 7} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨7, fun n hn ↦ (mem_closure_four_five_seven_iff n).mpr (.inr (.inr (.inr hn)))⟩

/-- Positive `e = 3` witness: `⟨4, 5, 7⟩` has embedding dimension `3`. -/
theorem embeddingDimension_closure_four_five_seven :
    (closure ({4, 5, 7} : Set ℕ)).embeddingDimension = 3 := by
  have hmin : (closure ({4, 5, 7} : Set ℕ)).minimalGenerators = {4, 5, 7} := by
    apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
    intro x hx
    rcases hx with rfl | rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_four_five_seven_iff] at ha hb; omega⟩
  rw [embeddingDimension_def, hmin]
  have hfin : ({4, 5, 7} : Set ℕ) = ↑({4, 5, 7} : Finset ℕ) := by simp
  rw [hfin, Set.ncard_coe_finset]
  decide

/-- Positive `e = 3` witness: `⟨4, 5, 7⟩` has pseudo-Frobenius set `{3, 6}`. -/
theorem pseudoFrobeniusSet_closure_four_five_seven :
    (closure ({4, 5, 7} : Set ℕ)).pseudoFrobeniusSet = {3, 6} := by
  have hS := isNumericalSemigroup_closure_four_five_seven
  have hne : closure ({4, 5, 7} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ closure ({4, 5, 7} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_four_five_seven_iff] at h1
    omega
  ext x
  rw [mem_pseudoFrobeniusSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpos := pos_of_mem_pseudoFrobeniusSet hS hne hx
    have hnot : x.toNat ∉ closure ({4, 5, 7} : Set ℕ) := fun hmem ↦
      hx.1 x.toNat hmem (Int.toNat_of_nonneg hpos.le)
    rw [mem_closure_four_five_seven_iff] at hnot
    have hle6 : x ≤ 6 := by omega
    rcases show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨t, htS, ht⟩ := hx.2 5 (subset_closure (by simp)) (by decide)
      rw [mem_closure_four_five_seven_iff] at htS; omega
    · obtain ⟨t, htS, ht⟩ := hx.2 4 (subset_closure (by simp)) (by decide)
      rw [mem_closure_four_five_seven_iff] at htS; omega
    · exact Or.inl rfl
    · omega
    · omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨fun s hs _ ↦ ?_, fun s hs hs0 ↦ ?_⟩ <;>
        rw [mem_closure_four_five_seven_iff] at hs
      · omega
      · exact ⟨3 + s, (mem_closure_four_five_seven_iff _).mpr (.inr (.inr (.inr (by omega)))),
          by omega⟩
    · refine ⟨fun s hs _ ↦ ?_, fun s hs hs0 ↦ ?_⟩ <;>
        rw [mem_closure_four_five_seven_iff] at hs
      · omega
      · exact ⟨6 + s, (mem_closure_four_five_seven_iff _).mpr (.inr (.inr (.inr (by omega)))),
          by omega⟩

/-- Positive `e = 3` witness: `⟨4, 5, 7⟩` attains the Herzog bound `t(S) = 2`. -/
theorem numericalType_closure_four_five_seven :
    (closure ({4, 5, 7} : Set ℕ)).numericalType = 2 := by
  rw [numericalType_def, pseudoFrobeniusSet_closure_four_five_seven, Set.ncard_pair (by decide)]

/-- Positive `e = 3` witness: `⟨4, 5, 7⟩` satisfies Wilf's inequality. -/
theorem isWilfNumerical_closure_four_five_seven :
    (closure ({4, 5, 7} : Set ℕ)).IsWilfNumerical :=
  IsWilfNumerical.of_embeddingDimension_le_three
    isNumericalSemigroup_closure_four_five_seven
    (by rw [embeddingDimension_closure_four_five_seven])

private lemma mem_closure_four_five_six_seven_iff (n : ℕ) :
    n ∈ closure ({4, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ 4 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · refine mem_closure_of_ge (a := 4) (c := 4) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k <;> exact subset_closure (by simp)

private lemma isNumericalSemigroup_closure_four_five_six_seven :
    (closure ({4, 5, 6, 7} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨4, fun n hn ↦ (mem_closure_four_five_six_seven_iff n).mpr (.inr hn)⟩

/-- Sharpness witness: `⟨4, 5, 6, 7⟩` has embedding dimension `4`. -/
theorem embeddingDimension_closure_four_five_six_seven :
    (closure ({4, 5, 6, 7} : Set ℕ)).embeddingDimension = 4 := by
  have hmin : (closure ({4, 5, 6, 7} : Set ℕ)).minimalGenerators = {4, 5, 6, 7} := by
    apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_four_five_six_seven_iff] at ha hb; omega⟩
  rw [embeddingDimension_def, hmin]
  have hfin : ({4, 5, 6, 7} : Set ℕ) = ↑({4, 5, 6, 7} : Finset ℕ) := by simp
  rw [hfin, Set.ncard_coe_finset]
  decide

/-- Sharpness witness: `⟨4, 5, 6, 7⟩` has pseudo-Frobenius set `{1, 2, 3}`. -/
theorem pseudoFrobeniusSet_closure_four_five_six_seven :
    (closure ({4, 5, 6, 7} : Set ℕ)).pseudoFrobeniusSet = {1, 2, 3} := by
  have hS := isNumericalSemigroup_closure_four_five_six_seven
  have hne : closure ({4, 5, 6, 7} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ closure ({4, 5, 6, 7} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_four_five_six_seven_iff] at h1
    omega
  ext x
  rw [mem_pseudoFrobeniusSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpos := pos_of_mem_pseudoFrobeniusSet hS hne hx
    have hnot : x.toNat ∉ closure ({4, 5, 6, 7} : Set ℕ) := fun hmem ↦
      hx.1 x.toNat hmem (Int.toNat_of_nonneg hpos.le)
    rw [mem_closure_four_five_six_seven_iff] at hnot
    omega
  · rintro (rfl | rfl | rfl) <;>
      refine ⟨fun s hs _ ↦ ?_, fun s hs hs0 ↦ ?_⟩ <;>
      rw [mem_closure_four_five_six_seven_iff] at hs
    · omega
    · exact ⟨1 + s, (mem_closure_four_five_six_seven_iff _).mpr (.inr (by omega)), by omega⟩
    · omega
    · exact ⟨2 + s, (mem_closure_four_five_six_seven_iff _).mpr (.inr (by omega)), by omega⟩
    · omega
    · exact ⟨3 + s, (mem_closure_four_five_six_seven_iff _).mpr (.inr (by omega)), by omega⟩

/-- Sharpness witness: `⟨4, 5, 6, 7⟩` has type `3`. -/
theorem numericalType_closure_four_five_six_seven :
    (closure ({4, 5, 6, 7} : Set ℕ)).numericalType = 3 := by
  rw [numericalType_def, pseudoFrobeniusSet_closure_four_five_six_seven]
  have hfin : ({1, 2, 3} : Set ℤ) = ↑({1, 2, 3} : Finset ℤ) := by simp
  rw [hfin, Set.ncard_coe_finset]
  decide

/-- Sharpness counterexample at `e = 4`: the bound `t(S) ≤ 2` fails in embedding dimension `4`,
as witnessed by `⟨4, 5, 6, 7⟩` (`e = 4`, `t = 3 > 2`). -/
theorem exists_embeddingDimension_four_two_lt_numericalType :
    ∃ S : AddSubmonoid ℕ,
      S.IsNumericalSemigroup ∧ S.embeddingDimension = 4 ∧ 2 < S.numericalType :=
  ⟨closure ({4, 5, 6, 7} : Set ℕ), isNumericalSemigroup_closure_four_five_six_seven,
    embeddingDimension_closure_four_five_six_seven,
    by rw [numericalType_closure_four_five_six_seven]; decide⟩

end Witnesses

end AddSubmonoid
