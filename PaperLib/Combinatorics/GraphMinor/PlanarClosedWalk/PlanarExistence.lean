module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarLink

/-!
# Existence of Genus-0 Planar Maps for Finite 3-Connected Wagner-Planar Graphs

This module completes the finite half of Kuratowski / Wagner / Thomassen's planarity theorem:

1. **Star Insertion Into a Simple Face** (`exists_isPlanarMap_insertVertex_in_simpleFace`):
   given a finite genus-0 planar map `(G.induce {v₀}ᶜ, RH)` and a simple facial cycle `L` containing
   all `r ≥ 2` neighbors of `v₀` in `G`, inserting `v₀` inside `L` yields a genus-0 planar map
   `(G, RG)` whose facial cycle `F_{r-1}` is simple and contains `v₀` together with the outer arc
   of `L`.
2. **Finite 3-Connected Planarity** (`exists_isPlanarMap_of_threeConnected_isWagnerPlanar`):
   every finite 3-connected Wagner-planar graph admits a genus-0 planar map `R` (`R.IsPlanarMap`),
   proved by strong induction via Thomassen's contraction lemma, the link cycle lemma, the cyclic
   order trichotomy, `K₅` / `K₃,₃` minor obstructions, and two successive star insertions.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Star Insertion Into a Simple Face -/

section StarInsertion

variable {V : Type*}

/-- Modular predecessor on `Fin r` (requires `0 < r`). -/
private def finPred {r : ℕ} (hr : 0 < r) (t : Fin r) : Fin r :=
  ⟨(t.1 + r - 1) % r, Nat.mod_lt _ hr⟩

/-- Modular successor on `Fin r` (requires `0 < r`). -/
private def finSucc {r : ℕ} (hr : 0 < r) (t : Fin r) : Fin r :=
  ⟨(t.1 + 1) % r, Nat.mod_lt _ hr⟩

private lemma finSucc_finPred {r : ℕ} (hr : 0 < r) (t : Fin r) :
    finSucc hr (finPred hr t) = t := by
  apply Fin.ext; dsimp only [finSucc, finPred]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : t.1 + r - 1 + 1 = t.1 + r := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]

private lemma finPred_finSucc {r : ℕ} (hr : 0 < r) (t : Fin r) :
    finPred hr (finSucc hr t) = t := by
  apply Fin.ext; dsimp only [finSucc, finPred]
  by_cases hlast : t.1 + 1 < r
  · rw [Nat.mod_eq_of_lt hlast, show t.1 + 1 + r - 1 = t.1 + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt t.2]
  · have ht : t.1 + 1 = r := by omega
    rw [ht, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cyclic arc length from neighbor index `idx t` to `idx (finSucc hr t)` modulo `m`. -/
private def starArcLen {m r : ℕ} (hr : 0 < r) (idx : Fin r ↪o Fin m) (t : Fin r) : ℕ :=
  ((idx (finSucc hr t)).1 + m - (idx t).1) % m

private lemma starInsert_permOrbitCount {W : Type*} [Finite W] {H : SimpleGraph W}
    (RH : H.RotationScheme) (d₀ : H.Dart) {r : ℕ} (hr2 : 2 ≤ r)
    (hm3 : 3 ≤ (RH.faceWalk d₀).length)
    (idx : Fin r ↪o Fin (RH.faceWalk d₀).length)
    (φ : Equiv.Perm (H.Dart ⊕ Fin r ⊕ Fin r))
    (hφ_inl_other : ∀ dH : H.Dart,
      (∀ t : Fin r, dH ≠ (RH.facePerm ^ (((idx t).1 + (RH.faceWalk d₀).length - 1) %
        (RH.faceWalk d₀).length)) d₀) →
      φ (Sum.inl dH) = Sum.inl (RH.facePerm dH))
    (hφ_trace : ∀ (t : Fin r) (s : ℕ), s < starArcLen (by omega) idx t →
      (φ ^ (s + 1)) (Sum.inr (Sum.inl t)) =
        Sum.inl ((RH.facePerm ^ (((idx t).1 + s) % (RH.faceWalk d₀).length)) d₀))
    (hφ_hit_in : ∀ t : Fin r,
      (φ ^ (starArcLen (by omega) idx t + 1)) (Sum.inr (Sum.inl t)) =
        Sum.inr (Sum.inr (finSucc (by omega) t)))
    (hφ_close : ∀ t : Fin r,
      (φ ^ (starArcLen (by omega) idx t + 2)) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inl t)) :
    permOrbitCount φ + 1 = permOrbitCount RH.facePerm + r := by
  classical
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hr_pos : 0 < r := by omega
  let m := (RH.faceWalk d₀).length
  let arcLen := starArcLen hr_pos idx
  have hfin0 : RH.HasFiniteFace d₀ := RH.hasFiniteFace_of_finite d₀
  have hfaceLen : RH.faceLen d₀ = m := (RH.length_faceWalk d₀).symm
  let f : ℕ → H.Dart := fun k ↦ (RH.facePerm ^ k) d₀
  let eIn : Fin r → H.Dart := fun t ↦ f (((idx t).1 + m - 1) % m)
  have hf_mod : ∀ k : ℕ, f (k % m) = f k := fun k ↦ by
    dsimp only [f]; rw [← hfaceLen]; exact RH.pow_facePerm_mod_faceLen hfin0 k
  have hex_arc : ∀ k : Fin m, ∃ t : Fin r, ∃ s : ℕ, s < arcLen t ∧ k.1 = ((idx t).1 + s) % m := by
    intro k
    let S : Finset (Fin r) := Finset.univ.filter fun t : Fin r ↦ idx t ≤ k
    by_cases hS : S.Nonempty
    · let t := S.max' hS
      have ht_le : idx t ≤ k := (Finset.mem_filter.mp (S.max'_mem hS)).2
      by_cases hlast : t.1 + 1 < r
      · have hsucc_gt : k < idx (finSucc hr_pos t) := by
          by_contra hle
          have hmem : finSucc hr_pos t ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
          have hle_max := S.le_max' _ hmem
          have hval : (finSucc hr_pos t).1 = t.1 + 1 := Nat.mod_eq_of_lt hlast
          have : t.1 + 1 ≤ t.1 := hval ▸ hle_max
          omega
        have harc_eq : arcLen t = (idx (finSucc hr_pos t)).1 - (idx t).1 := by
          dsimp only [arcLen, starArcLen]
          rw [show (idx (finSucc hr_pos t)).1 + m - (idx t).1 =
            ((idx (finSucc hr_pos t)).1 - (idx t).1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨t, k.1 - (idx t).1, by omega, ?_⟩
        rw [Nat.add_sub_cancel' ht_le, Nat.mod_eq_of_lt k.2]
      · have ht_last : t.1 + 1 = r := by omega
        have hsucc0 : finSucc hr_pos t = ⟨0, hr_pos⟩ :=
          Fin.ext (by dsimp [finSucc]; rw [ht_last, Nat.mod_self])
        have hlt_idx : idx (finSucc hr_pos t) < idx t := idx.strictMono (by
          rw [hsucc0]; change 0 < t.1; omega)
        have harc_eq : arcLen t = (idx (finSucc hr_pos t)).1 + m - (idx t).1 := by
          dsimp only [arcLen, starArcLen]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨t, k.1 - (idx t).1, by omega, ?_⟩
        rw [Nat.add_sub_cancel' ht_le, Nat.mod_eq_of_lt k.2]
    · let t : Fin r := ⟨r - 1, by omega⟩
      have hk_lt0 : k < idx ⟨0, hr_pos⟩ := by
        by_contra hle
        exact hS ⟨⟨0, hr_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩⟩
      have hsucc0 : finSucc hr_pos t = ⟨0, hr_pos⟩ :=
        Fin.ext (by dsimp [finSucc, t]; rw [Nat.sub_add_cancel hr_pos, Nat.mod_self])
      have hlt_idx : idx (finSucc hr_pos t) < idx t := idx.strictMono (by
        rw [hsucc0]; change 0 < r - 1; omega)
      have harc_eq : arcLen t = (idx (finSucc hr_pos t)).1 + m - (idx t).1 := by
        dsimp only [arcLen, starArcLen]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨t, m - (idx t).1 + k.1, by rw [harc_eq, hsucc0]; omega, ?_⟩
      rw [show (idx t).1 + (m - (idx t).1 + k.1) = k.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.2]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid RH.facePerm)
  let q0 : Q := ⟦d₀⟧
  let faceTag : (H.Dart ⊕ Fin r ⊕ Fin r) → {q : Q // q ≠ q0} ⊕ Fin r := fun x ↦
    match x with
    | Sum.inl dH =>
      if h : RH.facePerm.SameCycle d₀ dH then
        Sum.inr (hex_arc ⟨h.exists_nat_pow_eq.choose % m, Nat.mod_lt _ (by omega)⟩).choose
      else
        Sum.inl ⟨⟦dH⟧, fun heq ↦ h (Quotient.exact heq.symm)⟩
    | Sum.inr (Sum.inl t) => Sum.inr t
    | Sum.inr (Sum.inr t) => Sum.inr (finPred hr_pos t)
  have hsc_of_tag_inr : ∀ (x : H.Dart ⊕ Fin r ⊕ Fin r) (t : Fin r),
      faceTag x = Sum.inr t → φ.SameCycle (Sum.inr (Sum.inl t)) x := by
    intro x t htag
    rcases x with dH | t' | t'
    · by_cases h : RH.facePerm.SameCycle d₀ dH
      · simp only [faceTag, dite_eq_left_of_eq_true (eq_true h), Sum.inr.injEq] at htag
        have hspec :=
          (hex_arc ⟨h.exists_nat_pow_eq.choose % m, Nat.mod_lt _ (by omega)⟩).choose_spec
        rw [htag] at hspec
        obtain ⟨s, hs_lt, hs_eq⟩ := hspec
        refine ⟨(s + 1 : ℕ), ?_⟩
        rw [zpow_natCast, hφ_trace t s hs_lt]
        change Sum.inl (f (((idx t).1 + s) % m)) = Sum.inl dH
        rw [← hs_eq, hf_mod]
        exact congrArg Sum.inl h.exists_nat_pow_eq.choose_spec
      · simp only [faceTag, dite_eq_right_of_eq_false (eq_false h)] at htag
        exact (Sum.inl_ne_inr htag).elim
    · simp only [faceTag, Sum.inr.injEq] at htag; subst htag; exact .rfl
    · simp only [faceTag, Sum.inr.injEq] at htag
      have ht' : t' = finSucc hr_pos t := by rw [← htag, finSucc_finPred]
      rw [ht']; exact ⟨(arcLen t + 1 : ℕ), hφ_hit_in t⟩
  have hφ_pow_in_arc : ∀ (t : Fin r) (k : ℕ),
      (φ ^ k) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inl t) ∨
      (∃ s < arcLen t, (φ ^ k) (Sum.inr (Sum.inl t)) = Sum.inl (f (((idx t).1 + s) % m))) ∨
      (φ ^ k) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inr (finSucc hr_pos t)) := by
    intro t k
    have hmul : ∀ c : ℕ,
        (φ ^ (c * (arcLen t + 2))) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inl t) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hφ_close t, ih]
    have hmod_eq : (φ ^ k) (Sum.inr (Sum.inl t)) =
        (φ ^ (k % (arcLen t + 2))) (Sum.inr (Sum.inl t)) := by
      conv_lhs => rw [← Nat.div_add_mod k (arcLen t + 2), add_comm, pow_add, Equiv.Perm.mul_apply,
        mul_comm (arcLen t + 2), hmul]
    rw [hmod_eq]
    have hlt := Nat.mod_lt k (show 0 < arcLen t + 2 by omega)
    generalize hu : k % (arcLen t + 2) = u at hlt ⊢
    by_cases hu0 : u = 0
    · left; rw [hu0]; rfl
    · by_cases hu_last : u = arcLen t + 1
      · right; right; rw [hu_last]; exact hφ_hit_in t
      · right; left; refine ⟨u - 1, by omega, ?_⟩
        rw [show u = (u - 1) + 1 by omega]
        exact hφ_trace t (u - 1) (by change u - 1 < arcLen t; omega)
  have hnot_sc_distinct : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      ¬ φ.SameCycle (Sum.inr (Sum.inl t₁)) (Sum.inr (Sum.inl t₂)) := by
    intro t₁ t₂ hne hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    rcases hφ_pow_in_arc t₁ k with h1 | ⟨s, _, h1⟩ | h1
    · rw [h1] at hk; exact hne (Sum.inl.inj (Sum.inr.inj hk))
    · rw [h1] at hk; exact Sum.inl_ne_inr hk
    · rw [h1] at hk; exact Sum.inr_ne_inl (Sum.inr.inj hk)
  have hφ_pow_out : ∀ (dH : H.Dart) (hn : ¬ RH.facePerm.SameCycle d₀ dH) (k : ℕ),
      (φ ^ k) (Sum.inl dH) = Sum.inl ((RH.facePerm ^ k) dH) := by
    intro dH hn k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hne_eIn : ∀ t : Fin r, (RH.facePerm ^ k) dH ≠ eIn t := fun t heq ↦ by
        apply hn
        have hsc1 : RH.facePerm.SameCycle d₀ (eIn t) :=
          ⟨(((idx t).1 + m - 1) % m : ℕ), by rw [zpow_natCast]⟩
        have hsc2 : RH.facePerm.SameCycle dH ((RH.facePerm ^ k) dH) := ⟨k, rfl⟩
        exact hsc1.trans (heq.symm ▸ hsc2.symm)
      rw [hφ_inl_other _ hne_eIn, pow_succ', Equiv.Perm.mul_apply]
  have hφ_sameCycle_iff : ∀ x y : H.Dart ⊕ Fin r ⊕ Fin r,
      φ.SameCycle x y ↔ faceTag x = faceTag y := by
    intro x y
    constructor
    · intro hsc
      cases hx : faceTag x with
      | inr t₁ =>
        have hsc1 := (hsc_of_tag_inr x t₁ hx).trans hsc
        cases hy : faceTag y with
        | inr t₂ =>
          have hsc2 := hsc1.trans (hsc_of_tag_inr y t₂ hy).symm
          by_contra hne
          exact hnot_sc_distinct t₁ t₂ (fun h ↦ hne (congrArg Sum.inr h)) hsc2
        | inl q₂ =>
          exfalso
          rcases y with dH | t | t
          · by_cases h0 : RH.facePerm.SameCycle d₀ dH
            · simp only [faceTag, dite_eq_left_of_eq_true (eq_true h0)] at hy
              exact Sum.inr_ne_inl hy
            · obtain ⟨k, hk⟩ := hsc1.exists_nat_pow_eq
              rcases hφ_pow_in_arc t₁ k with h1 | ⟨s, _, h1⟩ | h1
              · rw [h1] at hk; exact Sum.inr_ne_inl hk
              · rw [h1] at hk
                have hdH := Sum.inl.inj hk
                exact h0 ⟨(((idx t₁).1 + s) % m : ℕ), hdH⟩
              · rw [h1] at hk; exact Sum.inr_ne_inl hk
          · simp [faceTag] at hy
          · simp [faceTag] at hy
      | inl q₁ =>
        rcases x with d₁ | t | t
        · by_cases h1 : RH.facePerm.SameCycle d₀ d₁
          · simp only [faceTag, dite_eq_left_of_eq_true (eq_true h1)] at hx
            exact (Sum.inr_ne_inl hx).elim
          · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
            rw [hφ_pow_out d₁ h1 k] at hk
            cases y with
            | inl d₂ =>
              have hd₂ : (RH.facePerm ^ k) d₁ = d₂ := Sum.inl.inj hk
              have hsc12 : RH.facePerm.SameCycle d₁ d₂ := ⟨k, hd₂⟩
              have h2 : ¬ RH.facePerm.SameCycle d₀ d₂ := fun h02 ↦ h1 (h02.trans hsc12.symm)
              simp only [faceTag, dite_eq_right_of_eq_false (eq_false h1),
                dite_eq_right_of_eq_false (eq_false h2)] at hx ⊢
              rw [← hx]
              congr 1; exact Subtype.ext (Quotient.sound hsc12)
            | inr _ => exact (Sum.inl_ne_inr hk).elim
        · simp [faceTag] at hx
        · simp [faceTag] at hx
    · intro htag
      cases hx : faceTag x with
      | inr t =>
        exact (hsc_of_tag_inr x t hx).symm.trans (hsc_of_tag_inr y t (htag.symm.trans hx))
      | inl q =>
        have hy : faceTag y = Sum.inl q := htag.symm.trans hx
        rcases x with d₁ | t | t <;> rcases y with d₂ | t' | t' <;>
          try (simp [faceTag] at hx hy; done)
        by_cases h1 : RH.facePerm.SameCycle d₀ d₁
        · simp [faceTag, dite_eq_left_of_eq_true (eq_true h1)] at hx
        · by_cases h2 : RH.facePerm.SameCycle d₀ d₂
          · simp [faceTag, dite_eq_left_of_eq_true (eq_true h2)] at hy
          · simp only [faceTag, dite_eq_right_of_eq_false (eq_false h1)] at hx
            simp only [faceTag, dite_eq_right_of_eq_false (eq_false h2)] at hy
            have hq_eq : (⟦d₁⟧ : Q) = ⟦d₂⟧ :=
              congrArg Subtype.val ((Sum.inl.inj hx).trans (Sum.inl.inj hy).symm)
            have hsc12 : RH.facePerm.SameCycle d₁ d₂ := Quotient.exact hq_eq
            obtain ⟨k, hk⟩ := hsc12.exists_nat_pow_eq
            exact ⟨(k : ℕ), by rw [zpow_natCast, hφ_pow_out d₁ h1 k, hk]⟩
  let qMap : Quotient (Equiv.Perm.SameCycle.setoid φ) → {q : Q // q ≠ q0} ⊕ Fin r :=
    Quotient.lift faceTag fun x y hsc ↦ (hφ_sameCycle_iff x y).mp hsc
  have hbij : Function.Bijective qMap := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hφ_sameCycle_iff x₁ x₂).mpr hab)
    · rcases y with ⟨q, hq⟩ | t
      · obtain ⟨dH, rfl⟩ := Quotient.exists_rep q
        have hn : ¬ RH.facePerm.SameCycle d₀ dH := fun hsc ↦ hq (Quotient.sound hsc.symm)
        refine ⟨⟦Sum.inl dH⟧, ?_⟩
        change faceTag (Sum.inl dH) = _
        simp only [faceTag, dite_eq_right_of_eq_false (eq_false hn)]
      · exact ⟨⟦Sum.inr (Sum.inl t)⟧, rfl⟩
  have hcard_φ : permOrbitCount φ = Nat.card ({q : Q // q ≠ q0} ⊕ Fin r) := by
    rw [permOrbitCount_def, Nat.card_congr (Equiv.ofBijective qMap hbij)]
  have hcard_Q : Nat.card {q : Q // q ≠ q0} + 1 = permOrbitCount RH.facePerm := by
    have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ q0) (Set.toFinite _)
    rw [← Set.compl_eq_univ_sdiff] at h1
    rw [permOrbitCount_def]
    change Nat.card ({q : Q | q ≠ q0} : Set Q) + 1 = Nat.card Q
    have heqS : ({q : Q | q ≠ q0} : Set Q) = ({q0}ᶜ : Set Q) := by ext x; simp
    rw [heqS]
    simpa [Set.ncard_def, Set.ncard_univ] using h1
  rw [hcard_φ, Nat.card_sum, Nat.card_fin]
  omega

private lemma starInsert_lastFace [Finite V] {G : SimpleGraph V}
    (v₀ : V) {RH : (G.induce ({v₀}ᶜ : Set V)).RotationScheme}
    (d₀ : (G.induce ({v₀}ᶜ : Set V)).Dart)
    (hnd : (RH.faceWalk d₀).Nodup) (hlen : 3 ≤ (RH.faceWalk d₀).length)
    {r : ℕ} (hr2 : 2 ≤ r)
    (idx : Fin r ↪o Fin (RH.faceWalk d₀).length)
    (RG : G.RotationScheme)
    (eDart : G.Dart ≃ (G.induce ({v₀}ᶜ : Set V)).Dart ⊕ Fin r ⊕ Fin r)
    (heDart_inl : ∀ dH : (G.induce ({v₀}ᶜ : Set V)).Dart, (eDart.symm (Sum.inl dH)).fst = dH.fst.1)
    (heDart_out : ∀ t : Fin r, (eDart.symm (Sum.inr (Sum.inl t))).fst = v₀)
    (heDart_in : ∀ t : Fin r,
      (eDart.symm (Sum.inr (Sum.inr t))).fst = ((RH.faceWalk d₀)[(idx t).1]'(idx t).2).1)
    (φ : Equiv.Perm ((G.induce ({v₀}ᶜ : Set V)).Dart ⊕ Fin r ⊕ Fin r))
    (hφ_def : φ = eDart.permCongr RG.facePerm)
    (hφ_trace : ∀ (t : Fin r) (s : ℕ), s < starArcLen (by omega) idx t →
      (φ ^ (s + 1)) (Sum.inr (Sum.inl t)) =
        Sum.inl ((RH.facePerm ^ (((idx t).1 + s) % (RH.faceWalk d₀).length)) d₀))
    (hφ_hit_in : ∀ t : Fin r,
      (φ ^ (starArcLen (by omega) idx t + 1)) (Sum.inr (Sum.inl t)) =
        Sum.inr (Sum.inr (finSucc (by omega) t)))
    (hφ_close : ∀ t : Fin r,
      (φ ^ (starArcLen (by omega) idx t + 2)) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inl t))
    (q : ℕ) (hlast_le_q : (idx ⟨r - 1, by omega⟩).1 ≤ q) :
    ∃ d_out : G.Dart,
      (RG.faceWalk d_out).Nodup ∧ 3 ≤ (RG.faceWalk d_out).length ∧
      v₀ ∈ RG.faceWalk d_out ∧
      ∀ k : Fin (RH.faceWalk d₀).length, (q ≤ k.1 ∨ k.1 = 0) →
        ((RH.faceWalk d₀)[k.1]'k.2).1 ∈ RG.faceWalk d_out := by
  have hr_pos : 0 < r := by omega
  let L := RH.faceWalk d₀
  let m := L.length
  have hm3 : 3 ≤ m := hlen
  let arcLen := starArcLen hr_pos idx
  let tLast : Fin r := ⟨r - 1, by omega⟩
  let d_out : G.Dart := eDart.symm (Sum.inr (Sum.inl tLast))
  have hfin_out : RG.HasFiniteFace d_out := RG.hasFiniteFace_of_finite d_out
  have hpow_out : ∀ k : ℕ,
      (RG.facePerm ^ k) d_out = eDart.symm ((φ ^ k) (Sum.inr (Sum.inl tLast))) :=
    fun k ↦ by
      have hp : φ ^ k = eDart.permCongr (RG.facePerm ^ k) := by
        rw [hφ_def]; exact (map_pow (Equiv.permCongrHom eDart) RG.facePerm k).symm
      rw [hp, Equiv.permCongr_apply, eDart.symm_apply_apply]
  have hlen_out : RG.faceLen d_out = arcLen tLast + 2 := by
    have hfix : (RG.facePerm ^ (arcLen tLast + 2)) d_out = d_out := by
      rw [hpow_out, hφ_close tLast]
    have hle : RG.faceLen d_out ≤ arcLen tLast + 2 := by
      by_contra hgt
      exact RG.pow_ne_self_of_lt_faceLen hfin_out (by omega) (by omega) hfix
    by_contra hne
    have hlt : RG.faceLen d_out < arcLen tLast + 2 := by omega
    have hpos := RG.faceLen_pos hfin_out
    have hfx := RG.pow_faceLen_facePerm hfin_out
    rw [hpow_out] at hfx
    have hφ_eq : (φ ^ RG.faceLen d_out) (Sum.inr (Sum.inl tLast)) = Sum.inr (Sum.inl tLast) :=
      eDart.symm.injective hfx
    by_cases heq1 : RG.faceLen d_out = arcLen tLast + 1
    · rw [heq1, hφ_hit_in tLast] at hφ_eq
      exact Sum.inr_ne_inl (Sum.inr.inj hφ_eq)
    · have hs_lt : RG.faceLen d_out - 1 < arcLen tLast := by omega
      have htr := hφ_trace tLast (RG.faceLen d_out - 1) hs_lt
      rw [Nat.sub_add_cancel (by omega)] at htr
      rw [htr] at hφ_eq
      exact Sum.inl_ne_inr hφ_eq
  have hget_out_0 : (RG.faceWalk d_out)[0]'(by rw [RG.length_faceWalk, hlen_out]; omega) = v₀ := by
    rw [RG.getElem_faceWalk, pow_zero, Equiv.Perm.one_apply]
    exact heDart_out tLast
  have hget_out_mid : ∀ (s : ℕ) (hs : s < arcLen tLast),
      (RG.faceWalk d_out)[s + 1]'(by rw [RG.length_faceWalk, hlen_out]; omega) =
        (L[((idx tLast).1 + s) % m]'(Nat.mod_lt _ (by omega))).1 := by
    intro s hs
    rw [RG.getElem_faceWalk, hpow_out, hφ_trace tLast s hs, heDart_inl]
    exact congrArg Subtype.val (RH.getElem_faceWalk d₀ (Nat.mod_lt _ (by omega))).symm
  have hsucc0 : finSucc hr_pos tLast = ⟨0, hr_pos⟩ :=
    Fin.ext (by dsimp [finSucc, tLast]; rw [Nat.sub_add_cancel hr_pos, Nat.mod_self])
  have hget_out_last :
      (RG.faceWalk d_out)[arcLen tLast + 1]'(by rw [RG.length_faceWalk, hlen_out]; omega) =
        (L[(idx ⟨0, hr_pos⟩).1]'(idx ⟨0, hr_pos⟩).2).1 := by
    rw [RG.getElem_faceWalk, hpow_out, hφ_hit_in tLast, hsucc0]
    exact heDart_in ⟨0, hr_pos⟩
  have hidx0_lt_last : (idx ⟨0, hr_pos⟩).1 < (idx tLast).1 :=
    idx.strictMono (show (0 : ℕ) < r - 1 by omega)
  have hlast_lt : (idx tLast).1 < m := (idx tLast).2
  have h0_lt : (idx ⟨0, hr_pos⟩).1 < m := (idx ⟨0, hr_pos⟩).2
  have hlast_q : (idx tLast).1 ≤ q := hlast_le_q
  have harc_last : arcLen tLast = (idx ⟨0, hr_pos⟩).1 + m - (idx tLast).1 := by
    dsimp only [arcLen, starArcLen]; rw [hsucc0]; exact Nat.mod_eq_of_lt (by omega)
  have hget_out_pos : ∀ (s : ℕ) (hs : s ≤ arcLen tLast),
      (RG.faceWalk d_out)[s + 1]'(by rw [RG.length_faceWalk, hlen_out]; omega) =
        (L[((idx tLast).1 + s) % m]'(Nat.mod_lt _ (by omega))).1 := by
    intro s hs
    by_cases hlt : s < arcLen tLast
    · exact hget_out_mid s hlt
    · have hs_eq : s = arcLen tLast := by omega
      subst hs_eq
      rw [hget_out_last]; congr 2
      rw [harc_last, show (idx tLast).1 + ((idx ⟨0, hr_pos⟩).1 + m - (idx tLast).1) =
        (idx ⟨0, hr_pos⟩).1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0_lt]
  have hnd_out : (RG.faceWalk d_out).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    dsimp only at heq ⊢
    rw [RG.length_faceWalk, hlen_out] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ s =>
        rw [hget_out_0, hget_out_pos s (by omega)] at heq
        exact ((L[((idx tLast).1 + s) % m]'(Nat.mod_lt _ (by omega))).2 heq.symm).elim
    | succ s₁ =>
      cases j with
      | zero =>
        rw [hget_out_pos s₁ (by omega), hget_out_0] at heq
        exact ((L[((idx tLast).1 + s₁) % m]'(Nat.mod_lt _ (by omega))).2 heq).elim
      | succ s₂ =>
        rw [hget_out_pos s₁ (by omega), hget_out_pos s₂ (by omega)] at heq
        have hmod_eq := hnd.getElem_inj_iff.mp (Subtype.ext heq)
        have hmod_sub : ∀ a, m ≤ a → a < 2 * m → a % m = a - m := fun a h1 h2 ↦ by
          have := congrArg (· % m) (show a = (a - m) + m by omega)
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs_eq : s₁ = s₂ := by
          by_cases h1 : (idx tLast).1 + s₁ < m <;> by_cases h2 : (idx tLast).1 + s₂ < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
          · rw [Nat.mod_eq_of_lt h1, hmod_sub _ (by omega) (by omega)] at hmod_eq; omega
          · rw [hmod_sub _ (by omega) (by omega), Nat.mod_eq_of_lt h2] at hmod_eq; omega
          · rw [hmod_sub _ (by omega) (by omega), hmod_sub _ (by omega) (by omega)] at hmod_eq
            omega
        omega
  refine ⟨d_out, hnd_out,
    by rw [RG.length_faceWalk, hlen_out]; omega,
    hget_out_0 ▸ List.getElem_mem _, fun k hk ↦ ?_⟩
  have hk_lt : k.1 < m := k.2
  rcases hk with hqk | hk0
  · let s := k.1 - (idx tLast).1
    have hs_le : s ≤ arcLen tLast := by omega
    have hmod : ((idx tLast).1 + s) % m = k.1 := by
      rw [Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt hk_lt]
    have hget := hget_out_pos s hs_le
    simp only [hmod] at hget
    exact hget ▸ List.getElem_mem _
  · let s := m - (idx tLast).1
    have hs_le : s ≤ arcLen tLast := by omega
    have hmod : ((idx tLast).1 + s) % m = k.1 := by
      rw [Nat.add_sub_cancel' hlast_lt.le, Nat.mod_self, hk0]
    have hget := hget_out_pos s hs_le
    simp only [hmod] at hget
    exact hget ▸ List.getElem_mem _

/-- **Star Insertion Into a Simple Face**: if `RH` is a finite genus-0 planar map on
`G.induce {v₀}ᶜ` and `RH.faceWalk d₀` is a simple facial cycle containing all neighbors of `v₀`
(at least `2`), and all neighbor indices on `RH.faceWalk d₀` are `≤ q`, then `G` admits a genus-0
planar map `RG` with a simple facial cycle `RG.faceWalk d_out` containing `v₀` and every vertex
`(RH.faceWalk d₀)[k]` with `q ≤ k ∨ k = 0`. -/
theorem exists_isPlanarMap_insertVertex_in_simpleFace [Finite V] {G : SimpleGraph V}
    (v₀ : V) {RH : (G.induce ({v₀}ᶜ : Set V)).RotationScheme} (hPH : RH.IsPlanarMap)
    (d₀ : (G.induce ({v₀}ᶜ : Set V)).Dart)
    (hnd : (RH.faceWalk d₀).Nodup) (hlen : 3 ≤ (RH.faceWalk d₀).length)
    (hdeg : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v₀ u₁ ∧ G.Adj v₀ u₂)
    (hcov : ∀ w : ({v₀}ᶜ : Set V), G.Adj v₀ w.1 → w ∈ RH.faceWalk d₀)
    (q : ℕ) (hq : ∀ k : Fin (RH.faceWalk d₀).length,
      G.Adj v₀ ((RH.faceWalk d₀)[k.1]'k.2).1 → k.1 ≤ q) :
    ∃ (RG : G.RotationScheme) (d_out : G.Dart),
      RG.IsPlanarMap ∧ (RG.faceWalk d_out).Nodup ∧ 3 ≤ (RG.faceWalk d_out).length ∧
      v₀ ∈ RG.faceWalk d_out ∧
      ∀ k : Fin (RH.faceWalk d₀).length, (q ≤ k.1 ∨ k.1 = 0) →
        ((RH.faceWalk d₀)[k.1]'k.2).1 ∈ RG.faceWalk d_out := by
  classical
  let H := G.induce ({v₀}ᶜ : Set V)
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let L := RH.faceWalk d₀
  let m := L.length
  have hm3 : 3 ≤ m := hlen
  have hfin0 : RH.HasFiniteFace d₀ := RH.hasFiniteFace_of_finite d₀
  have hfaceLen : RH.faceLen d₀ = m := (RH.length_faceWalk d₀).symm
  let f : ℕ → H.Dart := fun k ↦ (RH.facePerm ^ k) d₀
  have hf_succ : ∀ k : ℕ, f (k + 1) = RH.facePerm (f k) := fun k ↦ by
    dsimp only [f]; rw [pow_succ', Equiv.Perm.mul_apply]
  have hf_mod : ∀ k : ℕ, f (k % m) = f k := fun k ↦ by
    dsimp only [f]; rw [← hfaceLen]; exact RH.pow_facePerm_mod_faceLen hfin0 k
  have hf_fst : ∀ k : Fin m, (f k.1).fst = L[k.1]'k.2 := fun k ↦
    (RH.getElem_faceWalk d₀ k.2).symm
  have hf_inj : ∀ {k₁ k₂ : Fin m}, f k₁.1 = f k₂.1 → k₁ = k₂ := fun {k₁ k₂} h ↦
    Fin.ext (RH.pow_facePerm_inj_of_lt_faceLen hfin0
      (by rw [hfaceLen]; exact k₁.2) (by rw [hfaceLen]; exact k₂.2) h)
  -- Enumerate neighbor indices of `v₀` on `L` in strictly increasing order `idx : Fin r ↪o Fin m`
  let Aidx : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ G.Adj v₀ (L[k.1]'k.2).1
  let r := Aidx.card
  have hr2 : 2 ≤ r := by
    obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ := hdeg
    have hm₁ := hcov ⟨u₁, hu₁.ne'⟩ hu₁
    have hm₂ := hcov ⟨u₂, hu₂.ne'⟩ hu₂
    obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem hm₁
    obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem hm₂
    let f₁ : Fin m := ⟨k₁, hk₁⟩
    let f₂ : Fin m := ⟨k₂, hk₂⟩
    have hf₁ : f₁ ∈ Aidx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f₁]; rw [heq₁]; exact hu₁⟩
    have hf₂ : f₂ ∈ Aidx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f₂]; rw [heq₂]; exact hu₂⟩
    have hfne : f₁ ≠ f₂ := fun h ↦ by
      have hk : k₁ = k₂ := congrArg Fin.val h
      have hsub : (⟨u₁, hu₁.ne'⟩ : ({v₀}ᶜ : Set V)) = ⟨u₂, hu₂.ne'⟩ := by
        rw [← heq₁, ← heq₂]; congr 1
      exact hne (congrArg Subtype.val hsub)
    have hsub : ({f₁, f₂} : Finset (Fin m)) ⊆ Aidx := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcp : ({f₁, f₂} : Finset (Fin m)).card = 2 := Finset.card_pair hfne
    exact hcp ▸ Finset.card_le_card hsub
  have hr_pos : 0 < r := by omega
  let idx : Fin r ↪o Fin m := Aidx.orderEmbOfFin rfl
  have hidx_mem : ∀ t : Fin r, idx t ∈ Aidx := fun t ↦ Aidx.orderEmbOfFin_mem rfl t
  have hidx_adj : ∀ t : Fin r, G.Adj v₀ (L[(idx t).1]'(idx t).2).1 := fun t ↦
    (Finset.mem_filter.mp (hidx_mem t)).2
  have hidx_range : ∀ k : Fin m, k ∈ Aidx ↔ ∃ t : Fin r, idx t = k := fun k ↦ by
    have hrng : Set.range idx = (Aidx : Set (Fin m)) := Finset.range_orderEmbOfFin Aidx rfl
    exact ⟨fun hk ↦ hrng.symm.subset hk, fun ⟨t, ht⟩ ↦ ht ▸ hidx_mem t⟩
  -- Key darts on `L` at each neighbor `a t := L[idx t]`
  let a : Fin r → ({v₀}ᶜ : Set V) := fun t ↦ L[(idx t).1]'(idx t).2
  have ha_inj : Function.Injective a := fun t₁ t₂ h ↦
    idx.injective (Fin.ext (hnd.getElem_inj_iff.mp h))
  let eFwd : Fin r → H.Dart := fun t ↦ f (idx t).1
  let eIn : Fin r → H.Dart := fun t ↦ f (((idx t).1 + m - 1) % m)
  let bDart : Fin r → H.Dart := fun t ↦ (eIn t).symm
  have heIn_fp : ∀ t : Fin r, RH.facePerm (eIn t) = eFwd t := fun t ↦ by
    dsimp only [eIn, eFwd]
    rw [← hf_succ, ← hf_mod (((idx t).1 + m - 1) % m + 1)]
    have h1 : (((idx t).1 + m - 1) % m + 1) % m = (idx t).1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show (idx t).1 + m - 1 + 1 = (idx t).1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (idx t).2]
    rw [h1]
  have hrot_b : ∀ t : Fin r, RH.rot (bDart t) = eFwd t := fun t ↦ heIn_fp t
  have hb_fst : ∀ t : Fin r, (bDart t).fst = a t := fun t ↦ by
    rw [← RH.fst_rot (bDart t), hrot_b t]; exact hf_fst (idx t)
  have heFwd_fst : ∀ t : Fin r, (eFwd t).fst = a t := fun t ↦ hf_fst (idx t)
  have hb_inj : Function.Injective bDart := fun t₁ t₂ h ↦
    ha_inj ((hb_fst t₁).symm.trans ((congrArg (fun x : H.Dart ↦ x.fst) h).trans (hb_fst t₂)))
  have heIn_inj : Function.Injective eIn := fun t₁ t₂ h ↦ hb_inj (congrArg Dart.symm h)
  have heFwd_inj : Function.Injective eFwd := fun t₁ t₂ h ↦
    hb_inj (RH.rot.injective ((hrot_b t₁).trans (h.trans (hrot_b t₂).symm)))
  -- Explicit dart decomposition `eDart : G.Dart ≃ H.Dart ⊕ Fin r ⊕ Fin r`
  let liftD : H.Dart → G.Dart := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
  let outD : Fin r → G.Dart := fun t ↦ ⟨(v₀, (a t).1), hidx_adj t⟩
  let inD : Fin r → G.Dart := fun t ↦ (outD t).symm
  have hnb_unique : ∀ w : ({v₀}ᶜ : Set V), G.Adj v₀ w.1 → ∃! t : Fin r, a t = w := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem (hcov w hw)
    have hkA : (⟨k, hk⟩ : Fin m) ∈ Aidx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hkw]; exact hw⟩
    obtain ⟨t, ht⟩ := (hidx_range ⟨k, hk⟩).mp hkA
    have hat : a t = w := by dsimp only [a]; rw [ht]; exact hkw
    exact ⟨t, hat, fun t' ht' ↦ ha_inj (ht'.trans hat.symm)⟩
  have hrot_ex : ∃ (eDart : G.Dart ≃ H.Dart ⊕ Fin r ⊕ Fin r) (RG : G.RotationScheme)
      (φ : Equiv.Perm (H.Dart ⊕ Fin r ⊕ Fin r)),
      φ = eDart.permCongr RG.facePerm ∧
      (∀ dH, (eDart.symm (Sum.inl dH)).fst = dH.fst.1) ∧
      (∀ t, (eDart.symm (Sum.inr (Sum.inl t))).fst = v₀) ∧
      (∀ t, (eDart.symm (Sum.inr (Sum.inr t))).fst = (a t).1) ∧
      (∀ t, φ (Sum.inl (eIn t)) = Sum.inr (Sum.inr t)) ∧
      (∀ dH, (∀ t, dH ≠ eIn t) → φ (Sum.inl dH) = Sum.inl (RH.facePerm dH)) ∧
      (∀ t, φ (Sum.inr (Sum.inl t)) = Sum.inl (eFwd t)) ∧
      (∀ t, φ (Sum.inr (Sum.inr t)) = Sum.inr (Sum.inl (finPred hr_pos t))) := by
    let eDart : G.Dart ≃ H.Dart ⊕ Fin r ⊕ Fin r :=
      { toFun := fun d ↦
          if h1 : d.fst = v₀ then
            Sum.inr (Sum.inl (hnb_unique ⟨d.snd, fun h ↦ d.adj.ne (h1.trans h.symm)⟩
              (h1 ▸ d.adj)).choose)
          else if h2 : d.snd = v₀ then
            Sum.inr (Sum.inr (hnb_unique ⟨d.fst, h1⟩ (h2 ▸ d.adj.symm)).choose)
          else Sum.inl ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩
        invFun := fun s ↦ match s with
          | Sum.inl dH => liftD dH
          | Sum.inr (Sum.inl t) => outD t
          | Sum.inr (Sum.inr t) => inD t
        left_inv := fun d ↦ by
          by_cases h1 : d.fst = v₀
          · simp only [dite_eq_left_of_eq_true (eq_true h1)]
            have hspec := (hnb_unique ⟨d.snd, fun h ↦ d.adj.ne (h1.trans h.symm)⟩
              (h1 ▸ d.adj)).choose_spec.1
            exact Dart.ext _ _ (Prod.ext h1.symm (congrArg Subtype.val hspec))
          · simp only [dite_eq_right_of_eq_false (eq_false h1)]
            by_cases h2 : d.snd = v₀
            · simp only [dite_eq_left_of_eq_true (eq_true h2)]
              have hspec := (hnb_unique ⟨d.fst, h1⟩ (h2 ▸ d.adj.symm)).choose_spec.1
              exact Dart.ext _ _ (Prod.ext (congrArg Subtype.val hspec) h2.symm)
            · simp only [dite_eq_right_of_eq_false (eq_false h2)]
              exact Dart.ext _ _ rfl
        right_inv := fun s ↦ by
          rcases s with dH | t | t
          · dsimp only [liftD]
            have h1 : dH.fst.1 ≠ v₀ := dH.fst.2
            have h2 : dH.snd.1 ≠ v₀ := dH.snd.2
            simp only [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2)]
          · dsimp only
            rw [dite_eq_left (show (outD t).fst = v₀ from rfl)]
            congr 2; exact ((hnb_unique (a t) (hidx_adj t)).choose_spec.2 t rfl).symm
          · dsimp only
            rw [dite_eq_right (show (inD t).fst ≠ v₀ from (a t).2),
              dite_eq_left (show (inD t).snd = v₀ from rfl)]
            congr 2; exact ((hnb_unique (a t) (hidx_adj t)).choose_spec.2 t rfl).symm }
    let σ : Equiv.Perm (H.Dart ⊕ Fin r ⊕ Fin r) :=
      { toFun := fun s ↦ match s with
          | Sum.inl dH =>
            if h : ∃ t : Fin r, dH = bDart t then Sum.inr (Sum.inr h.choose)
            else Sum.inl (RH.rot dH)
          | Sum.inr (Sum.inl t) => Sum.inr (Sum.inl (finPred hr_pos t))
          | Sum.inr (Sum.inr t) => Sum.inl (eFwd t)
        invFun := fun s ↦ match s with
          | Sum.inl dH =>
            if h : ∃ t : Fin r, dH = eFwd t then Sum.inr (Sum.inr h.choose)
            else Sum.inl (RH.rot⁻¹ dH)
          | Sum.inr (Sum.inl t) => Sum.inr (Sum.inl (finSucc hr_pos t))
          | Sum.inr (Sum.inr t) => Sum.inl (bDart t)
        left_inv := fun s ↦ by
          rcases s with dH | t | t
          · by_cases h : ∃ t : Fin r, dH = bDart t
            · simp only [dite_eq_left_of_eq_true (eq_true h)]
              exact congrArg Sum.inl h.choose_spec.symm
            · simp only [dite_eq_right_of_eq_false (eq_false h)]
              have hne : ¬ ∃ t : Fin r, RH.rot dH = eFwd t := fun ⟨t, ht⟩ ↦
                h ⟨t, RH.rot.injective (ht.trans (hrot_b t).symm)⟩
              simp only [dite_eq_right_of_eq_false (eq_false hne)]; simp
          · simp only [finSucc_finPred]
          · have hex : ∃ t' : Fin r, eFwd t = eFwd t' := ⟨t, rfl⟩
            simp only [dite_eq_left_of_eq_true (eq_true hex)]
            congr 2; exact (heFwd_inj hex.choose_spec).symm
        right_inv := fun s ↦ by
          rcases s with dH | t | t
          · by_cases h : ∃ t : Fin r, dH = eFwd t
            · simp only [dite_eq_left_of_eq_true (eq_true h)]
              exact congrArg Sum.inl h.choose_spec.symm
            · simp only [dite_eq_right_of_eq_false (eq_false h)]
              have hne : ¬ ∃ t : Fin r, RH.rot⁻¹ dH = bDart t := fun ⟨t, ht⟩ ↦
                h ⟨t, by
                  have := congrArg RH.rot ht
                  rw [Equiv.Perm.inv_def, RH.rot.apply_symm_apply, hrot_b] at this; exact this⟩
              simp only [dite_eq_right_of_eq_false (eq_false hne)]; simp
          · simp only [finPred_finSucc]
          · have hex : ∃ t' : Fin r, bDart t = bDart t' := ⟨t, rfl⟩
            simp only [dite_eq_left_of_eq_true (eq_true hex)]
            congr 2; exact (hb_inj hex.choose_spec).symm }
    have hσ_b : ∀ t : Fin r, σ (Sum.inl (bDart t)) = Sum.inr (Sum.inr t) := fun t ↦ by
      have hex : ∃ t' : Fin r, bDart t = bDart t' := ⟨t, rfl⟩
      change (if h : ∃ t', bDart t = bDart t' then Sum.inr (Sum.inr h.choose) else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      congr 2; exact (hb_inj hex.choose_spec).symm
    have hσ_not_b : ∀ dH : H.Dart, (∀ t, dH ≠ bDart t) → σ (Sum.inl dH) = Sum.inl (RH.rot dH) :=
      fun dH hne ↦ by
        have hn : ¬ ∃ t, dH = bDart t := fun ⟨t, ht⟩ ↦ hne t ht
        change (if h : ∃ t, dH = bDart t then _ else Sum.inl (RH.rot dH)) = _
        rw [dite_eq_right_of_eq_false (eq_false hn)]
    have hσ_sc_step : ∀ dH : H.Dart, σ.SameCycle (Sum.inl dH) (Sum.inl (RH.rot dH)) := fun dH ↦ by
      by_cases h : ∃ t, dH = bDart t
      · obtain ⟨t, rfl⟩ := h
        refine ⟨2, ?_⟩
        change (σ * σ) (Sum.inl (bDart t)) = Sum.inl (RH.rot (bDart t))
        rw [Equiv.Perm.mul_apply, hσ_b t]
        exact congrArg Sum.inl (hrot_b t).symm
      · exact ⟨1, by rw [zpow_one, hσ_not_b dH (fun t ht ↦ h ⟨t, ht⟩)]⟩
    have hσ_sc_inl : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst →
        σ.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
      intro d₁ d₂ hfst
      obtain ⟨k, hk⟩ := RH.sameCycle_of_fst_eq hfst
      have hpow : ∀ z : ℤ, σ.SameCycle (Sum.inl d₁) (Sum.inl ((RH.rot ^ z) d₁)) := by
        intro z
        induction z using Int.induction_on with
        | zero => exact .rfl
        | succ n ih =>
          rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]; exact ih.trans (hσ_sc_step _)
        | pred n ih =>
          have hstep := hσ_sc_step ((RH.rot ^ (-(n : ℤ) - 1)) d₁)
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
            show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega] at hstep
          exact ih.trans hstep.symm
      exact hk ▸ hpow k
    let RG : G.RotationScheme :=
      { rot := eDart.symm.permCongr σ
        fst_rot := fun d ↦ by
          change (eDart.symm (σ (eDart d))).fst = d.fst
          have hd : d = eDart.symm (eDart d) := (eDart.symm_apply_apply d).symm
          conv_rhs => rw [hd]
          rcases h : eDart d with dH | t | t
          · by_cases hb : ∃ t', dH = bDart t'
            · obtain ⟨t', rfl⟩ := hb
              rw [hσ_b t']; exact (congrArg Subtype.val (hb_fst t')).symm
            · rw [hσ_not_b dH (fun t' ht' ↦ hb ⟨t', ht'⟩)]
              exact congrArg Subtype.val (RH.fst_rot dH)
          · rfl
          · exact congrArg Subtype.val (heFwd_fst t)
        sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
          suffices hsc : σ.SameCycle (eDart d₁) (eDart d₂) by
            obtain ⟨k, hk⟩ := hsc
            refine ⟨k, ?_⟩
            have hpow : (eDart.symm.permCongr σ) ^ k = eDart.symm.permCongr (σ ^ k) :=
              (map_zpow (Equiv.permCongrHom eDart.symm) σ k).symm
            rw [hpow]; simp [Equiv.permCongr_apply, hk]
          have hfst' : (eDart.symm (eDart d₁)).fst = (eDart.symm (eDart d₂)).fst := by
            simpa using hfst
          rcases h1 : eDart d₁ with dH₁ | t₁ | t₁ <;> rcases h2 : eDart d₂ with dH₂ | t₂ | t₂ <;>
            rw [h1, h2] at hfst'
          · exact hσ_sc_inl dH₁ dH₂ (Subtype.ext hfst')
          · exact (dH₁.fst.2 hfst').elim
          · have heq_f : dH₁.fst = (bDart t₂).fst :=
              Subtype.ext (hfst'.trans (congrArg Subtype.val (hb_fst t₂)).symm)
            exact (hσ_sc_inl dH₁ (bDart t₂) heq_f).trans ⟨1, by rw [zpow_one, hσ_b t₂]⟩
          · exact (dH₂.fst.2 hfst'.symm).elim
          · have hshift : ∀ k : ℕ, (σ⁻¹ ^ k) (Sum.inr (Sum.inl t₁)) =
                Sum.inr (Sum.inl ⟨(t₁.1 + k) % r, Nat.mod_lt _ hr_pos⟩) := by
              intro k
              induction k with
              | zero => simp [Nat.mod_eq_of_lt t₁.2]
              | succ k ih =>
                rw [pow_succ', Equiv.Perm.mul_apply, ih]
                change Sum.inr (Sum.inl (finSucc hr_pos _)) = _
                congr 2; apply Fin.ext; dsimp only [finSucc]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            let k := (t₂.1 + r - t₁.1) % r
            refine ⟨-(k : ℤ), ?_⟩
            rw [zpow_neg, zpow_natCast, ← inv_pow, hshift k]
            congr 2; apply Fin.ext; dsimp only [k]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show t₁.1 + (t₂.1 + r - t₁.1) = t₂.1 + r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t₂.2]
          · exact ((a t₂).2 hfst'.symm).elim
          · have heq_f : (bDart t₁).fst = dH₂.fst :=
              Subtype.ext ((congrArg Subtype.val (hb_fst t₁)).trans hfst')
            exact (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hσ_b t₁]⟩).trans
              (hσ_sc_inl (bDart t₁) dH₂ heq_f)
          · exact ((a t₁).2 hfst').elim
          · have ht_eq : t₁ = t₂ := ha_inj (Subtype.ext hfst')
            subst ht_eq; exact .rfl }
    refine ⟨eDart, RG, eDart.permCongr RG.facePerm, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun t ↦ ?_, fun dH hne ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · change eDart (RG.rot (liftD (eIn t)).symm) = _
      have hs : (liftD (eIn t)).symm = liftD (bDart t) := rfl
      rw [hs]; change eDart (eDart.symm (σ (eDart (eDart.symm (Sum.inl (bDart t)))))) = _
      rw [eDart.apply_symm_apply, eDart.apply_symm_apply, hσ_b t]
    · change eDart (RG.rot (liftD dH).symm) = _
      have hs : (liftD dH).symm = liftD dH.symm := rfl
      rw [hs]; change eDart (eDart.symm (σ (eDart (eDart.symm (Sum.inl dH.symm))))) = _
      rw [eDart.apply_symm_apply, eDart.apply_symm_apply]
      rw [hσ_not_b dH.symm (fun t ht ↦ hne t (by rw [← Dart.symm_symm dH, ht]; rfl))]; rfl
    · change eDart (RG.rot (outD t).symm) = _
      have hs : (outD t).symm = eDart.symm (Sum.inr (Sum.inr t)) := rfl
      rw [hs]; change eDart (eDart.symm (σ (eDart (eDart.symm (Sum.inr (Sum.inr t)))))) = _
      rw [eDart.apply_symm_apply, eDart.apply_symm_apply]; rfl
    · change eDart (RG.rot (inD t).symm) = _
      have hs : (inD t).symm = eDart.symm (Sum.inr (Sum.inl t)) := by
        dsimp only [inD]; rw [Dart.symm_symm]; rfl
      rw [hs]; change eDart (eDart.symm (σ (eDart (eDart.symm (Sum.inr (Sum.inl t)))))) = _
      rw [eDart.apply_symm_apply, eDart.apply_symm_apply]; rfl
  obtain ⟨eDart, RG, φ, hφ_def, heDart_inl, heDart_out, heDart_in,
    hφ_inl_eIn, hφ_inl_other, hφ_out, hφ_in⟩ := hrot_ex
  -- Exact arc lengths `arcLen t` and explicit orbit trace for every `t : Fin r`
  let arcLen : Fin r → ℕ := starArcLen hr_pos idx
  have harc_pos : ∀ t : Fin r, 0 < arcLen t := fun t ↦ by
    dsimp only [arcLen, starArcLen]
    have hne : idx (finSucc hr_pos t) ≠ idx t := fun h ↦ by
      have hts := idx.injective h
      have h1 : (t.1 + 1) % r = t.1 := congrArg Fin.val hts
      by_cases hlt : t.1 + 1 < r
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [show t.1 + 1 = r by omega, Nat.mod_self] at h1; omega
    have hne_val : (idx (finSucc hr_pos t)).1 ≠ (idx t).1 := fun h ↦ hne (Fin.ext h)
    by_cases hlt : (idx t).1 < (idx (finSucc hr_pos t)).1
    · rw [show (idx (finSucc hr_pos t)).1 + m - (idx t).1 =
        ((idx (finSucc hr_pos t)).1 - (idx t).1) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have harc_lt : ∀ t : Fin r, arcLen t < m := fun t ↦ Nat.mod_lt _ (by omega)
  -- For `1 ≤ s < arcLen t`, `((idx t).1 + s) % m` is NOT in `Aidx`
  have hno_Aidx_interior : ∀ (t : Fin r) (s : ℕ), 1 ≤ s → s < arcLen t →
      ∀ t' : Fin r, (idx t').1 ≠ ((idx t).1 + s) % m := by
    intro t s hs1 hslt t' heq
    by_cases hlast : t.1 + 1 < r
    · have hsucc_val : (finSucc hr_pos t).1 = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have hlt_idx : idx t < idx (finSucc hr_pos t) := idx.strictMono (by
        change t.1 < (finSucc hr_pos t).1; omega)
      have harc_eq : arcLen t = (idx (finSucc hr_pos t)).1 - (idx t).1 := by
        dsimp only [arcLen, starArcLen]
        rw [show (idx (finSucc hr_pos t)).1 + m - (idx t).1 =
          ((idx (finSucc hr_pos t)).1 - (idx t).1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod : ((idx t).1 + s) % m = (idx t).1 + s := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at heq
      have h1 : idx t < idx t' := by change (idx t).1 < (idx t').1; omega
      have h2 : idx t' < idx (finSucc hr_pos t) := by
        change (idx t').1 < (idx (finSucc hr_pos t)).1; omega
      have ht1 : t < t' := idx.lt_iff_lt.mp h1
      have ht2 : t' < finSucc hr_pos t := idx.lt_iff_lt.mp h2
      have : t.1 < t'.1 ∧ t'.1 < t.1 + 1 := ⟨ht1, hsucc_val ▸ ht2⟩
      omega
    · have ht_last : t.1 + 1 = r := by omega
      have hsucc0 : finSucc hr_pos t = ⟨0, hr_pos⟩ :=
        Fin.ext (by dsimp [finSucc]; rw [ht_last, Nat.mod_self])
      have hlt_idx : idx (finSucc hr_pos t) < idx t := idx.strictMono (by
        rw [hsucc0]; change 0 < t.1; omega)
      have harc_eq : arcLen t = (idx (finSucc hr_pos t)).1 + m - (idx t).1 := by
        dsimp only [arcLen, starArcLen]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hwrap : (idx t).1 + s < m
      · rw [Nat.mod_eq_of_lt hwrap] at heq
        have h1 : idx t < idx t' := by change (idx t).1 < (idx t').1; omega
        have ht1 : t < t' := idx.lt_iff_lt.mp h1
        have : t.1 < t'.1 ∧ t'.1 < r := ⟨ht1, t'.2⟩
        omega
      · have hmod : ((idx t).1 + s) % m = (idx t).1 + s - m := by
          have := congrArg (· % m) (show (idx t).1 + s = ((idx t).1 + s - m) + m by omega)
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at heq
        have h2 : idx t' < idx ⟨0, hr_pos⟩ := by
          rw [hsucc0] at harc_eq; change (idx t').1 < (idx ⟨0, hr_pos⟩).1; omega
        have ht2 : t' < ⟨0, hr_pos⟩ := idx.lt_iff_lt.mp h2
        exact Nat.not_lt_zero t'.1 ht2
  -- Trace `(φ ^ s) (Sum.inr (Sum.inl t))` for `0 ≤ s ≤ arcLen t + 2`!
  have hφ_trace : ∀ (t : Fin r) (s : ℕ), s < arcLen t →
      (φ ^ (s + 1)) (Sum.inr (Sum.inl t)) = Sum.inl (f (((idx t).1 + s) % m)) := by
    intro t s
    induction s with
    | zero =>
      intro _
      rw [zero_add, pow_one, hφ_out t, add_zero, Nat.mod_eq_of_lt (idx t).2]
    | succ s ih =>
      intro hs
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_eIn : ∀ t' : Fin r, f (((idx t).1 + s) % m) ≠ eIn t' := fun t' heq ↦ by
        have hfp_eq := congrArg RH.facePerm heq
        rw [heIn_fp t', ← hf_succ, ← hf_mod (((idx t).1 + s) % m + 1)] at hfp_eq
        have hmod1 : (((idx t).1 + s) % m + 1) % m = ((idx t).1 + (s + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hmod1] at hfp_eq
        have hidx_eq := hf_inj (k₁ := ⟨((idx t).1 + (s + 1)) % m, Nat.mod_lt _ (by omega)⟩)
          (k₂ := idx t') hfp_eq
        exact hno_Aidx_interior t (s + 1) (by omega) hs t' (congrArg Fin.val hidx_eq).symm
      rw [hφ_inl_other _ hne_eIn, ← hf_succ, ← hf_mod (((idx t).1 + s) % m + 1)]
      congr 2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hφ_hit_in : ∀ t : Fin r,
      (φ ^ (arcLen t + 1)) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inr (finSucc hr_pos t)) := by
    intro t
    have h1 : arcLen t + 1 = (arcLen t - 1 + 1) + 1 := by have := harc_pos t; omega
    rw [h1, pow_succ', Equiv.Perm.mul_apply,
      hφ_trace t (arcLen t - 1) (by have := harc_pos t; omega)]
    have heq_eIn : f (((idx t).1 + (arcLen t - 1)) % m) = eIn (finSucc hr_pos t) := by
      dsimp only [eIn]
      congr 1
      have hsucc_pos : 0 < arcLen t := harc_pos t
      have ha_add : ((idx t).1 + arcLen t) % m = (idx (finSucc hr_pos t)).1 := by
        dsimp only [arcLen, starArcLen]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (idx t).1 + ((idx (finSucc hr_pos t)).1 + m - (idx t).1) =
            (idx (finSucc hr_pos t)).1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (idx (finSucc hr_pos t)).2]
      have hstep : (((idx t).1 + (arcLen t - 1)) % m + 1) % m = (idx (finSucc hr_pos t)).1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc,
          Nat.sub_add_cancel hsucc_pos, ha_add]
      have hstep2 : ((((idx (finSucc hr_pos t)).1 + m - 1) % m) + 1) % m =
          (idx (finSucc hr_pos t)).1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (idx (finSucc hr_pos t)).1 + m - 1 + 1 = (idx (finSucc hr_pos t)).1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (idx (finSucc hr_pos t)).2]
      have hlt1 : ((idx t).1 + (arcLen t - 1)) % m < m := Nat.mod_lt _ (by omega)
      have hlt2 : ((idx (finSucc hr_pos t)).1 + m - 1) % m < m := Nat.mod_lt _ (by omega)
      have heq_m := hstep.trans hstep2.symm
      generalize ha1 : ((idx t).1 + (arcLen t - 1)) % m = a1 at hlt1 heq_m ⊢
      generalize ha2 : ((idx (finSucc hr_pos t)).1 + m - 1) % m = a2 at hlt2 heq_m ⊢
      by_cases h1 : a1 + 1 = m <;> by_cases h2 : a2 + 1 = m
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_m; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_m; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_m; omega
    rw [heq_eIn, hφ_inl_eIn]
  have hφ_close : ∀ t : Fin r,
      (φ ^ (arcLen t + 2)) (Sum.inr (Sum.inl t)) = Sum.inr (Sum.inl t) := by
    intro t
    rw [show arcLen t + 2 = (arcLen t + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hφ_hit_in t, hφ_in, finPred_finSucc]
  have hiso : isoCount G = isoCount H := by
    have hnot_iso_a : ∀ t : Fin r, ∃ w : ({v₀}ᶜ : Set V), H.Adj (a t) w := fun t ↦
      ⟨(eFwd t).snd, heFwd_fst t ▸ (eFwd t).adj⟩
    let eI : {v : V // ∀ w, ¬ G.Adj v w} ≃ {v : ({v₀}ᶜ : Set V) // ∀ w, ¬ H.Adj v w} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v, fun hvv ↦ hv (a ⟨0, hr_pos⟩).1 (hvv.symm ▸ hidx_adj ⟨0, hr_pos⟩)⟩,
            fun w hadj ↦ hv w.1 hadj⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, fun w hadj ↦ by
          by_cases hw : w = v₀
          · subst hw
            obtain ⟨t, ht⟩ := (hnb_unique v hadj.symm).exists
            obtain ⟨u, hu⟩ := hnot_iso_a t
            exact hv u (ht ▸ hu)
          · exact hv ⟨w, hw⟩ hadj⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl) }
    change Nat.card {v : V // ∀ w, ¬ G.Adj v w} =
      Nat.card {v : ({v₀}ᶜ : Set V) // ∀ w, ¬ H.Adj v w}
    exact Nat.card_congr eI
  -- Compute `RG.faceCount + 1 = RH.faceCount + r`
  have hF : RG.faceCount + 1 = RH.faceCount + r := by
    have hF_φ : permOrbitCount RG.facePerm = permOrbitCount φ := by
      rw [hφ_def]; exact (permOrbitCount_congr eDart RG.facePerm).symm
    have hcnt := starInsert_permOrbitCount RH d₀ hr2 hm3 idx φ hφ_inl_other
      hφ_trace hφ_hit_in hφ_close
    change permOrbitCount RG.facePerm + isoCount G + 1 =
      permOrbitCount RH.facePerm + isoCount H + r
    rw [hF_φ]
    omega
  -- Compute `V`, `E`, `compCount` relations
  have hV : Nat.card ({v₀}ᶜ : Set V) + 1 = Nat.card V := by
    have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v₀) (Set.toFinite _)
    rw [← Set.compl_eq_univ_sdiff] at h1
    simpa [Set.ncard_def, Set.ncard_univ] using h1
  have hE : Nat.card G.edgeSet = Nat.card H.edgeSet + r := by
    let fE : H.edgeSet ⊕ Fin r → G.edgeSet := fun s ↦ match s with
      | Sum.inl ⟨e, he⟩ =>
          ⟨e.map Subtype.val, by induction e using Sym2.ind with | _ u w => exact he⟩
      | Sum.inr t => ⟨s(v₀, (a t).1), hidx_adj t⟩
    have hbij : Function.Bijective fE := by
      refine ⟨fun s₁ s₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · rcases s₁ with ⟨e₁, he₁⟩ | t₁ <;> rcases s₂ with ⟨e₂, he₂⟩ | t₂
        · exact congrArg Sum.inl (Subtype.ext
            (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)))
        · exfalso
          have hval : e₁.map Subtype.val = s(v₀, (a t₂).1) := congrArg Subtype.val h
          have hmem : v₀ ∈ e₁.map Subtype.val := hval ▸ Sym2.mem_mk_left v₀ (a t₂).1
          rw [Sym2.mem_map] at hmem
          obtain ⟨w, _, hw⟩ := hmem
          exact w.2 hw
        · exfalso
          have hval : s(v₀, (a t₁).1) = e₂.map Subtype.val := congrArg Subtype.val h
          have hmem : v₀ ∈ e₂.map Subtype.val := hval ▸ Sym2.mem_mk_left v₀ (a t₁).1
          rw [Sym2.mem_map] at hmem
          obtain ⟨w, _, hw⟩ := hmem
          exact w.2 hw
        · have hval : s(v₀, (a t₁).1) = s(v₀, (a t₂).1) := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hval with ⟨_, haeq⟩ | ⟨hva, _⟩
          · exact congrArg Sum.inr (ha_inj (Subtype.ext haeq))
          · exact ((a t₂).2 hva.symm).elim
      · induction e using Sym2.ind with
        | _ u w =>
          by_cases hu : u = v₀
          · obtain ⟨t, ht⟩ := (hnb_unique ⟨w, hu ▸ he.ne'⟩ (hu ▸ he)).exists
            refine ⟨Sum.inr t, Subtype.ext ?_⟩
            change s(v₀, (a t).1) = s(u, w)
            rw [hu, congrArg Subtype.val ht]
          · by_cases hw : w = v₀
            · obtain ⟨t, ht⟩ := (hnb_unique ⟨u, hw ▸ he.ne⟩ (hw ▸ he.symm)).exists
              refine ⟨Sum.inr t, Subtype.ext ?_⟩
              change s(v₀, (a t).1) = s(u, w)
              rw [hw, congrArg Subtype.val ht, Sym2.eq_swap]
            · exact ⟨Sum.inl ⟨s(⟨u, hu⟩, ⟨w, hw⟩), he⟩, Subtype.ext rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective fE hbij), Nat.card_sum, Nat.card_fin]
  have hcomp : compCount G = compCount H := by
    have ha_reach : ∀ t₁ t₂ : Fin r, H.Reachable (a t₁) (a t₂) := fun t₁ t₂ ↦
      reachable_of_mem_isClosedSeqWalk (RH.isClosedSeqWalk_faceWalk hfin0)
        (List.getElem_mem _) (List.getElem_mem _)
    have hwalk_H : ∀ (n : ℕ) {u w : V} (p : G.Walk u w), p.length ≤ n →
        (hu : u ≠ v₀) → (hw : w ≠ v₀) → H.Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
      intro n
      induction n with
      | zero =>
        intro u w p hlen hu hw
        cases p with
        | nil => exact Reachable.rfl
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro u w p hlen hu hw
        cases p with
        | nil => exact Reachable.rfl
        | @cons _ y _ hxy q =>
          simp only [Walk.length_cons] at hlen
          by_cases hy : y = v₀
          · cases q with
            | nil => exact (hw hy).elim
            | @cons _ y' _ hvy' q' =>
              simp only [Walk.length_cons] at hlen
              have hvy'₀ : G.Adj v₀ y' := hy ▸ hvy'
              have hy' : y' ≠ v₀ := hvy'₀.ne'
              obtain ⟨t₁, ht₁⟩ := (hnb_unique ⟨u, hu⟩ (hy ▸ hxy).symm).exists
              obtain ⟨t₂, ht₂⟩ := (hnb_unique ⟨y', hy'⟩ hvy'₀).exists
              exact (ht₁ ▸ ht₂ ▸ ha_reach t₁ t₂).trans (ih q' (by omega) hy' hw)
          · exact (Adj.reachable (show H.Adj ⟨u, hu⟩ ⟨y, hy⟩ from hxy)).trans
              (ih q (by omega) hy hw)
    let fC : H.ConnectedComponent → G.ConnectedComponent :=
      ConnectedComponent.map (Embedding.induce ({v₀}ᶜ : Set V)).toHom
    have hbij : Function.Bijective fC := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun c ↦ ?_⟩
      · obtain ⟨u, rfl⟩ := c₁.exists_rep
        obtain ⟨w, rfl⟩ := c₂.exists_rep
        obtain ⟨p⟩ := ConnectedComponent.eq.mp h
        exact ConnectedComponent.eq.mpr (hwalk_H p.length p le_rfl u.2 w.2)
      · obtain ⟨u, rfl⟩ := c.exists_rep
        by_cases hu : u = v₀
        · refine ⟨H.connectedComponentMk (a ⟨0, hr_pos⟩), ?_⟩
          rw [hu]
          exact ConnectedComponent.eq.mpr (Adj.reachable (hidx_adj ⟨0, hr_pos⟩).symm)
        · exact ⟨H.connectedComponentMk ⟨u, hu⟩, rfl⟩
    change Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent
    rw [← Nat.card_congr (Equiv.ofBijective fC hbij)]
  have hPG : RG.IsPlanarMap := by
    rw [isPlanarMap_iff] at hPH ⊢
    have hPH' : (Nat.card ({v₀}ᶜ : Set V) : ℤ) - (Nat.card H.edgeSet : ℤ) + (RH.faceCount : ℤ) =
        2 * (compCount H : ℤ) := hPH
    change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (RG.faceCount : ℤ) =
      2 * (compCount G : ℤ)
    omega
  have hr_last : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
  obtain ⟨d_out, hnd_out, hlen_out, hv₀_out, hcov_out⟩ :=
    starInsert_lastFace v₀ d₀ hnd hlen hr2 idx RG eDart
      heDart_inl heDart_out heDart_in φ hφ_def
      hφ_trace hφ_hit_in hφ_close q
      (hq (idx ⟨r - 1, hr_last⟩) (hidx_adj ⟨r - 1, hr_last⟩))
  exact ⟨RG, d_out, hPG, hnd_out, hlen_out, hv₀_out, hcov_out⟩

end StarInsertion

/-! ### 2. Existence of Genus-0 Planar Maps for Finite 3-Connected Wagner-Planar Graphs -/

section FinitePlanarExistence

variable {V : Type*}

/-- **Finite 3-Connected Planarity Theorem** (Thomassen / Kuratowski / Wagner):
every finite 3-connected Wagner-planar graph admits a genus-0 planar map. -/
theorem exists_isPlanarMap_of_threeConnected_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ R : G.RotationScheme, R.IsPlanarMap := by
  classical
  -- Strong induction on `n = Nat.card V` across arbitrary finite types in the same universe
  suffices ∀ (n : ℕ) (W : Type _) [Finite W] (K : SimpleGraph W),
      Nat.card W = n → K.IsVertexConnected 3 → K.IsWagnerPlanar →
      ∃ R : K.RotationScheme, R.IsPlanarMap by
    exact this (Nat.card V) V G rfl h3 hplan
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ K hcard hK3 hKplan
    by_cases h4 : n ≤ 4
    · exact exists_isPlanarMap_of_threeConnected_card_le_four hK3 (hcard ▸ h4)
    · -- `5 ≤ Nat.card W`: apply Thomassen's Contraction Lemma
      have h5 : 5 ≤ Nat.card W := by omega
      obtain ⟨x, y, hxy, hC3⟩ := exists_contractEdge_threeConnected hK3 h5
      let e : Sym2 W := s(x, y)
      let H := K.contractEdge e
      let π := contractProj e
      have hHplan : H.IsWagnerPlanar := hKplan.of_isMinor hxy.isMinor_contractEdge
      have hcardH : Nat.card (Quotient (edgeSetoid e)) < n := by
        dsimp only [e]; have := hxy.natCard_quotient_edgeSetoid_add_one; omega
      obtain ⟨RH, hPH⟩ := ih _ hcardH _ H rfl hC3 hHplan
      -- Apply the Link Cycle Lemma at `z := π x`
      let z : Quotient (edgeSetoid e) := π x
      obtain ⟨Rlink, dlink, hPlink, hnd_link, hlen_link, hcov_link⟩ :=
        exists_link_faceWalk hPH hC3 z
      -- Graph isomorphism `e_xy : H.induce {z}ᶜ ≃g K.induce {x, y}ᶜ`
      have hπ_eq_z : ∀ w : W, π w = z ↔ w = x ∨ w = y := fun w ↦ by
        rw [contractProj_eq_iff]
        constructor
        · rintro (rfl | hpair)
          · exact Or.inl rfl
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr Sym2.eq_swap
      have hmem_xy : ∀ w : W, w ∈ ({x, y}ᶜ : Set W) ↔ π w ≠ z := fun w ↦ by
        rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ← hπ_eq_z]
      let eV : ({x, y}ᶜ : Set W) ≃ ({z}ᶜ : Set (Quotient (edgeSetoid e))) :=
        { toFun := fun w ↦ ⟨π w.1, (hmem_xy w.1).mp w.2⟩
          invFun := fun q ↦ ⟨q.1.exists_rep.choose, (hmem_xy _).mpr (by
            have := q.1.exists_rep.choose_spec
            change π q.1.exists_rep.choose ≠ z
            rw [show π q.1.exists_rep.choose = q.1 from this]
            exact q.2)⟩
          left_inv := fun w ↦ Subtype.ext <| by
            have hq : π (π w.1).exists_rep.choose = π w.1 := (π w.1).exists_rep.choose_spec
            rcases contractProj_eq_iff.mp hq with heq | hpair
            · exact heq
            · exfalso
              have hw_xy : w.1 = x ∨ w.1 = y := by
                rcases Sym2.eq_iff.mp hpair with ⟨_, hwy⟩ | ⟨_, hwx⟩
                · exact Or.inr hwy
                · exact Or.inl hwx
              exact w.2 (by simpa using hw_xy)
          right_inv := fun q ↦ Subtype.ext q.1.exists_rep.choose_spec }
      have he_adj : ∀ u v : ({x, y}ᶜ : Set W),
          (H.induce ({z}ᶜ : Set _)).Adj (eV u) (eV v) ↔ (K.induce ({x, y}ᶜ : Set W)).Adj u v := by
        intro u v
        change H.Adj (π u.1) (π v.1) ↔ K.Adj u.1 v.1
        rw [contractEdge_adj_iff]
        constructor
        · rintro ⟨hne, a, b, hab, hau, hbv⟩
          have ha_eq : a = u.1 := by
            rcases contractProj_eq_iff.mp hau with rfl | hpair
            · rfl
            · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨_, hu⟩ | ⟨_, hu⟩
              · exact u.2 (by simp [hu])
              · exact u.2 (by simp [hu])
          have hb_eq : b = v.1 := by
            rcases contractProj_eq_iff.mp hbv with rfl | hpair
            · rfl
            · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨_, hv⟩ | ⟨_, hv⟩
              · exact v.2 (by simp [hv])
              · exact v.2 (by simp [hv])
          exact ha_eq ▸ hb_eq ▸ hab
        · intro huv
          refine ⟨fun hEq ↦ ?_, u.1, v.1, huv, rfl, rfl⟩
          rcases contractProj_eq_iff.mp hEq with heq | hpair
          · exact huv.ne heq
          · rcases Sym2.eq_iff.mp hpair with ⟨hu, _⟩ | ⟨hu, _⟩
            · exact u.2 (by simp [hu])
            · exact u.2 (by simp [hu])
      let eG : H.induce ({z}ᶜ : Set _) ≃g K.induce ({x, y}ᶜ : Set W) :=
        { toEquiv := eV.symm
          map_rel_iff' := fun {a b} ↦ by
            have := he_adj (eV.symm a) (eV.symm b)
            simpa using this.symm }
      let Rxy := eG.mapRotationScheme Rlink
      have hPxy : Rxy.IsPlanarMap :=
        (eG.isPlanarMap_mapRotationScheme (R := Rlink)).mpr hPlink
      let dxy := eG.dartEquiv dlink
      let Lxy := Rxy.faceWalk dxy
      have hLxy_eq : Lxy = (Rlink.faceWalk dlink).map eG :=
        eG.faceWalk_mapRotationScheme Rlink dlink
      have hnd_xy : Lxy.Nodup := by rw [hLxy_eq]; exact hnd_link.map eG.injective
      have hlen_xy : 3 ≤ Lxy.length := by rw [hLxy_eq, List.length_map]; exact hlen_link
      have hcov_xy : ∀ w : ({x, y}ᶜ : Set W), (K.Adj x w.1 ∨ K.Adj y w.1) → w ∈ Lxy := by
        intro w hw
        have hadjH : H.Adj z (π w.1) := by
          rw [contractEdge_adj_iff]
          refine ⟨((hmem_xy w.1).mp w.2).symm, ?_⟩
          rcases hw with hxw | hyw
          · exact ⟨x, w.1, hxw, rfl, rfl⟩
          · exact ⟨y, w.1, hyw, (hπ_eq_z y).mpr (Or.inr rfl), rfl⟩
        have hmem_l : eV w ∈ Rlink.faceWalk dlink := hcov_link (eV w) hadjH
        rw [hLxy_eq, List.mem_map]
        exact ⟨eV w, hmem_l, eV.symm_apply_apply w⟩
      -- Neighbor index finsets `A, B ⊆ Fin Lxy.length` for `x` and `y`
      let m := Lxy.length
      let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ K.Adj x (Lxy[k.1]'k.2).1
      let B : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ K.Adj y (Lxy[k.1]'k.2).1
      have hdeg2 : ∀ (u v : W), K.Adj u v →
          ∃ w₁ w₂ : ({u, v}ᶜ : Set W), w₁ ≠ w₂ ∧ K.Adj u w₁.1 ∧ K.Adj u w₂.1 := by
        intro u v huv
        have h2v : (K.induce ({v}ᶜ : Set W)).IsVertexConnected 2 :=
          open PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk in
          isVertexConnected_induce_compl_singleton hK3 v
        let uv : ({v}ᶜ : Set W) := ⟨u, huv.ne⟩
        obtain ⟨w₁, _, hw₁⟩ := h2v.exists_adj_ne uv uv
        obtain ⟨w₂, hw₂_ne, hw₂⟩ := h2v.exists_adj_ne uv w₁
        refine ⟨⟨w₁.1, fun h ↦ by
            rcases h with h1 | h2
            · exact hw₁.ne' (Subtype.ext h1)
            · exact w₁.2 h2⟩,
          ⟨w₂.1, fun h ↦ by
            rcases h with h1 | h2
            · exact hw₂.ne' (Subtype.ext h1)
            · exact w₂.2 h2⟩,
          fun h ↦ hw₂_ne (Subtype.ext (congrArg Subtype.val h).symm), hw₁, hw₂⟩
      have hA_card : 2 ≤ A.card := by
        obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hdeg2 x y hxy
        obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem (hcov_xy w₁ (Or.inl hw₁))
        obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem (hcov_xy w₂ (Or.inl hw₂))
        let f₁ : Fin m := ⟨k₁, hk₁⟩
        let f₂ : Fin m := ⟨k₂, hk₂⟩
        have hf1 : f₁ ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f₁, heq₁] using hw₁⟩
        have hf2 : f₂ ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f₂, heq₂] using hw₂⟩
        have hfne : f₁ ≠ f₂ := fun h ↦
          hne (heq₁.symm.trans ((congrArg (fun j : Fin m ↦ Lxy[j.1]'j.2) h).trans heq₂))
        have hsub : ({f₁, f₂} : Finset (Fin m)) ⊆ A := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        exact (Finset.card_pair hfne) ▸ Finset.card_le_card hsub
      have hB_card : 2 ≤ B.card := by
        obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hdeg2 y x hxy.symm
        have hswap : ({y, x}ᶜ : Set W) = ({x, y}ᶜ : Set W) := by ext t; simp [or_comm]
        let w₁' : ({x, y}ᶜ : Set W) := ⟨w₁.1, hswap ▸ w₁.2⟩
        let w₂' : ({x, y}ᶜ : Set W) := ⟨w₂.1, hswap ▸ w₂.2⟩
        obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem (hcov_xy w₁' (Or.inr hw₁))
        obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem (hcov_xy w₂' (Or.inr hw₂))
        let f₁ : Fin m := ⟨k₁, hk₁⟩
        let f₂ : Fin m := ⟨k₂, hk₂⟩
        have hf1 : f₁ ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f₁, heq₁, w₁'] using hw₁⟩
        have hf2 : f₂ ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f₂, heq₂, w₂'] using hw₂⟩
        have hfne : f₁ ≠ f₂ := fun h ↦ hne (Subtype.ext (congrArg (fun z : ({x, y}ᶜ : Set W) ↦ z.1)
          (heq₁.symm.trans ((congrArg (fun j : Fin m ↦ Lxy[j.1]'j.2) h).trans heq₂))))
        have hsub : ({f₁, f₂} : Finset (Fin m)) ⊆ B := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        exact (Finset.card_pair hfne) ▸ Finset.card_le_card hsub
      -- Lift `Lxy` to a simple closed walk `LK` in `K` avoiding `x` and `y`
      let LK : List W := Lxy.map Subtype.val
      have hLK_len : LK.length = m := List.length_map _
      have hLK_nd : LK.Nodup := hnd_xy.map Subtype.val_injective
      have hLK_cl : K.IsClosedSeqWalk LK := by
        obtain ⟨hne, hch, hwrap⟩ := Rxy.isClosedSeqWalk_faceWalk (Rxy.hasFiniteFace_of_finite dxy)
        refine ⟨fun h ↦ hne (List.map_eq_nil_iff.mp h), (List.isChain_map Subtype.val).mpr
          (hch.imp fun {u v} h ↦ h.imp (congrArg Subtype.val) id), ?_⟩
        rw [List.head_map, List.getLast_map]
        rcases hwrap with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
      have hx_not_LK : x ∉ LK := fun hx ↦ by
        rw [List.mem_map] at hx; obtain ⟨w, _, hwx⟩ := hx; exact w.2 (by simp [hwx])
      have hy_not_LK : y ∉ LK := fun hy ↦ by
        rw [List.mem_map] at hy; obtain ⟨w, _, hwy⟩ := hy; exact w.2 (by simp [hwy])
      -- Apply the cyclic-order trichotomy to `A, B`
      rcases cyclic_split_or_obstruction A B hA_card hB_card with
        ⟨i₁, i₂, i₃, h12, h23, hi1, hi2, hi3⟩ |
        ⟨i₁, i₂, i₃, i₄, h12, h23, h34, halt⟩ |
        ⟨p, q, hpq, hA_arc, hB_arc⟩
      · -- Case 1: `K₅` minor contradicts `hKplan.1`
        exfalso; apply hKplan.1
        exact isMinor_completeGraph_fin5_of_cycle_common_triple hLK_cl hLK_nd
          (by rw [hLK_len]; exact hlen_xy) hxy hx_not_LK hy_not_LK
          (i₁ := ⟨i₁.1, by rw [hLK_len]; exact i₁.2⟩)
          (i₂ := ⟨i₂.1, by rw [hLK_len]; exact i₂.2⟩)
          (i₃ := ⟨i₃.1, by rw [hLK_len]; exact i₃.2⟩) h12 h23
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2)
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2)
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi3).1).2)
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).2).2)
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).2).2)
          (by simpa [LK] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi3).2).2)
      · -- Case 2: `K₃,₃` minor contradicts `hKplan.2`
        exfalso; apply hKplan.2
        rcases halt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact isMinor_completeBipartiteGraph_fin3_of_cycle_alternating hLK_cl hLK_nd
            (by rw [hLK_len]; exact hlen_xy) hxy hx_not_LK hy_not_LK
            (i₁ := ⟨i₁.1, by rw [hLK_len]; exact i₁.2⟩)
            (i₂ := ⟨i₂.1, by rw [hLK_len]; exact i₂.2⟩)
            (i₃ := ⟨i₃.1, by rw [hLK_len]; exact i₃.2⟩)
            (i₄ := ⟨i₄.1, by rw [hLK_len]; exact i₄.2⟩) h12 h23 h34
            (by simpa [LK] using (Finset.mem_filter.mp h1).2)
            (by simpa [LK] using (Finset.mem_filter.mp h2).2)
            (by simpa [LK] using (Finset.mem_filter.mp h3).2)
            (by simpa [LK] using (Finset.mem_filter.mp h4).2)
        · exact isMinor_completeBipartiteGraph_fin3_of_cycle_alternating hLK_cl hLK_nd
            (by rw [hLK_len]; exact hlen_xy) hxy.symm hy_not_LK hx_not_LK
            (i₁ := ⟨i₁.1, by rw [hLK_len]; exact i₁.2⟩)
            (i₂ := ⟨i₂.1, by rw [hLK_len]; exact i₂.2⟩)
            (i₃ := ⟨i₃.1, by rw [hLK_len]; exact i₃.2⟩)
            (i₄ := ⟨i₄.1, by rw [hLK_len]; exact i₄.2⟩) h12 h23 h34
            (by simpa [LK] using (Finset.mem_filter.mp h1).2)
            (by simpa [LK] using (Finset.mem_filter.mp h2).2)
            (by simpa [LK] using (Finset.mem_filter.mp h3).2)
            (by simpa [LK] using (Finset.mem_filter.mp h4).2)
      · -- Case 3: cyclic split `[p, q]` for `A` and `[q, p]` for `B`!
        -- Rotate `dxy` forward by `p.1` steps so `A` lies in `[0, q']` and `B` in `[q', m) ∪ {0}`
        let d_rot := (Rxy.facePerm ^ p.1) dxy
        let L_rot := Rxy.faceWalk d_rot
        have hfin_xy := Rxy.hasFiniteFace_of_finite dxy
        have hlen_rot : L_rot.length = m := by
          have hsc : Rxy.facePerm.SameCycle d_rot dxy :=
            Equiv.Perm.SameCycle.symm ⟨(p.1 : ℕ), by rw [zpow_natCast]⟩
          dsimp only [L_rot]
          rw [Rxy.length_faceWalk, Rxy.faceLen_of_sameCycle hsc]
          exact (Rxy.length_faceWalk dxy).symm
        have hget_rot : ∀ (k : ℕ) (hk : k < L_rot.length),
            L_rot[k]'hk = Lxy[(p.1 + k) % m]'(Nat.mod_lt _ (by omega)) := by
          intro k hk
          rw [Rxy.getElem_faceWalk, Rxy.getElem_faceWalk]
          have hfl : Rxy.faceLen dxy = m := (Rxy.length_faceWalk dxy).symm
          have hfl_mod : (p.1 + k) % Rxy.faceLen dxy = (p.1 + k) % m := by rw [hfl]
          have hmod : (Rxy.facePerm ^ ((p.1 + k) % m)) dxy = (Rxy.facePerm ^ (p.1 + k)) dxy := by
            rw [← hfl_mod]; exact Rxy.pow_facePerm_mod_faceLen hfin_xy (p.1 + k)
          rw [hmod, add_comm p.1 k, pow_add, Equiv.Perm.mul_apply]
        have hnd_rot : L_rot.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          apply Fin.ext
          dsimp only at heq ⊢
          rw [hget_rot, hget_rot] at heq
          have hmod := hnd_xy.getElem_inj_iff.mp heq
          rw [hlen_rot] at hi hj
          by_cases h1 : p.1 + i < m <;> by_cases h2 : p.1 + j < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · have hm2 : (p.1 + j) % m = p.1 + j - m := by
              have := congrArg (· % m) (show p.1 + j = (p.1 + j - m) + m by omega)
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt h1, hm2] at hmod; omega
          · have hm1 : (p.1 + i) % m = p.1 + i - m := by
              have := congrArg (· % m) (show p.1 + i = (p.1 + i - m) + m by omega)
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, Nat.mod_eq_of_lt h2] at hmod; omega
          · have hm1 : (p.1 + i) % m = p.1 + i - m := by
              have := congrArg (· % m) (show p.1 + i = (p.1 + i - m) + m by omega)
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (p.1 + j) % m = p.1 + j - m := by
              have := congrArg (· % m) (show p.1 + j = (p.1 + j - m) + m by omega)
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hm2] at hmod; omega
        let q' : ℕ := (q.1 + m - p.1) % m
        have hq'_pos : 0 < q' := by
          dsimp only [q']
          have hne : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
          by_cases hlt : p.1 < q.1
          · rw [show q.1 + m - p.1 = (q.1 - p.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hq'_lt : q' < m := Nat.mod_lt _ (by omega)
        have hA_rot : ∀ k : Fin L_rot.length, K.Adj x (L_rot[k.1]'k.2).1 → k.1 ≤ q' := by
          intro k hk
          rw [hget_rot] at hk
          let j : Fin m := ⟨(p.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          have harc : InCyclicArc m p q j := hA_arc j hjA
          rw [inCyclicArc_iff] at harc
          dsimp only [j, q'] at harc ⊢
          have hmod_back : ((p.1 + k.1) % m + m - p.1) % m = k.1 := by
            have hk_lt : k.1 < m := hlen_rot ▸ k.2
            by_cases hlt : p.1 + k.1 < m
            · rw [Nat.mod_eq_of_lt hlt, show p.1 + k.1 + m - p.1 = k.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
            · have hm1 : (p.1 + k.1) % m = p.1 + k.1 - m := by
                have := congrArg (· % m) (show p.1 + k.1 = (p.1 + k.1 - m) + m by omega)
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, show p.1 + k.1 - m + m - p.1 = k.1 by omega, Nat.mod_eq_of_lt hk_lt]
          rwa [hmod_back] at harc
        have hB_rot : ∀ k : Fin L_rot.length, K.Adj y (L_rot[k.1]'k.2).1 →
            q' ≤ k.1 ∨ k.1 = 0 := by
          intro k hk
          rw [hget_rot] at hk
          let j : Fin m := ⟨(p.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
          have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          have harc : InCyclicArc m q p j := hB_arc j hjB
          rw [inCyclicArc_iff] at harc
          dsimp only [j] at harc
          have hk_lt : k.1 < m := hlen_rot ▸ k.2
          have h1 : (p.1 + m - q.1) % m = m - q' := by
            dsimp only [q']
            by_cases hlt : p.1 < q.1
            · rw [show q.1 + m - p.1 = (q.1 - p.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · have hgt : q.1 < p.1 := by
                have hne : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h); omega
              rw [show p.1 + m - q.1 = (p.1 - q.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : ((p.1 + k.1) % m + m - q.1) % m = (k.1 + m - q') % m := by
            have hq_mod : (p.1 + q') % m = q.1 := by
              dsimp only [q']
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show p.1 + (q.1 + m - p.1) = q.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
            have hstep : (((p.1 + k.1) % m + m - q.1) % m + q.1) % m = (p.1 + k.1) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show (p.1 + k.1) % m + m - q.1 + q.1 = (p.1 + k.1) % m + m by omega,
                Nat.add_mod_right, Nat.mod_mod]
            have hstep2 : (((k.1 + m - q') % m) + q.1) % m = (p.1 + k.1) % m := by
              rw [← hq_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
                show k.1 + m - q' + (p.1 + q') = (p.1 + k.1) + m by omega, Nat.add_mod_right]
            have ha := Nat.mod_lt ((p.1 + k.1) % m + m - q.1) (show 0 < m by omega)
            have hb := Nat.mod_lt (k.1 + m - q') (show 0 < m by omega)
            have hsum_eq := hstep.trans hstep2.symm
            by_cases h1a : ((p.1 + k.1) % m + m - q.1) % m + q.1 < m <;>
              by_cases h2b : (k.1 + m - q') % m + q.1 < m
            · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2b] at hsum_eq; omega
            · have hm2 : ((k.1 + m - q') % m + q.1) % m = (k.1 + m - q') % m + q.1 - m := by
                have := congrArg (· % m) (show (k.1 + m - q') % m + q.1 =
                  ((k.1 + m - q') % m + q.1 - m) + m by omega)
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt h1a, hm2] at hsum_eq; omega
            · have hm1 : (((p.1 + k.1) % m + m - q.1) % m + q.1) % m =
                  ((p.1 + k.1) % m + m - q.1) % m + q.1 - m := by
                have := congrArg (· % m) (show ((p.1 + k.1) % m + m - q.1) % m + q.1 =
                  (((p.1 + k.1) % m + m - q.1) % m + q.1 - m) + m by omega)
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, Nat.mod_eq_of_lt h2b] at hsum_eq; omega
            · have hm1 : (((p.1 + k.1) % m + m - q.1) % m + q.1) % m =
                  ((p.1 + k.1) % m + m - q.1) % m + q.1 - m := by
                have := congrArg (· % m) (show ((p.1 + k.1) % m + m - q.1) % m + q.1 =
                  (((p.1 + k.1) % m + m - q.1) % m + q.1 - m) + m by omega)
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hm2 : ((k.1 + m - q') % m + q.1) % m = (k.1 + m - q') % m + q.1 - m := by
                have := congrArg (· % m) (show (k.1 + m - q') % m + q.1 =
                  ((k.1 + m - q') % m + q.1 - m) + m by omega)
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hm2] at hsum_eq; omega
          rw [h1, h2] at harc
          by_cases hge : q' ≤ k.1
          · exact Or.inl hge
          · right
            rw [Nat.mod_eq_of_lt (by omega)] at harc; omega
        -- FIRST INSERTION: insert `x` into `K₁ := K.induce {y}ᶜ`
        let K₁ := K.induce ({y}ᶜ : Set W)
        let x₁ : ({y}ᶜ : Set W) := ⟨x, hxy.ne⟩
        let e1 : K.induce ({x, y}ᶜ : Set W) ≃g K₁.induce ({x₁}ᶜ : Set ({y}ᶜ : Set W)) :=
          { toFun := fun w ↦ ⟨⟨w.1, fun hwy ↦ w.2 (by simp [hwy])⟩,
              fun hwx ↦ w.2 (Or.inl (congrArg Subtype.val hwx))⟩
            invFun := fun w ↦ ⟨w.1.1, fun hmem ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h1 | h2
              · exact w.2 (Subtype.ext h1)
              · exact w.1.2 h2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := Iff.rfl }
        let Rxy₁ := e1.mapRotationScheme Rxy
        have hPxy₁ : Rxy₁.IsPlanarMap :=
          (e1.isPlanarMap_mapRotationScheme (R := Rxy)).mpr hPxy
        let d_rot₁ := e1.dartEquiv d_rot
        have hLrot₁_eq : Rxy₁.faceWalk d_rot₁ = L_rot.map e1 :=
          e1.faceWalk_mapRotationScheme Rxy d_rot
        have hnd_rot₁ : (Rxy₁.faceWalk d_rot₁).Nodup := by
          rw [hLrot₁_eq]; exact hnd_rot.map e1.injective
        have hlen_rot₁ : 3 ≤ (Rxy₁.faceWalk d_rot₁).length := by
          rw [hLrot₁_eq, List.length_map, hlen_rot]; exact hlen_xy
        have hdeg_x₁ : ∃ u₁ u₂ : ({y}ᶜ : Set W), u₁ ≠ u₂ ∧ K₁.Adj x₁ u₁ ∧ K₁.Adj x₁ u₂ := by
          obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hdeg2 x y hxy
          exact ⟨⟨w₁.1, fun h ↦ w₁.2 (by simp [h])⟩, ⟨w₂.1, fun h ↦ w₂.2 (by simp [h])⟩,
            fun h ↦ hne (Subtype.ext (congrArg (fun z : ({y}ᶜ : Set W) ↦ z.1) h)), hw₁, hw₂⟩
        have hcov_x₁ : ∀ w : ({x₁}ᶜ : Set ({y}ᶜ : Set W)), K₁.Adj x₁ w.1 →
            w ∈ Rxy₁.faceWalk d_rot₁ := by
          intro w hw
          have hm_xy : e1.symm w ∈ Lxy := hcov_xy (e1.symm w) (Or.inl hw)
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm_xy
          let k := (j + m - p.1) % m
          have hk_lt : k < L_rot.length := by rw [hlen_rot]; exact Nat.mod_lt _ (by omega)
          have hget_k : L_rot[k]'hk_lt = e1.symm w := by
            rw [hget_rot k hk_lt]
            have hpk : (p.1 + k) % m = j := by
              dsimp only [k]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show p.1 + (j + m - p.1) = j + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            simpa [hpk] using hj_eq
          rw [hLrot₁_eq, List.mem_map]
          exact ⟨e1.symm w, hget_k ▸ List.getElem_mem hk_lt, e1.apply_symm_apply w⟩
        have hq_x₁ : ∀ k : Fin (Rxy₁.faceWalk d_rot₁).length,
            K₁.Adj x₁ ((Rxy₁.faceWalk d_rot₁)[k.1]'k.2).1 → k.1 ≤ q' := by
          intro k hk
          have hk_len : k.1 < L_rot.length := by
            have hlen_eq : (Rxy₁.faceWalk d_rot₁).length = L_rot.length := by
              rw [hLrot₁_eq, List.length_map]
            have hk2 := k.2; omega
          have hget : ((Rxy₁.faceWalk d_rot₁)[k.1]'k.2).1.1 = (L_rot[k.1]'hk_len).1 := by
            simp only [hLrot₁_eq, List.getElem_map]; rfl
          exact hA_rot ⟨k.1, hk_len⟩ (hget ▸ hk)
        obtain ⟨R₁, d₁, hP₁, hnd₁, hlen₁, hx₁_mem, hcov₁⟩ :=
          exists_isPlanarMap_insertVertex_in_simpleFace x₁ hPxy₁ d_rot₁ hnd_rot₁ hlen_rot₁
            hdeg_x₁ hcov_x₁ q' hq_x₁
        -- SECOND INSERTION: insert `y` into `K` using the simple face `(K₁, R₁, d₁)`!
        have hdeg_y : ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ K.Adj y u₁ ∧ K.Adj y u₂ := by
          obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hdeg2 y x hxy.symm
          exact ⟨w₁.1, w₂.1, fun h ↦ hne (Subtype.ext h), hw₁, hw₂⟩
        have hcov_y : ∀ w : ({y}ᶜ : Set W), K.Adj y w.1 → w ∈ R₁.faceWalk d₁ := by
          intro w hw
          by_cases hwx : w = x₁
          · exact hwx ▸ hx₁_mem
          · have hm_xy : e1.symm ⟨w, hwx⟩ ∈ Lxy := hcov_xy (e1.symm ⟨w, hwx⟩) (Or.inr hw)
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm_xy
            let k := (j + m - p.1) % m
            have hk_lt : k < L_rot.length := by rw [hlen_rot]; exact Nat.mod_lt _ (by omega)
            have hget_k : L_rot[k]'hk_lt = e1.symm ⟨w, hwx⟩ := by
              rw [hget_rot k hk_lt]
              have hpk : (p.1 + k) % m = j := by
                dsimp only [k]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show p.1 + (j + m - p.1) = j + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              simpa [hpk] using hj_eq
            have hord : q' ≤ k ∨ k = 0 := hB_rot ⟨k, hk_lt⟩ (by dsimp only; rw [hget_k]; exact hw)
            have hk_lt1 : k < (Rxy₁.faceWalk d_rot₁).length := by
              rw [hLrot₁_eq, List.length_map]; exact hk_lt
            have hmem := hcov₁ ⟨k, hk_lt1⟩ hord
            have hval : ((Rxy₁.faceWalk d_rot₁)[k]'hk_lt1).1 = w := by
              simp only [hLrot₁_eq, List.getElem_map, hget_k, e1.apply_symm_apply]
            exact hval ▸ hmem
        obtain ⟨RK, _, hPK, _, _, _, _⟩ :=
          exists_isPlanarMap_insertVertex_in_simpleFace y hP₁ d₁ hnd₁ hlen₁
            hdeg_y hcov_y (R₁.faceWalk d₁).length (fun k _ ↦ k.2.le)
        exact ⟨RK, hPK⟩

end FinitePlanarExistence

end SimpleGraph
