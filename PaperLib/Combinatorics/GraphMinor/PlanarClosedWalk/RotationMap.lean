module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.WalkAlgebra
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Combinatorial Rotation Systems and Euler Characteristic

This module develops combinatorial rotation systems on simple graphs (`SimpleGraph.RotationScheme`),
pure permutation-algebra orbit counting under transpositions (`permOrbitCount_swap_mul`),
edge-deletion face-count identities, Euler's inequality `χ(G, R) ≤ 2 c(G)`, genus-0 planar maps
(`SimpleGraph.RotationScheme.IsPlanarMap`), and spanning-subgraph heredity.

## Main declarations

* `SimpleGraph.permOrbitCount`, `SimpleGraph.permOrbitCount_swap_mul_of_sameCycle`,
  `SimpleGraph.permOrbitCount_swap_mul_of_not_sameCycle`: cycle-count change of a permutation under
  left multiplication by a transposition.
* `SimpleGraph.RotationScheme`, `SimpleGraph.RotationScheme.facePerm`,
  `SimpleGraph.RotationScheme.rev`, `SimpleGraph.RotationScheme.deleteEdge`,
  `SimpleGraph.Iso.mapRotationScheme`: combinatorial rotation systems on simple graphs.
* `SimpleGraph.RotationScheme.faceCount`, `SimpleGraph.RotationScheme.eulerChar`,
  `SimpleGraph.RotationScheme.IsPlanarMap`: finite Euler characteristic and genus-0 planarity.
* `SimpleGraph.RotationScheme.faceCount_deleteEdgeDart`,
  `SimpleGraph.RotationScheme.eulerChar_le_and_even`,
  `SimpleGraph.RotationScheme.IsPlanarMap.deleteEdgeDart`,
  `SimpleGraph.RotationScheme.IsPlanarMap.deleteEdge`,
  `SimpleGraph.RotationScheme.IsPlanarMap.exists_of_le`: Euler's inequality, edge-deletion
  heredity, and face-separation characterization of bridges.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Permutation Cycle-Count Algebra -/

section PermOrbitCount

variable {α : Type*}

/-- Number of cycles (orbits) of a permutation `f : Equiv.Perm α`. -/
noncomputable def permOrbitCount (f : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f))

lemma permOrbitCount_def (f : Equiv.Perm α) :
    permOrbitCount f = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := rfl

/-- Orbit count is invariant under conjugation by an equivalence. -/
theorem permOrbitCount_congr {β : Type*} (e : α ≃ β) (f : Equiv.Perm α) :
    permOrbitCount (e.permCongr f) = permOrbitCount f := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.map' e.symm fun x y h ↦ ?_) ⟨?_, ?_⟩
  · rcases h with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply]
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hq
    apply Quotient.sound
    rcases Quotient.exact h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply, hk]
  · intro q
    refine Quotient.inductionOn q fun x ↦ ⟨⟦e x⟧, Quotient.sound (by simp)⟩

/-- Orbit count of the identity permutation equals `Nat.card α`. -/
@[simp] theorem permOrbitCount_one : permOrbitCount (1 : Equiv.Perm α) = Nat.card α := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift id fun _ _ h ↦ Equiv.Perm.sameCycle_one.mp h)
    ⟨?_, fun x ↦ ⟨⟦x⟧, rfl⟩⟩
  intro q₁ q₂ hq
  exact Quotient.inductionOn₂ q₁ q₂
    (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_one.mpr h)) hq

/-- Adding a `2`-cycle `{a, b}` disjoint from `S` increases the orbit count by `1`. -/
theorem permOrbitCount_add_twoCycle [Finite α] (f : Equiv.Perm α) {S : Set α}
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) {a b : α} (hab : f a = b) (hba : f b = a)
    (huniv : S = ({a, b} : Set α)ᶜ) :
    permOrbitCount f = permOrbitCount (f.subtypePerm hS) + 1 := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let QS := Quotient (Equiv.Perm.SameCycle.setoid (f.subtypePerm hS))
  have _ : Finite Q := Quotient.finite _
  have _ : Finite QS := Quotient.finite _
  have haS : a ∉ S := by rw [huniv]; simp
  have hbS : b ∉ S := by rw [huniv]; simp
  have hpow_ab : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := by
    intro k
    have hnat : ∀ n : ℕ, (f ^ n) a = a ∨ (f ^ n) a = b := by
      intro n; induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hab
        · exact Or.inl hba
    have hinv_a : f⁻¹ a = b := (Equiv.Perm.inv_eq_iff_eq).mpr hba.symm
    have hinv_b : f⁻¹ b = a := (Equiv.Perm.inv_eq_iff_eq).mpr hab.symm
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hneg : ∀ m : ℕ, ((f⁻¹) ^ m) a = a ∨ ((f⁻¹) ^ m) a = b := by
        intro m; induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hinv_a
          · exact Or.inl hinv_b
      simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
  let ι : QS ⊕ Unit → Q := Sum.elim
    (Quotient.map' Subtype.val fun _ _ h ↦ Equiv.Perm.sameCycle_subtypePerm.mp h)
    (fun _ ↦ ⟦a⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦ ?_) h
        exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr
          (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        obtain ⟨k, hk⟩ := (Quotient.exact hx).symm
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ x.2)).elim
        · exact (hbS (h1 ▸ hk ▸ x.2)).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        obtain ⟨k, hk⟩ := Quotient.exact hy
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ y.2)).elim
        · exact (hbS (h1 ▸ hk ▸ y.2)).elim
      · rfl
    · intro q
      refine Quotient.inductionOn q fun x ↦ ?_
      by_cases hxa : x = a
      · exact ⟨Sum.inr (), by subst hxa; rfl⟩
      · by_cases hxb : x = b
        · exact ⟨Sum.inr (), by subst hxb; exact Quotient.sound ⟨1, by simpa using hab⟩⟩
        · have hxS : x ∈ S := by rw [huniv]; simp [hxa, hxb]
          exact ⟨Sum.inl ⟦⟨x, hxS⟩⟧, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Minimal positive iterate hitting `y` from `x` in a finite permutation orbit. -/
private lemma exists_min_pos_pow_eq [Finite α] {f : Equiv.Perm α} {x y : α}
    (h : f.SameCycle x y) (hne : x ≠ y) :
    ∃ m : ℕ, 0 < m ∧ (f ^ m) x = y ∧
      ∀ k : ℕ, 0 < k → k < m → (f ^ k) x ≠ x ∧ (f ^ k) x ≠ y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = y := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (hne hn).elim
    · exact ⟨n, hpos, hn⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, hm_eq, fun k hk_pos hk_lt ↦
    ⟨?_, fun hky ↦ Nat.find_min hex hk_lt ⟨hk_pos, hky⟩⟩⟩
  intro hkx
  have hsub : (f ^ (m - k)) x = y := by
    have hadd : k + (m - k) = m := Nat.add_sub_of_le hk_lt.le
    calc (f ^ (m - k)) x = (f ^ (m - k)) ((f ^ k) x) := by rw [hkx]
      _ = (f ^ (m - k + k)) x := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (f ^ m) x := by rw [Nat.add_comm, hadd]
      _ = y := hm_eq
  exact Nat.find_min hex (Nat.sub_lt hm_pos hk_pos) ⟨Nat.sub_pos_of_lt hk_lt, hsub⟩

/-- Orbit description of `Equiv.swap a b * f` when `a ≠ b` lie in the same cycle of `f`:
the single `f`-cycle splits cleanly into two disjoint `(swap a b * f)`-cycles. -/
theorem swap_mul_split_orbits [Finite α] [DecidableEq α] {f : Equiv.Perm α} {a b : α}
    (hne : a ≠ b) (hsc : f.SameCycle a b) :
    let f' := Equiv.swap a b * f
    ¬ f'.SameCycle a b ∧
    (∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x) ∧
    (∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y)) := by
  intro f'
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq hsc hne
  obtain ⟨n, hn_pos, hn_eq, hn_min⟩ := exists_min_pos_pow_eq hsc.symm hne.symm
  have hiter : ∀ (u v : α) (L : ℕ), 0 < L → (f ^ L) u = v →
      Equiv.swap a b v = u →
      (∀ z, z ≠ u → z ≠ v → Equiv.swap a b z = z) →
      (∀ k, 0 < k → k < L → (f ^ k) u ≠ u ∧ (f ^ k) u ≠ v) →
      (∀ k, (f' ^ k) u = (f ^ (k % L)) u) ∧
        (∀ x, f'.SameCycle u x ↔ ∃ k < L, (f ^ k) u = x) := by
    intro u v L hL_pos hL_eq hsw hfix hL_min
    have hstep : ∀ k, k < L → (f' ^ k) u = (f ^ k) u := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hne_uv := hL_min (k + 1) (Nat.succ_pos k) hkL
        have hfk : f ((f ^ k) u) = (f ^ (k + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) u)) = (f ^ (k + 1)) u
        rw [hfk]
        exact hfix _ hne_uv.1 hne_uv.2
    have hper : (f' ^ L) u = u := by
      cases L with
      | zero => omega
      | succ L' =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (Nat.lt_succ_self L')]
        have hfk : f ((f ^ L') u) = (f ^ (L' + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ L') u)) = u
        rw [hfk, hL_eq, hsw]
    have hmod : ∀ k : ℕ, (f' ^ k) u = (f ^ (k % L)) u := by
      intro k
      have hmul : ∀ q : ℕ, (f' ^ (L * q)) u = u := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
      have hdiv : k = k % L + L * (k / L) := by
        have := Nat.div_add_mod k L; omega
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (k / L)]
      exact hstep (k % L) (Nat.mod_lt k hL_pos)
    refine ⟨hmod, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
      exact ⟨k % L, Nat.mod_lt k hL_pos, (hmod k).symm.trans hk⟩
    · rintro ⟨k, hkL, rfl⟩
      exact ⟨(k : ℤ), by simpa using hstep k hkL⟩
  have ha_orb := hiter a b m hm_pos hm_eq (Equiv.swap_apply_right a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h1 h2) hm_min
  have hb_orb := hiter b a n hn_pos hn_eq (Equiv.swap_apply_left a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h2 h1) hn_min
  have hnot_sc : ¬ f'.SameCycle a b := by
    intro h
    obtain ⟨k, hkm, hkeq⟩ := (ha_orb.2 b).mp h
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hne hkeq
    · exact (hm_min k hkpos hkm).2 hkeq
  have hmem_iff : ∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x := by
    intro x; constructor
    · intro hax
      obtain ⟨r, hr⟩ := hax.exists_nat_pow_eq
      have hper_f : (f ^ (m + n)) a = a := by
        rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hm_eq, hn_eq]
      have hmul_f : ∀ q : ℕ, (f ^ ((m + n) * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper_f, ih]
      have hr' : (f ^ (r % (m + n))) a = x := by
        have hdiv : r = r % (m + n) + (m + n) * (r / (m + n)) := by
          have := Nat.div_add_mod r (m + n); omega
        rw [← hr]; conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul_f]
      have hlt : r % (m + n) < m + n := Nat.mod_lt r (by omega)
      by_cases hrm : r % (m + n) < m
      · exact Or.inl ((ha_orb.2 x).mpr ⟨r % (m + n), hrm, hr'⟩)
      · refine Or.inr ((hb_orb.2 x).mpr ⟨r % (m + n) - m, by omega, ?_⟩)
        rw [← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add]
        have : r % (m + n) - m + m = r % (m + n) := by omega
        rwa [this]
    · rintro (hax | hbx)
      · obtain ⟨k, -, rfl⟩ := (ha_orb.2 x).mp hax
        exact ⟨(k : ℤ), by simp⟩
      · obtain ⟨k, -, rfl⟩ := (hb_orb.2 x).mp hbx
        exact hsc.trans ⟨(k : ℤ), by simp⟩
  have houtside : ∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y) := by
    intro x y hnot
    have hpow_eq : ∀ k : ℕ, (f' ^ k) x = (f ^ k) x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hfk : f ((f ^ k) x) = (f ^ (k + 1)) x := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) x)) = (f ^ (k + 1)) x
        rw [hfk]
        have hna : (f ^ (k + 1)) x ≠ a := fun h ↦
          hnot (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
        have hnb : (f ^ (k + 1)) x ≠ b := fun h ↦
          hnot (hsc.trans
            (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩))
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    constructor
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [hpow_eq k] using hk⟩
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [← hpow_eq k] using hk⟩
  exact ⟨hnot_sc, hmem_iff, houtside⟩

/-- Multiplying a permutation by a transposition of two distinct elements in the same cycle
increases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hne : a ≠ b) (hsc : f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) = permOrbitCount f + 1 := by
  classical
  let f' := Equiv.swap a b * f
  obtain ⟨hnot_sc, hmem, hout⟩ := swap_mul_split_orbits hne hsc
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let Q' := Quotient (Equiv.Perm.SameCycle.setoid f')
  have _ : Finite Q := Quotient.finite _
  have _ : Finite Q' := Quotient.finite _
  let mapQ : Q → Q' := Quotient.lift
    (fun x ↦ if f.SameCycle a x then (⟦a⟧ : Q') else (⟦x⟧ : Q'))
    (fun x y hxy ↦ by
      by_cases hx : f.SameCycle a x
      · have hy : f.SameCycle a y := hx.trans hxy
        simp [hx, hy]
      · have hy : ¬ f.SameCycle a y := fun hy ↦ hx (hy.trans hxy.symm)
        simp only [hx, hy, ↓reduceIte]
        exact Quotient.sound ((hout x y hx).mpr hxy))
  let ι : Q ⊕ Unit → Q' := Sum.elim mapQ (fun _ ↦ ⟦b⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
        simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk] at hxy
        by_cases hx : f.SameCycle a x <;> by_cases hy : f.SameCycle a y
        · exact congrArg Sum.inl (Quotient.sound (hx.symm.trans hy))
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hy ((hmem y).mpr (Or.inl (Quotient.exact hxy)))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hx ((hmem x).mpr (Or.inl (Quotient.exact hxy).symm))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact congrArg Sum.inl (Quotient.sound ((hout x y hx).mp (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hx
        by_cases hax : f.SameCycle a x
        · simp only [hax, ↓reduceIte] at hx
          exact (hnot_sc (Quotient.exact hx)).elim
        · simp only [hax, ↓reduceIte] at hx
          exact (hax ((hmem x).mpr (Or.inr (Quotient.exact hx).symm))).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hy
        by_cases hay : f.SameCycle a y
        · simp only [hay, ↓reduceIte] at hy
          exact (hnot_sc (Quotient.exact hy).symm).elim
        · simp only [hay, ↓reduceIte] at hy
          exact (hay ((hmem y).mpr (Or.inr (Quotient.exact hy)))).elim
      · rfl
    · intro q'
      refine Quotient.inductionOn q' fun x ↦ ?_
      by_cases hax : f.SameCycle a x
      · rcases (hmem x).mp hax with h1 | h2
        · exact ⟨Sum.inl ⟦a⟧, by
            simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk, Equiv.Perm.SameCycle.rfl,
              ↓reduceIte]
            exact Quotient.sound h1⟩
        · exact ⟨Sum.inr (), Quotient.sound h2⟩
      · exact ⟨Sum.inl ⟦x⟧, by simp [ι, mapQ, hax]⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Multiplying a permutation by a transposition of two elements in different cycles merges those
two cycles and decreases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_not_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hnot : ¬ f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) + 1 = permOrbitCount f ∧
      (Equiv.swap a b * f).SameCycle a b := by
  classical
  have hne : a ≠ b := fun h ↦ hnot (h ▸ Equiv.Perm.SameCycle.rfl)
  let g := Equiv.swap a b * f
  have hfg : Equiv.swap a b * g = f := by
    simp [g, ← mul_assoc]
  have hgab : g.SameCycle a b := by
    have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) a = a := by
      have hord : 0 < orderOf f := orderOf_pos f
      exact ⟨orderOf f, hord, by rw [pow_orderOf_eq_one]; rfl⟩
    let L := Nat.find hex
    obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
    have hstep : ∀ k, k < L → (g ^ k) a = (f ^ k) a := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hfk : f ((f ^ k) a) = (f ^ (k + 1)) a := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) a)) = (f ^ (k + 1)) a
        rw [hfk]
        have hna : (f ^ (k + 1)) a ≠ a := fun h ↦ Nat.find_min hex hkL ⟨Nat.succ_pos k, h⟩
        have hnb : (f ^ (k + 1)) a ≠ b := fun h ↦
          hnot ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    refine ⟨(L : ℤ), ?_⟩
    cases hL : L with
    | zero => omega
    | succ L' =>
      change (g ^ (L' + 1)) a = b
      rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (by omega)]
      have hfk : f ((f ^ L') a) = (f ^ (L' + 1)) a := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      change Equiv.swap a b (f ((f ^ L') a)) = b
      rw [hfk, ← hL, hL_eq, Equiv.swap_apply_left]
  have hcnt := permOrbitCount_swap_mul_of_sameCycle hne hgab
  rw [hfg] at hcnt
  exact ⟨hcnt.symm, hgab⟩

end PermOrbitCount

/-! ### 2. Combinatorial Rotation Systems on Simple Graphs -/

section RotationSchemeDefs

variable {V W : Type*}

@[simp] lemma dartSymmPerm_symm (G : SimpleGraph V) :
    (dartSymmPerm G).symm = dartSymmPerm G := rfl

/-- A *combinatorial rotation system* on a simple graph `G` is a permutation `rot` of `G.Dart`
preserving source vertices and acting transitively on the outgoing darts at every vertex. -/
@[ext]
structure RotationScheme (G : SimpleGraph V) where
  /-- Cyclic permutation of outgoing darts at each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the source vertex of every dart. -/
  fst_rot : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- `rot` acts transitively on outgoing darts with the same source vertex. -/
  sameCycle_of_fst_eq : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂

/-- The facial permutation `φ = rot ∘ symm` of a rotation system `R`:
`φ (u → v) = rot (v → u)`, so consecutive darts in a `φ`-orbit satisfy `(φ d).fst = d.snd`. -/
def RotationScheme.facePerm {G : SimpleGraph V} (R : G.RotationScheme) : Equiv.Perm G.Dart :=
  R.rot * dartSymmPerm G

@[simp] lemma RotationScheme.facePerm_apply {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.facePerm d = R.rot d.symm := rfl

lemma RotationScheme.fst_facePerm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.facePerm d).fst = d.snd := R.fst_rot d.symm

@[simp] lemma RotationScheme.fst_rot_symm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.rot.symm d).fst = d.fst := by
  have h := R.fst_rot (R.rot.symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Global reversal `R.rev` of a rotation system (inverting the cyclic order at every vertex). -/
def RotationScheme.rev {G : SimpleGraph V} (R : G.RotationScheme) : G.RotationScheme where
  rot := R.rot⁻¹
  fst_rot d := R.fst_rot_symm d
  sameCycle_of_fst_eq h := Equiv.Perm.sameCycle_inv.mpr (R.sameCycle_of_fst_eq h)

@[simp] lemma RotationScheme.rev_rot {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rot = R.rot⁻¹ := rfl

@[simp] lemma RotationScheme.rev_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rev = R := by
  apply RotationScheme.ext
  exact inv_inv R.rot

/-- Graph isomorphism induced by equality of graphs on the same vertex type. -/
def isoOfEq {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

/-- Dart equivalence induced by a graph isomorphism. -/
def Iso.dartEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (by simp)
  right_inv d := Dart.ext _ _ (by simp)

@[simp] lemma Iso.dartEquiv_fst {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).fst = e d.fst := rfl

@[simp] lemma Iso.dartEquiv_snd {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).snd = e d.snd := rfl

@[simp] lemma Iso.dartEquiv_symm_dart {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : G.Dart) : (e.dartEquiv d).symm = e.dartEquiv d.symm := rfl

/-- Pushforward of a rotation system along a graph isomorphism. -/
def Iso.mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : H.RotationScheme where
  rot := e.dartEquiv.permCongr R.rot
  fst_rot d := by
    simp only [Equiv.permCongr_apply, Iso.dartEquiv_fst, R.fst_rot]
    exact e.apply_symm_apply d.fst
  sameCycle_of_fst_eq {d₁ d₂} h := by
    have h1 : (e.dartEquiv.symm d₁).fst = (e.dartEquiv.symm d₂).fst := by
      change e.symm d₁.fst = e.symm d₂.fst; rw [h]
    obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq h1
    refine ⟨k, ?_⟩
    have hpow : (e.dartEquiv.permCongr R.rot) ^ k = e.dartEquiv.permCongr (R.rot ^ k) :=
      (map_zpow (Equiv.permCongrHom e.dartEquiv) R.rot k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Face permutation commutes with `Iso.mapRotationScheme`. -/
lemma Iso.facePerm_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) :
    (e.mapRotationScheme R).facePerm = e.dartEquiv.permCongr R.facePerm := by
  apply Equiv.ext; intro d
  simp only [RotationScheme.facePerm_apply, Iso.mapRotationScheme, Equiv.permCongr_apply]
  have hs : e.dartEquiv.symm d.symm = (e.dartEquiv.symm d).symm := rfl
  rw [hs]

/-- Equivalence between darts of `G.deleteEdges {e}` and darts of `G` with `d.edge ≠ e`. -/
def deleteEdgeDartEquiv (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).Dart ≃ {d : G.Dart // d.edge ≠ e} where
  toFun d := ⟨⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩, (deleteEdges_adj.mp d.adj).2⟩
  invFun d := ⟨d.1.toProd, deleteEdges_adj.mpr ⟨d.1.adj, d.2⟩⟩
  left_inv _ := Dart.ext _ _ rfl
  right_inv _ := Subtype.ext (Dart.ext _ _ rfl)

@[simp] lemma deleteEdgeDartEquiv_fst (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.fst = d.fst := rfl

@[simp] lemma deleteEdgeDartEquiv_snd (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.snd = d.snd := rfl

/-- Removing a single element `x` from a permutation orbit `f` via `Equiv.swap x (f x) * f` fixes
`x` and preserves transitivity on the rest of `x`'s orbit (as well as every other orbit). -/
private lemma swap_apply_mul_orbit {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (x : α) :
    let f₁ := Equiv.swap x (f x) * f
    f₁ x = x ∧
    (∀ y, y ≠ x → f₁ y ≠ x) ∧
    (∀ y, f y ≠ x → y ≠ x → f₁ y = f y) ∧
    (∀ y z, y ≠ x → z ≠ x → f.SameCycle y z → f₁.SameCycle y z) := by
  intro f₁
  have hfix : f₁ x = x := by
    change Equiv.swap x (f x) (f x) = x; exact Equiv.swap_apply_right x (f x)
  have hne_x : ∀ y, y ≠ x → f₁ y ≠ x := fun y hy h ↦ hy (f₁.injective (h.trans hfix.symm))
  have hagree : ∀ y, f y ≠ x → y ≠ x → f₁ y = f y := by
    intro y hfy hy
    change Equiv.swap x (f x) (f y) = f y
    exact Equiv.swap_apply_of_ne_of_ne hfy (fun h ↦ hy (f.injective h))
  have hstep : ∀ y, y ≠ x → f y ≠ x → f₁.SameCycle y (f y) := by
    intro y hy hfy
    exact ⟨1, by simpa using hagree y hfy hy⟩
  have hjump : f x ≠ x → f₁.SameCycle (f⁻¹ x) (f x) := by
    intro hfx
    refine ⟨1, ?_⟩
    change Equiv.swap x (f x) (f (f.symm x)) = f x
    rw [f.apply_symm_apply, Equiv.swap_apply_left]
  refine ⟨hfix, hne_x, hagree, fun y z hy hz hyz ↦ ?_⟩
  have hnat_sc : ∀ k : ℕ, ∀ u, u ≠ x → (f ^ k) u ≠ x → f₁.SameCycle u ((f ^ k) u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hu hfk
      cases k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ m =>
        by_cases hprev : (f ^ m) u = x
        · have hfx : f x ≠ x := fun h ↦ hfk (by rw [pow_succ', Equiv.Perm.mul_apply, hprev, h])
          cases m with
          | zero => exact (hu hprev).elim
          | succ m' =>
            have hm' : (f ^ m') u ≠ x := fun h ↦ by
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [h] at hstep'
              exact hfx (hstep'.trans hprev)
            have hinv : (f ^ m') u = f⁻¹ x := by
              apply f.injective
              change f ((f ^ m') u) = f (f.symm x)
              rw [f.apply_symm_apply]
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [hstep']; exact hprev
            have h1 := ih m' (by omega) u hu hm'
            have h2 : f₁.SameCycle ((f ^ m') u) (f x) := hinv ▸ hjump hfx
            have h3 : (f ^ (m' + 1 + 1)) u = f x := by
              rw [pow_succ', Equiv.Perm.mul_apply, hprev]
            exact h3 ▸ h1.trans h2
        · have hstep' : f ((f ^ m) u) = (f ^ (m + 1)) u := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep' ▸ (ih m (by omega) u hu hprev).trans (hstep _ hprev (hstep'.symm ▸ hfk))
  rcases hyz with ⟨k, rfl⟩
  cases k with
  | ofNat n => exact hnat_sc n y hy hz
  | negSucc n =>
    have hpos : (f ^ (n + 1)) ((f ^ Int.negSucc n) y) = y := by
      change (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ (-(n + 1 : ℤ))) y) = y
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
    have hsc := (hnat_sc (n + 1) ((f ^ Int.negSucc n) y) hz (hpos.symm ▸ hy)).symm
    rwa [hpos] at hsc

/-- Raw ambient rotation permutation obtained from `R` by detaching dart `d₁` and `d₁.symm`. -/
noncomputable def deleteEdgeAmbientRot [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : Equiv.Perm G.Dart :=
  Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.rot)

lemma deleteEdgeAmbientRot_props [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let r₂ := deleteEdgeAmbientRot R d₁
    r₂ d₁ = d₁ ∧ r₂ d₁.symm = d₁.symm ∧
    (∀ d : G.Dart, (r₂ d).fst = d.fst) ∧
    (∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    (∀ {x y : G.Dart}, x.edge ≠ d₁.edge → y.edge ≠ d₁.edge → x.fst = y.fst →
      r₂.SameCycle x y) := by
  intro r₂
  let r₁ := Equiv.swap d₁ (R.rot d₁) * R.rot
  have h1 := swap_apply_mul_orbit R.rot d₁
  have h2 := swap_apply_mul_orbit r₁ d₁.symm
  have hne_symm : d₁.symm ≠ d₁ := d₁.symm_ne
  have hfst_ne : d₁.symm.fst ≠ d₁.fst := d₁.snd_ne_fst
  have hr₁_symm : r₁ d₁.symm = R.rot d₁.symm := by
    apply h1.2.2.1 d₁.symm
    · intro h; exact hfst_ne ((R.fst_rot d₁.symm).symm.trans (congrArg (fun d : G.Dart ↦ d.fst) h))
    · exact hne_symm
  have hr₂_eq : r₂ = Equiv.swap d₁.symm (r₁ d₁.symm) * r₁ := by
    simp only [r₂, deleteEdgeAmbientRot, r₁, hr₁_symm]
  have hr₂_d₁ : r₂ d₁ = d₁ := by
    rw [hr₂_eq]
    have hne1 : r₁ d₁ ≠ d₁.symm := by rw [h1.1]; exact hne_symm.symm
    have := h2.2.2.1 d₁ hne1 hne_symm.symm
    rw [this, h1.1]
  have hr₂_d₂ : r₂ d₁.symm = d₁.symm := by
    rw [hr₂_eq]; exact h2.1
  have hfst_r₁ : ∀ d : G.Dart, (r₁ d).fst = d.fst := by
    intro d
    change (Equiv.swap d₁ (R.rot d₁) (R.rot d)).fst = d.fst
    by_cases h : R.rot d = d₁
    · rw [h, Equiv.swap_apply_left]
      exact (R.fst_rot d₁).trans ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (R.fst_rot d))
    · by_cases h' : R.rot d = R.rot d₁
      · rw [h', Equiv.swap_apply_right]
        exact (R.fst_rot d₁).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (R.fst_rot d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact R.fst_rot d
  have hfst_r₂ : ∀ d : G.Dart, (r₂ d).fst = d.fst := by
    intro d; rw [hr₂_eq]
    change (Equiv.swap d₁.symm (r₁ d₁.symm) (r₁ d)).fst = d.fst
    by_cases h : r₁ d = d₁.symm
    · rw [h, Equiv.swap_apply_left]
      exact (hfst_r₁ d₁.symm).trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (hfst_r₁ d))
    · by_cases h' : r₁ d = r₁ d₁.symm
      · rw [h', Equiv.swap_apply_right]
        exact (hfst_r₁ d₁.symm).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (hfst_r₁ d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hfst_r₁ d
  have hpres : ∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := by
    intro d
    simp only [ne_eq, dart_edge_eq_iff, not_or]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (h ▸ hr₂_d₁), fun h ↦ hb (h ▸ hr₂_d₂)⟩,
      fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (r₂.injective (h.trans hr₂_d₁.symm)),
        fun h ↦ hb (r₂.injective (h.trans hr₂_d₂.symm))⟩⟩
  refine ⟨hr₂_d₁, hr₂_d₂, hfst_r₂, hpres, fun {x y} hx hy hfst ↦ ?_⟩
  have hx' : x ≠ d₁ ∧ x ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff x d₁).mpr hx)
  have hy' : y ≠ d₁ ∧ y ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff y d₁).mpr hy)
  have hsc₁ : r₁.SameCycle x y := h1.2.2.2 x y hx'.1 hy'.1 (R.sameCycle_of_fst_eq hfst)
  rw [hr₂_eq]
  exact h2.2.2.2 x y hx'.2 hy'.2 hsc₁

/-- Rotation system induced on `G.deleteEdges {d₁.edge}` by detaching the dart `d₁` and `d₁.symm`.
-/
noncomputable def RotationScheme.deleteEdgeDart {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : (G.deleteEdges {d₁.edge}).RotationScheme := by
  classical
  let hP := deleteEdgeAmbientRot_props R d₁
  let subPerm : Equiv.Perm {d : G.Dart // d.edge ≠ d₁.edge} :=
    (deleteEdgeAmbientRot R d₁).subtypePerm hP.2.2.2.1
  let e := deleteEdgeDartEquiv G d₁.edge
  refine ⟨e.symm.permCongr subPerm, fun d ↦ ?_, fun {x y} hfst ↦ ?_⟩
  · change (deleteEdgeAmbientRot R d₁ (e d).1).fst = d.fst
    exact hP.2.2.1 (e d).1
  · have hsc := hP.2.2.2.2 (e x).2 (e y).2 hfst
    have hscSub : subPerm.SameCycle (e x) (e y) := Equiv.Perm.sameCycle_subtypePerm.mpr hsc
    obtain ⟨k, hk⟩ := hscSub
    refine ⟨k, ?_⟩
    have hpow : (e.symm.permCongr subPerm) ^ k = e.symm.permCongr (subPerm ^ k) :=
      (map_zpow (Equiv.permCongrHom e.symm) subPerm k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Rotation system induced on `G.deleteEdges {e}` for an arbitrary pair `e : Sym2 V`. -/
noncomputable def RotationScheme.deleteEdge {G : SimpleGraph V}
    (R : G.RotationScheme) (e : Sym2 V) : (G.deleteEdges {e}).RotationScheme := by
  classical
  by_cases he : ∃ d : G.Dart, d.edge = e
  · let d₁ := he.choose
    have hd₁ : d₁.edge = e := he.choose_spec
    exact (isoOfEq (by rw [hd₁])).mapRotationScheme (R.deleteEdgeDart d₁)
  · have hEq : G = G.deleteEdges {e} := by
      ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
      intro hadj hse; exact he ⟨⟨(u, v), hadj⟩, hse⟩
    exact (isoOfEq hEq).mapRotationScheme R

/-- Face permutation of `R.deleteEdgeDart d₁` matches the restriction of the ambient face
permutation `swap d₁.symm (R.rot d₁.symm) * swap d₁ (R.rot d₁) * R.facePerm`. -/
lemma RotationScheme.facePerm_deleteEdgeDart_eq [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let φ₂ : Equiv.Perm G.Dart :=
      Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.facePerm)
    (∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    φ₂ d₁ = d₁.symm ∧ φ₂ d₁.symm = d₁ ∧
    (R.deleteEdgeDart d₁).facePerm =
      (deleteEdgeDartEquiv G d₁.edge).symm.permCongr
        (φ₂.subtypePerm (by
          intro d
          have hP := deleteEdgeAmbientRot_props R d₁
          have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
            simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
          rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm])) := by
  intro φ₂
  have hP := deleteEdgeAmbientRot_props R d₁
  have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
    simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
  have hpres : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := fun d ↦ by
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm]
  refine ⟨hpres, ?_, ?_, ?_⟩
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]; exact hP.2.1
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]; exact hP.1
  · apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm_apply, RotationScheme.deleteEdgeDart, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
    apply Dart.ext
    change (@deleteEdgeAmbientRot V (Classical.decEq V) G R d₁
        (deleteEdgeDartEquiv G d₁.edge d.symm).1).toProd =
      (φ₂ (deleteEdgeDartEquiv G d₁.edge d).1).toProd
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]
    have hdec : @deleteEdgeAmbientRot V (Classical.decEq V) G R d₁ =
        deleteEdgeAmbientRot R d₁ := by
      congr 1; exact Subsingleton.elim _ _
    rw [hdec]
    rfl

end RotationSchemeDefs

/-! ### 3. Finite Euler Characteristic and Edge-Deletion Identities -/

section EulerCharacteristic

variable {V W : Type*}

/-- Number of isolated vertices (degree `0`) of `G`. -/
noncomputable def isoCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ∀ w, ¬ G.Adj v w}

/-- Number of connected components of `G`. -/
noncomputable def compCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Total face count of `(G, R)`: number of `facePerm`-orbits plus isolated vertices. -/
noncomputable def RotationScheme.faceCount {G : SimpleGraph V} (R : G.RotationScheme) : ℕ :=
  permOrbitCount R.facePerm + isoCount G

/-- Euler characteristic `χ(G, R) = |V| - |E| + F(G, R)` of a rotation system on a finite graph. -/
noncomputable def RotationScheme.eulerChar {G : SimpleGraph V} (R : G.RotationScheme) : ℤ :=
  (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ)

/-- A rotation system `R` on a finite graph `G` is a *genus-0 planar map* (`R.IsPlanarMap`) if
`χ(G, R) = 2 * compCount G`. -/
def RotationScheme.IsPlanarMap {G : SimpleGraph V} (R : G.RotationScheme) : Prop :=
  R.eulerChar = 2 * (compCount G : ℤ)

lemma isPlanarMap_iff {G : SimpleGraph V} (R : G.RotationScheme) :
    R.IsPlanarMap ↔ R.eulerChar = 2 * (compCount G : ℤ) := Iff.rfl

/-- Graph isomorphism invariance of `isoCount`, `compCount`, `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem Iso.isoCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isoCount G = isoCount H := by
  unfold isoCount
  refine Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun w h ↦ hv (e.symm w) (by
        have := e.symm.map_adj_iff.mpr h; rwa [e.symm_apply_apply] at this)⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun v h ↦ hw (e v) (by
        have := e.map_adj_iff.mpr h; rwa [e.apply_symm_apply] at this)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

theorem Iso.compCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    compCount G = compCount H := by
  unfold compCount
  refine Nat.card_congr
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk]
      right_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk] }

theorem Iso.faceCount_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  rw [e.facePerm_mapRotationScheme, permOrbitCount_congr, e.isoCount_eq]

theorem Iso.eulerChar_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).eulerChar = R.eulerChar := by
  unfold RotationScheme.eulerChar
  have hV : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  have hE : Nat.card H.edgeSet = Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e.symm s, by
          induction s using Sym2.ind with | _ x y => exact e.symm.map_adj_iff.mpr hs⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e s, by
          induction s using Sym2.ind with | _ x y => exact e.map_adj_iff.mpr hs⟩
        left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp) }
  rw [hV, hE, e.faceCount_mapRotationScheme]

theorem Iso.isPlanarMap_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {R : G.RotationScheme} : (e.mapRotationScheme R).IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, e.eulerChar_mapRotationScheme, e.compCount_eq]

/-- Reversing a rotation system preserves `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem RotationScheme.faceCount_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  congr 1
  have hconj : R.rev.facePerm = (dartSymmPerm G).permCongr R.facePerm⁻¹ := by
    apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm, RotationScheme.rev_rot, Equiv.permCongr_apply,
      Equiv.Perm.mul_apply, dartSymmPerm_apply, dartSymmPerm_symm, mul_inv_rev]
    have hinv : (dartSymmPerm G)⁻¹ = dartSymmPerm G := rfl
    rw [hinv]; rfl
  rw [hconj, permOrbitCount_congr]
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.map' id fun _ _ h ↦ Equiv.Perm.sameCycle_inv.mp h) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    exact Quotient.inductionOn₂ q₁ q₂
      (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h))) hq
  · intro q; exact Quotient.inductionOn q fun x ↦ ⟨⟦x⟧, rfl⟩

theorem RotationScheme.isPlanarMap_rev {G : SimpleGraph V} {R : G.RotationScheme} :
    R.rev.IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, RotationScheme.eulerChar, R.faceCount_rev]

/-- On the empty graph `⊥`, every rotation system has `χ = 2 |V| = 2 c(⊥)` and is planar. -/
theorem isPlanarMap_bot (R : (⊥ : SimpleGraph V).RotationScheme) :
    R.IsPlanarMap := by
  classical
  have hD : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d ↦ d.adj⟩
  have hE : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with | _ x y => exact hs⟩
  have hOrb : permOrbitCount R.facePerm = 0 := by
    unfold permOrbitCount
    have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)) :=
      ⟨fun q ↦ Quotient.inductionOn q hD.false⟩
    exact Nat.card_of_isEmpty
  have hIso : isoCount (⊥ : SimpleGraph V) = Nat.card V :=
    Nat.card_congr ⟨Subtype.val, fun v ↦ ⟨v, fun _ h ↦ h⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hComp : compCount (⊥ : SimpleGraph V) = Nat.card V := by
    unfold compCount
    refine (Nat.card_congr (Equiv.ofBijective (fun v ↦ (⊥ : SimpleGraph V).connectedComponentMk v)
      ⟨?_, ?_⟩)).symm
    · intro u v h
      obtain ⟨p⟩ := ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c; exact ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) c
  have hE0 : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := Nat.card_of_isEmpty
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hOrb, zero_add, hIso,
    hComp, hE0]
  omega

/-- Exact change in `isoCount` when deleting an edge `d₁.edge`: increases by `1` for each endpoint
whose degree in `G` was `1` (equivalently `R.rot d₁ = d₁` or `R.rot d₁.symm = d₁.symm`). -/
private lemma isoCount_deleteEdgeDart [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    isoCount (G.deleteEdges {d₁.edge}) =
      isoCount G + (if R.rot d₁ = d₁ then 1 else 0) +
        (if R.rot d₁.symm = d₁.symm then 1 else 0) := by
  classical
  have hiso_iff : ∀ v : V, (∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w) ↔
      (∀ w, ¬ G.Adj v w) ∨ (v = d₁.fst ∧ R.rot d₁ = d₁) ∨
        (v = d₁.snd ∧ R.rot d₁.symm = d₁.symm) := by
    intro v; constructor
    · intro hv
      by_cases hG : ∀ w, ¬ G.Adj v w
      · exact Or.inl hG
      · push Not at hG; obtain ⟨w, hvw⟩ := hG
        have hse : s(v, w) = d₁.edge := by
          by_contra hne; exact hv w (deleteEdges_adj.mpr ⟨hvw, hne⟩)
        have hmem : v = d₁.fst ∨ v = d₁.snd := by
          rcases Sym2.eq_iff.mp hse with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hmem with rfl | rfl
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁).snd = d₁.snd := by
            by_contra hne
            have hse' : s(d₁.fst, (R.rot d₁).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hne h2
              · exact d₁.fst_ne_snd h1
            exact hv (R.rot d₁).snd
              (deleteEdges_adj.mpr ⟨(R.fst_rot d₁) ▸ (R.rot d₁).adj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁) hwd)
        · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁.symm).snd = d₁.fst := by
            by_contra hne
            have hse' : s(d₁.snd, (R.rot d₁.symm).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact d₁.snd_ne_fst h1
              · exact hne h2
            have hadj : G.Adj d₁.snd (R.rot d₁.symm).snd := by
              have hfst : (R.rot d₁.symm).fst = d₁.snd := R.fst_rot d₁.symm
              rw [← hfst]; exact (R.rot d₁.symm).adj
            exact hv (R.rot d₁.symm).snd (deleteEdges_adj.mpr ⟨hadj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁.symm) hwd)
    · rintro (hG | ⟨rfl, hfix⟩ | ⟨rfl, hfix⟩) w hdel
      · exact hG w (deleteEdges_adj.mp hdel).1
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁) (d₂ := ⟨(d₁.fst, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne (congrArg Dart.edge heq.symm)
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁.symm) (d₂ := ⟨(d₁.snd, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne ((congrArg Dart.edge heq.symm).trans d₁.edge_symm)
  let S0 : Set V := {v | ∀ w, ¬ G.Adj v w}
  let S1 : Set V := {v | v = d₁.fst ∧ R.rot d₁ = d₁}
  let S2 : Set V := {v | v = d₁.snd ∧ R.rot d₁.symm = d₁.symm}
  have hU : {v : V | ∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w} = (S0 ∪ S1) ∪ S2 := by
    ext v; simp only [S0, S1, S2, Set.mem_union, Set.mem_ofPred_eq, hiso_iff]; tauto
  have hdisj01 : Disjoint S0 S1 :=
    Set.disjoint_left.mpr fun v hv0 hv1 ↦ hv0 d₁.snd (hv1.1.symm ▸ d₁.adj)
  have hdisj012 : Disjoint (S0 ∪ S1) S2 :=
    Set.disjoint_left.mpr fun v hv hv2 ↦
      hv.elim (fun h0 ↦ h0 d₁.fst (hv2.1.symm ▸ d₁.adj.symm))
        (fun h1 ↦ d₁.snd_ne_fst (hv2.1.symm.trans h1.1))
  have hfin0 : S0.Finite := Set.toFinite _
  have hfin1 : S1.Finite := Set.toFinite _
  have hfin2 : S2.Finite := Set.toFinite _
  have hc1 : S1.ncard = if R.rot d₁ = d₁ then 1 else 0 := by
    by_cases h : R.rot d₁ = d₁
    · have hS1 : S1 = {d₁.fst} := by ext v; simp [S1, h]
      simp [hS1, h]
    · have hS1 : S1 = ∅ := by ext v; simp [S1, h]
      simp [hS1, h]
  have hc2 : S2.ncard = if R.rot d₁.symm = d₁.symm then 1 else 0 := by
    by_cases h : R.rot d₁.symm = d₁.symm
    · have hS2 : S2 = {d₁.snd} := by ext v; simp [S2, h]
      simp [hS2, h]
    · have hS2 : S2 = ∅ := by ext v; simp [S2, h]
      simp [hS2, h]
  have hcard_eq : ∀ P : V → Prop, Nat.card {v : V // P v} = ({v : V | P v} : Set V).ncard :=
    fun _ ↦ (Set.ncard_def _).symm
  unfold isoCount
  rw [hcard_eq, hcard_eq, hU, Set.ncard_union_eq hdisj012 (hfin0.union hfin1) hfin2,
    Set.ncard_union_eq hdisj01 hfin0 hfin1, hc1, hc2]

/-- Exact face-count change when deleting an edge `d₁.edge` from `(G, R)`:
deleting an edge whose two darts lie in the same face increases `faceCount` by `1`;
deleting an edge whose two darts lie in distinct faces decreases `faceCount` by `1`. -/
theorem RotationScheme.faceCount_deleteEdgeDart [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    (R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount = R.faceCount + 1) ∧
    (¬ R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount + 1 = R.faceCount) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let φ := R.facePerm
  let φ₁ := Equiv.swap d₁ (R.rot d₁) * φ
  let φ₂ := Equiv.swap d₁.symm (R.rot d₁.symm) * φ₁
  have hF := R.facePerm_deleteEdgeDart_eq d₁
  have hS : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := hF.1
  have hS_eq : {d : G.Dart | d.edge ≠ d₁.edge} = ({d₁, d₁.symm} : Set G.Dart)ᶜ := by
    ext d; simp [dart_edge_eq_iff, not_or]
  have horb₂ : permOrbitCount φ₂ = permOrbitCount (R.deleteEdgeDart d₁).facePerm + 1 := by
    rw [hF.2.2.2, permOrbitCount_congr]
    exact permOrbitCount_add_twoCycle φ₂ hS hF.2.1 hF.2.2.1 hS_eq
  have hφd₂ : φ d₁.symm = R.rot d₁ := by
    simp [φ, RotationScheme.facePerm_apply]
  have hφd₁ : φ d₁ = R.rot d₁.symm := rfl
  have hφ₁_d₂ : φ₁ d₁.symm = d₁ := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁.symm) = d₁
    rw [hφd₂, Equiv.swap_apply_right]
  have hφ₁_d₁ : φ₁ d₁ = R.rot d₁.symm := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁) = R.rot d₁.symm
    rw [hφd₁]
    have h1 : R.rot d₁.symm ≠ d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))
    have h2 : R.rot d₁.symm ≠ R.rot d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).trans (R.fst_rot d₁)))
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hstep2 : permOrbitCount φ₂ + (if R.rot d₁.symm = d₁.symm then 1 else 0) =
      permOrbitCount φ₁ + 1 := by
    by_cases h2 : R.rot d₁.symm = d₁.symm
    · have hsw : Equiv.swap d₁.symm (R.rot d₁.symm) = 1 := by rw [h2, Equiv.swap_self]; rfl
      have hφ₂_eq : φ₂ = φ₁ := by simp only [φ₂, hsw, one_mul]
      simp [h2, hφ₂_eq]
    · have hsc2 : φ₁.SameCycle d₁.symm (R.rot d₁.symm) :=
        ⟨2, by change φ₁ (φ₁ d₁.symm) = R.rot d₁.symm; rw [hφ₁_d₂, hφ₁_d₁]⟩
      have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h2) hsc2
      simp only [h2, ↓reduceIte, add_zero]
      exact hc
  have hiso := isoCount_deleteEdgeDart R d₁
  have hsc_rot : φ.SameCycle d₁ (R.rot d₁) ↔ φ.SameCycle d₁ d₁.symm := by
    rw [← hφd₂, Equiv.Perm.sameCycle_apply_right]
  constructor
  · intro hsc
    have hstep1 : permOrbitCount φ₁ + (if R.rot d₁ = d₁ then 1 else 0) = permOrbitCount φ + 1 := by
      by_cases h1 : R.rot d₁ = d₁
      · have hsw : Equiv.swap d₁ (R.rot d₁) = 1 := by rw [h1, Equiv.swap_self]; rfl
        have hφ₁_eq : φ₁ = φ := by simp only [φ₁, hsw, one_mul]
        simp [h1, hφ₁_eq]
      · have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h1) (hsc_rot.mpr hsc)
        simp only [h1, ↓reduceIte, add_zero]
        exact hc
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    omega
  · intro hnot
    have h1 : R.rot d₁ ≠ d₁ := fun h ↦ hnot (by
      have hφ_eq : φ d₁.symm = d₁ := hφd₂.trans h
      exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hφ_eq⟩)
    have hstep1 : permOrbitCount φ₁ + 1 = permOrbitCount φ :=
      (permOrbitCount_swap_mul_of_not_sameCycle (mt hsc_rot.mp hnot)).1
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    simp only [h1, ↓reduceIte, add_zero] at hiso
    omega

/-- Number of edges decreases by `1` when deleting an existing edge `d₁.edge`. -/
lemma card_edgeSet_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    Nat.card (G.deleteEdges {d₁.edge}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite _
  have hsub : (G.deleteEdges {d₁.edge}).edgeSet = G.edgeSet \ {d₁.edge} := by
    ext e; simp [edgeSet_deleteEdges]
  have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
  rw [hcard, hcard, hsub]
  exact Set.ncard_sdiff_singleton_add_one d₁.edge_mem hfin

/-- Exact change in `compCount` when deleting an edge `d₁.edge`:
stays unchanged if `d₁.fst` and `d₁.snd` remain reachable in `G \ {d₁.edge}`, and increases by `1`
otherwise. -/
theorem compCount_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    ((G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G) ∧
    (¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G + 1) := by
  classical
  let G' := G.deleteEdges {d₁.edge}
  let ι : G' →g G := Hom.ofLE (deleteEdges_le {d₁.edge})
  let π : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map ι
  have hsurj : Function.Surjective π := fun c ↦
    ConnectedComponent.ind (fun v ↦ ⟨G'.connectedComponentMk v, rfl⟩) c
  have hwalk_split : ∀ {x y : V} (p : G.Walk x y),
      G'.Reachable x y ∨
      ((G'.Reachable x d₁.fst ∨ G'.Reachable x d₁.snd) ∧
        (G'.Reachable y d₁.fst ∨ G'.Reachable y d₁.snd)) := by
    intro x y p
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons a b c hab rest ih =>
      by_cases he : s(a, b) = d₁.edge
      · have hab_mem : (a = d₁.fst ∧ b = d₁.snd) ∨ (a = d₁.snd ∧ b = d₁.fst) :=
          Sym2.eq_iff.mp he
        have ha : G'.Reachable a d₁.fst ∨ G'.Reachable a d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inl (h.1 ▸ Reachable.rfl))
            (fun h ↦ Or.inr (h.1 ▸ Reachable.rfl))
        have hb : G'.Reachable b d₁.fst ∨ G'.Reachable b d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inr (h.2 ▸ Reachable.rfl))
            (fun h ↦ Or.inl (h.2 ▸ Reachable.rfl))
        rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb.imp (fun h ↦ hbc.symm.trans h) (fun h ↦ hbc.symm.trans h)⟩
        · exact Or.inr ⟨ha, hc⟩
      · have hab' : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, he⟩
        rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl (hab'.reachable.trans hbc)
        · exact Or.inr ⟨hb.imp (fun h ↦ hab'.reachable.trans h)
            (fun h ↦ hab'.reachable.trans h), hc⟩
  constructor
  · intro hreach
    have hinj : Function.Injective π := by
      intro c₁ c₂ h
      refine ConnectedComponent.ind (fun x ↦ ConnectedComponent.ind (fun y hxy ↦ ?_) c₂) c₁ h
      obtain ⟨p⟩ := ConnectedComponent.exact hxy
      apply ConnectedComponent.sound
      rcases hwalk_split p with hxy' | ⟨hx, hy⟩
      · exact hxy'
      · rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exact hx1.trans hy1.symm
        · exact hx1.trans (hreach.trans hy2.symm)
        · exact hx2.trans (hreach.symm.trans hy1.symm)
        · exact hx2.trans hy2.symm
    exact Nat.card_congr (Equiv.ofBijective π ⟨hinj, hsurj⟩)
  · intro hnot
    have _ : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    have _ : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk Quot.exists_rep
    let c₀ : G.ConnectedComponent := G.connectedComponentMk d₁.fst
    let c₁' : G'.ConnectedComponent := G'.connectedComponentMk d₁.fst
    let c₂' : G'.ConnectedComponent := G'.connectedComponentMk d₁.snd
    have hc₁₂' : c₁' ≠ c₂' := fun h ↦ hnot (ConnectedComponent.exact h)
    have hπ₁ : π c₁' = c₀ := rfl
    have hπ₂ : π c₂' = c₀ := ConnectedComponent.sound d₁.adj.symm.reachable
    let f : G.ConnectedComponent ⊕ Unit → G'.ConnectedComponent := Sum.elim
      (fun c ↦ if c = c₀ then c₁' else (hsurj c).choose) (fun _ ↦ c₂')
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (a | ⟨⟩) (b | ⟨⟩) h
        · dsimp only [f, Sum.elim_inl] at h
          by_cases ha : a = c₀ <;> by_cases hb : b = c₀
          · exact congrArg Sum.inl (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj b).choose_spec] at this
            exact (hb this.symm).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj a).choose_spec] at this
            exact (ha this).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, (hsurj b).choose_spec] at this
            exact congrArg Sum.inl this
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases ha : a = c₀
          · simp only [ha, ↓reduceIte] at h; exact (hc₁₂' h).elim
          · simp only [ha, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, hπ₂] at this
            exact (ha this).elim
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases hb : b = c₀
          · simp only [hb, ↓reduceIte] at h; exact (hc₁₂' h.symm).elim
          · simp only [hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj b).choose_spec, hπ₂] at this
            exact (hb this.symm).elim
        · rfl
      · intro c'
        by_cases hπc : π c' = c₀
        · refine ConnectedComponent.ind (fun x hx ↦ ?_) c' hπc
          obtain ⟨p⟩ := ConnectedComponent.exact hx
          rcases hwalk_split p with hxd₁ | ⟨hx', _⟩
          · refine ⟨Sum.inl c₀, ?_⟩
            simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
            exact ConnectedComponent.sound hxd₁.symm
          · rcases hx' with hx1 | hx2
            · refine ⟨Sum.inl c₀, ?_⟩
              simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
              exact ConnectedComponent.sound hx1.symm
            · refine ⟨Sum.inr (), ?_⟩
              simp only [f, Sum.elim_inr, c₂']
              exact ConnectedComponent.sound hx2.symm
        · refine ⟨Sum.inl (π c'), ?_⟩
          dsimp only [f, Sum.elim_inl]
          simp only [hπc, ↓reduceIte]
          have hsame : π (hsurj (π c')).choose = π c' := (hsurj (π c')).choose_spec
          revert hπc hsame
          generalize (hsurj (π c')).choose = a'
          refine ConnectedComponent.ind
            (fun x ↦ ConnectedComponent.ind (fun y hnot0 hsame ↦ ?_) c') a'
          obtain ⟨p⟩ := ConnectedComponent.exact hsame
          rcases hwalk_split p with hxy' | ⟨_, hy⟩
          · exact ConnectedComponent.sound hxy'
          · exfalso; apply hnot0
            rcases hy with hy1 | hy2
            · exact ConnectedComponent.sound (hy1.map ι)
            · exact (ConnectedComponent.sound (hy2.map ι)).trans hπ₂
    have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
    exact hcard.symm

/-- If `d₁.edge` is a bridge of `G` (deleting it disconnects `d₁.fst` from `d₁.snd`), then both
darts `d₁` and `d₁.symm` lie in the same face of any rotation system `R`. -/
theorem RotationScheme.sameCycle_of_not_reachable_deleteEdge [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart)
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.facePerm.SameCycle d₁ d₁.symm := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  by_contra hnot
  have hex : ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) d₁ = d₁ :=
    ⟨orderOf R.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  let L := Nat.find hex
  obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      (G.deleteEdges {d₁.edge}).Reachable d₁.snd ((R.facePerm ^ k) d₁).fst := by
    intro k; induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkL
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_one, R.fst_facePerm]
      · have ih' := ih hkpos (Nat.le_of_succ_le hkL)
        let d := (R.facePerm ^ k) d₁
        have hd_ne₁ : d ≠ d₁ := fun h ↦ Nat.find_min hex (Nat.lt_of_succ_le hkL) ⟨hkpos, h⟩
        have hd_ne₂ : d ≠ d₁.symm := fun h ↦ hnot ⟨(k : ℤ), by simpa [d] using h⟩
        have hedge : d.edge ≠ d₁.edge :=
          mt (dart_edge_eq_iff d d₁).mp (not_or.mpr ⟨hd_ne₁, hd_ne₂⟩)
        have hadj : (G.deleteEdges {d₁.edge}).Adj d.fst d.snd :=
          deleteEdges_adj.mpr ⟨d.adj, hedge⟩
        have hfst : ((R.facePerm ^ (k + 1)) d₁).fst = d.snd := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm d
        rw [hfst]
        exact ih'.trans hadj.reachable
  have hdone := hreach L hL_pos le_rfl
  rw [hL_eq] at hdone
  exact hbr hdone.symm

/-- **Euler's inequality and parity for combinatorial rotation systems**:
for every finite simple graph `G` and rotation system `R`,
`χ(G, R) ≤ 2 * compCount G` and `2 ∣ (2 * compCount G - χ(G, R))`. -/
theorem RotationScheme.eulerChar_le_and_even [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) :
    R.eulerChar ≤ 2 * (compCount G : ℤ) ∧ Even (2 * (compCount G : ℤ) - R.eulerChar) := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme),
      Nat.card H.edgeSet = n →
      RH.eulerChar ≤ 2 * (compCount H : ℤ) ∧ Even (2 * (compCount H : ℤ) - RH.eulerChar) by
    exact this (Nat.card G.edgeSet) G R rfl
  intro n
  induction n with
  | zero =>
    intro H RH hE
    have hbot : H = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      intro hadj
      have hne : (H.edgeSet).Nonempty := ⟨s(u, v), hadj⟩
      have hpos : 0 < Nat.card H.edgeSet := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hbot
    have hp := isPlanarMap_bot RH
    rw [isPlanarMap_iff] at hp
    rw [hp]; exact ⟨le_rfl, by simp⟩
  | succ n ih =>
    intro H RH hE
    have hpos : 0 < Nat.card H.edgeSet := by omega
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    induction e using Sym2.ind with
    | _ u v =>
      let d₁ : H.Dart := ⟨(u, v), he⟩
      let H' := H.deleteEdges {d₁.edge}
      let RH' := RH.deleteEdgeDart d₁
      have hE_rel := card_edgeSet_deleteEdgeDart d₁
      have hE' : Nat.card H'.edgeSet = n := by dsimp only [H']; omega
      obtain ⟨hle', hev'⟩ := ih H' RH' hE'
      have hF := RH.faceCount_deleteEdgeDart d₁
      have hC := compCount_deleteEdgeDart d₁
      by_cases hreach : H'.Reachable d₁.fst d₁.snd
      · have hCeq : compCount H' = compCount H := hC.1 hreach
        by_cases hsc : RH.facePerm.SameCycle d₁ d₁.symm
        · have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              (2 * (compCount H' : ℤ) - RH'.eulerChar) + 2 := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]
          exact ⟨by omega, hev'.add ⟨1, by omega⟩⟩
        · have hFeq : RH'.faceCount + 1 = RH.faceCount := hF.2 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              2 * (compCount H' : ℤ) - RH'.eulerChar := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]; exact ⟨by omega, hev'⟩
      · have hCeq : compCount H' = compCount H + 1 := hC.2 hreach
        have hsc : RH.facePerm.SameCycle d₁ d₁.symm :=
          RH.sameCycle_of_not_reachable_deleteEdge d₁ hreach
        have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
        have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
            2 * (compCount H' : ℤ) - RH'.eulerChar := by
          dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
        rw [hdiff]; exact ⟨by omega, hev'⟩

/-- In a finite genus-0 planar map, deleting any edge yields a genus-0 planar map, and an edge's
two darts lie in the same face if and only if the edge is a bridge. -/
theorem RotationScheme.IsPlanarMap.deleteEdgeDart [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (d₁ : G.Dart) :
    (R.deleteEdgeDart d₁).IsPlanarMap ∧
      (R.facePerm.SameCycle d₁ d₁.symm ↔ ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) := by
  let G' := G.deleteEdges {d₁.edge}
  let R' := R.deleteEdgeDart d₁
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := R.faceCount_deleteEdgeDart d₁
  have hC := compCount_deleteEdgeDart d₁
  have hle' := R'.eulerChar_le_and_even.1
  rw [isPlanarMap_iff] at hP ⊢
  by_cases hreach : G'.Reachable d₁.fst d₁.snd
  · have hCeq := hC.1 hreach
    have hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm := by
      intro hsc
      have hFeq := hF.1 hsc
      dsimp only [G', R', RotationScheme.eulerChar] at hP hle' hE hCeq hFeq
      omega
    have hFeq := hF.2 hnot
    refine ⟨?_, ⟨fun h ↦ (hnot h).elim, fun h ↦ (h hreach).elim⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega
  · have hCeq := hC.2 hreach
    have hsc := R.sameCycle_of_not_reachable_deleteEdge d₁ hreach
    have hFeq := hF.1 hsc
    refine ⟨?_, ⟨fun _ ↦ hreach, fun _ ↦ hsc⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega

/-- Edge-deletion heredity for `RotationScheme.deleteEdge`. -/
theorem RotationScheme.IsPlanarMap.deleteEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (e : Sym2 V) : (R.deleteEdge e).IsPlanarMap := by
  classical
  unfold RotationScheme.deleteEdge
  split_ifs with he
  · rw [Iso.isPlanarMap_mapRotationScheme]
    exact (hP.deleteEdgeDart he.choose).1
  · rw [Iso.isPlanarMap_mapRotationScheme]; exact hP

/-- Spanning-subgraph heredity: if `H ≤ G` and `G` admits a genus-0 planar map `R`, then `H`
admits a genus-0 planar map obtained by deleting edges of `G \ H` one by one. -/
theorem RotationScheme.IsPlanarMap.exists_of_le [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    {R : G.RotationScheme} (hP : R.IsPlanarMap) :
    ∃ RH : H.RotationScheme, RH.IsPlanarMap := by
  classical
  suffices ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      H ≤ K → RK.IsPlanarMap → Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) = n →
      ∃ RH : H.RotationScheme, RH.IsPlanarMap by
    exact this _ G R hle hP rfl
  intro n
  induction n with
  | zero =>
    intro K RK hHK hPK hdiff
    have hEq : K = H := by
      ext u v; refine ⟨fun hadj ↦ ?_, fun hadj ↦ hHK hadj⟩
      by_contra hnot
      have hne : (K.edgeSet \ H.edgeSet).Nonempty := ⟨s(u, v), hadj, hnot⟩
      have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) :=
        Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hEq; exact ⟨RK, hPK⟩
  | succ n ih =>
    intro K RK hHK hPK hdiff
    have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) := by omega
    obtain ⟨⟨e, heK, heH⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hHK' : H ≤ K.deleteEdges {e} := fun u v huv ↦
      deleteEdges_adj.mpr ⟨hHK huv, fun heq ↦ heH (heq ▸ huv)⟩
    have hdiff' : Nat.card ((K.deleteEdges {e}).edgeSet \ H.edgeSet : Set (Sym2 V)) = n := by
      have hEq : (K.deleteEdges {e}).edgeSet \ H.edgeSet = (K.edgeSet \ H.edgeSet) \ {e} := by
        ext x; simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
      rw [hcard, hEq]
      rw [hcard] at hdiff
      have he_mem : e ∈ K.edgeSet \ H.edgeSet := ⟨heK, heH⟩
      have h1 := Set.ncard_sdiff_singleton_add_one he_mem (Set.toFinite _)
      omega
    exact ih (K.deleteEdges {e}) (RK.deleteEdge e) hHK' (hPK.deleteEdge e) hdiff'

end EulerCharacteristic

end SimpleGraph

