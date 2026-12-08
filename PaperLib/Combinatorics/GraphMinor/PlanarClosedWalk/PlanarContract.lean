module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarExistence

/-!
# Edge Contraction in Planar Maps

This module establishes **planar edge contraction (`SimpleGraph.exists_isPlanarMap_contractEdge`)**:
contracting any edge `s(x, y)` of a finite genus-0 planar map `(G, R)` yields a genus-0 planar map
`R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees identically with `R` at every vertex
`z ∉ {x, y}` not adjacent to `y` (in particular, every vertex adjacent to neither `x` nor `y`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced First-Return Permutations and Planar Edge Contraction -/

section FinitePlanarContraction

variable {α V : Type*}

/-- One-step first-return function of a permutation `f` restricted to `{x // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwoFun (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) : {x : α // x ≠ a ∧ x ≠ b} := by
  classical
  exact if h1 : f x.1 ≠ a ∧ f x.1 ≠ b then ⟨f x.1, h1⟩
    else if h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b then ⟨f (f x.1), h2⟩
    else ⟨f (f (f x.1)), by
      have h1' : f x.1 = a ∨ f x.1 = b := by
        by_contra h; push Not at h; exact h1 h
      have h2' : f (f x.1) = a ∨ f (f x.1) = b := by
        by_contra h; push Not at h; exact h2 h
      constructor <;> intro h3
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.1 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.1 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)⟩

private lemma permSkipTwoFun_inv (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) :
    permSkipTwoFun f⁻¹ a b (permSkipTwoFun f a b x) = x := by
  classical
  have hinv : ∀ z : α, f⁻¹ (f z) = z := fun z ↦ f.symm_apply_apply z
  apply Subtype.ext
  unfold permSkipTwoFun
  by_cases h1 : f x.1 ≠ a ∧ f x.1 ≠ b
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have h1' : f⁻¹ (f x.1) ≠ a ∧ f⁻¹ (f x.1) ≠ b := by rw [hinv]; exact x.2
    rw [dite_eq_left_of_eq_true (eq_true h1')]; exact hinv x.1
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b
    · rw [dite_eq_left_of_eq_true (eq_true h2)]
      have h1' : ¬ (f⁻¹ (f (f x.1)) ≠ a ∧ f⁻¹ (f (f x.1)) ≠ b) := by rw [hinv]; exact h1
      have h2' : f⁻¹ (f⁻¹ (f (f x.1))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f x.1))) ≠ b := by
        rw [hinv, hinv]; exact x.2
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_left_of_eq_true (eq_true h2')]
      dsimp only; rw [hinv, hinv]
    · rw [dite_eq_right_of_eq_false (eq_false h2)]
      have h1' : ¬ (f⁻¹ (f (f (f x.1))) ≠ a ∧ f⁻¹ (f (f (f x.1))) ≠ b) := by rw [hinv]; exact h2
      have h2' : ¬ (f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ b) := by
        rw [hinv, hinv]; exact h1
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h2')]
      dsimp only; rw [hinv, hinv, hinv]

/-- First-return permutation of `f` on `{x : α // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwo (f : Equiv.Perm α) (a b : α) :
    Equiv.Perm {x : α // x ≠ a ∧ x ≠ b} where
  toFun := permSkipTwoFun f a b
  invFun := permSkipTwoFun f⁻¹ a b
  left_inv := permSkipTwoFun_inv f a b
  right_inv x := by simpa using permSkipTwoFun_inv f⁻¹ a b x

private lemma permSkipTwo_apply_of_ne (f : Equiv.Perm α) (a b : α)
    {x : {x : α // x ≠ a ∧ x ≠ b}} (h : f x.1 ≠ a ∧ f x.1 ≠ b) :
    (permSkipTwo f a b x).1 = f x.1 := by
  classical
  change (permSkipTwoFun f a b x).1 = f x.1
  unfold permSkipTwoFun
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma permSkipTwo_sameCycle_iff (f : Equiv.Perm α) (a b : α)
    (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (permSkipTwo f a b).SameCycle x y ↔ f.SameCycle x.1 y.1 := by
  classical
  have hstep_fwd : ∀ z : {x : α // x ≠ a ∧ x ≠ b},
      f.SameCycle z.1 (permSkipTwo f a b z).1 := fun z ↦ by
    change f.SameCycle z.1 (permSkipTwoFun f a b z).1
    unfold permSkipTwoFun
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
    · exact ⟨3, by
        rw [show (3 : ℤ) = 1 + (1 + 1) from rfl, zpow_add, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]⟩
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep_fwd _)
    | pred n ih =>
      have hst := hstep_fwd ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x)
      have heq : permSkipTwo f a b ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x) =
          (permSkipTwo f a b ^ (-(n : ℤ))) x := by
        conv_rhs =>
          rw [show -(n : ℤ) = (1 : ℤ) + (-(n : ℤ) - 1) by omega, zpow_add, zpow_one,
            Equiv.Perm.mul_apply]
      rw [heq] at hst
      exact ih.trans hst.symm
  · intro hsc
    have hnat : ∀ (n : ℕ) (u v : {x : α // x ≠ a ∧ x ≠ b}),
        (f ^ n) u.1 = v.1 → (permSkipTwo f a b).SameCycle u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v hfn
        cases n with
        | zero =>
          have : u = v := Subtype.ext (by simpa using hfn)
          subst this; exact Equiv.Perm.SameCycle.rfl
        | succ m =>
          have h1 : (f ^ (m + 1)) u.1 = (f ^ m) (f u.1) := by
            rw [pow_succ, Equiv.Perm.mul_apply]
          rw [h1] at hfn
          by_cases hc1 : f u.1 ≠ a ∧ f u.1 ≠ b
          · let u1 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f u.1, hc1⟩
            have hu1 : permSkipTwo f a b u = u1 := Subtype.ext (permSkipTwo_apply_of_ne f a b hc1)
            have hsc1 : (permSkipTwo f a b).SameCycle u u1 := ⟨1, by simpa using hu1⟩
            exact hsc1.trans (ih m (by omega) u1 v hfn)
          · cases m with
            | zero =>
              exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
              exact hc1 (hfn ▸ v.2)
            | succ m' =>
              have h2 : (f ^ (m' + 1)) (f u.1) = (f ^ m') (f (f u.1)) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
              rw [h2] at hfn
              by_cases hc2 : f (f u.1) ≠ a ∧ f (f u.1) ≠ b
              · let u2 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f (f u.1), hc2⟩
                have hu2 : permSkipTwo f a b u = u2 := by
                  apply Subtype.ext; change (permSkipTwoFun f a b u).1 = f (f u.1)
                  unfold permSkipTwoFun
                  rw [dite_eq_right_of_eq_false (eq_false hc1),
                    dite_eq_left_of_eq_true (eq_true hc2)]
                have hsc2 : (permSkipTwo f a b).SameCycle u u2 := ⟨1, by simpa using hu2⟩
                exact hsc2.trans (ih m' (by omega) u2 v hfn)
              · cases m' with
                | zero =>
                  exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
                  exact hc2 (hfn ▸ v.2)
                | succ m'' =>
                  have h3 : (f ^ (m'' + 1)) (f (f u.1)) = (f ^ m'') (f (f (f u.1))) := by
                    rw [pow_succ, Equiv.Perm.mul_apply]
                  rw [h3] at hfn
                  let u3 : {x : α // x ≠ a ∧ x ≠ b} := permSkipTwo f a b u
                  have hu3 : u3.1 = f (f (f u.1)) := by
                    change (permSkipTwoFun f a b u).1 = f (f (f u.1))
                    unfold permSkipTwoFun
                    rw [dite_eq_right_of_eq_false (eq_false hc1),
                      dite_eq_right_of_eq_false (eq_false hc2)]
                  have hsc3 : (permSkipTwo f a b).SameCycle u u3 := ⟨1, by simp [u3]⟩
                  exact hsc3.trans (ih m'' (by omega) u3 v (hu3.symm ▸ hfn))
    rcases hsc with ⟨k, hk⟩
    cases k with
    | ofNat n => exact hnat n x y (by simpa using hk)
    | negSucc n =>
      have hk' : (f ^ (n + 1)) y.1 = x.1 := by
        have h1 : (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ Int.negSucc n) x.1) = x.1 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add,
            show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
        rw [hk, zpow_natCast] at h1
        exact h1
      exact (hnat (n + 1) y x hk').symm

private lemma permOrbitCount_permSkipTwo_of_twoCycle [Finite α] (f : Equiv.Perm α) {a b : α}
    (h2c : f a = b ∧ f b = a) :
    permOrbitCount (permSkipTwo f a b) + 1 = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  let qa : Q := ⟦a⟧
  have hrange : Set.range ι = {q : Q | q ≠ qa} := by
    ext q
    constructor
    · rintro ⟨q₀, rfl⟩ heq
      rcases Quotient.exists_rep q₀ with ⟨x, rfl⟩
      have hsc : f.SameCycle x.1 a := Quotient.exact heq
      have hclosed : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := fun k ↦ by
        induction k using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h
          · rw [h, h2c.1]; exact Or.inr rfl
          · rw [h, h2c.2]; exact Or.inl rfl
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hfa_inv : f⁻¹ a = b := f.injective ((f.apply_symm_apply a).trans h2c.2.symm)
          have hfb_inv : f⁻¹ b = a := f.injective ((f.apply_symm_apply b).trans h2c.1.symm)
          rcases ih with h | h
          · rw [h, hfa_inv]; exact Or.inr rfl
          · rw [h, hfb_inv]; exact Or.inl rfl
      rcases hsc.symm with ⟨k, hk⟩
      rcases hclosed k with h | h
      · exact x.2.1 (hk.symm.trans h)
      · exact x.2.2 (hk.symm.trans h)
    · intro hne
      rcases Quotient.exists_rep q with ⟨z, rfl⟩
      have hza : z ≠ a := fun h ↦ hne (h ▸ rfl)
      have hzb : z ≠ b := fun h ↦ hne (Quotient.sound (h ▸ ⟨1, by simpa using h2c.2⟩))
      exact ⟨⟦⟨z, hza, hzb⟩⟧, rfl⟩
  have hcard_range : Nat.card Q₀ = Nat.card {q : Q | q ≠ qa} := by
    rw [← hrange]; exact (Nat.card_range_of_injective hι_inj).symm
  have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qa) (Set.toFinite _)
  rw [← Set.compl_eq_univ_sdiff] at h1
  rw [permOrbitCount_def, permOrbitCount_def, hcard_range]
  have heqS : ({q : Q | q ≠ qa} : Set Q) = ({qa}ᶜ : Set Q) := by ext x; simp
  rw [heqS]
  simpa [Set.ncard_def, Set.ncard_univ] using h1

private lemma permOrbitCount_permSkipTwo_of_not_twoCycle (f : Equiv.Perm α) {a b : α}
    (ha_ne : f a ≠ a) (hb_ne : f b ≠ b) (hnot : ¬ (f a = b ∧ f b = a)) :
    permOrbitCount (permSkipTwo f a b) = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  have hι_surj : Function.Surjective ι := fun q ↦ by
    rcases Quotient.exists_rep q with ⟨z, rfl⟩
    by_cases hz : z ≠ a ∧ z ≠ b
    · exact ⟨⟦⟨z, hz⟩⟧, rfl⟩
    · have hzab : z = a ∨ z = b := by by_contra h; push Not at h; exact hz h
      have hex_out : ∃ w : α, (w ≠ a ∧ w ≠ b) ∧ f.SameCycle w z := by
        rcases hzab with hza | hzb
        · rw [hza]
          by_cases hfa : f a = b
          · have hfb : f b ≠ a := fun h ↦ hnot ⟨hfa, h⟩
            exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfa]⟩⟩
          · exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
        · rw [hzb]
          by_cases hfb : f b = a
          · have hfa : f a ≠ b := fun h ↦ hnot ⟨h, hfb⟩
            exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfb]⟩⟩
          · exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
      obtain ⟨w, hw, hsc⟩ := hex_out
      exact ⟨⟦⟨w, hw⟩⟧, Quotient.sound hsc⟩
  rw [permOrbitCount_def, permOrbitCount_def]
  exact Nat.card_congr (Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩)

/-- Single-edge contraction in a finite planar map when the contracted endpoints share no common
neighbor (`G.neighborSet x ∩ G.neighborSet y = ∅`): produces a genus-0 planar map on
`G.contractEdge s(x, y)` whose cyclic rotation is identical to `R` at every vertex `z ∉ {x, y}`. -/
private theorem exists_isPlanarMap_contractEdge_of_disjoint_nbhd [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y)
    (hdisj : G.neighborSet x ∩ G.neighborSet y = ∅) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (h1 : d.fst ≠ x ∧ d.fst ≠ y) (h2 : d.snd ≠ x ∧ d.snd ≠ y),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact h1.1 rfl
                · exact h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  let e : Sym2 V := s(x, y)
  let H := G.contractEdge e
  let π := contractProj e
  let d₀ : G.Dart := ⟨(x, y), hxy⟩
  have hd₀_ne : d₀ ≠ d₀.symm := fun h ↦ hxy.ne (congrArg (fun z : G.Dart ↦ z.fst) h)
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have hπ_eq_x : ∀ w : V, π w = π x ↔ w = x ∨ w = y := fun w ↦ by
    rw [contractProj_eq_iff]
    constructor
    · rintro (rfl | hp)
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr Sym2.eq_swap
  have hdisj' : ∀ w : V, ¬ (G.Adj x w ∧ G.Adj y w) := fun w hw ↦ by
    have : w ∈ G.neighborSet x ∩ G.neighborSet y := hw
    rw [hdisj] at this; exact this
  -- Bijection `eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}`
  have hproj_adj : ∀ d : G.Dart, d ≠ d₀ → d ≠ d₀.symm → H.Adj (π d.fst) (π d.snd) :=
    fun d h1 h2 ↦ contractEdge_adj_iff.mpr ⟨fun hp ↦ by
      rcases contractProj_eq_iff.mp hp with heq | hpair
      · exact d.adj.ne heq
      · rcases Sym2.eq_iff.mp hpair with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · exact h1 (Dart.ext _ _ (Prod.ext hf hs))
        · exact h2 (Dart.ext _ _ (Prod.ext hf hs)),
      d.fst, d.snd, d.adj, rfl, rfl⟩
  have hlift_uniq : ∀ dH : H.Dart,
      ∃! d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
        π d.1.fst = dH.fst ∧ π d.1.snd = dH.snd := fun dH ↦ by
    obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp dH.adj
    have hd_ne1 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀ := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    have hd_ne2 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀.symm := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.symm.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    refine ⟨⟨⟨(a, b), hab⟩, hd_ne1, hd_ne2⟩, ⟨ha, hb⟩, ?_⟩
    rintro ⟨d', hd1', hd2'⟩ ⟨ha', hb'⟩
    apply Subtype.ext; apply Dart.ext
    have ha_eq : d'.fst = a := by
      rcases contractProj_eq_iff.mp (ha'.trans ha.symm) with h | hp
      · exact h
      · exfalso
        have hbeq : d'.snd = b := by
          rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hpb
          · exact h
          · exfalso
            have h1 : π d'.fst = π x := by
              rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
              · rw [h1']
              · rw [h1', hπ_xy]
            have h2 : π d'.snd = π x := by
              rcases Sym2.eq_iff.mp hpb with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2']
              · rw [h2', hπ_xy]
            exact hne (ha'.symm.trans (h1.trans (h2.symm.trans hb')))
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' b ⟨h1 ▸ hbeq ▸ d'.adj, h2 ▸ hab⟩
        · exact hdisj' b ⟨h2 ▸ hab, h1 ▸ hbeq ▸ d'.adj⟩
    have hb_eq : d'.snd = b := by
      rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hp
      · exact h
      · exfalso
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' a ⟨(h1 ▸ ha_eq ▸ d'.adj).symm, (h2 ▸ hab).symm⟩
        · exact hdisj' a ⟨(h2 ▸ hab).symm, (h1 ▸ ha_eq ▸ d'.adj).symm⟩
    exact Prod.ext ha_eq hb_eq
  let eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} :=
    { toFun := fun dH ↦ (hlift_uniq dH).choose
      invFun := fun d ↦ ⟨(π d.1.fst, π d.1.snd), hproj_adj d.1 d.2.1 d.2.2⟩
      left_inv := fun dH ↦ Dart.ext _ _ (Prod.ext (hlift_uniq dH).choose_spec.1.1
        (hlift_uniq dH).choose_spec.1.2)
      right_inv := fun d ↦ ((hlift_uniq _).choose_spec.2 d ⟨rfl, rfl⟩).symm }
  have heDart_symm : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
      eDart (eDart.symm d).symm = ⟨d.1.symm,
        fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h),
        fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h)⟩ := fun d ↦ by
    apply eDart.symm.injective
    rw [eDart.symm_apply_apply]; rfl
  -- Define spliced rotation permutation `τ := R.rot * swap d₀ d₀.symm` and skip `{d₀, d₀.symm}`
  let τ : Equiv.Perm G.Dart := R.rot * Equiv.swap d₀ d₀.symm
  have hτ_fst : ∀ d : G.Dart, π (τ d).fst = π d.fst := fun d ↦ by
    change π (R.rot (Equiv.swap d₀ d₀.symm d)).fst = π d.fst
    rw [R.fst_rot]
    by_cases h1 : d = d₀
    · subst h1; simp [d₀, hπ_xy]
    · by_cases h2 : d = d₀.symm
      · subst h2; simp [d₀, hπ_xy]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let σ : Equiv.Perm {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} := permSkipTwo τ d₀ d₀.symm
  have hσ_fst : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}, π (σ d).1.fst = π d.1.fst := by
    intro d
    change π (permSkipTwoFun τ d₀ d₀.symm d).1.fst = π d.1.fst
    unfold permSkipTwoFun
    split_ifs <;> simp [hτ_fst]
  have hτ_trans : ∀ d₁ d₂ : G.Dart, π d₁.fst = π d₂.fst → τ.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have hτ_sc_rot : ∀ a b : G.Dart, R.rot.SameCycle a b →
        (a.fst ≠ x ∧ a.fst ≠ y → τ.SameCycle a b) := by
      intro a b hsc hne
      rcases hsc with ⟨k, rfl⟩
      have hpow : ∀ m : ℤ, (τ ^ m) a = (R.rot ^ m) a := fun m ↦ by
        have hfst_rot : ∀ n : ℤ, ((R.rot ^ n) a).fst = a.fst := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, R.fst_rot, ih]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
              R.rot.apply_symm_apply _
            rw [hri] at h3
            exact h3.symm.trans ih
        induction m using Int.induction_on with
        | zero => rfl
        | succ r ih =>
          rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one, zpow_add, zpow_one]
          change τ ((τ ^ (r : ℤ)) a) = R.rot ((R.rot ^ (r : ℤ)) a)
          rw [ih]
          have h1 : (R.rot ^ (r : ℤ)) a ≠ d₀ := fun h ↦ hne.1 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          have h2 : (R.rot ^ (r : ℤ)) a ≠ d₀.symm := fun h ↦ hne.2 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ (r : ℤ)) a)) = _
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        | pred r ih =>
          rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one, zpow_add,
            zpow_neg_one]
          change τ⁻¹ ((τ ^ (-(r : ℤ))) a) = R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)
          rw [ih]
          have hinv : τ⁻¹ = Equiv.swap d₀ d₀.symm * R.rot⁻¹ := by
            simp [τ, mul_inv_rev]
          rw [hinv, Equiv.Perm.mul_apply]
          have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
            R.rot.apply_symm_apply _
          have h1 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀ := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.1 (h3.trans h0)
          have h2 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀.symm := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.2 (h3.trans h0)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ⟨k, hpow k⟩
    by_cases hx1 : d₁.fst = x ∨ d₁.fst = y
    · have hreach_d0 : ∀ d : G.Dart, d.fst = x ∨ d.fst = y → τ.SameCycle d d₀ := by
        intro d hd
        have hstep_to_d0 : ∀ (u : G.Dart) (hu : u.fst = x ∨ u.fst = y),
            ∃ k : ℕ, (τ ^ k) u = d₀ ∨ (τ ^ k) u = d₀.symm := by
          intro u hu
          have hsc : R.rot.SameCycle u (if u.fst = x then d₀ else d₀.symm) := by
            apply R.sameCycle_of_fst_eq
            split_ifs with h
            · exact h
            · exact hu.resolve_left h
          have hex : ∃ k : ℕ, (R.rot ^ k) u = d₀ ∨ (R.rot ^ k) u = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
            refine ⟨k, ?_⟩
            split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk]
          let k₀ := Nat.find hex
          have hk₀ := Nat.find_spec hex
          have heq_pow : ∀ j ≤ k₀, (τ ^ j) u = (R.rot ^ j) u := fun j hj ↦ by
            induction j with
            | zero => rfl
            | succ r ih =>
              have hr_lt : r < k₀ := by omega
              have hnot := Nat.find_min hex hr_lt
              push Not at hnot
              rw [pow_succ' τ r, pow_succ' R.rot r]
              change τ ((τ ^ r) u) = R.rot ((R.rot ^ r) u)
              rw [ih (by omega)]
              change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) u)) = _
              rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
          exact ⟨k₀, (heq_pow k₀ le_rfl).symm ▸ hk₀⟩
        have hsc_0 : τ.SameCycle d₀ d₀.symm := by
          have hex : ∃ k : ℕ, 0 < k ∧ (R.rot ^ k) d₀.symm = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            exact ⟨orderOf R.rot, orderOf_pos R.rot, by rw [pow_orderOf_eq_one]; rfl⟩
          let m := Nat.find hex
          obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
          have hpow_m : ∀ j, 1 ≤ j → j ≤ m → (τ ^ j) d₀ = (R.rot ^ j) d₀.symm := fun j hj1 hjm ↦ by
            induction j with
            | zero => omega
            | succ r ih =>
              by_cases hr0 : r = 0
              · subst hr0; simp [τ]
              · have hr_lt : r < m := by omega
                have hne_s : (R.rot ^ r) d₀.symm ≠ d₀.symm := fun h ↦
                  Nat.find_min hex hr_lt ⟨by omega, h⟩
                have hne_0 : (R.rot ^ r) d₀.symm ≠ d₀ := fun h ↦ by
                  have hfst_r : ((R.rot ^ r) d₀.symm).fst = y := by
                    clear ih hne_s h hjm hr_lt hj1 hr0
                    induction r with
                    | zero => rfl
                    | succ s ihs =>
                      rw [pow_succ' R.rot s]
                      change (R.rot ((R.rot ^ s) d₀.symm)).fst = y
                      rw [R.fst_rot, ihs]
                  exact hxy.ne (hfst_r.symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h)).symm
                rw [pow_succ' τ r, pow_succ' R.rot r]
                change τ ((τ ^ r) d₀) = R.rot ((R.rot ^ r) d₀.symm)
                rw [ih (by omega) (by omega)]
                change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) d₀.symm)) = _
                rw [Equiv.swap_apply_of_ne_of_ne hne_0 hne_s]
          exact ⟨(m : ℤ), by rw [zpow_natCast, hpow_m m hm_pos le_rfl, hm_eq]⟩
        obtain ⟨k, hk | hk⟩ := hstep_to_d0 d hd
        · exact ⟨(k : ℤ), by simpa using hk⟩
        · have hsc' : τ.SameCycle d d₀.symm := ⟨(k : ℤ), by simpa using hk⟩
          exact hsc'.trans hsc_0.symm
      have hx2 : d₂.fst = x ∨ d₂.fst = y :=
        (hπ_eq_x d₂.fst).mp (hfst.symm.trans ((hπ_eq_x d₁.fst).mpr hx1))
      exact (hreach_d0 d₁ hx1).trans (hreach_d0 d₂ hx2).symm
    · push Not at hx1
      have hfst_eq : d₁.fst = d₂.fst := by
        rcases contractProj_eq_iff.mp hfst with h | hp
        · exact h
        · exfalso
          rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hx1.1 rfl
          · exact hx1.2 rfl
      exact hτ_sc_rot d₁ d₂ (R.sameCycle_of_fst_eq hfst_eq) hx1
  let R' : H.RotationScheme :=
    { rot := eDart.symm.permCongr σ
      fst_rot := fun dH ↦ by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        have h1 := hσ_fst (eDart dH)
        change π (σ (eDart dH)).1.fst = dH.fst
        rw [h1]
        exact (hlift_uniq dH).choose_spec.1.1
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        have hfst' : π (eDart d₁).1.fst = π (eDart d₂).1.fst :=
          (hlift_uniq d₁).choose_spec.1.1.trans (hfst.trans (hlift_uniq d₂).choose_spec.1.1.symm)
        have hsc_σ : σ.SameCycle (eDart d₁) (eDart d₂) :=
          (permSkipTwo_sameCycle_iff τ d₀ d₀.symm _ _).mpr (hτ_trans _ _ hfst')
        rcases hsc_σ with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hp : (eDart.symm.permCongr σ) ^ k = eDart.symm.permCongr (σ ^ k) :=
          (map_zpow (Equiv.permCongrHom eDart.symm) σ k).symm
        rw [hp, Equiv.permCongr_apply, Equiv.symm_symm, hk, eDart.symm_apply_apply] }
  -- Key identity: `eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm`
  have hfp_eq : eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm := by
    apply Equiv.ext; intro d; apply Subtype.ext
    have hrot_app : eDart (R'.rot (eDart.symm d).symm) = σ (eDart (eDart.symm d).symm) := by
      simp [R', Equiv.permCongr_apply]
    change (eDart (R'.rot (eDart.symm d).symm)).1 = (permSkipTwo R.facePerm d₀ d₀.symm d).1
    rw [hrot_app, heDart_symm]
    change (permSkipTwoFun τ d₀ d₀.symm _).1 = (permSkipTwoFun R.facePerm d₀ d₀.symm d).1
    unfold permSkipTwoFun
    have hτ1 : τ d.1.symm = R.facePerm d.1 := by
      change R.rot (Equiv.swap d₀ d₀.symm d.1.symm) = R.rot d.1.symm
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h))
        (fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h))]
    have hτd0 : τ d₀ = R.facePerm d₀ := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀) = R.rot d₀.symm
      rw [Equiv.swap_apply_left]
    have hτd0s : τ d₀.symm = R.facePerm d₀.symm := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀.symm) = R.rot d₀
      rw [Equiv.swap_apply_right]
    by_cases h1 : R.facePerm d.1 ≠ d₀ ∧ R.facePerm d.1 ≠ d₀.symm
    · have h1L : τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm := by rw [hτ1]; exact h1
      rw [dite_eq_left_of_eq_true (eq_true h1L), dite_eq_left_of_eq_true (eq_true h1)]
      exact hτ1
    · have h1L : ¬ (τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm) := by rw [hτ1]; exact h1
      have h1' : R.facePerm d.1 = d₀ ∨ R.facePerm d.1 = d₀.symm := by
        by_contra h; push Not at h; exact h1 h
      have hτ2 : τ (τ d.1.symm) = R.facePerm (R.facePerm d.1) := by
        rw [hτ1]
        rcases h1' with h | h
        · rw [h, hτd0]
        · rw [h, hτd0s]
      by_cases h2 : R.facePerm (R.facePerm d.1) ≠ d₀ ∧ R.facePerm (R.facePerm d.1) ≠ d₀.symm
      · have h2L : τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm := by rw [hτ2]; exact h2
        rw [dite_eq_right_of_eq_false (eq_false h1L), dite_eq_left_of_eq_true (eq_true h2L),
          dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        exact hτ2
      · have h2L : ¬ (τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm) := by rw [hτ2]; exact h2
        have h2' : R.facePerm (R.facePerm d.1) = d₀ ∨ R.facePerm (R.facePerm d.1) = d₀.symm := by
          by_contra h; push Not at h; exact h2 h
        have hτ3 : τ (τ (τ d.1.symm)) = R.facePerm (R.facePerm (R.facePerm d.1)) := by
          rw [hτ2]
          rcases h2' with h | h
          · rw [h, hτd0]
          · rw [h, hτd0s]
        rw [dite_eq_right_of_eq_false (eq_false h1L), dite_eq_right_of_eq_false (eq_false h2L),
          dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact hτ3
  -- Euler characteristic preservation: `V' = V - 1`, `E' = E - 1`, `F' = F`, `C' = C`
  have hV : Nat.card (Quotient (edgeSetoid e)) + 1 = Nat.card V :=
    hxy.natCard_quotient_edgeSetoid_add_one
  have hE : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := by
    have h1 := hxy.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [hdisj, Set.ncard_empty, add_zero] at h1
    simpa only [Set.ncard_def, Nat.card_coe_set_eq] using h1.symm
  have hC : compCount H = compCount G := by
    have hreach_rep : ∀ w (q : Quotient (edgeSetoid e)), π w = q →
        G.Reachable q.exists_rep.choose w := fun w q hq ↦ by
      rcases contractProj_eq_iff.mp (q.exists_rep.choose_spec.trans hq.symm) with h | hp
      · exact h ▸ Reachable.rfl
      · rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hxy.reachable
        · rw [h1, h2]; exact hxy.symm.reachable
    have hlift_H : ∀ (q₁ q₂ : Quotient (edgeSetoid e)), H.Walk q₁ q₂ →
        G.connectedComponentMk q₁.exists_rep.choose =
          G.connectedComponentMk q₂.exists_rep.choose := by
      intro q₁ q₂ p
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
        exact (ConnectedComponent.eq.mpr
          ((hreach_rep a _ ha).trans (hab.reachable.trans (hreach_rep b _ hb).symm))).trans ih
    have hlift_G : ∀ (a b : V), G.Walk a b →
        H.connectedComponentMk (π a) = H.connectedComponentMk (π b) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons u v _ hab _ ih =>
        by_cases hp : π u = π v
        · exact (congrArg H.connectedComponentMk hp).trans ih
        · exact (ConnectedComponent.eq.mpr
            (contractEdge_adj_iff.mpr ⟨hp, u, v, hab, rfl, rfl⟩).reachable).trans ih
    refine Nat.card_congr
      { toFun := ConnectedComponent.lift (fun q ↦ G.connectedComponentMk q.exists_rep.choose)
          (fun q₁ q₂ p _ ↦ hlift_H q₁ q₂ p)
        invFun := ConnectedComponent.lift (fun v ↦ H.connectedComponentMk (π v))
          (fun a b p _ ↦ hlift_G a b p)
        left_inv := fun c ↦ ConnectedComponent.ind (fun q ↦ by
          change H.connectedComponentMk (π q.exists_rep.choose) = H.connectedComponentMk q
          rw [show π q.exists_rep.choose = q from q.exists_rep.choose_spec]) c
        right_inv := fun c ↦ ConnectedComponent.ind (fun v ↦ by
          change G.connectedComponentMk (π v).exists_rep.choose = G.connectedComponentMk v
          exact ConnectedComponent.eq.mpr (hreach_rep v (π v) rfl)) c }
  have hface_ne1 : R.facePerm d₀ ≠ d₀ := fun h ↦
    hxy.ne ((congrArg (fun z : G.Dart ↦ z.fst) h).symm.trans (R.fst_rot d₀.symm))
  have hface_ne2 : R.facePerm d₀.symm ≠ d₀.symm := fun h ↦
    hxy.ne ((R.fst_rot d₀).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have h2c_iff : (R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀) ↔
      (∀ w, ¬ H.Adj (π x) w) := by
    constructor
    · rintro ⟨h1, h2⟩ w hadj
      obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
      have ha_xy : a = x ∨ a = y := (hπ_eq_x a).mp ha
      have hb_not : b ≠ x ∧ b ≠ y :=
        ⟨fun h ↦ hne (((hπ_eq_x b).mpr (.inl h)).symm.trans hb),
         fun h ↦ hne (((hπ_eq_x b).mpr (.inr h)).symm.trans hb)⟩
      rcases ha_xy with hax | hay
      · have hab' : G.Adj x b := hax ▸ hab
        have hrot_d0 : R.rot d₀ = d₀ := h2
        have hsc := R.sameCycle_of_fst_eq (show (⟨(x, b), hab'⟩ : G.Dart).fst = d₀.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀ = d₀ := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀).trans hrot_d0.symm)
        exact hb_not.2 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
      · have hab' : G.Adj y b := hay ▸ hab
        have hrot_d0s : R.rot d₀.symm = d₀.symm := h1
        have hsc := R.sameCycle_of_fst_eq
          (show (⟨(y, b), hab'⟩ : G.Dart).fst = d₀.symm.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀.symm = d₀.symm := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0s]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀.symm).trans hrot_d0s.symm)
        exact hb_not.1 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
    · intro hiso
      have huniq_x : ∀ d : G.Dart, d.fst = x → d = d₀ := fun d hd ↦ by
        by_cases hsy : d.snd = y
        · exact Dart.ext _ _ (Prod.ext hd hsy)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact d.adj.ne (hd.trans h.symm)
            · exact hsy h, x, d.snd, hd ▸ d.adj, rfl, rfl⟩
      have huniq_y : ∀ d : G.Dart, d.fst = y → d = d₀.symm := fun d hd ↦ by
        by_cases hsx : d.snd = x
        · exact Dart.ext _ _ (Prod.ext hd hsx)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact hsx h
            · exact d.adj.ne (hd.trans h.symm), y, d.snd, hd ▸ d.adj, hπ_xy.symm, rfl⟩
      exact ⟨huniq_y (R.rot d₀.symm) (R.fst_rot _), huniq_x (R.rot d₀) (R.fst_rot _)⟩
  have hiso_eq : isoCount G + (if ∀ w, ¬ H.Adj (π x) w then 1 else 0) = isoCount H := by
    change Nat.card {v : V // ∀ w, ¬ G.Adj v w} + _ =
      Nat.card {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    have hnot_iso_xy : ∀ v : V, (∀ w, ¬ G.Adj v w) → v ≠ x ∧ v ≠ y := fun v hv ↦
      ⟨fun h ↦ hv y (h ▸ hxy), fun h ↦ hv x (h ▸ hxy.symm)⟩
    let IsoG := {v : V // ∀ w, ¬ G.Adj v w}
    let IsoH := {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    let emb : IsoG → IsoH := fun ⟨v, hv⟩ ↦ ⟨π v, fun w hadj ↦ by
      obtain ⟨_, a, b, hab, ha, _⟩ := contractEdge_adj_iff.mp hadj
      have hav : a = v := by
        rcases contractProj_eq_iff.mp ha with h | hp
        · exact h
        · exfalso; rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hnot_iso_xy v hv).2 h2
          · exact (hnot_iso_xy v hv).1 h2
      exact hv b (hav ▸ hab)⟩
    have hemb_inj : Function.Injective emb := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      apply Subtype.ext
      rcases contractProj_eq_iff.mp (congrArg Subtype.val heq) with h | hp
      · exact h
      · exfalso; rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hnot_iso_xy v₁ hv₁).1 h1
        · exact (hnot_iso_xy v₁ hv₁).2 h1
    split_ifs with hiso_x
    · let qx : IsoH := ⟨π x, hiso_x⟩
      have hrange : Set.range emb = {q : IsoH | q ≠ qx} := by
        ext ⟨q, hq⟩
        constructor
        · rintro ⟨⟨v, hv⟩, heq⟩ hqx
          have h1 : π v = π x := (congrArg Subtype.val heq).trans (congrArg Subtype.val hqx)
          rcases (hπ_eq_x v).mp h1 with rfl | rfl
          · exact (hnot_iso_xy _ hv).1 rfl
          · exact (hnot_iso_xy _ hv).2 rfl
        · intro hne
          let v := q.exists_rep.choose
          have hvq : π v = q := q.exists_rep.choose_spec
          have hv_not : v ≠ x ∧ v ≠ y :=
            ⟨fun h ↦ hne (Subtype.ext (hvq.symm.trans (congrArg π h))),
             fun h ↦ hne (Subtype.ext (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm)))⟩
          have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
            apply hq (π w)
            exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
              · exact hvw.ne h
              · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hv_not.1 h1
                · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
          exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      have hcard_r : Nat.card IsoG = Nat.card {q : IsoH | q ≠ qx} := by
        rw [← hrange]; exact (Nat.card_range_of_injective hemb_inj).symm
      have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qx) (Set.toFinite _)
      rw [← Set.compl_eq_univ_sdiff] at h1
      rw [hcard_r]
      have heqS : ({q : IsoH | q ≠ qx} : Set IsoH) = ({qx}ᶜ : Set IsoH) := by ext z; simp
      rw [heqS]
      simpa [Set.ncard_def, Set.ncard_univ] using h1
    · rw [add_zero]
      have hemb_surj : Function.Surjective emb := fun ⟨q, hq⟩ ↦ by
        have hqx : q ≠ π x := fun h ↦ hiso_x (h ▸ hq)
        let v := q.exists_rep.choose
        have hvq : π v = q := q.exists_rep.choose_spec
        have hv_not : v ≠ x ∧ v ≠ y :=
          ⟨fun h ↦ hqx (hvq.symm.trans (congrArg π h)),
           fun h ↦ hqx (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm))⟩
        have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
          apply hq (π w)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
            · exact hvw.ne h
            · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv_not.1 h1
              · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
        exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      exact Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩)
  have hF : R'.faceCount = R.faceCount := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    change permOrbitCount R'.facePerm + isoCount H = permOrbitCount R.facePerm + isoCount G
    have horb : permOrbitCount R'.facePerm =
        permOrbitCount (permSkipTwo R.facePerm d₀ d₀.symm) := by
      rw [← hfp_eq, permOrbitCount_congr]
    by_cases h2c : R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀
    · have hskip := permOrbitCount_permSkipTwo_of_twoCycle R.facePerm h2c
      have hiso_x : ∀ w, ¬ H.Adj (π x) w := h2c_iff.mp h2c
      split_ifs at hiso_eq
      omega
    · have hskip := permOrbitCount_permSkipTwo_of_not_twoCycle R.facePerm hface_ne1 hface_ne2 h2c
      have hnot_iso : ¬ ∀ w, ¬ H.Adj (π x) w := fun h ↦ h2c (h2c_iff.mpr h)
      split_ifs at hiso_eq
      omega
  have hPR' : R'.IsPlanarMap := by
    rw [isPlanarMap_iff]
    change (Nat.card (Quotient (edgeSetoid e)) : ℤ) - (Nat.card H.edgeSet : ℤ) +
      (R'.faceCount : ℤ) = 2 * (compCount H : ℤ)
    rw [hC, hF]
    have hPG' : (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
        2 * (compCount G : ℤ) := (isPlanarMap_iff R).mp hP
    omega
  refine ⟨R', hPR', fun d h1 h2 ↦ ?_⟩
  let d' : H.Dart := ⟨(π d.fst, π d.snd), hproj_adj d
    (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
    (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))⟩
  have hed : eDart d' = ⟨d, fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h),
      fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h)⟩ := by
    apply eDart.symm.injective; rw [eDart.symm_apply_apply]; rfl
  have hrot_ne1 : R.rot d ≠ d₀ := fun h ↦
    h1.1 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hrot_ne2 : R.rot d ≠ d₀.symm := fun h ↦
    h1.2 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hτ_d : τ d = R.rot d := by
    change R.rot (Equiv.swap d₀ d₀.symm d) = R.rot d
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
      (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))]
  have hσ_d : (σ (eDart d')).1 = R.rot d := by
    rw [hed]
    exact (permSkipTwo_apply_of_ne τ d₀ d₀.symm
      (by rw [hτ_d]; exact ⟨hrot_ne1, hrot_ne2⟩)).trans hτ_d
  have hRd' : R'.rot d' = eDart.symm (σ (eDart d')) := by simp [R', Equiv.permCongr_apply]
  change (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd
  rw [hRd']
  exact ⟨by change π (σ (eDart d')).1.fst = π d.fst; rw [hσ_d, R.fst_rot],
    by change π (σ (eDart d')).1.snd = π (R.rot d).snd; rw [hσ_d]⟩

/-- **Planar Edge Contraction**: contracting any edge `s(x, y)` of a finite genus-0 planar map
`(G, R)` yields a genus-0 planar map `R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees
with `R` at every vertex `z ∉ {x, y}` not adjacent to `y`. -/
theorem exists_isPlanarMap_contractEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (_h1 : d.fst ≠ x ∧ d.fst ≠ y) (_h2 : d.snd ≠ x ∧ d.snd ≠ y)
        (_hny : ¬ G.Adj y d.fst),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact _h1.1 rfl
                · exact _h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  suffices hdel : ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      RK.IsPlanarMap → K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard = n →
      ∃ (K₀ : SimpleGraph V) (RK₀ : K₀.RotationScheme),
        RK₀.IsPlanarMap ∧ K₀.Adj x y ∧ K₀.neighborSet x ∩ K₀.neighborSet y = ∅ ∧
        K₀.contractEdge s(x, y) = K.contractEdge s(x, y) ∧
        (∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ w : V, K₀.Adj z w ↔ K.Adj z w) ∧
        (∀ (d : K.Dart) (hd0 : K₀.Adj d.fst d.snd), d.fst ≠ y → ¬ K.Adj y d.fst →
          (RK₀.rot ⟨d.toProd, hd0⟩).snd = (RK.rot d).snd) by
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq, hadj_eq, hrot_eq⟩ := hdel _ G R hP hxy rfl
    obtain ⟨R₀', hPR₀', hrot'⟩ := exists_isPlanarMap_contractEdge_of_disjoint_nbhd hPK₀ hxy₀ hdisj₀
    let iso : K₀.contractEdge s(x, y) ≃g G.contractEdge s(x, y) := isoOfEq hceq
    refine ⟨iso.mapRotationScheme R₀', (iso.isPlanarMap_mapRotationScheme).mpr hPR₀',
      fun d h1 h2 hny ↦ ?_⟩
    have hd0 : K₀.Adj d.fst d.snd := (hadj_eq d.fst h1.2 hny d.snd).mpr d.adj
    let d₀ : K₀.Dart := ⟨d.toProd, hd0⟩
    have hsp := hrot' d₀ h1 h2
    have hrot_snd : (RK₀.rot d₀).snd = (R.rot d).snd := hrot_eq d hd0 h1.2 hny
    refine ⟨?_, ?_⟩
    · change (R₀'.rot _).fst = _; exact hsp.1
    · change (R₀'.rot _).snd = _; exact hsp.2.trans (congrArg (contractProj s(x, y)) hrot_snd)
  intro n
  induction n with
  | zero =>
    intro K RK hPK hKxy hcard0
    refine ⟨K, RK, hPK, hKxy, ?_, rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ rfl⟩
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
  | succ m ih =>
    intro K RK hPK hKxy hcard
    have hne : (K.neighborSet x ∩ K.neighborSet y).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w, hxw, hyw⟩ := hne
    let d_yw : K.Dart := ⟨(y, w), hyw⟩
    let K1 := K.deleteEdges {d_yw.edge}
    let RK1 := RK.deleteEdgeDart d_yw
    have hPK1 : RK1.IsPlanarMap := (hPK.deleteEdgeDart d_yw).1
    have hK1xy : K1.Adj x y := by
      rw [deleteEdges_adj]
      refine ⟨hKxy, fun hmem ↦ ?_⟩
      simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hKxy.ne h1
      · exact hxw.ne h1
    have hsub_nb : K1.neighborSet x ∩ K1.neighborSet y =
        (K.neighborSet x ∩ K.neighborSet y) \ {w} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, K1, deleteEdges_adj, d_yw, Dart.edge]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, hne2⟩⟩
        exact ⟨⟨h1, h2⟩, fun hzw ↦ hne2 (by subst hzw; rfl)⟩
      · rintro ⟨⟨h1, h2⟩, hzw⟩
        refine ⟨⟨h1, fun hp ↦ ?_⟩, ⟨h2, fun hp ↦ ?_⟩⟩
        · rcases Sym2.eq_iff.mp hp with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact hKxy.ne h3
          · exact hxw.ne h3
        · rcases Sym2.eq_iff.mp hp with ⟨_, h4⟩ | ⟨h3, _⟩
          · exact hzw h4
          · exact hyw.ne h3
    have hcard1 : (K1.neighborSet x ∩ K1.neighborSet y).ncard = m := by
      have hw_mem : w ∈ K.neighborSet x ∩ K.neighborSet y := ⟨hxw, hyw⟩
      have h1 := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite _)
      rw [← hsub_nb] at h1
      omega
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1, hadj1, hrot1⟩ := ih K1 RK1 hPK1 hK1xy hcard1
    have hceq : K1.contractEdge s(x, y) = K.contractEdge s(x, y) := by
      ext q₁ q₂
      simp only [contractEdge_adj_iff]
      constructor
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        exact ⟨hne', a, b, hab.1, ha, hb⟩
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        by_cases hdyw : s(a, b) = d_yw.edge
        · rcases Sym2.eq_iff.mp hdyw with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · change a = y at ha_eq; change b = w at hb_eq
            refine ⟨hne', x, w, deleteEdges_adj.mpr ⟨hxw, fun h ↦ ?_⟩, ?_, hb_eq ▸ hb⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hKxy.ne h1
              · exact hxw.ne h1
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (ha_eq ▸ ha)
          · change a = w at ha_eq; change b = y at hb_eq
            refine ⟨hne', w, x, deleteEdges_adj.mpr ⟨hxw.symm, fun h ↦ ?_⟩, ha_eq ▸ ha, ?_⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hyw.ne h1.symm
              · exact hKxy.ne h2
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (hb_eq ▸ hb)
        · exact ⟨hne', a, b, deleteEdges_adj.mpr ⟨hab, hdyw⟩, ha, hb⟩
    have hK1_adj : ∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ u : V, K1.Adj z u ↔ K.Adj z u :=
      fun z hzy hny u ↦ by
        simp only [K1, deleteEdges_adj, Set.mem_singleton_iff, d_yw, Dart.edge,
          and_iff_left_iff_imp]
        intro _ hp
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hzy h1
        · exact hny (h1 ▸ hyw)
    refine ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1.trans hceq, fun z hzy hny u ↦ ?_,
      fun d hd0 hzy hny ↦ ?_⟩
    · have hny1 : ¬ K1.Adj y z := fun h ↦ hny h.1
      exact (hadj1 z hzy hny1 u).trans (hK1_adj z hzy hny u)
    · have hny1 : ¬ K1.Adj y d.fst := fun h ↦ hny h.1
      have hd1 : K1.Adj d.fst d.snd := (hK1_adj d.fst hzy hny d.snd).mpr d.adj
      have h1 := hrot1 ⟨d.toProd, hd1⟩ hd0 hzy hny1
      have hfw : d.fst ≠ w := fun h ↦ hny (h ▸ hyw)
      have hrot_k1 : (RK1.rot ⟨d.toProd, hd1⟩).snd = (RK.rot d).snd := by
        change (Equiv.swap d_yw.symm (RK.rot d_yw.symm)
          (Equiv.swap d_yw (RK.rot d_yw) (RK.rot d))).snd = (RK.rot d).snd
        have hne1 : RK.rot d ≠ d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne2 : RK.rot d ≠ RK.rot d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw)))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hne3 : RK.rot d ≠ d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne4 : RK.rot d ≠ RK.rot d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw.symm)))
        rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      exact h1.trans hrot_k1

end FinitePlanarContraction

end SimpleGraph
