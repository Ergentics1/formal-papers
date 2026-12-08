module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralContraction
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralSurgery
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Combinatorial Planar Embedding of $3$-Connected Wagner-Planar Graphs

Proves that every finite $3$-vertex-connected Wagner-planar simple graph is isomorphic to the
$1$-skeleton of a combinatorial $3$-polyhedral map (`SimpleGraph.PolyhedralMap`):

1. **Base case ($|V| = 4$)**: every $3$-connected graph on $4$ vertices is $K_4$, realized by
   `SimpleGraph.tetrahedronMap`.
2. **Unified vertex-splitting lift**: given a `PolyhedralMap M'` realizing a $3$-connected
   contraction $G / xy$ and a cyclic interval partition of the star of the contracted vertex,
   applies `splitRot` plus at most two `chordRot` steps to build `M : PolyhedralMap D'` with
   $G \simeq_g M.\mathrm{graph}$.
3. **Main embedding theorem**: combines Thomassen's contractibility lemma, the vertex-star cycle
   theorem, cyclic interval partition, and $K_5$ / $K_{3,3}$ minor exclusion by induction on $|V|$.
-/

@[expose] public section

namespace SimpleGraph

section VertexSplittingAndInduction

open Equiv Equiv.Perm TauCeti

/-- Base case: every $3$-vertex-connected graph on `Fin 4` is isomorphic to
`tetrahedronMap.graph`. -/
theorem exists_polyhedralMap_of_card_four (G : SimpleGraph (Fin 4))
    (hconn : G.IsVertexConnected 3) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D), Nonempty (G ≃g M.graph) := by
  have htop : G = completeGraph (Fin 4) := by
    ext u v
    constructor
    · exact fun h ↦ h.ne
    · exact fun h ↦ completeGraph_of_isVertexConnected_three_of_card_four hconn
        (Fintype.card_fin 4) h
  refine ⟨TetraDart, inferInstance, tetrahedronMap, ⟨?_⟩⟩
  rw [htop]
  exact tetrahedronMapGraphIso


/-- Raw genus-$0$, simple, pretransitive dart-pair invariants needed before upgrading to a
`PolyhedralMap` via an isomorphism with a $3$-connected graph. -/
private structure RawSphereMap (D : Type) [Fintype D] where
  rot : Perm D
  inv : Perm D
  inv_involutive : Function.Involutive inv
  inv_ne_self : ∀ d : D, inv d ≠ d
  pretransitive : MulAction.IsPretransitive (Subgroup.closure ({rot, inv} : Set (Perm D))) D
  eulerChar_eq_two : dartEulerChar rot inv = 2
  no_loops : ∀ d : D, ¬ rot.SameCycle d (inv d)
  no_parallel : ∀ a b : D, rot.SameCycle a b → rot.SameCycle (inv a) (inv b) → a = b

private def RawSphereMap.addChord {D : Type} [Fintype D] [DecidableEq D]
    (R : RawSphereMap D) (p q : D)
    (hface : (R.inv * R.rot).SameCycle p q)
    (hvert : dartVertMk R.rot p ≠ dartVertMk R.rot q)
    (hnadj : ¬ (dartGraph R.rot R.inv).Adj (dartVertMk R.rot p) (dartVertMk R.rot q)) :
    RawSphereMap (D ⊕ Bool) where
  rot := chordRot R.rot p q
  inv := splitInv R.inv
  inv_involutive := splitInv_involutive R.inv_involutive
  inv_ne_self := splitInv_ne_self R.inv_ne_self
  pretransitive := isPretransitive_chord R.pretransitive (fun h ↦ hvert (congrArg _ h))
  eulerChar_eq_two := by
    have hpq : p ≠ q := fun h ↦ hvert (congrArg _ h)
    rw [dartEulerChar_chord R.inv_involutive R.inv_ne_self hpq hface, R.eulerChar_eq_two]
  no_loops := by
    have hpq : p ≠ q := fun h ↦ hvert (congrArg _ h)
    rintro (d | c) hsc
    · rw [splitInv_inl] at hsc
      exact R.no_loops d ((sameCycle_chordRot_inl_iff hpq d (R.inv d)).mp hsc)
    · cases c
      · rw [splitInv_inr_false] at hsc
        have hqp := (sameCycle_chordRot_inr_false R.rot p q).trans
          (hsc.trans (sameCycle_chordRot_inr_true R.rot hpq).symm)
        exact hvert (dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq q p).mp hqp)).symm
      · rw [splitInv_inr_true] at hsc
        have hpq' := (sameCycle_chordRot_inr_true R.rot hpq).trans
          (hsc.trans (sameCycle_chordRot_inr_false R.rot p q).symm)
        exact hvert (dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq p q).mp hpq'))
  no_parallel := by
    have hpq : p ≠ q := fun h ↦ hvert (congrArg _ h)
    have hno1 : ∀ d : D, ¬ (dartVertMk R.rot d = dartVertMk R.rot p ∧
        dartVertMk R.rot (R.inv d) = dartVertMk R.rot q) :=
      fun d ⟨h1, h2⟩ ↦ hnadj ((dartGraph_adj_iff R.inv_involutive).mpr ⟨hvert, d, h1, h2⟩)
    have hno2 : ∀ d : D, ¬ (dartVertMk R.rot d = dartVertMk R.rot q ∧
        dartVertMk R.rot (R.inv d) = dartVertMk R.rot p) :=
      fun d ⟨h1, h2⟩ ↦ hnadj ((dartGraph_adj_iff R.inv_involutive).mpr
        ⟨hvert, R.inv d, h2, by rwa [R.inv_involutive d]⟩)
    rintro (d₁ | c₁) (d₂ | c₂) h1 h2
    · exact congrArg Sum.inl (R.no_parallel d₁ d₂
        ((sameCycle_chordRot_inl_iff hpq d₁ d₂).mp h1)
        ((sameCycle_chordRot_inl_iff hpq (R.inv d₁) (R.inv d₂)).mp h2))
    · exfalso; cases c₂
      · exact hno2 d₁ ⟨dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq d₁ q).mp
          (h1.trans (sameCycle_chordRot_inr_false R.rot p q).symm)),
          dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq (R.inv d₁) p).mp
            (h2.trans (sameCycle_chordRot_inr_true R.rot hpq).symm))⟩
      · exact hno1 d₁ ⟨dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq d₁ p).mp
          (h1.trans (sameCycle_chordRot_inr_true R.rot hpq).symm)),
          dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq (R.inv d₁) q).mp
            (h2.trans (sameCycle_chordRot_inr_false R.rot p q).symm))⟩
    · exfalso; cases c₁
      · exact hno2 d₂ ⟨dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq d₂ q).mp
          (h1.symm.trans (sameCycle_chordRot_inr_false R.rot p q).symm)),
          dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq (R.inv d₂) p).mp
            (h2.symm.trans (sameCycle_chordRot_inr_true R.rot hpq).symm))⟩
      · exact hno1 d₂ ⟨dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq d₂ p).mp
          (h1.symm.trans (sameCycle_chordRot_inr_true R.rot hpq).symm)),
          dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq (R.inv d₂) q).mp
            (h2.symm.trans (sameCycle_chordRot_inr_false R.rot p q).symm))⟩
    · cases c₁ <;> cases c₂
      · rfl
      · exfalso
        have hqp := (sameCycle_chordRot_inr_false R.rot p q).trans
          (h1.trans (sameCycle_chordRot_inr_true R.rot hpq).symm)
        exact hvert (dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq q p).mp hqp)).symm
      · exfalso
        have hpq' := (sameCycle_chordRot_inr_true R.rot hpq).trans
          (h1.trans (sameCycle_chordRot_inr_false R.rot p q).symm)
        exact hvert (dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hpq p q).mp hpq'))
      · rfl

private theorem splitRot_preserves_other_cycle {D : Type} [Finite D] [DecidableEq D]
    {σ : Perm D} {p q r s : D} (h_pq : σ.SameCycle p q)
    (h_not : ¬ σ.SameCycle r p) (h_rs : σ.SameCycle r s) :
    (splitRot σ p q).SameCycle (Sum.inl r) (Sum.inl s) := by
  have hstep : ∀ z : D, σ.SameCycle r z → splitRot σ p q (Sum.inl z) = Sum.inl (σ z) := by
    intro z hrz
    have hzp : z ≠ p := fun h ↦ h_not (h ▸ hrz)
    have hzq : z ≠ q := fun h ↦ h_not (hrz.trans (h ▸ h_pq.symm))
    exact splitRot_inl_of_ne σ hzp hzq
  have hpow : ∀ n : ℕ, ((splitRot σ p q) ^ n) (Sum.inl r) = Sum.inl ((σ ^ n) r) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, hstep _ ⟨n, by simp⟩, pow_succ', Perm.mul_apply]
  obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp h_rs
  exact ⟨n, by rw [zpow_natCast, hpow n]⟩

private def RawSphereMap.toPolyhedralMap {D : Type} [Fintype D] {V : Type*}
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (R : RawSphereMap D) (e : G ≃g dartGraph R.rot R.inv) :
    PolyhedralMap D where
  rot := R.rot
  inv := R.inv
  inv_involutive := R.inv_involutive
  inv_ne_self := R.inv_ne_self
  pretransitive := R.pretransitive
  eulerChar_eq_two := R.eulerChar_eq_two
  no_loops := R.no_loops
  no_parallel := R.no_parallel
  vertexConnected_three := e.isVertexConnected_iff.mpr hconn

/-- **Unified Vertex-Splitting Lift**: given a `PolyhedralMap M'` realizing `G / xy` and a
cyclic interval partition `(m, ovM, ov0)` of the neighbors of `v₀ = φ (π x)` starting from `d₀`,
constructs a `PolyhedralMap M` realizing `G`. -/
private theorem lift_polyhedralMap_of_split {V D : Type} [Fintype D]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    {x y : V} (hxy : G.Adj x y) (M' : PolyhedralMap D)
    (φ : G.contractEdge s(x, y) ≃g M'.graph)
    (d₀ : D) (hd₀ : M'.vertOf d₀ = φ (contractProj s(x, y) x))
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < M'.degree (φ (contractProj s(x, y) x)))
    (ovM ov0 : Bool)
    (hA_iff : ∀ j : Fin (M'.degree (φ (contractProj s(x, y) x))),
      (∃ z : V, z ≠ x ∧ z ≠ y ∧ φ (contractProj s(x, y) z) =
          M'.vertOf (M'.inv ((M'.rot ^ j.1) d₀)) ∧ G.Adj x z) ↔
        j.1 < m ∨ (ovM = true ∧ j.1 = m))
    (hB_iff : ∀ j : Fin (M'.degree (φ (contractProj s(x, y) x))),
      (∃ z : V, z ≠ x ∧ z ≠ y ∧ φ (contractProj s(x, y) z) =
          M'.vertOf (M'.inv ((M'.rot ^ j.1) d₀)) ∧ G.Adj y z) ↔
        m ≤ j.1 ∨ (ov0 = true ∧ j.1 = 0)) :
    ∃ (D' : Type) (_ : Fintype D') (M : PolyhedralMap D'), Nonempty (G ≃g M.graph) := by
  classical
  let π := contractProj s(x, y)
  let v₀ := φ (π x)
  let k := M'.degree v₀
  have hk_len : (permCycleList M'.rot d₀).length = k := by
    dsimp only [k]
    rw [permCycleList_length, M'.degree_def]
    congr 1; ext e
    dsimp only [v₀, π]
    simp only [Set.mem_ofPred_eq, ← hd₀, M'.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hmk' : m < (permCycleList M'.rot d₀).length := hk_len ▸ hmk
  let d : ℕ → D := fun j ↦ (M'.rot ^ j) d₀
  let a := d (m - 1)
  let b := d (k - 1)
  have hstruct := splitRot_cycle_structure M'.rot d₀ hm1 hmk'
  have hab : a ≠ b := by simpa only [a, b, d, hk_len] using hstruct.1
  have hsc_ab : M'.rot.SameCycle a b := by simpa only [a, b, d, hk_len] using hstruct.2.1
  have hA_sc : ∀ j < m, (splitRot M'.rot a b).SameCycle (Sum.inl (d j)) (Sum.inr false) := by
    simpa only [a, b, d, hk_len] using hstruct.2.2.1
  have hB_sc : ∀ j, m ≤ j → j < k →
      (splitRot M'.rot a b).SameCycle (Sum.inl (d j)) (Sum.inr true) := by
    simpa only [a, b, d, hk_len] using hstruct.2.2.2.1
  have hft_disj : ¬ (splitRot M'.rot a b).SameCycle (Sum.inr false) (Sum.inr true) := by
    simpa only [a, b, d, hk_len] using hstruct.2.2.2.2.1
  have hout_sc : ∀ e : D, ¬ M'.rot.SameCycle e d₀ → ∀ z : D ⊕ Bool,
      (splitRot M'.rot a b).SameCycle (Sum.inl e) z ↔
        ∃ e' : D, z = Sum.inl e' ∧ M'.rot.SameCycle e e' := by
    simpa only [a, b, d, hk_len] using hstruct.2.2.2.2.2
  have hd_v : ∀ j : ℕ, M'.vertOf (d j) = v₀ := fun j ↦ by
    dsimp only [v₀]; rw [← hd₀]; exact M'.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j, by simp [d]⟩)
  have hd_idx : ∀ e : D, M'.vertOf e = v₀ → ∃ j : Fin k, d j.1 = e := by
    intro e he
    have hsc : M'.rot.SameCycle d₀ e := M'.vertOf_eq_iff.mp (hd₀.trans he.symm)
    have hmem : e ∈ permCycleList M'.rot d₀ := (mem_permCycleList_iff M'.rot d₀ e).mpr hsc
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hk_len ▸ hi⟩, by simpa [d] using hget⟩
  -- Build RawSphereMap R₁ = (splitRot M'.rot a b, splitInv M'.inv)
  let ρ₁ := splitRot M'.rot a b
  let α₁ := splitInv M'.inv
  have hno_loops₁ : ∀ z : D ⊕ Bool, ¬ ρ₁.SameCycle z (α₁ z) := by
    rintro (e | c) hsc
    · rw [splitInv_inl] at hsc
      by_cases he : M'.rot.SameCycle e d₀
      · have hinv_not : ¬ M'.rot.SameCycle (M'.inv e) d₀ := fun h ↦
          M'.no_loops e (he.trans h.symm)
        obtain ⟨e', hEq, hsc'⟩ := (hout_sc (M'.inv e) hinv_not (Sum.inl e)).mp hsc.symm
        exact M'.no_loops e (Sum.inl.inj hEq ▸ hsc'.symm)
      · obtain ⟨e', hEq, hsc'⟩ := (hout_sc e he (Sum.inl (M'.inv e))).mp hsc
        exact M'.no_loops e (Sum.inl.inj hEq ▸ hsc')
    · cases c
      · exact hft_disj hsc
      · exact hft_disj hsc.symm
  have hno_par₁ : ∀ z₁ z₂ : D ⊕ Bool, ρ₁.SameCycle z₁ z₂ → ρ₁.SameCycle (α₁ z₁) (α₁ z₂) →
      z₁ = z₂ := by
    have hinl_not_inr : ∀ e : D, ¬ M'.rot.SameCycle e d₀ → ∀ c : Bool,
        ¬ ρ₁.SameCycle (Sum.inl e) (Sum.inr c) := fun e he c hsc ↦ by
      obtain ⟨_, hEq, _⟩ := (hout_sc e he (Sum.inr c)).mp hsc; cases hEq
    have hproj_sc : ∀ e₁ e₂ : D, ρ₁.SameCycle (Sum.inl e₁) (Sum.inl e₂) →
        M'.rot.SameCycle e₁ e₂ := by
      intro e₁ e₂ hsc
      by_cases h1 : M'.rot.SameCycle e₁ d₀
      · by_cases h2 : M'.rot.SameCycle e₂ d₀
        · exact h1.trans h2.symm
        · obtain ⟨e', hEq, hsc'⟩ := (hout_sc e₂ h2 (Sum.inl e₁)).mp hsc.symm
          exact (Sum.inl.inj hEq ▸ hsc').symm
      · obtain ⟨e', hEq, hsc'⟩ := (hout_sc e₁ h1 (Sum.inl e₂)).mp hsc
        exact Sum.inl.inj hEq ▸ hsc'
    rintro (e₁ | c₁) (e₂ | c₂) h1 h2
    · exact congrArg Sum.inl (M'.no_parallel e₁ e₂ (hproj_sc e₁ e₂ h1) (hproj_sc _ _ h2))
    · exfalso
      have hsc_v : M'.rot.SameCycle e₁ d₀ := by
        by_contra hnot; exact hinl_not_inr e₁ hnot c₂ h1
      have hinv_not : ¬ M'.rot.SameCycle (M'.inv e₁) d₀ :=
        fun h ↦ M'.no_loops e₁ (hsc_v.trans h.symm)
      exact hinl_not_inr (M'.inv e₁) hinv_not (!c₂) (by cases c₂ <;> exact h2)
    · exfalso
      have hsc_v : M'.rot.SameCycle e₂ d₀ := by
        by_contra hnot; exact hinl_not_inr e₂ hnot c₁ h1.symm
      have hinv_not : ¬ M'.rot.SameCycle (M'.inv e₂) d₀ :=
        fun h ↦ M'.no_loops e₂ (hsc_v.trans h.symm)
      exact hinl_not_inr (M'.inv e₂) hinv_not (!c₁) (by cases c₁ <;> exact h2.symm)
    · cases c₁ <;> cases c₂
      · rfl
      · exact absurd h1 hft_disj
      · exact absurd h1.symm hft_disj
      · rfl
  let R₁ : RawSphereMap (D ⊕ Bool) :=
    { rot := ρ₁
      inv := α₁
      inv_involutive := splitInv_involutive M'.inv_involutive
      inv_ne_self := splitInv_ne_self M'.inv_ne_self
      pretransitive := isPretransitive_split M'.pretransitive hab
      eulerChar_eq_two := by
        rw [dartEulerChar_split M'.inv_involutive M'.inv_ne_self hab hsc_ab, M'.eulerChar_eq_two]
      no_loops := hno_loops₁
      no_parallel := hno_par₁ }
  -- Helper: π x = π y, and for z ∉ {x, y}, φ (π z) ≠ v₀
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have hφ_ne : ∀ z : V, z ≠ x → z ≠ y → φ (π z) ≠ v₀ := fun z hzx hzy hEq ↦ by
    have hπ := φ.injective hEq
    rcases contractProj_eq_iff.mp hπ with h | hpair
    · exact hzx h
    · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h, _⟩
      · exact hzx h
      · exact hzy h
  have hπ_inj_out : ∀ z₁ z₂ : V, z₁ ≠ x → z₁ ≠ y → π z₁ = π z₂ → z₁ = z₂ := by
    intro z₁ z₂ h1x h1y hEq
    rcases contractProj_eq_iff.mp hEq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl h1x
      · exact absurd rfl h1y
  -- Build bijection e₁ : V ≃ dartVert ρ₁
  have hex_rep : ∀ w : M'.Vert, ∃ e : D, M'.vertOf e = w := fun w ↦ Quotient.exists_rep w
  let toV₁ : V → dartVert ρ₁ := fun z ↦
    if z = x then dartVertMk ρ₁ (Sum.inr false)
    else if z = y then dartVertMk ρ₁ (Sum.inr true)
    else dartVertMk ρ₁ (Sum.inl (hex_rep (φ (π z))).choose)
  have htoV₁_out : ∀ {z : V} {e : D}, z ≠ x → z ≠ y → M'.vertOf e = φ (π z) →
      toV₁ z = dartVertMk ρ₁ (Sum.inl e) := by
    intro z e hzx hzy he
    have hne_v0 : φ (π z) ≠ v₀ := hφ_ne z hzx hzy
    have hspec := (hex_rep (φ (π z))).choose_spec
    have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π z))).choose d₀ := fun h ↦
      hne_v0 (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
    have hsc : M'.rot.SameCycle (hex_rep (φ (π z))).choose e :=
      M'.vertOf_eq_iff.mp (hspec.trans he.symm)
    simp only [toV₁, hzx, hzy, ↓reduceIte, dartVertMk_eq_iff]
    exact (hout_sc _ hnot (Sum.inl e)).mpr ⟨e, rfl, hsc⟩
  have htoV₁_x : toV₁ x = dartVertMk ρ₁ (Sum.inr false) := by simp [toV₁]
  have htoV₁_y : toV₁ y = dartVertMk ρ₁ (Sum.inr true) := by simp [toV₁, hxy.ne.symm]
  have he₁_bij : Function.Bijective toV₁ := by
    constructor
    · intro u v huv
      by_cases hux : u = x <;> by_cases hvx : v = x
      · exact hux.trans hvx.symm
      · subst hux
        by_cases hvy : v = y
        · subst hvy; rw [htoV₁_x, htoV₁_y, dartVertMk_eq_iff] at huv
          exact absurd huv hft_disj
        · rw [htoV₁_x, htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec,
            dartVertMk_eq_iff] at huv
          have hspec := (hex_rep (φ (π v))).choose_spec
          have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π v))).choose d₀ := fun h ↦
            hφ_ne v hvx hvy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
          obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr false)).mp huv.symm
          cases hEq
      · subst hvx
        by_cases huy : u = y
        · subst huy; rw [htoV₁_x, htoV₁_y, dartVertMk_eq_iff] at huv
          exact absurd huv.symm hft_disj
        · rw [htoV₁_x, htoV₁_out hux huy (hex_rep (φ (π u))).choose_spec,
            dartVertMk_eq_iff] at huv
          have hspec := (hex_rep (φ (π u))).choose_spec
          have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π u))).choose d₀ := fun h ↦
            hφ_ne u hux huy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
          obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr false)).mp huv
          cases hEq
      · by_cases huy : u = y <;> by_cases hvy : v = y
        · exact huy.trans hvy.symm
        · subst huy
          rw [htoV₁_y, htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec,
            dartVertMk_eq_iff] at huv
          have hspec := (hex_rep (φ (π v))).choose_spec
          have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π v))).choose d₀ := fun h ↦
            hφ_ne v hvx hvy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
          obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr true)).mp huv.symm
          cases hEq
        · subst hvy
          rw [htoV₁_y, htoV₁_out hux huy (hex_rep (φ (π u))).choose_spec,
            dartVertMk_eq_iff] at huv
          have hspec := (hex_rep (φ (π u))).choose_spec
          have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π u))).choose d₀ := fun h ↦
            hφ_ne u hux huy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
          obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr true)).mp huv
          cases hEq
        · rw [htoV₁_out hux huy (hex_rep (φ (π u))).choose_spec,
            htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec, dartVertMk_eq_iff] at huv
          have hspecu := (hex_rep (φ (π u))).choose_spec
          have hspecv := (hex_rep (φ (π v))).choose_spec
          have hnotu : ¬ M'.rot.SameCycle (hex_rep (φ (π u))).choose d₀ := fun h ↦
            hφ_ne u hux huy (hspecu.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
          obtain ⟨_, hEq, hsc⟩ := (hout_sc _ hnotu _).mp huv
          have hφ_eq : φ (π u) = φ (π v) := by
            rw [← hspecu, ← hspecv, M'.vertOf_eq_iff]
            exact Sum.inl.inj hEq ▸ hsc
          exact hπ_inj_out u v hux huy (φ.injective hφ_eq)
    · intro q
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      rcases z with e | c
      · by_cases he : M'.vertOf e = v₀
        · obtain ⟨⟨j, hjk⟩, hdj⟩ := hd_idx e he
          rw [← hdj]
          by_cases hjm : j < m
          · exact ⟨x, by
              change toV₁ x = dartVertMk ρ₁ (Sum.inl (d j))
              rw [htoV₁_x, dartVertMk_eq_iff]; exact (hA_sc j hjm).symm⟩
          · exact ⟨y, by
              change toV₁ y = dartVertMk ρ₁ (Sum.inl (d j))
              rw [htoV₁_y, dartVertMk_eq_iff]; exact (hB_sc j (by omega) hjk).symm⟩
        · obtain ⟨u, hu⟩ := Quotient.exists_rep (φ.symm (M'.vertOf e))
          have hφu : φ (π u) = M'.vertOf e := by
            change φ (Quotient.mk _ u) = M'.vertOf e; rw [hu, φ.apply_symm_apply]
          have hux : u ≠ x := fun h ↦ he (hφu.symm.trans (by rw [h]))
          have huy : u ≠ y := fun h ↦ he (hφu.symm.trans (by rw [h, ← hπ_xy]))
          exact ⟨u, htoV₁_out hux huy hφu.symm⟩
      · cases c
        · exact ⟨x, htoV₁_x⟩
        · exact ⟨y, htoV₁_y⟩
  let e₁ : V ≃ dartVert ρ₁ := Equiv.ofBijective toV₁ he₁_bij
  -- Identify the two potential overlap neighbors w_m and w_0 in V
  have hex_w : ∀ j : Fin k, ∃ z : V, z ≠ x ∧ z ≠ y ∧
      φ (π z) = M'.vertOf (M'.inv (d j.1)) := fun j ↦ by
    obtain ⟨z, hz⟩ := Quotient.exists_rep (φ.symm (M'.vertOf (M'.inv (d j.1))))
    have hφz : φ (π z) = M'.vertOf (M'.inv (d j.1)) := by
      change φ (Quotient.mk _ z) = _; rw [hz, φ.apply_symm_apply]
    have hne : M'.vertOf (M'.inv (d j.1)) ≠ v₀ := by
      rw [← hd_v j.1]; exact M'.vertOf_inv_ne (d j.1)
    exact ⟨z, fun h ↦ hne (hφz.symm.trans (by rw [h])),
      fun h ↦ hne (hφz.symm.trans (by rw [h, ← hπ_xy])), hφz⟩
  obtain ⟨wm, hwm_x, hwm_y, hwm_φ⟩ := hex_w ⟨m, hmk⟩
  obtain ⟨w0, hw0_x, hw0_y, hw0_φ⟩ := hex_w ⟨0, by omega⟩
  have hwm_ne_w0 : wm ≠ w0 := fun h ↦ by
    have hEq : M'.vertOf (M'.inv (d m)) = M'.vertOf (M'.inv (d 0)) :=
      hwm_φ.symm.trans (h ▸ hw0_φ)
    have hd_eq : d m = d 0 := M'.no_parallel (d m) (d 0)
      (M'.vertOf_eq_iff.mp ((hd_v m).trans (hd_v 0).symm)) (M'.vertOf_eq_iff.mp hEq)
    have hget : (permCycleList M'.rot d₀)[m]'hmk' =
        (permCycleList M'.rot d₀)[0]'(by omega) := by simpa [d] using hd_eq
    have hfin : (⟨m, hmk'⟩ : Fin (permCycleList M'.rot d₀).length) = ⟨0, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp (permCycleList_nodup M'.rot d₀)) hget
    have : m = 0 := congrArg Fin.val hfin
    omega
  -- Exact adjacency characterization of R₁ under e₁
  have hR1_adj : ∀ u v : V,
      (dartGraph ρ₁ α₁).Adj (e₁ u) (e₁ v) ↔
        G.Adj u v ∧
          ¬ (ovM = true ∧ ((u = x ∧ v = wm) ∨ (u = wm ∧ v = x))) ∧
          ¬ (ov0 = true ∧ ((u = y ∧ v = w0) ∨ (u = w0 ∧ v = y))) := by
    have hG_out : ∀ {u v : V}, u ≠ x → u ≠ y → v ≠ x → v ≠ y →
        (M'.graph.Adj (φ (π u)) (φ (π v)) ↔ G.Adj u v) := by
      intro u v hux huy hvx hvy
      rw [φ.map_rel_iff, contractEdge_adj_iff]
      constructor
      · rintro ⟨_, p, q, hpq, hp, hq⟩
        rwa [hπ_inj_out u p hux huy hp.symm, hπ_inj_out v q hvx hvy hq.symm]
      · intro huv
        exact ⟨fun hEq ↦ huv.ne (hπ_inj_out u v hux huy hEq), u, v, huv, rfl, rfl⟩
    have hG_x : ∀ {v : V} {j : Fin k}, v ≠ x → v ≠ y →
        φ (π v) = M'.vertOf (M'.inv (d j.1)) →
        (G.Adj x v ↔ j.1 < m ∨ (ovM = true ∧ j.1 = m)) := by
      intro v j hvx hvy hvφ
      rw [← hA_iff j]
      constructor
      · intro h; exact ⟨v, hvx, hvy, hvφ, h⟩
      · rintro ⟨z, hzx, hzy, hzφ, hxz⟩
        have hzv : z = v := hπ_inj_out z v hzx hzy (φ.injective (hzφ.trans hvφ.symm))
        rwa [← hzv]
    have hG_y : ∀ {v : V} {j : Fin k}, v ≠ x → v ≠ y →
        φ (π v) = M'.vertOf (M'.inv (d j.1)) →
        (G.Adj y v ↔ m ≤ j.1 ∨ (ov0 = true ∧ j.1 = 0)) := by
      intro v j hvx hvy hvφ
      rw [← hB_iff j]
      constructor
      · intro h; exact ⟨v, hvx, hvy, hvφ, h⟩
      · rintro ⟨z, hzx, hzy, hzφ, hyz⟩
        have hzv : z = v := hπ_inj_out z v hzx hzy (φ.injective (hzφ.trans hvφ.symm))
        rwa [← hzv]
    have hR1_x : ∀ v : V, v ≠ x → v ≠ y →
        ((dartGraph ρ₁ α₁).Adj (e₁ x) (e₁ v) ↔
          ∃ j : Fin k, j.1 < m ∧ φ (π v) = M'.vertOf (M'.inv (d j.1))) := by
      intro v hvx hvy
      rw [dartGraph_adj_iff R₁.inv_involutive]
      change (toV₁ x ≠ toV₁ v ∧ ∃ z : D ⊕ Bool,
        dartVertMk ρ₁ z = toV₁ x ∧ dartVertMk ρ₁ (α₁ z) = toV₁ v) ↔ _
      constructor
      · rintro ⟨_, z, hz1, hz2⟩
        rcases z with e | c
        · rw [htoV₁_x, dartVertMk_eq_iff] at hz1
          have he_v0 : M'.vertOf e = v₀ := by
            by_contra hne
            have hnot : ¬ M'.rot.SameCycle e d₀ := fun h ↦ hne ((M'.vertOf_eq_iff.mpr h).trans hd₀)
            obtain ⟨_, hEq, _⟩ := (hout_sc e hnot (Sum.inr false)).mp hz1; cases hEq
          obtain ⟨j, hdj⟩ := hd_idx e he_v0
          have hjm : j.1 < m := by
            by_contra hge
            have hB := hB_sc j.1 (by omega) j.2
            rw [hdj] at hB
            exact hft_disj (hz1.symm.trans hB)
          refine ⟨j, hjm, ?_⟩
          rw [htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec, splitInv_inl,
            dartVertMk_eq_iff] at hz2
          have hnot_inv : ¬ M'.rot.SameCycle (M'.inv e) d₀ := fun h ↦
            M'.no_loops e (M'.vertOf_eq_iff.mp (he_v0.trans hd₀.symm) |>.trans h.symm)
          obtain ⟨e', hEq, hsc⟩ := (hout_sc (M'.inv e) hnot_inv _).mp hz2
          have hspec := (hex_rep (φ (π v))).choose_spec
          rw [← hspec, M'.vertOf_eq_iff, hdj]
          exact (Sum.inl.inj hEq ▸ hsc).symm
        · cases c
          · rw [splitInv_inr_false, htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec,
              dartVertMk_eq_iff] at hz2
            have hspec := (hex_rep (φ (π v))).choose_spec
            have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π v))).choose d₀ := fun h ↦
              hφ_ne v hvx hvy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
            obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr true)).mp hz2.symm; cases hEq
          · rw [htoV₁_x, dartVertMk_eq_iff] at hz1; exact absurd hz1.symm hft_disj
      · rintro ⟨j, hjm, hvφ⟩
        refine ⟨fun h ↦ hvx (e₁.injective h.symm), Sum.inl (d j.1), ?_, ?_⟩
        · rw [htoV₁_x, dartVertMk_eq_iff]; exact hA_sc j.1 hjm
        · rw [splitInv_inl, htoV₁_out hvx hvy hvφ.symm]
    have hR1_y : ∀ v : V, v ≠ x → v ≠ y →
        ((dartGraph ρ₁ α₁).Adj (e₁ y) (e₁ v) ↔
          ∃ j : Fin k, m ≤ j.1 ∧ φ (π v) = M'.vertOf (M'.inv (d j.1))) := by
      intro v hvx hvy
      rw [dartGraph_adj_iff R₁.inv_involutive]
      change (toV₁ y ≠ toV₁ v ∧ ∃ z : D ⊕ Bool,
        dartVertMk ρ₁ z = toV₁ y ∧ dartVertMk ρ₁ (α₁ z) = toV₁ v) ↔ _
      constructor
      · rintro ⟨_, z, hz1, hz2⟩
        rcases z with e | c
        · rw [htoV₁_y, dartVertMk_eq_iff] at hz1
          have he_v0 : M'.vertOf e = v₀ := by
            by_contra hne
            have hnot : ¬ M'.rot.SameCycle e d₀ := fun h ↦ hne ((M'.vertOf_eq_iff.mpr h).trans hd₀)
            obtain ⟨_, hEq, _⟩ := (hout_sc e hnot (Sum.inr true)).mp hz1; cases hEq
          obtain ⟨j, hdj⟩ := hd_idx e he_v0
          have hjm : m ≤ j.1 := by
            by_contra hlt
            have hA := hA_sc j.1 (by omega)
            rw [hdj] at hA
            exact hft_disj (hA.symm.trans hz1)
          refine ⟨j, hjm, ?_⟩
          rw [htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec, splitInv_inl,
            dartVertMk_eq_iff] at hz2
          have hnot_inv : ¬ M'.rot.SameCycle (M'.inv e) d₀ := fun h ↦
            M'.no_loops e (M'.vertOf_eq_iff.mp (he_v0.trans hd₀.symm) |>.trans h.symm)
          obtain ⟨e', hEq, hsc⟩ := (hout_sc (M'.inv e) hnot_inv _).mp hz2
          have hspec := (hex_rep (φ (π v))).choose_spec
          rw [← hspec, M'.vertOf_eq_iff, hdj]
          exact (Sum.inl.inj hEq ▸ hsc).symm
        · cases c
          · rw [htoV₁_y, dartVertMk_eq_iff] at hz1; exact absurd hz1 hft_disj
          · rw [splitInv_inr_true, htoV₁_out hvx hvy (hex_rep (φ (π v))).choose_spec,
              dartVertMk_eq_iff] at hz2
            have hspec := (hex_rep (φ (π v))).choose_spec
            have hnot : ¬ M'.rot.SameCycle (hex_rep (φ (π v))).choose d₀ := fun h ↦
              hφ_ne v hvx hvy (hspec.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
            obtain ⟨_, hEq, _⟩ := (hout_sc _ hnot (Sum.inr false)).mp hz2.symm; cases hEq
      · rintro ⟨j, hjm, hvφ⟩
        refine ⟨fun h ↦ hvy (e₁.injective h.symm), Sum.inl (d j.1), ?_, ?_⟩
        · rw [htoV₁_y, dartVertMk_eq_iff]; exact hB_sc j.1 hjm j.2
        · rw [splitInv_inl, htoV₁_out hvx hvy hvφ.symm]
    have hR1_xy : (dartGraph ρ₁ α₁).Adj (e₁ x) (e₁ y) := by
      rw [dartGraph_adj_iff R₁.inv_involutive]
      refine ⟨fun h ↦ hxy.ne (e₁.injective h), Sum.inr false, htoV₁_x.symm, ?_⟩
      rw [splitInv_inr_false]; exact htoV₁_y.symm
    -- Combine all vertex-pair cases using symmetry
    have hcase_x : ∀ v : V, v ≠ x → v ≠ y →
        ((dartGraph ρ₁ α₁).Adj (e₁ x) (e₁ v) ↔ G.Adj x v ∧ ¬ (ovM = true ∧ v = wm)) := by
      intro v hvx hvy
      rw [hR1_x v hvx hvy]
      constructor
      · rintro ⟨j, hjm, hvφ⟩
        have hxv : G.Adj x v := (hG_x hvx hvy hvφ).mpr (Or.inl hjm)
        refine ⟨hxv, fun ⟨_, hvm⟩ ↦ ?_⟩
        have hEq : M'.vertOf (M'.inv (d j.1)) = M'.vertOf (M'.inv (d m)) :=
          hvφ.symm.trans (hvm ▸ hwm_φ)
        have hd_eq : d j.1 = d m := M'.no_parallel _ _
          (M'.vertOf_eq_iff.mp ((hd_v j.1).trans (hd_v m).symm)) (M'.vertOf_eq_iff.mp hEq)
        have hget : (permCycleList M'.rot d₀)[j.1]'(hk_len.symm ▸ j.2) =
            (permCycleList M'.rot d₀)[m]'hmk' := by simpa [d] using hd_eq
        have hfin : (⟨j.1, hk_len.symm ▸ j.2⟩ : Fin (permCycleList M'.rot d₀).length) =
            ⟨m, hmk'⟩ := (List.nodup_iff_injective_getElem.mp (permCycleList_nodup M'.rot d₀)) hget
        have : j.1 = m := congrArg Fin.val hfin
        omega
      · rintro ⟨hxv, hnot_wm⟩
        have hM_adj : M'.graph.Adj v₀ (φ (π v)) := by
          dsimp only [v₀]
          rw [φ.map_rel_iff, contractEdge_adj_iff]
          exact ⟨fun hEq ↦ hφ_ne v hvx hvy (congrArg φ hEq.symm), x, v, hxv, rfl, rfl⟩
        obtain ⟨_, e, he1, he2⟩ := M'.graph_adj_iff.mp hM_adj
        obtain ⟨j, hdj⟩ := hd_idx e he1
        have hvφ : φ (π v) = M'.vertOf (M'.inv (d j.1)) := by rw [hdj]; exact he2.symm
        rcases (hG_x hvx hvy hvφ).mp hxv with hjm | ⟨hov, hjeq⟩
        · exact ⟨j, hjm, hvφ⟩
        · exfalso
          have hvm : v = wm := hπ_inj_out v wm hvx hvy (φ.injective (by
            rw [hvφ, hjeq, ← hwm_φ]))
          exact hnot_wm ⟨hov, hvm⟩
    have hcase_y : ∀ v : V, v ≠ x → v ≠ y →
        ((dartGraph ρ₁ α₁).Adj (e₁ y) (e₁ v) ↔ G.Adj y v ∧ ¬ (ov0 = true ∧ v = w0)) := by
      intro v hvx hvy
      rw [hR1_y v hvx hvy]
      constructor
      · rintro ⟨j, hjm, hvφ⟩
        have hyv : G.Adj y v := (hG_y hvx hvy hvφ).mpr (Or.inl hjm)
        refine ⟨hyv, fun ⟨_, hv0⟩ ↦ ?_⟩
        have hEq : M'.vertOf (M'.inv (d j.1)) = M'.vertOf (M'.inv (d 0)) :=
          hvφ.symm.trans (hv0 ▸ hw0_φ)
        have hd_eq : d j.1 = d 0 := M'.no_parallel _ _
          (M'.vertOf_eq_iff.mp ((hd_v j.1).trans (hd_v 0).symm)) (M'.vertOf_eq_iff.mp hEq)
        have hget : (permCycleList M'.rot d₀)[j.1]'(hk_len.symm ▸ j.2) =
            (permCycleList M'.rot d₀)[0]'(by omega) := by simpa [d] using hd_eq
        have hfin : (⟨j.1, hk_len.symm ▸ j.2⟩ : Fin (permCycleList M'.rot d₀).length) =
            ⟨0, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp (permCycleList_nodup M'.rot d₀)) hget
        have : j.1 = 0 := congrArg Fin.val hfin
        omega
      · rintro ⟨hyv, hnot_w0⟩
        have hM_adj : M'.graph.Adj v₀ (φ (π v)) := by
          dsimp only [v₀]
          rw [φ.map_rel_iff, contractEdge_adj_iff]
          exact ⟨fun hEq ↦ hφ_ne v hvx hvy (congrArg φ hEq.symm), y, v, hyv, hπ_xy.symm, rfl⟩
        obtain ⟨_, e, he1, he2⟩ := M'.graph_adj_iff.mp hM_adj
        obtain ⟨j, hdj⟩ := hd_idx e he1
        have hvφ : φ (π v) = M'.vertOf (M'.inv (d j.1)) := by rw [hdj]; exact he2.symm
        rcases (hG_y hvx hvy hvφ).mp hyv with hjm | ⟨hov, hjeq⟩
        · exact ⟨j, hjm, hvφ⟩
        · exfalso
          have hv0 : v = w0 := hπ_inj_out v w0 hvx hvy (φ.injective (by
            rw [hvφ, hjeq, ← hw0_φ]))
          exact hnot_w0 ⟨hov, hv0⟩
    intro u v
    by_cases hux : u = x <;> by_cases hvx : v = x
    · subst hux; subst hvx; simp
    · subst hux
      by_cases hvy : v = y
      · subst hvy; simp [hR1_xy, hxy, hwm_y.symm, hw0_x.symm, hxy.ne, hxy.ne.symm]
      · rw [hcase_x v hvx hvy]; simp [hxy.ne, hvy, hvx]
    · subst hvx
      by_cases huy : u = y
      · subst huy; simp [hR1_xy.symm, hxy.symm, hwm_y.symm, hw0_x.symm, hxy.ne, hxy.ne.symm]
      · rw [adj_comm, G.adj_comm, hcase_x u hux huy]; simp [hxy.ne, huy, hux]
    · by_cases huy : u = y <;> by_cases hvy : v = y
      · subst huy; subst hvy; simp
      · subst huy; rw [hcase_y v hvx hvy]; simp [hxy.ne.symm, hvy, hvx]
      · subst hvy; rw [adj_comm, G.adj_comm, hcase_y u hux huy]; simp [hxy.ne.symm, huy, hux]
      · -- Both u, v ∉ {x, y}
        have hout_iff : (dartGraph ρ₁ α₁).Adj (e₁ u) (e₁ v) ↔ M'.graph.Adj (φ (π u)) (φ (π v)) := by
          rw [dartGraph_adj_iff R₁.inv_involutive, M'.graph_adj_iff]
          constructor
          · rintro ⟨hne, z, hz1, hz2⟩
            refine ⟨fun hEq ↦ hne (congrArg e₁ (hπ_inj_out u v hux huy (φ.injective hEq))), ?_⟩
            rcases z with e | c
            · have hspecu := (hex_rep (φ (π u))).choose_spec
              have hspecv := (hex_rep (φ (π v))).choose_spec
              have hnotu : ¬ M'.rot.SameCycle (hex_rep (φ (π u))).choose d₀ := fun h ↦
                hφ_ne u hux huy (hspecu.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
              have hnotv : ¬ M'.rot.SameCycle (hex_rep (φ (π v))).choose d₀ := fun h ↦
                hφ_ne v hvx hvy (hspecv.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
              change dartVertMk ρ₁ (Sum.inl e) = toV₁ u at hz1
              change dartVertMk ρ₁ (Sum.inl (M'.inv e)) = toV₁ v at hz2
              rw [htoV₁_out hux huy hspecu, dartVertMk_eq_iff] at hz1
              rw [htoV₁_out hvx hvy hspecv, dartVertMk_eq_iff] at hz2
              obtain ⟨_, hEq1, hsc1⟩ := (hout_sc _ hnotu (Sum.inl e)).mp hz1.symm
              obtain ⟨_, hEq2, hsc2⟩ := (hout_sc _ hnotv (Sum.inl (M'.inv e))).mp hz2.symm
              exact ⟨e, (M'.vertOf_eq_iff.mpr (Sum.inl.inj hEq1 ▸ hsc1).symm).trans hspecu,
                (M'.vertOf_eq_iff.mpr (Sum.inl.inj hEq2 ▸ hsc2).symm).trans hspecv⟩
            · exfalso
              change dartVertMk ρ₁ (Sum.inr c) = toV₁ u at hz1
              rw [htoV₁_out hux huy (hex_rep (φ (π u))).choose_spec, dartVertMk_eq_iff] at hz1
              have hspecu := (hex_rep (φ (π u))).choose_spec
              have hnotu : ¬ M'.rot.SameCycle (hex_rep (φ (π u))).choose d₀ := fun h ↦
                hφ_ne u hux huy (hspecu.symm.trans ((M'.vertOf_eq_iff.mpr h).trans hd₀))
              obtain ⟨_, hEq, _⟩ := (hout_sc _ hnotu (Sum.inr c)).mp hz1.symm; cases hEq
          · rintro ⟨hne, e, he1, he2⟩
            refine ⟨fun hEq ↦ hne (by rw [e₁.injective hEq]), Sum.inl e, ?_, ?_⟩
            · exact (htoV₁_out hux huy he1).symm
            · rw [splitInv_inl]; exact (htoV₁_out hvx hvy he2).symm
        rw [hout_iff, hG_out hux huy hvx hvy]
        simp [hux, huy, hvx, hvy]
  -- Face-cycle facts in φ₁ = α₁ * ρ₁ = chordRot M'.faceRot a b
  have hφ₁_eq : R₁.inv * R₁.rot = chordRot M'.faceRot a b :=
    splitInv_mul_splitRot M'.rot M'.inv hab
  have hM'_face_a : M'.faceRot a = M'.inv (d m) := by
    change M'.inv (M'.rot ((M'.rot ^ (m - 1)) d₀)) = M'.inv ((M'.rot ^ m) d₀)
    congr 1; rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
  have hM'_face_b : M'.faceRot b = M'.inv (d 0) := by
    change M'.inv (M'.rot ((M'.rot ^ (k - 1)) d₀)) = M'.inv d₀
    congr 1
    rw [← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, ← hk_len,
      permCycleList_pow_length]
  have hface_a_m : (R₁.inv * R₁.rot).SameCycle (Sum.inl a) (Sum.inl (M'.inv (d m))) := by
    rw [hφ₁_eq, sameCycle_chordRot_inl_iff hab, ← hM'_face_a]; exact ⟨1, rfl⟩
  have hface_b_0 : (R₁.inv * R₁.rot).SameCycle (Sum.inl b) (Sum.inl (M'.inv (d 0))) := by
    rw [hφ₁_eq, sameCycle_chordRot_inl_iff hab, ← hM'_face_b]; exact ⟨1, rfl⟩
  have hface_ab_ne : ¬ (R₁.inv * R₁.rot).SameCycle (Sum.inl b) (Sum.inl a) := by
    rw [hφ₁_eq, sameCycle_chordRot_inl_iff hab]
    intro hsc
    have hEq := M'.same_vert_same_face_eq
      ((hd_v (k - 1)).trans (hd_v (m - 1)).symm) (M'.faceOf_eq_iff.mpr hsc)
    exact hab hEq.symm
  -- Vertex identifications for the chord endpoints
  have hva_x : dartVertMk R₁.rot (Sum.inl a) = e₁ x := by
    change dartVertMk ρ₁ (Sum.inl (d (m - 1))) = toV₁ x
    rw [htoV₁_x, dartVertMk_eq_iff]; exact hA_sc (m - 1) (by omega)
  have hvm_wm : dartVertMk R₁.rot (Sum.inl (M'.inv (d m))) = e₁ wm :=
    (htoV₁_out hwm_x hwm_y hwm_φ.symm).symm
  have hvb_y : dartVertMk R₁.rot (Sum.inl b) = e₁ y := by
    change dartVertMk ρ₁ (Sum.inl (d (k - 1))) = toV₁ y
    rw [htoV₁_y, dartVertMk_eq_iff]; exact hB_sc (k - 1) (by omega) (by omega)
  have hv0_w0 : dartVertMk R₁.rot (Sum.inl (M'.inv (d 0))) = e₁ w0 :=
    (htoV₁_out hw0_x hw0_y hw0_φ.symm).symm
  -- Conditionally add chord (x, wm) if ovM = true, then chord (y, w0) if ov0 = true
  cases hovM : ovM <;> cases hov0 : ov0
  · -- (false, false): R₁ already realizes G!
    have hiso : G ≃g dartGraph R₁.rot R₁.inv :=
      { toEquiv := e₁
        map_rel_iff' := fun {u v} ↦ by rw [hR1_adj u v, hovM, hov0]; simp }
    exact ⟨D ⊕ Bool, inferInstance, R₁.toPolyhedralMap hconn hiso, ⟨hiso⟩⟩
  · -- (false, true): add chord (b, inv d₀) for edge y ~ w0
    have hyw0 : G.Adj y w0 := by
      have h := (hB_iff ⟨0, by omega⟩).mpr (Or.inr ⟨hov0, rfl⟩)
      obtain ⟨z, hzx, hzy, hzφ, hyz⟩ := h
      rwa [hπ_inj_out z w0 hzx hzy (φ.injective (hzφ.trans hw0_φ.symm))] at hyz
    have hne_b0 : dartVertMk R₁.rot (Sum.inl b) ≠ dartVertMk R₁.rot (Sum.inl (M'.inv (d 0))) := by
      rw [hvb_y, hv0_w0]; exact fun h ↦ hw0_y (e₁.injective h).symm
    have hnadj_b0 : ¬ (dartGraph R₁.rot R₁.inv).Adj
        (dartVertMk R₁.rot (Sum.inl b)) (dartVertMk R₁.rot (Sum.inl (M'.inv (d 0)))) := by
      rw [hvb_y, hv0_w0, hR1_adj y w0, hov0]; simp
    let R₂ := R₁.addChord (Sum.inl b) (Sum.inl (M'.inv (d 0))) hface_b_0 hne_b0 hnadj_b0
    have hne_d : (Sum.inl b : D ⊕ Bool) ≠ Sum.inl (M'.inv (d 0)) := fun h ↦ hne_b0 (congrArg _ h)
    let e₂ : V ≃ dartVert R₂.rot := e₁.trans (chordVertEquiv R₁.rot hne_d)
    have hiso : G ≃g dartGraph R₂.rot R₂.inv :=
      { toEquiv := e₂
        map_rel_iff' := fun {u v} ↦ by
          change (dartGraph (chordRot R₁.rot _ _) (splitInv R₁.inv)).Adj
            (chordVertEquiv R₁.rot hne_d (e₁ u)) (chordVertEquiv R₁.rot hne_d (e₁ v)) ↔ G.Adj u v
          rw [dartGraph_chord_adj_iff R₁.inv_involutive hne_d, hR1_adj u v, hvb_y, hv0_w0,
            hovM, hov0]
          constructor
          · rintro (⟨h, _, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · exact h
            · rw [e₁.injective h1, e₁.injective h2]; exact hyw0
            · rw [e₁.injective h1, e₁.injective h2]; exact hyw0.symm
          · intro huv
            by_cases hcase : (u = y ∧ v = w0) ∨ (u = w0 ∧ v = y)
            · right
              refine ⟨fun h ↦ huv.ne (e₁.injective h), ?_⟩
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · left; simp [huv, hcase] }
    exact ⟨(D ⊕ Bool) ⊕ Bool, inferInstance, R₂.toPolyhedralMap hconn hiso, ⟨hiso⟩⟩
  · -- (true, false): add chord (a, inv d_m) for edge x ~ wm
    have hxwm : G.Adj x wm := by
      have h := (hA_iff ⟨m, hmk⟩).mpr (Or.inr ⟨hovM, rfl⟩)
      obtain ⟨z, hzx, hzy, hzφ, hxz⟩ := h
      rwa [hπ_inj_out z wm hzx hzy (φ.injective (hzφ.trans hwm_φ.symm))] at hxz
    have hne_am : dartVertMk R₁.rot (Sum.inl a) ≠ dartVertMk R₁.rot (Sum.inl (M'.inv (d m))) := by
      rw [hva_x, hvm_wm]; exact fun h ↦ hwm_x (e₁.injective h).symm
    have hnadj_am : ¬ (dartGraph R₁.rot R₁.inv).Adj
        (dartVertMk R₁.rot (Sum.inl a)) (dartVertMk R₁.rot (Sum.inl (M'.inv (d m)))) := by
      rw [hva_x, hvm_wm, hR1_adj x wm, hovM]; simp
    let R₂ := R₁.addChord (Sum.inl a) (Sum.inl (M'.inv (d m))) hface_a_m hne_am hnadj_am
    have hne_d : (Sum.inl a : D ⊕ Bool) ≠ Sum.inl (M'.inv (d m)) := fun h ↦ hne_am (congrArg _ h)
    let e₂ : V ≃ dartVert R₂.rot := e₁.trans (chordVertEquiv R₁.rot hne_d)
    have hiso : G ≃g dartGraph R₂.rot R₂.inv :=
      { toEquiv := e₂
        map_rel_iff' := fun {u v} ↦ by
          change (dartGraph (chordRot R₁.rot _ _) (splitInv R₁.inv)).Adj
            (chordVertEquiv R₁.rot hne_d (e₁ u)) (chordVertEquiv R₁.rot hne_d (e₁ v)) ↔ G.Adj u v
          rw [dartGraph_chord_adj_iff R₁.inv_involutive hne_d, hR1_adj u v, hva_x, hvm_wm,
            hovM, hov0]
          constructor
          · rintro (⟨h, _, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · exact h
            · rw [e₁.injective h1, e₁.injective h2]; exact hxwm
            · rw [e₁.injective h1, e₁.injective h2]; exact hxwm.symm
          · intro huv
            by_cases hcase : (u = x ∧ v = wm) ∨ (u = wm ∧ v = x)
            · right
              refine ⟨fun h ↦ huv.ne (e₁.injective h), ?_⟩
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · left; simp [huv, hcase] }
    exact ⟨(D ⊕ Bool) ⊕ Bool, inferInstance, R₂.toPolyhedralMap hconn hiso, ⟨hiso⟩⟩
  · -- (true, true): add chord (a, inv d_m) then chord (inl b, inl (inv d_0))
    have hxwm : G.Adj x wm := by
      have h := (hA_iff ⟨m, hmk⟩).mpr (Or.inr ⟨hovM, rfl⟩)
      obtain ⟨z, hzx, hzy, hzφ, hxz⟩ := h
      rwa [hπ_inj_out z wm hzx hzy (φ.injective (hzφ.trans hwm_φ.symm))] at hxz
    have hyw0 : G.Adj y w0 := by
      have h := (hB_iff ⟨0, by omega⟩).mpr (Or.inr ⟨hov0, rfl⟩)
      obtain ⟨z, hzx, hzy, hzφ, hyz⟩ := h
      rwa [hπ_inj_out z w0 hzx hzy (φ.injective (hzφ.trans hw0_φ.symm))] at hyz
    have hne_am : dartVertMk R₁.rot (Sum.inl a) ≠ dartVertMk R₁.rot (Sum.inl (M'.inv (d m))) := by
      rw [hva_x, hvm_wm]; exact fun h ↦ hwm_x (e₁.injective h).symm
    have hnadj_am : ¬ (dartGraph R₁.rot R₁.inv).Adj
        (dartVertMk R₁.rot (Sum.inl a)) (dartVertMk R₁.rot (Sum.inl (M'.inv (d m)))) := by
      rw [hva_x, hvm_wm, hR1_adj x wm, hovM]; simp
    let R₂ := R₁.addChord (Sum.inl a) (Sum.inl (M'.inv (d m))) hface_a_m hne_am hnadj_am
    have hne_d1 : (Sum.inl a : D ⊕ Bool) ≠ Sum.inl (M'.inv (d m)) := fun h ↦ hne_am (congrArg _ h)
    let e₂ : V ≃ dartVert R₂.rot := e₁.trans (chordVertEquiv R₁.rot hne_d1)
    have hface_b_0' : (R₂.inv * R₂.rot).SameCycle (Sum.inl (Sum.inl b))
        (Sum.inl (Sum.inl (M'.inv (d 0)))) := by
      change (splitInv R₁.inv * chordRot R₁.rot _ _).SameCycle _ _
      rw [splitInv_mul_chordRot R₁.rot R₁.inv hne_d1]
      exact splitRot_preserves_other_cycle hface_a_m hface_ab_ne hface_b_0
    have hne_b0' : dartVertMk R₂.rot (Sum.inl (Sum.inl b)) ≠
        dartVertMk R₂.rot (Sum.inl (Sum.inl (M'.inv (d 0)))) := by
      change chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl b)) ≠
        chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl (M'.inv (d 0))))
      rw [hvb_y, hv0_w0]
      exact fun h ↦ hw0_y (e₂.injective h).symm
    have hnadj_b0' : ¬ (dartGraph R₂.rot R₂.inv).Adj
        (dartVertMk R₂.rot (Sum.inl (Sum.inl b)))
        (dartVertMk R₂.rot (Sum.inl (Sum.inl (M'.inv (d 0))))) := by
      change ¬ (dartGraph (chordRot R₁.rot _ _) (splitInv R₁.inv)).Adj
        (chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl b)))
        (chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl (M'.inv (d 0)))))
      rw [dartGraph_chord_adj_iff R₁.inv_involutive hne_d1, hvb_y, hv0_w0, hva_x, hvm_wm,
        hR1_adj y w0, hov0]
      rintro (⟨_, _, h⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
      · exact h ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact hxy.ne (e₁.injective h1).symm
      · exact hw0_x (e₁.injective h2)
    let R₃ := R₂.addChord (Sum.inl (Sum.inl b)) (Sum.inl (Sum.inl (M'.inv (d 0))))
      hface_b_0' hne_b0' hnadj_b0'
    have hne_d2 : (Sum.inl (Sum.inl b) : (D ⊕ Bool) ⊕ Bool) ≠
        Sum.inl (Sum.inl (M'.inv (d 0))) := fun h ↦ hne_b0' (congrArg _ h)
    let e₃ : V ≃ dartVert R₃.rot := e₂.trans (chordVertEquiv R₂.rot hne_d2)
    have hiso : G ≃g dartGraph R₃.rot R₃.inv :=
      { toEquiv := e₃
        map_rel_iff' := fun {u v} ↦ by
          change (dartGraph (chordRot R₂.rot _ _) (splitInv R₂.inv)).Adj
            (chordVertEquiv R₂.rot hne_d2 (e₂ u)) (chordVertEquiv R₂.rot hne_d2 (e₂ v)) ↔ G.Adj u v
          rw [dartGraph_chord_adj_iff R₂.inv_involutive hne_d2]
          have h1 : dartVertMk R₂.rot (Sum.inl (Sum.inl b)) = e₂ y := by
            change chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl b)) = _
            rw [hvb_y]; rfl
          have h2 : dartVertMk R₂.rot (Sum.inl (Sum.inl (M'.inv (d 0)))) = e₂ w0 := by
            change chordVertEquiv R₁.rot hne_d1 (dartVertMk R₁.rot (Sum.inl (M'.inv (d 0)))) = _
            rw [hv0_w0]; rfl
          rw [h1, h2]
          change (dartGraph (chordRot R₁.rot _ _) (splitInv R₁.inv)).Adj
            (chordVertEquiv R₁.rot hne_d1 (e₁ u)) (chordVertEquiv R₁.rot hne_d1 (e₁ v)) ∨ _ ↔ _
          rw [dartGraph_chord_adj_iff R₁.inv_involutive hne_d1, hR1_adj u v, hva_x, hvm_wm,
            hovM, hov0]
          constructor
          · rintro ((⟨h, _, _⟩ | ⟨_, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩) | ⟨_, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩)
            · exact h
            · rw [e₁.injective h1', e₁.injective h2']; exact hxwm
            · rw [e₁.injective h1', e₁.injective h2']; exact hxwm.symm
            · rw [e₂.injective h1', e₂.injective h2']; exact hyw0
            · rw [e₂.injective h1', e₂.injective h2']; exact hyw0.symm
          · intro huv
            by_cases hcy : (u = y ∧ v = w0) ∨ (u = w0 ∧ v = y)
            · right
              refine ⟨fun h ↦ huv.ne (e₂.injective h), ?_⟩
              rcases hcy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · left
              by_cases hcx : (u = x ∧ v = wm) ∨ (u = wm ∧ v = x)
              · right
                refine ⟨fun h ↦ huv.ne (e₁.injective h), ?_⟩
                rcases hcx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
              · left; simp [huv, hcx, hcy] }
    exact ⟨((D ⊕ Bool) ⊕ Bool) ⊕ Bool, inferInstance, R₃.toPolyhedralMap hconn hiso, ⟨hiso⟩⟩

/-- Strong induction on `n` proving every $3$-connected Wagner-planar graph on `Fin n` is realized
by a `PolyhedralMap`. -/
private theorem exists_polyhedralMap_of_fin :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsVertexConnected 3 → G.IsWagnerPlanar →
      ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D), Nonempty (G ≃g M.graph) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hconn hplan
    have hn4 : 4 ≤ n := by
      have hgt := (isVertexConnected_iff.mp hconn).1
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hgt
      exact_mod_cast hgt
    by_cases h4 : n = 4
    · subst h4; exact exists_polyhedralMap_of_card_four G hconn
    · have hn5 : 5 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      obtain ⟨x, y, hxy, hconn'⟩ :=
        poly_exists_contractible_edge_of_vconn3 hconn hn5
      let G' := G.contractEdge s(x, y)
      have hplan' : G'.IsWagnerPlanar := hplan.of_isMinor hxy.isMinor_contractEdge
      have hcard' : Nat.card (Quotient (edgeSetoid s(x, y))) + 1 = n := by
        simpa [Nat.card_eq_fintype_card] using hxy.natCard_quotient_edgeSetoid_add_one
      have hfin' : Finite (Quotient (edgeSetoid s(x, y))) :=
        Finite.of_surjective (contractProj s(x, y)) Quotient.mk_surjective
      let eQ := Finite.equivFin (Quotient (edgeSetoid s(x, y)))
      let m_n := Nat.card (Quotient (edgeSetoid s(x, y)))
      have hmn_lt : m_n < n := by omega
      let G'' : SimpleGraph (Fin m_n) := G'.map eQ
      have hisoQ : G' ≃g G'' := Iso.map eQ G'
      obtain ⟨D, instD, M', ⟨φ''⟩⟩ := ih m_n hmn_lt G''
        (hisoQ.isVertexConnected_iff.mpr hconn') (hisoQ.isWagnerPlanar_iff.mp hplan')
      classical
      let φ : G' ≃g M'.graph := hisoQ.trans φ''
      let π := contractProj s(x, y)
      let v₀ := φ (π x)
      obtain ⟨d₀, hd₀'⟩ := Quotient.exists_rep v₀
      have hd₀ : M'.vertOf d₀ = v₀ := hd₀'
      let k := M'.degree v₀
      have hk3 : 3 ≤ k := M'.three_le_degree v₀
      have hk0 : 0 < k := by omega
      have hk_len : (permCycleList M'.rot d₀).length = k := by
        dsimp only [k]
        rw [permCycleList_length, M'.degree_def]
        congr 1; ext e'
        simp only [Set.mem_ofPred_eq, ← hd₀, M'.vertOf_eq_iff]
        exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
      -- Extract the neighbor cycle C around v₀ in M'.graph - {v₀}
      obtain ⟨C, idx, hC_nodup, hC_len, hC_ne, hC_adj, hidx_mono, hidx_eq⟩ :=
        M'.exists_neighbor_cycle v₀ d₀ hd₀
      have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
      have hπ_inj_out : ∀ z₁ z₂ : Fin n, z₁ ≠ x → z₁ ≠ y → π z₁ = π z₂ → z₁ = z₂ := by
        intro z₁ z₂ h1x h1y hEq
        rcases contractProj_eq_iff.mp hEq with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl h1x
          · exact absurd rfl h1y
      -- Lift vertices u ≠ v₀ of M' uniquely to V \ {x, y}
      have hlift_ex : ∀ u : M'.Vert, ∃ z : Fin n, φ (π z) = u := fun u ↦ by
        obtain ⟨z, hz⟩ := Quotient.exists_rep (φ.symm u)
        exact ⟨z, by change φ (Quotient.mk _ z) = u; rw [hz, φ.apply_symm_apply]⟩
      let lift : M'.Vert → Fin n := fun u ↦ (hlift_ex u).choose
      have hlift_φ : ∀ u : M'.Vert, φ (π (lift u)) = u := fun u ↦ (hlift_ex u).choose_spec
      have hlift_ne : ∀ u : M'.Vert, u ≠ v₀ → lift u ≠ x ∧ lift u ≠ y := fun u hu ↦
        ⟨fun h ↦ hu ((hlift_φ u).symm.trans (by rw [h])),
         fun h ↦ hu ((hlift_φ u).symm.trans (by rw [h, ← hπ_xy]))⟩
      let L : List (Fin n) := C.map lift
      have hL_len : L.length = C.length := List.length_map _
      have hL_nodup : L.Nodup := by
        rw [List.nodup_map_iff_inj_on hC_nodup]
        intro u₁ hu₁ u₂ hu₂ hEq
        rw [← hlift_φ u₁, ← hlift_φ u₂, hEq]
      have hL_disj : ∀ z ∈ L, z ≠ x ∧ z ≠ y := by
        intro z hz
        obtain ⟨u, huC, rfl⟩ := List.mem_map.mp hz
        exact hlift_ne u (hC_ne u huC)
      have hL_cyc : ∀ i : Fin L.length,
          G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))) := by
        intro i
        have hiC : i.1 < C.length := hL_len ▸ i.2
        have hi2 : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hadjM := hC_adj ⟨i.1, hiC⟩
        have hG' : G'.Adj (π (lift C[i.1])) (π (lift C[(i.1 + 1) % C.length])) := by
          rw [← φ.map_rel_iff, hlift_φ, hlift_φ]; exact hadjM
        obtain ⟨_, p, q, hpq, hp, hq⟩ := contractEdge_adj_iff.mp hG'
        have h1 := hlift_ne C[i.1] (hC_ne _ (List.getElem_mem hiC))
        have h2 := hlift_ne C[(i.1 + 1) % C.length] (hC_ne _ (List.getElem_mem hi2))
        have hp_eq := hπ_inj_out _ _ h1.1 h1.2 hp.symm
        have hq_eq := hπ_inj_out _ _ h2.1 h2.2 hq.symm
        simp only [L, Fin.getElem_fin, List.getElem_map, List.length_map]
        rw [hp_eq, hq_eq]
        exact hpq
      -- Define A, B : Finset (Fin k)
      let w : Fin k → Fin n := fun j ↦ lift (M'.vertOf (M'.inv ((M'.rot ^ j.1) d₀)))
      have hw_ne : ∀ j : Fin k, w j ≠ x ∧ w j ≠ y := fun j ↦
        hlift_ne _ (by
          have hdv : M'.vertOf ((M'.rot ^ j.1) d₀) = v₀ := by
            rw [← hd₀]; exact M'.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j.1, by simp⟩)
          rw [← hdv]; exact M'.vertOf_inv_ne _)
      have hw_L : ∀ j : Fin k, ∃ hj : idx j < L.length, L[idx j]'hj = w j := fun j ↦ by
        obtain ⟨hjC, hEq⟩ := hidx_eq j
        refine ⟨hL_len.symm ▸ hjC, ?_⟩
        simp only [L, List.getElem_map, hEq, w]
      let A : Finset (Fin k) := Finset.univ.filter fun j ↦ G.Adj x (w j)
      let B : Finset (Fin k) := Finset.univ.filter fun j ↦ G.Adj y (w j)
      have hcov : A ∪ B = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
        have hM_adj : M'.graph.Adj v₀ (φ (π (w j))) := by
          rw [hlift_φ]
          have hdv : M'.vertOf ((M'.rot ^ j.1) d₀) = v₀ := by
            rw [← hd₀]; exact M'.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j.1, by simp⟩)
          rw [← hdv]; exact M'.graph_adj_of_dart _
        obtain ⟨_, p, q, hpq, hp, hq⟩ := contractEdge_adj_iff.mp (φ.map_rel_iff.mp hM_adj)
        have hq_eq : q = w j := (hπ_inj_out _ _ (hw_ne j).1 (hw_ne j).2 hq.symm).symm
        rw [hq_eq] at hpq
        rcases contractProj_eq_iff.mp hp with rfl | hpair
        · exact Or.inl hpq
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl hpq
          · exact Or.inr hpq
      have hA_card : 2 ≤ A.card := by
        have hdeg := poly_three_le_degree_of_vconn3 hconn x
        let Nx := (Finset.univ.filter fun u : Fin n ↦ G.Adj x u).erase y
        have hNx2 : 2 ≤ Nx.card := by
          have hmem : y ∈ Finset.univ.filter fun u : Fin n ↦ G.Adj x u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          rw [Finset.card_erase_of_mem hmem]; omega
        have hsub : Nx ⊆ A.image w := by
          intro z hz
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          have hxz : G.Adj x z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
          have hzx : z ≠ x := hxz.ne.symm
          have hM_adj : M'.graph.Adj v₀ (φ (π z)) := by
            dsimp only [v₀]
            rw [φ.map_rel_iff, contractEdge_adj_iff]
            exact ⟨fun hEq ↦ hzx (hπ_inj_out z x hzx hzy hEq.symm), x, z, hxz, rfl, rfl⟩
          obtain ⟨_, e, he1, he2⟩ := M'.graph_adj_iff.mp hM_adj
          have hsc : M'.rot.SameCycle d₀ e := M'.vertOf_eq_iff.mp (hd₀.trans he1.symm)
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((mem_permCycleList_iff M'.rot d₀ e).mpr hsc)
          let j : Fin k := ⟨i, hk_len ▸ hi⟩
          have hdj : (M'.rot ^ j.1) d₀ = e := by simpa using hget
          have hwz : w j = z := by
            apply hπ_inj_out (w j) z (hw_ne j).1 (hw_ne j).2
            apply φ.injective
            rw [hlift_φ, hdj, he2]
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz.symm ▸ hxz⟩, hwz⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      have hB_card : 2 ≤ B.card := by
        have hdeg := poly_three_le_degree_of_vconn3 hconn y
        let Ny := (Finset.univ.filter fun u : Fin n ↦ G.Adj y u).erase x
        have hNy2 : 2 ≤ Ny.card := by
          have hmem : x ∈ Finset.univ.filter fun u : Fin n ↦ G.Adj y u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
          rw [Finset.card_erase_of_mem hmem]; omega
        have hsub : Ny ⊆ B.image w := by
          intro z hz
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hyz : G.Adj y z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
          have hzy : z ≠ y := hyz.ne.symm
          have hM_adj : M'.graph.Adj v₀ (φ (π z)) := by
            dsimp only [v₀]
            rw [φ.map_rel_iff, contractEdge_adj_iff]
            exact ⟨fun hEq ↦ hzx (hπ_inj_out z x hzx hzy hEq.symm), y, z, hyz, hπ_xy.symm, rfl⟩
          obtain ⟨_, e, he1, he2⟩ := M'.graph_adj_iff.mp hM_adj
          have hsc : M'.rot.SameCycle d₀ e := M'.vertOf_eq_iff.mp (hd₀.trans he1.symm)
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((mem_permCycleList_iff M'.rot d₀ e).mpr hsc)
          let j : Fin k := ⟨i, hk_len ▸ hi⟩
          have hdj : (M'.rot ^ j.1) d₀ = e := by simpa using hget
          have hwz : w j = z := by
            apply hπ_inj_out (w j) z (hw_ne j).1 (hw_ne j).2
            apply φ.injective
            rw [hlift_φ, hdj, he2]
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz.symm ▸ hyz⟩, hwz⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      -- Exclude 3-overlap via K₅ minor
      have hno3 : ¬ HasThreeOverlap A B := by
        rintro ⟨c₀, c₁, c₂, h01, h12, h0A, h0B, h1A, h1B, h2A, h2B⟩
        obtain ⟨hi0, heq0⟩ := hw_L c₀
        obtain ⟨hi1, heq1⟩ := hw_L c₁
        obtain ⟨hi2, heq2⟩ := hw_L c₂
        exact hplan.not_isMinor_completeGraph_fin5
          (isMinor_completeGraph_fin5_of_cycle_three_common hxy hL_nodup hL_disj hL_cyc
            (hidx_mono h01) (hidx_mono h12) hi2
            (heq0.symm ▸ (Finset.mem_filter.mp h0A).2)
            (heq0.symm ▸ (Finset.mem_filter.mp h0B).2)
            (heq1.symm ▸ (Finset.mem_filter.mp h1A).2)
            (heq1.symm ▸ (Finset.mem_filter.mp h1B).2)
            (heq2.symm ▸ (Finset.mem_filter.mp h2A).2)
            (heq2.symm ▸ (Finset.mem_filter.mp h2B).2))
      -- Exclude 4-alternation via K₃,₃ minor
      have hnoAlt : ¬ HasAlternatingPair A B := by
        rintro ⟨c₀, c₁, c₂, c₃, h01, h12, h23, hmem⟩
        obtain ⟨hi0, heq0⟩ := hw_L c₀
        obtain ⟨hi1, heq1⟩ := hw_L c₁
        obtain ⟨hi2, heq2⟩ := hw_L c₂
        obtain ⟨hi3, heq3⟩ := hw_L c₃
        rcases hmem with ⟨h0A, h1B, h2A, h3B⟩ | ⟨h0B, h1A, h2B, h3A⟩
        · exact hplan.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_completeBipartiteGraph_fin3_of_cycle_four_alternating hxy hL_nodup hL_disj
              hL_cyc (hidx_mono h01) (hidx_mono h12) (hidx_mono h23) hi3
              (heq0.symm ▸ (Finset.mem_filter.mp h0A).2)
              (heq1.symm ▸ (Finset.mem_filter.mp h1B).2)
              (heq2.symm ▸ (Finset.mem_filter.mp h2A).2)
              (heq3.symm ▸ (Finset.mem_filter.mp h3B).2))
        · exact hplan.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_completeBipartiteGraph_fin3_of_cycle_four_alternating hxy.symm hL_nodup
              (fun z hz ↦ ⟨(hL_disj z hz).2, (hL_disj z hz).1⟩) hL_cyc
              (hidx_mono h01) (hidx_mono h12) (hidx_mono h23) hi3
              (heq0.symm ▸ (Finset.mem_filter.mp h0B).2)
              (heq1.symm ▸ (Finset.mem_filter.mp h1A).2)
              (heq2.symm ▸ (Finset.mem_filter.mp h2B).2)
              (heq3.symm ▸ (Finset.mem_filter.mp h3A).2))
      -- Apply Cyclic Interval Partition Lemma and rotate starting dart to d₀' = (M'.rot ^ r) d₀
      obtain ⟨r, m, ovM, ov0, hm1, hmk, hA_sh, hB_sh⟩ :=
        cyclic_interval_partition hk3 hcov hA_card hB_card hno3 hnoAlt
      let d₀' := (M'.rot ^ r) d₀
      have hd₀' : M'.vertOf d₀' = v₀ := by
        rw [← hd₀]; exact M'.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨r, by simp [d₀']⟩)
      have hpow_rot : ∀ j : Fin k, (M'.rot ^ j.1) d₀' = (M'.rot ^ (rotFin hk0 r j).1) d₀ := by
        intro j
        have hpow_k : (M'.rot ^ k) d₀ = d₀ := hk_len ▸ permCycleList_pow_length M'.rot d₀
        have hpow_mod : ∀ t : ℕ, (M'.rot ^ t) d₀ = (M'.rot ^ (t % k)) d₀ := fun t ↦ by
          have hdiv : t = t % k + k * (t / k) := by
            rw [Nat.add_comm]; exact (Nat.div_add_mod t k).symm
          have hmul : ∀ q : ℕ, (M'.rot ^ (k * q)) d₀ = d₀ := fun q ↦ by
            induction q with
            | zero => rfl
            | succ q ihq =>
              rw [Nat.mul_succ, pow_add, Perm.mul_apply, hpow_k, ihq]
          conv_lhs => rw [hdiv, pow_add, Perm.mul_apply, hmul (t / k)]
        change (M'.rot ^ j.1) ((M'.rot ^ r) d₀) = (M'.rot ^ ((j.1 + r) % k)) d₀
        rw [← Perm.mul_apply, ← pow_add, hpow_mod (j.1 + r)]
      refine lift_polyhedralMap_of_split hconn hxy M' φ d₀' hd₀' hm1 hmk ovM ov0 ?_ ?_
      · intro j
        rw [← hA_sh j, mem_shiftFinset, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hpow_rot j]
        constructor
        · rintro ⟨z, hzx, hzy, hzφ, hxz⟩
          have hz_eq : z = w (rotFin hk0 r j) :=
            hπ_inj_out z _ hzx hzy (φ.injective (hzφ.trans (hlift_φ _).symm))
          rwa [← hz_eq]
        · intro hxw
          exact ⟨w (rotFin hk0 r j), (hw_ne _).1, (hw_ne _).2, hlift_φ _, hxw⟩
      · intro j
        rw [← hB_sh j, mem_shiftFinset, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hpow_rot j]
        constructor
        · rintro ⟨z, hzx, hzy, hzφ, hyz⟩
          have hz_eq : z = w (rotFin hk0 r j) :=
            hπ_inj_out z _ hzx hzy (φ.injective (hzφ.trans (hlift_φ _).symm))
          rwa [← hz_eq]
        · intro hyw
          exact ⟨w (rotFin hk0 r j), (hw_ne _).1, (hw_ne _).2, hlift_φ _, hyw⟩

/-- **Combinatorial Planar Embedding Theorem**: every finite $3$-vertex-connected Wagner-planar
simple graph is isomorphic to the $1$-skeleton of a combinatorial $3$-polyhedral map. -/
theorem exists_polyhedralMap_of_isVertexConnected_three_and_isWagnerPlanar
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D), Nonempty (G ≃g M.graph) := by
  let e := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.map e
  have hiso : G ≃g G' := Iso.map e G
  obtain ⟨D, instD, M, ⟨φ⟩⟩ := exists_polyhedralMap_of_fin (Nat.card V) G'
    (hiso.isVertexConnected_iff.mpr hconn) (hiso.isWagnerPlanar_iff.mp hplan)
  exact ⟨D, instD, M, ⟨hiso.trans φ⟩⟩

end VertexSplittingAndInduction

end SimpleGraph
