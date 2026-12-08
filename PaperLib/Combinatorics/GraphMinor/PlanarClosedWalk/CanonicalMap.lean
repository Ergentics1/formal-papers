module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.ComponentContract

/-!
# Canonical Planar Rotation Scheme and Infinite Whitney Rigidity

This module extends finite 3-connected planarity (`PlanarExistence.lean`), planar edge contraction
(`PlanarContract.lean`), and finite Whitney uniqueness (`PlanarWhitney.lean`) to arbitrary
(possibly infinite) locally finite, 3-vertex-connected, Wagner-planar graphs:

1. **Finite planar quotient contraction (`exists_isPlanarMap_contractPartition`)**: iterating
   `exists_isPlanarMap_contractEdge` contracts connected fibers while preserving cyclic rotations
   on vertices whose closed neighborhoods have singleton fibers.
2. **Canonical local planar scheme (`IsLocalPlanarScheme`)**: existence, infinite Whitney
   uniqueness (`IsLocalPlanarScheme.eq_or_eq_rev`), and automorphism rigidity.
3. **Orientation-preserving subgroup (`orientPresSubgroup`)**: index `≤ 2`, free action on darts,
   finite dart orbits under quasi-transitivity, uniform finite-face length bound, and face
   simplicity (simple cycles for finite faces, vertex-simple double rays for infinite faces).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

@[simp] lemma Iso.mapRotationScheme_rot_apply {G : SimpleGraph V} {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) (d : G.Dart) :
    (e.mapRotationScheme R).rot (e.dartEquiv d) = e.dartEquiv (R.rot d) := by
  change (e.dartEquiv.permCongr R.rot) (e.dartEquiv d) = e.dartEquiv (R.rot d)
  rw [Equiv.permCongr_apply, e.dartEquiv.symm_apply_apply]

/-! ### 1. Finite Planar Quotient Contraction -/

section FinitePlanarQuotient

universe u₁ u₂

/-- **Finite Planar Quotient Contraction**: if `(H₂, R₂)` is a finite genus-0 planar map and
`φ : V₂ → V₁` is a surjection onto a finite graph `H₁` with connected fibers inducing `H₁`'s
adjacency, then there is a genus-0 planar map `R₁` on `H₁` agreeing with `R₂` at every vertex
`x ∈ S` whose closed neighborhood has singleton `φ`-fibers. -/
theorem exists_isPlanarMap_contractPartition {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₂]
    {H₂ : SimpleGraph V₂} {R₂ : H₂.RotationScheme} (hP₂ : R₂.IsPlanarMap)
    (H₁ : SimpleGraph V₁) (φ : V₂ → V₁) (hsurj : Function.Surjective φ)
    (hfib : ∀ y : V₁, (H₂.induce (φ ⁻¹' {y})).Connected)
    (hadj : ∀ y₁ y₂ : V₁,
      H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : V₂, φ u = y₁ ∧ φ v = y₂ ∧ H₂.Adj u v)
    (S : Set V₂)
    (hsing : ∀ x ∈ S, (∀ u : V₂, φ u = φ x → u = x) ∧
      ∀ w : V₂, H₂.Adj x w → ∀ u : V₂, φ u = φ w → u = w) :
    ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
      ∀ (d : H₂.Dart) (hx : d.fst ∈ S),
        let d₁ : H₁.Dart := ⟨(φ d.fst, φ d.snd), (hadj _ _).mpr
          ⟨fun h ↦ d.adj.ne ((hsing d.fst hx).1 d.snd h.symm).symm,
            d.fst, d.snd, rfl, rfl, d.adj⟩⟩
        (R₁.rot d₁).fst = φ d.fst ∧ (R₁.rot d₁).snd = φ (R₂.rot d).snd := by
  classical
  suffices hind : ∀ (n : ℕ) (W : Type u₂) [Finite W] (K : SimpleGraph W) (RK : K.RotationScheme),
      RK.IsPlanarMap → Nat.card W = n →
      ∀ (ψ : W → V₁), Function.Surjective ψ →
      (∀ y : V₁, (K.induce (ψ ⁻¹' {y})).Connected) →
      ∀ (hψ_adj : ∀ y₁ y₂ : V₁,
        H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : W, ψ u = y₁ ∧ ψ v = y₂ ∧ K.Adj u v),
      ∀ (T : Set W)
      (hT : ∀ x ∈ T, (∀ u : W, ψ u = ψ x → u = x) ∧
        ∀ w : W, K.Adj x w → ∀ u : W, ψ u = ψ w → u = w),
      ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
        ∀ (d : K.Dart) (hx : d.fst ∈ T),
          let d₁ : H₁.Dart := ⟨(ψ d.fst, ψ d.snd), (hψ_adj _ _).mpr
            ⟨fun h ↦ d.adj.ne ((hT d.fst hx).1 d.snd h.symm).symm,
              d.fst, d.snd, rfl, rfl, d.adj⟩⟩
          (R₁.rot d₁).fst = ψ d.fst ∧ (R₁.rot d₁).snd = ψ (RK.rot d).snd by
    exact hind (Nat.card V₂) V₂ H₂ R₂ hP₂ rfl φ hsurj hfib hadj S hsing
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ K RK hPK hcard ψ hψ_surj hψ_fib hψ_adj T hT
    by_cases hinj : Function.Injective ψ
    · -- `ψ` is a graph isomorphism `K ≃g H₁`.
      let eEquiv : W ≃ V₁ := Equiv.ofBijective ψ ⟨hinj, hψ_surj⟩
      let iso : K ≃g H₁ :=
        { toEquiv := eEquiv
          map_rel_iff' := fun {a b} ↦ by
            change H₁.Adj (ψ a) (ψ b) ↔ K.Adj a b
            rw [hψ_adj]
            constructor
            · rintro ⟨_, u, v, hu, hv, huv⟩
              rw [← hinj hu, ← hinj hv]; exact huv
            · intro hab
              exact ⟨fun h ↦ hab.ne (hinj h), a, b, rfl, rfl, hab⟩ }
      refine ⟨iso.mapRotationScheme RK, (iso.isPlanarMap_mapRotationScheme).mpr hPK,
        fun d hx ↦ ?_⟩
      refine ⟨?_, ?_⟩
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).fst = ψ d.fst
        rw [Iso.mapRotationScheme_rot_apply]
        change ψ (RK.rot d).fst = ψ d.fst
        rw [RK.fst_rot]
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).snd = ψ (RK.rot d).snd
        rw [Iso.mapRotationScheme_rot_apply]; rfl
    · -- Find an edge `K.Adj a b` inside a non-singleton fiber `ψ ⁻¹' {y₀}`.
      have hex_edge : ∃ a b : W, K.Adj a b ∧ ψ a = ψ b := by
        have hnot : ∃ u v : W, u ≠ v ∧ ψ u = ψ v := by
          by_contra h; push Not at h
          exact hinj fun u v huv ↦ by by_contra hne; exact h u v hne huv
        obtain ⟨u, v, huv, hψuv⟩ := hnot
        let y₀ := ψ u
        obtain ⟨p⟩ := hψ_fib y₀ ⟨u, rfl⟩ ⟨v, hψuv.symm⟩
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ b _ hab _ => exact ⟨u, b.1, hab, b.2.symm⟩
      obtain ⟨a, b, hab, hψab⟩ := hex_edge
      obtain ⟨R', hPR', hrot'⟩ := exists_isPlanarMap_contractEdge hPK hab
      let e := s(a, b)
      let π := contractProj e
      let K' := K.contractEdge e
      -- Factor `ψ` through `π`.
      let ψ' : Quotient (edgeSetoid e) → V₁ := Quotient.lift ψ fun u v hrel ↦ by
        rcases hrel with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hψab
          · exact hψab.symm
      have hψ'_comp : ∀ u : W, ψ' (π u) = ψ u := fun _ ↦ rfl
      have hψ'_surj : Function.Surjective ψ' := fun y ↦ by
        obtain ⟨u, rfl⟩ := hψ_surj y; exact ⟨π u, rfl⟩
      have hψ'_fib : ∀ y : V₁, (K'.induce (ψ' ⁻¹' {y})).Connected := by
        intro y
        obtain ⟨⟨u₀, hu₀⟩⟩ := (hψ_fib y).nonempty
        refine { preconnected := fun p q ↦ ?_, nonempty := ⟨⟨π u₀, hu₀⟩⟩ }
        obtain ⟨u, hu⟩ := Quotient.exists_rep p.1
        obtain ⟨v, hv⟩ := Quotient.exists_rep q.1
        have huy : ψ u = y := by change ψ' ⟦u⟧ = y; rw [hu]; exact p.2
        have hvy : ψ v = y := by change ψ' ⟦v⟧ = y; rw [hv]; exact q.2
        obtain ⟨w⟩ := hψ_fib y ⟨u, huy⟩ ⟨v, hvy⟩
        have lift_fib : ∀ {x z : (ψ ⁻¹' {y} : Set W)} (r : (K.induce (ψ ⁻¹' {y})).Walk x z),
            (K'.induce (ψ' ⁻¹' {y})).Reachable ⟨π x.1, x.2⟩ ⟨π z.1, z.2⟩ := by
          intro x z r
          induction r with
          | nil => exact Reachable.rfl
          | @cons c d f hcd s ih =>
            by_cases hπcd : π c.1 = π d.1
            · have hsub : (⟨π c.1, c.2⟩ : (ψ' ⁻¹' {y} : Set _)) = ⟨π d.1, d.2⟩ :=
                Subtype.ext hπcd
              rwa [hsub]
            · have hadj' : (K'.induce (ψ' ⁻¹' {y})).Adj ⟨π c.1, c.2⟩ ⟨π d.1, d.2⟩ :=
                contractEdge_adj_iff.mpr ⟨hπcd, c.1, d.1, hcd, rfl, rfl⟩
              exact hadj'.reachable.trans ih
        have hr := lift_fib w
        have hp_eq : (⟨π u, huy⟩ : (ψ' ⁻¹' {y} : Set _)) = p := Subtype.ext hu
        have hq_eq : (⟨π v, hvy⟩ : (ψ' ⁻¹' {y} : Set _)) = q := Subtype.ext hv
        rwa [hp_eq, hq_eq] at hr
      have hψ'_adj : ∀ y₁ y₂ : V₁,
          H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ p q : Quotient (edgeSetoid e),
            ψ' p = y₁ ∧ ψ' q = y₂ ∧ K'.Adj p q := by
        intro y₁ y₂
        rw [hψ_adj]
        constructor
        · rintro ⟨hne, u, v, hu, hv, huv⟩
          refine ⟨hne, π u, π v, hu, hv, contractEdge_adj_iff.mpr
            ⟨fun h ↦ hne (hu.symm.trans ((congrArg ψ' h).trans hv)), u, v, huv, rfl, rfl⟩⟩
        · rintro ⟨hne, p, q, hp, hq, hpq⟩
          obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hpq
          exact ⟨hne, u, v, (hψ'_comp u).symm.trans ((congrArg ψ' hu).trans hp),
            (hψ'_comp v).symm.trans ((congrArg ψ' hv).trans hq), huv⟩
      -- `T' := π '' T` preserves singleton fibers of closed neighborhoods.
      let T' : Set (Quotient (edgeSetoid e)) := π '' T
      have hnot_ab : ∀ x ∈ T, (x ≠ a ∧ x ≠ b) ∧ ∀ w : W, K.Adj x w → w ≠ a ∧ w ≠ b := by
        intro x hx
        refine ⟨⟨fun hxa ↦ hab.ne (hxa ▸ (hT x hx).1 b (hxa ▸ hψab.symm)).symm,
          fun hxb ↦ hab.ne (hxb ▸ (hT x hx).1 a (hxb ▸ hψab))⟩, fun w hxw ↦ ?_⟩
        exact ⟨fun hwa ↦ hab.ne (hwa ▸ (hT x hx).2 w hxw b (hwa ▸ hψab.symm)).symm,
          fun hwb ↦ hab.ne (hwb ▸ (hT x hx).2 w hxw a (hwb ▸ hψab))⟩
      have hT' : ∀ p ∈ T', (∀ q, ψ' q = ψ' p → q = p) ∧
          ∀ q, K'.Adj p q → ∀ r, ψ' r = ψ' q → r = q := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨fun q hq ↦ ?_, fun q hxq r hr ↦ ?_⟩
        · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
          exact congrArg π ((hT x hx).1 u hq)
        · obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hxq
          have hux : u = x := by
            rcases contractProj_eq_iff.mp hu with h | hpair
            · exact h
            · rcases Sym2.eq_iff.mp hpair with ⟨_, hxb⟩ | ⟨_, hxa⟩
              · exact ((hnot_ab x hx).1.2 hxb).elim
              · exact ((hnot_ab x hx).1.1 hxa).elim
          subst hux
          obtain ⟨w, rfl⟩ := Quotient.exists_rep r
          have hvw : w = v := (hT u hx).2 v huv w (by
            change ψ' ⟦w⟧ = ψ' (π v); rw [hr, ← hv])
          change π w = q; rw [hvw]; exact hv
      have hcard_lt : Nat.card (Quotient (edgeSetoid e)) < n := by
        have hsurj_π : Function.Surjective π := Quotient.exists_rep
        have h_ne : a ≠ b := hab.ne
        have hπab : π a = π b := contractProj_eq_iff.mpr (Or.inr rfl)
        let _ : Fintype W := Fintype.ofFinite W
        let _ : Fintype (Quotient (edgeSetoid e)) := Fintype.ofFinite _
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hle : Fintype.card (Quotient (edgeSetoid e)) ≤ Fintype.card {x : W // x ≠ b} := by
          have hsurj' : Function.Surjective (fun x : {x : W // x ≠ b} ↦ π x.1) := by
            intro q
            obtain ⟨u, rfl⟩ := hsurj_π q
            by_cases hub : u = b
            · exact ⟨⟨a, h_ne⟩, hub ▸ hπab⟩
            · exact ⟨⟨u, hub⟩, rfl⟩
          exact Fintype.card_le_of_surjective _ hsurj'
        have hlt : Fintype.card {x : W // x ≠ b} < Fintype.card W := by
          have hcard1 : Fintype.card {x : W // x = b} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard1]
          exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) (by omega)
        exact lt_of_le_of_lt hle hlt
      obtain ⟨R₁, hPR₁, hrot₁⟩ :=
        ih (Nat.card (Quotient (edgeSetoid e))) hcard_lt (Quotient (edgeSetoid e)) K' R' hPR' rfl
          ψ' hψ'_surj hψ'_fib hψ'_adj T' hT'
      refine ⟨R₁, hPR₁, fun d hx ↦ ?_⟩
      have h1 := (hnot_ab d.fst hx).1
      have h2 := (hnot_ab d.fst hx).2 d.snd d.adj
      have hnb : ¬ K.Adj b d.fst := fun hbd ↦ (hnot_ab d.fst hx).2 b hbd.symm |>.2 rfl
      have hstep1 := hrot' d h1 h2 hnb
      let d' : K'.Dart := ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
        ⟨fun hp ↦ by
          rcases contractProj_eq_iff.mp hp with heq | hpair
          · exact d.adj.ne heq
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h1.1 rfl
            · exact h1.2 rfl,
          d.fst, d.snd, d.adj, rfl, rfl⟩⟩
      have hstep2 := hrot₁ d' ⟨d.fst, hx, rfl⟩
      refine ⟨hstep2.1, ?_⟩
      exact hstep2.2.trans (congrArg ψ' hstep1.2)

/-- Refining a component contraction `B₁ ⊆ B₂`: contracting `componentContract G B₂` to
`componentContract G B₁` preserves the planar map rotation on every `v ∈ S` with `N_G[v] ⊆ B₁`. -/
theorem exists_isPlanarMap_componentContract_refine {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {B₁ B₂ S : Set V}
    (hB₁fin : B₁.Finite) (hB₂fin : B₂.Finite) (hB₁ne : B₁.Nonempty)
    (hsub : B₁ ⊆ B₂)
    (hS : ∀ v ∈ S, v ∈ B₁ ∧ ∀ w : V, G.Adj v w → w ∈ B₁)
    {R₂ : (componentContract G B₂).RotationScheme} (hP₂ : R₂.IsPlanarMap) :
    ∃ R₁ : (componentContract G B₁).RotationScheme, R₁.IsPlanarMap ∧
      ∀ (d : G.Dart) (hv : d.fst ∈ S),
        let hv1 : d.fst ∈ B₁ := (hS d.fst hv).1
        let hw1 : d.snd ∈ B₁ := (hS d.fst hv).2 d.snd d.adj
        let d₁ : (componentContract G B₁).Dart :=
          ⟨(.inl ⟨d.fst, hv1⟩, .inl ⟨d.snd, hw1⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩
        let d₂ : (componentContract G B₂).Dart :=
          ⟨(.inl ⟨d.fst, hsub hv1⟩, .inl ⟨d.snd, hsub hw1⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩
        (R₁.rot d₁).fst = .inl ⟨d.fst, hv1⟩ ∧
        ∃ u : B₁, (R₂.rot d₂).snd = .inl ⟨u.1, hsub u.2⟩ ∧ (R₁.rot d₁).snd = .inl u := by
  classical
  have _ : Finite (CompContractV G B₁) := finite_compContractV hconn hB₁fin hB₁ne
  have _ : Finite (CompContractV G B₂) := finite_compContractV hconn hB₂fin (hB₁ne.mono hsub)
  let φ : CompContractV G B₂ → CompContractV G B₁ := fun p ↦
    match p with
    | .inl x => compProj G B₁ x.1
    | .inr D => compProj G B₁ (compBranch_nonempty G B₂ (.inr D)).choose
  have hφ_comp : ∀ v : V, φ (compProj G B₂ v) = compProj G B₁ v := by
    intro v
    by_cases hv2 : v ∈ B₂
    · rw [compProj_of_mem hv2]
    · rw [compProj_of_not_mem hv2]
      dsimp only [φ]
      set u := (compBranch_nonempty G B₂
        (.inr ((G.induce B₂ᶜ).connectedComponentMk ⟨v, hv2⟩))).choose
      have hu := (compBranch_nonempty G B₂
        (.inr ((G.induce B₂ᶜ).connectedComponentMk ⟨v, hv2⟩))).choose_spec
      obtain ⟨huB₂, huC⟩ := hu
      have huB₁ : u ∉ B₁ := fun h ↦ huB₂ (hsub h)
      have hvB₁ : v ∉ B₁ := fun h ↦ hv2 (hsub h)
      rw [compProj_of_not_mem huB₁, compProj_of_not_mem hvB₁]
      congr 1
      obtain ⟨q⟩ := ConnectedComponent.exact huC
      let ι : G.induce B₂ᶜ →g G.induce B₁ᶜ :=
        { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (hsub h)⟩, map_rel' := id }
      exact ConnectedComponent.sound (q.map ι).reachable
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨v, hv⟩ := compBranch_nonempty G B₁ q
    exact ⟨compProj G B₂ v, (hφ_comp v).trans (mem_compBranch_iff_compProj_eq.mp hv)⟩
  have hfib : ∀ q : CompContractV G B₁,
      ((componentContract G B₂).induce (φ ⁻¹' {q})).Connected := by
    intro q
    obtain ⟨v₀, hv₀⟩ := compBranch_nonempty G B₁ q
    have hv₀_mem : compProj G B₂ v₀ ∈ φ ⁻¹' {q} :=
      (hφ_comp v₀).trans (mem_compBranch_iff_compProj_eq.mp hv₀)
    refine { preconnected := fun p₁ p₂ ↦ ?_, nonempty := ⟨⟨compProj G B₂ v₀, hv₀_mem⟩⟩ }
    obtain ⟨u₁, hu₁⟩ := compBranch_nonempty G B₂ p₁.1
    obtain ⟨u₂, hu₂⟩ := compBranch_nonempty G B₂ p₂.1
    have hu₁_proj : compProj G B₂ u₁ = p₁.1 := mem_compBranch_iff_compProj_eq.mp hu₁
    have hu₂_proj : compProj G B₂ u₂ = p₂.1 := mem_compBranch_iff_compProj_eq.mp hu₂
    have hu₁_q : u₁ ∈ compBranch G B₁ q :=
      mem_compBranch_iff_compProj_eq.mpr ((hφ_comp u₁).symm.trans (hu₁_proj.symm ▸ p₁.2))
    have hu₂_q : u₂ ∈ compBranch G B₁ q :=
      mem_compBranch_iff_compProj_eq.mpr ((hφ_comp u₂).symm.trans (hu₂_proj.symm ▸ p₂.2))
    obtain ⟨w⟩ := compBranch_connected G B₁ q ⟨u₁, hu₁_q⟩ ⟨u₂, hu₂_q⟩
    have lift_w : ∀ {a b : compBranch G B₁ q} (r : (G.induce (compBranch G B₁ q)).Walk a b),
        ((componentContract G B₂).induce (φ ⁻¹' {q})).Reachable
          ⟨compProj G B₂ a.1, (hφ_comp a.1).trans (mem_compBranch_iff_compProj_eq.mp a.2)⟩
          ⟨compProj G B₂ b.1, (hφ_comp b.1).trans (mem_compBranch_iff_compProj_eq.mp b.2)⟩ := by
      intro a b r
      induction r with
      | nil => exact Reachable.rfl
      | @cons c d e hcd s ih =>
        have hc_mem : compProj G B₂ c.1 ∈ φ ⁻¹' {q} :=
          (hφ_comp c.1).trans (mem_compBranch_iff_compProj_eq.mp c.2)
        have hd_mem : compProj G B₂ d.1 ∈ φ ⁻¹' {q} :=
          (hφ_comp d.1).trans (mem_compBranch_iff_compProj_eq.mp d.2)
        by_cases heq : compProj G B₂ c.1 = compProj G B₂ d.1
        · have hsub' : (⟨compProj G B₂ c.1, hc_mem⟩ : (φ ⁻¹' {q} : Set _)) =
              ⟨compProj G B₂ d.1, hd_mem⟩ := Subtype.ext heq
          rwa [hsub']
        · have hadj : ((componentContract G B₂).induce (φ ⁻¹' {q})).Adj
              ⟨compProj G B₂ c.1, hc_mem⟩ ⟨compProj G B₂ d.1, hd_mem⟩ :=
            ⟨heq, c.1, mem_compBranch_iff_compProj_eq.mpr rfl,
              d.1, mem_compBranch_iff_compProj_eq.mpr rfl, hcd⟩
          exact hadj.reachable.trans ih
    have hr := lift_w w
    have hp₁_eq : (⟨compProj G B₂ u₁,
        (hφ_comp u₁).trans (mem_compBranch_iff_compProj_eq.mp hu₁_q)⟩ : (φ ⁻¹' {q} : Set _)) = p₁ :=
      Subtype.ext hu₁_proj
    have hp₂_eq : (⟨compProj G B₂ u₂,
        (hφ_comp u₂).trans (mem_compBranch_iff_compProj_eq.mp hu₂_q)⟩ : (φ ⁻¹' {q} : Set _)) = p₂ :=
      Subtype.ext hu₂_proj
    rwa [hp₁_eq, hp₂_eq] at hr
  have hadj : ∀ q₁ q₂ : CompContractV G B₁,
      (componentContract G B₁).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ p₁ p₂ : CompContractV G B₂,
        φ p₁ = q₁ ∧ φ p₂ = q₂ ∧ (componentContract G B₂).Adj p₁ p₂ := by
    intro q₁ q₂
    constructor
    · rintro ⟨hne, u, hu, v, hv, huv⟩
      refine ⟨hne, compProj G B₂ u, compProj G B₂ v,
        (hφ_comp u).trans (mem_compBranch_iff_compProj_eq.mp hu),
        (hφ_comp v).trans (mem_compBranch_iff_compProj_eq.mp hv),
        fun h ↦ hne (((mem_compBranch_iff_compProj_eq.mp hu).symm.trans (hφ_comp u).symm).trans
          ((congrArg φ h).trans ((hφ_comp v).trans (mem_compBranch_iff_compProj_eq.mp hv)))),
        u, mem_compBranch_iff_compProj_eq.mpr rfl, v, mem_compBranch_iff_compProj_eq.mpr rfl, huv⟩
    · rintro ⟨hne, p₁, p₂, hp₁, hp₂, _, u, hu, v, hv, huv⟩
      exact ⟨hne, u, mem_compBranch_iff_compProj_eq.mpr
          ((hφ_comp u).symm.trans ((mem_compBranch_iff_compProj_eq.mp hu).symm ▸ hp₁)),
        v, mem_compBranch_iff_compProj_eq.mpr
          ((hφ_comp v).symm.trans ((mem_compBranch_iff_compProj_eq.mp hv).symm ▸ hp₂)), huv⟩
  -- Every vertex `inl ⟨v, hsub hv1⟩` with `v ∈ B₁` has singleton `φ`-fiber.
  have hsing_B₁ : ∀ (v : V) (hv1 : v ∈ B₁) (p : CompContractV G B₂),
      φ p = φ (.inl ⟨v, hsub hv1⟩) → p = .inl ⟨v, hsub hv1⟩ := by
    intro v hv1 p hp
    obtain ⟨u, hu⟩ := compBranch_nonempty G B₂ p
    have hu_proj : compProj G B₂ u = p := mem_compBranch_iff_compProj_eq.mp hu
    have h1 : compProj G B₁ u = .inl ⟨v, hv1⟩ := by
      rw [← hφ_comp u, hu_proj, hp]; exact compProj_of_mem hv1
    have huv : u = v := mem_compBranch_iff_compProj_eq.mpr h1
    rw [← hu_proj, huv, compProj_of_mem (hsub hv1)]
  let S₂ : Set (CompContractV G B₂) :=
    {p | ∃ (v : V) (hv : v ∈ S), p = .inl ⟨v, hsub (hS v hv).1⟩}
  have hsing : ∀ p ∈ S₂, (∀ u, φ u = φ p → u = p) ∧
      ∀ q, (componentContract G B₂).Adj p q → ∀ u, φ u = φ q → u = q := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hsing_B₁ v (hS v hv).1, fun q hq u hu ↦ ?_⟩
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hq
    have hxv : x = v := hx
    subst hxv
    have hy1 : y ∈ B₁ := (hS x hv).2 y hxy
    have hq_eq : q = .inl ⟨y, hsub hy1⟩ := by
      rw [← mem_compBranch_iff_compProj_eq.mp hy, compProj_of_mem (hsub hy1)]
    subst hq_eq
    exact hsing_B₁ y hy1 u hu
  obtain ⟨R₁, hPR₁, hrot₁⟩ :=
    exists_isPlanarMap_contractPartition hP₂ (componentContract G B₁) φ hsurj hfib hadj S₂ hsing
  refine ⟨R₁, hPR₁, fun d hv ↦ ?_⟩
  have hv1 : d.fst ∈ B₁ := (hS d.fst hv).1
  have hw1 : d.snd ∈ B₁ := (hS d.fst hv).2 d.snd d.adj
  let d₂ : (componentContract G B₂).Dart :=
    ⟨(.inl ⟨d.fst, hsub hv1⟩, .inl ⟨d.snd, hsub hw1⟩),
      (componentContract_adj_inl_inl _ _).mpr d.adj⟩
  have hstep := hrot₁ d₂ ⟨d.fst, hv, rfl⟩
  have hφ_fst : φ d₂.fst = .inl ⟨d.fst, hv1⟩ := compProj_of_mem hv1
  have hφ_snd : φ d₂.snd = .inl ⟨d.snd, hw1⟩ := compProj_of_mem hw1
  -- Show `(R₂.rot d₂).snd = inl ⟨u, hsub hu1⟩` for some `u ∈ B₁`.
  have hadj_rot : (componentContract G B₂).Adj d₂.fst (R₂.rot d₂).snd := by
    rw [← R₂.fst_rot d₂]; exact (R₂.rot d₂).adj
  obtain ⟨_, x, hx, y, hy, hxy⟩ := hadj_rot
  have hxv : x = d.fst := hx
  subst x
  have hy1 : y ∈ B₁ := (hS d.fst hv).2 y hxy
  have hrot2_snd : (R₂.rot d₂).snd = .inl ⟨y, hsub hy1⟩ := by
    rw [← mem_compBranch_iff_compProj_eq.mp hy, compProj_of_mem (hsub hy1)]
  have hd1_eq : ∀ hadj, (⟨(φ d₂.fst, φ d₂.snd), hadj⟩ : (componentContract G B₁).Dart) =
      ⟨(.inl ⟨d.fst, hv1⟩, .inl ⟨d.snd, hw1⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩ :=
    fun _ ↦ Dart.ext _ _ (Prod.ext hφ_fst hφ_snd)
  rw [hd1_eq] at hstep
  refine ⟨?_, ⟨y, hy1⟩, hrot2_snd, ?_⟩
  · rw [hstep.1, hφ_fst]
  · rw [hstep.2, hrot2_snd]; exact compProj_of_mem hy1

end FinitePlanarQuotient

/-! ### 2. Canonical Local Planar Rotation Scheme and Infinite Whitney Rigidity -/

section CanonicalScheme

/-- A rotation scheme `R` on `G` is *locally planar* if for every finite `S ⊆ V` and every
finite 2-connected `B ⊆ V` with `4 ≤ B.encard` containing `N_G[S]`, there exists a genus-0 planar
map `RB` on `componentContract G B` agreeing with `R` at every dart starting in `S`. -/
def IsLocalPlanarScheme (G : SimpleGraph V) (R : G.RotationScheme) : Prop :=
  ∀ (S B : Set V), S.Finite → B.Finite → 4 ≤ B.encard →
    (G.induce B).IsVertexConnected 2 →
    ∀ (hSB : ∀ v ∈ S, v ∈ B ∧ ∀ w : V, G.Adj v w → w ∈ B),
    ∃ RB : (componentContract G B).RotationScheme, RB.IsPlanarMap ∧
      ∀ (d : G.Dart) (hv : d.fst ∈ S),
        let hvB : d.fst ∈ B := (hSB d.fst hv).1
        let hwB : d.snd ∈ B := (hSB d.fst hv).2 d.snd d.adj
        let hrB : (R.rot d).snd ∈ B :=
          (hSB d.fst hv).2 (R.rot d).snd ((R.fst_rot d) ▸ (R.rot d).adj)
        let dB : (componentContract G B).Dart :=
          ⟨(.inl ⟨d.fst, hvB⟩, .inl ⟨d.snd, hwB⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩
        (RB.rot dB).fst = .inl ⟨d.fst, hvB⟩ ∧ (RB.rot dB).snd = .inl ⟨(R.rot d).snd, hrB⟩

lemma IsLocalPlanarScheme.rev {G : SimpleGraph V} {R : G.RotationScheme}
    (hL : G.IsLocalPlanarScheme R) : G.IsLocalPlanarScheme R.rev := by
  intro S B hSfin hBfin hB4 hB2 hSB
  obtain ⟨RB, hPRB, hagree⟩ := hL S B hSfin hBfin hB4 hB2 hSB
  refine ⟨RB.rev, RotationScheme.isPlanarMap_rev.mpr hPRB, fun d hv ↦ ?_⟩
  have hvB : d.fst ∈ B := (hSB d.fst hv).1
  have hwB : d.snd ∈ B := (hSB d.fst hv).2 d.snd d.adj
  let d' : G.Dart := R.rot⁻¹ d
  have hd'_fst : d'.fst = d.fst := R.rev.fst_rot d
  have hd'_mem : d'.fst ∈ S := hd'_fst.symm ▸ hv
  have hstep := hagree d' hd'_mem
  have hrot_d' : R.rot d' = d := by
    change R.rot (R.rot⁻¹ d) = d
    rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply]
  let dB : (componentContract G B).Dart :=
    ⟨(.inl ⟨d.fst, hvB⟩, .inl ⟨d.snd, hwB⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩
  let d'B : (componentContract G B).Dart :=
    ⟨(.inl ⟨d'.fst, (hSB d'.fst hd'_mem).1⟩, .inl ⟨d'.snd, (hSB d'.fst hd'_mem).2 d'.snd d'.adj⟩),
      (componentContract_adj_inl_inl _ _).mpr d'.adj⟩
  have hRB_eq : RB.rot d'B = dB := by
    apply Dart.ext
    apply Prod.ext
    · rw [hstep.1]; exact congrArg Sum.inl (Subtype.ext hd'_fst)
    · rw [hstep.2]
      exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) hrot_d'))
  have hinv : RB.rev.rot dB = d'B := by
    change RB.rot⁻¹ dB = d'B
    rw [← hRB_eq, Equiv.Perm.inv_def, RB.rot.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [hinv]; exact congrArg Sum.inl (Subtype.ext hd'_fst)
  · rw [hinv]; rfl

/-- Closed neighborhood `N_G[S]` of a set `S`. -/
def closedNbhd (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ ⋃ v ∈ S, G.neighborSet v

@[simp] lemma mem_closedNbhd_iff {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ closedNbhd G S ↔ w ∈ S ∨ ∃ v ∈ S, G.Adj v w := by
  simp [closedNbhd]

lemma closedNbhd_finite (G : SimpleGraph V) [G.LocallyFinite] {S : Set V} (hS : S.Finite) :
    (closedNbhd G S).Finite :=
  hS.union (hS.biUnion fun v _ ↦ G.coe_neighborFinset v ▸ (G.neighborFinset v).finite_toSet)

lemma closedNbhd_spec {G : SimpleGraph V} {S B : Set V} (h : closedNbhd G S ⊆ B) :
    ∀ v ∈ S, v ∈ B ∧ ∀ w : V, G.Adj v w → w ∈ B := fun _ hv ↦
  ⟨h (Or.inl hv), fun _ hvw ↦ h (Or.inr (Set.mem_biUnion hv hvw))⟩

/-- **Existence of Canonical Local Planar Rotation Scheme**: every 3-vertex-connected, locally
finite, Wagner-planar graph `G` admits a locally planar rotation scheme `R`. -/
theorem exists_isLocalPlanarScheme_of_threeConnected_isWagnerPlanar {G : SimpleGraph V}
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ R : G.RotationScheme, G.IsLocalPlanarScheme R := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  have hcard4 : (4 : ENat) ≤ ENat.card V := (isVertexConnected_iff.mp h3).1
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    rw [← Set.encard_univ, Set.univ_eq_empty_iff.mpr h, Set.encard_empty] at hcard4
    exact not_lt_of_ge hcard4 (by decide)
  obtain ⟨v₀⟩ := hneV
  obtain ⟨w₀, _, _, hvw₀⟩ := h3.exists_adj_ne_two_gen v₀ v₀ v₀
  let d₀ : G.Dart := ⟨(v₀, w₀), hvw₀⟩
  -- Fix a reference finite 2-connected `B₀ ⊇ N_G[{v₀}]` and a reference planar map `R₀`.
  obtain ⟨B₀, hB₀sub, hB₀fin, hB₀4, hB₀2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G (Set.finite_singleton v₀))
  have hB₀ne : B₀.Nonempty := ⟨v₀, hB₀sub (Or.inl rfl)⟩
  have _ : Finite (CompContractV G B₀) := finite_compContractV hconn hB₀fin hB₀ne
  have hB₀_3 : (componentContract G B₀).IsVertexConnected 3 :=
    isVertexConnected_three_componentContract h3 hB₀4 hB₀2
  have hB₀_plan : (componentContract G B₀).IsWagnerPlanar :=
    hplan.of_isMinor (isMinor_componentContract G B₀)
  obtain ⟨R₀, hPR₀⟩ := exists_isPlanarMap_of_threeConnected_isWagnerPlanar hB₀_3 hB₀_plan
  have hv₀B₀ : v₀ ∈ B₀ := hB₀sub (Or.inl rfl)
  have hw₀B₀ : w₀ ∈ B₀ := hB₀sub (Or.inr (Set.mem_biUnion rfl hvw₀))
  let d₀B₀ : (componentContract G B₀).Dart :=
    ⟨(.inl ⟨v₀, hv₀B₀⟩, .inl ⟨w₀, hw₀B₀⟩), (componentContract_adj_inl_inl _ _).mpr hvw₀⟩
  -- Extract the vertex `u₀ ∈ B₀` with `(R₀.rot d₀B₀).snd = inl u₀`.
  have hrot0_adj : (componentContract G B₀).Adj (.inl ⟨v₀, hv₀B₀⟩) (R₀.rot d₀B₀).snd := by
    change (componentContract G B₀).Adj d₀B₀.fst (R₀.rot d₀B₀).snd
    rw [← R₀.fst_rot d₀B₀]; exact (R₀.rot d₀B₀).adj
  obtain ⟨_, x0, hx0, u₀, hu₀, hxu0⟩ := hrot0_adj
  have hx0_eq : x0 = v₀ := hx0
  subst x0
  have hu₀B₀ : u₀ ∈ B₀ := hB₀sub (Or.inr (Set.mem_biUnion rfl hxu0))
  have hrot0_snd : (R₀.rot d₀B₀).snd = .inl ⟨u₀, hu₀B₀⟩ := by
    rw [← mem_compBranch_iff_compProj_eq.mp hu₀, compProj_of_mem hu₀B₀]
  -- Every valid `B ⊇ B₀` admits a unique planar map `RB` normalized to send `d₀ ↦ u₀`.
  have hex_norm : ∀ (B : Set V) (hB₀B : B₀ ⊆ B), B.Finite → 4 ≤ B.encard →
      (G.induce B).IsVertexConnected 2 →
      ∃ RB : (componentContract G B).RotationScheme, RB.IsPlanarMap ∧
        let d₀B : (componentContract G B).Dart :=
          ⟨(.inl ⟨v₀, hB₀B hv₀B₀⟩, .inl ⟨w₀, hB₀B hw₀B₀⟩),
            (componentContract_adj_inl_inl _ _).mpr hvw₀⟩
        (RB.rot d₀B).snd = .inl ⟨u₀, hB₀B hu₀B₀⟩ := by
    intro B hB₀B hBfin hB4 hB2
    have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin (hB₀ne.mono hB₀B)
    have hB3 := isVertexConnected_three_componentContract h3 hB4 hB2
    have hBplan := hplan.of_isMinor (isMinor_componentContract G B)
    obtain ⟨RB, hPRB⟩ := exists_isPlanarMap_of_threeConnected_isWagnerPlanar hB3 hBplan
    obtain ⟨R₁, hPR₁, hrot₁⟩ := exists_isPlanarMap_componentContract_refine hconn hB₀fin hBfin
      hB₀ne hB₀B (closedNbhd_spec hB₀sub) hPRB
    obtain ⟨_, u, huRB, huR₁⟩ := hrot₁ d₀ rfl
    rcases hPR₀.eq_or_eq_rev_of_threeConnected hB₀_3 hPR₁ with hEq | hRev
    · have hu_eq : u.1 = u₀ := by
        have h1 : (R₁.rot d₀B₀).snd = .inl u := huR₁
        rw [hEq, hrot0_snd] at h1
        exact congrArg Subtype.val (Sum.inl.inj h1).symm
      refine ⟨RB, hPRB, ?_⟩
      dsimp only; rw [huRB]; exact congrArg Sum.inl (Subtype.ext hu_eq)
    · -- Flip `RB` to `RB.rev`.
      obtain ⟨R₁', hPR₁', hrot₁'⟩ := exists_isPlanarMap_componentContract_refine hconn hB₀fin hBfin
        hB₀ne hB₀B (closedNbhd_spec hB₀sub) (RotationScheme.isPlanarMap_rev.mpr hPRB)
      obtain ⟨_, u', hu'RB, hu'R₁⟩ := hrot₁' d₀ rfl
      have hR₁'_eq : R₁' = R₀ := by
        rcases hPR₀.eq_or_eq_rev_of_threeConnected hB₀_3 hPR₁' with h | h
        · exact h
        · exfalso
          have hu_eq' : u'.1 = u.1 := by
            have h1 : (R₁'.rot d₀B₀).snd = .inl u' := hu'R₁
            have h2 : (R₁.rot d₀B₀).snd = .inl u := huR₁
            rw [h] at h1; rw [hRev] at h2
            exact congrArg Subtype.val (Sum.inl.inj (h1.symm.trans h2))
          have hRB_eq : RB.rev.rot ⟨(.inl ⟨v₀, hB₀B hv₀B₀⟩, .inl ⟨w₀, hB₀B hw₀B₀⟩),
              (componentContract_adj_inl_inl _ _).mpr hvw₀⟩ =
              RB.rot ⟨(.inl ⟨v₀, hB₀B hv₀B₀⟩, .inl ⟨w₀, hB₀B hw₀B₀⟩),
              (componentContract_adj_inl_inl _ _).mpr hvw₀⟩ := by
            apply Dart.ext; apply Prod.ext
            · rw [RB.rev.fst_rot, RB.fst_rot]
            · rw [hu'RB, huRB]; exact congrArg Sum.inl (Subtype.ext hu_eq')
          exact RB.rot_rot_ne_self_of_threeConnected_gen hB3 _
            (by rw [← hRB_eq, RotationScheme.rev_rot, Equiv.Perm.inv_def, RB.rot.apply_symm_apply])
      have hu'_eq : u'.1 = u₀ := by
        have h1 : (R₁'.rot d₀B₀).snd = .inl u' := hu'R₁
        rw [hR₁'_eq, hrot0_snd] at h1
        exact congrArg Subtype.val (Sum.inl.inj h1).symm
      refine ⟨RB.rev, RotationScheme.isPlanarMap_rev.mpr hPRB, ?_⟩
      dsimp only; rw [hu'RB]; exact congrArg Sum.inl (Subtype.ext hu'_eq)
  -- Coherence lemma: any two normalized planar maps on `B₁, B₂ ⊇ B₀` agree on any `d` with
  -- `N_G[{d.fst}] ⊆ B₁ ∩ B₂`.
  have hcohere : ∀ (B₁ B₂ : Set V) (h1 : B₀ ⊆ B₁) (h2 : B₀ ⊆ B₂)
      (h1fin : B₁.Finite) (h2fin : B₂.Finite) (h14 : 4 ≤ B₁.encard) (h24 : 4 ≤ B₂.encard)
      (h12 : (G.induce B₁).IsVertexConnected 2) (h22 : (G.induce B₂).IsVertexConnected 2)
      (R₁ : (componentContract G B₁).RotationScheme) (hPR₁ : R₁.IsPlanarMap)
      (R₂ : (componentContract G B₂).RotationScheme) (hPR₂ : R₂.IsPlanarMap),
      (R₁.rot ⟨(.inl ⟨v₀, h1 hv₀B₀⟩, .inl ⟨w₀, h1 hw₀B₀⟩),
        (componentContract_adj_inl_inl _ _).mpr hvw₀⟩).snd = .inl ⟨u₀, h1 hu₀B₀⟩ →
      (R₂.rot ⟨(.inl ⟨v₀, h2 hv₀B₀⟩, .inl ⟨w₀, h2 hw₀B₀⟩),
        (componentContract_adj_inl_inl _ _).mpr hvw₀⟩).snd = .inl ⟨u₀, h2 hu₀B₀⟩ →
      ∀ (d : G.Dart) (hN1 : closedNbhd G {d.fst} ⊆ B₁) (hN2 : closedNbhd G {d.fst} ⊆ B₂),
        let d₁ : (componentContract G B₁).Dart :=
          ⟨(.inl ⟨d.fst, hN1 (Or.inl rfl)⟩,
            .inl ⟨d.snd, hN1 (Or.inr (Set.mem_biUnion rfl d.adj))⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩
        let d₂ : (componentContract G B₂).Dart :=
          ⟨(.inl ⟨d.fst, hN2 (Or.inl rfl)⟩,
            .inl ⟨d.snd, hN2 (Or.inr (Set.mem_biUnion rfl d.adj))⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩
        ∃ w : V, ∃ hw1 : w ∈ B₁, ∃ hw2 : w ∈ B₂,
          (R₁.rot d₁).snd = .inl ⟨w, hw1⟩ ∧ (R₂.rot d₂).snd = .inl ⟨w, hw2⟩ := by
    intro B₁ B₂ h1 h2 h1fin h2fin h14 h24 h12 h22 R₁ hPR₁ R₂ hPR₂ hnorm1 hnorm2 d hN1 hN2
    obtain ⟨B₃, hB₃sub, hB₃fin, hB₃4, hB₃2⟩ :=
      exists_finite_twoConnected_superset h3 (h1fin.union h2fin)
    have h13 : B₁ ⊆ B₃ := Set.subset_union_left.trans hB₃sub
    have h23 : B₂ ⊆ B₃ := Set.subset_union_right.trans hB₃sub
    have h03 : B₀ ⊆ B₃ := h1.trans h13
    obtain ⟨R₃, hPR₃, hnorm3⟩ := hex_norm B₃ h03 hB₃fin hB₃4 hB₃2
    have hstep_sub : ∀ (Bi : Set V) (hi0 : B₀ ⊆ Bi) (hi3 : Bi ⊆ B₃)
        (hifin : Bi.Finite) (hi4 : 4 ≤ Bi.encard) (hi2 : (G.induce Bi).IsVertexConnected 2)
        (Ri : (componentContract G Bi).RotationScheme) (hPRi : Ri.IsPlanarMap)
        (hnormi : (Ri.rot ⟨(.inl ⟨v₀, hi0 hv₀B₀⟩, .inl ⟨w₀, hi0 hw₀B₀⟩),
          (componentContract_adj_inl_inl _ _).mpr hvw₀⟩).snd = .inl ⟨u₀, hi0 hu₀B₀⟩)
        (hNi : closedNbhd G {d.fst} ⊆ Bi),
        ∃ u : Bi,
          (R₃.rot ⟨(.inl ⟨d.fst, hi3 (hNi (Or.inl rfl))⟩,
            .inl ⟨d.snd, hi3 (hNi (Or.inr (Set.mem_biUnion rfl d.adj)))⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩).snd = .inl ⟨u.1, hi3 u.2⟩ ∧
          (Ri.rot ⟨(.inl ⟨d.fst, hNi (Or.inl rfl)⟩,
            .inl ⟨d.snd, hNi (Or.inr (Set.mem_biUnion rfl d.adj))⟩),
            (componentContract_adj_inl_inl _ _).mpr d.adj⟩).snd = .inl u := by
      intro Bi hi0 hi3 hifin hi4 hi2 Ri hPRi hnormi hNi
      have _ : Finite (CompContractV G Bi) := finite_compContractV hconn hifin (hB₀ne.mono hi0)
      have hi3c := isVertexConnected_three_componentContract h3 hi4 hi2
      have hS_spec : ∀ v ∈ ({v₀, d.fst} : Set V), v ∈ Bi ∧ ∀ w, G.Adj v w → w ∈ Bi := by
        rintro v (rfl | rfl)
        · exact ⟨hi0 (hB₀sub (Or.inl rfl)),
            fun w hw ↦ hi0 (hB₀sub (Or.inr (Set.mem_biUnion rfl hw)))⟩
        · exact ⟨hNi (Or.inl rfl), fun w hw ↦ hNi (Or.inr (Set.mem_biUnion rfl hw))⟩
      obtain ⟨Ri', hPRi', hroti'⟩ := exists_isPlanarMap_componentContract_refine hconn hifin hB₃fin
        (hB₀ne.mono hi0) hi3 hS_spec hPR₃
      obtain ⟨_, u_ref, hu_ref3, hu_refi'⟩ := hroti' d₀ (Or.inl rfl)
      have hu_ref_eq : u_ref.1 = u₀ := by
        have := hu_ref3.symm.trans hnorm3
        exact congrArg Subtype.val (Sum.inl.inj this)
      have hRi'_eq : Ri' = Ri := by
        rcases hPRi.eq_or_eq_rev_of_threeConnected hi3c hPRi' with h | h
        · exact h
        · exfalso
          have heq_rot : Ri.rev.rot ⟨(.inl ⟨v₀, hi0 hv₀B₀⟩, .inl ⟨w₀, hi0 hw₀B₀⟩),
              (componentContract_adj_inl_inl _ _).mpr hvw₀⟩ =
              Ri.rot ⟨(.inl ⟨v₀, hi0 hv₀B₀⟩, .inl ⟨w₀, hi0 hw₀B₀⟩),
              (componentContract_adj_inl_inl _ _).mpr hvw₀⟩ := by
            apply Dart.ext; apply Prod.ext
            · rw [Ri.rev.fst_rot, Ri.fst_rot]
            · rw [← h, hu_refi', hnormi]; exact congrArg Sum.inl (Subtype.ext hu_ref_eq)
          exact Ri.rot_rot_ne_self_of_threeConnected_gen hi3c _
            (by rw [← heq_rot, RotationScheme.rev_rot, Equiv.Perm.inv_def, Ri.rot.apply_symm_apply])
      obtain ⟨_, u, hu3, hui'⟩ := hroti' d (Or.inr rfl)
      exact ⟨u, hu3, hRi'_eq ▸ hui'⟩
    obtain ⟨u₁, hu₁3, hu₁1⟩ := hstep_sub B₁ h1 h13 h1fin h14 h12 R₁ hPR₁ hnorm1 hN1
    obtain ⟨u₂, hu₂3, hu₂2⟩ := hstep_sub B₂ h2 h23 h2fin h24 h22 R₂ hPR₂ hnorm2 hN2
    have heq : u₁.1 = u₂.1 := congrArg Subtype.val (Sum.inl.inj (hu₁3.symm.trans hu₂3))
    refine ⟨u₁.1, u₁.2, heq ▸ u₂.2, hu₁1, ?_⟩
    rw [hu₂2]; exact congrArg Sum.inl (Subtype.ext heq.symm)
  -- For each vertex `v`, pick a finite 2-connected `Bv ⊇ B₀ ∪ N_G[{v}]` and normalized `Rv`.
  let chooseB (v : V) :=
    exists_finite_twoConnected_superset h3
      (hB₀fin.union (closedNbhd_finite G (Set.finite_singleton v)))
  let Bv (v : V) : Set V := (chooseB v).choose
  have hBv_sub0 (v : V) : B₀ ⊆ Bv v := Set.subset_union_left.trans (chooseB v).choose_spec.1
  have hBv_subN (v : V) : closedNbhd G {v} ⊆ Bv v :=
    Set.subset_union_right.trans (chooseB v).choose_spec.1
  have hBv_fin (v : V) : (Bv v).Finite := (chooseB v).choose_spec.2.1
  have hBv_4 (v : V) : 4 ≤ (Bv v).encard := (chooseB v).choose_spec.2.2.1
  have hBv_2 (v : V) : (G.induce (Bv v)).IsVertexConnected 2 := (chooseB v).choose_spec.2.2.2
  let chooseR (v : V) := hex_norm (Bv v) (hBv_sub0 v) (hBv_fin v) (hBv_4 v) (hBv_2 v)
  let Rv (v : V) : (componentContract G (Bv v)).RotationScheme := (chooseR v).choose
  have hPRv (v : V) : (Rv v).IsPlanarMap := (chooseR v).choose_spec.1
  have hnormv (v : V) := (chooseR v).choose_spec.2
  have hrot_in_B : ∀ (v : V) (d : G.Dart) (hv : d.fst = v),
      ∃ (w : V) (hw : G.Adj v w) (hwB : w ∈ Bv v),
        (Rv v |>.rot ⟨(.inl ⟨v, hBv_subN v (Or.inl rfl)⟩,
          .inl ⟨d.snd, hBv_subN v (Or.inr (Set.mem_biUnion rfl (hv ▸ d.adj)))⟩),
          (componentContract_adj_inl_inl _ _).mpr (hv ▸ d.adj)⟩).snd = .inl ⟨w, hwB⟩ := by
    intro v d hv
    let dB : (componentContract G (Bv v)).Dart :=
      ⟨(.inl ⟨v, hBv_subN v (Or.inl rfl)⟩,
        .inl ⟨d.snd, hBv_subN v (Or.inr (Set.mem_biUnion rfl (hv ▸ d.adj)))⟩),
        (componentContract_adj_inl_inl _ _).mpr (hv ▸ d.adj)⟩
    have hadj_rot : (componentContract G (Bv v)).Adj (.inl ⟨v, hBv_subN v (Or.inl rfl)⟩)
        ((Rv v).rot dB).snd := by
      change (componentContract G (Bv v)).Adj dB.fst ((Rv v).rot dB).snd
      rw [← (Rv v).fst_rot dB]; exact ((Rv v).rot dB).adj
    obtain ⟨_, x, hx, w, hw, hxw⟩ := hadj_rot
    have hxv : x = v := hx; subst x
    have hwB : w ∈ Bv v := hBv_subN v (Or.inr (Set.mem_biUnion rfl hxw))
    exact ⟨w, hxw, hwB, by rw [← mem_compBranch_iff_compProj_eq.mp hw, compProj_of_mem hwB]⟩
  -- Define `rotFun : G.Dart → G.Dart` and its inverse via `Rv d.fst`.
  let dToB (v : V) (d : G.Dart) (hv : d.fst = v) : (componentContract G (Bv v)).Dart :=
    ⟨(.inl ⟨v, hBv_subN v (Or.inl rfl)⟩,
      .inl ⟨d.snd, hBv_subN v (Or.inr (Set.mem_biUnion rfl (hv ▸ d.adj)))⟩),
      (componentContract_adj_inl_inl _ _).mpr (hv ▸ d.adj)⟩
  have hB_to_G : ∀ (v : V) (dB : (componentContract G (Bv v)).Dart),
      dB.fst = .inl ⟨v, hBv_subN v (Or.inl rfl)⟩ →
      ∃ d : G.Dart, ∃ hv : d.fst = v, dToB v d hv = dB := by
    intro v dB hfst
    have hadj : (componentContract G (Bv v)).Adj (.inl ⟨v, hBv_subN v (Or.inl rfl)⟩) dB.snd := by
      rw [← hfst]; exact dB.adj
    obtain ⟨_, x, hx, w, hw, hxw⟩ := hadj
    have hxv : x = v := hx; subst x
    have hwB : w ∈ Bv v := hBv_subN v (Or.inr (Set.mem_biUnion rfl hxw))
    refine ⟨⟨(v, w), hxw⟩, rfl, Dart.ext _ _ (Prod.ext hfst.symm ?_)⟩
    rw [← mem_compBranch_iff_compProj_eq.mp hw, compProj_of_mem hwB]
  let rotFun (d : G.Dart) : G.Dart :=
    let h := hrot_in_B d.fst d rfl
    ⟨(d.fst, h.choose), h.choose_spec.choose⟩
  have hrotFun_dToB : ∀ (v : V) (d : G.Dart) (hv : d.fst = v),
      dToB v (rotFun d) hv = (Rv v).rot (dToB v d hv) := by
    intro v d hv; subst hv
    apply Dart.ext; apply Prod.ext
    · exact ((Rv d.fst).fst_rot (dToB d.fst d rfl)).symm
    · exact (hrot_in_B d.fst d rfl).choose_spec.choose_spec.choose_spec.symm
  let invFun (d : G.Dart) : G.Dart :=
    (hB_to_G d.fst ((Rv d.fst).rot⁻¹ (dToB d.fst d rfl))
      ((Rv d.fst).rev.fst_rot _)).choose
  have hinvFun_fst : ∀ d : G.Dart, (invFun d).fst = d.fst := fun d ↦
    (hB_to_G d.fst ((Rv d.fst).rot⁻¹ (dToB d.fst d rfl))
      ((Rv d.fst).rev.fst_rot _)).choose_spec.choose
  have hinvFun_dToB : ∀ d : G.Dart,
      dToB d.fst (invFun d) (hinvFun_fst d) = (Rv d.fst).rot⁻¹ (dToB d.fst d rfl) := fun d ↦
    (hB_to_G d.fst ((Rv d.fst).rot⁻¹ (dToB d.fst d rfl))
      ((Rv d.fst).rev.fst_rot _)).choose_spec.choose_spec
  have hdToB_inj : ∀ (v : V) (d₁ d₂ : G.Dart) (h1 : d₁.fst = v) (h2 : d₂.fst = v),
      dToB v d₁ h1 = dToB v d₂ h2 → d₁ = d₂ := by
    intro v d₁ d₂ h1 h2 heq
    apply Dart.ext; apply Prod.ext
    · exact h1.trans h2.symm
    · exact congrArg Subtype.val
        (Sum.inl.inj (congrArg (fun z : (componentContract G (Bv v)).Dart ↦ z.snd) heq))
  let rotEquiv : Equiv.Perm G.Dart :=
    { toFun := rotFun
      invFun := invFun
      left_inv := fun d ↦ by
        apply hdToB_inj d.fst _ d (hinvFun_fst (rotFun d)) rfl
        rw [hinvFun_dToB (rotFun d), hrotFun_dToB d.fst d rfl, Equiv.Perm.inv_def,
          (Rv d.fst).rot.symm_apply_apply]
      right_inv := fun d ↦ by
        apply hdToB_inj d.fst (rotFun (invFun d)) d (hinvFun_fst d) rfl
        rw [hrotFun_dToB d.fst (invFun d) (hinvFun_fst d), hinvFun_dToB d, Equiv.Perm.inv_def,
          (Rv d.fst).rot.apply_symm_apply] }
  have hrot_pow : ∀ (v : V) (d : G.Dart) (hv : d.fst = v) (k : ℤ),
      ∃ h : ((rotEquiv ^ k) d).fst = v,
        dToB v ((rotEquiv ^ k) d) h = ((Rv v).rot ^ k) (dToB v d hv) := by
    intro v d hv k
    induction k using Int.induction_on with
    | zero => exact ⟨hv, rfl⟩
    | succ n ih =>
      obtain ⟨h, heq⟩ := ih
      have h1 : (rotEquiv ^ ((n : ℤ) + 1)) d = rotFun ((rotEquiv ^ (n : ℤ)) d) := by
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
      have hfst : ((rotEquiv ^ ((n : ℤ) + 1)) d).fst = v := by rw [h1]; exact h
      refine ⟨hfst, ?_⟩
      have h2 : ((Rv v).rot ^ ((n : ℤ) + 1)) (dToB v d hv) =
          (Rv v).rot (((Rv v).rot ^ (n : ℤ)) (dToB v d hv)) := by
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rw [h2, ← heq, ← hrotFun_dToB v ((rotEquiv ^ (n : ℤ)) d) h]
      exact Dart.ext _ _
        (Prod.ext rfl (congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) h1))))
    | pred n ih =>
      obtain ⟨h, heq⟩ := ih
      have h1 : (rotEquiv ^ (-(n : ℤ) - 1)) d = invFun ((rotEquiv ^ (-(n : ℤ))) d) := by
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]; rfl
      have hfst : ((rotEquiv ^ (-(n : ℤ) - 1)) d).fst = v := by
        rw [h1, hinvFun_fst, h]
      refine ⟨hfst, ?_⟩
      have h2 : ((Rv v).rot ^ (-(n : ℤ) - 1)) (dToB v d hv) =
          (Rv v).rot⁻¹ (((Rv v).rot ^ (-(n : ℤ))) (dToB v d hv)) := by
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
      rw [h2, ← heq]
      have hstep : dToB v (invFun ((rotEquiv ^ (-(n : ℤ))) d)) (by rw [hinvFun_fst, h]) =
          (Rv v).rot⁻¹ (dToB v ((rotEquiv ^ (-(n : ℤ))) d) h) := by
        subst h; exact hinvFun_dToB _
      rw [← hstep]
      exact Dart.ext _ _
        (Prod.ext rfl (congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) h1))))
  let R : G.RotationScheme :=
    { rot := rotEquiv
      fst_rot := fun _ ↦ rfl
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        obtain ⟨k, hk⟩ := (Rv d₁.fst).sameCycle_of_fst_eq
          (d₁ := dToB d₁.fst d₁ rfl) (d₂ := dToB d₁.fst d₂ hfst.symm) rfl
        refine ⟨k, ?_⟩
        obtain ⟨h, heq⟩ := hrot_pow d₁.fst d₁ rfl k
        exact hdToB_inj d₁.fst _ _ h hfst.symm (heq.trans hk) }
  -- Verify `IsLocalPlanarScheme G R`.
  refine ⟨R, fun S B hSfin hBfin hB4 hB2 hSB ↦ ?_⟩
  obtain ⟨B', hB'sub, hB'fin, hB'4, hB'2⟩ :=
    exists_finite_twoConnected_superset h3 (hB₀fin.union hBfin)
  have hB₀B' : B₀ ⊆ B' := Set.subset_union_left.trans hB'sub
  have hBB' : B ⊆ B' := Set.subset_union_right.trans hB'sub
  obtain ⟨RB', hPRB', hnormB'⟩ := hex_norm B' hB₀B' hB'fin hB'4 hB'2
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.encard_empty] at hB4; exact not_lt_of_ge hB4 (by decide)
  obtain ⟨RB, hPRB, hrotB⟩ :=
    exists_isPlanarMap_componentContract_refine hconn hBfin hB'fin hBne hBB' hSB hPRB'
  refine ⟨RB, hPRB, fun d hv ↦ ?_⟩
  obtain ⟨hfst_eq, u, huB', huB⟩ := hrotB d hv
  have hN_B' : closedNbhd G {d.fst} ⊆ B' := by
    rintro x (rfl | hx)
    · exact hBB' (hSB d.fst hv).1
    · rw [Set.mem_iUnion₂] at hx
      obtain ⟨_, rfl, hadj⟩ := hx
      exact hBB' ((hSB d.fst hv).2 x hadj)
  obtain ⟨w, hwB', hwBv, hB'_w, hBv_w⟩ :=
    hcohere B' (Bv d.fst) hB₀B' (hBv_sub0 d.fst) hB'fin (hBv_fin d.fst) hB'4 (hBv_4 d.fst)
      hB'2 (hBv_2 d.fst) RB' hPRB' (Rv d.fst) (hPRv d.fst) hnormB' (hnormv d.fst) d
      hN_B' (hBv_subN d.fst)
  have hu_eq_w : u.1 = w := congrArg Subtype.val (Sum.inl.inj (huB'.symm.trans hB'_w))
  have hw_eq_rot : w = (R.rot d).snd := by
    have h1 := (hrotFun_dToB d.fst d rfl).symm
    have h2 : ((Rv d.fst).rot (dToB d.fst d rfl)).snd = .inl ⟨(R.rot d).snd, _⟩ :=
      congrArg (fun z : (componentContract G (Bv d.fst)).Dart ↦ z.snd) h1
    exact congrArg Subtype.val (Sum.inl.inj (hBv_w.symm.trans h2))
  refine ⟨hfst_eq, ?_⟩
  rw [huB]; exact congrArg Sum.inl (Subtype.ext (hu_eq_w.trans hw_eq_rot))

/-- **Infinite Whitney Uniqueness**: any two locally planar rotation schemes on a 3-connected,
locally finite graph `G` are equal or reverses of each other. -/
theorem IsLocalPlanarScheme.eq_or_eq_rev {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R₁ R₂ : G.RotationScheme}
    (hL₁ : G.IsLocalPlanarScheme R₁) (hL₂ : G.IsLocalPlanarScheme R₂) :
    R₂ = R₁ ∨ R₂ = R₁.rev := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  have hcard4 : (4 : ENat) ≤ ENat.card V := (isVertexConnected_iff.mp h3).1
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    rw [← Set.encard_univ, Set.univ_eq_empty_iff.mpr h, Set.encard_empty] at hcard4
    exact not_lt_of_ge hcard4 (by decide)
  obtain ⟨v₀⟩ := hneV
  obtain ⟨w₀, _, _, hvw₀⟩ := h3.exists_adj_ne_two_gen v₀ v₀ v₀
  let d₀ : G.Dart := ⟨(v₀, w₀), hvw₀⟩
  -- Compare `R₁` and `R₂` at any pair `{d₀, d}` via a single finite 2-connected `B`.
  have hpair : ∀ d : G.Dart,
      (R₂.rot d₀ = R₁.rot d₀ ∧ R₂.rot d = R₁.rot d) ∨
      (R₂.rot d₀ = R₁.rev.rot d₀ ∧ R₂.rot d = R₁.rev.rot d) := by
    intro d
    let S : Set V := {v₀, d.fst}
    have hSfin : S.Finite := (Set.finite_singleton d.fst).insert v₀
    obtain ⟨B, hBsub, hBfin, hB4, hB2⟩ :=
      exists_finite_twoConnected_superset h3 (closedNbhd_finite G hSfin)
    have hBne : B.Nonempty := ⟨v₀, hBsub (Or.inl (Or.inl rfl))⟩
    have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin hBne
    have hB3 := isVertexConnected_three_componentContract h3 hB4 hB2
    obtain ⟨RB₁, hPRB₁, hagree₁⟩ := hL₁ S B hSfin hBfin hB4 hB2 (closedNbhd_spec hBsub)
    obtain ⟨RB₂, hPRB₂, hagree₂⟩ := hL₂ S B hSfin hBfin hB4 hB2 (closedNbhd_spec hBsub)
    have hrev_at : ∀ (e : G.Dart) (he : e.fst ∈ S), RB₂ = RB₁.rev → R₂.rot e = R₁.rev.rot e := by
      intro e he hrev
      have he' := hagree₁ (R₁.rev.rot e) (by rw [R₁.rev.fst_rot]; exact he)
      have he2 := hagree₂ e he
      have hR1_eq : R₁.rot (R₁.rev.rot e) = e := by
        rw [RotationScheme.rev_rot, Equiv.Perm.inv_def, R₁.rot.apply_symm_apply]
      let eB : (componentContract G B).Dart :=
        ⟨(.inl ⟨e.fst, (closedNbhd_spec hBsub e.fst he).1⟩,
          .inl ⟨e.snd, (closedNbhd_spec hBsub e.fst he).2 e.snd e.adj⟩),
          (componentContract_adj_inl_inl _ _).mpr e.adj⟩
      let e'B : (componentContract G B).Dart :=
        ⟨(.inl ⟨(R₁.rev.rot e).fst,
            (closedNbhd_spec hBsub _ (by rw [R₁.rev.fst_rot]; exact he)).1⟩,
          .inl ⟨(R₁.rev.rot e).snd,
            (closedNbhd_spec hBsub _ (by rw [R₁.rev.fst_rot]; exact he)).2 _ (R₁.rev.rot e).adj⟩),
          (componentContract_adj_inl_inl _ _).mpr (R₁.rev.rot e).adj⟩
      have hRB1_e' : RB₁.rot e'B = eB := by
        apply Dart.ext; apply Prod.ext
        · rw [he'.1]; exact congrArg Sum.inl (Subtype.ext (R₁.rev.fst_rot e))
        · rw [he'.2]
          exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) hR1_eq))
      have hRB2_e : RB₂.rot eB = e'B := by
        rw [hrev, RotationScheme.rev_rot, ← hRB1_e', Equiv.Perm.inv_def, RB₁.rot.symm_apply_apply]
      apply Dart.ext; apply Prod.ext
      · rw [R₂.fst_rot, R₁.rev.fst_rot]
      · have h1 := he2.2
        rw [hRB2_e] at h1
        exact congrArg Subtype.val (Sum.inl.inj h1).symm
    rcases hPRB₁.eq_or_eq_rev_of_threeConnected hB3 hPRB₂ with hEq | hRev
    · left
      have heq_at : ∀ (e : G.Dart) (he : e.fst ∈ S), R₂.rot e = R₁.rot e := by
        intro e he
        have h1 := (hagree₁ e he).2
        have h2 := (hagree₂ e he).2
        rw [hEq] at h2
        apply Dart.ext; apply Prod.ext
        · rw [R₂.fst_rot, R₁.fst_rot]
        · exact congrArg Subtype.val (Sum.inl.inj (h2.symm.trans h1))
      exact ⟨heq_at d₀ (Or.inl rfl), heq_at d (Or.inr rfl)⟩
    · right
      exact ⟨hrev_at d₀ (Or.inl rfl) hRev, hrev_at d (Or.inr rfl) hRev⟩
  have hne₀ : R₁.rot d₀ ≠ R₁.rev.rot d₀ := fun h ↦
    R₁.rot_rot_ne_self_of_threeConnected_gen h3 d₀
      (by rw [h, RotationScheme.rev_rot, Equiv.Perm.inv_def, R₁.rot.apply_symm_apply])
  rcases hpair d₀ with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    apply RotationScheme.ext; apply Equiv.ext; intro d
    rcases hpair d with ⟨_, hd⟩ | ⟨hbad, _⟩
    · exact hd
    · exact (hne₀ (hpos.symm.trans hbad)).elim
  · right
    apply RotationScheme.ext; apply Equiv.ext; intro d
    rcases hpair d with ⟨hbad, _⟩ | ⟨_, hd⟩
    · exact (hne₀ (hbad.symm.trans hneg)).elim
    · exact hd

/-- `IsLocalPlanarScheme` is preserved by graph isomorphisms. -/
lemma Iso.isLocalPlanarScheme_mapRotationScheme {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R) :
    H.IsLocalPlanarScheme (e.mapRotationScheme R) := by
  classical
  intro S B hSfin hBfin hB4 hB2 hSB
  let S' : Set V := e.symm '' S
  let B' : Set V := e.symm '' B
  have hS'fin : S'.Finite := hSfin.image _
  have hB'fin : B'.Finite := hBfin.image _
  have hB'4 : 4 ≤ B'.encard := by rwa [Function.Injective.encard_image e.symm.injective]
  let eB : G.induce B' ≃g H.induce B :=
    { toFun := fun x ↦
        ⟨e x.1, by obtain ⟨y, hy, hxy⟩ := x.2; rw [← hxy, e.apply_symm_apply]; exact hy⟩
      invFun := fun y ↦ ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  have hB'2 : (G.induce B').IsVertexConnected 2 := by
    have hB2' := SimpleGraph.isVertexConnected_iff.mp hB2
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨by rw [ENat.card_congr eB.toEquiv]; exact hB2'.1, fun {T} hT x y ↦ ?_⟩
    have hT' : (eB '' T).encard < 2 := by rwa [Function.Injective.encard_image eB.injective]
    have hpre := hB2'.2 hT'
    let isoT : (G.induce B').induce Tᶜ ≃g (H.induce B).induce (eB '' T)ᶜ :=
      { toFun := fun u ↦ ⟨eB u.1, by rintro ⟨v, hv, hvu⟩; exact u.2 (eB.injective hvu ▸ hv)⟩
        invFun := fun v ↦ ⟨eB.symm v.1, fun h ↦ v.2 ⟨eB.symm v.1, h, eB.apply_symm_apply v.1⟩⟩
        left_inv := fun u ↦ Subtype.ext (eB.symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext (eB.apply_symm_apply v.1)
        map_rel_iff' := fun {a b} ↦ eB.map_rel_iff }
    have hr := (hpre (isoT x) (isoT y)).map isoT.symm.toHom
    change ((G.induce B').induce Tᶜ).Reachable (isoT.symm (isoT x)) (isoT.symm (isoT y)) at hr
    rwa [isoT.symm_apply_apply, isoT.symm_apply_apply] at hr
  have hSB' : ∀ v ∈ S', v ∈ B' ∧ ∀ w, G.Adj v w → w ∈ B' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, (hSB x hx).1, rfl⟩, fun w hw ↦ ?_⟩
    have hadj : H.Adj x (e w) := by
      have := e.map_rel_iff.mpr hw; rwa [e.apply_symm_apply] at this
    exact ⟨e w, (hSB x hx).2 (e w) hadj, e.symm_apply_apply w⟩
  obtain ⟨RB', hPRB', hagree'⟩ := hL S' B' hS'fin hB'fin hB'4 hB'2 hSB'
  -- Build isomorphism `componentContract G B' ≃g componentContract H B`.
  let eCompl : G.induce B'ᶜ ≃g H.induce Bᶜ :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 ⟨e x.1, h, e.symm_apply_apply x.1⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun ⟨z, hz, hzy⟩ ↦ y.2 ((e.symm.injective hzy) ▸ hz)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  let eComp : (G.induce B'ᶜ).ConnectedComponent ≃ (H.induce Bᶜ).ConnectedComponent :=
    { toFun := ConnectedComponent.map eCompl.toHom
      invFun := ConnectedComponent.map eCompl.symm.toHom
      left_inv := fun C ↦ by
        induction C using ConnectedComponent.ind with
        | h x =>
          change (G.induce B'ᶜ).connectedComponentMk (eCompl.symm (eCompl x)) = _
          rw [eCompl.symm_apply_apply]
      right_inv := fun C ↦ by
        induction C using ConnectedComponent.ind with
        | h y =>
          change (H.induce Bᶜ).connectedComponentMk (eCompl (eCompl.symm y)) = _
          rw [eCompl.apply_symm_apply] }
  let eCC : componentContract G B' ≃g componentContract H B :=
    { toEquiv := Equiv.sumCongr eB.toEquiv eComp
      map_rel_iff' := fun {p q} ↦ by
        have hbr : ∀ (r : CompContractV G B') (v : V),
            v ∈ compBranch G B' r ↔
              e v ∈ compBranch H B (Equiv.sumCongr eB.toEquiv eComp r) := by
          intro r v
          cases r with
          | inl x =>
            simp only [compBranch_inl, Set.mem_singleton_iff, Equiv.sumCongr_apply, Sum.map_inl]
            exact ⟨fun h ↦ h ▸ rfl, fun h ↦ e.injective h⟩
          | inr C =>
            simp only [compBranch_inr, Set.mem_ofPred_eq, Equiv.sumCongr_apply, Sum.map_inr]
            constructor
            · rintro ⟨hv, hC⟩
              refine ⟨fun h ↦ hv ⟨e v, h, e.symm_apply_apply v⟩, ?_⟩
              rw [← hC]; rfl
            · rintro ⟨hev, hC⟩
              have hv : v ∉ B' := fun ⟨z, hz, hzv⟩ ↦
                hev (by
                  have := congrArg e hzv; rw [e.apply_symm_apply] at this; exact this ▸ hz)
              refine ⟨hv, ?_⟩
              have h1 : eComp ((G.induce B'ᶜ).connectedComponentMk ⟨v, hv⟩) = eComp C := hC
              exact eComp.injective h1
        constructor
        · rintro ⟨hne, u, hu, v, hv, huv⟩
          refine ⟨fun h ↦ hne (congrArg (Equiv.sumCongr eB.toEquiv eComp) h),
            e.symm u, (hbr p (e.symm u)).mpr (by simpa using hu),
            e.symm v, (hbr q (e.symm v)).mpr (by simpa using hv),
            e.symm.map_rel_iff.mpr huv⟩
        · rintro ⟨hne, u, hu, v, hv, huv⟩
          exact ⟨fun h ↦ hne ((Equiv.sumCongr eB.toEquiv eComp).injective h),
            e u, (hbr p u).mp hu, e v, (hbr q v).mp hv, e.map_rel_iff.mpr huv⟩ }
  refine ⟨eCC.mapRotationScheme RB', (eCC.isPlanarMap_mapRotationScheme).mpr hPRB',
    fun d hv ↦ ?_⟩
  dsimp only
  let d' : G.Dart := e.dartEquiv.symm d
  have hd'_mem : d'.fst ∈ S' := ⟨d.fst, hv, rfl⟩
  have hstep := hagree' d' hd'_mem
  have hdart_eq : (⟨(.inl ⟨d.fst, (hSB d.fst hv).1⟩,
      .inl ⟨d.snd, (hSB d.fst hv).2 d.snd d.adj⟩),
      (componentContract_adj_inl_inl _ _).mpr d.adj⟩ : (componentContract H B).Dart) =
      eCC.dartEquiv ⟨(.inl ⟨d'.fst, (hSB' d'.fst hd'_mem).1⟩,
        .inl ⟨d'.snd, (hSB' d'.fst hd'_mem).2 d'.snd d'.adj⟩),
        (componentContract_adj_inl_inl _ _).mpr d'.adj⟩ := by
    apply Dart.ext; apply Prod.ext <;>
      exact congrArg Sum.inl (Subtype.ext (e.apply_symm_apply _).symm)
  rw [hdart_eq, Iso.mapRotationScheme_rot_apply]
  refine ⟨?_, ?_⟩
  · change eCC (RB'.rot _).fst = _; rw [hstep.1]
    exact congrArg Sum.inl (Subtype.ext (e.apply_symm_apply d.fst))
  · change eCC (RB'.rot _).snd = _; rw [hstep.2]
    exact congrArg Sum.inl (Subtype.ext rfl)

/-- **Automorphism Rigidity**: every automorphism of a 3-connected locally finite graph `G`
either preserves or reverses a locally planar rotation scheme `R`. -/
theorem IsLocalPlanarScheme.mapRotationScheme_eq_or_rev {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (g : G ≃g G) :
    g.mapRotationScheme R = R ∨ g.mapRotationScheme R = R.rev :=
  hL.eq_or_eq_rev h3 (g.isLocalPlanarScheme_mapRotationScheme hL)

end CanonicalScheme

/-! ### 3. Orientation-Preserving Subgroup, Free Dart Action, Face Bound & Simplicity -/

section OrientationPreserving

/-- Composition law for `Iso.mapRotationScheme`. -/
lemma Iso.mapRotationScheme_mul {G : SimpleGraph V} (g h : G ≃g G) (R : G.RotationScheme) :
    (g * h).mapRotationScheme R = g.mapRotationScheme (h.mapRotationScheme R) := by
  apply RotationScheme.ext; apply Equiv.ext; intro d
  change (g * h).dartEquiv (R.rot ((g * h).dartEquiv.symm d)) =
    g.dartEquiv (h.dartEquiv (R.rot (h.dartEquiv.symm (g.dartEquiv.symm d))))
  rfl

lemma Iso.mapRotationScheme_one {G : SimpleGraph V} (R : G.RotationScheme) :
    (1 : G ≃g G).mapRotationScheme R = R := by
  apply RotationScheme.ext; apply Equiv.ext; intro d; rfl

lemma Iso.mapRotationScheme_rev {G : SimpleGraph V} (g : G ≃g G) (R : G.RotationScheme) :
    g.mapRotationScheme R.rev = (g.mapRotationScheme R).rev := by
  apply RotationScheme.ext; apply Equiv.ext; intro d
  change g.dartEquiv (R.rot⁻¹ (g.dartEquiv.symm d)) =
    (g.dartEquiv.permCongr R.rot)⁻¹ d
  apply (g.dartEquiv.permCongr R.rot).injective
  rw [Equiv.Perm.inv_def (g.dartEquiv.permCongr R.rot),
    (g.dartEquiv.permCongr R.rot).apply_symm_apply]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]

/-- The subgroup of orientation-preserving automorphisms of `(G, R)`. -/
def orientPresSubgroup {G : SimpleGraph V} (R : G.RotationScheme) : Subgroup (G ≃g G) where
  carrier := {g : G ≃g G | g.mapRotationScheme R = R}
  one_mem' := Iso.mapRotationScheme_one R
  mul_mem' {g h} hg hh := by
    change (g * h).mapRotationScheme R = R
    rw [Iso.mapRotationScheme_mul, hh, hg]
  inv_mem' {g} hg := by
    change g⁻¹.mapRotationScheme R = R
    have h1 : g⁻¹.mapRotationScheme (g.mapRotationScheme R) =
        (g⁻¹ * g).mapRotationScheme R :=
      (Iso.mapRotationScheme_mul g⁻¹ g R).symm
    rw [hg, inv_mul_cancel, Iso.mapRotationScheme_one] at h1
    exact h1

/-- Orientation-preserving automorphisms commute with `R.rot` on `G.Dart`. -/
lemma orientPresSubgroup_smul_rot {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : G.Dart) :
    g.1.dartEquiv (R.rot d) = R.rot (g.1.dartEquiv d) := by
  have hg : g.1.mapRotationScheme R = R := g.2
  have h1 := congrArg (fun S : G.RotationScheme ↦ S.rot (g.1.dartEquiv d)) hg
  rw [Iso.mapRotationScheme_rot_apply] at h1
  exact h1

lemma orientPresSubgroup_smul_facePerm {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : G.Dart) :
    g.1.dartEquiv (R.facePerm d) = R.facePerm (g.1.dartEquiv d) := by
  have h1 := congrArg (fun f : Equiv.Perm G.Dart ↦ f (g.1.dartEquiv d))
    (g.1.facePerm_mapRotationScheme R)
  have hg : g.1.mapRotationScheme R = R := g.2
  rw [hg] at h1
  simpa [Equiv.permCongr_apply] using h1.symm

/-- **Free Action on Darts**: in a connected graph `G`, any orientation-preserving automorphism
fixing a single dart is the identity. -/
theorem orientPresSubgroup_eq_one_of_fix_dart {G : SimpleGraph V} (hconn : G.Connected)
    {R : G.RotationScheme} (g : orientPresSubgroup R) {d₀ : G.Dart}
    (hfix : g.1.dartEquiv d₀ = d₀) : g = 1 := by
  have hfix_pow : ∀ (d : G.Dart), g.1.dartEquiv d = d → ∀ k : ℤ,
      g.1.dartEquiv ((R.rot ^ k) d) = (R.rot ^ k) d := by
    intro d hd k
    induction k using Int.induction_on with
    | zero => exact hd
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        orientPresSubgroup_smul_rot, ih]
    | pred n ih =>
      have hinv : ∀ e : G.Dart, g.1.dartEquiv e = e →
          g.1.dartEquiv (R.rot⁻¹ e) = R.rot⁻¹ e := by
        intro e he
        apply R.rot.injective
        rw [← orientPresSubgroup_smul_rot, Equiv.Perm.inv_def, R.rot.apply_symm_apply, he]
      rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by omega, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      exact hinv _ ih
  have hfix_same_fst : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst →
      g.1.dartEquiv d₁ = d₁ → g.1.dartEquiv d₂ = d₂ := by
    intro d₁ d₂ hfst h1
    obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq hfst
    rw [← hk]; exact hfix_pow d₁ h1 k
  have hfix_symm : ∀ {d : G.Dart}, g.1.dartEquiv d = d → g.1.dartEquiv d.symm = d.symm := by
    intro d hd
    apply Dart.ext; apply Prod.ext
    · exact congrArg (fun z : G.Dart ↦ z.snd) hd
    · exact congrArg (fun z : G.Dart ↦ z.fst) hd
  have hfix_walk : ∀ {u v : V} (p : G.Walk u v),
      (∃ d : G.Dart, d.fst = u ∧ g.1.dartEquiv d = d) → g.1 v = v := by
    intro u v p
    induction p with
    | nil => rintro ⟨d, rfl, hd⟩; exact congrArg (fun z : G.Dart ↦ z.fst) hd
    | @cons a b c hab q ih =>
      rintro ⟨d, rfl, hd⟩
      let e : G.Dart := ⟨(d.fst, b), hab⟩
      have he : g.1.dartEquiv e = e := hfix_same_fst (d₁ := d) (d₂ := e) rfl hd
      exact ih ⟨e.symm, rfl, hfix_symm he⟩
  apply Subtype.ext; ext v
  obtain ⟨p⟩ := hconn d₀.fst v
  exact hfix_walk p ⟨d₀, rfl, hfix⟩

/-- `orientPresSubgroup R` has index `≤ 2` in `G ≃g G` whenever `G` is 3-connected and locally
finite and `R` is locally planar; hence `orientPresSubgroup R` acts quasi-transitively on `V`
whenever `G` is quasi-transitive. -/
theorem IsLocalPlanarScheme.isQuasiTransitiveAction_orientPres {G : SimpleGraph V}
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) {R : G.RotationScheme}
    (hL : G.IsLocalPlanarScheme R) (hqt : G.IsQuasiTransitive) :
    G.IsQuasiTransitiveAction (orientPresSubgroup R) := by
  classical
  have hiso : G.IsIsometricAction (orientPresSubgroup R) := ⟨fun g ↦ g.1.map_rel_iff⟩
  refine ⟨?_, hiso⟩
  by_cases hex_rev : ∃ g₀ : G ≃g G, g₀.mapRotationScheme R = R.rev
  · obtain ⟨g₀, hg₀⟩ := hex_rev
    have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
    let f : MulAction.orbitRel.Quotient (G ≃g G) V × Bool →
        MulAction.orbitRel.Quotient (orientPresSubgroup R) V := fun p ↦
      if p.2 then ⟦g₀ (Quotient.out p.1)⟧ else ⟦Quotient.out p.1⟧
    refine Finite.of_surjective f fun q ↦ ?_
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    let qG : MulAction.orbitRel.Quotient (G ≃g G) V := ⟦v⟧
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq qG)
    have hgv : g v = Quotient.out qG := hg
    rcases hL.mapRotationScheme_eq_or_rev h3 g with hpos | hneg
    · refine ⟨(qG, false), ?_⟩
      dsimp only [f]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Quotient.sound ⟨⟨g, hpos⟩, hgv⟩
    · have hprod : (g₀ * g).mapRotationScheme R = R := by
        rw [Iso.mapRotationScheme_mul, hneg, Iso.mapRotationScheme_rev, hg₀, RotationScheme.rev_rev]
      refine ⟨(qG, true), ?_⟩
      dsimp only [f]; simp only [↓reduceIte]
      exact Quotient.sound ⟨⟨g₀ * g, hprod⟩,
        by change (g₀ * g) v = g₀ (Quotient.out qG); rw [← hgv]; rfl⟩
  · push Not at hex_rev
    have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
    let f : MulAction.orbitRel.Quotient (G ≃g G) V →
        MulAction.orbitRel.Quotient (orientPresSubgroup R) V :=
      Quotient.map' id fun u v ⟨g, hg⟩ ↦ by
        rcases hL.mapRotationScheme_eq_or_rev h3 g with hpos | hneg
        · exact ⟨⟨g, hpos⟩, hg⟩
        · exact (hex_rev g hneg).elim
    exact Finite.of_surjective f fun q ↦
      let ⟨v, hv⟩ := Quotient.exists_rep q; ⟨⟦v⟧, hv⟩

/-- When `G` is locally finite, 3-connected, quasi-transitive, and `R` is locally planar,
`orientPresSubgroup R` has finitely many orbits on `G.Dart`. -/
theorem IsLocalPlanarScheme.finite_dart_orbits_orientPres {G : SimpleGraph V}
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) {R : G.RotationScheme}
    (hL : G.IsLocalPlanarScheme R) (hqt : G.IsQuasiTransitive) :
    ∃ F : Finset G.Dart, ∀ d : G.Dart, ∃ g : orientPresSubgroup R, g.1.dartEquiv d ∈ F := by
  classical
  have hqtP := hL.isQuasiTransitiveAction_orientPres h3 hqt
  have _ : Finite (MulAction.orbitRel.Quotient (orientPresSubgroup R) V) := hqtP.1
  let _ : Fintype (MulAction.orbitRel.Quotient (orientPresSubgroup R) V) := Fintype.ofFinite _
  let repV : Finset V :=
    (Finset.univ : Finset (MulAction.orbitRel.Quotient (orientPresSubgroup R) V)).image Quotient.out
  let dartsAt (v : V) : Finset G.Dart :=
    (G.neighborFinset v).attach.map
      ⟨fun w ↦ ⟨(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩,
       fun a b h ↦ Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) h)⟩
  let F : Finset G.Dart := repV.biUnion dartsAt
  refine ⟨F, fun d ↦ ?_⟩
  let q : MulAction.orbitRel.Quotient (orientPresSubgroup R) V := ⟦d.fst⟧
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
  have hgfst : g.1 d.fst = Quotient.out q := hg
  refine ⟨g, Finset.mem_biUnion.mpr ⟨Quotient.out q,
    Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩⟩
  rw [Finset.mem_map]
  have hadj' : G.Adj (Quotient.out q) (g.1 d.snd) := by
    rw [← hgfst]; exact g.1.map_rel_iff.mpr d.adj
  refine ⟨⟨g.1 d.snd, (G.mem_neighborFinset _ _).mpr hadj'⟩, Finset.mem_attach _ _, ?_⟩
  apply Dart.ext; apply Prod.ext
  · exact hgfst.symm
  · rfl

/-- **Uniform Finite-Face Length Bound**: in a 3-connected, locally finite, quasi-transitive graph
with a locally planar rotation scheme `R`, all finite faces have uniformly bounded length. -/
theorem IsLocalPlanarScheme.exists_faceLen_bound {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hqt : G.IsQuasiTransitive) :
    ∃ M : ℕ, ∀ d : G.Dart, R.HasFiniteFace d → R.faceLen d ≤ M := by
  classical
  obtain ⟨F, hF⟩ := hL.finite_dart_orbits_orientPres h3 hqt
  let M : ℕ := F.sup fun d ↦ R.faceLen d
  refine ⟨M, fun d hfin ↦ ?_⟩
  obtain ⟨g, hg⟩ := hF d
  have hpow_eq : ∀ n : ℕ, g.1.dartEquiv ((R.facePerm ^ n) d) =
      (R.facePerm ^ n) (g.1.dartEquiv d) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        orientPresSubgroup_smul_facePerm, ih]
  have hlen_eq : R.faceLen d = R.faceLen (g.1.dartEquiv d) := by
    have hfin' : R.HasFiniteFace (g.1.dartEquiv d) := by
      obtain ⟨n, hn_pos, hn_eq⟩ := hfin
      exact ⟨n, hn_pos, by rw [← hpow_eq, hn_eq]⟩
    apply le_antisymm
    · have h1 : (R.facePerm ^ R.faceLen (g.1.dartEquiv d)) d = d := by
        apply g.1.dartEquiv.injective
        rw [hpow_eq]; exact R.pow_faceLen_facePerm hfin'
      by_contra hlt; push Not at hlt
      exact R.pow_ne_self_of_lt_faceLen hfin (R.faceLen_pos hfin') hlt h1
    · have h1 : (R.facePerm ^ R.faceLen d) (g.1.dartEquiv d) = g.1.dartEquiv d := by
        rw [← hpow_eq, R.pow_faceLen_facePerm hfin]
      by_contra hlt; push Not at hlt
      exact R.pow_ne_self_of_lt_faceLen hfin' (R.faceLen_pos hfin) hlt h1
  rw [hlen_eq]
  exact Finset.le_sup (f := fun e ↦ R.faceLen e) hg

/-- Local planar approximations agree with `R.facePerm` along any finite sequence of darts whose
vertices lie in `S`. -/
lemma IsLocalPlanarScheme.facePerm_pow_agree {G : SimpleGraph V} {R : G.RotationScheme}
    {S B : Set V} (hSB : ∀ v ∈ S, v ∈ B ∧ ∀ w : V, G.Adj v w → w ∈ B)
    {RB : (componentContract G B).RotationScheme}
    (hagree : ∀ (d : G.Dart) (hv : d.fst ∈ S),
      let hvB : d.fst ∈ B := (hSB d.fst hv).1
      let hwB : d.snd ∈ B := (hSB d.fst hv).2 d.snd d.adj
      let hrB : (R.rot d).snd ∈ B :=
        (hSB d.fst hv).2 (R.rot d).snd ((R.fst_rot d) ▸ (R.rot d).adj)
      let dB : (componentContract G B).Dart :=
        ⟨(.inl ⟨d.fst, hvB⟩, .inl ⟨d.snd, hwB⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩
      (RB.rot dB).fst = .inl ⟨d.fst, hvB⟩ ∧ (RB.rot dB).snd = .inl ⟨(R.rot d).snd, hrB⟩)
    (d₀ : G.Dart) (n : ℕ) (hd₀ : d₀.fst ∈ S)
    (hverts : ∀ k : ℕ, k ≤ n → ((R.facePerm ^ k) d₀).fst ∈ S) :
    let d₀B : (componentContract G B).Dart :=
      ⟨(.inl ⟨d₀.fst, (hSB d₀.fst hd₀).1⟩, .inl ⟨d₀.snd, (hSB d₀.fst hd₀).2 d₀.snd d₀.adj⟩),
        (componentContract_adj_inl_inl _ _).mpr d₀.adj⟩
    let dn := (R.facePerm ^ n) d₀
    let hdn : dn.fst ∈ S := hverts n le_rfl
    let dnB : (componentContract G B).Dart :=
      ⟨(.inl ⟨dn.fst, (hSB dn.fst hdn).1⟩, .inl ⟨dn.snd, (hSB dn.fst hdn).2 dn.snd dn.adj⟩),
        (componentContract_adj_inl_inl _ _).mpr dn.adj⟩
    (RB.facePerm ^ n) d₀B = dnB := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    have hih := ih (fun k hk ↦ hverts k (Nat.le_succ_of_le hk))
    dsimp only at hih
    rw [pow_succ', Equiv.Perm.mul_apply, hih]
    let dn := (R.facePerm ^ n) d₀
    have hdn_snd : dn.snd ∈ S := by
      have h1 : ((R.facePerm ^ (n + 1)) d₀).fst = dn.snd := by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm dn
      rw [← h1]; exact hverts (n + 1) le_rfl
    have hstep := hagree dn.symm hdn_snd
    have hsucc : (R.facePerm ^ (n + 1)) d₀ = R.rot dn.symm := by
      rw [pow_succ', Equiv.Perm.mul_apply, RotationScheme.facePerm_apply]
    apply Dart.ext; apply Prod.ext
    · rw [RotationScheme.facePerm_apply]
      change (RB.rot ⟨(.inl ⟨dn.symm.fst, _⟩, .inl ⟨dn.symm.snd, _⟩), _⟩).fst = _
      rw [hstep.1]
      exact congrArg Sum.inl (Subtype.ext (by
        change dn.symm.fst = ((R.facePerm ^ (n + 1)) d₀).fst
        rw [hsucc, R.fst_rot]))
    · rw [RotationScheme.facePerm_apply]
      change (RB.rot ⟨(.inl ⟨dn.symm.fst, _⟩, .inl ⟨dn.symm.snd, _⟩), _⟩).snd = _
      rw [hstep.2]
      exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd) hsucc.symm))

/-- **Finite Face Simplicity**: in a 3-connected, locally finite graph with a locally planar
rotation scheme `R`, every finite face `R.faceWalk d₀` is a simple cycle (`Nodup`, length `≥ 3`). -/
theorem IsLocalPlanarScheme.faceWalk_nodup_and_three_le {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {d₀ : G.Dart} (hfin : R.HasFiniteFace d₀) :
    (R.faceWalk d₀).Nodup ∧ 3 ≤ (R.faceWalk d₀).length := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  let S : Set V := {v | v ∈ R.faceWalk d₀}
  have hSfin : S.Finite := List.finite_toSet _
  obtain ⟨B, hBsub, hBfin, hB4, hB2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G hSfin)
  have hBne : B.Nonempty := ⟨d₀.fst, hBsub (Or.inl (by
    rw [← R.head_faceWalk hfin]; exact List.head_mem (R.faceWalk_ne_nil hfin)))⟩
  have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin hBne
  have hB3 := isVertexConnected_three_componentContract h3 hB4 hB2
  obtain ⟨RB, hPRB, hagree⟩ := hL S B hSfin hBfin hB4 hB2 (closedNbhd_spec hBsub)
  have hverts : ∀ k : ℕ, ((R.facePerm ^ k) d₀).fst ∈ S := fun k ↦ by
    have hmod : ((R.facePerm ^ (k % R.faceLen d₀)) d₀).fst = ((R.facePerm ^ k) d₀).fst := by
      rw [R.pow_facePerm_mod_faceLen hfin k]
    rw [← hmod]
    have hlt : k % R.faceLen d₀ < (R.faceWalk d₀).length := by
      rw [R.length_faceWalk]; exact Nat.mod_lt _ (R.faceLen_pos hfin)
    rw [← R.getElem_faceWalk d₀ hlt]
    exact List.getElem_mem hlt
  have hpow : ∀ k : ℕ, (RB.facePerm ^ k)
      ⟨(.inl ⟨d₀.fst, (closedNbhd_spec hBsub d₀.fst (hverts 0)).1⟩,
        .inl ⟨d₀.snd, (closedNbhd_spec hBsub d₀.fst (hverts 0)).2 d₀.snd d₀.adj⟩),
        (componentContract_adj_inl_inl _ _).mpr d₀.adj⟩ =
      ⟨(.inl ⟨((R.facePerm ^ k) d₀).fst, (closedNbhd_spec hBsub _ (hverts k)).1⟩,
        .inl ⟨((R.facePerm ^ k) d₀).snd,
          (closedNbhd_spec hBsub _ (hverts k)).2 _ ((R.facePerm ^ k) d₀).adj⟩),
        (componentContract_adj_inl_inl _ _).mpr ((R.facePerm ^ k) d₀).adj⟩ := fun k ↦
    IsLocalPlanarScheme.facePerm_pow_agree (closedNbhd_spec hBsub) hagree d₀ k (hverts 0)
      (fun j _ ↦ hverts j)
  let d₀B : (componentContract G B).Dart :=
    ⟨(.inl ⟨d₀.fst, (closedNbhd_spec hBsub d₀.fst (hverts 0)).1⟩,
      .inl ⟨d₀.snd, (closedNbhd_spec hBsub d₀.fst (hverts 0)).2 d₀.snd d₀.adj⟩),
      (componentContract_adj_inl_inl _ _).mpr d₀.adj⟩
  have hlen_eq : RB.faceLen d₀B = R.faceLen d₀ := by
    have hfinB := RB.hasFiniteFace_of_finite d₀B
    apply le_antisymm
    · have h1 : (RB.facePerm ^ R.faceLen d₀) d₀B = d₀B := by
        rw [hpow]; apply Dart.ext; apply Prod.ext
        · exact congrArg Sum.inl (Subtype.ext
            (congrArg (fun z : G.Dart ↦ z.fst) (R.pow_faceLen_facePerm hfin)))
        · exact congrArg Sum.inl (Subtype.ext
            (congrArg (fun z : G.Dart ↦ z.snd) (R.pow_faceLen_facePerm hfin)))
      by_contra hlt; push Not at hlt
      exact RB.pow_ne_self_of_lt_faceLen hfinB (R.faceLen_pos hfin) hlt h1
    · have h1 : (R.facePerm ^ RB.faceLen d₀B) d₀ = d₀ := by
        have hB1 := RB.pow_faceLen_facePerm hfinB
        rw [hpow] at hB1
        apply Dart.ext; apply Prod.ext
        · exact congrArg Subtype.val
            (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.fst) hB1))
        · exact congrArg Subtype.val
            (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.snd) hB1))
      by_contra hlt; push Not at hlt
      exact R.pow_ne_self_of_lt_faceLen hfin (RB.faceLen_pos hfinB) hlt h1
  obtain ⟨hndB, hlenB⟩ := hPRB.faceWalk_nodup_of_twoConnected hB3.two_of_three d₀B
  have hlen_ge : 3 ≤ (R.faceWalk d₀).length := by
    rw [R.length_faceWalk, ← hlen_eq, ← RB.length_faceWalk]; exact hlenB
  refine ⟨?_, hlen_ge⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi' : i.1 < (RB.faceWalk d₀B).length := by
    rw [RB.length_faceWalk, hlen_eq, ← R.length_faceWalk]; exact i.2
  have hj' : j.1 < (RB.faceWalk d₀B).length := by
    rw [RB.length_faceWalk, hlen_eq, ← R.length_faceWalk]; exact j.2
  have hget_i : (RB.faceWalk d₀B)[i.1]'hi' =
      .inl ⟨(R.faceWalk d₀)[i.1]'i.2, (closedNbhd_spec hBsub _ (List.getElem_mem i.2)).1⟩ := by
    rw [RB.getElem_faceWalk d₀B hi', hpow i.1]
    exact congrArg Sum.inl (Subtype.ext (R.getElem_faceWalk d₀ i.2).symm)
  have hget_j : (RB.faceWalk d₀B)[j.1]'hj' =
      .inl ⟨(R.faceWalk d₀)[j.1]'j.2, (closedNbhd_spec hBsub _ (List.getElem_mem j.2)).1⟩ := by
    rw [RB.getElem_faceWalk d₀B hj', hpow j.1]
    exact congrArg Sum.inl (Subtype.ext (R.getElem_faceWalk d₀ j.2).symm)
  have heqB : (RB.faceWalk d₀B)[i.1]'hi' = (RB.faceWalk d₀B)[j.1]'hj' := by
    rw [hget_i, hget_j]; exact congrArg Sum.inl (Subtype.ext hij)
  exact Fin.ext (hndB.getElem_inj_iff.mp heqB)

/-- **Infinite Face Simplicity**: in a 3-connected, locally finite graph with a locally planar
rotation scheme `R`, any infinite face (`¬ R.HasFiniteFace d₀`) visits pairwise distinct vertices
along `k ↦ ((R.facePerm ^ k) d₀).fst` for `k : ℤ`. -/
theorem IsLocalPlanarScheme.facePerm_zpow_fst_injective {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {d₀ : G.Dart} (hinf : ¬ R.HasFiniteFace d₀) :
    Function.Injective (fun k : ℤ ↦ ((R.facePerm ^ k) d₀).fst) := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let d₁ := (R.facePerm ^ i) d₀
  let m : ℕ := (j - i).toNat
  have hm_pos : 0 < m := by omega
  have hdm_eq : ((R.facePerm ^ m) d₁).fst = d₁.fst := by
    have h1 : (R.facePerm ^ m) d₁ = (R.facePerm ^ j) d₀ := by
      dsimp only [d₁]
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; omega
    rw [h1]; exact hij.symm
  have hinf₁ : ¬ R.HasFiniteFace d₁ := fun h ↦
    hinf ((R.hasFiniteFace_sameCycle ⟨i, rfl⟩).mpr h)
  let S : Set V := (Finset.range (m + 1)).image (fun k ↦ ((R.facePerm ^ k) d₁).fst)
  have hSfin : S.Finite := Finset.finite_toSet _
  obtain ⟨B, hBsub, hBfin, hB4, hB2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G hSfin)
  have hBne : B.Nonempty := ⟨d₁.fst, hBsub (Or.inl (by
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨0, by omega, rfl⟩))⟩
  have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin hBne
  have hB3 := isVertexConnected_three_componentContract h3 hB4 hB2
  obtain ⟨RB, hPRB, hagree⟩ := hL S B hSfin hBfin hB4 hB2 (closedNbhd_spec hBsub)
  have hverts : ∀ k : ℕ, k ≤ m → ((R.facePerm ^ k) d₁).fst ∈ S := fun k hk ↦ by
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨k, by omega, rfl⟩
  let d₁B : (componentContract G B).Dart :=
    ⟨(.inl ⟨d₁.fst, (closedNbhd_spec hBsub d₁.fst (hverts 0 (Nat.zero_le m))).1⟩,
      .inl ⟨d₁.snd, (closedNbhd_spec hBsub d₁.fst (hverts 0 (Nat.zero_le m))).2 d₁.snd d₁.adj⟩),
      (componentContract_adj_inl_inl _ _).mpr d₁.adj⟩
  have hpow : ∀ (k : ℕ) (hk : k ≤ m), (RB.facePerm ^ k) d₁B =
      ⟨(.inl ⟨((R.facePerm ^ k) d₁).fst, (closedNbhd_spec hBsub _ (hverts k hk)).1⟩,
        .inl ⟨((R.facePerm ^ k) d₁).snd,
          (closedNbhd_spec hBsub _ (hverts k hk)).2 _ ((R.facePerm ^ k) d₁).adj⟩),
        (componentContract_adj_inl_inl _ _).mpr ((R.facePerm ^ k) d₁).adj⟩ := fun k hk ↦
    IsLocalPlanarScheme.facePerm_pow_agree (closedNbhd_spec hBsub) hagree d₁ k
      (hverts 0 (Nat.zero_le m)) (fun r hr ↦ hverts r (le_trans hr hk))
  -- Since `d₁, ..., (R.facePerm ^ m) d₁` are distinct darts (`hinf₁`), `m < RB.faceLen d₁B`.
  have hm_lt : m < RB.faceLen d₁B := by
    by_contra hge; push Not at hge
    have hfinB := RB.hasFiniteFace_of_finite d₁B
    have hposB := RB.faceLen_pos hfinB
    have h1 := RB.pow_faceLen_facePerm hfinB
    rw [hpow (RB.faceLen d₁B) hge] at h1
    have hd_eq : (R.facePerm ^ RB.faceLen d₁B) d₁ = d₁ := by
      apply Dart.ext; apply Prod.ext
      · exact congrArg Subtype.val
          (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.fst) h1))
      · exact congrArg Subtype.val
          (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.snd) h1))
    exact hinf₁ ⟨RB.faceLen d₁B, hposB, hd_eq⟩
  obtain ⟨hndB, _⟩ := hPRB.faceWalk_nodup_of_twoConnected hB3.two_of_three d₁B
  have h0lt : 0 < (RB.faceWalk d₁B).length := by rw [RB.length_faceWalk]; omega
  have hmlt : m < (RB.faceWalk d₁B).length := by rw [RB.length_faceWalk]; exact hm_lt
  have hget0 : (RB.faceWalk d₁B)[0]'h0lt =
      .inl ⟨d₁.fst, (closedNbhd_spec hBsub _ (hverts 0 (Nat.zero_le m))).1⟩ := by
    rw [RB.getElem_faceWalk d₁B h0lt]; rfl
  have hgetm : (RB.faceWalk d₁B)[m]'hmlt =
      .inl ⟨d₁.fst, (closedNbhd_spec hBsub _ (hverts 0 (Nat.zero_le m))).1⟩ := by
    rw [RB.getElem_faceWalk d₁B hmlt, hpow m le_rfl]
    exact congrArg Sum.inl (Subtype.ext hdm_eq)
  have h0m : (0 : ℕ) = m := hndB.getElem_inj_iff.mp (hget0.trans hgetm.symm)
  omega

end OrientationPreserving

end SimpleGraph
