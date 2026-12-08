module

public import PaperLib.Combinatorics.AbstractCubeComplex.Links
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Abstract Cube Complex Structure on `D_Γ`

For a simple graph `Γ : SimpleGraph V`, this module packages the Davis complex `D_Γ` as an
`AbstractCubeComplex` (`SimpleGraph.davisCubeComplex`), identifies its vertex links with
`Γ.cliqueComplex`, equates its cubical `2`-balls with `Γ.davisTwoNeighborhood`, and proves
`IsLocallyFiveLarge`, `IsFiveLarge`, `NoIsolatedCorners`, and `NoDisconnectingCubes` for `D_Γ`.
The quotient complex `D_Γ / Λ` and cohomological dimension bridges live in `DavisQuotientComplex`.

## Main declarations

- **Cube complex packaging**: `SimpleGraph.davisCubeComplex`,
  `SimpleGraph.davisCubeComplex_def`, `SimpleGraph.mem_davisCubeComplex_iff`,
  `SimpleGraph.oneSkeleton_davisCubeComplex`, `SimpleGraph.cubicalAdj_davisCubeComplex_iff`,
  `SimpleGraph.connected_cubicalAdjGraph_davisCubeComplex`.
- **Vertex links and local `5`-largeness**:
  `SimpleGraph.davisCubeComplexVertexLinkEquiv`,
  `SimpleGraph.davisCubeComplex_isLocallyFiveLarge_iff`,
  `SimpleGraph.davisCubeComplex_isLocallyFiveLarge`.
- **Cubical `2`-balls and `5`-largeness**:
  `SimpleGraph.mem_cubicalBall_two_davisCubeComplex_iff`,
  `SimpleGraph.davisCubeComplexCubicalBallTwoOrderIso`,
  `SimpleGraph.contractibleSpace_realization_davisCubeComplex_cubicalBall_two`,
  `SimpleGraph.davisCubeComplex_isFiveLarge`.
- **Separation & length helpers**: `SimpleGraph.davisCubeComplex_noIsolatedCorners`,
  `SimpleGraph.davisCubeComplex_noDisconnectingCubes`, `SimpleGraph.image_mul_mem_davisCubes`,
  `SimpleGraph.length_inv_mul_le_card_of_mem_davisCube`,
  `SimpleGraph.length_inv_mul_le_two_card_of_cubicalDist_le_two`.
- **Witness**: `SimpleGraph.witness_davisCubeComplex_cycleGraph_four_not_isLocallyFiveLarge`.
-/

public section

noncomputable section

open TauCeti AbstractCubeComplex AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex

namespace SimpleGraph

/-! ### 1. Generic Simplicial-Equivalence, Order-Complex, and Walk Helpers -/

section Helpers

/-- Canonical simplicial equivalence on order complexes induced by an order isomorphism. -/
def orderComplexSimplicialEquiv {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex where
  toEquiv := e.toEquiv
  map_mem_iff' σ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_orderComplex_iff,
      AbstractSimplicialComplex.mem_orderComplex_iff, Finset.map_nonempty, Finset.coe_map]
    refine and_congr_right fun _ ↦ ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
    · exact (h (Set.mem_image_of_mem e.toEquiv ha) (Set.mem_image_of_mem e.toEquiv hb)
        (e.injective.ne hab)).imp e.map_rel_iff.mp e.map_rel_iff.mp
    · rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
      exact (h ha' hb' (fun heq ↦ hab (congrArg e heq))).imp e.map_rel_iff.mpr e.map_rel_iff.mpr

/-- Homeomorphism between geometric realizations induced by a simplicial equivalence. -/
def realizationHomeomorphOfSimplicialEquiv {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    K.Realization ≃ₜ L.Realization := by
  classical
  exact e.toSimplicialMap.realizationHomeomorph e.symm.toSimplicialMap
    (by apply DFunLike.ext; intro x; simp) (by apply DFunLike.ext; intro x; simp)

private lemma isFlag_of_simplicialEquiv {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hL : L.IsFlag) : K.IsFlag := by
  classical
  rw [AbstractSimplicialComplex.isFlag_iff] at hL ⊢
  intro σ hσne h2
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, ← e.map_mem_iff σ]
  refine hL (Finset.map_nonempty.mpr hσne) fun τ hτσ hτcard ↦ ?_
  let τ' := τ.map e.symm.toEquiv.toEmbedding
  have hτ'_mem : τ' ∈ K := h2 (fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (hτσ hy)
    simpa [← hzy] using hz) (by simpa [τ'] using hτcard)
  have hτeq : τ'.map e.toEquiv.toEmbedding = τ := by
    ext y; simp only [τ', Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, ⟨a, ha, hax⟩, hxy⟩ ↦ by
        subst hax
        change e (e.symm a) = y at hxy; rw [e.apply_symm_apply] at hxy; exact hxy ▸ ha,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, ← hτeq]
  exact (e.map_mem_iff τ').mpr hτ'_mem

private lemma hasChordalFourCycles_of_simplicialEquiv {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hL : L.oneSkeleton.HasChordalFourCycles) : K.oneSkeleton.HasChordalFourCycles := by
  classical
  intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  have hadj : ∀ u v : α, L.oneSkeleton.Adj (e u) (e v) ↔ K.oneSkeleton.Adj u v :=
    fun u v ↦ by
      rw [AbstractSimplicialComplex.oneSkeleton_adj, AbstractSimplicialComplex.oneSkeleton_adj,
        ← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        ← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        ← e.image_mem_iff {u, v}, Finset.image_insert, Finset.image_singleton,
        (EquivLike.injective e).ne_iff]
  have hinj := EquivLike.injective e
  exact (hL (hinj.ne h01) (hinj.ne h02) (hinj.ne h03) (hinj.ne h12) (hinj.ne h13) (hinj.ne h23)
    ((hadj _ _).mpr a01) ((hadj _ _).mpr a12) ((hadj _ _).mpr a23) ((hadj _ _).mpr a30)).imp
    (hadj _ _).mp (hadj _ _).mp

/-- Transport of `IsFlagNoSquare` along a simplicial equivalence. -/
theorem isFlagNoSquare_iff_of_simplicialEquiv {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    K.IsFlagNoSquare ↔ L.IsFlagNoSquare := by
  rw [isFlagNoSquare_iff, isFlagNoSquare_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨isFlag_of_simplicialEquiv e.symm h1, hasChordalFourCycles_of_simplicialEquiv e.symm h2⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨isFlag_of_simplicialEquiv e h1, hasChordalFourCycles_of_simplicialEquiv e h2⟩⟩

/-- Lift a walk in `G` whose support stays inside `U` to a walk in `G.induce U`. -/
theorem exists_walk_induce_of_support {α : Type*} {G : SimpleGraph α} {U : Set α}
    {a b : α} (γ : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U)
    (hsupp : ∀ z ∈ γ.support, z ∈ U) :
    Nonempty ((G.induce U).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
  induction γ with
  | nil => exact ⟨.nil⟩
  | @cons u v w huv p ih =>
    have hv : v ∈ U := hsupp v (by simp)
    obtain ⟨q⟩ := ih hv hb (fun z hz ↦ hsupp z (by simp [hz]))
    exact ⟨SimpleGraph.Walk.cons (show (G.induce U).Adj ⟨u, ha⟩ ⟨v, hv⟩ from huv) q⟩

end Helpers

/-! ### 2. `AbstractCubeComplex` Packaging of `D_Γ` -/

section DavisCubeComplex

variable {V : Type*} (Γ : SimpleGraph V)

private def davisCubeBoolChart {σ : Finset Γ.RightAngledCoxeterGroup}
    (w : Γ.RightAngledCoxeterGroup) {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup)) :
    σ ≃ (S → Bool) :=
  Equiv.ofBijective
    (fun x s ↦ decide (Multiplicative.toAdd (Γ.racgAbelianization (w⁻¹ * x.1)) s.1 = 1))
    ⟨by
      classical
      have hσ_cube := Γ.davisCube_eq_coset hS hσeq
      intro x y hxy
      have hx_mem : x.1 ∈ Γ.davisCube w S hS := by rw [← hσ_cube]; exact x.2
      have hy_mem : y.1 ∈ Γ.davisCube w S hS := by rw [← hσ_cube]; exact y.2
      have hx_par := (Γ.mem_davisCube_iff hS).mp hx_mem
      have hy_par := (Γ.mem_davisCube_iff hS).mp hy_mem
      obtain ⟨Tx, hxS, hTx, hxeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hx_par
      obtain ⟨Ty, hyS, hTy, hyeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hy_par
      have hxy' : Γ.racgAbelianization (w⁻¹ * x.1) = Γ.racgAbelianization (w⁻¹ * y.1) := by
        apply Multiplicative.toAdd.injective; ext v
        by_cases hv : v ∈ S
        · have hdec := congr_fun hxy ⟨v, hv⟩; simp only [decide_eq_decide] at hdec
          exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ hdec
        · rw [hxeq, hyeq, Γ.racgAbelianization_racgProd hTx, Γ.racgAbelianization_racgProd hTy]
          have h1 : v ∉ Tx := fun h ↦ hv (hxS h)
          have h2 : v ∉ Ty := fun h ↦ hv (hyS h)
          simp [h1, h2]
      exact Subtype.ext (mul_left_cancel (a := w⁻¹)
        (Γ.injOn_racgAbelianization_parabolic hS hx_par hy_par hxy')),
    by
      classical
      have hσ_cube := Γ.davisCube_eq_coset hS hσeq
      intro f
      let T : Finset V := S.filter fun v ↦ ∃ hv : v ∈ S, f ⟨v, hv⟩ = true
      have hTS : (T : Set V) ⊆ S := fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
      have hT : Γ.IsClique (T : Set V) := Γ.isClique_subset hS (by simpa using hTS)
      have hmem : w * Γ.racgProd T hT ∈ σ := by
        rw [hσ_cube, Γ.mem_davisCube_iff hS, inv_mul_cancel_left]
        exact Γ.racgProd_mem_parabolic hT hTS
      refine ⟨⟨w * Γ.racgProd T hT, hmem⟩, funext fun ⟨v, hv⟩ ↦ ?_⟩
      change decide (Multiplicative.toAdd
        (Γ.racgAbelianization (w⁻¹ * (w * Γ.racgProd T hT))) v = 1) = _
      rw [inv_mul_cancel_left, Γ.racgAbelianization_racgProd hT]
      by_cases hvT : v ∈ T
      · simp [hvT, (Finset.mem_filter.mp hvT).2.2]
      · have hf : f ⟨v, hv⟩ = false := by
          cases hfv : f ⟨v, hv⟩ <;>
            [rfl; exact absurd (Finset.mem_filter.mpr ⟨hv, hv, hfv⟩) hvT]
        simp [hvT, hf]⟩

private lemma davisCubeBoolChart_apply {σ : Finset Γ.RightAngledCoxeterGroup}
    (w : Γ.RightAngledCoxeterGroup) {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup))
    (x : σ) (s : S) :
    Γ.davisCubeBoolChart w hS hσeq x s =
      decide (Multiplicative.toAdd (Γ.racgAbelianization (w⁻¹ * x.1)) s.1 = 1) :=
  rfl

private lemma mem_davisCube_subset_coord_iff
    {σ : Finset Γ.RightAngledCoxeterGroup} (w : Γ.RightAngledCoxeterGroup)
    {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup))
    {u x : Γ.RightAngledCoxeterGroup} (hu : u ∈ σ) (hx : x ∈ σ)
    {T : Finset V} (hT : Γ.IsClique (T : Set V)) :
    x ∈ Γ.davisCube u T hT ↔ ∀ s : S, s.1 ∉ T →
      Γ.davisCubeBoolChart w hS hσeq ⟨x, hx⟩ s =
        Γ.davisCubeBoolChart w hS hσeq ⟨u, hu⟩ s := by
  classical
  have hσ_cube := Γ.davisCube_eq_coset hS hσeq
  have hux_par : u⁻¹ * x ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
    rw [show u⁻¹ * x = (w⁻¹ * u)⁻¹ * (w⁻¹ * x) by group]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ ((Γ.mem_davisCube_iff hS).mp (hσ_cube ▸ hu)))
      ((Γ.mem_davisCube_iff hS).mp (hσ_cube ▸ hx))
  obtain ⟨U, hUS, hU, hUeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hux_par
  have hux_diff : ∀ s : V, Multiplicative.toAdd (Γ.racgAbelianization (w⁻¹ * x)) s =
      Multiplicative.toAdd (Γ.racgAbelianization (w⁻¹ * u)) s +
        Multiplicative.toAdd (Γ.racgAbelianization (u⁻¹ * x)) s := fun s ↦ by
    rw [show w⁻¹ * x = (w⁻¹ * u) * (u⁻¹ * x) by group, map_mul, toAdd_mul, Pi.add_apply]
  refine ⟨fun hxT s hsT ↦ ?_, fun hall ↦ ?_⟩
  · have hsU : s.1 ∉ U := fun hsU ↦ by
      obtain ⟨U', hU'T, hU', hU'eq⟩ :=
        exists_finset_prod_of_mem_parabolic Γ hT ((Γ.mem_davisCube_iff hT).mp hxT)
      have := Γ.racgProd_inj hU hU' (hUeq.symm.trans hU'eq)
      subst this; exact hsT (hU'T hsU)
    have h0 : Multiplicative.toAdd (Γ.racgAbelianization (u⁻¹ * x)) s.1 = 0 := by
      rw [hUeq, Γ.racgAbelianization_racgProd hU]; simp [hsU]
    simp only [davisCubeBoolChart_apply, hux_diff s.1, h0, add_zero]
  · rw [Γ.mem_davisCube_iff hT, hUeq]
    refine Γ.racgProd_mem_parabolic hU (fun v hv ↦ ?_)
    by_contra hvT
    have hdec := hall ⟨v, (by simpa using hUS : U ⊆ S) hv⟩ (by simpa using hvT)
    simp only [davisCubeBoolChart_apply] at hdec
    have hadd := hux_diff v
    rw [show Multiplicative.toAdd (Γ.racgAbelianization (u⁻¹ * x)) v = 1 by
      rw [hUeq, Γ.racgAbelianization_racgProd hU]; simp [Finset.mem_coe.mp hv]] at hadd
    exact (by decide : ∀ a b : ZMod 2,
      a = b + 1 → decide (a = 1) ≠ decide (b = 1)) _ _ hadd hdec

private def davisCubeFinEquiv {σ : Finset Γ.RightAngledCoxeterGroup}
    (w : Γ.RightAngledCoxeterGroup) {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup)) :
    σ ≃ (Fin S.card → Bool) := by
  classical
  exact (Γ.davisCubeBoolChart w hS hσeq).trans (Equiv.arrowCongr
    ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))) (Equiv.refl Bool))

private lemma davisCube_subcube_iff {σ : Finset Γ.RightAngledCoxeterGroup}
    (w : Γ.RightAngledCoxeterGroup) {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup)) :
    ∀ τ : Finset Γ.RightAngledCoxeterGroup, τ ⊆ σ →
      (τ ∈ Γ.davisCubes ↔ ∃ f : Fin S.card → Option Bool,
        (τ : Set Γ.RightAngledCoxeterGroup) =
          { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i,
            (Γ.davisCubeFinEquiv w hS hσeq ⟨x, hx⟩) i = b }) := by
  classical
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let e := Γ.davisCubeFinEquiv w hS hσeq
  have he_iff : ∀ {u x : Γ.RightAngledCoxeterGroup} (hu : u ∈ σ) (hx : x ∈ σ) (s : S),
      e ⟨x, hx⟩ (eS s) = e ⟨u, hu⟩ (eS s) ↔
        Γ.davisCubeBoolChart w hS hσeq ⟨x, hx⟩ s =
          Γ.davisCubeBoolChart w hS hσeq ⟨u, hu⟩ s := fun _ _ _ ↦ by
    simp [e, davisCubeFinEquiv, eS]
  have hσ_cube := Γ.davisCube_eq_coset hS hσeq
  intro τ hτσ; constructor
  · intro hτ
    obtain ⟨u, hu⟩ := Γ.nonempty_of_mem_davisCubes hτ
    obtain ⟨T, hT, _, rfl⟩ :=
      Γ.exists_subset_davisCube_of_subset hτ hS hu (hσ_cube ▸ hτσ)
    refine ⟨fun i ↦ if (eS.symm i).1 ∈ T then none else some (e ⟨u, hτσ hu⟩ i),
      Set.ext fun x ↦
        ⟨fun hx ↦ ⟨hτσ hx, fun i b hb ↦ ?_⟩, fun ⟨hxσ, hfx⟩ ↦ ?_⟩⟩
    · by_cases hmem : (eS.symm i).1 ∈ T
      · simp [hmem] at hb
      · simp only [hmem, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
        simpa [← hb, e, davisCubeFinEquiv, eS] using
          (Γ.mem_davisCube_subset_coord_iff w hS hσeq (hτσ hu) (hτσ hx) hT).mp hx
            (eS.symm i) hmem
    · exact (Γ.mem_davisCube_subset_coord_iff w hS hσeq (hτσ hu) hxσ hT).mpr fun s hsT ↦
        (he_iff (hτσ hu) hxσ s).mp (hfx (eS s) (e ⟨u, hτσ hu⟩ (eS s)) (by simp [hsT]))
  · rintro ⟨f, hf⟩
    let u := (e.symm (fun i ↦ (f i).getD false)).1
    have huσ : u ∈ σ := (e.symm _).2
    have hu_mem : ∀ i, ∀ b ∈ f i, e ⟨u, huσ⟩ i = b := fun i b hb ↦ by
      have : (⟨u, huσ⟩ : σ) = e.symm (fun i ↦ (f i).getD false) := Subtype.ext rfl
      rw [this, e.apply_symm_apply, hb]; rfl
    let T := S.filter fun s ↦ ∃ hs : s ∈ S, f (eS ⟨s, hs⟩) = none
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hT : Γ.IsClique (T : Set V) := Γ.isClique_subset hS hTS
    have hτeq : τ = Γ.davisCube u T hT := by
      ext x; rw [← Finset.mem_coe, hf, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hxσ, hfx⟩ ↦
          (Γ.mem_davisCube_subset_coord_iff w hS hσeq huσ hxσ hT).mpr
            fun s hsT ↦ (he_iff huσ hxσ s).mp ?_, fun hx ↦ ?_⟩
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun hn ↦
          hsT (Finset.mem_filter.mpr ⟨s.2, s.2, hn⟩)
        rw [hfx (eS s) b hb, hu_mem (eS s) b hb]
      · have hxσ : x ∈ σ := by
          rw [hσ_cube, (Γ.davisCube_eq_of_mem hS (hσ_cube ▸ huσ)).symm]
          exact (Γ.davisCube_subset_davisCube_iff hT hS).mpr hTS hx
        refine ⟨hxσ, fun i b hb ↦ ?_⟩
        have hsT : (eS.symm i).1 ∉ T := fun hm ↦ by
          have : f i = none := by simpa using (Finset.mem_filter.mp hm).2.2
          simp [this] at hb
        have heq := (he_iff huσ hxσ (eS.symm i)).mpr
          ((Γ.mem_davisCube_subset_coord_iff w hS hσeq huσ hxσ hT).mp hx (eS.symm i) hsT)
        rw [Equiv.apply_symm_apply] at heq; rw [heq, hu_mem i b hb]
    exact hτeq ▸ Γ.davisCube_mem_davisCubes u T hT

/-- The Davis complex `D_Γ` packaged as an `AbstractCubeComplex` on `W(Γ)`. -/
@[expose] def davisCubeComplex : AbstractCubeComplex Γ.RightAngledCoxeterGroup where
  cubes := Γ.davisCubes
  nonempty_of_mem _ hσ := Γ.nonempty_of_mem_davisCubes hσ
  singleton_mem w := Γ.singleton_mem_davisCubes w
  inter_mem := @fun _ _ _ hσ hτ hne ↦ Γ.inter_mem_davisCubes hσ hτ hne
  hypercube_faces := by
    intro σ hσ; rcases hσ with ⟨w, S, hS, hσeq⟩
    exact ⟨S.card, Γ.davisCubeFinEquiv w hS hσeq, Γ.davisCube_subcube_iff w hS hσeq⟩

/-- Definitional unfolding of `Γ.davisCubeComplex`. -/
theorem davisCubeComplex_def : Γ.davisCubeComplex.cubes = Γ.davisCubes := rfl

/-- Membership in `Γ.davisCubeComplex` coincides with membership in `Γ.davisCubes`. -/
@[simp, grind =]
theorem mem_davisCubeComplex_iff {σ : Finset Γ.RightAngledCoxeterGroup} :
    σ ∈ Γ.davisCubeComplex ↔ σ ∈ Γ.davisCubes :=
  Iff.rfl

/-- The `1`-skeleton of `Γ.davisCubeComplex` equals `Γ.davisOneSkeleton`. -/
@[simp]
theorem oneSkeleton_davisCubeComplex : Γ.davisCubeComplex.oneSkeleton = Γ.davisOneSkeleton := by
  classical
  ext u v
  rw [AbstractCubeComplex.oneSkeleton_adj, mem_davisCubeComplex_iff,
    Γ.davisOneSkeleton_adj_iff_mem_davisCubes, and_comm]

/-- Cubical adjacency in `Γ.davisCubeComplex` holds iff `u` and `v` lie in a common Davis cube. -/
theorem cubicalAdj_davisCubeComplex_iff {u v : Γ.RightAngledCoxeterGroup} :
    Γ.davisCubeComplex.cubicalAdj u v ↔ ∃ σ ∈ Γ.davisCubes, u ∈ σ ∧ v ∈ σ :=
  Iff.rfl

/-- The cubical adjacency graph of `Γ.davisCubeComplex` is connected. -/
theorem connected_cubicalAdjGraph_davisCubeComplex :
    Γ.davisCubeComplex.cubicalAdjGraph.Connected := by
  classical
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨γ⟩ := Γ.connected_davisOneSkeleton u v
  exact ⟨γ.map
    { toFun := id
      map_rel' := fun {a b} hab ↦ by
        rw [← Γ.oneSkeleton_davisCubeComplex, AbstractCubeComplex.oneSkeleton_adj] at hab
        exact AbstractCubeComplex.cubicalAdjGraph_adj.mpr
          ⟨hab.1, ⟨{a, b}, hab.2, by simp, by simp⟩⟩ }⟩

end DavisCubeComplex

/-! ### 3. Vertex Links and Local `5`-Largeness -/

section VertexLinks

variable {V : Type*} (Γ : SimpleGraph V)

/-- Two vertices `w` and `w * s_v` are adjacent in `Γ.davisCubeComplex.oneSkeleton`. -/
theorem davisCube_adj_racgSimple {w : Γ.RightAngledCoxeterGroup} (s : V) :
    Γ.davisCubeComplex.oneSkeleton.Adj w (w * Γ.racgSimple s) := by
  rw [oneSkeleton_davisCubeComplex, Γ.davisOneSkeleton_adj_def]
  exact ⟨s, rfl⟩

/-- Canonical simplicial equivalence between the vertex link of `w` in `Γ.davisCubeComplex` and
the clique complex `Γ.cliqueComplex`. -/
def davisCubeComplexVertexLinkEquiv (w : Γ.RightAngledCoxeterGroup) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      (Γ.davisCubeComplex.vertexLink w).toPreAbstractSimplicialComplex
      Γ.cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  let eqv : V ≃ { u : Γ.RightAngledCoxeterGroup // Γ.davisCubeComplex.oneSkeleton.Adj w u } :=
    Equiv.ofBijective (fun s ↦ ⟨w * Γ.racgSimple s, Γ.davisCube_adj_racgSimple s⟩)
      ⟨fun s₁ s₂ h ↦ Γ.rightAngledCoxeterSystem.simple_injective
          (by simpa [Γ.racgSimple_def] using mul_left_cancel (congrArg Subtype.val h)),
       fun ⟨u, hu⟩ ↦ by
         rw [oneSkeleton_davisCubeComplex, Γ.davisOneSkeleton_adj_def] at hu
         obtain ⟨s, rfl⟩ := hu; exact ⟨s, rfl⟩⟩
  refine ({ toEquiv := eqv, map_mem_iff' := fun S ↦ ?_ } :
    PreAbstractSimplicialComplex.SimplicialEquiv
      Γ.cliqueComplex.toPreAbstractSimplicialComplex
      (Γ.davisCubeComplex.vertexLink w).toPreAbstractSimplicialComplex).symm
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Finset.map_eq_image, mem_vertexLink_iff, SimpleGraph.mem_cliqueComplex_iff,
    Finset.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨σ, hσ, hsub⟩
    obtain ⟨T, hT, rfl⟩ :=
      Γ.exists_davisCube_eq ((mem_davisCubeComplex_iff Γ).mp hσ) (hsub (Finset.mem_insert_self w _))
    refine Γ.isClique_subset hT fun s hs ↦ ?_
    have hmem : w * Γ.racgSimple s ∈ Γ.davisCube w T hT :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hs)))
    rw [Γ.mem_davisCube_iff hT, inv_mul_cancel_left] at hmem
    obtain ⟨U, hUT, hU, hUeq⟩ := exists_finset_prod_of_mem_parabolic Γ hT hmem
    rw [← Γ.racgProd_singleton s] at hUeq
    exact hUT (by simp [← Γ.racgProd_inj (by simp) hU hUeq])
  · refine ⟨Γ.davisCube w S hS,
      (mem_davisCubeComplex_iff Γ).mpr (Γ.davisCube_mem_davisCubes w S hS),
      Finset.insert_subset_iff.mpr ⟨Γ.self_mem_davisCube w S hS, fun u hu ↦ ?_⟩⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu'
    change w * Γ.racgSimple s ∈ Γ.davisCube w S hS
    rw [Γ.mem_davisCube_iff hS, inv_mul_cancel_left, Γ.racgSimple_def]
    exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs

/-- `Γ.davisCubeComplex` is locally `5`-large if and only if `Γ.cliqueComplex` is
flag-no-square. -/
theorem davisCubeComplex_isLocallyFiveLarge_iff :
    Γ.davisCubeComplex.IsLocallyFiveLarge ↔ Γ.cliqueComplex.IsFlagNoSquare := by
  rw [isLocallyFiveLarge_iff]
  exact ⟨fun h ↦
      (isFlagNoSquare_iff_of_simplicialEquiv (Γ.davisCubeComplexVertexLinkEquiv 1)).mp (h 1),
    fun h w ↦
      (isFlagNoSquare_iff_of_simplicialEquiv (Γ.davisCubeComplexVertexLinkEquiv w)).mpr h⟩

/-- If `Γ.cliqueComplex` is flag-no-square, then `Γ.davisCubeComplex` is locally `5`-large. -/
theorem davisCubeComplex_isLocallyFiveLarge (h : Γ.cliqueComplex.IsFlagNoSquare) :
    Γ.davisCubeComplex.IsLocallyFiveLarge :=
  Γ.davisCubeComplex_isLocallyFiveLarge_iff.mpr h

end VertexLinks

/-! ### 4. Cubical `2`-Balls and Global `5`-Largeness of `D_Γ` -/

section CubicalTwoBallsAndFiveLarge

variable {V : Type*} (Γ : SimpleGraph V)

private lemma racgAbelianization_wordProd_notMem (l : List V) {v : V} (hv : v ∉ l) :
    Multiplicative.toAdd
      (Γ.racgAbelianization (Γ.rightAngledCoxeterSystem.wordProd l)) v = 0 := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    have hne : v ≠ a := fun h ↦ hv (h ▸ List.mem_cons_self)
    rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, map_mul, toAdd_mul, Pi.add_apply,
      Γ.racgAbelianization_racgSimple, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ih (fun h ↦ hv (List.mem_cons_of_mem a h)), zero_add]

private lemma racgAbelianization_wordProd_eraseIdx [DecidableEq V] (l : List V)
    (i : Fin l.length) (v : V) :
    Multiplicative.toAdd (Γ.racgAbelianization (Γ.rightAngledCoxeterSystem.wordProd l)) v =
      Multiplicative.toAdd
        (Γ.racgAbelianization (Γ.rightAngledCoxeterSystem.wordProd (l.eraseIdx i))) v +
        if v = l[i.1] then (1 : ZMod 2) else 0 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, map_mul, toAdd_mul,
        Pi.add_apply, Γ.racgAbelianization_racgSimple]
      exact add_comm _ _
    | succ j =>
      change _ = Multiplicative.toAdd
        (Γ.racgAbelianization (Γ.rightAngledCoxeterSystem.wordProd (a :: t.eraseIdx j))) v +
        if v = t[j.1] then (1 : ZMod 2) else 0
      rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, map_mul, toAdd_mul, Pi.add_apply,
        Γ.racgAbelianization_racgSimple, ih j, CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def,
        map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgSimple]
      exact (add_assoc _ _ _).symm

private lemma racgProd_mul_subset_sdiff [DecidableEq V] {A C : Finset V}
    (hA : Γ.IsClique (A : Set V)) (hCA : C ⊆ A) :
    Γ.racgProd A hA * Γ.racgProd C (Γ.isClique_subset hA hCA) =
      Γ.racgProd (A \ C) (Γ.isClique_subset hA Finset.sdiff_subset) := by
  have hU : Γ.IsClique ((A ∪ C : Finset V) : Set V) := by rwa [Finset.union_eq_left.mpr hCA]
  have hsymm : symmDiff A C = A \ C := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim id fun ⟨hxC, hxA⟩ ↦ absurd (hCA hxC) hxA, Or.inl⟩
  rw [Γ.racgProd_mul_racgProd hA (Γ.isClique_subset hA hCA) hU]
  exact Γ.racgProd_congr hsymm _ _

private lemma racgProd_mul_singleton_of_mem [DecidableEq V] {A : Finset V}
    (hA : Γ.IsClique (A : Set V)) {t : V} (ht : t ∈ A) :
    Γ.racgProd A hA * Γ.racgSimple t =
      Γ.racgProd (A.erase t) (Γ.isClique_subset hA (Finset.erase_subset t A)) := by
  rw [← Γ.racgProd_singleton t,
    Γ.racgProd_mul_subset_sdiff hA (Finset.singleton_subset_iff.mpr ht)]
  exact Γ.racgProd_congr (by ext x; simp [Finset.mem_erase, and_comm]) _ _

private lemma racgProd_singleton_mul_of_mem [DecidableEq V] {B : Finset V}
    (hB : Γ.IsClique (B : Set V)) {t : V} (ht : t ∈ B) :
    Γ.racgSimple t * Γ.racgProd B hB =
      Γ.racgProd (B.erase t) (Γ.isClique_subset hB (Finset.erase_subset t B)) := by
  have hU : Γ.IsClique (({t} ∪ B : Finset V) : Set V) := by
    rwa [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr ht)]
  have hsymm : symmDiff {t} B = B.erase t := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
    exact ⟨fun h ↦
        h.elim (fun ⟨hxt, hx⟩ ↦ absurd (hxt ▸ ht) hx) fun ⟨hx, hxt⟩ ↦ ⟨hxt, hx⟩,
      fun ⟨hxt, hx⟩ ↦ Or.inr ⟨hx, hxt⟩⟩
  rw [← Γ.racgProd_singleton t, Γ.racgProd_mul_racgProd (by simp) hB hU]
  exact Γ.racgProd_congr hsymm _ _

private lemma racgProd_mul_racgProd_cancel [DecidableEq V] {T₁ T₂ : Finset V}
    (hT₁ : Γ.IsClique (T₁ : Set V)) (hT₂ : Γ.IsClique (T₂ : Set V)) :
    Γ.racgProd T₁ hT₁ * Γ.racgProd T₂ hT₂ =
      Γ.racgProd (T₁ \ T₂) (Γ.isClique_subset hT₁ Finset.sdiff_subset) *
        Γ.racgProd (T₂ \ T₁) (Γ.isClique_subset hT₂ Finset.sdiff_subset) := by
  suffices h : ∀ (k : ℕ) (A B : Finset V) (hA : Γ.IsClique (A : Set V))
      (hB : Γ.IsClique (B : Set V)), (A ∩ B).card = k →
      Γ.racgProd A hA * Γ.racgProd B hB =
        Γ.racgProd (A \ B) (Γ.isClique_subset hA Finset.sdiff_subset) *
          Γ.racgProd (B \ A) (Γ.isClique_subset hB Finset.sdiff_subset) from
    h (T₁ ∩ T₂).card T₁ T₂ hT₁ hT₂ rfl
  intro k; induction k with
  | zero =>
    intro A B hA hB hk
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hk)
    exact congrArg₂ (· * ·)
      (Γ.racgProd_congr (Finset.sdiff_eq_self_of_disjoint hdisj).symm hA _)
      (Γ.racgProd_congr (Finset.sdiff_eq_self_of_disjoint hdisj.symm).symm hB _)
  | succ k ih =>
    intro A B hA hB hk
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
    obtain ⟨htA, htB⟩ := Finset.mem_inter.mp ht
    have hAer := Γ.isClique_subset hA (Finset.erase_subset t A)
    have hBer := Γ.isClique_subset hB (Finset.erase_subset t B)
    have hmul_eq : Γ.racgProd A hA * Γ.racgProd B hB =
        Γ.racgProd (A.erase t) hAer * Γ.racgProd (B.erase t) hBer := by
      rw [show Γ.racgProd A hA = Γ.racgProd (A.erase t) hAer * Γ.racgSimple t by
          rw [← Γ.racgProd_mul_singleton_of_mem hA htA, mul_assoc,
            Γ.racgSimple_mul_self, mul_one],
        show Γ.racgProd B hB = Γ.racgSimple t * Γ.racgProd (B.erase t) hBer by
          rw [← Γ.racgProd_singleton_mul_of_mem hB htB, ← mul_assoc,
            Γ.racgSimple_mul_self, one_mul],
        show Γ.racgProd (A.erase t) hAer * Γ.racgSimple t *
            (Γ.racgSimple t * Γ.racgProd (B.erase t) hBer) =
            Γ.racgProd (A.erase t) hAer * (Γ.racgSimple t * Γ.racgSimple t) *
              Γ.racgProd (B.erase t) hBer by group,
        Γ.racgSimple_mul_self, mul_one]
    have hcard_eq : ((A.erase t) ∩ (B.erase t)).card = k := by
      rw [show (A.erase t) ∩ (B.erase t) = (A ∩ B).erase t by ext x; simp; tauto,
        Finset.card_erase_of_mem ht, hk]; rfl
    rw [hmul_eq, ih (A.erase t) (B.erase t) hAer hBer hcard_eq]
    exact congrArg₂ (· * ·)
      (Γ.racgProd_congr (by ext x; by_cases hxt : x = t <;> simp [hxt, htA, htB]) _ _)
      (Γ.racgProd_congr (by ext x; by_cases hxt : x = t <;> simp [hxt, htA, htB]) _ _)

private lemma length_ge_card_of_abelianization
    {z : Γ.RightAngledCoxeterGroup} {U : Finset V}
    (hU : ∀ v ∈ U, Multiplicative.toAdd (Γ.racgAbelianization z) v = 1) :
    U.card ≤ Γ.rightAngledCoxeterSystem.length z := by
  classical
  obtain ⟨ω, hred, hω⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced z
  have hsub : U ⊆ ω.toFinset := fun v hvU ↦ by
    rw [List.mem_toFinset]; by_contra hvω
    have h1 := hU v hvU; rw [hω, Γ.racgAbelianization_wordProd_notMem ω hvω] at h1
    exact absurd h1 (by decide)
  calc U.card ≤ ω.toFinset.card := Finset.card_le_card hsub
    _ ≤ ω.length := List.toFinset_card_le ω
    _ = Γ.rightAngledCoxeterSystem.length z := by rw [hω, hred.eq]

private lemma toFinset_eq_of_isReduced_racgProd [DecidableEq V] {T : Finset V}
    (hT : Γ.IsClique (T : Set V)) {ω : List V} (hred : Γ.rightAngledCoxeterSystem.IsReduced ω)
    (hω : Γ.racgProd T hT = Γ.rightAngledCoxeterSystem.wordProd ω) : ω.toFinset = T := by
  have hsub : T ⊆ ω.toFinset := fun v hvT ↦ by
    rw [List.mem_toFinset]; by_contra hvω
    have h1 := congrArg (fun z ↦ Multiplicative.toAdd (Γ.racgAbelianization z) v) hω
    rw [Γ.racgAbelianization_racgProd hT, ite_eq_left_iff.mpr (fun h ↦ absurd hvT h),
      Γ.racgAbelianization_wordProd_notMem ω hvω] at h1
    exact absurd h1 (by decide)
  have hlen : ω.length = T.card := by
    have := Γ.length_racgProd hT; rw [hω, hred.eq] at this; exact this
  exact (Finset.eq_of_subset_of_card_le hsub ((List.toFinset_card_le ω).trans_eq hlen)).symm

private lemma length_racgProd_mul_racgProd_of_disjoint {A B : Finset V}
    (hA : Γ.IsClique (A : Set V)) (hB : Γ.IsClique (B : Set V)) (hdisj : Disjoint A B) :
    Γ.rightAngledCoxeterSystem.length (Γ.racgProd A hA * Γ.racgProd B hB) = A.card + B.card := by
  classical
  refine le_antisymm ((Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans
      (by rw [Γ.length_racgProd hA, Γ.length_racgProd hB])) ?_
  have hU : ∀ v ∈ A ∪ B,
      Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgProd A hA * Γ.racgProd B hB)) v = 1 := by
    intro v hv; rw [map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgProd hA,
      Γ.racgAbelianization_racgProd hB]
    rcases Finset.mem_union.mp hv with hvA | hvB
    · simp [hvA, Finset.disjoint_left.mp hdisj hvA]
    · simp [Finset.disjoint_right.mp hdisj hvB, hvB]
  simpa [Finset.card_union_of_disjoint hdisj] using Γ.length_ge_card_of_abelianization hU

private lemma adj_of_racgProd_rightDescent
    {A B : Finset V} (hA : Γ.IsClique (A : Set V)) (hB : Γ.IsClique (B : Set V))
    (hdisj : Disjoint A B) {s : V} (hsA : s ∈ A) (b : V) (hbB : b ∈ B)
    (hdesc : Γ.rightAngledCoxeterSystem.IsRightDescent (Γ.racgProd A hA * Γ.racgProd B hB) s) :
    Γ.Adj s b := by
  classical
  have hsB : s ∉ B := Finset.disjoint_left.mp hdisj hsA
  obtain ⟨ωA, hredA, hωA⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced (Γ.racgProd A hA)
  obtain ⟨ωB, hredB, hωB⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced (Γ.racgProd B hB)
  have hredAB : Γ.rightAngledCoxeterSystem.IsReduced (ωA ++ ωB) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, ← hωA, ← hωB,
      Γ.length_racgProd_mul_racgProd_of_disjoint hA hB hdisj, List.length_append,
      ← hredA.eq, ← hredB.eq, ← hωA, ← hωB, Γ.length_racgProd hA, Γ.length_racgProd hB]
  obtain ⟨k, hk, hprod, _⟩ := Γ.rightAngledCoxeterSystem.exchangeCondition_right hredAB
    (show Γ.rightAngledCoxeterSystem.IsRightDescent
      (Γ.rightAngledCoxeterSystem.wordProd (ωA ++ ωB)) s by
        rwa [CoxeterSystem.wordProd_append, ← hωA, ← hωB])
  have hωA_fin := Γ.toFinset_eq_of_isReduced_racgProd hA hredA hωA
  have hωB_fin := Γ.toFinset_eq_of_isReduced_racgProd hB hredB hωB
  have hzs_eq : (Γ.racgProd A hA * Γ.racgProd B hB) * Γ.racgSimple s =
      Γ.rightAngledCoxeterSystem.wordProd ((ωA ++ ωB).eraseIdx k) := by
    rw [← hprod, CoxeterSystem.wordProd_append, ← hωA, ← hωB, Γ.racgSimple_def]
  have hletter : (ωA ++ ωB)[k] = s := by
    by_contra hne
    have h1 := congrArg (fun x ↦ Multiplicative.toAdd (Γ.racgAbelianization x) s) hzs_eq
    have h2 := Γ.racgAbelianization_wordProd_eraseIdx (ωA ++ ωB) ⟨k, hk⟩ s
    rw [map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgSimple,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
    rw [CoxeterSystem.wordProd_append, ← hωA, ← hωB,
      ite_eq_right_iff.mpr (fun (h : s = (ωA ++ ωB)[k]) ↦ absurd h.symm hne), add_zero] at h2
    rw [h2] at h1; exact (by decide : ∀ a : ZMod 2, a + 1 = a → False) _ h1
  have hk_lt : k < ωA.length := by
    by_contra hge; push Not at hge
    have hkB : (ωA ++ ωB)[k] ∈ ωB := by
      rw [List.getElem_append_right hge]; exact List.getElem_mem _
    rw [hletter, ← List.mem_toFinset, hωB_fin] at hkB; exact hsB hkB
  rw [List.eraseIdx_append_of_lt_length hk_lt, CoxeterSystem.wordProd_append, ← hωB] at hzs_eq
  have hAer := Γ.isClique_subset hA (Finset.erase_subset s A)
  have hAer_eq : Γ.rightAngledCoxeterSystem.wordProd (ωA.eraseIdx k) =
      Γ.racgProd (A.erase s) hAer := by
    refine Γ.injOn_racgAbelianization_parabolic hA
      (Γ.rightAngledCoxeterSystem.wordProd_mem_parabolic fun c hc ↦
        Finset.mem_coe.mpr (hωA_fin ▸ List.mem_toFinset.mpr (List.mem_of_mem_eraseIdx hc)))
      (Γ.racgProd_mem_parabolic _ (Finset.coe_subset.mpr (Finset.erase_subset s A))) ?_
    apply Multiplicative.toAdd.injective; ext v
    have h2 := Γ.racgAbelianization_wordProd_eraseIdx ωA ⟨k, hk_lt⟩ v
    rw [← hωA, show ωA[k] = s by rw [← hletter, List.getElem_append_left hk_lt],
      Γ.racgAbelianization_racgProd hA] at h2
    rw [Γ.racgAbelianization_racgProd hAer]
    by_cases hvs : v = s
    · subst hvs; simp only [hsA, ↓reduceIte] at h2
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      exact (by decide : ∀ x : ZMod 2, 1 = x + 1 → x = 0) _ h2
    · simp only [Finset.mem_erase, ne_eq, hvs, not_false_eq_true, true_and] at h2 ⊢
      simpa using h2.symm
  rw [hAer_eq] at hzs_eq
  have hcomm : Γ.racgSimple s * Γ.racgProd B hB = Γ.racgProd B hB * Γ.racgSimple s := by
    have hA_mul : Γ.racgProd A hA = Γ.racgProd (A.erase s) hAer * Γ.racgSimple s := by
      rw [← Γ.racgProd_mul_singleton_of_mem hA hsA, mul_assoc, Γ.racgSimple_mul_self, mul_one]
    have h1 :
        Γ.racgProd (A.erase s) hAer * (Γ.racgSimple s * Γ.racgProd B hB * Γ.racgSimple s) =
          Γ.racgProd (A.erase s) hAer * Γ.racgProd B hB := by
      calc _ = (Γ.racgProd (A.erase s) hAer * Γ.racgSimple s) *
              Γ.racgProd B hB * Γ.racgSimple s := by group
        _ = _ := by rw [← hA_mul]; exact hzs_eq
    calc Γ.racgSimple s * Γ.racgProd B hB
        = (Γ.racgSimple s * Γ.racgProd B hB * Γ.racgSimple s) * Γ.racgSimple s := by
            rw [mul_assoc, Γ.racgSimple_mul_self, mul_one]
      _ = Γ.racgProd B hB * Γ.racgSimple s := by rw [mul_left_cancel h1]
  let u := Γ.racgProd B hB * Γ.racgSimple s
  have hlen_u : Γ.rightAngledCoxeterSystem.length u = B.card + 1 := by
    simpa [u, Γ.racgProd_singleton] using Γ.length_racgProd_mul_racgProd_of_disjoint hB (by simp)
      (Finset.disjoint_singleton_right.mpr hsB)
  have hus : Γ.rightAngledCoxeterSystem.IsRightDescent u s := by
    rw [CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def,
      show u * Γ.racgSimple s = Γ.racgProd B hB by
        simp only [u, mul_assoc, Γ.racgSimple_mul_self, mul_one],
      Γ.length_racgProd hB, hlen_u]
  have hub : Γ.rightAngledCoxeterSystem.IsRightDescent u b := by
    have hBer := Γ.isClique_subset hB (Finset.erase_subset b B)
    have hle : Γ.rightAngledCoxeterSystem.length (u * Γ.racgSimple b) ≤
        1 + (B.erase b).card := by
      rw [show u * Γ.racgSimple b = Γ.racgSimple s * Γ.racgProd (B.erase b) hBer by
        rw [show u = Γ.racgSimple s * Γ.racgProd B hB from hcomm.symm, mul_assoc,
          Γ.racgProd_mul_singleton_of_mem hB hbB]]
      exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by
        rw [Γ.racgSimple_def, CoxeterSystem.length_simple, Γ.length_racgProd hBer])
    have hcard : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
    rw [Finset.card_erase_of_mem hbB] at hle
    rw [CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
    rcases Γ.rightAngledCoxeterSystem.length_mul_simple u b with h | h <;>
      rw [← Γ.racgSimple_def] at h <;> omega
  exact Γ.isClique_rightDescentSet u hus hub (fun hsb ↦ hsB (hsb ▸ hbB))

private lemma exists_racgProd_mul_racgProd_of_cubicalDist_le_two (w : Γ.RightAngledCoxeterGroup)
    (hw : Γ.davisCubeComplex.cubicalDist 1 w ≤ 2) :
    ∃ (T₁ T₂ : Finset V) (hT₁ : Γ.IsClique (T₁ : Set V)) (hT₂ : Γ.IsClique (T₂ : Set V)),
      w = Γ.racgProd T₁ hT₁ * Γ.racgProd T₂ hT₂ := by
  classical
  obtain ⟨p, hp⟩ := Γ.connected_cubicalAdjGraph_davisCubeComplex.exists_walk_length_eq_dist 1 w
  rw [AbstractCubeComplex.cubicalDist_def, ← hp] at hw
  cases p with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | @cons _ v _ h1v p1 =>
    obtain ⟨_, τ₁, hτ₁, h1τ₁, hvτ₁⟩ := AbstractCubeComplex.cubicalAdjGraph_adj.mp h1v
    obtain ⟨S₁, hS₁, rfl⟩ := Γ.exists_davisCube_eq hτ₁ h1τ₁
    rw [Γ.mem_davisCube_iff hS₁, inv_one, one_mul] at hvτ₁
    obtain ⟨T₁, _, hT₁, hT₁eq⟩ := exists_finset_prod_of_mem_parabolic Γ hS₁ hvτ₁
    cases p1 with
    | nil => exact ⟨T₁, ∅, hT₁, by simp, by rw [← hT₁eq, racgProd_empty, mul_one]⟩
    | @cons _ _ _ hvz p2 =>
      cases p2 with
      | nil =>
        obtain ⟨_, τ₂, hτ₂, hvτ₂, hzτ₂⟩ := AbstractCubeComplex.cubicalAdjGraph_adj.mp hvz
        obtain ⟨S₂, hS₂, rfl⟩ := Γ.exists_davisCube_eq hτ₂ hvτ₂
        rw [Γ.mem_davisCube_iff hS₂] at hzτ₂
        obtain ⟨T₂, _, hT₂, hT₂eq⟩ := exists_finset_prod_of_mem_parabolic Γ hS₂ hzτ₂
        exact ⟨T₁, T₂, hT₁, hT₂, by rw [← hT₁eq, ← hT₂eq, mul_inv_cancel_left]⟩
      | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hw; omega

private lemma mem_davisTwoNeighborhood_one_of_cubicalDist_le_two
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    (hdist : ∀ u ∈ σ, Γ.davisCubeComplex.cubicalDist 1 u ≤ 2) :
    σ ∈ Γ.davisTwoNeighborhood 1 := by
  classical
  obtain ⟨u₀, hu₀⟩ := Γ.nonempty_of_mem_davisCubes hσ
  obtain ⟨S, hS, rfl⟩ := Γ.exists_davisCube_eq hσ hu₀
  let m := Γ.rightAngledCoxeterSystem.minimalCosetRep (S : Set V) u₀
  have hm_rep := Γ.rightAngledCoxeterSystem.isMinimalCosetRep_minimalCosetRep (S : Set V) u₀
  have hm_mem : m ∈ Γ.davisCube u₀ S hS :=
    (Γ.mem_davisCube_iff hS).mpr (Γ.rightAngledCoxeterSystem.inv_mul_minimalCosetRep_mem _ u₀)
  rw [(Γ.davisCube_eq_of_mem hS hm_mem).symm] at hdist ⊢
  let z := m * Γ.racgProd S hS
  have hz_mem : z ∈ Γ.davisCube m S hS := by
    rw [Γ.mem_davisCube_iff hS, inv_mul_cancel_left]; exact Γ.racgProd_mem_parabolic hS .rfl
  obtain ⟨T₁, T₂, hT₁, hT₂, hz_eq⟩ :=
    Γ.exists_racgProd_mul_racgProd_of_cubicalDist_le_two z (hdist z hz_mem)
  let A := T₁ \ T₂; let B := T₂ \ T₁
  have hA : Γ.IsClique (A : Set V) := Γ.isClique_subset hT₁ Finset.sdiff_subset
  have hB : Γ.IsClique (B : Set V) := Γ.isClique_subset hT₂ Finset.sdiff_subset
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  have hz_AB : z = Γ.racgProd A hA * Γ.racgProd B hB :=
    hz_eq.trans (Γ.racgProd_mul_racgProd_cancel hT₁ hT₂)
  have hlen_z : Γ.rightAngledCoxeterSystem.length z = A.card + B.card :=
    hz_AB ▸ Γ.length_racgProd_mul_racgProd_of_disjoint hA hB hdisj
  have hdesc_S : ∀ s ∈ S, Γ.rightAngledCoxeterSystem.IsRightDescent z s := fun s hs ↦ by
    rw [CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
    have hSer := Γ.isClique_subset hS (Finset.erase_subset s S)
    rw [show z * Γ.racgSimple s = m * Γ.racgProd (S.erase s) hSer by
        rw [show z = m * Γ.racgProd S hS from rfl, mul_assoc,
          Γ.racgProd_mul_singleton_of_mem hS hs],
      Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm_rep
        (Γ.racgProd_mem_parabolic hSer (Finset.coe_subset.mpr (Finset.erase_subset s S))),
      show z = m * Γ.racgProd S hS from rfl,
      Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm_rep
        (Γ.racgProd_mem_parabolic hS .rfl),
      Γ.length_racgProd hSer, Γ.length_racgProd hS, Finset.card_erase_of_mem hs]
    have := Finset.card_pos.mpr ⟨s, hs⟩; omega
  have hS_sub : S ⊆ A ∪ B := fun s hs ↦ by
    by_contra hsAB
    have hU : ∀ v ∈ insert s (A ∪ B),
        Multiplicative.toAdd (Γ.racgAbelianization (z * Γ.racgSimple s)) v = 1 := fun v hv ↦ by
      rw [map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgSimple, hz_AB, map_mul,
        toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgProd hA,
        Γ.racgAbelianization_racgProd hB]
      rcases Finset.mem_insert.mp hv with rfl | hvAB
      · have hA' : v ∉ A := fun h ↦ hsAB (Finset.mem_union_left B h)
        have hB' : v ∉ B := fun h ↦ hsAB (Finset.mem_union_right A h)
        simp [hA', hB']
      · have hne : v ≠ s := fun h ↦ hsAB (h ▸ hvAB)
        rcases Finset.mem_union.mp hvAB with hvA | hvB
        · simp [hvA, Finset.disjoint_left.mp hdisj hvA, hne]
        · simp [Finset.disjoint_right.mp hdisj hvB, hvB, hne]
    have hcard := Γ.length_ge_card_of_abelianization hU
    rw [Finset.card_insert_of_notMem hsAB, Finset.card_union_of_disjoint hdisj, ← hlen_z] at hcard
    have hlt := hdesc_S s hs; rw [CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def] at hlt
    omega
  have hadj_SA_B : ∀ s ∈ S ∩ A, ∀ b ∈ B, Γ.Adj s b := fun s hsSA b hbB ↦
    Γ.adj_of_racgProd_rightDescent hA hB hdisj (Finset.mem_inter.mp hsSA).2 b hbB
      (hz_AB ▸ hdesc_S s (Finset.mem_inter.mp hsSA).1)
  let SA := S ∩ A; let SB := S ∩ B
  have hSA : Γ.IsClique (SA : Set V) := Γ.isClique_subset hS Finset.inter_subset_left
  have hSB : Γ.IsClique (SB : Set V) := Γ.isClique_subset hS Finset.inter_subset_left
  have hBSA : Γ.IsClique ((B ∪ SA : Finset V) : Set V) := fun x hx y hy hxy ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxB | hxSA <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyB | hySA
    · exact hB hxB hyB hxy
    · exact (hadj_SA_B y hySA x hxB).symm
    · exact hadj_SA_B x hxSA y hyB
    · exact hSA hxSA hySA hxy
  let v' := Γ.racgProd (A \ SA) (Γ.isClique_subset hA Finset.sdiff_subset)
  let τ₁ := Γ.davisCube 1 (A \ SA) (Γ.isClique_subset hA Finset.sdiff_subset)
  let τ₂ := Γ.davisCube v' (B ∪ SA) hBSA
  have hv'_mem₁ : v' ∈ τ₁ := by
    rw [Γ.mem_davisCube_iff, inv_one, one_mul]; exact Γ.racgProd_mem_parabolic _ .rfl
  have hS_prod : Γ.racgProd S hS = Γ.racgProd SA hSA * Γ.racgProd SB hSB := by
    have hU : Γ.IsClique ((SA ∪ SB : Finset V) : Set V) := by
      have : SA ∪ SB = S := by
        ext x; simp only [Finset.mem_union, SA, SB, Finset.mem_inter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
          (Finset.mem_union.mp (hS_sub hx)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
      exact this ▸ hS
    have hsymm : symmDiff SA SB = S := by
      ext x; simp only [Finset.mem_symmDiff, SA, SB, Finset.mem_inter]
      refine ⟨fun h ↦ h.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1), fun hx ↦ ?_⟩
      rcases Finset.mem_union.mp (hS_sub hx) with hxA | hxB
      · exact Or.inl ⟨⟨hx, hxA⟩, fun h ↦ Finset.disjoint_left.mp hdisj hxA h.2⟩
      · exact Or.inr ⟨⟨hx, hxB⟩, fun h ↦ Finset.disjoint_right.mp hdisj hxB h.2⟩
    rw [Γ.racgProd_mul_racgProd hSA hSB hU]; exact Γ.racgProd_congr hsymm.symm hS _
  have hm_eq : m = v' * Γ.racgProd (B \ SB) (Γ.isClique_subset hB Finset.sdiff_subset) := by
    have hS_sq : Γ.racgProd S hS * Γ.racgProd S hS = 1 := by
      rw [Γ.racgProd_mul_subset_sdiff hS Finset.Subset.rfl,
        Γ.racgProd_congr (by ext; simp : S \ S = ∅) _ (by simp), Γ.racgProd_empty]
    have hSA_comm_B : Γ.racgProd B hB * Γ.racgProd SA hSA =
        Γ.racgProd SA hSA * Γ.racgProd B hB := by
      rw [Γ.racgProd_mul_racgProd hB hSA hBSA,
        Γ.racgProd_mul_racgProd hSA hB (by simpa [Finset.union_comm] using hBSA)]
      exact Γ.racgProd_congr (symmDiff_comm B SA) _ _
    calc m = (m * Γ.racgProd S hS) * Γ.racgProd S hS := by rw [mul_assoc, hS_sq, mul_one]
      _ = (Γ.racgProd A hA * Γ.racgProd B hB) * (Γ.racgProd SA hSA * Γ.racgProd SB hSB) := by
          rw [show m * Γ.racgProd S hS = z from rfl, hz_AB, hS_prod]
      _ = (Γ.racgProd A hA * Γ.racgProd SA hSA) * (Γ.racgProd B hB * Γ.racgProd SB hSB) := by
          calc _ = Γ.racgProd A hA * (Γ.racgProd B hB * Γ.racgProd SA hSA) *
                  Γ.racgProd SB hSB := by group
            _ = _ := by rw [hSA_comm_B]; group
      _ = v' * Γ.racgProd (B \ SB) (Γ.isClique_subset hB Finset.sdiff_subset) := by
          rw [Γ.racgProd_mul_subset_sdiff hA Finset.inter_subset_right,
            Γ.racgProd_mul_subset_sdiff hB Finset.inter_subset_right]
  have hsub_τ₂ : Γ.davisCube m S hS ⊆ τ₂ := fun x hx ↦ by
    rw [Γ.mem_davisCube_iff hS] at hx
    rw [Γ.mem_davisCube_iff hBSA, show v'⁻¹ * x =
        Γ.racgProd (B \ SB) (Γ.isClique_subset hB Finset.sdiff_subset) * (m⁻¹ * x) by
      rw [hm_eq]; group]
    refine Subgroup.mul_mem _ (Γ.racgProd_mem_parabolic _
        (Finset.coe_subset.mpr (Finset.sdiff_subset.trans Finset.subset_union_left)))
      (Γ.rightAngledCoxeterSystem.parabolic_mono (fun s hs ↦ ?_) hx)
    simp only [Finset.mem_coe, Finset.mem_union, SA, Finset.mem_inter]
    exact (Finset.mem_union.mp (hS_sub hs)).symm.imp id (fun h ↦ ⟨hs, h⟩)
  exact ⟨Γ.davisCube_mem_davisCubes m S hS, τ₁, Γ.davisCube_mem_davisCubes _ _ _,
    τ₂, Γ.davisCube_mem_davisCubes _ _ _, Γ.self_mem_davisCube _ _ _,
    ⟨v', Finset.mem_coe.mpr hv'_mem₁, Finset.mem_coe.mpr (Γ.self_mem_davisCube _ _ _)⟩,
    hsub_τ₂⟩

/-- Left translation of a Davis cube by any `k : W(Γ)` is again a Davis cube. -/
theorem image_mul_mem_davisCubes (k : Γ.RightAngledCoxeterGroup)
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes) :
    (by classical exact σ.image (k * ·)) ∈ Γ.davisCubes := by
  classical
  obtain ⟨w, S, hS, hσeq⟩ := hσ
  refine ⟨k * w, S, hS, ?_⟩
  ext x; simp only [Finset.coe_image, Set.mem_image, hσeq]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hx⟩ ↦ ⟨p, hp, by rw [← hx]; group⟩,
    fun ⟨p, hp, hx⟩ ↦ ⟨w * p, ⟨p, hp, rfl⟩, by rw [← hx]; group⟩⟩

private lemma cubicalDist_davisCubeComplex_mul_left (w₀ u v : Γ.RightAngledCoxeterGroup) :
    Γ.davisCubeComplex.cubicalDist (w₀ * u) (w₀ * v) =
      Γ.davisCubeComplex.cubicalDist u v := by
  classical
  let e : Γ.davisCubeComplex.cubicalAdjGraph ≃g Γ.davisCubeComplex.cubicalAdjGraph :=
    { toEquiv := Equiv.mulLeft w₀
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.mulLeft, cubicalAdjGraph_adj, cubicalAdj_iff, mem_davisCubeComplex_iff]
        exact ⟨fun ⟨hne, σ, hσ, ha, hb⟩ ↦ ⟨fun h ↦ hne (congrArg (w₀ * ·) h),
            σ.image (w₀⁻¹ * ·), Γ.image_mul_mem_davisCubes w₀⁻¹ hσ,
            Finset.mem_image.mpr ⟨w₀ * a, ha, inv_mul_cancel_left w₀ a⟩,
            Finset.mem_image.mpr ⟨w₀ * b, hb, inv_mul_cancel_left w₀ b⟩⟩,
          fun ⟨hne, σ, hσ, ha, hb⟩ ↦ ⟨fun h ↦ hne (mul_left_cancel h),
            σ.image (w₀ * ·), Γ.image_mul_mem_davisCubes w₀ hσ,
            Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩⟩ }
  exact e.dist_eq u v

/-- A finset of vertices inside the cubical `2`-ball of `Γ.davisCubeComplex` around `w₀` forms a
cube of `Γ.davisCubeComplex.cubicalBall 2 w₀` if and only if its projection to `W(Γ)` belongs to
`Γ.davisTwoNeighborhood w₀`. -/
theorem mem_cubicalBall_two_davisCubeComplex_iff {w₀ : Γ.RightAngledCoxeterGroup}
    {σ : Finset
      { u : Γ.RightAngledCoxeterGroup //
        Γ.davisCubeComplex.cubicalAdjGraph.Reachable w₀ u ∧
          Γ.davisCubeComplex.cubicalDist w₀ u ≤ 2 }} :
    σ ∈ Γ.davisCubeComplex.cubicalBall 2 w₀ ↔
      (by classical exact σ.image Subtype.val) ∈ Γ.davisTwoNeighborhood w₀ := by
  classical
  rw [AbstractCubeComplex.mem_cubicalBall_iff, mem_davisCubeComplex_iff]
  refine ⟨fun hσ ↦ (Γ.davisTwoNeighborhood_mul_left w₀).mpr
      (Γ.mem_davisTwoNeighborhood_one_of_cubicalDist_le_two
        (Γ.image_mul_mem_davisCubes w₀⁻¹ hσ) fun v hv ↦ ?_), fun h ↦ h.1⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  have h2 := Γ.cubicalDist_davisCubeComplex_mul_left w₀ 1 (w₀⁻¹ * x.1)
  rw [mul_one, mul_inv_cancel_left] at h2; exact h2 ▸ x.2.2

private lemma cubicalDist_le_two_of_mem_davisTwoNeighborhood {w₀ : Γ.RightAngledCoxeterGroup}
    {τ : Finset Γ.RightAngledCoxeterGroup} (hτ : τ ∈ Γ.davisTwoNeighborhood w₀)
    {x : Γ.RightAngledCoxeterGroup} (hx : x ∈ τ) :
    Γ.davisCubeComplex.cubicalDist w₀ x ≤ 2 := by
  obtain ⟨_, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨v, hv₁, hv₂⟩, hττ₂⟩ := hτ
  have h1 : Γ.davisCubeComplex.cubicalAdj w₀ v := ⟨τ₁, hτ₁, hw₀, hv₁⟩
  have h2 : Γ.davisCubeComplex.cubicalAdj v x := ⟨τ₂, hτ₂, hv₂, hττ₂ hx⟩
  rw [AbstractCubeComplex.cubicalDist_def]
  by_cases h0v : w₀ = v
  · rw [← h0v] at h2; by_cases hwx : w₀ = x
    · subst hwx; simp
    · exact (SimpleGraph.dist_le (.cons (cubicalAdjGraph_adj.mpr ⟨hwx, h2⟩) .nil)).trans
        (by simp)
  · by_cases hvx : v = x
    · rw [hvx] at h1
      exact (SimpleGraph.dist_le (.cons (cubicalAdjGraph_adj.mpr
        ⟨fun h ↦ h0v (hvx ▸ h), h1⟩) .nil)).trans (by simp)
    · exact SimpleGraph.dist_le (.cons (cubicalAdjGraph_adj.mpr ⟨h0v, h1⟩)
        (.cons (cubicalAdjGraph_adj.mpr ⟨hvx, h2⟩) .nil))

/-- Order isomorphism between the face poset of `Γ.davisCubeComplex.cubicalBall 2 w₀` and
`{τ // τ ∈ Γ.davisTwoNeighborhood w₀}`. -/
def davisCubeComplexCubicalBallTwoOrderIso (w₀ : Γ.RightAngledCoxeterGroup) :
    { σ : Finset
        { u : Γ.RightAngledCoxeterGroup //
          Γ.davisCubeComplex.cubicalAdjGraph.Reachable w₀ u ∧
            Γ.davisCubeComplex.cubicalDist w₀ u ≤ 2 } //
      σ ∈ Γ.davisCubeComplex.cubicalBall 2 w₀ } ≃o
      { τ : Finset Γ.RightAngledCoxeterGroup // τ ∈ Γ.davisTwoNeighborhood w₀ } := by
  classical
  let toBall
      (τ : { τ : Finset Γ.RightAngledCoxeterGroup // τ ∈ Γ.davisTwoNeighborhood w₀ }) :
      Finset { u : Γ.RightAngledCoxeterGroup //
        Γ.davisCubeComplex.cubicalAdjGraph.Reachable w₀ u ∧
          Γ.davisCubeComplex.cubicalDist w₀ u ≤ 2 } :=
    τ.1.attach.image fun x ↦
      ⟨x.1, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ x.1,
        Γ.cubicalDist_le_two_of_mem_davisTwoNeighborhood τ.2 x.2⟩
  have himg : ∀ τ, (toBall τ).image Subtype.val = τ.1 := fun τ ↦ Finset.ext fun x ↦
    ⟨fun h ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; exact hyx ▸ z.2,
     fun hx ↦ Finset.mem_image.mpr
       ⟨⟨x, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ x,
         Γ.cubicalDist_le_two_of_mem_davisTwoNeighborhood τ.2 hx⟩,
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
  exact
    { toFun := fun σ ↦
        ⟨σ.1.image Subtype.val, (Γ.mem_cubicalBall_two_davisCubeComplex_iff).mp σ.2⟩
      invFun := fun τ ↦
        ⟨toBall τ, (Γ.mem_cubicalBall_two_davisCubeComplex_iff).mpr
          (by rw [himg]; exact τ.2)⟩
      left_inv := fun σ ↦ Subtype.ext (Finset.ext fun ⟨x, hx⟩ ↦
        ⟨fun h ↦ by
          obtain ⟨y, -, hyx⟩ := Finset.mem_image.mp h
          obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp y.2
          exact (Subtype.ext (huy.trans (congrArg Subtype.val hyx)) : u = ⟨x, hx⟩) ▸ hu,
         fun h ↦ Finset.mem_image.mpr
           ⟨⟨x, Finset.mem_image_of_mem _ h⟩, Finset.mem_attach _ _, rfl⟩⟩)
      right_inv := fun τ ↦ Subtype.ext (himg τ)
      map_rel_iff' := fun {σ₁ σ₂} ↦ by
        change σ₁.1.image Subtype.val ⊆ σ₂.1.image Subtype.val ↔ σ₁.1 ⊆ σ₂.1
        exact ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
          exact Subtype.ext hyx ▸ hy, Finset.image_subset_image⟩ }

/-- For finite `V`, the geometric realization of
`(Γ.davisCubeComplex.cubicalBall 2 w₀).barycentricSubdivision` is contractible. -/
theorem contractibleSpace_realization_davisCubeComplex_cubicalBall_two [Finite V]
    (w₀ : Γ.RightAngledCoxeterGroup) :
    ContractibleSpace
      (Γ.davisCubeComplex.cubicalBall 2 w₀).barycentricSubdivision.Realization := by
  have he : ((Γ.davisCubeComplex.cubicalBall 2 w₀).barycentricSubdivision).Realization ≃ₜ
      (orderComplex { τ : Finset Γ.RightAngledCoxeterGroup //
        τ ∈ Γ.davisTwoNeighborhood w₀ }).Realization :=
    realizationHomeomorphOfSimplicialEquiv
      (orderComplexSimplicialEquiv (Γ.davisCubeComplexCubicalBallTwoOrderIso w₀))
  exact he.contractibleSpace_iff.mpr (Γ.contractibleSpace_realization_davisTwoNeighborhood w₀)

/-- For finite `V`, if `Γ.cliqueComplex` is flag-no-square, then `Γ.davisCubeComplex` is
`5`-large. -/
theorem davisCubeComplex_isFiveLarge [Finite V] (h : Γ.cliqueComplex.IsFlagNoSquare) :
    Γ.davisCubeComplex.IsFiveLarge :=
  isFiveLarge_iff.mpr ⟨Γ.davisCubeComplex_isLocallyFiveLarge h,
    fun w₀ ↦ Γ.contractibleSpace_realization_davisCubeComplex_cubicalBall_two w₀⟩

end CubicalTwoBallsAndFiveLarge

/-! ### 5. Separation Properties of `D_Γ` (`NoIsolatedCorners`, `NoDisconnectingCubes`) -/

section SeparationProperties

variable {V : Type*} (Γ : SimpleGraph V)

/-- If `Γ` is not a complete graph, then `Γ.davisCubeComplex` has no isolated corners. -/
theorem davisCubeComplex_noIsolatedCorners (hnc : ¬ Γ.IsClique (Set.univ : Set V)) :
    Γ.davisCubeComplex.NoIsolatedCorners :=
  noIsolatedCorners_iff.mpr fun σ hσ v hv ↦ by
    rw [oneSkeleton_davisCubeComplex]; exact Γ.no_isolated_corners_davisCubes hnc hσ hv

/-- If every clique complement `Γ \ S` is connected, then `Γ.davisCubeComplex` has no
disconnecting cubes. -/
theorem davisCubeComplex_noDisconnectingCubes
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected) :
    Γ.davisCubeComplex.NoDisconnectingCubes :=
  noDisconnectingCubes_iff.mpr fun σ hσ ↦ by
    classical
    obtain ⟨w, hw⟩ := Γ.nonempty_of_mem_davisCubes hσ
    obtain ⟨S, hS, rfl⟩ := Γ.exists_davisCube_eq hσ hw
    obtain ⟨t, ht⟩ := (hconn S hS).nonempty
    have hnot_mem : w * Γ.racgSimple t ∉ Γ.davisCube w S hS := fun hm ↦ by
      rw [Γ.mem_davisCube_iff hS, inv_mul_cancel_left] at hm
      obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hm
      rw [← Γ.racgProd_singleton t] at hTeq
      exact ht (hTS (by simp [← Γ.racgProd_inj (by simp) hT hTeq]))
    have : Nonempty { v : Γ.RightAngledCoxeterGroup | v ∉ Γ.davisCube w S hS } :=
      ⟨⟨w * Γ.racgSimple t, hnot_mem⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := Γ.no_disconnecting_cubes_davisCubes hconn hσ a.2 b.2
    rw [oneSkeleton_davisCubeComplex]
    exact exists_walk_induce_of_support γ a.2 b.2 hγ

/-- For finite `V`, any two elements of a Davis cube differ by Coxeter length at most
`Nat.card V`. -/
theorem length_inv_mul_le_card_of_mem_davisCube [Finite V]
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {a b : Γ.RightAngledCoxeterGroup} (ha : a ∈ σ) (hb : b ∈ σ) :
    Γ.rightAngledCoxeterSystem.length (a⁻¹ * b) ≤ Nat.card V := by
  classical
  obtain ⟨S, hS, rfl⟩ := Γ.exists_davisCube_eq hσ ha
  rw [Γ.mem_davisCube_iff hS] at hb
  obtain ⟨T, _, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hb
  rw [hTeq, Γ.length_racgProd]
  let : Fintype V := Fintype.ofFinite V
  exact (Finset.card_le_univ T).trans_eq Nat.card_eq_fintype_card.symm

/-- For finite `V`, any vertex within cubical distance `2` of `w₀` in `Γ.davisCubeComplex`
satisfies `length (w₀⁻¹ * x) ≤ 2 * Nat.card V`. -/
theorem length_inv_mul_le_two_card_of_cubicalDist_le_two [Finite V]
    {w₀ x : Γ.RightAngledCoxeterGroup} (hx : Γ.davisCubeComplex.cubicalDist w₀ x ≤ 2) :
    Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) ≤ 2 * Nat.card V := by
  classical
  have htwo : ({x} : Finset Γ.RightAngledCoxeterGroup) ∈ Γ.davisTwoNeighborhood w₀ := by
    simpa using (Γ.mem_cubicalBall_two_davisCubeComplex_iff).mp (by
      rw [AbstractCubeComplex.mem_cubicalBall_iff, mem_davisCubeComplex_iff]
      simpa using Γ.singleton_mem_davisCubes x :
        ({⟨x, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ x, hx⟩} :
          Finset { u // Γ.davisCubeComplex.cubicalAdjGraph.Reachable w₀ u ∧
            Γ.davisCubeComplex.cubicalDist w₀ u ≤ 2 }) ∈
          Γ.davisCubeComplex.cubicalBall 2 w₀)
  obtain ⟨_, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨v, hv₁, hv₂⟩, hsub⟩ := htwo
  have h1 := Γ.length_inv_mul_le_card_of_mem_davisCube hτ₁ hw₀ hv₁
  have h2 := Γ.length_inv_mul_le_card_of_mem_davisCube hτ₂ hv₂
    (hsub (Finset.mem_singleton_self x))
  rw [show w₀⁻¹ * x = (w₀⁻¹ * v) * (v⁻¹ * x) by group]
  exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)

end SeparationProperties

/-! ### 6. Sharpness Witness -/

section Witness

/-- Sharpness witness: for the `4`-cycle `cycleGraph 4` (whose clique complex fails
`IsFlagNoSquare`), `davisCubeComplex` is not locally `5`-large. -/
theorem witness_davisCubeComplex_cycleGraph_four_not_isLocallyFiveLarge :
    ¬ (cycleGraph 4).davisCubeComplex.IsLocallyFiveLarge := by
  rw [davisCubeComplex_isLocallyFiveLarge_iff]
  exact not_isFlagNoSquare_cliqueComplex_cycleGraph_four

end Witness

end SimpleGraph
