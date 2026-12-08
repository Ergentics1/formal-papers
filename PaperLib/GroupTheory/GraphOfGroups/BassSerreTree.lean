module

public import PaperLib.GroupTheory.GraphOfGroups.ReducedPath
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.GTree.Basic

/-!
# The Bass–Serre Universal Covering Tree of a Graph of Groups

For an arbitrary graph of groups `𝔸 : GraphOfGroups.{u, v, w, x} Γ` over a Serre graph `Γ` and base
vertex `a : Γ.V` (allowing loops, parallel edges, disconnected graphs, and arbitrary universes),
this module constructs the path-model universal covering Bass–Serre graph `𝔸.bassSerrePathGraph a`,
proves unconditionally that it is a Serre tree, establishes the inversion-free `π₁(𝔸, a)`-action
(`𝔸.bassSerreGTree a : GTree (π₁ 𝔸 a)`) with vertex/dart stabilizer formulas and `bassSerrePathProj`
fiber orbits, and proves Serre's fixed-point theorem for finite groups on trees together with its
finite-subgroup and torsion corollaries in both `π₁(𝔸, a)` and `π₁(𝔸, T.darts)`.

## Main declarations

* `TauCeti.GraphOfGroups.pathCosetSetoid`, `TauCeti.GraphOfGroups.BassSerrePathVertex`,
  `TauCeti.GraphOfGroups.BassSerrePathDart`, `TauCeti.GraphOfGroups.bassSerrePathGraph`,
  `TauCeti.GraphOfGroups.bassSerreVertexMk`, `TauCeti.GraphOfGroups.bassSerreDartMk`,
  `TauCeti.GraphOfGroups.bassSerreBaseVertex`, `TauCeti.GraphOfGroups.bassSerrePathProj`
* `TauCeti.GraphOfGroups.bassSerreVertexEquivNormalTail`,
  `TauCeti.GraphOfGroups.bassSerreGraph_connected`,
  `TauCeti.GraphOfGroups.bassSerreGraph_isAcyclic`, `TauCeti.GraphOfGroups.bassSerreGraph_isTree`
* `TauCeti.GraphOfGroups.instMulActionBassSerreVertex`,
  `TauCeti.GraphOfGroups.instMulActionBassSerreDart`, `TauCeti.GraphOfGroups.bassSerreToAut`,
  `TauCeti.GraphOfGroups.bassSerre_no_inversion`, `TauCeti.GraphOfGroups.bassSerreGTree`
* `TauCeti.GraphOfGroups.stabilizer_bassSerreVertexMk`,
  `TauCeti.GraphOfGroups.stabilizerVertexEquiv`,
  `TauCeti.GraphOfGroups.stabilizer_bassSerreDartMk`, `TauCeti.GraphOfGroups.stabilizerDartEquiv`,
  `TauCeti.GraphOfGroups.orbit_bassSerreVertex_eq_iff`,
  `TauCeti.GraphOfGroups.orbit_bassSerreDart_eq_iff`
* `TauCeti.SerreGraph.IsTree.exists_fixed_vertex_of_finite`,
  `TauCeti.GraphOfGroups.π₁.exists_le_range_vertexHom_of_finite`,
  `TauCeti.GraphOfGroups.π₁.exists_injective_to_vertexGroup_of_finite`,
  `TauCeti.GraphOfGroups.π₁.isOfFinOrder_iff`,
  `TauCeti.GraphOfGroups.π₁.isMulTorsionFree_of_vertexGroup`,
  `TauCeti.GraphOfGroups.π₁Tree.of_darts_injective`,
  `TauCeti.GraphOfGroups.π₁Tree.exists_conj_le_range_of_of_finite`,
  `TauCeti.GraphOfGroups.π₁Tree.isOfFinOrder_iff`,
  `TauCeti.GraphOfGroups.π₁Tree.isMulTorsionFree_of_vertexGroup`
-/

public section

universe u v w x

namespace TauCeti
namespace SerreGraph
section FiniteFixedPoint
private theorem exists_hom_of_dist_eq_one {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree) {a b : Γ.V}
    (hd : Γ.dist a b = 1) : Nonempty (a ⟶ b) := by
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced a b
  have := (hT.isAcyclic.dist_eq_length hq).symm.trans hd
  obtain ⟨_, e, r, rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp (by omega)
  exact ⟨Quiver.Path.eq_of_length_zero r (by omega) ▸ e⟩

private theorem dist_step_lt_max {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree) {z₁ z₂ w : Γ.V}
    (e : z₁ ⟶ w) (p' : Γ.Path w z₂)
    (hp : Path.IsReduced Γ (e.toPath.comp p')) (hp'_len : 1 ≤ p'.length) (s : Γ.V) :
    Γ.dist w s < max (Γ.dist z₁ s) (Γ.dist z₂ s) := by
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced w s
  have hw_dist : Γ.dist w s = q.length := hT.isAcyclic.dist_eq_length hq
  rcases eq_or_ne q.length 0 with hq0 | hq_pos
  · obtain rfl := Quiver.Path.eq_of_length_zero q hq0
    rw [dist_comm z₂ w, hT.isAcyclic.dist_eq_length (hp.of_comp_right Γ)]; omega
  · obtain ⟨u, f, q₁, rfl, hq_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp hq_pos
    by_cases hfe : f.1 = Γ.rev e.1
    · have hu : u = z₁ := by rw [← f.2.2, hfe, Γ.tgt_rev, e.2.1]
      subst hu; obtain rfl : f = Quiver.reverse e := Subtype.ext (hfe.trans (Γ.reverse_val e).symm)
      have hnot_head : ∀ g ∈ (Path.darts Γ q₁).head?, g ≠ e.1 := fun g hg ↦ by
        have hcond := ((Path.isReduced_comp_iff Γ (Quiver.reverse e).toPath q₁).mp hq).2.2
        simpa [Γ.reverse_val, Γ.rev_rev] using hcond (Quiver.reverse e).1 (by simp) g hg
      have hz₂s_red : Path.IsReduced Γ ((e.toPath.comp p').reverse.comp q₁) := by
        rw [Path.isReduced_comp_iff]
        refine ⟨(Path.isReduced_reverse Γ _).mpr hp, hq.of_comp_right Γ, fun d hd g hg ↦ ?_⟩
        rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_toPath, Path.darts_comp,
          Path.darts_toPath, List.getLast?_append_of_ne_nil _ (by simp)] at hd
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq,
          Γ.reverse_val] at hd
        subst hd; simpa [Γ.rev_rev] using hnot_head g hg
      have hz₂_dist : Γ.dist z₂ s = (p'.length + 1) + q₁.length := by
        rw [hT.isAcyclic.dist_eq_length hz₂s_red, Quiver.Path.length_comp,
          Quiver.Path.length_reverse, Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega
      omega
    · have heq_red : Path.IsReduced Γ (e.toPath.comp (f.toPath.comp q₁)) := by
        rw [Path.isReduced_comp_iff]
        refine ⟨Path.isReduced_toPath Γ e, hq, fun d hd g hg ↦ ?_⟩
        simp only [Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at hd
        subst hd; rw [Path.darts_comp, Path.darts_toPath] at hg
        simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hg
        subst hg; exact hfe
      have := hT.isAcyclic.dist_eq_length heq_red
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, hq_len] at this; omega

private theorem dist_le_one_of_forall_dist_le {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree)
    {S : Finset Γ.V} (hS : S.Nonempty) {m : ℕ}
    (hmin : ∀ z : Γ.V, m ≤ S.sup' hS (fun s ↦ Γ.dist z s))
    {z₁ z₂ : Γ.V} (hz₁ : S.sup' hS (fun s ↦ Γ.dist z₁ s) ≤ m)
    (hz₂ : S.sup' hS (fun s ↦ Γ.dist z₂ s) ≤ m) : Γ.dist z₁ z₂ ≤ 1 := by
  by_contra hgt; obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced z₁ z₂
  have hp_len : 2 ≤ p.length := by have := hT.isAcyclic.dist_eq_length hp; omega
  obtain ⟨w, e, p', rfl, hp'_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp (by omega)
  refine not_lt_of_ge (hmin w) ((Finset.sup'_lt_iff hS).mpr fun s hs ↦ ?_)
  have := dist_step_lt_max hT e p' hp (by omega) s
  have := (Finset.le_sup' (fun s ↦ Γ.dist z₁ s) hs).trans hz₁
  have := (Finset.le_sup' (fun s ↦ Γ.dist z₂ s) hs).trans hz₂; omega

/-- **Serre's Fixed-Point Theorem for Finite Groups Acting on Trees**: every finite group `G`
acting without edge inversions on a Serre tree `Γ` fixes at least one vertex of `Γ`. -/
theorem IsTree.exists_fixed_vertex_of_finite {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree)
    {G : Type*} [Group G] [Finite G] (ρ : G →* Γ.Aut)
    (h_no_inv : ∀ (g : G) (e : Γ.E), ρ g • e ≠ Γ.rev e) :
    ∃ v : Γ.V, ∀ g : G, ρ g • v = v := by
  classical
  obtain ⟨v₀⟩ := (Γ.connected_iff.mp hT.connected).1
  have : Fintype G := Fintype.ofFinite G
  let S : Finset Γ.V := Finset.univ.image (fun g : G ↦ ρ g • v₀)
  have hS : S.Nonempty := ⟨ρ 1 • v₀, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  let r : Γ.V → ℕ := fun z ↦ S.sup' hS (fun s ↦ Γ.dist z s)
  have hr_smul : ∀ (g : G) (z : Γ.V), r (ρ g • z) = r z := fun g z ↦ le_antisymm
    (Finset.sup'_le hS _ fun s hs ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
      have hdist : Γ.dist (ρ g • z) (ρ k • v₀) = Γ.dist z (ρ (g⁻¹ * k) • v₀) := by
        simpa [map_mul, mul_smul] using Aut.dist_smul (ρ g) z (ρ (g⁻¹ * k) • v₀)
      rw [hdist]; exact Finset.le_sup' (fun s ↦ Γ.dist z s)
        (Finset.mem_image_of_mem (fun x : G ↦ ρ x • v₀) (Finset.mem_univ (g⁻¹ * k))))
    (Finset.sup'_le hS _ fun s hs ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
      have hdist : Γ.dist z (ρ k • v₀) = Γ.dist (ρ g • z) (ρ (g * k) • v₀) := by
        simp [map_mul, mul_smul]
      rw [hdist]; exact Finset.le_sup' (fun s ↦ Γ.dist (ρ g • z) s)
        (Finset.mem_image_of_mem (fun x : G ↦ ρ x • v₀) (Finset.mem_univ (g * k))))
  have hex : ∃ m : ℕ, ∃ z : Γ.V, r z = m := ⟨r v₀, v₀, rfl⟩
  let m := Nat.find hex; obtain ⟨z₀, hz₀⟩ := Nat.find_spec hex
  have hmin : ∀ z : Γ.V, m ≤ r z := fun z ↦ Nat.find_min' hex ⟨z, rfl⟩
  have hdist_eq_one : ∀ {u w : Γ.V}, r u ≤ m → r w ≤ m → u ≠ w → Γ.dist u w = 1 :=
    fun {u w} hu hw hne ↦ by
      have hle := dist_le_one_of_forall_dist_le hT hS hmin hu hw
      have hne0 : Γ.dist u w ≠ 0 := by rwa [ne_eq, dist_eq_zero_iff (hT.nonempty_path u w)]
      omega
  by_cases hfix : ∀ g : G, ρ g • z₀ = z₀
  · exact ⟨z₀, hfix⟩
  · push Not at hfix; obtain ⟨g₀, hg₀⟩ := hfix
    let z₁ := ρ g₀ • z₀; have hz₁ : r z₁ = m := (hr_smul g₀ z₀).trans hz₀
    obtain ⟨e⟩ := exists_hom_of_dist_eq_one hT (hdist_eq_one hz₀.le hz₁.le hg₀.symm)
    have htri : ∀ z : Γ.V, r z = m → z = z₀ ∨ z = z₁ := fun z hz ↦ by
      by_contra hne; push Not at hne; rcases hne with ⟨hne0, hne1⟩
      obtain ⟨e₁⟩ := exists_hom_of_dist_eq_one hT (hdist_eq_one hz₁.le hz.le hne1.symm)
      obtain ⟨e₂⟩ := exists_hom_of_dist_eq_one hT (hdist_eq_one hz.le hz₀.le hne0)
      have he1_ne : e₁.1 ≠ Γ.rev e.1 := fun hrev ↦
        hne0 (by rw [← e₁.2.2, hrev, Γ.tgt_rev, e.2.1])
      have he2_ne : e₂.1 ≠ Γ.rev e₁.1 := fun hrev ↦
        hg₀ ((e₁.2.1.symm.trans (Γ.tgt_rev e₁.1).symm).trans
          ((congrArg Γ.tgt hrev).symm.trans e₂.2.2))
      have hloop_red : Path.IsReduced Γ (((Quiver.Path.nil.cons e).cons e₁).cons e₂) := by
        rw [Path.isReduced_cons_cons, Path.isReduced_cons_cons]
        exact ⟨⟨Path.isReduced_toPath Γ e, he1_ne⟩, he2_ne⟩
      cases hT.eq_nil_of_isReduced Γ _ hloop_red
    rcases htri (ρ g₀ • z₁) ((hr_smul g₀ z₁).trans hz₁) with hswap | hfix1
    · let f_im : z₁ ⟶ z₀ :=
        ⟨ρ g₀ • e.1, by rw [Aut.src_smul, e.2.1], by rw [Aut.tgt_smul, e.2.2, hswap]⟩
      have huniq := hT.isAcyclic.eq_of_isReduced (Path.isReduced_toPath Γ f_im)
        (Path.isReduced_toPath Γ (Quiver.reverse e))
      have hdart_eq : f_im.1 = (Quiver.reverse e).1 := by simpa using congrArg (Path.darts Γ) huniq
      exact False.elim (h_no_inv g₀ e.1 (hdart_eq.trans (Γ.reverse_val e)))
    · exact False.elim (hg₀ ((ρ g₀).equivV.injective hfix1))

end FiniteFixedPoint
end SerreGraph

namespace GraphOfGroups
section BassSerreConstruction
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)

/-- Right-coset equivalence relation on `𝔸`-paths from `a` to `b` modulo `H ≤ A_b`:
`p ~ q` if and only if `p` is homotopic to `q.cons (.vertex g)` for some `g ∈ H`. -/
def pathCosetSetoid {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b)) : Setoid (𝔸.Path ⟨a⟩ ⟨b⟩) where
  r p q := ∃ g ∈ H, p.Homotopic (q.cons (.vertex g))
  iseqv := {
    refl p := ⟨1, H.one_mem, (Path.Homotopic.one p).symm⟩
    symm := fun ⟨g, hg, hpq⟩ ↦ ⟨g⁻¹, H.inv_mem hg, ((Path.Homotopic.one _).symm.trans
      (by rw [← mul_inv_cancel g]; exact (Path.Homotopic.mul _ g g⁻¹).symm)).trans
      (hpq.symm.cons (.vertex g⁻¹))⟩
    trans := fun ⟨g, hg, hpq⟩ ⟨k, hk, hqr⟩ ↦ ⟨k * g, H.mul_mem hk hg,
      hpq.trans ((hqr.cons (.vertex g)).trans (Path.Homotopic.mul _ k g))⟩ }

/-- Two `𝔸`-paths from `a` to `b` are equivalent modulo `H` iff one is homotopic to the
other followed by a vertex letter from `H`. -/
theorem pathCosetSetoid_rel_iff {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b)) {p q : 𝔸.Path ⟨a⟩ ⟨b⟩} :
    (𝔸.pathCosetSetoid a H).r p q ↔ ∃ g ∈ H, p.Homotopic (q.cons (.vertex g)) := Iff.rfl

/-- Vertex type of `𝔸.bassSerrePathGraph a`: pairs of a vertex `v : Γ.V` and a right `A_v`-coset of
homotopy classes of `𝔸`-paths from `a` to `v`. -/
structure BassSerrePathVertex : Type (max u v w) where
  /-- The underlying vertex in `Γ.V`. -/
  vertex : Γ.V
  /-- The right `A_vertex`-coset of homotopy classes of `𝔸`-paths from `a` to `vertex`. -/
  coset : Quotient (𝔸.pathCosetSetoid a (⊤ : Subgroup (𝔸.vertexGroup vertex)))

/-- Dart type of `𝔸.bassSerrePathGraph a`: pairs of a dart `e : Γ.E` and a right `α_e(A_e)`-coset of
homotopy classes of `𝔸`-paths from `a` to `Γ.src e`. -/
structure BassSerrePathDart : Type (max u v w) where
  /-- The underlying dart in `Γ.E`. -/
  dart : Γ.E
  /-- The right `α_dart(A_dart)`-coset of `𝔸`-paths from `a` to `Γ.src dart`. -/
  coset : Quotient (𝔸.pathCosetSetoid a (𝔸.α dart).range)

private def revDartArrow (e : Γ.E) : Γ.src e ⟶ Γ.src (Γ.rev e) := ⟨e, rfl, (Γ.src_rev e).symm⟩

private theorem revDartArrow_eq_dart (e : Γ.E) :
    (revDartArrow e : Γ.src e ⟶ Γ.tgt e) = Γ.dart e := Subtype.ext (Γ.dart_val e).symm

/-- **The Bass–Serre Universal Covering Graph** `𝔸.bassSerrePathGraph a` at base vertex `a`:
vertices are right `A_v`-cosets of `𝔸`-paths from `a` to `v`, darts are right `α_e(A_e)`-cosets of
`𝔸`-paths from `a` to `Γ.src e`, and dart reversal traverses `e` to `Γ.rev e`. -/
@[expose] def bassSerrePathGraph : SerreGraph.{max u v w, max u v w} where
  V := 𝔸.BassSerrePathVertex a
  E := 𝔸.BassSerrePathDart a
  src d := ⟨Γ.src d.dart, Quotient.liftOn d.coset (Quotient.mk (𝔸.pathCosetSetoid a ⊤))
    (by rintro p₁ p₂ ⟨g, _, hg⟩; exact Quotient.sound ⟨g, Subgroup.mem_top g, hg⟩)⟩
  rev d := ⟨Γ.rev d.dart, Quotient.liftOn d.coset
    (fun p ↦ Quotient.mk (𝔸.pathCosetSetoid a (𝔸.α (Γ.rev d.dart)).range)
      (p.cons (.dart ⟨d.dart, rfl, (Γ.src_rev d.dart).symm⟩)))
    (by
      rintro p₁ p₂ ⟨_, ⟨c, rfl⟩, hc⟩; apply Quotient.sound
      let c' : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev d.dart)) :=
        MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev d.dart).symm c
      refine ⟨𝔸.α (Γ.rev d.dart) c', ⟨c', rfl⟩,
        (hc.cons (.dart ⟨d.dart, rfl, (Γ.src_rev d.dart).symm⟩)).trans ?_⟩
      have hω : (𝔸.α (Γ.rev d.dart) c' : 𝔸.vertexGroup (Γ.tgt d.dart)) = 𝔸.ω d.dart c := by
        rw [𝔸.α_rev_apply]; exact congrArg (𝔸.ω d.dart) (by simp [c'])
      let f₀ : Γ.src d.dart ⟶ Γ.tgt d.dart := ⟨d.dart, rfl, (Γ.src_rev d.dart).symm⟩
      change Path.Homotopic ((p₂.cons (.vertex (𝔸.α d.dart c))).cons (.dart f₀))
        ((p₂.cons (.dart f₀)).cons (.vertex (𝔸.α (Γ.rev d.dart) c' : 𝔸.vertexGroup (Γ.tgt d.dart))))
      rw [hω, show f₀ = Γ.dart d.dart from Subtype.ext (Γ.dart_val d.dart).symm]
      exact (Path.Homotopic.dart_ω d.dart c p₂).symm)⟩
  rev_rev := by
    rintro ⟨e, q⟩; induction q using Quotient.ind with | _ p =>
    have aux : ∀ (e' : Γ.E) (he : e' = e) (p' : 𝔸.Path ⟨a⟩ ⟨Γ.src e'⟩),
        p.Homotopic (cast (congrArg (fun d ↦ 𝔸.Path ⟨a⟩ ⟨Γ.src d⟩) he) p') →
        (⟨e', Quotient.mk (𝔸.pathCosetSetoid a (𝔸.α e').range) p'⟩ : 𝔸.BassSerrePathDart a) =
          ⟨e, Quotient.mk (𝔸.pathCosetSetoid a (𝔸.α e).range) p⟩ := by
      rintro _ rfl _ hp
      exact congrArg _ (Quotient.sound ⟨1, one_mem _, hp.symm.trans (Path.Homotopic.one p).symm⟩)
    refine aux (Γ.rev (Γ.rev e)) (Γ.rev_rev e)
      ((p.cons (.dart (revDartArrow e))).cons (.dart (revDartArrow (Γ.rev e)))) ?_
    have hcast : ∀ (e₁ e₂ : Γ.E) (he : e₁ = e₂) (f : Γ.src (Γ.rev e) ⟶ Γ.src e₁),
        cast (congrArg (fun d ↦ 𝔸.Path ⟨a⟩ ⟨Γ.src d⟩) he)
          ((p.cons (.dart (revDartArrow e))).cons (.dart f)) =
        (p.cons (.dart (revDartArrow e))).cons
          (.dart ⟨f.1, f.2.1, f.2.2.trans (congrArg Γ.src he)⟩) := by rintro _ _ rfl _; rfl
    rw [hcast _ _ (Γ.rev_rev e), show (⟨(revDartArrow (Γ.rev e)).1, (revDartArrow (Γ.rev e)).2.1,
      (revDartArrow (Γ.rev e)).2.2.trans (congrArg Γ.src (Γ.rev_rev e))⟩ :
        Γ.src (Γ.rev e) ⟶ Γ.src e) = Quiver.reverse (revDartArrow e) from
      Subtype.ext (Γ.reverse_val (revDartArrow e)).symm]
    exact (Path.Homotopic.dart_reverse p (revDartArrow e)).symm
  rev_ne := by rintro ⟨e, _⟩ h; exact Γ.rev_ne e (congrArg BassSerrePathDart.dart h)

/-- Construct the vertex `[p] A_v` of `𝔸.bassSerrePathGraph a` represented by
`p : 𝔸.Path ⟨a⟩ ⟨v⟩`. -/
def bassSerreVertexMk {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) : (𝔸.bassSerrePathGraph a).V :=
  ⟨v, Quotient.mk (𝔸.pathCosetSetoid a ⊤) p⟩

/-- Definitional unfolding of `bassSerreVertexMk a p`. -/
theorem bassSerreVertexMk_def {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    𝔸.bassSerreVertexMk a p = ⟨v, Quotient.mk (𝔸.pathCosetSetoid a ⊤) p⟩ := (rfl)

/-- Construct the dart `[p] α_e(A_e)` of `𝔸.bassSerrePathGraph a` over `e` along `p`. -/
def bassSerreDartMk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) : (𝔸.bassSerrePathGraph a).E :=
  ⟨e, Quotient.mk (𝔸.pathCosetSetoid a (𝔸.α e).range) p⟩

/-- Definitional unfolding of `bassSerreDartMk a e p`. -/
theorem bassSerreDartMk_def (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.bassSerreDartMk a e p = ⟨e, Quotient.mk (𝔸.pathCosetSetoid a (𝔸.α e).range) p⟩ := (rfl)

/-- The canonical base vertex `[nil] A_a` of `𝔸.bassSerrePathGraph a` over `a`. -/
def bassSerreBaseVertex : (𝔸.bassSerrePathGraph a).V := 𝔸.bassSerreVertexMk a .nil

/-- Definitional unfolding of `bassSerreBaseVertex a` as the empty-path vertex at `a`. -/
theorem bassSerreBaseVertex_def : 𝔸.bassSerreBaseVertex a = 𝔸.bassSerreVertexMk a .nil := (rfl)

/-- Eliminate a property over vertices of `𝔸.bassSerrePathGraph a` on `bassSerreVertexMk`. -/
@[elab_as_elim] theorem bassSerreVertex_induction_on {P : (𝔸.bassSerrePathGraph a).V → Prop}
    (x : (𝔸.bassSerrePathGraph a).V)
    (h : ∀ {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩), P (𝔸.bassSerreVertexMk a p)) : P x :=
  Quotient.ind (motive := fun r ↦ P ⟨x.vertex, r⟩) (fun p ↦ h p) x.coset

/-- Eliminate a property over darts of `𝔸.bassSerrePathGraph a` on `bassSerreDartMk`. -/
@[elab_as_elim] theorem bassSerreDart_induction_on {P : (𝔸.bassSerrePathGraph a).E → Prop}
    (d : (𝔸.bassSerrePathGraph a).E)
    (h : ∀ (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩), P (𝔸.bassSerreDartMk a e p)) : P d :=
  Quotient.ind (motive := fun r ↦ P ⟨d.dart, r⟩) (fun p ↦ h d.dart p) d.coset

/-- The source of a Bass–Serre dart `(e, [p] α_e(A_e))` is `(src e, [p] A_{src e})`. -/
@[simp, grind =] theorem bassSerreGraph_src_mk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.bassSerrePathGraph a).src (𝔸.bassSerreDartMk a e p) = 𝔸.bassSerreVertexMk a p := (rfl)

/-- Reversing `bassSerreDartMk a e p` yields the dart over `Γ.rev e` with path `p · e`. -/
theorem bassSerreGraph_rev_mk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.bassSerrePathGraph a).rev (𝔸.bassSerreDartMk a e p) =
      𝔸.bassSerreDartMk a (Γ.rev e) (p.cons (.dart ⟨e, rfl, (Γ.src_rev e).symm⟩)) := (rfl)

/-- The target of a Bass–Serre dart `(e, [p] α_e(A_e))` is `(tgt e, [p · e] A_{tgt e})`. -/
@[simp, grind =] theorem bassSerreGraph_tgt_mk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.bassSerrePathGraph a).tgt (𝔸.bassSerreDartMk a e p) =
      𝔸.bassSerreVertexMk a (p.cons (.dart (Γ.dart e))) := by
  rw [(𝔸.bassSerrePathGraph a).tgt_def, bassSerreGraph_rev_mk, bassSerreGraph_src_mk]
  exact congrArg (fun f : Γ.src e ⟶ Γ.tgt e ↦ 𝔸.bassSerreVertexMk a (p.cons (.dart f)))
    (revDartArrow_eq_dart e)

/-- Appending a vertex letter does not change the Bass–Serre vertex coset. -/
@[simp, grind =] theorem bassSerreVertexMk_cons_vertex {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (g : 𝔸.vertexGroup v) : 𝔸.bassSerreVertexMk a (p.cons (.vertex g)) = 𝔸.bassSerreVertexMk a p :=
  congrArg (BassSerrePathVertex.mk v) (Quotient.sound ⟨g, Subgroup.mem_top g, .refl _⟩)

/-- Concatenating with `Path.ofVertex g` does not change the Bass–Serre vertex coset. -/
@[grind =] theorem bassSerreVertexMk_comp_ofVertex {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (g : 𝔸.vertexGroup v) :
    𝔸.bassSerreVertexMk a (p.comp (Path.ofVertex g)) = 𝔸.bassSerreVertexMk a p := by
  rw [Path.comp_ofVertex, bassSerreVertexMk_cons_vertex]

/-- Every single-vertex path at `a` projects to the base vertex `bassSerreBaseVertex a`. -/
@[simp, grind =] theorem bassSerreVertexMk_ofVertex (g : 𝔸.vertexGroup a) :
    𝔸.bassSerreVertexMk a (Path.ofVertex g) = 𝔸.bassSerreBaseVertex a := by
  rw [← Quiver.Path.nil_comp (Path.ofVertex g), bassSerreVertexMk_comp_ofVertex,
    bassSerreBaseVertex_def]

/-- Appending an element of `α_e(A_e)` does not change the Bass–Serre dart coset. -/
@[simp, grind =] theorem bassSerreDartMk_cons_α (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    𝔸.bassSerreDartMk a e (p.cons (.vertex (𝔸.α e c))) = 𝔸.bassSerreDartMk a e p :=
  congrArg (BassSerrePathDart.mk e) (Quotient.sound ⟨𝔸.α e c, ⟨c, rfl⟩, .refl _⟩)

/-- Homotopic `𝔸`-paths from `a` to `v` represent the same vertex of `𝔸.bassSerrePathGraph a`. -/
theorem bassSerreVertexMk_congr {v : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨v⟩} (h : p.Homotopic q) :
    𝔸.bassSerreVertexMk a p = 𝔸.bassSerreVertexMk a q :=
  congrArg (BassSerrePathVertex.mk v)
    (Quotient.sound ⟨1, Subgroup.mem_top 1, h.trans (Path.Homotopic.one q).symm⟩)

/-- Homotopic `𝔸`-paths from `a` to `Γ.src e` represent the same dart of
`𝔸.bassSerrePathGraph a`. -/
theorem bassSerreDartMk_congr (e : Γ.E) {p q : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩} (h : p.Homotopic q) :
    𝔸.bassSerreDartMk a e p = 𝔸.bassSerreDartMk a e q :=
  congrArg (BassSerrePathDart.mk e)
    (Quotient.sound ⟨1, one_mem _, h.trans (Path.Homotopic.one q).symm⟩)

/-- Two `𝔸`-paths represent the same vertex of `𝔸.bassSerrePathGraph a` if and only if they end at
the same vertex `w` of `Γ` and differ on the right up to homotopy by an element of `A_w`. -/
theorem bassSerreVertexMk_eq_iff {v w : Γ.V} {p : 𝔸.Path ⟨a⟩ ⟨v⟩} {q : 𝔸.Path ⟨a⟩ ⟨w⟩} :
    𝔸.bassSerreVertexMk a p = 𝔸.bassSerreVertexMk a q ↔
      ∃ h : v = w, ∃ g : 𝔸.vertexGroup w,
        (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) h) p).Homotopic (q.cons (.vertex g)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨h, g, hg⟩ ↦ ?_⟩
  · have hv : v = w := congrArg BassSerrePathVertex.vertex heq; subst hv
    obtain ⟨g, -, hg⟩ := Quotient.exact (eq_of_heq (BassSerrePathVertex.mk.inj heq).2)
    exact ⟨rfl, g, hg⟩
  · subst h; dsimp [bassSerreVertexMk]; congr 1
    exact Quotient.sound ⟨g, Subgroup.mem_top g, hg⟩

/-- Two paths to the same vertex `v` define the same Bass–Serre vertex iff they differ by a
right vertex letter in `A_v` up to homotopy. -/
theorem bassSerreVertexMk_eq_iff_same {v : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨v⟩} :
    𝔸.bassSerreVertexMk a p = 𝔸.bassSerreVertexMk a q ↔
      ∃ g : 𝔸.vertexGroup v, p.Homotopic (q.cons (.vertex g)) := by
  rw [bassSerreVertexMk_eq_iff]; exact ⟨fun ⟨_, g, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨rfl, g, hg⟩⟩

/-- Two pairs `(e₁, p)` and `(e₂, q)` represent the same dart of `𝔸.bassSerrePathGraph a` if and
only if `e₁ = e₂` and `p` differs from `q` on the right up to homotopy by `𝔸.α e₂ c`
(`c ∈ A_{e₂}`). -/
theorem bassSerreDartMk_eq_iff {e₁ e₂ : Γ.E} {p : 𝔸.Path ⟨a⟩ ⟨Γ.src e₁⟩}
    {q : 𝔸.Path ⟨a⟩ ⟨Γ.src e₂⟩} :
    𝔸.bassSerreDartMk a e₁ p = 𝔸.bassSerreDartMk a e₂ q ↔
      ∃ h : e₁ = e₂, ∃ c : 𝔸.edgeGroup (Γ.toGeomEdge e₂),
        (cast (congrArg (fun d ↦ 𝔸.Path ⟨a⟩ ⟨Γ.src d⟩) h) p).Homotopic
          (q.cons (.vertex (𝔸.α e₂ c))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨h, c, hc⟩ ↦ ?_⟩
  · have he : e₁ = e₂ := congrArg BassSerrePathDart.dart heq; subst he
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Quotient.exact (eq_of_heq (BassSerrePathDart.mk.inj heq).2)
    exact ⟨rfl, c, hc⟩
  · subst h; dsimp [bassSerreDartMk]; congr 1; exact Quotient.sound ⟨𝔸.α e₁ c, ⟨c, rfl⟩, hc⟩

/-- Two paths to `src e` define the same Bass–Serre dart over `e` iff they differ by a right
letter in `α_e(A_e)` up to homotopy. -/
theorem bassSerreDartMk_eq_iff_same {e : Γ.E} {p q : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩} :
    𝔸.bassSerreDartMk a e p = 𝔸.bassSerreDartMk a e q ↔
      ∃ c : 𝔸.edgeGroup (Γ.toGeomEdge e), p.Homotopic (q.cons (.vertex (𝔸.α e c))) := by
  rw [bassSerreDartMk_eq_iff]; exact ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨rfl, c, hc⟩⟩

/-- Canonical Serre-graph projection `𝔸.bassSerrePathGraph a → Γ` sending `[p] A_v` to `v` and
`[p] α_e(A_e)` to `e`. -/
def bassSerrePathProj : (𝔸.bassSerrePathGraph a).Hom Γ := ⟨fun x ↦ x.vertex, fun d ↦ d.dart,
  fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The covering projection maps `bassSerreVertexMk a p` to the endpoint vertex `v`. -/
@[simp, grind =] theorem bassSerreProj_mapV_mk {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    (𝔸.bassSerrePathProj a).mapV (𝔸.bassSerreVertexMk a p) = v := (rfl)

/-- The covering projection maps the base vertex `bassSerreBaseVertex a` to `a`. -/
@[simp, grind =] theorem bassSerreProj_mapV_base :
    (𝔸.bassSerrePathProj a).mapV (𝔸.bassSerreBaseVertex a) = a := (rfl)

/-- The covering projection maps `bassSerreDartMk a e p` to the underlying dart `e`. -/
@[simp, grind =] theorem bassSerreProj_mapE_mk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.bassSerrePathProj a).mapE (𝔸.bassSerreDartMk a e p) = e := (rfl)

/-- Over a preconnected Serre graph `Γ`, `𝔸.bassSerrePathProj a` is surjective on vertices. -/
theorem bassSerreProj_mapV_surjective (hΓ : Γ.Preconnected) :
    Function.Surjective (𝔸.bassSerrePathProj a).mapV := fun v ↦
  let ⟨p⟩ := Γ.preconnected_iff.mp hΓ a v; ⟨𝔸.bassSerreVertexMk a (Path.ofGraphPath 𝔸 p), rfl⟩

/-- Over a preconnected Serre graph `Γ`, `𝔸.bassSerrePathProj a` is surjective on darts. -/
theorem bassSerreProj_mapE_surjective (hΓ : Γ.Preconnected) :
    Function.Surjective (𝔸.bassSerrePathProj a).mapE := fun e ↦
  let ⟨p⟩ := Γ.preconnected_iff.mp hΓ a (Γ.src e)
  ⟨𝔸.bassSerreDartMk a e (Path.ofGraphPath 𝔸 p), rfl⟩

end BassSerreConstruction

section BassSerreNormalTail
variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
  {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)

private noncomputable def normalTailOfVertex {a : Γ.V} (x : (𝔸.bassSerrePathGraph a).V) :
    NormalTail hS a x.vertex :=
  Quotient.liftOn x.coset (fun p ↦ (hS.toNormalWord p.reverse).2) (by
    rintro p₁ p₂ ⟨g, -, hg⟩; rw [← Path.comp_ofVertex] at hg
    have hrev : Path.Homotopic p₁.reverse ((Path.ofVertex g⁻¹).comp p₂.reverse) := by
      simpa only [Quiver.Path.reverse_comp, Path.reverse_ofVertex] using hg.reverse
    rw [hrev.toNormalWord_eq hS, hS.toNormalWord_comp_ofVertex]; rfl)

/-- Explicit equivalence between `(𝔸.bassSerrePathGraph a).V` and Higgins's normalized tails
`Σ v : Γ.V, NormalTail hS a v` for any normalized right-coset transversal family `hS`, sending
`[p] A_v` to `(hS.toNormalWord p.reverse).2` and `⟨v, t⟩` to `[t.1.toPath.reverse] A_v`. -/
noncomputable def bassSerreVertexEquivNormalTail (a : Γ.V) :
    (𝔸.bassSerrePathGraph a).V ≃ Σ v : Γ.V, NormalTail hS a v where
  toFun x := ⟨x.vertex, normalTailOfVertex hS x⟩
  invFun y := 𝔸.bassSerreVertexMk a y.2.1.toPath.reverse
  left_inv x := by
    induction x using bassSerreVertex_induction_on with | @h v p =>
    change 𝔸.bassSerreVertexMk a (hS.toNormalWord p.reverse).2.1.toPath.reverse =
      𝔸.bassSerreVertexMk a p
    rw [bassSerreVertexMk_eq_iff_same]
    let k := (hS.toNormalWord p.reverse).1; let t := (hS.toNormalWord p.reverse).2
    have hnf : Path.Homotopic ((Path.ofVertex k).comp t.1.toPath).reverse p :=
      (hS.toPath_toNormalWord_homotopic p.reverse).reverse.trans
        (by rw [Quiver.Path.reverse_reverse]; exact .refl _)
    rw [Quiver.Path.reverse_comp, Path.reverse_ofVertex, Path.comp_ofVertex] at hnf
    exact ⟨k, ((Path.Homotopic.one _).symm.trans
      (by rw [← inv_mul_cancel k]; exact (Path.Homotopic.mul _ k⁻¹ k).symm)).trans
      (hnf.cons (.vertex k))⟩
  right_inv := fun ⟨v, t⟩ ↦ by
    change (⟨v, (hS.toNormalWord t.1.toPath.reverse.reverse).2⟩ : Σ u : Γ.V, NormalTail hS a u) =
      ⟨v, t⟩
    rw [Quiver.Path.reverse_reverse]
    have hnf := hS.toNormalWord_toPath (1, t)
    rw [CosetNormalWord.toPath_mk, hS.toNormalWord_comp_ofVertex, hS.actVertex_one] at hnf
    exact congrArg (Sigma.mk v) (congrArg Prod.snd hnf)

/-- Forward evaluation of `bassSerreVertexEquivNormalTail` on `bassSerreVertexMk a p`. -/
@[simp, grind =] theorem bassSerreVertexEquivNormalTail_mk {a v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    𝔸.bassSerreVertexEquivNormalTail hS a (𝔸.bassSerreVertexMk a p) =
      ⟨v, (hS.toNormalWord p.reverse).2⟩ := (rfl)

/-- Inverse evaluation of `bassSerreVertexEquivNormalTail` on a normalized tail `⟨v, t⟩`. -/
@[simp, grind =] theorem bassSerreVertexEquivNormalTail_symm_apply {a v : Γ.V}
    (t : NormalTail hS a v) :
    (𝔸.bassSerreVertexEquivNormalTail hS a).symm ⟨v, t⟩ =
      𝔸.bassSerreVertexMk a t.1.toPath.reverse := (rfl)

end BassSerreNormalTail

section BassSerreTreeTheorem
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)

/-- Every Bass–Serre graph `𝔸.bassSerrePathGraph a` is unconditionally connected: every vertex
`[p] A_v` is joined to `bassSerreBaseVertex` by lifting the letters of `p`. -/
theorem bassSerreGraph_connected : (𝔸.bassSerrePathGraph a).Connected := by
  rw [(𝔸.bassSerrePathGraph a).connected_iff]
  refine ⟨⟨𝔸.bassSerreBaseVertex a⟩,
    (𝔸.bassSerrePathGraph a).preconnected_of_forall_nonempty_path
      (𝔸.bassSerreBaseVertex a) fun x ↦ ?_⟩
  induction x using bassSerreVertex_induction_on with | @h v p =>
  suffices ∀ {y : 𝔸.LetterVertex} (r : 𝔸.Path ⟨a⟩ y),
      Nonempty ((𝔸.bassSerrePathGraph a).Path (𝔸.bassSerreBaseVertex a)
        (𝔸.bassSerreVertexMk a (r : 𝔸.Path ⟨a⟩ ⟨y.as⟩))) from this p
  intro y r; induction r with
  | nil => exact ⟨.nil⟩
  | cons r l ih =>
    obtain ⟨P⟩ := ih; rcases l with @⟨b, g⟩ | @⟨b, c, f⟩
    · change Nonempty ((𝔸.bassSerrePathGraph a).Path _ (𝔸.bassSerreVertexMk a (r.cons (.vertex g))))
      rw [bassSerreVertexMk_cons_vertex]; exact ⟨P⟩
    · rcases f with ⟨e, rfl, rfl⟩
      have hf : (⟨e, rfl, rfl⟩ : Γ.src e ⟶ Γ.tgt e) = Γ.dart e := Subtype.ext (Γ.dart_val e).symm
      change Nonempty ((𝔸.bassSerrePathGraph a).Path _
        (𝔸.bassSerreVertexMk a ((r : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩).cons (.dart ⟨e, rfl, rfl⟩))))
      rw [hf, ← bassSerreGraph_tgt_mk]
      exact ⟨P.cons ((𝔸.bassSerrePathGraph a).dart (𝔸.bassSerreDartMk a e r))⟩

private noncomputable def normalTailLen (x : (𝔸.bassSerrePathGraph a).V) : ℕ :=
  (normalTailOfVertex 𝔸.isRightTransversal_defaultRightTransversal x).1.dartLength

private theorem normalTailLen_mk {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    normalTailLen 𝔸 a (𝔸.bassSerreVertexMk a p) =
      (𝔸.isRightTransversal_defaultRightTransversal.toNormalWord p.reverse).dartLength :=
  (CosetNormalWord.dartLength_def _).symm

private theorem toNormalWord_tgt_mk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.isRightTransversal_defaultRightTransversal.toNormalWord
        (p.cons (.dart (Γ.dart e))).reverse =
      𝔸.isRightTransversal_defaultRightTransversal.actDart (Quiver.reverse (Γ.dart e))
        (𝔸.isRightTransversal_defaultRightTransversal.toNormalWord p.reverse) := by
  rw [← Path.comp_ofDart, Quiver.Path.reverse_comp, Path.reverse_ofDart,
    IsRightTransversal.toNormalWord_comp_ofDart]

private noncomputable def parentDartAux {v : Γ.V} :
    RawTail 𝔸 a v → Option (𝔸.bassSerrePathGraph a).E
  | .nil => none
  | .cons e' s' t' => some (𝔸.bassSerreDartMk a e'.1
      (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) e'.2.1.symm) (RawTail.cons e' s' t').toPath.reverse))

private noncomputable def parentDart (x : (𝔸.bassSerrePathGraph a).V) :
    Option (𝔸.bassSerrePathGraph a).E :=
  parentDartAux 𝔸 a (normalTailOfVertex 𝔸.isRightTransversal_defaultRightTransversal x).1

private theorem actDart_cons_dartLength {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {e : Γ.E} {b' : Γ.V} (e' : Γ.src e ⟶ b')
    (s' : 𝔸.vertexGroup b') (t' : RawTail 𝔸 a b') (ht : (RawTail.cons e' s' t').IsNormal hS)
    (g : 𝔸.vertexGroup (Γ.src e)) :
    (e'.1 = e ∧ hS.cosetRep (Quiver.reverse (Γ.dart e)) g = 1 ∧
        (hS.actDart (Quiver.reverse (Γ.dart e)) (g, ⟨.cons e' s' t', ht⟩)).dartLength =
          t'.dartLength) ∨
      (hS.actDart (Quiver.reverse (Γ.dart e)) (g, ⟨.cons e' s' t', ht⟩)).dartLength =
        (RawTail.cons e' s' t').dartLength + 1 := by
  let f := Quiver.reverse (Γ.dart e)
  by_cases h : e'.1 = Γ.rev f.1 ∧ hS.cosetRep f g = 1
  · have he : e'.1 = e := by have := h.1; rwa [Γ.reverse_val, Γ.dart_val, Γ.rev_rev] at this
    obtain rfl : b' = Γ.tgt e := by rw [← e'.2.2, he]
    refine Or.inl ⟨he, h.2, by
      rw [hS.actDart_cons_pos f g e' s' t' ht h, CosetNormalWord.dartLength_mk]⟩
  · rw [hS.actDart_cons_neg f g e' s' t' ht h, CosetNormalWord.dartLength_mk,
      RawTail.dartLength_cons]
    exact Or.inr rfl

private theorem step_dart_dichotomy (D : (𝔸.bassSerrePathGraph a).E) :
    normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D) =
        normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D) + 1 ∨
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D) =
        normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D) + 1 := by
  induction D using bassSerreDart_induction_on with | h e p =>
  rw [bassSerreGraph_src_mk, bassSerreGraph_tgt_mk, normalTailLen_mk, normalTailLen_mk,
    toNormalWord_tgt_mk]
  set hS := 𝔸.isRightTransversal_defaultRightTransversal
  rcases hnf : hS.toNormalWord p.reverse with ⟨g, ⟨_ | @⟨_, b', e', s', t'⟩, ht⟩⟩
  · rw [hS.actDart_nil _ g ht, CosetNormalWord.dartLength_mk, CosetNormalWord.dartLength_mk]
    exact Or.inl rfl
  · rcases actDart_cons_dartLength 𝔸 a hS e' s' t' ht g with ⟨-, -, hdown⟩ | hup
    · exact Or.inr (congrArg (· + 1) hdown.symm)
    · exact Or.inl hup

private theorem some_eq_parentDart_of_len_lt (D : (𝔸.bassSerrePathGraph a).E)
    (hlt : normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D) <
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D)) :
    some D = parentDart 𝔸 a ((𝔸.bassSerrePathGraph a).src D) := by
  induction D using bassSerreDart_induction_on with | h e p =>
  rw [bassSerreGraph_src_mk, bassSerreGraph_tgt_mk, normalTailLen_mk, normalTailLen_mk,
    toNormalWord_tgt_mk] at hlt
  rw [bassSerreGraph_src_mk]
  change some (𝔸.bassSerreDartMk a e p) =
    parentDartAux 𝔸 a (𝔸.isRightTransversal_defaultRightTransversal.toNormalWord p.reverse).2.1
  set hS := 𝔸.isRightTransversal_defaultRightTransversal
  generalize hnf : hS.toNormalWord p.reverse = nw at hlt ⊢
  rcases nw with ⟨g, ⟨_ | @⟨_, b', e', s', t'⟩, ht⟩⟩
  · rw [hS.actDart_nil _ g ht, CosetNormalWord.dartLength_mk, CosetNormalWord.dartLength_mk] at hlt
    exact absurd hlt (by simp [RawTail.dartLength_cons, RawTail.dartLength_nil])
  · rcases actDart_cons_dartLength 𝔸 a hS e' s' t' ht g with ⟨he, hrep, -⟩ | hup
    · dsimp [parentDartAux]; congr 1
      rw [bassSerreDartMk_eq_iff]; refine ⟨he.symm, ?_⟩
      rcases e' with ⟨e₀, hs₀, rfl⟩; dsimp at he ⊢; subst he
      obtain rfl : hs₀ = rfl := Subsingleton.elim _ _
      obtain ⟨c₀, hc₀⟩ := (hS.cosetRep_eq_one_iff (Quiver.reverse (Γ.dart e₀)) g).mp hrep
      rw [𝔸.ωHom_reverse, 𝔸.αHom_dart] at hc₀
      have hgeom : Γ.toGeomEdge (Quiver.reverse (Γ.dart e₀)).1 = Γ.toGeomEdge e₀ := by
        rw [Γ.reverse_val, Γ.dart_val, Γ.toGeomEdge_rev]
      let c₁ : 𝔸.edgeGroup (Γ.toGeomEdge e₀) := MulEquiv.cast (M := 𝔸.edgeGroup) hgeom c₀
      have hg_eq : g = 𝔸.α e₀ c₁ := by
        simpa only [c₁, MulEquiv.cast_apply, cast_cast] using hc₀.symm
      refine ⟨c₁⁻¹, ?_⟩; simp only [cast_eq, map_inv]
      have hhom := (hS.toPath_toNormalWord_homotopic p.reverse).reverse
      rw [hnf, CosetNormalWord.toPath_mk, Quiver.Path.reverse_reverse, Quiver.Path.reverse_comp,
        Path.reverse_ofVertex, Path.comp_ofVertex, hg_eq] at hhom
      exact hhom.symm
    · simp only [hup, CosetNormalWord.dartLength_mk] at hlt; omega

private theorem unique_decreasing_dart {D₁ D₂ : (𝔸.bassSerrePathGraph a).E}
    (hsrc : (𝔸.bassSerrePathGraph a).src D₁ = (𝔸.bassSerrePathGraph a).src D₂)
    (h₁ : normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D₁) <
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D₁))
    (h₂ : normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D₂) <
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D₂)) : D₁ = D₂ :=
  Option.some.inj ((some_eq_parentDart_of_len_lt 𝔸 a D₁ h₁).trans
    (hsrc ▸ (some_eq_parentDart_of_len_lt 𝔸 a D₂ h₂).symm))

private theorem step_increasing_of_reduced {D₁ D₂ : (𝔸.bassSerrePathGraph a).E}
    (hinc : (𝔸.bassSerrePathGraph a).tgt D₁ = (𝔸.bassSerrePathGraph a).src D₂)
    (hne : D₂ ≠ (𝔸.bassSerrePathGraph a).rev D₁)
    (h₁ : normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D₁) <
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D₁)) :
    normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).src D₂) <
      normalTailLen 𝔸 a ((𝔸.bassSerrePathGraph a).tgt D₂) := by
  rcases step_dart_dichotomy 𝔸 a D₂ with hup | hdown
  · omega
  · exfalso; refine hne (unique_decreasing_dart 𝔸 a
      (by rw [← hinc, (𝔸.bassSerrePathGraph a).src_rev]) (by omega) ?_)
    rw [(𝔸.bassSerrePathGraph a).src_rev, (𝔸.bassSerrePathGraph a).tgt_rev]; exact h₁

private theorem end_len_gt_of_first_increasing :
    ∀ (n : ℕ) {x y z : (𝔸.bassSerrePathGraph a).V} (e : x ⟶ y)
      (P : (𝔸.bassSerrePathGraph a).Path y z),
      P.length = n → SerreGraph.Path.IsReduced (𝔸.bassSerrePathGraph a) (e.toPath.comp P) →
      normalTailLen 𝔸 a x < normalTailLen 𝔸 a y → normalTailLen 𝔸 a x < normalTailLen 𝔸 a z
  | 0, _, _, _, _, P, hlen, _, hxy => Quiver.Path.eq_of_length_zero P hlen ▸ hxy
  | n + 1, _, y, _, e, P, hlen, hred, hxy => by
    obtain ⟨w, f, P', rfl, hP'_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp P).mp (by omega)
    have hf_ne : f.1 ≠ (𝔸.bassSerrePathGraph a).rev e.1 :=
      ((SerreGraph.Path.isReduced_comp_iff (𝔸.bassSerrePathGraph a) e.toPath _).mp hred).2.2
        e.1 (by simp) f.1 (by rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath]; simp)
    have hyw : normalTailLen 𝔸 a y < normalTailLen 𝔸 a w := by
      simpa only [f.2.1, f.2.2] using step_increasing_of_reduced 𝔸 a (e.2.2.trans f.2.1.symm)
        hf_ne (by rwa [e.2.1, e.2.2])
    exact hxy.trans (end_len_gt_of_first_increasing n f P' (by omega)
      (hred.of_comp_right (𝔸.bassSerrePathGraph a)) hyw)

/-- Every Bass–Serre graph `𝔸.bassSerrePathGraph a` is unconditionally acyclic. -/
theorem bassSerreGraph_isAcyclic : (𝔸.bassSerrePathGraph a).IsAcyclic := by
  rw [(𝔸.bassSerrePathGraph a).isAcyclic_iff]
  suffices ∀ (n : ℕ) (u : (𝔸.bassSerrePathGraph a).V) (P : (𝔸.bassSerrePathGraph a).Path u u),
      P.length ≤ n → SerreGraph.Path.IsReduced (𝔸.bassSerrePathGraph a) P → P = .nil by
    intro u P hP; exact this P.length u P le_rfl hP
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u P hlen hred
    rcases eq_or_ne P.length 0 with h0 | hpos
    · exact Quiver.Path.eq_nil_of_length_zero P h0
    · exfalso
      obtain ⟨v, e, Q, rfl, hQ_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp P).mp hpos
      rcases step_dart_dichotomy 𝔸 a e.1 with hup | hdown
      · rw [e.2.1, e.2.2] at hup
        exact Nat.lt_irrefl _ (end_len_gt_of_first_increasing 𝔸 a Q.length e Q rfl hred (by omega))
      · rw [e.2.1, e.2.2] at hdown
        rcases eq_or_ne Q.length 0 with hQ0 | hQ_pos
        · obtain rfl := Quiver.Path.eq_of_length_zero Q hQ0; omega
        · obtain ⟨w, Q', f, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons Q).mp hQ_pos
          rcases step_dart_dichotomy 𝔸 a ((𝔸.bassSerrePathGraph a).rev f.1) with hf_up | hf_down
          · have hrev_red : SerreGraph.Path.IsReduced (𝔸.bassSerrePathGraph a)
                ((e.toPath.comp (Q'.cons f)).reverse) :=
              (SerreGraph.Path.isReduced_reverse (𝔸.bassSerrePathGraph a) _).mpr hred
            rw [Quiver.Path.reverse_comp, Quiver.Path.reverse, Quiver.Path.comp_assoc] at hrev_red
            rw [(𝔸.bassSerrePathGraph a).src_rev, (𝔸.bassSerrePathGraph a).tgt_rev,
              f.2.2, f.2.1] at hf_up
            exact Nat.lt_irrefl _ (end_len_gt_of_first_increasing 𝔸 a _ (Quiver.reverse f)
              (Q'.reverse.comp e.toPath.reverse) rfl hrev_red (by omega))
          · rw [(𝔸.bassSerrePathGraph a).src_rev, (𝔸.bassSerrePathGraph a).tgt_rev, f.2.2, f.2.1]
              at hf_down
            have he_eq_revf : e.1 = (𝔸.bassSerrePathGraph a).rev f.1 :=
              unique_decreasing_dart 𝔸 a
                (by rw [e.2.1, (𝔸.bassSerrePathGraph a).src_rev, f.2.2])
                (by rw [e.2.1, e.2.2]; omega)
                (by
                  rw [(𝔸.bassSerrePathGraph a).src_rev, (𝔸.bassSerrePathGraph a).tgt_rev,
                    f.2.2, f.2.1]
                  omega)
            obtain rfl : w = v := by
              rw [← f.2.1, ← (𝔸.bassSerrePathGraph a).tgt_rev, ← he_eq_revf, e.2.2]
            rcases eq_or_ne Q'.length 0 with hQ'0 | hQ'_pos
            · obtain rfl := Quiver.Path.eq_nil_of_length_zero Q' hQ'0
              exact ((SerreGraph.Path.isReduced_cons_cons (𝔸.bassSerrePathGraph a) .nil e f).mp
                hred).2 (by rw [he_eq_revf, (𝔸.bassSerrePathGraph a).rev_rev])
            · have hQ'_nil := ih Q'.length (by rw [Quiver.Path.length_cons] at hQ_len; omega) w Q'
                le_rfl ((hred.of_comp_right (𝔸.bassSerrePathGraph a)).of_cons
                  (𝔸.bassSerrePathGraph a))
              exact hQ'_pos (by simp [hQ'_nil])

/-- **The Bass–Serre Tree Theorem**: `𝔸.bassSerrePathGraph a` is unconditionally a Serre tree. -/
theorem bassSerreGraph_isTree : (𝔸.bassSerrePathGraph a).IsTree :=
  (𝔸.bassSerrePathGraph a).isTree_iff.mpr
    ⟨𝔸.bassSerreGraph_connected a, 𝔸.bassSerreGraph_isAcyclic a⟩

end BassSerreTreeTheorem

section BassSerreAction
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)

/-- Left action of `π₁(𝔸, a)` on right `H`-cosets of `𝔸`-paths from `a` to `b` by left path
concatenation `[r] • [p] H = [r.comp p] H`. -/
def smulCoset {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b)) (γ : π₁ 𝔸 a)
    (q : Quotient (𝔸.pathCosetSetoid a H)) : Quotient (𝔸.pathCosetSetoid a H) :=
  π₁.lift (fun r ↦ Quotient.liftOn q (fun p ↦ Quotient.mk (𝔸.pathCosetSetoid a H) (r.comp p))
    (by rintro p₁ p₂ ⟨g, hg, hp⟩; exact Quotient.sound ⟨g, hg, hp.comp_left r⟩))
    (by
      intro r₁ r₂ hr; induction q using Quotient.ind with | _ p =>
      exact Quotient.sound ⟨1, H.one_mem, (hr.comp_right p).trans (Path.Homotopic.one _).symm⟩) γ

/-- Action of `π₁.mk r` on a path coset is induced by left concatenation `r.comp p`. -/
@[simp] theorem smulCoset_mk {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b))
    (r : 𝔸.Path ⟨a⟩ ⟨a⟩) (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    𝔸.smulCoset a H (π₁.mk r) (Quotient.mk (𝔸.pathCosetSetoid a H) p) =
      Quotient.mk (𝔸.pathCosetSetoid a H) (r.comp p) := π₁.lift_mk _ _ r

/-- The identity of `π₁(𝔸, a)` acts trivially on path cosets. -/
@[simp] theorem smulCoset_one {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b))
    (q : Quotient (𝔸.pathCosetSetoid a H)) : 𝔸.smulCoset a H 1 q = q := by
  induction q using Quotient.ind; rw [← π₁.mk_nil, smulCoset_mk, Quiver.Path.nil_comp]

/-- Left action of `π₁(𝔸, a)` on path cosets is associative with multiplication. -/
@[simp] theorem smulCoset_mul {b : Γ.V} (H : Subgroup (𝔸.vertexGroup b))
    (γ₁ γ₂ : π₁ 𝔸 a) (q : Quotient (𝔸.pathCosetSetoid a H)) :
    𝔸.smulCoset a H (γ₁ * γ₂) q = 𝔸.smulCoset a H γ₁ (𝔸.smulCoset a H γ₂ q) := by
  induction γ₁ using π₁.induction_on; induction γ₂ using π₁.induction_on
  induction q using Quotient.ind
  rw [← π₁.mk_comp, smulCoset_mk, smulCoset_mk, smulCoset_mk, Quiver.Path.comp_assoc]

/-- Left action of `π₁(𝔸, a)` on `(𝔸.bassSerrePathGraph a).V` by
`[r] • [p] A_v = [r.comp p] A_v`. -/
instance instMulActionBassSerreVertex : MulAction (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).V :=
  show MulAction (π₁ 𝔸 a) (𝔸.BassSerrePathVertex a) from
  { smul := fun γ x ↦ ⟨x.vertex, 𝔸.smulCoset a ⊤ γ x.coset⟩
    one_smul := fun ⟨_, q⟩ ↦ congrArg (BassSerrePathVertex.mk _) (𝔸.smulCoset_one a ⊤ q)
    mul_smul := fun γ₁ γ₂ ⟨_, q⟩ ↦
      congrArg (BassSerrePathVertex.mk _) (𝔸.smulCoset_mul a ⊤ γ₁ γ₂ q) }

/-- Left action of `π₁(𝔸, a)` on `(𝔸.bassSerrePathGraph a).E` by
`[r] • [p] α_e(A_e) = [r.comp p]`. -/
instance instMulActionBassSerreDart : MulAction (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).E :=
  show MulAction (π₁ 𝔸 a) (𝔸.BassSerrePathDart a) from
  { smul := fun γ d ↦ ⟨d.dart, 𝔸.smulCoset a (𝔸.α d.dart).range γ d.coset⟩
    one_smul := fun ⟨e, q⟩ ↦ congrArg (BassSerrePathDart.mk e) (𝔸.smulCoset_one a _ q)
    mul_smul := fun γ₁ γ₂ ⟨e, q⟩ ↦ congrArg (BassSerrePathDart.mk e) (𝔸.smulCoset_mul a _ γ₁ γ₂ q) }

/-- Left action of `π₁.mk r` on a Bass–Serre vertex left-concatenates `r` to the path. -/
@[simp, grind =] theorem mk_smul_bassSerreVertexMk (r : 𝔸.Path ⟨a⟩ ⟨a⟩) {v : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) : π₁.mk r • 𝔸.bassSerreVertexMk a p = 𝔸.bassSerreVertexMk a (r.comp p) :=
  congrArg (BassSerrePathVertex.mk v) (𝔸.smulCoset_mk a ⊤ r p)

/-- Left action of `π₁.mk r` on a Bass–Serre dart left-concatenates `r` to the path. -/
@[simp, grind =] theorem mk_smul_bassSerreDartMk (r : 𝔸.Path ⟨a⟩ ⟨a⟩) (e : Γ.E)
    (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    π₁.mk r • 𝔸.bassSerreDartMk a e p = 𝔸.bassSerreDartMk a e (r.comp p) :=
  congrArg (BassSerrePathDart.mk e) (𝔸.smulCoset_mk a _ r p)

/-- The covering projection on vertices is invariant under the `π₁(𝔸, a)`-action. -/
@[simp, grind =] theorem bassSerreProj_mapV_smul (γ : π₁ 𝔸 a) (x : (𝔸.bassSerrePathGraph a).V) :
    (𝔸.bassSerrePathProj a).mapV (γ • x) = (𝔸.bassSerrePathProj a).mapV x := (rfl)

/-- The covering projection on darts is invariant under the `π₁(𝔸, a)`-action. -/
@[simp, grind =] theorem bassSerreProj_mapE_smul (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    (𝔸.bassSerrePathProj a).mapE (γ • d) = (𝔸.bassSerrePathProj a).mapE d := (rfl)

/-- The `π₁(𝔸, a)`-action on `bassSerrePathGraph` commutes with the source map. -/
@[simp, grind =] theorem bassSerreGraph_src_smul (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    (𝔸.bassSerrePathGraph a).src (γ • d) = γ • (𝔸.bassSerrePathGraph a).src d :=
  π₁.induction_on γ fun r ↦ bassSerreDart_induction_on 𝔸 a d fun e p ↦ by
    rw [mk_smul_bassSerreDartMk, bassSerreGraph_src_mk, bassSerreGraph_src_mk,
      mk_smul_bassSerreVertexMk]

/-- The `π₁(𝔸, a)`-action on `bassSerrePathGraph` commutes with dart reversal. -/
@[simp, grind =] theorem bassSerreGraph_rev_smul (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    (𝔸.bassSerrePathGraph a).rev (γ • d) = γ • (𝔸.bassSerrePathGraph a).rev d :=
  π₁.induction_on γ fun r ↦ bassSerreDart_induction_on 𝔸 a d fun e p ↦ by
    rw [mk_smul_bassSerreDartMk, bassSerreGraph_rev_mk, bassSerreGraph_rev_mk,
      mk_smul_bassSerreDartMk, Quiver.Path.comp_cons]

/-- The `π₁(𝔸, a)`-action on `bassSerrePathGraph` commutes with the target map. -/
@[simp, grind =] theorem bassSerreGraph_tgt_smul (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    (𝔸.bassSerrePathGraph a).tgt (γ • d) = γ • (𝔸.bassSerrePathGraph a).tgt d := by
  rw [(𝔸.bassSerrePathGraph a).tgt_def, bassSerreGraph_rev_smul, bassSerreGraph_src_smul,
    ← (𝔸.bassSerrePathGraph a).tgt_def]

/-- Canonical homomorphism `π₁(𝔸, a) →* (𝔸.bassSerrePathGraph a).Aut` for the Bass–Serre action. -/
def bassSerreToAut : π₁ 𝔸 a →* (𝔸.bassSerrePathGraph a).Aut where
  toFun γ := ⟨MulAction.toPerm γ, MulAction.toPerm γ, 𝔸.bassSerreGraph_src_smul a γ,
    fun d ↦ (𝔸.bassSerreGraph_rev_smul a γ d).symm⟩
  map_one' := by ext x <;> exact one_smul (π₁ 𝔸 a) x
  map_mul' γ₁ γ₂ := by ext x <;> exact mul_smul γ₁ γ₂ x

/-- The automorphism `bassSerreToAut a γ` acts on vertices by `γ • x`. -/
@[simp, grind =] theorem bassSerreToAut_smul_vertex (γ : π₁ 𝔸 a) (x : (𝔸.bassSerrePathGraph a).V) :
    𝔸.bassSerreToAut a γ • x = γ • x := (rfl)

/-- The automorphism `bassSerreToAut a γ` acts on darts by `γ • d`. -/
@[simp, grind =] theorem bassSerreToAut_smul_dart (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    𝔸.bassSerreToAut a γ • d = γ • d := (rfl)

/-- The dart permutation of `bassSerreToAut a γ` sends `d` to `γ • d`. -/
@[simp, grind =] theorem bassSerreToAut_equivE_apply (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    ((𝔸.bassSerreToAut a) γ).equivE d = γ • d := (rfl)

/-- The action of `π₁(𝔸, a)` on `𝔸.bassSerrePathGraph a` has no edge inversions. -/
theorem bassSerre_no_inversion (γ : π₁ 𝔸 a) (d : (𝔸.bassSerrePathGraph a).E) :
    γ • d ≠ (𝔸.bassSerrePathGraph a).rev d := fun h ↦
  Γ.rev_ne _ ((𝔸.bassSerreProj_mapE_smul a γ d).symm.trans
    ((congrArg (𝔸.bassSerrePathProj a).mapE h).trans ((𝔸.bassSerrePathProj a).map_rev d))).symm

/-- **The Bass–Serre `G`-Tree** `𝔸.bassSerreGTree a`: bundles `𝔸.bassSerrePathGraph a` with its tree
proof `𝔸.bassSerreGraph_isTree a` and inversion-free `π₁(𝔸, a)`-action `𝔸.bassSerreToAut a` as a
`TauCeti.GTree (π₁ 𝔸 a)`. -/
@[expose] def bassSerreGTree : GTree (π₁ 𝔸 a) where
  toSerreGraph := 𝔸.bassSerrePathGraph a
  isTree := 𝔸.bassSerreGraph_isTree a
  action := 𝔸.bassSerreToAut a
  action_smul_ne_rev γ d := by
    rw [bassSerreToAut_equivE_apply]; exact 𝔸.bassSerre_no_inversion a γ d

/-- The underlying Serre graph of `bassSerreGTree a` is `bassSerrePathGraph a`. -/
@[simp, grind =] theorem bassSerreGTree_toSerreGraph :
    (𝔸.bassSerreGTree a).toSerreGraph = 𝔸.bassSerrePathGraph a := (rfl)

/-- The group action of `bassSerreGTree a` is `bassSerreToAut a`. -/
@[simp, grind =] theorem bassSerreGTree_action :
    (𝔸.bassSerreGTree a).action = 𝔸.bassSerreToAut a := (rfl)

private theorem comp_homotopic_cons_iff {v : Γ.V} (r : 𝔸.Path ⟨a⟩ ⟨a⟩) (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (g : 𝔸.vertexGroup v) :
    Path.Homotopic (r.comp p) (p.cons (.vertex g)) ↔ π₁.vertexHom p g = π₁.mk r := by
  rw [π₁.vertexHom_apply, π₁.mk_eq_mk_iff, Path.comp_ofVertex]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have h₁ : Path.Homotopic r ((r.comp p).comp p.reverse) := by
      rw [Quiver.Path.comp_assoc]
      simpa only [Quiver.Path.comp_nil] using (Path.Homotopic.comp_reverse p).symm.comp_left r
    exact (h₁.trans (hg.comp_right p.reverse)).symm
  · have h₁ := hg.symm.comp_right p; rw [Quiver.Path.comp_assoc] at h₁
    exact h₁.trans (by simpa only [Quiver.Path.comp_nil] using
      (Path.Homotopic.reverse_comp p).comp_left (p.cons (.vertex g)))

/-- **Vertex Stabilizer Formula**: inside `π₁(𝔸, a)`, the stabilizer of `[p] A_v`
(`p : 𝔸.Path ⟨a⟩ ⟨v⟩`) is `(π₁.vertexHom p).range`. -/
theorem stabilizer_bassSerreVertexMk {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerreVertexMk a p) = (π₁.vertexHom p).range := by
  ext γ; induction γ using π₁.induction_on with | h r =>
  simp only [MulAction.mem_stabilizer_iff, mk_smul_bassSerreVertexMk, bassSerreVertexMk_eq_iff_same,
    MonoidHom.mem_range, comp_homotopic_cons_iff 𝔸 a]

/-- The stabilizer of the base vertex in `π₁(𝔸, a)` is the image of `A_a`. -/
@[simp] theorem stabilizer_bassSerreBaseVertex :
    MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerreBaseVertex a) =
      (π₁.vertexHom (.nil : 𝔸.Path ⟨a⟩ ⟨a⟩)).range := 𝔸.stabilizer_bassSerreVertexMk a .nil

/-- Canonical group isomorphism `A_v ≃* stabilizer (π₁ 𝔸 a) ([p] A_v)` via `π₁.vertexHom p`. -/
noncomputable def stabilizerVertexEquiv {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    𝔸.vertexGroup v ≃* MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerreVertexMk a p) :=
  (MonoidHom.ofInjective (π₁.vertexHom_injective p)).trans
    (MulEquiv.subgroupCongr (𝔸.stabilizer_bassSerreVertexMk a p).symm)

/-- Coercion of `stabilizerVertexEquiv a p g` to `π₁(𝔸, a)` equals `π₁.vertexHom p g`. -/
@[simp, grind =] theorem coe_stabilizerVertexEquiv_apply {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (g : 𝔸.vertexGroup v) : (𝔸.stabilizerVertexEquiv a p g : π₁ 𝔸 a) = π₁.vertexHom p g := (rfl)

/-- **Dart Stabilizer Formula**: inside `π₁(𝔸, a)`, the stabilizer of `[p] α_e(A_e)`
(`p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩`) is `(π₁.edgeHom e p).range`. -/
theorem stabilizer_bassSerreDartMk (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerreDartMk a e p) = (π₁.edgeHom e p).range := by
  ext γ; induction γ using π₁.induction_on with | h r =>
  simp only [MulAction.mem_stabilizer_iff, mk_smul_bassSerreDartMk, bassSerreDartMk_eq_iff_same,
    MonoidHom.mem_range, π₁.edgeHom_apply, comp_homotopic_cons_iff 𝔸 a]

/-- Canonical group isomorphism `A_e ≃* stabilizer (π₁ 𝔸 a) ([p] α_e(A_e))` via `π₁.edgeHom e p`. -/
noncomputable def stabilizerDartEquiv (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.edgeGroup (Γ.toGeomEdge e) ≃* MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerreDartMk a e p) :=
  (MonoidHom.ofInjective (π₁.edgeHom_injective e p)).trans
    (MulEquiv.subgroupCongr (𝔸.stabilizer_bassSerreDartMk a e p).symm)

/-- Coercion of `stabilizerDartEquiv a e p c` to `π₁(𝔸, a)` equals `π₁.edgeHom e p c`. -/
@[simp, grind =] theorem coe_stabilizerDartEquiv_apply (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    (𝔸.stabilizerDartEquiv a e p c : π₁ 𝔸 a) = π₁.edgeHom e p c := (rfl)

private theorem comp_reverse_comp_homotopic {v : Γ.V} (p q : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    Path.Homotopic ((q.comp p.reverse).comp p) q := by
  rw [Quiver.Path.comp_assoc]
  simpa only [Quiver.Path.comp_nil] using (Path.Homotopic.reverse_comp p).comp_left q

/-- Two vertices of `𝔸.bassSerrePathGraph a` lie in the same `π₁(𝔸, a)`-orbit if and only if they
project to the same vertex of `Γ`. -/
theorem orbit_bassSerreVertex_eq_iff (x y : (𝔸.bassSerrePathGraph a).V) :
    (∃ γ : π₁ 𝔸 a, γ • x = y) ↔
      (𝔸.bassSerrePathProj a).mapV x = (𝔸.bassSerrePathProj a).mapV y := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ 𝔸.bassSerreProj_mapV_smul a γ x, fun hproj ↦ ?_⟩
  induction x using bassSerreVertex_induction_on with | h p =>
  induction y using bassSerreVertex_induction_on with | h q =>
  rw [bassSerreProj_mapV_mk, bassSerreProj_mapV_mk] at hproj; subst hproj
  exact ⟨π₁.mk (q.comp p.reverse), (𝔸.mk_smul_bassSerreVertexMk a _ p).trans
    (𝔸.bassSerreVertexMk_congr a (comp_reverse_comp_homotopic 𝔸 a p q))⟩

/-- Two darts of `𝔸.bassSerrePathGraph a` lie in the same `π₁(𝔸, a)`-orbit if and only if they
project to the same dart of `Γ`. -/
theorem orbit_bassSerreDart_eq_iff (d₁ d₂ : (𝔸.bassSerrePathGraph a).E) :
    (∃ γ : π₁ 𝔸 a, γ • d₁ = d₂) ↔
      (𝔸.bassSerrePathProj a).mapE d₁ = (𝔸.bassSerrePathProj a).mapE d₂ := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ 𝔸.bassSerreProj_mapE_smul a γ d₁, fun hproj ↦ ?_⟩
  induction d₁ using bassSerreDart_induction_on with | h e₁ p =>
  induction d₂ using bassSerreDart_induction_on with | h e₂ q =>
  rw [bassSerreProj_mapE_mk, bassSerreProj_mapE_mk] at hproj; subst hproj
  exact ⟨π₁.mk (q.comp p.reverse), (𝔸.mk_smul_bassSerreDartMk a _ e₁ p).trans
    (𝔸.bassSerreDartMk_congr a e₁ (comp_reverse_comp_homotopic 𝔸 a p q))⟩

end BassSerreAction

namespace π₁
section FiniteSubgroups
variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}

/-- **Serre's Finite Subgroup Theorem for Graphs of Groups**: every finite subgroup
`H ≤ π₁(𝔸, a)` is contained in `(π₁.vertexHom p).range` for some vertex `v : Γ.V` and `𝔸`-path
`p : 𝔸.Path ⟨a⟩ ⟨v⟩`. -/
theorem exists_le_range_vertexHom_of_finite (H : Subgroup (π₁ 𝔸 a)) [Finite H] :
    ∃ (v : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨v⟩), H ≤ (vertexHom p).range := by
  let ρ : H →* (𝔸.bassSerrePathGraph a).Aut := (𝔸.bassSerreToAut a).comp H.subtype
  obtain ⟨x, hx⟩ := (𝔸.bassSerreGraph_isTree a).exists_fixed_vertex_of_finite ρ
    fun h d ↦ 𝔸.bassSerre_no_inversion a h.1 d
  induction x using bassSerreVertex_induction_on with | @h v p =>
  exact ⟨v, p, fun γ hγ ↦ by
    rw [← 𝔸.stabilizer_bassSerreVertexMk a p, MulAction.mem_stabilizer_iff]; exact hx ⟨γ, hγ⟩⟩

/-- Every finite subgroup `H ≤ π₁(𝔸, a)` embeds injectively into some vertex group `A_v`. -/
theorem exists_injective_to_vertexGroup_of_finite (H : Subgroup (π₁ 𝔸 a)) [Finite H] :
    ∃ (v : Γ.V) (φ : H →* 𝔸.vertexGroup v), Function.Injective φ :=
  let ⟨v, p, hle⟩ := exists_le_range_vertexHom_of_finite H
  let e := MonoidHom.ofInjective (vertexHom_injective p)
  ⟨v, e.symm.toMonoidHom.comp (Subgroup.inclusion hle),
    e.symm.injective.comp (Subgroup.inclusion_injective hle)⟩

/-- **Characterization of Finite-Order Elements in `π₁(𝔸, a)`**: `γ : π₁(𝔸, a)` has finite order
if and only if `γ = π₁.vertexHom p g` for some `v : Γ.V`, `p : 𝔸.Path ⟨a⟩ ⟨v⟩`, and finite-order
`g : 𝔸.vertexGroup v`. -/
theorem isOfFinOrder_iff {γ : π₁ 𝔸 a} :
    IsOfFinOrder γ ↔
      ∃ (v : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (g : 𝔸.vertexGroup v),
        IsOfFinOrder g ∧ vertexHom p g = γ := by
  refine ⟨fun hγ ↦ ?_, fun ⟨_, p, g, hg, h⟩ ↦ h ▸ (vertexHom p).isOfFinOrder hg⟩
  have : Finite (Subgroup.zpowers γ) := Finite.of_equiv _ (finEquivZPowers hγ)
  obtain ⟨v, p, hle⟩ := exists_le_range_vertexHom_of_finite (Subgroup.zpowers γ)
  obtain ⟨g, hg⟩ := hle (Subgroup.mem_zpowers γ)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hγ
  exact ⟨v, p, g, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, vertexHom_injective p
    (by rw [map_pow, map_one, hg, hpow])⟩, hg⟩

/-- If every vertex group `A_v` is `IsMulTorsionFree`, then `π₁(𝔸, a)` is `IsMulTorsionFree`. -/
theorem isMulTorsionFree_of_vertexGroup [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)] :
    IsMulTorsionFree (π₁ 𝔸 a) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hne hfin ↦
    let ⟨_, _, _, hg, hγ⟩ := isOfFinOrder_iff.mp hfin
    hne (by rw [← hγ, hg.eq_one', map_one])

end FiniteSubgroups
end π₁

namespace π₁Tree
section SpanningTreeFiniteSubgroups
variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- Over any spanning tree `T` of `Γ`, each canonical vertex-group homomorphism
`π₁Tree.of T.darts v : A_v →* π₁(𝔸, T.darts)` is injective. -/
theorem of_darts_injective (T : Γ.SpanningTree) (v : Γ.V) :
    Function.Injective (of (𝔸 := 𝔸) T.darts v) := fun g₁ g₂ h ↦
  π₁.vertexHom_injective (.nil : 𝔸.Path ⟨v⟩ ⟨v⟩) (by
    rw [← T.π₁Equivπ₁Tree_symm_of_base v 𝔸 g₁, ← T.π₁Equivπ₁Tree_symm_of_base v 𝔸 g₂, h])

/-- **Serre's Finite Subgroup Theorem (Spanning-Tree Presentation)**: over any spanning tree `T`
of `Γ`, every finite subgroup `H ≤ π₁(𝔸, T.darts)` is conjugate into `(π₁Tree.of T.darts v).range`
for some vertex `v : Γ.V`. -/
theorem exists_conj_le_range_of_of_finite (T : Γ.SpanningTree)
    (H : Subgroup (π₁Tree 𝔸 T.darts)) [Finite H] :
    ∃ (v : Γ.V) (x : π₁Tree 𝔸 T.darts), ∀ h ∈ H, x * h * x⁻¹ ∈ (of T.darts v).range := by
  obtain ⟨a⟩ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1
  let e := T.π₁Equivπ₁Tree a 𝔸
  let H₀ : Subgroup (π₁ 𝔸 a) := H.comap e.toMonoidHom
  have : Finite H₀ := Finite.of_injective (fun z : H₀ ↦ (⟨e z.1, z.2⟩ : H)) fun _ _ hz ↦
    Subtype.ext (e.injective (congrArg Subtype.val hz))
  obtain ⟨v, p, hle⟩ := π₁.exists_le_range_vertexHom_of_finite H₀
  refine ⟨v, (p.toπ₁Tree T.darts)⁻¹, fun h hh ↦ ?_⟩
  have hmem : e.symm h ∈ H₀ := Subgroup.mem_comap.mpr
    (by simpa only [MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using hh)
  obtain ⟨g, hg⟩ := hle hmem
  have hh_eq : p.toπ₁Tree T.darts * of T.darts v g * (p.toπ₁Tree T.darts)⁻¹ = h := by
    rw [← T.π₁Equivπ₁Tree_vertexHom a 𝔸 p g, hg]; exact e.apply_symm_apply h
  exact ⟨g, by rw [← hh_eq]; simp [mul_assoc]⟩

/-- **Characterization of Finite-Order Elements in `π₁(𝔸, T.darts)`**: over any spanning tree `T`
of `Γ`, an element `γ : π₁(𝔸, T.darts)` has finite order if and only if `γ` is conjugate to
`π₁Tree.of T.darts v g` for some vertex `v : Γ.V` and finite-order element `g : 𝔸.vertexGroup v`. -/
theorem isOfFinOrder_iff (T : Γ.SpanningTree) {γ : π₁Tree 𝔸 T.darts} :
    IsOfFinOrder γ ↔
      ∃ (v : Γ.V) (g : 𝔸.vertexGroup v), IsOfFinOrder g ∧ IsConj (of T.darts v g) γ := by
  refine ⟨fun hγ ↦ ?_, fun ⟨v, g, hg, hconj⟩ ↦ hconj.isOfFinOrder ((of T.darts v).isOfFinOrder hg)⟩
  obtain ⟨a⟩ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1
  let e := T.π₁Equivπ₁Tree a 𝔸
  obtain ⟨v, p, g, hg, hvp⟩ := π₁.isOfFinOrder_iff.mp (e.symm.toMonoidHom.isOfFinOrder hγ)
  have hγ_eq : p.toπ₁Tree T.darts * of T.darts v g * (p.toπ₁Tree T.darts)⁻¹ = γ := by
    rw [← T.π₁Equivπ₁Tree_vertexHom a 𝔸 p g, hvp]; exact e.apply_symm_apply γ
  exact ⟨v, g, hg, isConj_iff.mpr ⟨p.toπ₁Tree T.darts, hγ_eq⟩⟩

/-- Over any spanning tree `T` of `Γ`, if every vertex group `A_v` is `IsMulTorsionFree`, then
`π₁(𝔸, T.darts)` is `IsMulTorsionFree`. -/
theorem isMulTorsionFree_of_vertexGroup (T : Γ.SpanningTree)
    [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)] :
    IsMulTorsionFree (π₁Tree 𝔸 T.darts) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hne hfin ↦ by
    obtain ⟨_, _, hg, hconj⟩ := (isOfFinOrder_iff T).mp hfin
    rw [hg.eq_one', map_one, isConj_iff] at hconj
    obtain ⟨_, hc⟩ := hconj; exact hne (by simpa using hc.symm)

end SpanningTreeFiniteSubgroups
end π₁Tree

section Witnesses
private def unitToPermHom : PUnit →* Equiv.Perm Bool := 1

private theorem unitToPermHom_injective : Function.Injective unitToPermHom := fun ⟨⟩ ⟨⟩ _ ↦ rfl

/-- Domain-authentic positive witness: for `Perm Bool ∗ Perm Bool` over `SerreGraph.segment`
(with `[Nontrivial]` vertex groups `Equiv.Perm Bool`), `bassSerrePathGraph` is a tree with two
distinct nontrivial finite vertex-stabilizer subgroups in `π₁`. -/
theorem exists_nontrivial_bassSerreTree_finite_stabilizers :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} SerreGraph.segment) (a : SerreGraph.segment.V)
      (_ : ∀ v, Nontrivial (𝔸.vertexGroup v)) (H₁ H₂ : Subgroup (π₁ 𝔸 a)),
      (𝔸.bassSerrePathGraph a).IsTree ∧ Finite H₁ ∧ Finite H₂ ∧
      Nontrivial H₁ ∧ Nontrivial H₂ ∧ H₁ ≠ H₂ := by
  let 𝔸 := segment unitToPermHom unitToPermHom unitToPermHom_injective unitToPermHom_injective
  let e₀ : SerreGraph.segment.E := false
  let g_nt : Equiv.Perm Bool := Equiv.swap false true
  have hg_ne : g_nt ≠ 1 := fun h ↦ by have := Equiv.congr_fun h false; simp [g_nt] at this
  have hnt_perm : Nontrivial (Equiv.Perm Bool) := ⟨g_nt, 1, hg_ne⟩
  have hnt : ∀ v : SerreGraph.segment.V, Nontrivial (𝔸.vertexGroup v) := fun v ↦ by
    cases v <;> exact hnt_perm
  let p₀ : 𝔸.Path ⟨SerreGraph.segment.src e₀⟩ ⟨SerreGraph.segment.src e₀⟩ := .nil
  let p₁ := Path.ofDart (𝔸 := 𝔸) (SerreGraph.segment.dart e₀)
  let H₁ := (π₁.vertexHom p₀).range; let H₂ := (π₁.vertexHom p₁).range
  have hfin₁ : Finite H₁ :=
    Finite.of_equiv (Equiv.Perm Bool) (MonoidHom.ofInjective (π₁.vertexHom_injective p₀)).toEquiv
  have hfin₂ : Finite H₂ :=
    Finite.of_equiv (Equiv.Perm Bool) (MonoidHom.ofInjective (π₁.vertexHom_injective p₁)).toEquiv
  have hnt₁ : Nontrivial H₁ :=
    ⟨⟨1, H₁.one_mem⟩, ⟨π₁.vertexHom p₀ g_nt, ⟨g_nt, rfl⟩⟩, fun h ↦ hg_ne
      (π₁.vertexHom_injective p₀ ((congrArg Subtype.val h).symm.trans (map_one _).symm))⟩
  have hnt₂ : Nontrivial H₂ :=
    ⟨⟨1, H₂.one_mem⟩, ⟨π₁.vertexHom p₁ g_nt, ⟨g_nt, rfl⟩⟩, fun h ↦ hg_ne
      (π₁.vertexHom_injective p₁ ((congrArg Subtype.val h).symm.trans (map_one _).symm))⟩
  have hne12 : H₁ ≠ H₂ := fun heq ↦ by
    have hinf : H₁ ⊓ H₂ = (π₁.edgeHom e₀ p₀).range := by
      have := π₁.inf_range_vertexHom_dart (𝔸 := 𝔸) e₀; rwa [← π₁.edgeHom_def] at this
    rw [heq, inf_idem] at hinf
    obtain ⟨c, hc⟩ : π₁.vertexHom p₁ g_nt ∈ (π₁.edgeHom e₀ p₀).range := hinf ▸ ⟨g_nt, rfl⟩
    have hc1 : c = 1 := by cases (c : PUnit); rfl
    rw [hc1, map_one] at hc
    exact hg_ne (π₁.vertexHom_injective p₁ (hc.symm.trans (map_one _).symm))
  exact ⟨𝔸, _, hnt, H₁, H₂, 𝔸.bassSerreGraph_isTree _, hfin₁, hfin₂, hnt₁, hnt₂, hne12⟩

/-- Domain-authentic torsion-free witness: for the HNN extension `ℤ ∗_ℤ` (`BS(1, 1) ≅ ℤ²`) over
`SerreGraph.rose Unit` with `[Nontrivial]` vertex group `Multiplicative ℤ`, `π₁` is nontrivial and
`IsMulTorsionFree` even though the underlying graph `SerreGraph.rose Unit` is not a tree. -/
theorem exists_nontrivial_torsionFree_loop :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit)) (a : (SerreGraph.rose Unit).V),
      Nontrivial (𝔸.vertexGroup a) ∧ ¬ (SerreGraph.rose Unit).IsTree ∧
      (𝔸.bassSerrePathGraph a).IsTree ∧ Nontrivial (π₁ 𝔸 a) ∧ IsMulTorsionFree (π₁ 𝔸 a) := by
  let 𝔸 := loop (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id _)
    Function.injective_id Function.injective_id
  let a : (SerreGraph.rose Unit).V := PUnit.unit
  have hnt_v : Nontrivial (𝔸.vertexGroup a) :=
    ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ), fun h ↦ by
      have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega⟩
  have : ∀ v : (SerreGraph.rose Unit).V, IsMulTorsionFree (𝔸.vertexGroup v) :=
    fun _ ↦ inferInstanceAs (IsMulTorsionFree (Multiplicative ℤ))
  exact ⟨𝔸, a, hnt_v, SerreGraph.rose_not_isTree (), 𝔸.bassSerreGraph_isTree a,
    Function.Injective.nontrivial (π₁.vertexHom_injective (.nil : 𝔸.Path ⟨a⟩ ⟨a⟩)),
    π₁.isMulTorsionFree_of_vertexGroup (𝔸 := 𝔸) (a := a)⟩

end Witnesses
end GraphOfGroups
end TauCeti
