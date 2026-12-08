module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Integral Flow Lattices of Finite Simple Graphs

This module develops the integral flow lattice $\mathcal{F}(G)$ of a finite simple graph $G$
equipped with its canonical Euclidean bilinear pairing, proves acyclicity vanishing and
simple-cycle spanning of integer flows, establishes simple-cycle indecomposability under
orthogonal direct-sum splittings $\mathcal{F}(G) = L_0 \oplus_\perp L_1$, and defines extension
by zero and flow submodules for subgraphs $H \le G$.

## Main declarations

* `SimpleGraph.signedBoundary`, `SimpleGraph.signedBoundary_apply`, `SimpleGraph.flowSpace`,
  `SimpleGraph.flowSpace_def`, `SimpleGraph.mem_flowSpace_iff`,
  `SimpleGraph.mem_flowSpace_iff_forall_sum_eq_zero`:
  cellular `ℤ`-incidence boundary map and integral flow submodule $\mathcal{F}(G) \le
  \mathbb{Z}^{E(G)}$.
* `SimpleGraph.edgeBilin`, `SimpleGraph.edgeBilin_apply`, `SimpleGraph.edgeBilin_symm`,
  `SimpleGraph.flowSpace_anisotropic`, `SimpleGraph.SimpleCycle.mem_flowSpace_cycleSignedBoundary`,
  `SimpleGraph.SimpleCycle.toFlow`, `SimpleGraph.SimpleCycle.toFlow_apply`,
  `SimpleGraph.SimpleCycle.toFlow_ne_zero`, `SimpleGraph.SimpleCycle.edgeBilin_toFlow_self`:
  canonical Euclidean `ℤ`-bilinear pairing on edge 1-chains, strict positivity on nonzero flows, and
  simple-cycle flow vectors.
* `SimpleGraph.flowSupportGraph`, `SimpleGraph.flowSpace_eq_bot_of_isAcyclic`,
  `SimpleGraph.mem_span_toFlow_of_mem_flowSpace`, `SimpleGraph.span_toFlow_eq_flowSpace`:
  acyclicity vanishing and `ℤ`-spanning of $\mathcal{F}(G)$ by simple-cycle flows.
* `SimpleGraph.IsOrthogonalFlowSplit`, `SimpleGraph.isOrthogonalFlowSplit_iff`,
  `SimpleGraph.IsOrthogonalFlowSplit.toFlow_mem_or_mem`:
  orthogonal direct-sum splittings $\mathcal{F}(G) = L_0 \oplus_\perp L_1$ and simple-cycle
  indecomposability (`γ.toFlow ∈ L₀ ∨ γ.toFlow ∈ L₁`).
* `SimpleGraph.extendFlowOfLE`, `SimpleGraph.extendFlowOfLE_mem_flowSpace`,
  `SimpleGraph.edgeBilin_extendFlowOfLE`, `SimpleGraph.subgraphFlowSubmodule`,
  `SimpleGraph.subgraphFlowSubmodule_le_flowSpace`, `SimpleGraph.mem_subgraphFlowSubmodule_iff`:
  extension by zero of edge 1-chains from a subgraph $H \le G$ and the resulting flow submodule
  of $\mathcal{F}(G)$.
-/

@[expose] public section

namespace SimpleGraph

open scoped BigOperators

/-! ### 1. Signed Incidence Boundary, Integral Flow Space, and Euclidean Pairing -/

section FlowDefinitions

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cellular 1-boundary `ℤ`-linear map $\partial_1 : \mathbb{Z}^{E(G)} \to \mathbb{Z}^V$ sending
an integer 1-chain $f : E(G) \to \mathbb{Z}$ (with each edge $\{a, b\}$ oriented from $\min(a, b)$
to $\max(a, b)$) to $(\partial_1 f)(v) = \sum_{e \in E(G)} \partial_1(e)_v \, f(e)$. -/
def signedBoundary : (G.edgeFinset → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun f v := ∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * f e
  map_add' f g := by
    ext v
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring

lemma signedBoundary_def (f : G.edgeFinset → ℤ) (v : V) :
    G.signedBoundary f v = ∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * f e := rfl

@[simp, grind =]
lemma signedBoundary_apply (f : G.edgeFinset → ℤ) (v : V) :
    G.signedBoundary f v = ∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * f e := rfl

/-- The *integral flow space* (first cellular cycle group) $\mathcal{F}(G) = \ker \partial_1 \le
\mathbb{Z}^{E(G)}$ of a finite simple graph $G$. -/
def flowSpace : Submodule ℤ (G.edgeFinset → ℤ) :=
  LinearMap.ker G.signedBoundary

lemma flowSpace_def : G.flowSpace = LinearMap.ker G.signedBoundary := rfl

@[simp, grind =]
lemma mem_flowSpace_iff (f : G.edgeFinset → ℤ) :
    f ∈ G.flowSpace ↔ G.signedBoundary f = 0 := Iff.rfl

lemma mem_flowSpace_iff_forall_sum_eq_zero (f : G.edgeFinset → ℤ) :
    f ∈ G.flowSpace ↔ ∀ v : V, ∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * f e = 0 := by
  simp [mem_flowSpace_iff, funext_iff]

/-- Standard Euclidean `ℤ`-bilinear dot-product pairing on edge 1-chains $\mathbb{Z}^{E(G)}$:
$\langle f, g \rangle = \sum_{e \in E(G)} f(e) \, g(e)$. -/
def edgeBilin : LinearMap.BilinForm ℤ (G.edgeFinset → ℤ) :=
  LinearMap.mk₂ ℤ (fun f g ↦ ∑ e : G.edgeFinset, f e * g e)
    (fun f₁ f₂ g ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun f g₁ g₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

omit [LinearOrder V] in
lemma edgeBilin_def (f g : G.edgeFinset → ℤ) :
    G.edgeBilin f g = ∑ e : G.edgeFinset, f e * g e := rfl

omit [LinearOrder V] in
@[grind =]
lemma edgeBilin_apply (f g : G.edgeFinset → ℤ) :
    G.edgeBilin f g = ∑ e : G.edgeFinset, f e * g e := rfl

omit [LinearOrder V] in
lemma edgeBilin_symm : G.edgeBilin.IsSymm :=
  ⟨fun f g ↦ Finset.sum_congr rfl fun e _ ↦ mul_comm (f e) (g e)⟩

omit [LinearOrder V] in
lemma edgeBilin_self_nonneg (f : G.edgeFinset → ℤ) : 0 ≤ G.edgeBilin f f :=
  Finset.sum_nonneg fun e _ ↦ mul_self_nonneg (f e)

omit [LinearOrder V] in
@[simp, grind =]
lemma edgeBilin_self_eq_zero_iff (f : G.edgeFinset → ℤ) :
    G.edgeBilin f f = 0 ↔ f = 0 := by
  rw [edgeBilin_apply, Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ mul_self_nonneg (f e))]
  simp [funext_iff]

omit [LinearOrder V] in
lemma edgeBilin_self_pos_of_ne_zero {f : G.edgeFinset → ℤ} (hf : f ≠ 0) :
    0 < G.edgeBilin f f :=
  lt_of_le_of_ne (G.edgeBilin_self_nonneg f)
    (Ne.symm ((G.edgeBilin_self_eq_zero_iff f).not.mpr hf))

omit [LinearOrder V] in
/-- Every vector in `flowSpace G` with zero Euclidean self-pairing is `0`. -/
theorem flowSpace_anisotropic {f : G.edgeFinset → ℤ} (hf : G.edgeBilin f f = 0) : f = 0 :=
  (G.edgeBilin_self_eq_zero_iff f).mp hf

variable {G}

/-- Restricting `cycleSignedBoundary γ` to `G.edgeFinset` yields an integer flow in
`G.flowSpace`. -/
theorem SimpleCycle.mem_flowSpace_cycleSignedBoundary (γ : SimpleCycle G) :
    (fun e : G.edgeFinset ↦ cycleSignedBoundary γ e.1) ∈ G.flowSpace := by
  rw [G.mem_flowSpace_iff_forall_sum_eq_zero]
  intro v
  have hsub : γ.edges ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
  have hsum : (∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * cycleSignedBoundary γ e.1) =
      ∑ e ∈ G.edgeFinset, vertexIncidenceSign v e * cycleSignedBoundary γ e :=
    Finset.sum_attach G.edgeFinset (fun e ↦ vertexIncidenceSign v e * cycleSignedBoundary γ e)
  rw [hsum]
  exact sum_cycleSignedBoundary_incident_eq_zero_of_subset γ hsub v

/-- Canonical integer flow vector $c_\gamma \in \mathbb{Z}^{E(G)}$ of an unoriented simple cycle
$\gamma$, taking values in $\{-1, 0, +1\}$. -/
noncomputable def SimpleCycle.toFlow (γ : SimpleCycle G) : G.edgeFinset → ℤ :=
  fun e ↦ cycleSignedBoundary γ e.1

lemma SimpleCycle.toFlow_def (γ : SimpleCycle G) (e : G.edgeFinset) :
    γ.toFlow e = cycleSignedBoundary γ e.1 := rfl

@[simp, grind =]
lemma SimpleCycle.toFlow_apply (γ : SimpleCycle G) (e : G.edgeFinset) :
    γ.toFlow e = cycleSignedBoundary γ e.1 := rfl

lemma SimpleCycle.toFlow_mem_flowSpace (γ : SimpleCycle G) : γ.toFlow ∈ G.flowSpace :=
  γ.mem_flowSpace_cycleSignedBoundary

lemma SimpleCycle.abs_toFlow_le_one (γ : SimpleCycle G) (e : G.edgeFinset) :
    |γ.toFlow e| ≤ 1 :=
  abs_cycleSignedBoundary_le_one γ e.1

@[grind =]
lemma SimpleCycle.toFlow_ne_zero_iff (γ : SimpleCycle G) (e : G.edgeFinset) :
    γ.toFlow e ≠ 0 ↔ e.1 ∈ γ.edges :=
  cycleSignedBoundary_ne_zero_iff γ e.1

lemma SimpleCycle.toFlow_eq_zero_iff (γ : SimpleCycle G) (e : G.edgeFinset) :
    γ.toFlow e = 0 ↔ e.1 ∉ γ.edges :=
  not_ne_iff.symm.trans (γ.toFlow_ne_zero_iff e).not

lemma SimpleCycle.toFlow_mul_self (γ : SimpleCycle G) (e : G.edgeFinset) :
    γ.toFlow e * γ.toFlow e = if e.1 ∈ γ.edges then 1 else 0 := by
  classical
  rw [toFlow_apply, cycleSignedBoundary_mul_eq]
  by_cases he : e.1 ∈ γ.edges
  · have hal : AreAlignedInCycle γ e.1 e.1 := (areAlignedInCycle_self_iff γ e.1).mpr he
    simp only [he, and_self, ite_true, hal]
  · simp [he]

@[simp]
lemma SimpleCycle.edgeBilin_toFlow_self (γ : SimpleCycle G) :
    G.edgeBilin γ.toFlow γ.toFlow = γ.length := by
  have hsub : γ.edges ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
  rw [edgeBilin_apply]
  simp_rw [γ.toFlow_mul_self]
  have hsum : (∑ e : G.edgeFinset, if e.1 ∈ γ.edges then (1 : ℤ) else 0) =
      ∑ e ∈ G.edgeFinset, if e ∈ γ.edges then (1 : ℤ) else 0 :=
    Finset.sum_attach G.edgeFinset (fun e ↦ if e ∈ γ.edges then (1 : ℤ) else 0)
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    SimpleCycle.length_def]

lemma SimpleCycle.toFlow_ne_zero (γ : SimpleCycle G) : γ.toFlow ≠ 0 := by
  intro h0
  have hlen : (γ.length : ℤ) = 0 := by
    rw [← γ.edgeBilin_toFlow_self, h0, edgeBilin_apply]
    simp
  have h3 := γ.three_le_length
  omega

end FlowDefinitions

/-! ### 2. Acyclicity Vanishing, Conformal Peeling, and Spanning by Simple Cycles -/

section CycleSpanning

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Support subgraph of an edge 1-chain $f : E(G) \to \mathbb{Z}$, retaining those edges of $G$ on
which $f(e) \ne 0$. -/
def flowSupportGraph (f : G.edgeFinset → ℤ) :
    SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ G.edgeFinset, f ⟨s(u, v), h⟩ ≠ 0
  symm := ⟨fun u v ⟨h, hf⟩ ↦ by
    refine ⟨by simpa [Sym2.eq_swap] using h, ?_⟩
    convert hf using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v (G.mem_edgeFinset.mp h)⟩

omit [LinearOrder V] in
lemma flowSupportGraph_le (f : G.edgeFinset → ℤ) : G.flowSupportGraph f ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ G.mem_edgeFinset.mp h

private lemma no_degree_one_in_flowSupportGraph {f : G.edgeFinset → ℤ} (hf : f ∈ G.flowSpace)
    (v : V) {w : V} (hvw : (G.flowSupportGraph f).Adj v w) :
    ∃ w' : V, w' ≠ w ∧ (G.flowSupportGraph f).Adj v w' := by
  classical
  by_contra hno
  push Not at hno
  rcases hvw with ⟨he₀, hfe₀⟩
  have hv_sum := (G.mem_flowSpace_iff_forall_sum_eq_zero f).mp hf v
  have hsingle : (∑ e : G.edgeFinset, vertexIncidenceSign v e.1 * f e) =
      vertexIncidenceSign v s(v, w) * f ⟨s(v, w), he₀⟩ := by
    refine Finset.sum_eq_single (⟨s(v, w), he₀⟩ : G.edgeFinset) (fun e _ hne ↦ ?_)
      (fun habs ↦ (habs (Finset.mem_univ _)).elim)
    by_cases hve : v ∈ e.1
    · obtain ⟨u, he_eq⟩ := Sym2.mem_iff_exists.mp hve
      have huw : u ≠ w := fun hu ↦ hne (Subtype.ext (he_eq.trans (hu ▸ rfl)))
      have hfu : f e = 0 := by
        by_contra hfu_ne
        have he_sub : (⟨s(v, u), he_eq ▸ e.2⟩ : G.edgeFinset) = e := Subtype.ext he_eq.symm
        have hadj : (G.flowSupportGraph f).Adj v u :=
          ⟨he_eq ▸ e.2, fun h0 ↦ hfu_ne (he_sub ▸ h0)⟩
        exact hno u huw hadj
      rw [hfu, mul_zero]
    · rw [vertexIncidenceSign_of_notMem hve, zero_mul]
  rw [hsingle] at hv_sum
  have hnd : ¬ (s(v, w) : Sym2 V).IsDiag :=
    G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₀)
  have hsign : vertexIncidenceSign v s(v, w) ≠ 0 :=
    (vertexIncidenceSign_ne_zero_iff_of_not_isDiag hnd).mpr (Sym2.mem_mk_left v w)
  exact mul_ne_zero hsign hfe₀ hv_sum

/-- In a finite simple graph, any nonempty graph in which every incident vertex has degree at least
`2` contains a simple cycle. -/
private lemma exists_cycle_of_forall_adj_exists_other {W : Type*} [Finite W]
    {H : SimpleGraph W} {u₀ v₀ : W} (h₀ : H.Adj u₀ v₀)
    (hdeg : ∀ v w, H.Adj v w → ∃ w', w' ≠ w ∧ H.Adj v w') :
    ∃ (u : W) (c : H.Walk u u), c.IsCycle := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  by_contra hno_cyc
  have hacyc : H.IsAcyclic := fun u c hc ↦ hno_cyc ⟨u, c, hc⟩
  have hex_path : ∀ n : ℕ, ∃ (a b : W) (p : H.Walk a b), p.IsPath ∧ p.length = n := by
    intro n
    induction n with
    | zero => exact ⟨u₀, u₀, Walk.nil, Walk.IsPath.nil, rfl⟩
    | succ n ih =>
      rcases ih with ⟨a, b, p, hp, hplen⟩
      cases hrev : p.reverse with
      | nil =>
        obtain ⟨w, _, hbw⟩ := hdeg u₀ v₀ h₀
        have : n = 0 := by rw [← hplen, ← Walk.length_reverse, hrev]; rfl
        subst this
        exact ⟨u₀, w, hbw.toWalk, Walk.IsPath.of_adj hbw, rfl⟩
      | @cons _ prev _ hbp qrev =>
        obtain ⟨w, hw_ne, hbw⟩ := hdeg b prev hbp
        have hw_not_mem : w ∉ p.support := by
          intro hw_mem
          have hq_path : (Walk.cons hbp qrev).IsPath := hrev ▸ hp.reverse
          have hw_qrev : w ∈ (Walk.cons hbp qrev).support := by
            rw [← hrev, Walk.support_reverse, List.mem_reverse]
            exact hw_mem
          let sub := (Walk.cons hbp qrev).takeUntil w hw_qrev
          have hsub_path : sub.IsPath := hq_path.takeUntil hw_qrev
          have hedg_not : s(w, b) ∉ sub.edges := by
            intro hmem
            have hne_wb : b ≠ w := hbw.ne
            cases hsub : sub with
            | nil =>
              exact hne_wb rfl
            | @cons _ x _ hbx rest =>
              have hxb_eq : x = w := by
                have hmem' : s(w, b) ∈ (Walk.cons hbx rest).edges := hsub ▸ hmem
                rcases List.mem_cons.mp hmem' with heq | hrest
                · rcases Sym2.eq_iff.mp heq with ⟨hw_eq, _⟩ | ⟨hx_eq, _⟩
                  · exact (hne_wb hw_eq.symm).elim
                  · exact hx_eq.symm
                · have hb_rest : b ∈ rest.support := rest.snd_mem_support_of_mem_edges hrest
                  exact ((Walk.cons_isPath_iff hbx rest).mp (hsub ▸ hsub_path)).2 hb_rest |>.elim
              subst hxb_eq
              have hrest_nil : rest = Walk.nil := by
                have hrp := ((Walk.cons_isPath_iff hbx rest).mp (hsub ▸ hsub_path)).1
                cases rest with
                | nil => rfl
                | @cons _ y _ hwy rest2 =>
                  exfalso
                  exact ((Walk.cons_isPath_iff hwy rest2).mp hrp).2 rest2.end_mem_support
              subst hrest_nil
              have hw_eq : (Walk.cons hbp qrev).getVert 1 = x := by
                have hle : 1 ≤ ((Walk.cons hbp qrev).takeUntil x hw_qrev).length := by
                  change 1 ≤ sub.length
                  rw [hsub]
                  simp
                have hgv := (Walk.cons hbp qrev).getVert_takeUntil hw_qrev hle
                have hgv_sub : sub.getVert 1 = x := by rw [hsub]; simp
                exact hgv.symm.trans hgv_sub
              simp at hw_eq
              exact hw_ne hw_eq.symm
          exact hacyc (Walk.cons hbw.symm sub)
            ((Walk.cons_isCycle_iff sub hbw.symm).mpr ⟨hsub_path, hedg_not⟩)
        exact ⟨a, w, p.concat hbw, hp.concat hw_not_mem hbw, by simp [hplen]⟩
  obtain ⟨a, b, p, hp, hplen⟩ := hex_path (Fintype.card W + 1)
  have hle := hp.support_nodup.length_le_card
  rw [Walk.length_support, hplen] at hle
  omega

/-- On an acyclic finite simple graph (a forest), the integer flow space is trivial. -/
theorem flowSpace_eq_bot_of_isAcyclic (hG : G.IsAcyclic) : G.flowSpace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  have hex : ∃ e : G.edgeFinset, f e ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨⟨e, he⟩, hfe⟩ := hex
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (G.flowSupportGraph f).Adj u v := ⟨he, hfe⟩
    obtain ⟨w, c, hc⟩ := exists_cycle_of_forall_adj_exists_other hadj
      (no_degree_one_in_flowSupportGraph hf)
    exact hG (c.map (Hom.ofLE (flowSupportGraph_le f)))
      (hc.map (f := Hom.ofLE (flowSupportGraph_le f)) Function.injective_id)

/-- Every integer flow $f \in \mathcal{F}(G)$ belongs to the `ℤ`-span of the simple-cycle flows
`γ.toFlow`, proved by peeling a simple cycle from the support graph and inducting on support
size. -/
theorem mem_span_toFlow_of_mem_flowSpace {f : G.edgeFinset → ℤ} (hf : f ∈ G.flowSpace) :
    f ∈ Submodule.span ℤ (Set.range (SimpleCycle.toFlow (G := G))) := by
  classical
  suffices ∀ n : ℕ, ∀ g : G.edgeFinset → ℤ, g ∈ G.flowSpace →
      (Finset.univ.filter fun e : G.edgeFinset ↦ g e ≠ 0).card ≤ n →
      g ∈ Submodule.span ℤ (Set.range (SimpleCycle.toFlow (G := G))) from
    this (Finset.univ.filter fun e : G.edgeFinset ↦ f e ≠ 0).card f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro g _ hcard
    have hg0 : g = 0 := by
      ext e
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun x : G.edgeFinset ↦ g x ≠ 0).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩⟩
      omega
    rw [hg0]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro g hg hcard
    by_cases hg0 : g = 0
    · rw [hg0]; exact Submodule.zero_mem _
    have hex : ∃ e : G.edgeFinset, g e ≠ 0 := by
      by_contra hall; push Not at hall; exact hg0 (funext hall)
    obtain ⟨⟨e₀, he₀⟩, hge₀⟩ := hex
    have hadj₀ : ∃ u v : V, (G.flowSupportGraph g).Adj u v := by
      induction e₀ using Sym2.ind with
      | _ u v => exact ⟨u, v, ⟨he₀, hge₀⟩⟩
    rcases hadj₀ with ⟨u₀, v₀, huv₀⟩
    obtain ⟨w, c_sup, hc_sup⟩ := exists_cycle_of_forall_adj_exists_other huv₀
      (no_degree_one_in_flowSupportGraph hg)
    let c : G.Walk w w := c_sup.map (Hom.ofLE (flowSupportGraph_le g))
    have hc : c.IsCycle :=
      hc_sup.map (f := Hom.ofLE (flowSupportGraph_le g)) Function.injective_id
    let γ : SimpleCycle G := SimpleCycle.ofWalk c hc
    have hγ_supp : ∀ e : G.edgeFinset, e.1 ∈ γ.edges → g e ≠ 0 := by
      intro e heγ
      rw [SimpleCycle.mem_edges_ofWalk_iff] at heγ
      simp only [c, Walk.edges_map, List.mem_map] at heγ
      obtain ⟨e', he', heq⟩ := heγ
      have hmem_edge : e' ∈ (G.flowSupportGraph g).edgeSet := c_sup.edges_subset_edgeSet he'
      induction e' using Sym2.ind with
      | _ a b =>
        rcases (G.flowSupportGraph g).mem_edgeSet.mp hmem_edge with ⟨hab, hgab⟩
        have hsub : (⟨s(a, b), hab⟩ : G.edgeFinset) = e := Subtype.ext (by simpa using heq)
        exact hsub ▸ hgab
    obtain ⟨x₁, y₁, hxy₁, he₁_mem⟩ : ∃ x y : V, G.Adj x y ∧ s(x, y) ∈ γ.edges := by
      cases hc_eq : c with
      | nil => exact (hc.ne_nil hc_eq).elim
      | @cons _ y _ hxy rest =>
        refine ⟨w, y, hxy, ?_⟩
        rw [SimpleCycle.mem_edges_ofWalk_iff, hc_eq]
        simp
    let e₁ : G.edgeFinset := ⟨s(x₁, y₁), G.mem_edgeFinset.mpr hxy₁⟩
    have hγe₁ : γ.toFlow e₁ = 1 ∨ γ.toFlow e₁ = -1 := by
      have hsq : γ.toFlow e₁ * γ.toFlow e₁ = 1 := by
        rw [γ.toFlow_mul_self e₁, ite_eq_left_iff.mpr fun h ↦ (h he₁_mem).elim]
      exact mul_self_eq_one_iff.mp hsq
    let coeff : ℤ := g e₁ * γ.toFlow e₁
    let g' : G.edgeFinset → ℤ := g - coeff • γ.toFlow
    have hg'_flow : g' ∈ G.flowSpace :=
      G.flowSpace.sub_mem hg (G.flowSpace.smul_mem coeff γ.toFlow_mem_flowSpace)
    have hg'e₁ : g' e₁ = 0 := by
      simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff]
      rcases hγe₁ with h1 | h1 <;> rw [h1] <;> ring
    have hsub_supp : (Finset.univ.filter fun e : G.edgeFinset ↦ g' e ≠ 0) ⊂
        (Finset.univ.filter fun e : G.edgeFinset ↦ g e ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, hγ_supp e₁ he₁_mem⟩, ?_⟩
        simp [hg'e₁]
      · intro e he
        have hg'e : g' e ≠ 0 := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
        intro hge0
        apply hg'e
        by_cases heγ : e.1 ∈ γ.edges
        · exact (hγ_supp e heγ hge0).elim
        · have hγ0 : γ.toFlow e = 0 := (γ.toFlow_eq_zero_iff e).mpr heγ
          simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hge0, hγ0, mul_zero, sub_zero]
    have hcard' : (Finset.univ.filter fun e : G.edgeFinset ↦ g' e ≠ 0).card ≤ n := by
      have hlt := Finset.card_lt_card hsub_supp
      omega
    have hg'_span := ih g' hg'_flow hcard'
    have hγ_span : coeff • γ.toFlow ∈ Submodule.span ℤ (Set.range (SimpleCycle.toFlow (G := G))) :=
      Submodule.smul_mem _ coeff (Submodule.subset_span ⟨γ, rfl⟩)
    have hsum_eq : g = g' + coeff • γ.toFlow := by simp [g']
    rw [hsum_eq]
    exact Submodule.add_mem _ hg'_span hγ_span

variable (G) in
/-- **Simple-Cycle Spanning of the Integral Flow Lattice**: the integral flow submodule
`G.flowSpace` is spanned over `ℤ` by the signed simple-cycle flows `γ.toFlow`. -/
@[simp]
theorem span_toFlow_eq_flowSpace :
    Submodule.span ℤ (Set.range (SimpleCycle.toFlow (G := G))) = G.flowSpace := by
  refine le_antisymm ?_ fun f hf ↦ mem_span_toFlow_of_mem_flowSpace hf
  rw [Submodule.span_le]
  rintro _ ⟨γ, rfl⟩
  exact γ.toFlow_mem_flowSpace

end CycleSpanning

/-! ### 3. Orthogonal Direct-Sum Splittings and Simple-Cycle Indecomposability -/

section OrthogonalSplitting

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- An *orthogonal direct-sum splitting* of the integral flow lattice `(G.flowSpace, G.edgeBilin)`
into two `ℤ`-submodules $L_0, L_1 \le \mathcal{F}(G)$: $L_0, L_1 \le \mathcal{F}(G)$,
$L_0 \vee L_1 = \mathcal{F}(G)$, and $\langle x_0, x_1 \rangle = 0$ for all $x_0 \in L_0$,
$x_1 \in L_1$ (which automatically forces $L_0 \cap L_1 = 0$ by positive definiteness of
`edgeBilin`). -/
structure IsOrthogonalFlowSplit
    (L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)) : Prop where
  le_left : L₀ ≤ G.flowSpace
  le_right : L₁ ≤ G.flowSpace
  sup_eq : L₀ ⊔ L₁ = G.flowSpace
  ortho : ∀ ⦃x₀ : G.edgeFinset → ℤ⦄, x₀ ∈ L₀ → ∀ ⦃x₁ : G.edgeFinset → ℤ⦄, x₁ ∈ L₁ →
    G.edgeBilin x₀ x₁ = 0

@[simp, grind =]
lemma isOrthogonalFlowSplit_iff (L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)) :
    G.IsOrthogonalFlowSplit L₀ L₁ ↔
      L₀ ≤ G.flowSpace ∧ L₁ ≤ G.flowSpace ∧ L₀ ⊔ L₁ = G.flowSpace ∧
        ∀ ⦃x₀⦄, x₀ ∈ L₀ → ∀ ⦃x₁⦄, x₁ ∈ L₁ → G.edgeBilin x₀ x₁ = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma IsOrthogonalFlowSplit.symm {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (h : G.IsOrthogonalFlowSplit L₀ L₁) : G.IsOrthogonalFlowSplit L₁ L₀ where
  le_left := h.le_right
  le_right := h.le_left
  sup_eq := sup_comm L₁ L₀ ▸ h.sup_eq
  ortho _ hx₁ _ hx₀ := (G.edgeBilin_symm.eq _ _).trans (h.ortho hx₀ hx₁)

lemma IsOrthogonalFlowSplit.disjoint {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (h : G.IsOrthogonalFlowSplit L₀ L₁) : Disjoint L₀ L₁ := by
  rw [Submodule.disjoint_def]
  intro x hx₀ hx₁
  exact G.flowSpace_anisotropic (h.ortho hx₀ hx₁)

private lemma int_add_sq_le_sq_add_sq_of_abs_le_one {a b : ℤ} (h : |a + b| ≤ 1) :
    (a + b) * (a + b) ≤ a * a + b * b := by
  have hab := abs_le.mp h
  rcases (by omega : a + b = -1 ∨ a + b = 0 ∨ a + b = 1) with heq | heq | heq
  · have hb : b = -1 - a := by omega
    subst hb; nlinarith [sq_nonneg a]
  · have hb : b = -a := by omega
    subst hb; nlinarith [sq_nonneg a]
  · have hb : b = 1 - a := by omega
    subst hb; nlinarith [sq_nonneg a]

private lemma int_eq_zero_or_eq_zero_of_sq_eq {a b : ℤ}
    (heq : a * a + b * b = (a + b) * (a + b)) : a = 0 ∨ b = 0 := by
  have hprod : 2 * (a * b) = 0 := by linarith
  exact mul_eq_zero.mp (by omega : a * b = 0)

/-- Any integer flow $f \in \mathcal{F}(G)$ supported on a *proper* subset of the edges of a simple
cycle $\gamma$ vanishes identically. -/
lemma eq_zero_of_mem_flowSpace_of_ssubset_cycle_edges {f : G.edgeFinset → ℤ}
    (hf : f ∈ G.flowSpace) {γ : SimpleCycle G}
    (hsupp : ∀ e : G.edgeFinset, f e ≠ 0 → e.1 ∈ γ.edges)
    {e₀ : G.edgeFinset} (he₀_γ : e₀.1 ∈ γ.edges) (hfe₀ : f e₀ = 0) : f = 0 := by
  classical
  by_contra hne
  have hex : ∃ e : G.edgeFinset, f e ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨⟨e₁, he₁⟩, hfe₁⟩ := hex
  have hadj₁ : ∃ u v : V, (G.flowSupportGraph f).Adj u v := by
    induction e₁ using Sym2.ind with
    | _ u v => exact ⟨u, v, ⟨he₁, hfe₁⟩⟩
  rcases hadj₁ with ⟨u₁, v₁, huv₁⟩
  obtain ⟨w, c_sup, hc_sup⟩ := exists_cycle_of_forall_adj_exists_other huv₁
    (no_degree_one_in_flowSupportGraph hf)
  let c : G.Walk w w := c_sup.map (Hom.ofLE (flowSupportGraph_le f))
  have hc : c.IsCycle :=
    hc_sup.map (f := Hom.ofLE (flowSupportGraph_le f)) Function.injective_id
  let γ' : SimpleCycle G := SimpleCycle.ofWalk c hc
  have hγ'_sub : γ'.edges ⊆ γ.edges.erase e₀.1 := by
    intro e he'
    rw [Finset.mem_erase]
    have hmem_c : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he'
    simp only [c, Walk.edges_map, List.mem_map] at hmem_c
    obtain ⟨e'', he'', rfl⟩ := hmem_c
    have hmem_f : e'' ∈ (G.flowSupportGraph f).edgeSet := c_sup.edges_subset_edgeSet he''
    induction e'' using Sym2.ind with
    | _ a b =>
      rcases (G.flowSupportGraph f).mem_edgeSet.mp hmem_f with ⟨hab, hfab⟩
      have hmap : Sym2.map (Hom.ofLE (flowSupportGraph_le f)) s(a, b) = s(a, b) := by
        simp [Hom.coe_ofLE]
      rw [hmap]
      refine ⟨fun heq ↦ hfab (by
        have hsub : (⟨s(a, b), hab⟩ : G.edgeFinset) = e₀ := Subtype.ext heq
        exact hsub ▸ hfe₀), hsupp ⟨s(a, b), hab⟩ hfab⟩
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  have he₀_c₀ : e₀.1 ∈ c₀.edges := (SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ e₀.1).mp he₀_γ
  -- Rotate `c₀` so `e₀.1` is its first edge (either directly or after reversing `c₀`):
  have hex_rot : ∃ (x y : V) (hxy : G.Adj x y) (q : G.Walk y x),
      q.IsPath ∧ s(x, y) = e₀.1 ∧ ∀ e ∈ (SimpleCycle.ofWalk c₀ hc₀).edges.erase e₀.1,
        e ∈ q.edges := by
    obtain ⟨d, hd_mem, hd_edge⟩ := List.mem_map.mp (Walk.edges_eq_map_darts c₀ ▸ he₀_c₀)
    have hfst : d.fst ∈ c₀.support := c₀.dart_fst_mem_support_of_mem_darts hd_mem
    let c_rot := c₀.rotate d.fst hfst
    have hc_rot : c_rot.IsCycle := hc₀.rotate hfst
    have hd_rot : d ∈ c_rot.darts := (c₀.rotate_darts d.fst hfst).mem_iff.mpr hd_mem
    cases hrot : c_rot with
    | nil => exact (hc_rot.ne_nil hrot).elim
    | @cons _ y _ hxy q =>
      rcases (Walk.cons_isCycle_iff q hxy).mp (hrot ▸ hc_rot) with ⟨hq_path, _⟩
      by_cases hfirst : s(d.fst, y) = e₀.1
      · refine ⟨d.fst, y, hxy, q, hq_path, hfirst, fun e he ↦ ?_⟩
        rcases Finset.mem_erase.mp he with ⟨hne_e₀, he_mem⟩
        have hrot_cycle : SimpleCycle.ofWalk c_rot hc_rot = SimpleCycle.ofWalk c₀ hc₀ :=
          SimpleCycle.ofWalk_rotate c₀ hc₀ hfst
        have he_rot : e ∈ c_rot.edges := by
          rw [← SimpleCycle.mem_edges_ofWalk_iff _ hc_rot, hrot_cycle]
          exact he_mem
        rw [hrot, Walk.edges_cons, List.mem_cons] at he_rot
        exact he_rot.resolve_left (fun h ↦ hne_e₀ (h.trans hfirst))
      · have hd_in_q : d ∈ q.darts := by
          rw [hrot, Walk.darts_cons, List.mem_cons] at hd_rot
          rcases hd_rot with hd_eq | hd_q
          · exfalso
            apply hfirst
            have := congrArg Dart.edge hd_eq
            exact this.symm.trans hd_edge
          · exact hd_q
        cases hq_rev : q.reverse with
        | nil =>
          have : q.darts = [] := by
            have := congrArg Walk.darts hq_rev
            simpa using this
          simp [this] at hd_in_q
        | @cons _ z _ hxz r =>
          have hd_last : s(d.fst, z) = e₀.1 := by
            have he_q : e₀.1 ∈ q.edges := by
              rw [← hd_edge, Walk.edges_eq_map_darts]
              exact List.mem_map_of_mem hd_in_q
            have he_qrev : e₀.1 ∈ (Walk.cons hxz r).edges := by
              rw [← hq_rev, Walk.edges_reverse, List.mem_reverse]
              exact he_q
            have hqrev_path : (Walk.cons hxz r).IsPath := hq_rev ▸ hq_path.reverse
            have hmem_fst : s(d.fst, d.snd) ∈ (Walk.cons hxz r).edges := by
              change d.edge ∈ (Walk.cons hxz r).edges
              rwa [hd_edge]
            have hz_eq : d.snd = z := by
              simpa using hqrev_path.eq_snd_of_mem_edges hmem_fst
            rw [← hz_eq]
            exact hd_edge
          let c_rev := (Walk.cons hxy q).reverse
          have hc_rev : c_rev.IsCycle := (hrot ▸ hc_rot).reverse
          have hc_rev_eq : c_rev = Walk.cons hxz (r.concat hxy.symm) := by
            simp only [c_rev, Walk.reverse_cons, hq_rev, Walk.cons_append]
            rfl
          rcases (Walk.cons_isCycle_iff (r.concat hxy.symm) hxz).mp (hc_rev_eq ▸ hc_rev) with
            ⟨hr_path, _⟩
          refine ⟨d.fst, z, hxz, r.concat hxy.symm, hr_path, hd_last, fun e he ↦ ?_⟩
          rcases Finset.mem_erase.mp he with ⟨hne_e₀, he_mem⟩
          have hrot_cycle : SimpleCycle.ofWalk c_rot hc_rot = SimpleCycle.ofWalk c₀ hc₀ :=
            SimpleCycle.ofWalk_rotate c₀ hc₀ hfst
          have he_rot : e ∈ c_rot.edges := by
            rw [← SimpleCycle.mem_edges_ofWalk_iff _ hc_rot, hrot_cycle]
            exact he_mem
          have he_crev : e ∈ (Walk.cons hxz (r.concat hxy.symm)).edges := by
            rw [← hc_rev_eq, Walk.edges_reverse, List.mem_reverse, ← hrot]
            exact he_rot
          rw [Walk.edges_cons, List.mem_cons] at he_crev
          exact he_crev.resolve_left (fun h ↦ hne_e₀ (h.trans hd_last))
  obtain ⟨x, y, hxy, q, hq_path, _, hsub_q⟩ := hex_rot
  have hγ'_in_q : ∀ e ∈ c.edges, e ∈ q.edges := fun e he ↦
    hsub_q e (hγ'_sub ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he))
  have hno_sub : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      (∀ e ∈ γ'.edges, e ∈ p.edges) → False := by
    intro a b p hp hsub_p
    induction p with
    | nil =>
      have h3 := γ'.three_le_length
      have hpos : 0 < γ'.edges.card := by
        rw [← SimpleCycle.length_def]
        exact lt_of_lt_of_le (by decide : 0 < 3) h3
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      exact List.not_mem_nil (hsub_p e he)
    | @cons a m b ham rest ih =>
      rcases (Walk.cons_isPath_iff ham rest).mp hp with ⟨hrest_path, ha_not_rest⟩
      refine ih hrest_path fun e heγ' ↦ ?_
      rcases List.mem_cons.mp (hsub_p e heγ') with rfl | he_rest
      · exfalso
        have hcard2 := γ'.card_edges_incident_of_mem ⟨s(a, m), heγ', Sym2.mem_mk_left a m⟩
        have hle1 : (γ'.edges.filter fun e' ↦ a ∈ e').card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
          rcases Finset.mem_filter.mp he₁ with ⟨he₁γ, ha₁⟩
          rcases Finset.mem_filter.mp he₂ with ⟨he₂γ, ha₂⟩
          have h1 : e₁ = s(a, m) := by
            rcases List.mem_cons.mp (hsub_p e₁ he₁γ) with h | h
            · exact h
            · exact (ha_not_rest (rest.mem_support_of_mem_edges h ha₁)).elim
          have h2 : e₂ = s(a, m) := by
            rcases List.mem_cons.mp (hsub_p e₂ he₂γ) with h | h
            · exact h
            · exact (ha_not_rest (rest.mem_support_of_mem_edges h ha₂)).elim
          exact h1.trans h2.symm
        omega
      · exact he_rest
  exact hno_sub q hq_path fun e he ↦ hγ'_in_q e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)

/-- **Simple-Cycle Indecomposability under Orthogonal Flow Splitting**: for any orthogonal
direct-sum splitting $\mathcal{F}(G) = L_0 \oplus_\perp L_1$ and every simple cycle $\gamma$ of
$G$, the cycle flow $\gamma.\mathrm{toFlow}$ lies wholly in $L_0$ or wholly in $L_1$. -/
theorem IsOrthogonalFlowSplit.toFlow_mem_or_mem {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (h : G.IsOrthogonalFlowSplit L₀ L₁) (γ : SimpleCycle G) :
    γ.toFlow ∈ L₀ ∨ γ.toFlow ∈ L₁ := by
  have hmem : γ.toFlow ∈ L₀ ⊔ L₁ := h.sup_eq.symm ▸ γ.toFlow_mem_flowSpace
  obtain ⟨x₀, hx₀, x₁, hx₁, hx_sum⟩ := Submodule.mem_sup.mp hmem
  have hnorm : ∑ e : G.edgeFinset, (x₀ e * x₀ e + x₁ e * x₁ e) =
      ∑ e : G.edgeFinset, (x₀ e + x₁ e) * (x₀ e + x₁ e) := by
    have horth := h.ortho hx₀ hx₁
    have horth' : G.edgeBilin x₁ x₀ = 0 := (G.edgeBilin_symm.eq x₁ x₀).trans horth
    have hbilin : G.edgeBilin (x₀ + x₁) (x₀ + x₁) = G.edgeBilin x₀ x₀ + G.edgeBilin x₁ x₁ := by
      rw [map_add (G.edgeBilin) x₀ x₁, LinearMap.add_apply,
        map_add (G.edgeBilin x₀) x₀ x₁, map_add (G.edgeBilin x₁) x₀ x₁, horth, horth']
      ring
    have hrhs : G.edgeBilin (x₀ + x₁) (x₀ + x₁) =
        ∑ e : G.edgeFinset, (x₀ e + x₁ e) * (x₀ e + x₁ e) := by
      rw [edgeBilin_apply]
      rfl
    calc ∑ e : G.edgeFinset, (x₀ e * x₀ e + x₁ e * x₁ e)
        = G.edgeBilin x₀ x₀ + G.edgeBilin x₁ x₁ := by
            rw [Finset.sum_add_distrib, edgeBilin_apply, edgeBilin_apply]
      _ = G.edgeBilin (x₀ + x₁) (x₀ + x₁) := hbilin.symm
      _ = ∑ e : G.edgeFinset, (x₀ e + x₁ e) * (x₀ e + x₁ e) := hrhs
  have hle : ∀ e : G.edgeFinset, (x₀ e + x₁ e) * (x₀ e + x₁ e) ≤ x₀ e * x₀ e + x₁ e * x₁ e := by
    intro e
    have habs : |x₀ e + x₁ e| ≤ 1 := by
      have heq : x₀ e + x₁ e = γ.toFlow e := congrFun hx_sum e
      rw [heq]
      exact γ.abs_toFlow_le_one e
    exact int_add_sq_le_sq_add_sq_of_abs_le_one habs
  have hpt_eq : ∀ e : G.edgeFinset, x₀ e * x₀ e + x₁ e * x₁ e = (x₀ e + x₁ e) * (x₀ e + x₁ e) := by
    have hdiff_sum : ∑ e : G.edgeFinset,
        ((x₀ e * x₀ e + x₁ e * x₁ e) - (x₀ e + x₁ e) * (x₀ e + x₁ e)) = 0 := by
      rw [Finset.sum_sub_distrib, hnorm, sub_self]
    intro e
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ sub_nonneg.mpr (hle e')).mp
      hdiff_sum e (Finset.mem_univ e)
    linarith
  have hdisj : ∀ e : G.edgeFinset, x₀ e = 0 ∨ x₁ e = 0 := fun e ↦
    int_eq_zero_or_eq_zero_of_sq_eq (hpt_eq e)
  have hsupp₀ : ∀ e : G.edgeFinset, x₀ e ≠ 0 → e.1 ∈ γ.edges := by
    intro e hx₀e
    have hx₁e : x₁ e = 0 := (hdisj e).resolve_left hx₀e
    have hγe : γ.toFlow e ≠ 0 := by
      rw [← hx_sum, Pi.add_apply, hx₁e, add_zero]
      exact hx₀e
    exact (γ.toFlow_ne_zero_iff e).mp hγe
  by_cases hall₀ : ∀ e : G.edgeFinset, e.1 ∈ γ.edges → x₀ e ≠ 0
  · left
    have hx₁_zero : x₁ = 0 := by
      ext e
      by_cases heγ : e.1 ∈ γ.edges
      · exact (hdisj e).resolve_left (hall₀ e heγ)
      · have hγ0 : γ.toFlow e = 0 := (γ.toFlow_eq_zero_iff e).mpr heγ
        have hx₀0 : x₀ e = 0 := by_contra fun hne ↦ heγ (hsupp₀ e hne)
        have hsum0 : x₀ e + x₁ e = 0 := (congrFun hx_sum e).trans hγ0
        rw [Pi.zero_apply]
        linarith
    rw [← hx_sum, hx₁_zero, add_zero]
    exact hx₀
  · right
    push Not at hall₀
    obtain ⟨e₀, he₀γ, hx₀e₀⟩ := hall₀
    have hx₀_zero : x₀ = 0 :=
      eq_zero_of_mem_flowSpace_of_ssubset_cycle_edges (h.le_left hx₀) hsupp₀ he₀γ hx₀e₀
    rw [← hx_sum, hx₀_zero, zero_add]
    exact hx₁

end OrthogonalSplitting

/-! ### 4. Subgraph Flow Extension and Submodules -/

section SubgraphFlows

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Extension by zero of an edge 1-chain from a subgraph $H \le G$ to $G$: equals $f(e)$ on edges
of $H$ and $0$ outside $E(H)$. -/
def extendFlowOfLE {H : SimpleGraph V} [DecidableRel H.Adj] (_hHG : H ≤ G) :
    (H.edgeFinset → ℤ) →ₗ[ℤ] (G.edgeFinset → ℤ) where
  toFun f e := if he : e.1 ∈ H.edgeFinset then f ⟨e.1, he⟩ else 0
  map_add' f g := by
    ext e
    by_cases he : e.1 ∈ H.edgeFinset
    · simp only [Pi.add_apply]
      rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
    · simp only [Pi.add_apply]
      rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, add_zero]
  map_smul' c f := by
    ext e
    by_cases he : e.1 ∈ H.edgeFinset
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [dite_eq_left he, dite_eq_left he]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [dite_eq_right he, dite_eq_right he, mul_zero]

@[simp, grind =]
lemma extendFlowOfLE_apply_of_mem {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (f : H.edgeFinset → ℤ) {e : G.edgeFinset} (he : e.1 ∈ H.edgeFinset) :
    extendFlowOfLE hHG f e = f ⟨e.1, he⟩ :=
  dite_eq_left he

@[simp, grind =]
lemma extendFlowOfLE_apply_of_notMem {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (f : H.edgeFinset → ℤ) {e : G.edgeFinset} (he : e.1 ∉ H.edgeFinset) :
    extendFlowOfLE hHG f e = 0 :=
  dite_eq_right he

lemma extendFlowOfLE_injective {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    Function.Injective (extendFlowOfLE hHG) := by
  intro f g hfg
  ext ⟨e, he⟩
  have heG : e ∈ G.edgeFinset :=
    G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp he))
  have h := congrFun hfg ⟨e, heG⟩
  rwa [extendFlowOfLE_apply_of_mem hHG f (e := ⟨e, heG⟩) he,
    extendFlowOfLE_apply_of_mem hHG g (e := ⟨e, heG⟩) he] at h

private lemma sum_extendFlow_eq {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (φ : Sym2 V → ℤ → ℤ) (hzero : ∀ e, φ e 0 = 0) (f : H.edgeFinset → ℤ) :
    (∑ e : G.edgeFinset, φ e.1 (extendFlowOfLE hHG f e)) = ∑ e : H.edgeFinset, φ e.1 (f e) := by
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp he))
  have h1 : (∑ e : G.edgeFinset, φ e.1 (extendFlowOfLE hHG f e)) =
      ∑ e ∈ G.edgeFinset, φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) :=
    Finset.sum_attach G.edgeFinset
      (fun e ↦ φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0))
  have h2 : (∑ e ∈ G.edgeFinset, φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0)) =
      ∑ e ∈ H.edgeFinset, φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) :=
    (Finset.sum_subset hsub fun e _ heH ↦ by rw [dite_eq_right heH, hzero]).symm
  have h3 : (∑ e ∈ H.edgeFinset, φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0)) =
      ∑ e : H.edgeFinset, φ e.1 (f e) := by
    rw [← Finset.sum_attach H.edgeFinset
      (fun e ↦ φ e (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [dite_eq_left e.2]
  exact h1.trans (h2.trans h3)

lemma extendFlowOfLE_mem_flowSpace {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    {f : H.edgeFinset → ℤ} (hf : f ∈ H.flowSpace) :
    extendFlowOfLE hHG f ∈ G.flowSpace := by
  rw [G.mem_flowSpace_iff_forall_sum_eq_zero]
  intro v
  rw [sum_extendFlow_eq hHG (fun e c ↦ vertexIncidenceSign v e * c) (fun _ ↦ mul_zero _) f]
  exact (H.mem_flowSpace_iff_forall_sum_eq_zero f).mp hf v

lemma edgeBilin_extendFlowOfLE {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (f g : H.edgeFinset → ℤ) :
    G.edgeBilin (extendFlowOfLE hHG f) (extendFlowOfLE hHG g) = H.edgeBilin f g := by
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp he))
  rw [edgeBilin_apply, edgeBilin_apply]
  have h1 : (∑ e : G.edgeFinset, extendFlowOfLE hHG f e * extendFlowOfLE hHG g e) =
      ∑ e ∈ G.edgeFinset,
        (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
          (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0) :=
    Finset.sum_attach G.edgeFinset
      (fun e ↦ (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
        (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0))
  have h2 : (∑ e ∈ G.edgeFinset,
        (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
          (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0)) =
      ∑ e ∈ H.edgeFinset,
        (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
          (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0) :=
    (Finset.sum_subset hsub fun e _ heH ↦ by
      rw [dite_eq_right heH, zero_mul]).symm
  have h3 : (∑ e ∈ H.edgeFinset,
        (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
          (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0)) =
      ∑ e : H.edgeFinset, f e * g e := by
    rw [← Finset.sum_attach H.edgeFinset
      (fun e ↦ (if he : e ∈ H.edgeFinset then f ⟨e, he⟩ else 0) *
        (if he : e ∈ H.edgeFinset then g ⟨e, he⟩ else 0))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [dite_eq_left e.2, dite_eq_left e.2]
  exact h1.trans (h2.trans h3)

private lemma exists_extendFlowOfLE_eq_of_support_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) {f : G.edgeFinset → ℤ} (hf : f ∈ G.flowSpace)
    (hsupp : ∀ e : G.edgeFinset, f e ≠ 0 → e.1 ∈ H.edgeFinset) :
    ∃ g ∈ H.flowSpace, extendFlowOfLE hHG g = f := by
  let g : H.edgeFinset → ℤ := fun e ↦
    f ⟨e.1, G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp e.2))⟩
  have hExt : extendFlowOfLE hHG g = f := by
    ext e
    by_cases he : e.1 ∈ H.edgeFinset
    · rw [extendFlowOfLE_apply_of_mem hHG g he]
    · rw [extendFlowOfLE_apply_of_notMem hHG g he]
      by_contra hne
      exact he (hsupp e (Ne.symm hne))
  refine ⟨g, ?_, hExt⟩
  rw [H.mem_flowSpace_iff_forall_sum_eq_zero]
  intro v
  rw [← sum_extendFlow_eq hHG (fun e c ↦ vertexIncidenceSign v e * c) (fun _ ↦ mul_zero _) g, hExt]
  exact (G.mem_flowSpace_iff_forall_sum_eq_zero f).mp hf v

variable (G) in
/-- Submodule of `G.flowSpace` consisting of flows supported entirely on a subgraph $H \le G$. -/
def subgraphFlowSubmodule
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G) :
    Submodule ℤ (G.edgeFinset → ℤ) :=
  Submodule.map (extendFlowOfLE hHG) H.flowSpace

lemma subgraphFlowSubmodule_le_flowSpace {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    G.subgraphFlowSubmodule H hHG ≤ G.flowSpace := by
  rintro _ ⟨f, hf, rfl⟩
  exact extendFlowOfLE_mem_flowSpace hHG hf

lemma mem_subgraphFlowSubmodule_iff {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    {f : G.edgeFinset → ℤ} :
    f ∈ G.subgraphFlowSubmodule H hHG ↔
      f ∈ G.flowSpace ∧ ∀ e : G.edgeFinset, f e ≠ 0 → e.1 ∈ H.edgeFinset := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨extendFlowOfLE_mem_flowSpace hHG hg, fun e he ↦ ?_⟩
    by_contra hnot
    exact he (extendFlowOfLE_apply_of_notMem hHG g hnot)
  · rintro ⟨hf, hsupp⟩
    exact exists_extendFlowOfLE_eq_of_support_subset hHG hf hsupp


end SubgraphFlows

end SimpleGraph
