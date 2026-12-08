module

public import PaperLib.Order.Filter.DirectedDensity
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Order.Lattice.OrderConvergence.InfiniteDistrib
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order Convergence and Unbounded Order Convergence on Lattices

This module develops order convergence (`PaperLib.Order.OrderConverges`) and unbounded order
convergence (`PaperLib.Order.UOConverges`) of nets on posets and lattices, together with:

1. **Fundamental calculus**: uniqueness of O-limits and $\mathfrak{u}$O-limits, closedness of
   principal rays $(\leftarrow, a]$ and $[a, \rightarrow)$, coincidence of O- and
   $\mathfrak{u}$O-convergence on bounded lattices, complete-lattice $\limsup/\liminf$
   characterization, squeeze theorem, and invariance under regular order embeddings (such as
   `DedekindCut.principal`).
2. **Distributive truncation equivalence & Papangelou's theorem**: redundancy of $s \le t$ and
   equivalence with `clipTopInf` in distributive lattices, and equivalence with
   $|x_\gamma - x| \wedge u \xrightarrow{O} 0$ ($\forall u \ge 0$) in commutative lattice-ordered
   abelian groups.
3. **Product nets & infinite distributivity**: closure under `⊔` and `⊓` of product nets in
   infinitely distributive lattices, characterization of infinite distributivity of a distributive
   lattice via order continuity of $\mathfrak{u}$O-convergence
   (`PaperLib.Order.IsUOOrderContinuous`), and equivalence of O- and $\mathfrak{u}$O-convergence
   for order-bounded nets.

## Main definitions

- `PaperLib.Order.OrderConverges`: order convergence of a net in a partial order.
- `PaperLib.Order.UOConverges`: unbounded order convergence of a net in a lattice via interval
  truncations.
- `PaperLib.Order.IsUOOrderContinuous`: order continuity of unbounded order convergence on a
  lattice.

## Main results

- `PaperLib.Order.OrderConverges.unique`, `PaperLib.Order.UOConverges.unique`
- `PaperLib.Order.OrderConverges.of_monotone_isLUB`,
  `PaperLib.Order.OrderConverges.of_antitone_isGLB`
- `PaperLib.Order.OrderConverges.isLUB_of_monotone`,
  `PaperLib.Order.OrderConverges.isGLB_of_antitone`
- `PaperLib.Order.orderConverges_iff_iSup_iInf`
- `PaperLib.Order.UOConverges.isLUB_of_monotone`, `PaperLib.Order.UOConverges.isGLB_of_antitone`
- `PaperLib.Order.uoConverges_iff_forall_clipBotSup`,
  `PaperLib.Order.uoConverges_iff_forall_clipTopInf`
- `PaperLib.Order.uoConverges_iff_abs_sub_inf_orderConverges`
- `PaperLib.Order.OrderConverges.prod_sup`, `PaperLib.Order.OrderConverges.prod_inf`,
  `PaperLib.Order.UOConverges.prod_sup`, `PaperLib.Order.UOConverges.prod_inf`
- `PaperLib.Order.OrderConverges.uoConverges`,
  `PaperLib.Order.isInfiniteDistrib_iff_isUOOrderContinuous`
- `PaperLib.Order.uoConverges_iff_orderConverges_of_bdd`,
  `PaperLib.Order.uoConverges_iff_orderConverges`
- `PaperLib.Order.OrderConverges.comp_of_regular`,
  `PaperLib.Order.OrderConverges.principal_dedekindCut`

## References

- K. Abela and E. Chetcuti, *Unbounded order convergence on infinitely distributive lattices*,
  Positivity (2025), `doi:10.1007/s11117-025-01136-w`.
- F. Papangelou, *Order convergence and topological completion of commutative lattice-groups*,
  Mathematische Annalen (1964), `doi:10.1007/bf01344076`.
- N. Gao and F. Xanthos, *Unbounded order convergence and application to martingales without
  probability*, Journal of Mathematical Analysis and Applications (2014),
  `doi:10.1016/j.jmaa.2014.01.078`.
- A. W. Wickstead, *Weak and unbounded order convergence in Banach lattices*, Journal of the
  Australian Mathematical Society (1977), `doi:10.1017/s1446788700020346`.
- G. Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications, Vol. 25,
  1940.
-/

public section

universe u

namespace PaperLib.Order

/-! ### Order Convergence and Unbounded Order Convergence -/

section Definitions

/-- A net `x : Γ → P` *order converges* (`OrderConverges`) to `a : P` if there exist a nonempty
directed set `M ⊆ P` with `IsLUB M a` and a nonempty filtered set `N ⊆ P` with `IsGLB N a` such
that for every `(m, n) ∈ M × N`, `x γ` lies in `[m, n]` eventually. -/
@[expose]
def OrderConverges {Γ P : Type*} [Preorder Γ] [PartialOrder P] (x : Γ → P) (a : P) : Prop :=
  ∃ M N : Set P, M.Nonempty ∧ DirectedOn (· ≤ ·) M ∧ IsLUB M a ∧
    N.Nonempty ∧ DirectedOn (· ≥ ·) N ∧ IsGLB N a ∧
    ∀ m ∈ M, ∀ n ∈ N, ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ∈ Set.Icc m n

/-- Definitional unfolding of `PaperLib.Order.OrderConverges`. -/
lemma orderConverges_def {Γ P : Type*} [Preorder Γ] [PartialOrder P] (x : Γ → P) (a : P) :
    OrderConverges x a =
      (∃ M N : Set P, M.Nonempty ∧ DirectedOn (· ≤ ·) M ∧ IsLUB M a ∧
        N.Nonempty ∧ DirectedOn (· ≥ ·) N ∧ IsGLB N a ∧
        ∀ m ∈ M, ∀ n ∈ N, ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ∈ Set.Icc m n) := rfl

/-- Characterization of `PaperLib.Order.OrderConverges`. -/
@[grind =]
lemma orderConverges_iff {Γ P : Type*} [Preorder Γ] [PartialOrder P] {x : Γ → P} {a : P} :
    OrderConverges x a ↔
      ∃ M N : Set P, M.Nonempty ∧ DirectedOn (· ≤ ·) M ∧ IsLUB M a ∧
        N.Nonempty ∧ DirectedOn (· ≥ ·) N ∧ IsGLB N a ∧
        ∀ m ∈ M, ∀ n ∈ N, ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ∈ Set.Icc m n := Iff.rfl

/-- A net `x : Γ → L` *unbounded order converges* (`UOConverges`) to `a : L` if
`(x γ ⊓ t) ⊔ s` order converges to `(a ⊓ t) ⊔ s` for all `s ≤ t` in `L`. -/
@[expose]
def UOConverges {Γ L : Type*} [Preorder Γ] [Lattice L] (x : Γ → L) (a : L) : Prop :=
  ∀ s t : L, s ≤ t → OrderConverges (fun γ ↦ clipBotSup s t (x γ)) (clipBotSup s t a)

/-- Definitional unfolding of `PaperLib.Order.UOConverges`. -/
lemma uoConverges_def {Γ L : Type*} [Preorder Γ] [Lattice L] (x : Γ → L) (a : L) :
    UOConverges x a =
      (∀ s t : L, s ≤ t → OrderConverges (fun γ ↦ clipBotSup s t (x γ)) (clipBotSup s t a)) := rfl

/-- Characterization of `PaperLib.Order.UOConverges`. -/
@[grind =]
lemma uoConverges_iff {Γ L : Type*} [Preorder Γ] [Lattice L] {x : Γ → L} {a : L} :
    UOConverges x a ↔
      ∀ s t : L, s ≤ t → OrderConverges (fun γ ↦ clipBotSup s t (x γ)) (clipBotSup s t a) :=
  Iff.rfl

/-- Unbounded order convergence on a lattice `L : Type u` is *order continuous* if every
order-convergent net indexed in `Type u` also unbounded order converges to the same limit. -/
@[expose]
def IsUOOrderContinuous (L : Type u) [Lattice L] : Prop :=
  ∀ {Γ : Type u} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → L) (a : L),
    OrderConverges x a → UOConverges x a

/-- Definitional unfolding of `PaperLib.Order.IsUOOrderContinuous`. -/
lemma isUOOrderContinuous_def (L : Type u) [Lattice L] :
    IsUOOrderContinuous L =
      (∀ {Γ : Type u} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → L) (a : L),
        OrderConverges x a → UOConverges x a) := rfl

/-- Characterization of `PaperLib.Order.IsUOOrderContinuous`. -/
@[grind =]
lemma isUOOrderContinuous_iff {L : Type u} [Lattice L] :
    IsUOOrderContinuous L ↔
      ∀ {Γ : Type u} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → L) (a : L),
        OrderConverges x a → UOConverges x a := Iff.rfl

end Definitions

/-! ### Basic Properties of Order Convergence -/

section OrderConvergesProps

variable {Γ P : Type*} [Preorder Γ] [PartialOrder P]

/-- Constant nets order converge to their value. -/
theorem orderConverges_const [Nonempty Γ] (a : P) : OrderConverges (fun _ : Γ ↦ a) a := by
  refine ⟨{a}, {a}, Set.singleton_nonempty a, directedOn_singleton _, isLUB_singleton,
    Set.singleton_nonempty a, directedOn_singleton _, isGLB_singleton, ?_⟩
  rintro m rfl n rfl
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact ⟨γ₀, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Order convergence is equivalent under `OrderDual` with `M` and `N` swapped. -/
theorem orderConverges_toDual_iff {x : Γ → P} {a : P} :
    OrderConverges (fun γ ↦ OrderDual.toDual (x γ)) (OrderDual.toDual a) ↔
      OrderConverges x a := by
  constructor <;> rintro ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, hIcc⟩
  · refine ⟨OrderDual.toDual ⁻¹' N, OrderDual.toDual ⁻¹' M, hNne, ?_, ?_, hMne, ?_, ?_, ?_⟩
    · intro u hu v hv
      obtain ⟨w, hw, hwu, hwv⟩ := hNdir u hu v hv
      exact ⟨w, hw, hwu, hwv⟩
    · exact ⟨fun y hy ↦ hNglb.1 hy, fun b hb ↦ hNglb.2 hb⟩
    · intro u hu v hv
      obtain ⟨w, hw, hwu, hwv⟩ := hMdir u hu v hv
      exact ⟨w, hw, hwu, hwv⟩
    · exact ⟨fun y hy ↦ hMlub.1 hy, fun b hb ↦ hMlub.2 hb⟩
    · intro m hm n hn
      obtain ⟨γ₀, hγ₀⟩ := hIcc n hn m hm
      exact ⟨γ₀, fun γ hγ ↦ ⟨(hγ₀ γ hγ).2, (hγ₀ γ hγ).1⟩⟩
  · refine ⟨OrderDual.ofDual ⁻¹' N, OrderDual.ofDual ⁻¹' M, hNne, ?_, ?_, hMne, ?_, ?_, ?_⟩
    · intro u hu v hv
      obtain ⟨w, hw, hwu, hwv⟩ := hNdir u hu v hv
      exact ⟨w, hw, hwu, hwv⟩
    · exact ⟨fun y hy ↦ hNglb.1 hy, fun b hb ↦ hNglb.2 hb⟩
    · intro u hu v hv
      obtain ⟨w, hw, hwu, hwv⟩ := hMdir u hu v hv
      exact ⟨w, hw, hwu, hwv⟩
    · exact ⟨fun y hy ↦ hMlub.1 hy, fun b hb ↦ hMlub.2 hb⟩
    · intro m hm n hn
      obtain ⟨γ₀, hγ₀⟩ := hIcc n hn m hm
      exact ⟨γ₀, fun γ hγ ↦ ⟨(hγ₀ γ hγ).2, (hγ₀ γ hγ).1⟩⟩

/-- Order limits are unique in a partial order. -/
theorem OrderConverges.unique [IsDirectedOrder Γ] {x : Γ → P} {a b : P}
    (ha : OrderConverges x a) (hb : OrderConverges x b) : a = b := by
  obtain ⟨Ma, Na, hMane, _, hMalub, hNane, _, hNaglb, ha_ev⟩ := ha
  obtain ⟨Mb, Nb, hMbne, _, hMblub, hNbne, _, hNbglb, hb_ev⟩ := hb
  have hab : a ≤ b := by
    refine hMalub.2 fun m hm ↦ ?_
    refine hNbglb.2 fun n hn ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hNane
    obtain ⟨m₀, hm₀⟩ := hMbne
    obtain ⟨γ₁, hγ₁⟩ := ha_ev m hm n₀ hn₀
    obtain ⟨γ₂, hγ₂⟩ := hb_ev m₀ hm₀ n hn
    obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
    exact (hγ₁ γ h₁).1.trans (hγ₂ γ h₂).2
  have hba : b ≤ a := by
    refine hMblub.2 fun m hm ↦ ?_
    refine hNaglb.2 fun n hn ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hNbne
    obtain ⟨m₀, hm₀⟩ := hMane
    obtain ⟨γ₁, hγ₁⟩ := hb_ev m hm n₀ hn₀
    obtain ⟨γ₂, hγ₂⟩ := ha_ev m₀ hm₀ n hn
    obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
    exact (hγ₁ γ h₁).1.trans (hγ₂ γ h₂).2
  exact le_antisymm hab hba

/-- If `x γ` order converges to `a` and eventually satisfies `x γ ≤ u`, then `a ≤ u`. -/
theorem OrderConverges.eventually_le_imp_le [IsDirectedOrder Γ] {x : Γ → P} {a u : P}
    (hx : OrderConverges x a) (hle : ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ≤ u) : a ≤ u := by
  obtain ⟨M, N, _, _, hMlub, hNne, _, _, h_ev⟩ := hx
  obtain ⟨γ₁, hγ₁⟩ := hle
  obtain ⟨n₀, hn₀⟩ := hNne
  refine hMlub.2 fun m hm ↦ ?_
  obtain ⟨γ₂, hγ₂⟩ := h_ev m hm n₀ hn₀
  obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
  exact (hγ₂ γ h₂).1.trans (hγ₁ γ h₁)

/-- If `x γ` order converges to `a` and eventually satisfies `u ≤ x γ`, then `u ≤ a`. -/
theorem OrderConverges.eventually_ge_imp_ge [IsDirectedOrder Γ] {x : Γ → P} {a u : P}
    (hx : OrderConverges x a) (hge : ∃ γ₀ : Γ, ∀ γ ≥ γ₀, u ≤ x γ) : u ≤ a := by
  have hx' : OrderConverges (fun γ ↦ OrderDual.toDual (x γ)) (OrderDual.toDual a) :=
    orderConverges_toDual_iff.mpr hx
  exact hx'.eventually_le_imp_le (u := OrderDual.toDual u) hge

/-- Every monotone net with supremum `a` order converges to `a`. -/
theorem OrderConverges.of_monotone_isLUB [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → P} {a : P}
    (hmono : Monotone x) (hlub : IsLUB (Set.range x) a) : OrderConverges x a := by
  refine ⟨Set.range x, {a}, Set.range_nonempty x, ?_, hlub, Set.singleton_nonempty a,
    directedOn_singleton _, isGLB_singleton, ?_⟩
  · rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
    obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
    exact ⟨x γ₃, ⟨γ₃, rfl⟩, hmono h₁, hmono h₂⟩
  · rintro _ ⟨γ₀, rfl⟩ n rfl
    exact ⟨γ₀, fun γ hγ ↦ ⟨hmono hγ, hlub.1 ⟨γ, rfl⟩⟩⟩

/-- Every antitone net with infimum `a` order converges to `a`. -/
theorem OrderConverges.of_antitone_isGLB [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → P} {a : P}
    (hanti : Antitone x) (hglb : IsGLB (Set.range x) a) : OrderConverges x a := by
  refine orderConverges_toDual_iff.mp ?_
  refine OrderConverges.of_monotone_isLUB (x := fun γ ↦ OrderDual.toDual (x γ))
    (fun _ _ h ↦ hanti h) ⟨?_, ?_⟩
  · rintro y ⟨γ, hy⟩
    rw [← hy]
    exact hglb.1 ⟨γ, rfl⟩
  · intro w hw
    exact hglb.2 fun y ⟨γ, hy⟩ ↦ by
      rw [← hy]
      exact hw ⟨γ, rfl⟩

/-- If a monotone net order converges to `a`, then `IsLUB (Set.range x) a`. -/
theorem OrderConverges.isLUB_of_monotone [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → P} {a : P}
    (hmono : Monotone x) (hx : OrderConverges x a) : IsLUB (Set.range x) a := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨γ₀, rfl⟩
    exact hx.eventually_ge_imp_ge ⟨γ₀, fun γ hγ ↦ hmono hγ⟩
  · intro u hu
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    exact hx.eventually_le_imp_le ⟨γ₀, fun γ _ ↦ hu ⟨γ, rfl⟩⟩

/-- If an antitone net order converges to `a`, then `IsGLB (Set.range x) a`. -/
theorem OrderConverges.isGLB_of_antitone [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → P} {a : P}
    (hanti : Antitone x) (hx : OrderConverges x a) : IsGLB (Set.range x) a := by
  have hx' : OrderConverges (fun γ ↦ OrderDual.toDual (x γ)) (OrderDual.toDual a) :=
    orderConverges_toDual_iff.mpr hx
  have hlub := OrderConverges.isLUB_of_monotone (x := fun γ ↦ OrderDual.toDual (x γ))
    (fun _ _ h ↦ hanti h) hx'
  refine ⟨fun y ⟨γ, hy⟩ ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← hy]
    exact hlub.1 ⟨γ, rfl⟩
  · exact hlub.2 fun y ⟨γ, hy⟩ ↦ by
      rw [← hy]
      exact hw ⟨γ, rfl⟩

/-- Order convergence is preserved by maps that preserve all existing `IsLUB` and `IsGLB`. -/
theorem OrderConverges.comp_of_regular {Q : Type*} [PartialOrder Q] (f : P →o Q)
    (hsup : ∀ S : Set P, ∀ a : P, IsLUB S a → IsLUB (f '' S) (f a))
    (hinf : ∀ S : Set P, ∀ a : P, IsGLB S a → IsGLB (f '' S) (f a))
    {x : Γ → P} {a : P} (hx : OrderConverges x a) :
    OrderConverges (f ∘ x) (f a) := by
  obtain ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, h_ev⟩ := hx
  refine ⟨f '' M, f '' N, hMne.image f, ?_, hsup M a hMlub, hNne.image f, ?_, hinf N a hNglb, ?_⟩
  · rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
    obtain ⟨m₃, hm₃, h₁, h₂⟩ := hMdir m₁ hm₁ m₂ hm₂
    exact ⟨f m₃, Set.mem_image_of_mem f hm₃, f.mono h₁, f.mono h₂⟩
  · rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
    obtain ⟨n₃, hn₃, h₁, h₂⟩ := hNdir n₁ hn₁ n₂ hn₂
    exact ⟨f n₃, Set.mem_image_of_mem f hn₃, f.mono h₁, f.mono h₂⟩
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := h_ev m hm n hn
    exact ⟨γ₀, fun γ hγ ↦ ⟨f.mono (hγ₀ γ hγ).1, f.mono (hγ₀ γ hγ).2⟩⟩

/-- Order convergence in a poset `P` transfers to `DedekindCut P` via `DedekindCut.principal`. -/
theorem OrderConverges.principal_dedekindCut {x : Γ → P} {a : P} (hx : OrderConverges x a) :
    OrderConverges (fun γ ↦ DedekindCut.principal (x γ)) (DedekindCut.principal a) :=
  hx.comp_of_regular DedekindCut.principalEmbedding.toOrderHom
    (fun _ _ h ↦ DedekindCut.isLUB_image_principal h)
    (fun _ _ h ↦ DedekindCut.isGLB_image_principal h)

/-- Squeeze theorem for order convergence under eventual bounds. -/
theorem OrderConverges.squeeze_eventually [IsDirectedOrder Γ] {x y z : Γ → P} {a : P}
    (hx : OrderConverges x a) (hz : OrderConverges z a)
    (hle : ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ≤ y γ ∧ y γ ≤ z γ) :
    OrderConverges y a := by
  obtain ⟨Mx, Nx, hMxne, hMxdir, hMxlub, hNxne, _, _, hx_ev⟩ := hx
  obtain ⟨Mz, Nz, hMzne, _, _, hNzne, hNzdir, hNzglb, hz_ev⟩ := hz
  obtain ⟨γ_bd, hγ_bd⟩ := hle
  obtain ⟨nx₀, hnx₀⟩ := hNxne
  obtain ⟨mz₀, hmz₀⟩ := hMzne
  refine ⟨Mx, Nz, hMxne, hMxdir, hMxlub, hNzne, hNzdir, hNzglb, fun m hm n hn ↦ ?_⟩
  obtain ⟨γ₁, hγ₁⟩ := hx_ev m hm nx₀ hnx₀
  obtain ⟨γ₂, hγ₂⟩ := hz_ev mz₀ hmz₀ n hn
  obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
  obtain ⟨γ₀, h₃, hbd⟩ := directed_of (· ≤ ·) γ₃ γ_bd
  refine ⟨γ₀, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · exact (hγ₁ γ (h₁.trans (h₃.trans hγ))).1.trans (hγ_bd γ (hbd.trans hγ)).1
  · exact (hγ_bd γ (hbd.trans hγ)).2.trans (hγ₂ γ (h₂.trans (h₃.trans hγ))).2

/-- Squeeze theorem for order convergence under pointwise bounds. -/
theorem OrderConverges.squeeze [Nonempty Γ] [IsDirectedOrder Γ] {x y z : Γ → P} {a : P}
    (hx : OrderConverges x a) (hz : OrderConverges z a) (hle : ∀ γ, x γ ≤ y γ ∧ y γ ≤ z γ) :
    OrderConverges y a := by
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact hx.squeeze_eventually hz ⟨γ₀, fun γ _ ↦ hle γ⟩

/-- Monotone cofinal reindexing preserves order convergence. -/
theorem OrderConverges.comp_cofinal {Ω : Type*} [Preorder Ω]
    {x : Γ → P} {a : P} (hx : OrderConverges x a) {φ : Ω → Γ} (hφ : Monotone φ)
    (hcof : ∀ γ : Γ, ∃ ω : Ω, γ ≤ φ ω) :
    OrderConverges (x ∘ φ) a := by
  obtain ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, h_ev⟩ := hx
  refine ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, fun m hm n hn ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := h_ev m hm n hn
  obtain ⟨ω₀, hω₀⟩ := hcof γ₀
  exact ⟨ω₀, fun ω hω ↦ hγ₀ (φ ω) (hω₀.trans (hφ hω))⟩

/-- In a complete lattice, order convergence is equivalent to coincidence of the asymptotic
infimum-supremum and supremum-infimum limits. -/
theorem orderConverges_iff_iSup_iInf [Nonempty Γ] [IsDirectedOrder Γ] {C : Type*}
    [CompleteLattice C] {x : Γ → C} {a : C} :
    OrderConverges x a ↔
      (⨆ γ' : Γ, ⨅ (γ : Γ) (_ : γ' ≤ γ), x γ) = a ∧
        (⨅ γ' : Γ, ⨆ (γ : Γ) (_ : γ' ≤ γ), x γ) = a := by
  constructor
  · rintro ⟨M, N, hMne, _, hMlub, hNne, _, hNglb, h_ev⟩
    have hsup_eq : (⨆ γ' : Γ, ⨅ (γ : Γ) (_ : γ' ≤ γ), x γ) = a := by
      refine le_antisymm (iSup_le fun γ' ↦ hNglb.2 fun n hn ↦ ?_) (hMlub.2 fun m hm ↦ ?_)
      · obtain ⟨m₀, hm₀⟩ := hMne
        obtain ⟨γ₀, hγ₀⟩ := h_ev m₀ hm₀ n hn
        obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) γ' γ₀
        exact iInf₂_le_of_le γ h₁ (hγ₀ γ h₂).2
      · obtain ⟨n₀, hn₀⟩ := hNne
        obtain ⟨γ₀, hγ₀⟩ := h_ev m hm n₀ hn₀
        exact le_iSup_of_le γ₀ (le_iInf₂ fun γ hγ ↦ (hγ₀ γ hγ).1)
    have hinf_eq : (⨅ γ' : Γ, ⨆ (γ : Γ) (_ : γ' ≤ γ), x γ) = a := by
      refine le_antisymm (hNglb.2 fun n hn ↦ ?_) (le_iInf fun γ' ↦ hMlub.2 fun m hm ↦ ?_)
      · obtain ⟨m₀, hm₀⟩ := hMne
        obtain ⟨γ₀, hγ₀⟩ := h_ev m₀ hm₀ n hn
        exact iInf_le_of_le γ₀ (iSup₂_le fun γ hγ ↦ (hγ₀ γ hγ).2)
      · obtain ⟨n₀, hn₀⟩ := hNne
        obtain ⟨γ₀, hγ₀⟩ := h_ev m hm n₀ hn₀
        obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) γ' γ₀
        exact le_iSup₂_of_le γ h₁ (hγ₀ γ h₂).1
    exact ⟨hsup_eq, hinf_eq⟩
  · rintro ⟨hsup, hinf⟩
    let lo : Γ → C := fun γ' ↦ ⨅ (γ : Γ) (_ : γ' ≤ γ), x γ
    let hi : Γ → C := fun γ' ↦ ⨆ (γ : Γ) (_ : γ' ≤ γ), x γ
    have hlo_mono : Monotone lo := fun γ₁ γ₂ hle ↦
      le_iInf₂ fun γ hγ ↦ iInf₂_le γ (hle.trans hγ)
    have hhi_anti : Antitone hi := fun γ₁ γ₂ hle ↦
      iSup₂_le fun γ hγ ↦ le_iSup_of_le γ (le_iSup_of_le (hle.trans hγ) le_rfl)
    refine ⟨Set.range lo, Set.range hi, Set.range_nonempty lo, ?_, ?_,
      Set.range_nonempty hi, ?_, ?_, ?_⟩
    · rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
      obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
      exact ⟨lo γ₃, ⟨γ₃, rfl⟩, hlo_mono h₁, hlo_mono h₂⟩
    · refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨γ', rfl⟩
        exact hsup ▸ le_iSup lo γ'
      · rw [← hsup]
        exact iSup_le fun γ' ↦ hw ⟨γ', rfl⟩
    · rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
      obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
      exact ⟨hi γ₃, ⟨γ₃, rfl⟩, hhi_anti h₁, hhi_anti h₂⟩
    · refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨γ', rfl⟩
        exact hinf ▸ iInf_le hi γ'
      · rw [← hinf]
        exact le_iInf fun γ' ↦ hw ⟨γ', rfl⟩
    · rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
      obtain ⟨γ₀, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
      exact ⟨γ₀, fun γ hγ ↦ ⟨iInf₂_le γ (h₁.trans hγ),
        le_iSup_of_le γ (le_iSup_of_le (h₂.trans hγ) le_rfl)⟩⟩

end OrderConvergesProps

/-! ### Unbounded Order Convergence and Distributive Equivalence -/

section UOConvergesProps

variable {Γ L : Type*} [Preorder Γ] [Lattice L]

/-- Constant nets unbounded order converge to their value. -/
theorem uoConverges_const [Nonempty Γ] (a : L) : UOConverges (fun _ : Γ ↦ a) a :=
  fun s t _ ↦ orderConverges_const (clipBotSup s t a)

/-- Unbounded order limits are unique in any lattice. -/
theorem UOConverges.unique [IsDirectedOrder Γ] {x : Γ → L} {a b : L}
    (ha : UOConverges x a) (hb : UOConverges x b) : a = b := by
  have hclip : ∀ s t : L, s ≤ t → clipBotSup s t a = clipBotSup s t b := fun s t hst ↦
    (ha s t hst).unique (hb s t hst)
  have h1 := hclip (a ⊓ b) (a ⊔ b) inf_le_sup
  have ha_eq : clipBotSup (a ⊓ b) (a ⊔ b) a = a :=
    clipBotSup_of_mem_Icc ⟨inf_le_left, le_sup_left⟩
  have hb_eq : clipBotSup (a ⊓ b) (a ⊔ b) b = b :=
    clipBotSup_of_mem_Icc ⟨inf_le_right, le_sup_right⟩
  exact ha_eq.symm.trans (h1.trans hb_eq)

/-- On a bounded lattice, unbounded order convergence implies order convergence. -/
theorem UOConverges.orderConverges [BoundedOrder L] {x : Γ → L} {a : L}
    (hx : UOConverges x a) : OrderConverges x a := by
  simpa only [clipBotSup_of_mem_Icc ⟨(bot_le : ⊥ ≤ _), (le_top : _ ≤ ⊤)⟩] using
    hx ⊥ ⊤ bot_le

/-- If `x γ` unbounded order converges to `a` and eventually satisfies `x γ ≤ u`, then `a ≤ u`. -/
theorem UOConverges.eventually_le_imp_le [IsDirectedOrder Γ] {x : Γ → L} {a u : L}
    (hx : UOConverges x a) (hle : ∃ γ₀ : Γ, ∀ γ ≥ γ₀, x γ ≤ u) : a ≤ u := by
  let s := u ⊓ a
  let t := u ⊔ a
  have hst : s ≤ t := inf_le_sup
  have hconv := hx s t hst
  obtain ⟨γ₀, hγ₀⟩ := hle
  have hclip_le : ∃ γ₁ : Γ, ∀ γ ≥ γ₁, clipBotSup s t (x γ) ≤ clipBotSup s t u := by
    refine ⟨γ₀, fun γ hγ ↦ clipBotSup_monotone s t (hγ₀ γ hγ)⟩
  have hres : clipBotSup s t a ≤ clipBotSup s t u := hconv.eventually_le_imp_le hclip_le
  have ha_eq : clipBotSup s t a = a := clipBotSup_of_mem_Icc ⟨inf_le_right, le_sup_right⟩
  have hu_eq : clipBotSup s t u = u := clipBotSup_of_mem_Icc ⟨inf_le_left, le_sup_left⟩
  rwa [ha_eq, hu_eq] at hres

/-- If `x γ` unbounded order converges to `a` and eventually satisfies `u ≤ x γ`, then `u ≤ a`. -/
theorem UOConverges.eventually_ge_imp_ge [IsDirectedOrder Γ] {x : Γ → L} {a u : L}
    (hx : UOConverges x a) (hge : ∃ γ₀ : Γ, ∀ γ ≥ γ₀, u ≤ x γ) : u ≤ a := by
  let s := u ⊓ a
  let t := u ⊔ a
  have hst : s ≤ t := inf_le_sup
  have hconv := hx s t hst
  obtain ⟨γ₀, hγ₀⟩ := hge
  have hclip_ge : ∃ γ₁ : Γ, ∀ γ ≥ γ₁, clipBotSup s t u ≤ clipBotSup s t (x γ) := by
    refine ⟨γ₀, fun γ hγ ↦ clipBotSup_monotone s t (hγ₀ γ hγ)⟩
  have hres : clipBotSup s t u ≤ clipBotSup s t a := hconv.eventually_ge_imp_ge hclip_ge
  have ha_eq : clipBotSup s t a = a := clipBotSup_of_mem_Icc ⟨inf_le_right, le_sup_right⟩
  have hu_eq : clipBotSup s t u = u := clipBotSup_of_mem_Icc ⟨inf_le_left, le_sup_left⟩
  rwa [ha_eq, hu_eq] at hres

/-- If a monotone net unbounded order converges to `a`, then `IsLUB (Set.range x) a`. -/
theorem UOConverges.isLUB_of_monotone [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → L} {a : L}
    (hmono : Monotone x) (hx : UOConverges x a) : IsLUB (Set.range x) a := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨γ₀, rfl⟩
    exact hx.eventually_ge_imp_ge ⟨γ₀, fun γ hγ ↦ hmono hγ⟩
  · intro u hu
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    exact hx.eventually_le_imp_le ⟨γ₀, fun γ _ ↦ hu ⟨γ, rfl⟩⟩

/-- If an antitone net unbounded order converges to `a`, then `IsGLB (Set.range x) a`. -/
theorem UOConverges.isGLB_of_antitone [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → L} {a : L}
    (hanti : Antitone x) (hx : UOConverges x a) : IsGLB (Set.range x) a := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨γ₀, rfl⟩
    exact hx.eventually_le_imp_le ⟨γ₀, fun γ hγ ↦ hanti hγ⟩
  · intro u hu
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    exact hx.eventually_ge_imp_ge ⟨γ₀, fun γ _ ↦ hu ⟨γ, rfl⟩⟩

/-- Monotone cofinal reindexing preserves unbounded order convergence. -/
theorem UOConverges.comp_cofinal {Ω : Type*} [Preorder Ω]
    {x : Γ → L} {a : L} (hx : UOConverges x a) {φ : Ω → Γ} (hφ : Monotone φ)
    (hcof : ∀ γ : Γ, ∃ ω : Ω, γ ≤ φ ω) :
    UOConverges (x ∘ φ) a :=
  fun s t hst ↦ (hx s t hst).comp_cofinal hφ hcof

section Distrib

variable {D : Type*} [DistribLattice D]

/-- In a distributive lattice, the condition `s ≤ t` in `PaperLib.Order.UOConverges` is redundant
for `clipBotSup`. -/
theorem uoConverges_iff_forall_clipBotSup {x : Γ → D} {a : D} :
    UOConverges x a ↔
      ∀ s t : D, OrderConverges (fun γ ↦ clipBotSup s t (x γ)) (clipBotSup s t a) := by
  refine ⟨fun h s t ↦ ?_, fun h s t _ ↦ h s t⟩
  have h1 := h s (s ⊔ t) le_sup_left
  have hfun : (fun γ ↦ clipBotSup s t (x γ)) = fun γ ↦ clipBotSup s (s ⊔ t) (x γ) := by
    funext γ
    exact clipBotSup_eq_clipBotSup_sup_right s t (x γ)
  rw [hfun, clipBotSup_eq_clipBotSup_sup_right s t a]
  exact h1

/-- In a distributive lattice, `PaperLib.Order.UOConverges` is equivalent to order convergence of
`clipTopInf s t (x γ)` for all `s, t : D`. -/
theorem uoConverges_iff_forall_clipTopInf {x : Γ → D} {a : D} :
    UOConverges x a ↔
      ∀ s t : D, OrderConverges (fun γ ↦ clipTopInf s t (x γ)) (clipTopInf s t a) := by
  rw [uoConverges_iff_forall_clipBotSup]
  refine ⟨fun h s t ↦ ?_, fun h s t ↦ ?_⟩
  · have h1 := h (s ⊓ t) t
    have hfun : (fun γ ↦ clipTopInf s t (x γ)) = fun γ ↦ clipBotSup (s ⊓ t) t (x γ) := by
      funext γ
      exact clipTopInf_eq_clipBotSup_inf_left s t (x γ)
    rw [hfun, clipTopInf_eq_clipBotSup_inf_left s t a]
    exact h1
  · have h1 := h s (s ⊔ t)
    have hfun : (fun γ ↦ clipBotSup s t (x γ)) = fun γ ↦ clipTopInf s (s ⊔ t) (x γ) := by
      funext γ
      exact clipBotSup_eq_clipTopInf_sup_right s t (x γ)
    rw [hfun, clipBotSup_eq_clipTopInf_sup_right s t a]
    exact h1

/-- In a distributive lattice, unbounded order convergence is self-dual. -/
theorem uoConverges_toDual_iff {x : Γ → D} {a : D} :
    UOConverges (fun γ ↦ OrderDual.toDual (x γ)) (OrderDual.toDual a) ↔ UOConverges x a := by
  rw [uoConverges_iff_forall_clipBotSup, uoConverges_iff_forall_clipTopInf]
  constructor
  · intro h s t
    have h1 := h (OrderDual.toDual t) (OrderDual.toDual s)
    refine orderConverges_toDual_iff.mp ?_
    have hfun : (fun γ ↦ OrderDual.toDual (clipTopInf s t (x γ))) =
        fun γ ↦ clipBotSup (OrderDual.toDual t) (OrderDual.toDual s) (OrderDual.toDual (x γ)) := by
      funext γ
      exact toDual_clipTopInf s t (x γ)
    rw [hfun, toDual_clipTopInf s t a]
    exact h1
  · intro h s t
    have h1 := h (OrderDual.ofDual t) (OrderDual.ofDual s)
    have h2 := orderConverges_toDual_iff.mpr h1
    have hfun : (fun γ ↦ OrderDual.toDual (clipTopInf (OrderDual.ofDual t) (OrderDual.ofDual s)
        (x γ))) = fun γ ↦ clipBotSup s t (OrderDual.toDual (x γ)) := by
      funext γ
      simp only [toDual_clipTopInf, OrderDual.toDual_ofDual]
    have ha : OrderDual.toDual (clipTopInf (OrderDual.ofDual t) (OrderDual.ofDual s) a) =
        clipBotSup s t (OrderDual.toDual a) := by
      simp only [toDual_clipTopInf, OrderDual.toDual_ofDual]
    rwa [hfun, ha] at h2

end Distrib

end UOConvergesProps

/-! ### Papangelou's Equivalence in Commutative Lattice-Ordered Groups -/

section CommLGroup

variable {Γ G : Type*} [Preorder Γ]
  [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Translation preserves order convergence in an ordered additive commutative group. -/
theorem OrderConverges.add_const {x : Γ → G} {a : G} (c : G) (hx : OrderConverges x a) :
    OrderConverges (fun γ ↦ x γ + c) (a + c) := by
  let e : G →o G := ⟨fun y ↦ y + c, fun _ _ h ↦ add_le_add_left h c⟩
  exact hx.comp_of_regular e
    (fun S s hS ↦ (OrderIso.addRight c).isLUB_image'.mpr hS)
    (fun S s hS ↦ (OrderIso.addRight c).isGLB_image'.mpr hS)

/-- Negation preserves order convergence in an ordered additive commutative group. -/
theorem OrderConverges.neg {x : Γ → G} {a : G} (hx : OrderConverges x a) :
    OrderConverges (fun γ ↦ -x γ) (-a) := by
  obtain ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, h_ev⟩ := hx
  refine ⟨Neg.neg '' N, Neg.neg '' M, hNne.image _, ?_, ?_, hMne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
    obtain ⟨n₃, hn₃, h₁, h₂⟩ := hNdir n₁ hn₁ n₂ hn₂
    exact ⟨-n₃, Set.mem_image_of_mem _ hn₃, neg_le_neg h₁, neg_le_neg h₂⟩
  · refine ⟨by rintro _ ⟨n, hn, rfl⟩; exact neg_le_neg (hNglb.1 hn), fun w hw ↦ ?_⟩
    exact neg_le.mp (hNglb.2 fun n hn ↦ neg_le.mp (hw ⟨n, hn, rfl⟩))
  · rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
    obtain ⟨m₃, hm₃, h₁, h₂⟩ := hMdir m₁ hm₁ m₂ hm₂
    exact ⟨-m₃, Set.mem_image_of_mem _ hm₃, neg_le_neg h₁, neg_le_neg h₂⟩
  · refine ⟨by rintro _ ⟨m, hm, rfl⟩; exact neg_le_neg (hMlub.1 hm), fun w hw ↦ ?_⟩
    exact le_neg.mp (hMlub.2 fun m hm ↦ le_neg.mp (hw ⟨m, hm, rfl⟩))
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := h_ev m hm n hn
    exact ⟨γ₀, fun γ hγ ↦ ⟨neg_le_neg (hγ₀ γ hγ).2, neg_le_neg (hγ₀ γ hγ).1⟩⟩

/-- Order convergence `x γ →^O a` in an ordered additive commutative group is equivalent to
`x γ - a →^O 0`. -/
theorem orderConverges_iff_sub_zero {x : Γ → G} {a : G} :
    OrderConverges x a ↔ OrderConverges (fun γ ↦ x γ - a) 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [sub_eq_add_neg, add_neg_cancel] using h.add_const (-a)
  · simpa only [sub_add_cancel, zero_add] using h.add_const a

private lemma abs_clipBotSup_sub_le {s t x y : G} (hst : s ≤ t) :
    |clipBotSup s t y - clipBotSup s t x| ≤ |y - x| ⊓ (t - s) := by
  have hy_mem := clipBotSup_mem_Icc hst y
  have hx_mem := clipBotSup_mem_Icc hst x
  have hts : |clipBotSup s t y - clipBotSup s t x| ≤ t - s := by
    refine abs_le'.mpr ⟨sub_le_sub hy_mem.2 hx_mem.1, ?_⟩
    rw [neg_sub]
    exact sub_le_sub hx_mem.2 hy_mem.1
  have hbirk : |clipBotSup s t y - clipBotSup s t x| ≤ |y - x| :=
    (abs_sup_sub_sup_le_abs (y ⊓ t) (x ⊓ t) s).trans (abs_inf_sub_inf_le_abs y x t)
  exact le_inf hbirk hts

private lemma abs_clipBotSup_sub_neg_eq_abs_inf {d u : G} (hu : 0 ≤ u) :
    |((d ⊓ u) ⊔ (-u))| = |d| ⊓ u := by
  let _inst : DistribLattice G := AddCommGroup.toDistribLattice G
  let w := (d ⊓ u) ⊔ (-u)
  have h1 : w ≤ |d| ⊓ u := sup_le (inf_le_inf_right u (le_abs_self d))
    (le_inf ((neg_nonpos.mpr hu).trans (abs_nonneg d)) (neg_le_self hu))
  have h2 : -w ≤ |d| ⊓ u := by
    have hnw : -w = ((-d) ⊔ (-u)) ⊓ u := by
      simp only [w, neg_sup, neg_inf, neg_neg]
    rw [hnw]
    exact inf_le_inf_right u (sup_le (neg_le_abs d) ((neg_nonpos.mpr hu).trans (abs_nonneg d)))
  have hle : |w| ≤ |d| ⊓ u := abs_le'.mpr ⟨h1, h2⟩
  have hge : |d| ⊓ u ≤ |w| := by
    have habs : |d| = d ⊔ (-d) := rfl
    rw [habs, @inf_sup_right G _inst d (-d) u]
    refine sup_le ?_ ?_
    · exact (le_sup_left : d ⊓ u ≤ w).trans (le_abs_self w)
    · have hnw : -w = ((-d) ⊔ (-u)) ⊓ u := by
        simp only [w, neg_sup, neg_inf, neg_neg]
      have hle_nw : (-d) ⊓ u ≤ -w := by
        rw [hnw]
        exact inf_le_inf_right u le_sup_left
      exact hle_nw.trans (neg_le_abs w)
  exact le_antisymm hle hge

private lemma orderConverges_abs_iff_zero [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → G} :
    OrderConverges x 0 ↔ OrderConverges (fun γ ↦ |x γ|) 0 := by
  let _inst : IsInfiniteDistrib G := IsInfiniteDistrib.of_orderedAddCommGroup G
  constructor
  · intro hx
    have hneg : OrderConverges (fun γ ↦ -x γ) 0 := by
      simpa only [neg_zero] using OrderConverges.neg hx
    obtain ⟨M, N, hMne, _, _, hNne, hNdir, hNglb, h_ev⟩ := hx
    obtain ⟨Mn, Nn, hMnne, _, _, hNnne, hNndir, hNnglb, hn_ev⟩ := hneg
    refine ⟨{0}, {n ⊔ n' | (n ∈ N) (n' ∈ Nn)}, Set.singleton_nonempty 0, directedOn_singleton _,
      isLUB_singleton, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := hNne
      obtain ⟨n₀', hn₀'⟩ := hNnne
      exact ⟨n₀ ⊔ n₀', n₀, hn₀, n₀', hn₀', rfl⟩
    · rintro _ ⟨n₁, hn₁, n₁', hn₁', rfl⟩ _ ⟨n₂, hn₂, n₂', hn₂', rfl⟩
      obtain ⟨n₃, hn₃, h₁, h₂⟩ := hNdir n₁ hn₁ n₂ hn₂
      obtain ⟨n₃', hn₃', h₁', h₂'⟩ := hNndir n₁' hn₁' n₂' hn₂'
      exact ⟨n₃ ⊔ n₃', ⟨n₃, hn₃, n₃', hn₃', rfl⟩,
        sup_le_sup h₁ h₁', sup_le_sup h₂ h₂'⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨n, hn, n', _hn', rfl⟩
        exact le_sup_of_le_left (hNglb.1 hn)
      · intro w hw
        have h1 : ∀ n ∈ N, IsGLB ((n ⊔ ·) '' Nn) (n ⊔ 0) := fun n _ ↦
          IsMeetInfiniteDistrib.isGLB_sup_image n hNnglb
        have h2 : ∀ n ∈ N, w ≤ n := fun n hn ↦ by
          have hw' : w ∈ lowerBounds ((n ⊔ ·) '' Nn) := by
            rintro _ ⟨n', hn', rfl⟩
            exact hw ⟨n, hn, n', hn', rfl⟩
          exact le_trans ((h1 n hn).2 hw') (by rw [sup_of_le_left (hNglb.1 hn)])
        exact hNglb.2 h2
    · rintro m rfl _ ⟨n, hn, n', hn', rfl⟩
      obtain ⟨m₀, hm₀⟩ := hMne
      obtain ⟨mn₀, hmn₀⟩ := hMnne
      obtain ⟨γ₁, hγ₁⟩ := h_ev m₀ hm₀ n hn
      obtain ⟨γ₂, hγ₂⟩ := hn_ev mn₀ hmn₀ n' hn'
      obtain ⟨γ₀, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
      refine ⟨γ₀, fun γ hγ ↦ ⟨abs_nonneg _, ?_⟩⟩
      exact abs_le'.mpr ⟨(hγ₁ γ (h₁.trans hγ)).2.trans le_sup_left,
        (hγ₂ γ (h₂.trans hγ)).2.trans le_sup_right⟩
  · intro habs
    have hneg := OrderConverges.neg habs
    rw [neg_zero] at hneg
    exact hneg.squeeze habs fun γ ↦ ⟨neg_le.mp (neg_le_abs (x γ)), le_abs_self (x γ)⟩

/-- **Papangelou's equivalence**: in a commutative lattice-ordered abelian group `G`, a net
`x : Γ → G` unbounded order converges to `a` if and only if `|x γ - a| ⊓ u` order converges
to `0` for every `0 ≤ u`. -/
theorem uoConverges_iff_abs_sub_inf_orderConverges [Nonempty Γ] [IsDirectedOrder Γ]
    {x : Γ → G} {a : G} :
    UOConverges x a ↔ ∀ u : G, 0 ≤ u → OrderConverges (fun γ ↦ |x γ - a| ⊓ u) 0 := by
  constructor
  · intro hx u hu
    have hst : a - u ≤ a + u := (sub_le_self a hu).trans (le_add_of_nonneg_right hu)
    have h1 := hx (a - u) (a + u) hst
    have ha_eq : clipBotSup (a - u) (a + u) a = a :=
      clipBotSup_of_mem_Icc ⟨sub_le_self a hu, le_add_of_nonneg_right hu⟩
    rw [ha_eq, orderConverges_iff_sub_zero] at h1
    have hfun : (fun γ ↦ clipBotSup (a - u) (a + u) (x γ) - a) =
        fun γ ↦ ((x γ - a) ⊓ u) ⊔ (-u) := by
      funext γ
      simp only [clipBotSup_apply]
      rw [sub_eq_add_neg, sup_add, inf_add]
      have h1' : a + u + -a = u := by rw [add_comm a u, add_assoc, add_neg_cancel, add_zero]
      have h2' : a - u + -a = -u := by
        rw [sub_eq_add_neg, add_comm a (-u), add_assoc, add_neg_cancel, add_zero]
      rw [← sub_eq_add_neg, h1', h2']
    rw [hfun, orderConverges_abs_iff_zero] at h1
    have hfun2 : (fun γ ↦ |((x γ - a) ⊓ u) ⊔ (-u)|) = fun γ ↦ |x γ - a| ⊓ u := by
      funext γ
      exact abs_clipBotSup_sub_neg_eq_abs_inf hu
    rwa [hfun2] at h1
  · intro hu s t hst
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hconv := hu (t - s) hts
    have habs : OrderConverges (fun γ ↦ |clipBotSup s t (x γ) - clipBotSup s t a|) 0 :=
      (orderConverges_const (0 : G)).squeeze hconv fun γ ↦
        ⟨abs_nonneg _, abs_clipBotSup_sub_le hst⟩
    exact orderConverges_iff_sub_zero.mpr (orderConverges_abs_iff_zero.mpr habs)

end CommLGroup

/-! ### Product Nets, Order Continuity, and Infinite Distributivity -/

section InfiniteDistribTheory

/-- Product-net join closure under order convergence in an infinitely distributive lattice. -/
theorem OrderConverges.prod_sup {Γ Ω L : Type*}
    [Preorder Γ] [Preorder Ω]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {y : Ω → L} {a b : L}
    (hx : OrderConverges x a) (hy : OrderConverges y b) :
    OrderConverges (fun p : Γ × Ω ↦ x p.1 ⊔ y p.2) (a ⊔ b) := by
  obtain ⟨Mx, Nx, hMxne, hMxdir, hMxlub, hNxne, hNxdir, hNxglb, hx_ev⟩ := hx
  obtain ⟨My, Ny, hMyne, hMydir, hMylub, hNyne, hNydir, hNyglb, hy_ev⟩ := hy
  let M : Set L := {m₁ ⊔ m₂ | (m₁ ∈ Mx) (m₂ ∈ My)}
  let N : Set L := {n₁ ⊔ n₂ | (n₁ ∈ Nx) (n₂ ∈ Ny)}
  refine ⟨M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m₁, hm₁⟩ := hMxne
    obtain ⟨m₂, hm₂⟩ := hMyne
    exact ⟨m₁ ⊔ m₂, m₁, hm₁, m₂, hm₂, rfl⟩
  · rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩ _ ⟨m₁', hm₁', m₂', hm₂', rfl⟩
    obtain ⟨m₁'', hm₁'', h₁, h₁'⟩ := hMxdir m₁ hm₁ m₁' hm₁'
    obtain ⟨m₂'', hm₂'', h₂, h₂'⟩ := hMydir m₂ hm₂ m₂' hm₂'
    exact ⟨m₁'' ⊔ m₂'', ⟨m₁'', hm₁'', m₂'', hm₂'', rfl⟩,
      sup_le_sup h₁ h₂, sup_le_sup h₁' h₂'⟩
  · refine ⟨by rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact sup_le_sup (hMxlub.1 hm₁) (hMylub.1 hm₂),
      fun w hw ↦ ?_⟩
    have ha : a ≤ w := hMxlub.2 fun m₁ hm₁ ↦ by
      obtain ⟨m₂, hm₂⟩ := hMyne
      exact le_sup_left.trans (hw ⟨m₁, hm₁, m₂, hm₂, rfl⟩)
    have hb : b ≤ w := hMylub.2 fun m₂ hm₂ ↦ by
      obtain ⟨m₁, hm₁⟩ := hMxne
      exact le_sup_right.trans (hw ⟨m₁, hm₁, m₂, hm₂, rfl⟩)
    exact sup_le ha hb
  · obtain ⟨n₁, hn₁⟩ := hNxne
    obtain ⟨n₂, hn₂⟩ := hNyne
    exact ⟨n₁ ⊔ n₂, n₁, hn₁, n₂, hn₂, rfl⟩
  · rintro _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩ _ ⟨n₁', hn₁', n₂', hn₂', rfl⟩
    obtain ⟨n₁'', hn₁'', h₁, h₁'⟩ := hNxdir n₁ hn₁ n₁' hn₁'
    obtain ⟨n₂'', hn₂'', h₂, h₂'⟩ := hNydir n₂ hn₂ n₂' hn₂'
    exact ⟨n₁'' ⊔ n₂'', ⟨n₁'', hn₁'', n₂'', hn₂'', rfl⟩,
      sup_le_sup h₁ h₂, sup_le_sup h₁' h₂'⟩
  · refine ⟨by rintro _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩; exact sup_le_sup (hNxglb.1 hn₁) (hNyglb.1 hn₂),
      fun w hw ↦ ?_⟩
    have h1 : ∀ n₁ ∈ Nx, w ≤ n₁ ⊔ b := fun n₁ hn₁ ↦ by
      have hglb := IsMeetInfiniteDistrib.isGLB_sup_image n₁ hNyglb
      refine hglb.2 ?_
      rintro _ ⟨n₂, hn₂, rfl⟩
      exact hw ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    have hglb2 := isGLB_sup_image_right b hNxglb
    refine hglb2.2 ?_
    rintro _ ⟨n₁, hn₁, rfl⟩
    exact h1 n₁ hn₁
  · rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩ _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := hx_ev m₁ hm₁ n₁ hn₁
    obtain ⟨ω₀, hω₀⟩ := hy_ev m₂ hm₂ n₂ hn₂
    exact ⟨(γ₀, ω₀), fun p hp ↦ ⟨sup_le_sup (hγ₀ p.1 hp.1).1 (hω₀ p.2 hp.2).1,
      sup_le_sup (hγ₀ p.1 hp.1).2 (hω₀ p.2 hp.2).2⟩⟩

/-- Product-net meet closure under order convergence in an infinitely distributive lattice. -/
theorem OrderConverges.prod_inf {Γ Ω L : Type*}
    [Preorder Γ] [Preorder Ω]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {y : Ω → L} {a b : L}
    (hx : OrderConverges x a) (hy : OrderConverges y b) :
    OrderConverges (fun p : Γ × Ω ↦ x p.1 ⊓ y p.2) (a ⊓ b) := by
  refine orderConverges_toDual_iff.mp ?_
  exact (orderConverges_toDual_iff.mpr hx).prod_sup (orderConverges_toDual_iff.mpr hy)

/-- Binary join with a constant preserves order convergence in an infinitely distributive
lattice. -/
theorem OrderConverges.sup_const {Γ L : Type*} [Preorder Γ]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {a : L} (c : L) (hx : OrderConverges x a) :
    OrderConverges (fun γ ↦ x γ ⊔ c) (a ⊔ c) :=
  OrderConverges.comp_cofinal (hx.prod_sup (orderConverges_const (Γ := Unit) c))
    (φ := fun γ : Γ ↦ (γ, ())) (fun _ _ h ↦ ⟨h, le_rfl⟩)
    (fun p ↦ ⟨p.1, le_rfl, Subsingleton.le _ _⟩)

/-- Binary meet with a constant preserves order convergence in an infinitely distributive
lattice. -/
theorem OrderConverges.inf_const {Γ L : Type*} [Preorder Γ]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {a : L} (c : L) (hx : OrderConverges x a) :
    OrderConverges (fun γ ↦ x γ ⊓ c) (a ⊓ c) :=
  OrderConverges.comp_cofinal (hx.prod_inf (orderConverges_const (Γ := Unit) c))
    (φ := fun γ : Γ ↦ (γ, ())) (fun _ _ h ↦ ⟨h, le_rfl⟩)
    (fun p ↦ ⟨p.1, le_rfl, Subsingleton.le _ _⟩)

/-- In an infinitely distributive lattice, order convergence implies unbounded order convergence
(for nets in any universe). -/
theorem OrderConverges.uoConverges {Γ L : Type*} [Preorder Γ]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {a : L} (hx : OrderConverges x a) :
    UOConverges x a := fun s t _ ↦
  (hx.inf_const t).sup_const s

/-- Product-net join closure under unbounded order convergence in an infinitely distributive
lattice. -/
theorem UOConverges.prod_sup {Γ Ω L : Type*}
    [Preorder Γ] [Preorder Ω]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {y : Ω → L} {a b : L}
    (hx : UOConverges x a) (hy : UOConverges y b) :
    UOConverges (fun p : Γ × Ω ↦ x p.1 ⊔ y p.2) (a ⊔ b) := by
  let _inst : DistribLattice L := IsInfiniteDistrib.toDistribLattice
  rw [uoConverges_iff_forall_clipBotSup]
  intro s t
  have h1 := (uoConverges_iff_forall_clipBotSup.mp hx) s t
  have h2 := (uoConverges_iff_forall_clipBotSup.mp hy) s t
  have hsup := h1.prod_sup h2
  have hfun : (fun p : Γ × Ω ↦ clipBotSup s t (x p.1) ⊔ clipBotSup s t (y p.2)) =
      fun p : Γ × Ω ↦ clipBotSup s t (x p.1 ⊔ y p.2) := by
    funext p
    exact ((clipBotSupHom s t).map_sup' (x p.1) (y p.2)).symm
  have ha : clipBotSup s t a ⊔ clipBotSup s t b = clipBotSup s t (a ⊔ b) :=
    ((clipBotSupHom s t).map_sup' a b).symm
  rwa [hfun, ha] at hsup

/-- Product-net meet closure under unbounded order convergence in an infinitely distributive
lattice. -/
theorem UOConverges.prod_inf {Γ Ω L : Type*}
    [Preorder Γ] [Preorder Ω]
    [Lattice L] [IsInfiniteDistrib L] {x : Γ → L} {y : Ω → L} {a b : L}
    (hx : UOConverges x a) (hy : UOConverges y b) :
    UOConverges (fun p : Γ × Ω ↦ x p.1 ⊓ y p.2) (a ⊓ b) := by
  let _inst : DistribLattice L := IsInfiniteDistrib.toDistribLattice
  refine uoConverges_toDual_iff.mp ?_
  exact (uoConverges_toDual_iff.mpr hx).prod_sup (uoConverges_toDual_iff.mpr hy)

private lemma isJoinInfiniteDistrib_of_isUOOrderContinuous {L : Type u} [Lattice L]
    (hdist : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    (hcont : IsUOOrderContinuous L) : IsJoinInfiniteDistrib L := by
  classical
  refine ⟨fun y {S} {u} hS ↦ ?_⟩
  by_cases hS_empty : S = ∅
  · subst hS_empty
    refine ⟨by rintro _ ⟨_, hmem, _⟩; exact False.elim hmem, fun w _ ↦ ?_⟩
    exact inf_le_right.trans (hS.2 fun _ hmem ↦ False.elim hmem)
  · obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
    let Γ := {B : Finset L // B.Nonempty ∧ (B : Set L) ⊆ S}
    let _ : Preorder Γ := Preorder.lift (fun B : Γ ↦ B.1)
    let _ : Nonempty Γ := ⟨⟨{a₀}, Finset.singleton_nonempty a₀, by simpa using ha₀⟩⟩
    let _ : IsDirectedOrder Γ :=
      ⟨fun B₁ B₂ ↦ ⟨⟨B₁.1 ∪ B₂.1, B₁.2.1.mono Finset.subset_union_left,
        by simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨B₁.2.2, B₂.2.2⟩⟩,
        Finset.subset_union_left, Finset.subset_union_right⟩⟩
    let x : Γ → L := fun B ↦ B.1.sup' B.2.1 id
    have hx_mono : Monotone x := fun B₁ B₂ hle ↦
      Finset.sup'_le B₁.2.1 id fun b hb ↦ Finset.le_sup' id (hle hb)
    have hx_lub : IsLUB (Set.range x) u := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨B, rfl⟩
        exact Finset.sup'_le B.2.1 id fun b hb ↦ hS.1 (B.2.2 hb)
      · refine hS.2 fun s hs ↦ ?_
        have hmem : x ⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩ ≤ w :=
          hw ⟨⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩, rfl⟩
        simpa only [x, Finset.sup'_singleton, id_eq] using hmem
    have hO : OrderConverges x u := OrderConverges.of_monotone_isLUB hx_mono hx_lub
    have hUO : UOConverges x u := hcont x u hO
    have hst : a₀ ⊓ y ≤ y := inf_le_right
    have hclip_conv := hUO (a₀ ⊓ y) y hst
    have hclip_mono : Monotone (fun B ↦ clipBotSup (a₀ ⊓ y) y (x B)) :=
      fun B₁ B₂ hle ↦ clipBotSup_monotone (a₀ ⊓ y) y (hx_mono hle)
    have hclip_lub := hclip_conv.isLUB_of_monotone hclip_mono
    have hu_eq : clipBotSup (a₀ ⊓ y) y u = u ⊓ y := by
      rw [clipBotSup_apply, sup_eq_left.mpr (inf_le_inf_right y (hS.1 ha₀))]
    rw [hu_eq] at hclip_lub
    refine ⟨by rintro _ ⟨b, hb, rfl⟩; exact inf_le_inf_left y (hS.1 hb), fun w hw ↦ ?_⟩
    rw [inf_comm y u]
    refine hclip_lub.2 ?_
    rintro _ ⟨B, rfl⟩
    dsimp only
    rw [clipBotSup_apply]
    refine sup_le ?_ (by rw [inf_comm]; exact hw ⟨a₀, ha₀, rfl⟩)
    have hfin_sup : ∀ (F : Finset L) (hF : F.Nonempty), (F : Set L) ⊆ S →
        F.sup' hF id ⊓ y ≤ w := fun F hF hFS ↦ by
      induction hF using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.sup'_singleton, id_eq]
        rw [inf_comm]
        exact hw ⟨a, hFS (Finset.mem_singleton_self a), rfl⟩
      | cons a s ha hs ih =>
        rw [Finset.sup'_cons hs, id_eq, inf_comm, hdist y a (s.sup' hs id)]
        refine sup_le (hw ⟨a, hFS (Finset.mem_cons_self a s), rfl⟩) ?_
        rw [inf_comm]
        exact ih (fun z hz ↦ hFS (Finset.mem_cons_of_mem hz))
    exact hfin_sup B.1 B.2.1 B.2.2

/-- A distributive lattice `L` is infinitely distributive if and only if unbounded order
convergence is order continuous on `L`. -/
theorem isInfiniteDistrib_iff_isUOOrderContinuous {L : Type u} [DistribLattice L] :
    IsInfiniteDistrib L ↔ IsUOOrderContinuous L := by
  refine ⟨fun h {Γ} _ _ _ x a hx ↦ @OrderConverges.uoConverges _ _ _ _ h x a hx, fun hcont ↦ ?_⟩
  have hJ : IsJoinInfiniteDistrib L :=
    isJoinInfiniteDistrib_of_isUOOrderContinuous (fun a b c ↦ inf_sup_left a b c) hcont
  have hcont_dual : IsUOOrderContinuous Lᵒᵈ :=
    fun {Γ} _ _ _ x a hx s t _ ↦ by
      have hx' : OrderConverges (fun γ ↦ OrderDual.ofDual (x γ)) (OrderDual.ofDual a) :=
        orderConverges_toDual_iff.mp hx
      have huo : UOConverges (fun γ ↦ OrderDual.ofDual (x γ)) (OrderDual.ofDual a) :=
        hcont _ _ hx'
      have hclip := (uoConverges_iff_forall_clipTopInf.mp huo)
        (OrderDual.ofDual t) (OrderDual.ofDual s)
      have hdual := orderConverges_toDual_iff.mpr hclip
      have hfun : (fun γ ↦ OrderDual.toDual
          (clipTopInf (OrderDual.ofDual t) (OrderDual.ofDual s) (OrderDual.ofDual (x γ)))) =
          fun γ ↦ clipBotSup s t (x γ) := by
        funext γ
        simp only [toDual_clipTopInf, OrderDual.toDual_ofDual]
      have ha : OrderDual.toDual
          (clipTopInf (OrderDual.ofDual t) (OrderDual.ofDual s) (OrderDual.ofDual a)) =
          clipBotSup s t a := by
        simp only [toDual_clipTopInf, OrderDual.toDual_ofDual]
      change OrderConverges (fun γ ↦ clipBotSup s t (x γ)) (clipBotSup s t a)
      rwa [← hfun, ← ha]
  have hdist_dual : ∀ a b c : Lᵒᵈ, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := fun a b c ↦
    congrArg OrderDual.toDual
      (sup_inf_left (OrderDual.ofDual a) (OrderDual.ofDual b) (OrderDual.ofDual c))
  have hJ_dual : IsJoinInfiniteDistrib Lᵒᵈ :=
    isJoinInfiniteDistrib_of_isUOOrderContinuous hdist_dual hcont_dual
  have hM : IsMeetInfiniteDistrib L := by
    refine ⟨fun x {S} {a} hS ↦ ?_⟩
    have hlub : IsLUB (OrderDual.toDual '' S) (OrderDual.toDual a) :=
      ⟨fun _ ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hS.1 hy,
        fun _ hz ↦ hS.2 fun _ hy ↦ hz (Set.mem_image_of_mem _ hy)⟩
    have hinf := hJ_dual.isLUB_inf_image (OrderDual.toDual x) hlub
    refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact sup_le_sup_left (hS.1 hy) x, fun w hw ↦ ?_⟩
    exact hinf.2 fun _ ⟨_, ⟨y, hy, rfl⟩, hyeq⟩ ↦ hyeq ▸ hw ⟨y, hy, rfl⟩
  exact { toIsMeetInfiniteDistrib := hM, toIsJoinInfiniteDistrib := hJ }

/-- In an infinitely distributive lattice, an order-bounded net unbounded order converges to `c`
if and only if it order converges to `c`. -/
theorem uoConverges_iff_orderConverges_of_bdd {Γ L : Type*}
    [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] [Lattice L] [IsInfiniteDistrib L]
    {x : Γ → L} {a b c : L} (hbdd : ∀ γ : Γ, x γ ∈ Set.Icc a b) :
    UOConverges x c ↔ OrderConverges x c := by
  refine ⟨fun hUO ↦ ?_, fun hO ↦ hO.uoConverges⟩
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  have hca : a ≤ c := hUO.eventually_ge_imp_ge ⟨γ₀, fun γ _ ↦ (hbdd γ).1⟩
  have hcb : c ≤ b := hUO.eventually_le_imp_le ⟨γ₀, fun γ _ ↦ (hbdd γ).2⟩
  have hab : a ≤ b := hca.trans hcb
  have hconv := hUO a b hab
  have hfun : (fun γ ↦ clipBotSup a b (x γ)) = x := funext fun γ ↦
    clipBotSup_of_mem_Icc (hbdd γ)
  have hc_eq : clipBotSup a b c = c := clipBotSup_of_mem_Icc ⟨hca, hcb⟩
  rwa [hfun, hc_eq] at hconv

/-- In a bounded infinitely distributive lattice, unbounded order convergence coincides with
order convergence. -/
theorem uoConverges_iff_orderConverges {Γ L : Type*}
    [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] [Lattice L] [BoundedOrder L]
    [IsInfiniteDistrib L] {x : Γ → L} {c : L} :
    UOConverges x c ↔ OrderConverges x c :=
  uoConverges_iff_orderConverges_of_bdd fun _ ↦ ⟨bot_le, le_top⟩

end InfiniteDistribTheory

/-! ### Non-Vacuity and Separating Witnesses -/

section BasicWitnesses

private theorem orderConverges_inv_nat_real :
    OrderConverges (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 := by
  have hanti : Antitone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := fun m n hmn ↦ by
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hmn
    exact (inv_le_inv₀ (by positivity) hm).mpr hcast
  refine OrderConverges.of_antitone_isGLB hanti ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    positivity
  · intro w hw
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
    have hmem := hw ⟨n, rfl⟩
    have heq : 1 / ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [one_div]
    linarith

example : UOConverges (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 :=
  orderConverges_inv_nat_real.uoConverges

example : ¬ UOConverges (fun _ : ℕ ↦ (1 : ℝ)) 0 := fun h ↦ by
  have hzero : (1 : ℝ) = 0 := (h.unique (uoConverges_const (1 : ℝ))).symm
  norm_num at hzero

end BasicWitnesses

end PaperLib.Order
