module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.BipartiteCycle
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import Mathlib.Data.ZMod.Defs

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic

/-!
# Semi-Kernels, Grundy Functions, and Digraph Sums and Products

Semi-kernels, odd-cycle-free digraphs, Grundy functions, Cartesian sums, and generalized dependent
lexicographic products on directed graphs (`Digraph V`, permitting self-loops unless excluded
explicitly) over arbitrary and finite vertex types, building on `Digraph.IsIndepSet`,
`Digraph.IsKernelSet`, and `Digraph.IsKernelPerfect` from
`PaperLib.Combinatorics.Digraph.{QuasiKernel, KernelPerfect}`:

1. **Semi-kernels and Neumann-Lara's theorem**:
   `Digraph.IsSemiKernel` and Neumann-Lara's theorem
   (`Digraph.isKernelPerfect_of_forall_induce_exists_isSemiKernel`).
2. **Odd-cycle-free digraphs and Richardson's theorem**:
   `Digraph.HasNoOddCycle`, `Digraph.IndexedCycle` characterization, semi-kernel existence
   (`Digraph.exists_isSemiKernel_of_hasNoOddCycle`), and Richardson's theorem
   (`Digraph.isKernelPerfect_of_hasNoOddCycle`).
3. **Grundy functions and Berge's theorems**:
   `Digraph.IsGrundy`, `sInf` and contiguous-range characterizations, Berge's zero-fiber kernel
   (`Digraph.IsGrundy.isKernelSet_zeroFiber`) and kernel-peeling existence
   (`Digraph.IsKernelPerfect.exists_isGrundy`) theorems, uniqueness on finite acyclic digraphs
   (`Digraph.IsAcyclic.existsUnique_isGrundy`), and loopless-transitive / odd-cycle-free existence.
4. **Cartesian sums, Nim addition, generalized lexicographic products, and sharpness witnesses**:
   `Digraph.cartesianSum`, `Digraph.piCartesianSum`, the Berge–Sprague–Grundy bitwise-XOR theorems,
   `Digraph.sigmaLexProd` and `Digraph.sigmaLexProdConstIsoLexProd`, obstruction witnesses on
   `Digraph.cycTournamentFinThree`, and two distinct Grundy functions on
   `Digraph.directedCycleZModFour`.

## Main declarations

- `Digraph.IsSemiKernel`,
  `Digraph.isKernelPerfect_of_forall_induce_exists_isSemiKernel`,
  `Digraph.exists_isKernelSet_of_forall_induce_exists_isSemiKernel`
- `Digraph.HasNoOddCycle`,
  `Digraph.hasNoOddCycle_iff_isLoopless_and_forall_odd_isEmpty_indexedCycle`,
  `Digraph.exists_isSemiKernel_of_hasNoOddCycle`, `Digraph.isKernelPerfect_of_hasNoOddCycle`
- `Digraph.IsGrundy`, `Digraph.IsGrundy.apply_eq_sInf`, `Digraph.isGrundy_iff_forall_eq_sInf`,
  `Digraph.IsGrundy.range_eq_Iic`, `Digraph.IsGrundy.isKernelSet_zeroFiber`,
  `Digraph.IsKernelPerfect.exists_isGrundy`,
  `Digraph.IsAcyclic.existsUnique_isGrundy`, `Digraph.exists_isGrundy_of_isLoopless_isTrans`,
  `Digraph.exists_isGrundy_of_hasNoOddCycle`
- `Digraph.cartesianSum`, `Digraph.piCartesianSum`, `Digraph.IsGrundy.cartesianSum`,
  `Digraph.IsGrundy.piCartesianSum_fin`, `Digraph.exists_isGrundy_piCartesianSum_fin`,
  `Digraph.exists_isGrundy_piCartesianSum`, `Digraph.sigmaLexProd`,
  `Digraph.sigmaLexProdConstIsoLexProd`
- `Digraph.not_exists_isSemiKernel_cycTournamentFinThree`,
  `Digraph.not_exists_isGrundy_cycTournamentFinThree`, `Digraph.directedCycleZModFour`,
  `Digraph.hasNoOddCycle_directedCycleZModFour`, `Digraph.isKernelPerfect_directedCycleZModFour`,
  `Digraph.isGrundy_directedCycleZModFour_mod_two`,
  `Digraph.isGrundy_directedCycleZModFour_succ_mod_two`,
  `Digraph.exists_two_distinct_isGrundy_directedCycleZModFour`
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Independence, Kernels, Semi-Kernels, and Neumann-Lara's Theorem -/

section KernelsAndSemiKernels
variable {V W : Type*}

/-- No arc of `D` joins two vertices of an independent set `I`. -/
theorem IsIndepSet.not_adj {D : Digraph V} {I : Set V} (hI : D.IsIndepSet I) {u v : V}
    (hu : u ∈ I) (hv : v ∈ I) : ¬ D.Adj u v := hI hu hv

/-- A subset `I : Set X` is independent in `D.induce X` if and only if `Subtype.val '' I` is
independent in `D`. -/
theorem isIndepSet_induce_iff {D : Digraph V} {X : Set V} {I : Set X} :
    (D.induce X).IsIndepSet I ↔ D.IsIndepSet (Subtype.val '' I) :=
  IsIndepSet.induce_iff

/-- Every vertex outside a kernel `N` of `D` has an outgoing arc to some vertex in `N`. -/
theorem IsKernelSet.exists_adj_of_notMem {D : Digraph V} {N : Set V} (hN : D.IsKernelSet N)
    {z : V} (hz : z ∉ N) : ∃ y ∈ N, D.Adj z y :=
  (isKernelSet_iff_sdiff.mp hN).2 z hz

/-- The empty set `∅` is a kernel of `D` if and only if the vertex type `V` is empty. -/
theorem isKernelSet_empty_iff_isEmpty {D : Digraph V} : D.IsKernelSet ∅ ↔ IsEmpty V :=
  isKernelSet_empty_iff

/-- A subset `S : Set V` is a semi-kernel of a digraph `D` if `S` is nonempty, independent in `D`,
and every out-neighbor of a vertex in `S` has an outgoing arc back into `S`. -/
def IsSemiKernel (D : Digraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ D.IsIndepSet S ∧ ∀ ⦃x : V⦄, x ∈ S → ∀ ⦃z : V⦄, D.Adj x z → ∃ y ∈ S, D.Adj z y

/-- Definitional unfolding of `Digraph.IsSemiKernel`. -/
lemma isSemiKernel_def (D : Digraph V) (S : Set V) :
    D.IsSemiKernel S = (S.Nonempty ∧ D.IsIndepSet S ∧
      ∀ ⦃x : V⦄, x ∈ S → ∀ ⦃z : V⦄, D.Adj x z → ∃ y ∈ S, D.Adj z y) := rfl

@[simp, grind =] theorem isSemiKernel_iff {D : Digraph V} {S : Set V} :
    D.IsSemiKernel S ↔ S.Nonempty ∧ D.IsIndepSet S ∧
      ∀ ⦃x : V⦄, x ∈ S → ∀ ⦃z : V⦄, D.Adj x z → ∃ y ∈ S, D.Adj z y := .rfl

/-- Every semi-kernel is nonempty. -/
theorem IsSemiKernel.nonempty {D : Digraph V} {S : Set V} (hS : D.IsSemiKernel S) : S.Nonempty :=
  hS.1

/-- Every semi-kernel is independent in `D`. -/
theorem IsSemiKernel.isIndepSet {D : Digraph V} {S : Set V} (hS : D.IsSemiKernel S) :
    D.IsIndepSet S := hS.2.1

/-- Every out-neighbor `z` of a vertex `x` in a semi-kernel `S` has an outgoing arc into `S`. -/
theorem IsSemiKernel.exists_adj_of_adj {D : Digraph V} {S : Set V} (hS : D.IsSemiKernel S)
    {x z : V} (hx : x ∈ S) (hxz : D.Adj x z) : ∃ y ∈ S, D.Adj z y := hS.2.2 hx hxz

/-- On a nonempty vertex type, every kernel of `D` is a semi-kernel of `D`. -/
theorem IsKernelSet.isSemiKernel [Nonempty V] {D : Digraph V} {N : Set V} (hN : D.IsKernelSet N) :
    D.IsSemiKernel N :=
  ⟨hN.nonempty, hN.isIndepSet, fun _ hx _ hxz ↦
    hN.exists_adj_of_notMem fun hz ↦ hN.isIndepSet hx hz hxz⟩

/-- For any sink `v` of `D`, the singleton `{v}` is a semi-kernel of `D`. -/
theorem isSemiKernel_singleton_of_isSink {D : Digraph V} {v : V} (hv : D.IsSink v) :
    D.IsSemiKernel {v} :=
  ⟨Set.singleton_nonempty v, isIndepSet_singleton_iff.mpr (hv v),
    fun _ hx z hxz ↦ False.elim (hv z (hx ▸ hxz))⟩

/-- Digraph isomorphisms preserve and reflect semi-kernels. -/
theorem Iso.isSemiKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsSemiKernel (φ '' S) ↔ D.IsSemiKernel S := by
  refine ⟨fun ⟨hne, hind, habs⟩ ↦ ⟨hne.of_image, (φ.isIndepSet_image_iff).mp hind,
      fun x hx z hxz ↦ ?_⟩,
    fun ⟨hne, hind, habs⟩ ↦ ⟨hne.image φ, (φ.isIndepSet_image_iff).mpr hind, ?_⟩⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, hadj⟩ := habs ⟨x, hx, rfl⟩ (φ.map_rel_iff.mpr hxz)
    exact ⟨y, hy, φ.map_rel_iff.mp hadj⟩
  · rintro _ ⟨x, hx, rfl⟩ w hxw; obtain ⟨z, rfl⟩ := φ.surjective w
    obtain ⟨y, hy, hzy⟩ := habs hx (φ.map_rel_iff.mp hxw)
    exact ⟨φ y, ⟨y, hy, rfl⟩, φ.map_rel_iff.mpr hzy⟩

/-- **Neumann-Lara's theorem (1971)**: a finite digraph `D` is kernel-perfect whenever every
nonempty induced subdigraph of `D` possesses a semi-kernel. -/
theorem isKernelPerfect_of_forall_induce_exists_isSemiKernel [Finite V] {D : Digraph V}
    (h : ∀ X : Set V, X.Nonempty → ∃ S : Set X, (D.induce X).IsSemiKernel S) :
    D.IsKernelPerfect := by
  suffices hmain : ∀ (n : ℕ) (X : Set V), X.ncard = n → ∃ N : Set X, (D.induce X).IsKernelSet N from
    fun X ↦ hmain X.ncard X rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hcard
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · exact ⟨∅, isKernelSet_empty_iff_isEmpty.mpr inferInstance⟩
    obtain ⟨S₀, hS₀⟩ := h X hXne
    let S : Set V := Subtype.val '' S₀
    have hSX : S ⊆ X := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hS_ind : D.IsIndepSet S := isIndepSet_induce_iff.mp hS₀.isIndepSet
    have hS_abs : ∀ ⦃x : V⦄, x ∈ S → ∀ ⦃z : V⦄, z ∈ X → D.Adj x z → ∃ y ∈ S, D.Adj z y := by
      rintro _ ⟨x, hx, rfl⟩ z hzX hxz
      obtain ⟨y, hy, hzy⟩ := hS₀.exists_adj_of_adj hx (z := ⟨z, hzX⟩) (induce_adj.mpr hxz)
      exact ⟨y.1, ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩
    let U : Set V := {z ∈ X | z ∉ S ∧ ∀ y ∈ S, ¬ D.Adj z y}
    have hUX : U ⊂ X := by
      obtain ⟨x₀, hx₀⟩ := hS₀.nonempty
      exact ⟨fun _ hz ↦ hz.1, fun hsub ↦ (hsub x₀.2).2.1 ⟨x₀, hx₀, rfl⟩⟩
    obtain ⟨K₀, hK₀⟩ := ih U.ncard (hcard ▸ Set.ncard_lt_ncard hUX (Set.toFinite X)) U rfl
    let K : Set V := Subtype.val '' K₀
    have hKU : K ⊆ U := by rintro _ ⟨u, -, rfl⟩; exact u.2
    have hK_ind : D.IsIndepSet K := isIndepSet_induce_iff.mp hK₀.isIndepSet
    have hK_abs : ∀ ⦃z : V⦄, z ∈ U → z ∉ K → ∃ y ∈ K, D.Adj z y := by
      intro z hzU hzK
      obtain ⟨y, hy, hzy⟩ :=
        hK₀.exists_adj_of_notMem (z := ⟨z, hzU⟩) (fun hm ↦ hzK ⟨⟨z, hzU⟩, hm, rfl⟩)
      exact ⟨y.1, ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩
    refine ⟨{x : X | x.1 ∈ S ∪ K},
      isKernelSet_iff_sdiff.mpr ⟨fun a ha b hb hab ↦ ?_, fun z hzN ↦ ?_⟩⟩
    · have habD : D.Adj a.1 b.1 := induce_adj.mp hab
      rcases ha with haS | haK <;> rcases hb with hbS | hbK
      · exact hS_ind haS hbS habD
      · obtain ⟨y, hyS, hby⟩ := hS_abs haS (hKU hbK).1 habD
        exact (hKU hbK).2.2 y hyS hby
      · exact (hKU haK).2.2 b.1 hbS habD
      · exact hK_ind haK hbK habD
    · by_cases hex : ∃ y ∈ S, D.Adj z.1 y
      · obtain ⟨y, hyS, hzy⟩ := hex
        exact ⟨⟨y, hSX hyS⟩, .inl hyS, induce_adj.mpr hzy⟩
      · push Not at hex
        obtain ⟨y, hyK, hzy⟩ :=
          hK_abs ⟨z.2, fun h ↦ hzN (.inl h), hex⟩ (fun h ↦ hzN (.inr h))
        exact ⟨⟨y, (hKU hyK).1⟩, .inr hyK, induce_adj.mpr hzy⟩

/-- Every finite digraph whose nonempty induced subdigraphs all possess semi-kernels admits a
kernel. -/
theorem exists_isKernelSet_of_forall_induce_exists_isSemiKernel [Finite V] {D : Digraph V}
    (h : ∀ X : Set V, X.Nonempty → ∃ S : Set X, (D.induce X).IsSemiKernel S) :
    ∃ N : Set V, D.IsKernelSet N :=
  (isKernelPerfect_of_forall_induce_exists_isSemiKernel h).exists_isKernelSet

end KernelsAndSemiKernels

/-! ### 2. Odd-Cycle-Free Digraphs and Richardson's Theorem -/

section Richardson
variable {V W : Type*}

/-- A digraph `D` has no odd directed cycle (equivalently, no closed directed walk of odd length) if
every closed walk `w : TauCeti.ArrowWalk D.AdjHom v v` has even length. -/
def HasNoOddCycle (D : Digraph V) : Prop :=
  ∀ ⦃v : V⦄ (w : TauCeti.ArrowWalk D.AdjHom v v), Even w.length

/-- Definitional unfolding of `Digraph.HasNoOddCycle`. -/
lemma hasNoOddCycle_def (D : Digraph V) :
    D.HasNoOddCycle = ∀ ⦃v : V⦄ (w : TauCeti.ArrowWalk D.AdjHom v v), Even w.length := rfl

@[simp, grind =] theorem hasNoOddCycle_iff {D : Digraph V} :
    D.HasNoOddCycle ↔ ∀ ⦃v : V⦄ (w : TauCeti.ArrowWalk D.AdjHom v v), Even w.length := .rfl

/-- Every digraph without odd closed walks is loopless. -/
theorem HasNoOddCycle.isLoopless {D : Digraph V} (h : D.HasNoOddCycle) : D.IsLoopless := by
  intro v hv; have hev := h ((TauCeti.ArrowWalk.nil v).cons ⟨hv⟩)
  change Even 1 at hev; exact Nat.not_even_one hev

/-- Every induced subdigraph of a digraph without odd closed walks has no odd closed walk. -/
theorem HasNoOddCycle.induce {D : Digraph V} (h : D.HasNoOddCycle) (S : Set V) :
    (D.induce S).HasNoOddCycle := by
  intro v w; let ι : (D.induce S).Hom D := (Copy.induce D S).toHom
  simpa only [ι.length_mapArrowWalk] using h (ι.mapArrowWalk w)

/-- Digraph isomorphisms preserve and reflect `HasNoOddCycle`. -/
theorem Iso.hasNoOddCycle_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.HasNoOddCycle ↔ E.HasNoOddCycle := by
  let f : D.Hom E := φ.toRelEmbedding.toRelHom
  let g : E.Hom D := φ.symm.toRelEmbedding.toRelHom
  exact ⟨fun hD _ w ↦ by simpa only [g.length_mapArrowWalk] using hD (g.mapArrowWalk w),
    fun hE _ w ↦ by simpa only [f.length_mapArrowWalk] using hE (f.mapArrowWalk w)⟩

/-- Every acyclic digraph has no odd closed directed walk. -/
theorem IsAcyclic.hasNoOddCycle {D : Digraph V} (hD : D.IsAcyclic) : D.HasNoOddCycle := by
  intro v w; rw [isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD v w]; exact Even.zero

private lemma not_nodup_split {α : Type*} {t : List α} (h : ¬ t.Nodup) :
    ∃ (pre mid suf : List α) (x : α), t = pre ++ x :: mid ++ x :: suf := by
  induction t with
  | nil => exact False.elim (h List.nodup_nil)
  | cons y ys ih =>
    by_cases hy : y ∈ ys
    · obtain ⟨mid, suf, rfl⟩ := List.append_of_mem hy; exact ⟨[], mid, suf, y, rfl⟩
    · obtain ⟨pre, mid, suf, x, rfl⟩ := ih fun hnd ↦ h (List.nodup_cons.mpr ⟨hy, hnd⟩)
      exact ⟨y :: pre, mid, suf, x, rfl⟩

private lemma isChain_glue_at_head {α : Type*} {R : α → α → Prop}
    {a suf : List α} {x : α} (hleft : (a ++ [x]).IsChain R) (hright : (x :: suf).IsChain R) :
    (a ++ x :: suf).IsChain R := by
  induction a with
  | nil => exact hright
  | cons w ws ih =>
    cases ws with
    | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hleft).1, hright⟩
    | cons w' ws' =>
      obtain ⟨hww', hrest⟩ := List.isChain_cons_cons.mp hleft
      exact List.isChain_cons_cons.mpr ⟨hww', ih hrest⟩

private lemma isChain_inner_and_outer {α : Type*} {R : α → α → Prop}
    {a mid suf : List α} {x : α} (h : (a ++ x :: mid ++ x :: suf).IsChain R) :
    (x :: mid ++ [x]).IsChain R ∧ (a ++ x :: suf).IsChain R := by
  have h1 : (a ++ (x :: mid ++ x :: suf)).IsChain R := by simpa [List.append_assoc] using h
  have hright : (x :: mid ++ x :: suf).IsChain R := h1.right_of_append
  have hinner : ((x :: mid ++ [x]) ++ suf).IsChain R := by simpa [List.append_assoc] using hright
  have ha : ((a ++ [x]) ++ (mid ++ x :: suf)).IsChain R := by simpa [List.append_assoc] using h
  exact ⟨hinner.left_of_append, isChain_glue_at_head ha.left_of_append hright.right_of_append⟩

/-- A digraph `D` has no closed directed walk of odd length if and only if `D` is loopless and
admits no simple `IndexedCycle` of odd length. -/
theorem hasNoOddCycle_iff_isLoopless_and_forall_odd_isEmpty_indexedCycle {D : Digraph V} :
    D.HasNoOddCycle ↔ D.IsLoopless ∧ ∀ ⦃t : ℕ⦄, Odd t → IsEmpty (D.IndexedCycle t) := by
  constructor
  · intro h; refine ⟨h.isLoopless, fun t hodd ↦ ⟨fun C ↦ ?_⟩⟩
    obtain ⟨v, c, -, hlen⟩ :=
      (exists_isCycle_length_eq_iff_nonempty_indexedCycle hodd.pos).mpr ⟨C⟩
    exact Nat.not_even_iff_odd.mpr hodd (hlen ▸ h c)
  · rintro ⟨_, hno_odd⟩
    suffices hchain : ∀ (n : ℕ) (v : V) (l : List V),
        l.IsChain D.Adj → l.head? = some v → l.getLast? = some v → l.length = n + 1 → Even n by
      intro v w
      exact hchain w.length v w.vertices (isChain_vertices w)
        (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v v w) w.vertices_getLast?
        (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v w)
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v l hch hhead hlast hlen
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Even.zero
      by_cases hnd : l.tail.Nodup
      · let c : TauCeti.ArrowWalk D.AdjHom v v :=
          (arrowWalkEquiv D v v).symm ⟨l, hch, hhead, hlast⟩
        have hc_verts : c.vertices = l := vertices_arrowWalkEquiv_symm_apply _
        have hc_len : c.length = n := by
          have hvlen : c.vertices.length = c.length + 1 :=
            @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
          rw [hc_verts, hlen] at hvlen; omega
        have hc_cyc : c.IsCycle :=
          (TauCeti.ArrowWalk.isCycle_def c).mpr ⟨by omega, hc_verts ▸ hnd⟩
        by_contra hnot_ev
        have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_ev
        obtain ⟨C⟩ :=
          (exists_isCycle_length_eq_iff_nonempty_indexedCycle hodd.pos).mp ⟨v, c, hc_cyc, hc_len⟩
        exact (hno_odd hodd).false C
      · cases l with
        | nil => simp at hlen
        | cons u t =>
          have huv : u = v := Option.some.inj hhead; subst huv
          obtain ⟨pre, mid, suf, x, rfl⟩ := not_nodup_split (by simpa using hnd)
          have hfull : ((u :: pre) ++ x :: mid ++ x :: suf).IsChain D.Adj := by
            simpa [List.cons_append, List.append_assoc] using hch
          obtain ⟨hch_in, hch_out⟩ := isChain_inner_and_outer hfull
          have hlen_eq : n = (mid.length + 1) + (pre.length + suf.length + 1) := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have hin_last : (x :: mid ++ [x]).getLast? = some x := by
            simpa [List.cons_append] using
              List.getLast?_append_of_ne_nil (x :: mid) (List.cons_ne_nil x [])
          have hin_ev : Even (mid.length + 1) :=
            ih (mid.length + 1) (by omega) x (x :: mid ++ [x]) hch_in rfl hin_last (by simp)
          have hout_last : ((u :: pre) ++ x :: suf).getLast? = some u := by
            have h1 : ((u :: pre) ++ x :: suf).getLast? = (x :: suf).getLast? :=
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x suf)
            have h2 : (u :: (pre ++ x :: mid ++ x :: suf)).getLast? = (x :: suf).getLast? := by
              have htmp : (u :: pre ++ x :: mid) ++ (x :: suf) =
                  u :: (pre ++ x :: mid ++ x :: suf) := by simp [List.append_assoc]
              rw [← htmp]
              exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x suf)
            exact h1.trans (h2.symm.trans hlast)
          have hout_ev : Even (pre.length + suf.length + 1) :=
            ih (pre.length + suf.length + 1) (by omega) u ((u :: pre) ++ x :: suf) hch_out rfl
              hout_last (by simp; omega)
          exact hlen_eq ▸ hin_ev.add hout_ev

/-- **Richardson's semi-kernel lemma (1953)**: every finite nonempty digraph without odd closed
directed walks possesses a semi-kernel. -/
theorem exists_isSemiKernel_of_hasNoOddCycle [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.HasNoOddCycle) : ∃ S : Set V, D.IsSemiKernel S := by
  have : Nonempty (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) :=
    ⟨@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ (Classical.arbitrary V)⟩
  obtain ⟨C, hC_sink⟩ := (isAcyclic_condensation D).exists_isSink
  obtain ⟨v₀, hv₀⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C
  let Cset : Set V := {u : V | @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = C}
  have hC_closed : ∀ {u z : V}, u ∈ Cset → D.Adj u z → z ∈ Cset := fun {u z} hu huz ↦ by
    by_contra hz
    exact hC_sink (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ z)
      ⟨Ne.symm hz, u, z, hu, rfl, huz⟩
  let S : Set V := {u ∈ Cset | ∃ w : TauCeti.ArrowWalk D.AdjHom v₀ u, Even w.length}
  have hv₀S : v₀ ∈ S := ⟨hv₀, TauCeti.ArrowWalk.nil v₀, Even.zero⟩
  have hS_ind : D.IsIndepSet S := by
    rintro u₁ ⟨_, w₁, hw₁⟩ u₂ ⟨hu₂C, w₂, hw₂⟩ hadj
    obtain ⟨r⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
      (stronglyConnectedComponent_mk_eq_mk_iff.mp (hu₂C.trans hv₀.symm)).1
    have hev_w₂r : Even (w₂.length + r.length) := by
      have hc := h (w₂.comp r)
      have hlen : (w₂.comp r).length = w₂.length + r.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ v₀ u₂ w₂ v₀ r
      rwa [hlen] at hc
    have hev_w₁r : Even ((w₁.length + 1) + r.length) := by
      have hc := h ((w₁.cons ⟨hadj⟩).comp r)
      have hlen : ((w₁.cons ⟨hadj⟩).comp r).length = (w₁.length + 1) + r.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ v₀ u₂ (w₁.cons ⟨hadj⟩) v₀ r
      rwa [hlen] at hc
    obtain ⟨k₁, hk₁⟩ := hw₁; obtain ⟨k₂, hk₂⟩ := hw₂
    obtain ⟨m₁, hm₁⟩ := hev_w₂r; obtain ⟨m₂, hm₂⟩ := hev_w₁r; omega
  refine ⟨S, ⟨v₀, hv₀S⟩, hS_ind, fun x hxS z hxz ↦ ?_⟩
  have hzC : z ∈ Cset := hC_closed hxS.1 hxz
  have hzne : z ≠ v₀ := fun heq ↦ hS_ind hxS (heq ▸ hv₀S) hxz
  rcases (stronglyConnectedComponent_mk_eq_mk_iff.mp (hzC.trans hv₀.symm)).1.cases_head with
    rfl | ⟨y, hzy, -⟩
  · exact False.elim (hzne rfl)
  · obtain ⟨wx, hwx⟩ := hxS.2
    have hwy : Even (((wx.cons ⟨hxz⟩).cons ⟨hzy⟩).length) := by
      change Even (wx.length + 2); exact hwx.add ⟨1, rfl⟩
    exact ⟨y, ⟨hC_closed hzC hzy, (wx.cons ⟨hxz⟩).cons ⟨hzy⟩, hwy⟩, hzy⟩

/-- **Richardson's theorem (1953)**: every finite digraph without odd closed directed walks is
kernel-perfect. -/
theorem isKernelPerfect_of_hasNoOddCycle [Finite V] {D : Digraph V} (h : D.HasNoOddCycle) :
    D.IsKernelPerfect :=
  isKernelPerfect_of_forall_induce_exists_isSemiKernel fun X hX ↦
    have : Nonempty X := hX.to_subtype
    exists_isSemiKernel_of_hasNoOddCycle (h.induce X)

end Richardson

/-! ### 3. Grundy Functions and Classical Existence Theorems -/

section GrundyFunctions
variable {V W : Type*}

/-- A map `g : V → ℕ` is a Grundy function on a digraph `D` if at every vertex `x`, `g x` is the
least natural number omitted by `g` on `D.outNeighborSet x`. -/
def IsGrundy (D : Digraph V) (g : V → ℕ) : Prop :=
  ∀ x : V, IsLeast {n : ℕ | n ∉ g '' D.outNeighborSet x} (g x)

/-- Definitional unfolding of `Digraph.IsGrundy`. -/
lemma isGrundy_def (D : Digraph V) (g : V → ℕ) :
    D.IsGrundy g = ∀ x : V, IsLeast {n : ℕ | n ∉ g '' D.outNeighborSet x} (g x) := rfl

/-- Properness and lower-value realization characterization of `Digraph.IsGrundy`. -/
@[simp, grind =] theorem isGrundy_iff {D : Digraph V} {g : V → ℕ} :
    D.IsGrundy g ↔ (∀ ⦃x y : V⦄, D.Adj x y → g y ≠ g x) ∧
      ∀ (x : V) ⦃k : ℕ⦄, k < g x → ∃ y : V, D.Adj x y ∧ g y = k := by
  rw [isGrundy_def]
  refine ⟨fun h ↦ ⟨fun x y hxy heq ↦ (h x).1 ⟨y, hxy, heq⟩, fun x k hk ↦ ?_⟩,
    fun ⟨hneq, hlt⟩ x ↦ ⟨fun ⟨y, hxy, heq⟩ ↦ hneq hxy heq, fun n hn ↦ ?_⟩⟩
  · by_contra hnot; exact absurd ((h x).2 hnot) (not_le.mpr hk)
  · by_contra hnot_le; obtain ⟨y, hxy, rfl⟩ := hlt x (not_le.mp hnot_le); exact hn ⟨y, hxy, rfl⟩

/-- Adjacent vertices in `D` receive distinct values under any Grundy function. -/
theorem IsGrundy.ne_of_adj {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) {x y : V}
    (hxy : D.Adj x y) : g y ≠ g x := (isGrundy_iff.mp hg).1 hxy

/-- Every natural number `k < g x` is attained by `g` on some out-neighbor of `x`. -/
theorem IsGrundy.exists_adj_of_lt {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) {x : V} {k : ℕ}
    (hk : k < g x) : ∃ y : V, D.Adj x y ∧ g y = k := (isGrundy_iff.mp hg).2 x hk

/-- Under a Grundy function `g`, `g x = 0` holds if and only if every out-neighbor of `x` has
strictly positive Grundy value. -/
theorem IsGrundy.eq_zero_iff_forall_adj_pos {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g)
    {x : V} : g x = 0 ↔ ∀ ⦃y : V⦄, D.Adj x y → 0 < g y := by
  refine ⟨fun hx0 y hxy ↦ Nat.pos_of_ne_zero (hx0 ▸ hg.ne_of_adj hxy), fun hpos ↦ ?_⟩
  by_contra hx0; obtain ⟨y, hxy, hy0⟩ := hg.exists_adj_of_lt (Nat.pos_of_ne_zero hx0)
  exact (hpos hxy).ne' hy0

/-- Every sink of `D` has Grundy value `0`. -/
theorem IsGrundy.eq_zero_of_isSink {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) {x : V}
    (hx : D.IsSink x) : g x = 0 :=
  hg.eq_zero_iff_forall_adj_pos.mpr fun y hxy ↦ False.elim (hx y hxy)

/-- Every digraph admitting a Grundy function is loopless. -/
theorem IsGrundy.isLoopless {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) : D.IsLoopless :=
  fun _ hv ↦ hg.ne_of_adj hv rfl

/-- Evaluation of a Grundy function `g` at `x` coincides with `sInf` of the excluded out-neighbor
values `{n : ℕ | n ∉ g '' D.outNeighborSet x}`. -/
theorem IsGrundy.apply_eq_sInf {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) (x : V) :
    g x = sInf {n : ℕ | n ∉ g '' D.outNeighborSet x} := (hg x).csInf_eq.symm

/-- When every vertex of `D` has a finite out-neighborhood, `g` is a Grundy function on `D` if and
only if `g x = sInf {n : ℕ | n ∉ g '' D.outNeighborSet x}` for all `x : V`. -/
theorem isGrundy_iff_forall_eq_sInf {D : Digraph V}
    (hfin : ∀ x : V, (D.outNeighborSet x).Finite) {g : V → ℕ} :
    D.IsGrundy g ↔ ∀ x : V, g x = sInf {n : ℕ | n ∉ g '' D.outNeighborSet x} := by
  refine ⟨fun hg x ↦ hg.apply_eq_sInf x, fun heq x ↦ ?_⟩
  let C : Set ℕ := {n : ℕ | n ∉ g '' D.outNeighborSet x}
  have hC_ne : C.Nonempty := by
    obtain ⟨M, hM⟩ := ((hfin x).image g).bddAbove
    exact ⟨M + 1, fun hm ↦ by have hle := hM hm; omega⟩
  change IsLeast C (g x); rw [heq x]; exact ⟨Nat.sInf_mem hC_ne, fun n hn ↦ Nat.sInf_le hn⟩

/-- On a finite nonempty digraph, the range of any Grundy function `g` equals the contiguous
initial interval `Set.Iic (sSup (Set.range g))`. -/
theorem IsGrundy.range_eq_Iic [Finite V] [Nonempty V] {D : Digraph V} {g : V → ℕ}
    (hg : D.IsGrundy g) : Set.range g = Set.Iic (sSup (Set.range g)) := by
  have hbdd : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  obtain ⟨x₀, hx₀⟩ := Nat.sSup_mem (Set.range_nonempty g) hbdd
  ext n; simp only [Set.mem_Iic]; refine ⟨fun hn ↦ le_csSup hbdd hn, fun hn ↦ ?_⟩
  rw [← hx₀] at hn; rcases eq_or_lt_of_le hn with rfl | hlt
  · exact ⟨x₀, rfl⟩
  · obtain ⟨y, -, rfl⟩ := hg.exists_adj_of_lt hlt; exact ⟨y, rfl⟩

/-- On a finite nonempty digraph, the range of any Grundy function `g` is the initial interval
`Set.Iic (sSup (Set.range g))` and attains its greatest element at `sSup (Set.range g)`. -/
theorem IsGrundy.range_eq_Iic_and_isGreatest_sSup [Finite V] [Nonempty V] {D : Digraph V}
    {g : V → ℕ} (hg : D.IsGrundy g) :
    Set.range g = Set.Iic (sSup (Set.range g)) ∧
      IsGreatest (Set.range g) (sSup (Set.range g)) :=
  ⟨hg.range_eq_Iic, Nat.sSup_mem (Set.range_nonempty g) (Set.finite_range g).bddAbove,
    fun _ ha ↦ le_csSup (Set.finite_range g).bddAbove ha⟩

/-- Digraph isomorphisms preserve and reflect Grundy functions under precomposition. -/
theorem Iso.isGrundy_comp_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {g : W → ℕ} :
    D.IsGrundy (g ∘ φ) ↔ E.IsGrundy g := by
  simp only [isGrundy_iff, comp_apply]
  refine ⟨fun ⟨hneq, hlt⟩ ↦ ⟨fun w₁ w₂ hw ↦ ?_, fun w k hk ↦ ?_⟩,
    fun ⟨hneq, hlt⟩ ↦ ⟨fun x y hxy ↦ hneq (φ.map_rel_iff.mpr hxy), fun x k hk ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := φ.surjective w₁; obtain ⟨y, rfl⟩ := φ.surjective w₂
    exact hneq (φ.map_rel_iff.mp hw)
  · obtain ⟨x, rfl⟩ := φ.surjective w; obtain ⟨y, hxy, hy⟩ := hlt x hk
    exact ⟨φ y, φ.map_rel_iff.mpr hxy, hy⟩
  · obtain ⟨w, hw, hgw⟩ := hlt (φ x) hk; obtain ⟨y, rfl⟩ := φ.surjective w
    exact ⟨y, φ.map_rel_iff.mp hw, hgw⟩

/-- **Berge's Grundy-to-kernel theorem**: for any Grundy function `g` on a digraph `D`, the zero
fiber `{x : V | g x = 0}` is a kernel of `D`. -/
theorem IsGrundy.isKernelSet_zeroFiber {D : Digraph V} {g : V → ℕ} (hg : D.IsGrundy g) :
    D.IsKernelSet {x : V | g x = 0} := by
  refine isKernelSet_iff_sdiff.mpr ⟨fun u hu v hv huv ↦ hg.ne_of_adj huv (hv.trans hu.symm),
    fun z hz ↦ ?_⟩
  obtain ⟨y, hzy, hy0⟩ := hg.exists_adj_of_lt (Nat.pos_of_ne_zero hz); exact ⟨y, hy0, hzy⟩

/-- **Berge's kernel-perfect-to-Grundy theorem**: every finite kernel-perfect digraph admits a
Grundy function. -/
theorem IsKernelPerfect.exists_isGrundy [Finite V] {D : Digraph V} (hD : D.IsKernelPerfect) :
    ∃ g : V → ℕ, D.IsGrundy g := by
  let chooseKer : Set V → Set V := fun X ↦ Subtype.val '' (hD X).choose
  have hker_sub : ∀ X : Set V, chooseKer X ⊆ X := by rintro X _ ⟨x, -, rfl⟩; exact x.2
  have hker_ind : ∀ X : Set V, D.IsIndepSet (chooseKer X) := fun X ↦
    isIndepSet_induce_iff.mp (hD X).choose_spec.isIndepSet
  have hker_abs : ∀ (X : Set V) ⦃z : V⦄, z ∈ X → z ∉ chooseKer X →
      ∃ y ∈ chooseKer X, D.Adj z y := by
    intro X z hzX hzK
    obtain ⟨y, hy, hzy⟩ := (hD X).choose_spec.exists_adj_of_notMem
      (z := ⟨z, hzX⟩) (fun hm ↦ hzK ⟨⟨z, hzX⟩, hm, rfl⟩)
    exact ⟨y.1, ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩
  have hker_ne : ∀ {X : Set V}, X.Nonempty → (chooseKer X).Nonempty := fun {X} hX ↦
    have : Nonempty X := hX.to_subtype
    (hD X).choose_spec.nonempty.image Subtype.val
  let rem : ℕ → Set V := Nat.rec Set.univ fun _ R ↦ R \ chooseKer R
  let layer : ℕ → Set V := fun n ↦ chooseKer (rem n)
  have hrem_zero : rem 0 = Set.univ := rfl
  have hrem_succ : ∀ n : ℕ, rem (n + 1) = rem n \ layer n := fun _ ↦ rfl
  have hrem_anti : Antitone rem := antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  have hlayer_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (layer i) (layer j) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (layer i) (layer j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun _ hxi hxj ↦
        (hrem_anti (Nat.succ_le_of_lt hij) (hker_sub (rem j) hxj)).2 hxi
    exact fun {i j} hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
  have hrem_card : ∀ n : ℕ, rem n = ∅ ∨ (rem n).ncard + n ≤ (Set.univ : Set V).ncard := by
    intro n; induction n with
    | zero => exact .inr (by rw [hrem_zero, Nat.add_zero])
    | succ n ih =>
      rcases ih with hemp | hle
      · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          rw [hrem_succ, hemp] at hx; exact hx.1)
      · rcases (rem n).eq_empty_or_nonempty with hemp | hne
        · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            rw [hrem_succ, hemp] at hx; exact hx.1)
        · obtain ⟨w, hw⟩ := hker_ne hne
          have hssub : rem (n + 1) ⊂ rem n :=
            ⟨Set.sdiff_subset, fun hsub ↦ (hsub (hker_sub (rem n) hw)).2 hw⟩
          have hlt_c : (rem (n + 1)).ncard < (rem n).ncard :=
            Set.ncard_lt_ncard hssub (Set.finite_univ.subset (Set.subset_univ (rem n)))
          exact .inr (by omega)
  have hrem_empty : rem ((Set.univ : Set V).ncard + 1) = ∅ :=
    (hrem_card ((Set.univ : Set V).ncard + 1)).resolve_right (by omega)
  have hex_lt : ∀ (m : ℕ) (x : V), x ∉ rem m → ∃ i : ℕ, x ∈ layer i := by
    intro m; induction m with
    | zero => intro x hx; exact False.elim (hx (Set.mem_univ x))
    | succ m ih =>
      intro x hxm1
      rcases Classical.em (x ∈ rem m) with hxm | hxm
      · rw [hrem_succ] at hxm1
        exact ⟨m, Classical.byContradiction fun hxL ↦ hxm1 ⟨hxm, hxL⟩⟩
      · exact ih x hxm
  have hex_layer : ∀ x : V, ∃ i : ℕ, x ∈ layer i := fun x ↦
    hex_lt ((Set.univ : Set V).ncard + 1) x (by rw [hrem_empty]; exact Set.notMem_empty x)
  let g : V → ℕ := fun x ↦ (hex_layer x).choose
  have hg_mem : ∀ x : V, x ∈ layer (g x) := fun x ↦ (hex_layer x).choose_spec
  have hg_eq_of_mem : ∀ {x : V} {k : ℕ}, x ∈ layer k → g x = k := fun {x k} hxk ↦
    Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hlayer_disj hne) (hg_mem x) hxk
  refine ⟨g, isGrundy_iff.mpr ⟨fun x y hxy heq ↦ ?_, fun x k hk ↦ ?_⟩⟩
  · exact hker_ind (rem (g x)) (hg_mem x) (heq ▸ hg_mem y) hxy
  · have hx_succ : x ∈ rem (k + 1) :=
      hrem_anti (Nat.succ_le_of_lt hk) (hker_sub (rem (g x)) (hg_mem x))
    rw [hrem_succ] at hx_succ
    obtain ⟨y, hy, hxy⟩ := hker_abs (rem k) hx_succ.1 hx_succ.2
    exact ⟨y, hxy, hg_eq_of_mem hy⟩

/-- Any two Grundy functions on a finite acyclic digraph coincide. -/
theorem IsAcyclic.eq_of_isGrundy [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {g₁ g₂ : V → ℕ}
    (hg₁ : D.IsGrundy g₁) (hg₂ : D.IsGrundy g₂) : g₁ = g₂ := by
  by_contra hne; obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨hD⟩
  obtain ⟨x, hx, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {x : V | g₁ x ≠ g₂ x} ⟨x₀, hx₀⟩
  have hout_eq : ∀ {y : V}, D.Adj x y → g₁ y = g₂ y := fun {y} hxy ↦
    Classical.byContradiction fun hy ↦ hmin y hy (.single hxy)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨y, hxy, hy⟩ := hg₂.exists_adj_of_lt hlt
    exact hg₁.ne_of_adj hxy ((hout_eq hxy).trans hy)
  · obtain ⟨y, hxy, hy⟩ := hg₁.exists_adj_of_lt hgt
    exact hg₂.ne_of_adj hxy ((hout_eq hxy).symm.trans hy)

/-- Every finite acyclic digraph possesses a unique Grundy function. -/
theorem IsAcyclic.existsUnique_isGrundy [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃! g : V → ℕ, D.IsGrundy g :=
  let ⟨g, hg⟩ := hD.isKernelPerfect.exists_isGrundy
  ⟨g, hg, fun _ hg' ↦ hD.eq_of_isGrundy hg' hg⟩

/-- Every loopless digraph with transitive adjacency is acyclic. -/
theorem isAcyclic_of_isLoopless_isTrans {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) : D.IsAcyclic := by
  have hadj : ∀ {u v : V}, TransGen D.Adj u v → D.Adj u v := fun huv ↦ by
    induction huv with
    | single h => exact h
    | tail _ h ih => exact htrans.trans _ _ _ ih h
  exact fun v hvv ↦ hloop v (hadj hvv)

/-- Every finite loopless digraph with transitive adjacency admits a Grundy function. -/
theorem exists_isGrundy_of_isLoopless_isTrans [Finite V] {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) : ∃ g : V → ℕ, D.IsGrundy g :=
  (isAcyclic_of_isLoopless_isTrans hloop htrans).isKernelPerfect.exists_isGrundy

/-- Every finite digraph without odd closed directed walks admits a Grundy function. -/
theorem exists_isGrundy_of_hasNoOddCycle [Finite V] {D : Digraph V} (h : D.HasNoOddCycle) :
    ∃ g : V → ℕ, D.IsGrundy g :=
  (isKernelPerfect_of_hasNoOddCycle h).exists_isGrundy

end GrundyFunctions

/-! ### 4. Cartesian Sums and Generalized Lexicographic Products -/

section SumsAndProducts
variable {U V V₁ V₂ : Type*}

/-- The Cartesian sum `D₁.cartesianSum D₂` of two digraphs on `V₁ × V₂`, where a move steps along
an arc in one coordinate while leaving the other coordinate unchanged. -/
def cartesianSum (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ × V₂) where
  Adj p q := (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2)

/-- Definitional unfolding of `Digraph.cartesianSum`. -/
lemma cartesianSum_def (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    D₁.cartesianSum D₂ =
      ⟨fun p q ↦ (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2)⟩ := rfl

@[simp, grind =] theorem cartesianSum_adj (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p q : V₁ × V₂) :
    (D₁.cartesianSum D₂).Adj p q ↔
      (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2) := .rfl

/-- **Berge / Sprague–Grundy Cartesian sum theorem**: if `g₁` and `g₂` are Grundy functions on `D₁`
and `D₂`, then `(x₁, x₂) ↦ g₁ x₁ ^^^ g₂ x₂` (bitwise XOR / Nim sum) is a Grundy function on
`D₁.cartesianSum D₂`. -/
theorem IsGrundy.cartesianSum {D₁ : Digraph V₁} {D₂ : Digraph V₂} {g₁ : V₁ → ℕ} {g₂ : V₂ → ℕ}
    (h₁ : D₁.IsGrundy g₁) (h₂ : D₂.IsGrundy g₂) :
    (D₁.cartesianSum D₂).IsGrundy (fun p ↦ g₁ p.1 ^^^ g₂ p.2) := by
  rw [isGrundy_iff]; refine ⟨?_, fun p k hk ↦ ?_⟩
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ (⟨hadj₁, rfl⟩ | ⟨rfl, hadj₂⟩) heq
    · exact h₁.ne_of_adj hadj₁
        (by simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ g₂ x₂) heq)
    · exact h₂.ne_of_adj hadj₂
        (by simpa only [Nat.xor_xor_cancel_left] using congrArg (g₁ x₁ ^^^ ·) heq)
  · rcases Nat.lt_xor_cases hk with hlt₁ | hlt₂
    · obtain ⟨y₁, hadj₁, hy₁⟩ := h₁.exists_adj_of_lt hlt₁
      exact ⟨(y₁, p.2), .inl ⟨hadj₁, rfl⟩, by dsimp; rw [hy₁, Nat.xor_xor_cancel_right]⟩
    · obtain ⟨y₂, hadj₂, hy₂⟩ := h₂.exists_adj_of_lt hlt₂
      exact ⟨(p.1, y₂), .inr ⟨rfl, hadj₂⟩, by
        dsimp; rw [hy₂, Nat.xor_comm k, Nat.xor_xor_cancel_left]⟩

/-- The indexed Cartesian sum `piCartesianSum D` of a family of digraphs
`D : ∀ i : ι, Digraph (W i)` on `∀ i : ι, W i`, having an arc from `x` to `y` whenever `y` steps
along a single coordinate `i` in `D i` and agrees with `x` on all other coordinates. -/
def piCartesianSum {ι : Type*} {W : ι → Type*} (D : ∀ i : ι, Digraph (W i)) :
    Digraph (∀ i : ι, W i) where
  Adj x y := ∃ i : ι, (D i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → y j = x j

/-- Definitional unfolding of `Digraph.piCartesianSum`. -/
lemma piCartesianSum_def {ι : Type*} {W : ι → Type*} (D : ∀ i : ι, Digraph (W i)) :
    piCartesianSum D =
      ⟨fun x y ↦ ∃ i : ι, (D i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → y j = x j⟩ := rfl

@[simp, grind =] theorem piCartesianSum_adj {ι : Type*} {W : ι → Type*}
    (D : ∀ i : ι, Digraph (W i)) (x y : ∀ i : ι, W i) :
    (piCartesianSum D).Adj x y ↔
      ∃ i : ι, (D i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → y j = x j := .rfl

private def piCartesianSumFinSuccIso {n : ℕ} {W : Fin (n + 1) → Type*}
    (D : ∀ i : Fin (n + 1), Digraph (W i)) :
    (piCartesianSum D).Iso
      ((D 0).cartesianSum (piCartesianSum (fun i : Fin n ↦ D i.succ))) where
  toEquiv := (Fin.consEquiv W).symm
  map_rel_iff' := by
    intro x y
    simp only [Fin.consEquiv_symm_apply, cartesianSum_adj, piCartesianSum_adj, funext_iff]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨h0, i, hi, hrest⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj; exact (htail k).symm
      · refine ⟨i.succ, hi, Fin.cases (fun _ ↦ h0.symm) fun k hk ↦ ?_⟩
        exact hrest k fun hki ↦ hk (congrArg Fin.succ hki)
    · rintro ⟨i, hi, hrest⟩; refine Fin.cases ?_ ?_ i hi hrest
      · exact fun h0 hrest0 ↦ .inl ⟨h0, fun k ↦ (hrest0 k.succ (Fin.succ_ne_zero k)).symm⟩
      · exact fun k hk hrestk ↦ .inr ⟨(hrestk 0 (Fin.succ_ne_zero k).symm).symm, k, hk,
          fun j hj ↦ hrestk j.succ (Fin.succ_inj.ne.mpr hj)⟩

/-- Explicit Nim-sum Grundy function on a `Fin n`-indexed Cartesian sum of digraphs. -/
theorem IsGrundy.piCartesianSum_fin {n : ℕ} {W : Fin n → Type*} {D : ∀ i : Fin n, Digraph (W i)}
    {g : ∀ i : Fin n, W i → ℕ} (hg : ∀ i : Fin n, (D i).IsGrundy (g i)) :
    (piCartesianSum D).IsGrundy
      (fun x ↦ (List.ofFn fun i : Fin n ↦ g i (x i)).foldr (· ^^^ ·) 0) := by
  induction n with
  | zero =>
    exact isGrundy_iff.mpr
      ⟨fun _ _ ⟨i, _⟩ ↦ Fin.elim0 i, fun _ _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
  | succ n ih =>
    let φ := piCartesianSumFinSuccIso D
    have hcomp := (φ.isGrundy_comp_iff).mpr ((hg 0).cartesianSum (ih (fun i ↦ hg i.succ)))
    have hfun : (fun x : ∀ i : Fin (n + 1), W i ↦
        (List.ofFn fun i ↦ g i (x i)).foldr (· ^^^ ·) 0) =
        (fun p ↦ g 0 p.1 ^^^
          (List.ofFn fun i : Fin n ↦ g i.succ (p.2 i)).foldr (· ^^^ ·) 0) ∘ φ := by
      ext x; simp only [List.ofFn_succ, List.foldr_cons, comp_apply]; rfl
    rwa [hfun]

/-- Every `Fin n`-indexed Cartesian sum of digraphs admitting Grundy functions admits a Grundy
function. -/
theorem exists_isGrundy_piCartesianSum_fin {n : ℕ} {W : Fin n → Type*}
    {D : ∀ i : Fin n, Digraph (W i)} (h : ∀ i : Fin n, ∃ g : W i → ℕ, (D i).IsGrundy g) :
    ∃ G : (∀ i : Fin n, W i) → ℕ, (piCartesianSum D).IsGrundy G :=
  ⟨_, IsGrundy.piCartesianSum_fin (fun i ↦ (h i).choose_spec)⟩

/-- Every finite indexed Cartesian sum `piCartesianSum D` (`[Finite ι]`) of digraphs admitting
Grundy functions admits a Grundy function. -/
theorem exists_isGrundy_piCartesianSum {ι : Type*} [Finite ι] {W : ι → Type*}
    {D : ∀ i : ι, Digraph (W i)} (h : ∀ i : ι, ∃ g : W i → ℕ, (D i).IsGrundy g) :
    ∃ G : (∀ i : ι, W i) → ℕ, (piCartesianSum D).IsGrundy G := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : Fin n ≃ ι := e.symm
  let D' : ∀ k : Fin n, Digraph (W (f k)) := fun k ↦ D (f k)
  let G' : (∀ k : Fin n, W (f k)) → ℕ :=
    fun y ↦ (List.ofFn fun k : Fin n ↦ (h (f k)).choose (y k)).foldr (· ^^^ ·) 0
  have hG' : (piCartesianSum D').IsGrundy G' :=
    IsGrundy.piCartesianSum_fin (fun k ↦ (h (f k)).choose_spec)
  refine ⟨fun x ↦ G' (fun k ↦ x (f k)), isGrundy_iff.mpr ⟨fun x y hxy ↦ ?_, fun x m hm ↦ ?_⟩⟩
  · obtain ⟨i, hi, hrest⟩ := piCartesianSum_adj D x y |>.mp hxy; obtain ⟨k₀, rfl⟩ := f.surjective i
    exact hG'.ne_of_adj
      (piCartesianSum_adj D' _ _ |>.mpr ⟨k₀, hi, fun k hk ↦ hrest (f k) (f.injective.ne hk)⟩)
  · obtain ⟨y', hy', hval⟩ := hG'.exists_adj_of_lt hm
    obtain ⟨k₀, hk₀, hrest⟩ := piCartesianSum_adj D' _ _ |>.mp hy'
    let y : ∀ i : ι, W i := Function.update x (f k₀) (y' k₀)
    have hy_eq : (fun k ↦ y (f k)) = y' := by
      ext k; by_cases hk : k = k₀
      · subst hk; simp [y]
      · simp only [y, Function.update_of_ne (f.injective.ne hk), (hrest k hk).symm]
    refine ⟨y, piCartesianSum_adj D x y |>.mpr ⟨f k₀, ?_, fun j hj ↦ Function.update_of_ne hj _ _⟩,
      hy_eq.symm ▸ hval⟩
    simpa only [y, Function.update_self] using hk₀

/-- The generalized (dependent) lexicographic product `D.sigmaLexProd α` ($\sigma(D, \alpha)$) on
`Σ v : V, W v` over a base digraph `D : Digraph V` and a vertex-indexed family of fiber digraphs
`α : ∀ v : V, Digraph (W v)`. -/
def sigmaLexProd {W : V → Type*} (D : Digraph V) (α : ∀ v : V, Digraph (W v)) :
    Digraph (Σ v : V, W v) where
  Adj p q := (∃ h : p.1 = q.1, (α p.1).Adj p.2 (h ▸ q.2)) ∨ D.Adj p.1 q.1

/-- Definitional unfolding of `Digraph.sigmaLexProd`. -/
lemma sigmaLexProd_def {W : V → Type*} (D : Digraph V) (α : ∀ v : V, Digraph (W v)) :
    D.sigmaLexProd α =
      ⟨fun p q ↦ (∃ h : p.1 = q.1, (α p.1).Adj p.2 (h ▸ q.2)) ∨ D.Adj p.1 q.1⟩ := rfl

@[simp, grind =] theorem sigmaLexProd_adj {W : V → Type*} (D : Digraph V)
    (α : ∀ v : V, Digraph (W v)) (p q : Σ v : V, W v) :
    (D.sigmaLexProd α).Adj p q ↔
      (∃ h : p.1 = q.1, (α p.1).Adj p.2 (h ▸ q.2)) ∨ D.Adj p.1 q.1 := .rfl

/-- Same-fiber adjacency in `D.sigmaLexProd α` at a base vertex `v : V`. -/
theorem sigmaLexProd_adj_mk_self {W : V → Type*} (D : Digraph V) (α : ∀ v : V, Digraph (W v))
    (v : V) (w₁ w₂ : W v) :
    (D.sigmaLexProd α).Adj ⟨v, w₁⟩ ⟨v, w₂⟩ ↔ (α v).Adj w₁ w₂ ∨ D.Adj v v := by simp

/-- Same-fiber adjacency in `D.sigmaLexProd α` at a loopless base vertex `v` (`¬ D.Adj v v`)
coincides with adjacency in `α v`. -/
theorem sigmaLexProd_adj_mk_self_of_not_adj {W : V → Type*} {D : Digraph V}
    (α : ∀ v : V, Digraph (W v)) {v : V} (h : ¬ D.Adj v v) (w₁ w₂ : W v) :
    (D.sigmaLexProd α).Adj ⟨v, w₁⟩ ⟨v, w₂⟩ ↔ (α v).Adj w₁ w₂ := by simp [h]

/-- Cross-fiber adjacency in `D.sigmaLexProd α` between distinct base vertices `v₁ ≠ v₂` coincides
with adjacency `D.Adj v₁ v₂` in the base digraph. -/
theorem sigmaLexProd_adj_mk_of_ne {W : V → Type*} (D : Digraph V) (α : ∀ v : V, Digraph (W v))
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (w₁ : W v₁) (w₂ : W v₂) :
    (D.sigmaLexProd α).Adj ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ ↔ D.Adj v₁ v₂ := by simp [hne]

/-- Canonical digraph isomorphism between `D.sigmaLexProd (fun _ ↦ H)` for a constant fiber `H` and
the classical lexicographic product `D.lexProd H`. -/
def sigmaLexProdConstIsoLexProd (D : Digraph V) (H : Digraph U) :
    (D.sigmaLexProd (fun _ ↦ H)).Iso (D.lexProd H) where
  toEquiv := Equiv.sigmaEquivProd V U
  map_rel_iff' := by
    rintro ⟨v₁, u₁⟩ ⟨v₂, u₂⟩
    simp only [Equiv.sigmaEquivProd_apply, lexProd_adj, sigmaLexProd_adj]; refine ⟨?_, ?_⟩
    · rintro (hD | ⟨rfl, hH⟩); exacts [.inr hD, .inl ⟨rfl, hH⟩]
    · rintro (⟨rfl, hH⟩ | hD); exacts [.inr ⟨rfl, hH⟩, .inl hD]

@[simp] theorem sigmaLexProdConstIsoLexProd_apply (D : Digraph V) (H : Digraph U)
    (p : Σ _ : V, U) : sigmaLexProdConstIsoLexProd D H p = (p.1, p.2) := rfl

@[simp] theorem sigmaLexProdConstIsoLexProd_symm_apply (D : Digraph V) (H : Digraph U)
    (p : V × U) : (sigmaLexProdConstIsoLexProd D H).symm p = ⟨p.1, p.2⟩ := rfl
end SumsAndProducts

/-! ### 5. Concrete Benchmark Digraphs and Sharpness Witnesses -/

section Witnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` on `Fin 3` possesses no semi-kernel. -/
theorem not_exists_isSemiKernel_cycTournamentFinThree :
    ¬ ∃ S : Set (Fin 3), cycTournamentFinThree.IsSemiKernel S := by
  rintro ⟨S, hne, hind, habs⟩; obtain ⟨x, hx⟩ := hne
  have hstep : cycTournamentFinThree.Adj x (x + 1) := by fin_cases x <;> decide
  obtain ⟨y, hy, hzy⟩ := habs hx hstep
  have hyx : cycTournamentFinThree.Adj y x := by
    fin_cases x <;> fin_cases y <;> revert hzy <;> decide
  exact hind hy hx hyx

/-- The cyclic `3`-tournament `cycTournamentFinThree` possesses no Grundy function. -/
theorem not_exists_isGrundy_cycTournamentFinThree :
    ¬ ∃ g : Fin 3 → ℕ, cycTournamentFinThree.IsGrundy g :=
  fun ⟨_, hg⟩ ↦ not_exists_isKernelSet_cycTournamentFinThree ⟨_, hg.isKernelSet_zeroFiber⟩

/-- The cyclic `3`-tournament `cycTournamentFinThree` admits a closed directed walk of odd length.
-/
theorem not_hasNoOddCycle_cycTournamentFinThree : ¬ cycTournamentFinThree.HasNoOddCycle :=
  fun h ↦ not_exists_isSemiKernel_cycTournamentFinThree (exists_isSemiKernel_of_hasNoOddCycle h)

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `ZMod 4`, with an arc `(x, y)` whenever
`y = x + 1`. -/
def directedCycleZModFour : Digraph (ZMod 4) where Adj x y := y = x + 1

/-- Definitional unfolding of `Digraph.directedCycleZModFour`. -/
lemma directedCycleZModFour_def : directedCycleZModFour = ⟨fun x y : ZMod 4 ↦ y = x + 1⟩ := rfl

@[simp, grind =] theorem directedCycleZModFour_adj (x y : ZMod 4) :
    directedCycleZModFour.Adj x y ↔ y = x + 1 := .rfl

private lemma end_eq_add_length_directedCycleZModFour {u v : ZMod 4}
    (w : TauCeti.ArrowWalk directedCycleZModFour.AdjHom u v) :
    v = u + (w.length : ZMod 4) := by
  induction w with
  | nil => simp
  | @cons x y q e ih =>
    change y = u + ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ZMod 4)
    calc
      y = x + 1 := e.down
      _ = u + (TauCeti.ArrowWalk.length q : ZMod 4) + 1 := congrArg (· + 1) ih
      _ = u + ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ZMod 4) := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]

/-- The directed `4`-cycle `directedCycleZModFour` on `ZMod 4` has no odd closed directed walk. -/
theorem hasNoOddCycle_directedCycleZModFour : directedCycleZModFour.HasNoOddCycle := by
  intro v w; have heq := end_eq_add_length_directedCycleZModFour w
  have hzero : (w.length : ZMod 4) = 0 := by simpa using congrArg (-v + ·) heq.symm
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff w.length 4).mp hzero; exact ⟨2 * k, by omega⟩

/-- The directed `4`-cycle `directedCycleZModFour` on `ZMod 4` is kernel-perfect. -/
theorem isKernelPerfect_directedCycleZModFour : directedCycleZModFour.IsKernelPerfect :=
  isKernelPerfect_of_hasNoOddCycle hasNoOddCycle_directedCycleZModFour

/-- The parity map `x ↦ x.val % 2` is a Grundy function on `directedCycleZModFour`. -/
theorem isGrundy_directedCycleZModFour_mod_two :
    directedCycleZModFour.IsGrundy (fun x : ZMod 4 ↦ x.val % 2) := by
  rw [isGrundy_iff]; refine ⟨fun x y hxy ↦ ?_, fun x k hk ↦ ?_⟩
  · subst hxy; fin_cases x <;> decide
  · refine ⟨x + 1, rfl, ?_⟩; fin_cases x <;>
      first | (change k < 0 at hk; omega) | (change k < 1 at hk; change 0 = k; omega)

/-- The shifted parity map `x ↦ (x.val + 1) % 2` is a Grundy function on `directedCycleZModFour`. -/
theorem isGrundy_directedCycleZModFour_succ_mod_two :
    directedCycleZModFour.IsGrundy (fun x : ZMod 4 ↦ (x.val + 1) % 2) := by
  rw [isGrundy_iff]; refine ⟨fun x y hxy ↦ ?_, fun x k hk ↦ ?_⟩
  · subst hxy; fin_cases x <;> decide
  · refine ⟨x + 1, rfl, ?_⟩; fin_cases x <;>
      first | (change k < 0 at hk; omega) | (change k < 1 at hk; change 0 = k; omega)

/-- Sharpness of acyclicity in `IsAcyclic.existsUnique_isGrundy`: `directedCycleZModFour` has no odd
closed walk and is kernel-perfect, yet `fun x : ZMod 4 ↦ x.val % 2` and
`fun x : ZMod 4 ↦ (x.val + 1) % 2` are two distinct Grundy functions on it. -/
theorem exists_two_distinct_isGrundy_directedCycleZModFour :
    directedCycleZModFour.IsGrundy (fun x : ZMod 4 ↦ x.val % 2) ∧
      directedCycleZModFour.IsGrundy (fun x : ZMod 4 ↦ (x.val + 1) % 2) ∧
      (fun x : ZMod 4 ↦ x.val % 2) ≠ (fun x : ZMod 4 ↦ (x.val + 1) % 2) := by
  refine ⟨isGrundy_directedCycleZModFour_mod_two, isGrundy_directedCycleZModFour_succ_mod_two,
    fun h ↦ ?_⟩
  have h0 := congrFun h 0; simp at h0

end Witnesses

end Digraph
