module

public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Tournaments: Szele's Hamiltonian Chain Bound and Erdős's Paradoxical Tournaments

Probabilistic extremal theory of finite tournaments (`Digraph V` with `Digraph.IsTournament`):
1. **Hamiltonian chains and Schütte's $k$-paradoxical property**: `Digraph.IsHamiltonianChain`,
   `Digraph.hamiltonianChainCount` (Rédei positivity and transitive uniqueness), and
   `Digraph.IsParadoxical` (monotonicity and incompatibility with transitivity).
2. **Uniform random tournament measure**: measurable structure on `Digraph V`, tournament count
   $2^{\binom{|V|}{2}}$, `Digraph.uniformTournamentMeasure`, point masses, and independent
   fair-coin pair-orientation probabilities.
3. **Szele's and Erdős's theorems with `Fin 3` witnesses**: expected chain count
   $|V|! / 2^{|V| - 1}$, Szele's existence bound, Erdős's polynomial/exponential bad-event bounds
   and unconditional existence of $k$-paradoxical tournaments on `Fin n` ($k < n$), plus `Fin 3`
   witnesses.

## Main declarations
- `Digraph.IsHamiltonianChain`, `Digraph.hamiltonianChainCount`, `Digraph.IsParadoxical`,
  `Digraph.IsTournament.one_le_hamiltonianChainCount`,
  `Digraph.IsTournament.hamiltonianChainCount_eq_one_of_isTrans`,
  `Digraph.IsParadoxical.not_isTrans`
- `Digraph.natCard_isTournament`, `Digraph.uniformTournamentMeasure`,
  `Digraph.uniformTournamentMeasure_real_singleton_of_isTournament`,
  `Digraph.uniformTournamentMeasure_real_adj_orientation`
- `Digraph.integral_hamiltonianChainCount_uniformTournamentMeasure`,
  `Digraph.exists_isTournament_le_hamiltonianChainCount`,
  `Digraph.uniformTournamentMeasure_real_not_isParadoxical_le`,
  `Digraph.uniformTournamentMeasure_real_not_isParadoxical_le_mul_exp`,
  `Digraph.exists_fin_isTournament_and_isParadoxical`,
  `Digraph.exists_fin_three_isHamiltonianChain_and_not`,
  `Digraph.exists_fin_three_paradoxical_and_non_paradoxical_tournaments`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

private lemma exists_mem_le_integral_uniformOn_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : Finset α} (hK : K.Nonempty) (f : α → ℝ) :
    ∃ x ∈ K, (∫ y, f y ∂ProbabilityTheory.uniformOn (K : Set α)) ≤ f x := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image K f hK
  refine ⟨x₀, hx₀, ?_⟩
  rw [Finset.integral_uniformOn_finset, smul_eq_mul]
  have hsum : ∑ x ∈ K, f x ≤ (#K : ℝ) * f x₀ :=
    (Finset.sum_le_sum fun x hx ↦ hmax x hx).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hK.card_pos
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' _)

namespace Digraph

/-! ### 1. Hamiltonian Chains and Schütte's $k$-Paradoxical Property -/
section HamiltonianAndParadoxicalDefs
/-- A bijection $f : \mathrm{Fin}\;|V| \simeq V$ is a spanning directed Hamiltonian chain of a
digraph $D$ on a finite vertex type $V$ if $D.\mathrm{Adj}\;(f\;i)\;(f\;(i + 1))$ holds for every
$i + 1 < |V|$. -/
def IsHamiltonianChain {V : Type*} (D : Digraph V) [Fintype V]
    (f : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V), D.Adj (f i) (f ⟨i.1 + 1, hi⟩)

/-- Definitional unfolding of `Digraph.IsHamiltonianChain`. -/
theorem isHamiltonianChain_def {V : Type*} (D : Digraph V) [Fintype V]
    (f : Fin (Fintype.card V) ≃ V) : D.IsHamiltonianChain f =
      ∀ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V),
        D.Adj (f i) (f ⟨i.1 + 1, hi⟩) := rfl

/-- Characterization of `Digraph.IsHamiltonianChain` by consecutive directed arcs along `f`. -/
@[simp, grind =] theorem isHamiltonianChain_iff {V : Type*} {D : Digraph V} [Fintype V]
    {f : Fin (Fintype.card V) ≃ V} : D.IsHamiltonianChain f ↔
      ∀ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V),
        D.Adj (f i) (f ⟨i.1 + 1, hi⟩) := .rfl

/-- Decidable instance for `Digraph.IsHamiltonianChain` when `D.Adj` is decidable. -/
instance instDecidablePredIsHamiltonianChain {V : Type*} (D : Digraph V) [Fintype V]
    [DecidableRel D.Adj] : DecidablePred D.IsHamiltonianChain :=
  fun f ↦ inferInstanceAs
    (Decidable (∀ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V),
      D.Adj (f i) (f ⟨i.1 + 1, hi⟩)))

/-- The total number $h(D)$ of spanning directed Hamiltonian chains of a digraph $D$ on a finite
vertex type $V$. -/
noncomputable def hamiltonianChainCount {V : Type*} (D : Digraph V) [Fintype V] : ℕ :=
  Nat.card {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain f}

/-- Definitional unfolding of `Digraph.hamiltonianChainCount`. -/
theorem hamiltonianChainCount_def {V : Type*} (D : Digraph V) [Fintype V] :
    D.hamiltonianChainCount =
      Nat.card {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain f} := rfl

/-- On a subsingleton vertex type ($|V| \le 1$), every digraph has `hamiltonianChainCount = 1`. -/
@[simp] theorem hamiltonianChainCount_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (D : Digraph V) : D.hamiltonianChainCount = 1 := by
  have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have _ : Unique {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain f} :=
    { default := ⟨(Fintype.equivFin V).symm, fun _ hi ↦ absurd hi (by omega)⟩
      uniq := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _) }
  rw [hamiltonianChainCount_def]; exact Nat.card_unique

/-- On an empty vertex type, every digraph has `hamiltonianChainCount = 1` (vacuous empty chain). -/
theorem hamiltonianChainCount_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.hamiltonianChainCount = 1 := D.hamiltonianChainCount_of_subsingleton

/-- **Rédei positivity**: every finite tournament $D$ satisfies $1 \le h(D)$. -/
theorem IsTournament.one_le_hamiltonianChainCount {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : 1 ≤ D.hamiltonianChainCount := by
  obtain ⟨l, hnodup, -, hlen, hchain⟩ := hD.exists_hamiltonian_chain
  let fFun : Fin (Fintype.card V) → V := fun i ↦ l[i.1]'(by omega)
  have hfinj : Function.Injective fFun := fun i j hij ↦
    Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij))
  let f : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr
      ⟨hfinj, Fintype.card_fin _⟩)
  have _ : Finite {g : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain g} := by
    classical exact Finite.of_fintype _
  have _ : Nonempty {g : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain g} :=
    ⟨⟨f, fun i hi ↦ List.isChain_iff_getElem.mp hchain i.1 (by omega)⟩⟩
  rw [hamiltonianChainCount_def]; exact Nat.card_pos

/-- **Transitive uniqueness**: every finite transitive tournament $D$ has $h(D) = 1$. -/
theorem IsTournament.hamiltonianChainCount_eq_one_of_isTrans {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (htrans : IsTrans V D.Adj) :
    D.hamiltonianChainCount = 1 := by
  let lin : LinearOrder V := hD.toLinearOrder htrans
  have hadj_lt {f : Fin (Fintype.card V) ≃ V} (hf : D.IsHamiltonianChain f) :
      ∀ (a : Fin (Fintype.card V)) (d : ℕ) (hb : a.1 + 1 + d < Fintype.card V),
        D.Adj (f a) (f ⟨a.1 + 1 + d, hb⟩) := fun a d ↦ by
    induction d with
    | zero => exact fun hb ↦ hf a hb
    | succ d ih =>
      exact fun hb ↦ htrans.trans _ _ _ (ih (by omega)) (hf ⟨a.1 + 1 + d, by omega⟩ hb)
  have hstrict {f : Fin (Fintype.card V) ≃ V} (hf : D.IsHamiltonianChain f) :
      @StrictMono (Fin (Fintype.card V)) V _ lin.toPreorder f := fun a b hab ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
    have hlt_b : a.1 + 1 + d < Fintype.card V := by have := b.2; omega
    rw [show b = ⟨a.1 + 1 + d, hlt_b⟩ from Fin.ext (by dsimp only; omega)]
    exact (hD.toLinearOrder_lt htrans _ _).mpr (hadj_lt hf a d hlt_b)
  have heq_ham {f g : Fin (Fintype.card V) ≃ V} (hf : D.IsHamiltonianChain f)
      (hg : D.IsHamiltonianChain g) : f = g := by
    let ofF : @OrderIso (Fin (Fintype.card V)) V _ lin.toLE :=
      ⟨f, @StrictMono.le_iff_le (Fin (Fintype.card V)) V _ lin.toPreorder _ (hstrict hf)⟩
    let ofG : @OrderIso (Fin (Fintype.card V)) V _ lin.toLE :=
      ⟨g, @StrictMono.le_iff_le (Fin (Fintype.card V)) V _ lin.toPreorder _ (hstrict hg)⟩
    have hcomp : @OrderIso.trans (Fin (Fintype.card V)) V (Fin (Fintype.card V)) _ lin.toLE _
        ofF (@OrderIso.symm (Fin (Fintype.card V)) V _ lin.toLE ofG) = OrderIso.refl _ :=
      Subsingleton.elim _ _
    ext i; simpa [ofF, ofG] using congrArg
      (fun e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) ↦ ofG (e i)) hcomp
  have hpos := hD.one_le_hamiltonianChainCount; rw [hamiltonianChainCount_def] at hpos ⊢
  obtain ⟨⟨f₀, hf₀⟩⟩ := Nat.card_pos_iff.mp hpos
  have _ : Unique {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianChain f} :=
    { default := ⟨f₀, hf₀⟩, uniq := fun ⟨g, hg⟩ ↦ Subtype.ext (heq_ham hg hf₀) }
  exact Nat.card_unique

/-- **Schütte's $k$-paradoxical property** ($S_k$): every $k$-element subset $S \subseteq V$ is
beaten by some external vertex $w \notin S$ ($\forall u \in S,\; D.\mathrm{Adj}\;w\;u$).
On a finite type with $|V| < k$ this holds vacuously, so finite consequences assume
$k \le |V|$ (or $k < |V|$). -/
def IsParadoxical {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, #S = k → ∃ w ∉ S, ∀ u ∈ S, D.Adj w u

/-- Definitional unfolding of `Digraph.IsParadoxical`. -/
theorem isParadoxical_def {V : Type*} (D : Digraph V) (k : ℕ) :
    D.IsParadoxical k = ∀ S : Finset V, #S = k → ∃ w ∉ S, ∀ u ∈ S, D.Adj w u := rfl

/-- Characterization of `Digraph.IsParadoxical` by dominating external vertices for $k$-subsets. -/
@[simp, grind =] theorem isParadoxical_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    D.IsParadoxical k ↔ ∀ S : Finset V, #S = k → ∃ w ∉ S, ∀ u ∈ S, D.Adj w u := .rfl

/-- Decidable instance for `Digraph.IsParadoxical` on finite decidable vertex types. -/
instance instDecidableIsParadoxical {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) : Decidable (D.IsParadoxical k) :=
  decidable_of_iff
    (∀ S ∈ (Finset.univ : Finset V).powersetCard k, ∃ w ∈ Sᶜ, ∀ u ∈ S, D.Adj w u)
    ⟨fun h S hS ↦ let ⟨w, hw, hall⟩ := h S (Finset.mem_powersetCard_univ.mpr hS)
      ⟨w, Finset.mem_compl.mp hw, hall⟩,
     fun h S hS ↦ let ⟨w, hw, hall⟩ := h S (Finset.mem_powersetCard_univ.mp hS)
      ⟨w, Finset.mem_compl.mpr hw, hall⟩⟩

/-- A digraph $D$ on $V$ is $0$-paradoxical if and only if $V$ is nonempty. -/
theorem isParadoxical_zero_iff {V : Type*} {D : Digraph V} :
    D.IsParadoxical 0 ↔ Nonempty V := by
  rw [isParadoxical_iff]
  refine ⟨fun h ↦ let ⟨w, _, _⟩ := h ∅ Finset.card_empty; ⟨w⟩, fun ⟨w⟩ S hS ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hS]
  exact ⟨w, Finset.notMem_empty w, fun _ hu ↦ (Finset.notMem_empty _ hu).elim⟩

/-- Downward monotonicity of `IsParadoxical` in $k$ when $l \le k \le |V|$. -/
theorem IsParadoxical.mono_le {V : Type*} [Fintype V] {D : Digraph V} {l k : ℕ}
    (hlk : l ≤ k) (hk : k ≤ Fintype.card V) (hD : D.IsParadoxical k) :
    D.IsParadoxical l := by
  classical
  intro S₀ hS₀
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_superset_card_eq (s := S₀) (hS₀ ▸ hlk) hk
  obtain ⟨w, hwS, hall⟩ := hD S hcard
  exact ⟨w, fun hw0 ↦ hwS (hsub hw0), fun u hu0 ↦ hall u (hsub hu0)⟩

/-- Any $k$-paradoxical digraph on a finite vertex type $V$ with $k \le |V|$ satisfies
$k + 1 \le |V|$. -/
theorem IsParadoxical.succ_le_card {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : k ≤ Fintype.card V) (hpar : D.IsParadoxical k) :
    k + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  obtain ⟨w, hwS, -⟩ := hpar S hS
  have hle : #(insert w S) ≤ Fintype.card V := Finset.card_le_univ _
  rwa [Finset.card_insert_of_notMem hwS, hS] at hle

/-- No nonempty finite transitive tournament can be $k$-paradoxical for any $1 \le k \le |V|$. -/
theorem IsParadoxical.not_isTrans {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} {k : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) (hD : D.IsTournament) (hpar : D.IsParadoxical k) :
    ¬ IsTrans V D.Adj := by
  classical
  intro htrans; let lin : LinearOrder V := hD.toLinearOrder htrans
  obtain ⟨v₀, -, hv₀_min⟩ :=
    @Finset.exists_min_image V V lin Finset.univ id Finset.univ_nonempty
  obtain ⟨w, -, hw_adj⟩ := (hpar.mono_le hk1 hkV) {v₀} (Finset.card_singleton v₀)
  exact @not_lt_of_ge V lin.toPreorder v₀ w (hv₀_min w (Finset.mem_univ w))
    ((hD.toLinearOrder_lt htrans w v₀).mpr (hw_adj v₀ (Finset.mem_singleton_self v₀)))
end HamiltonianAndParadoxicalDefs

/-! ### 2. Uniform Random Tournament Measure -/
section UniformTournamentMeasure
/-- Canonical measurable space on `Digraph V`, pulled back from `V → V → Prop` along
`Digraph.Adj`. -/
instance instMeasurableSpace {V : Type*} : MeasurableSpace (Digraph V) :=
  .comap Digraph.Adj inferInstance

private lemma measurable_adj_apply {V : Type*} (u v : V) :
    Measurable (fun D : Digraph V ↦ D.Adj u v) :=
  (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (comap_measurable _))

/-- On any countable vertex type $V$, singletons in `Digraph V` are measurable. -/
instance instMeasurableSingletonClass {V : Type*} [Countable V] :
    MeasurableSingletonClass (Digraph V) where
  measurableSet_singleton D₀ := by
    have h : MeasurableSet {D : Digraph V | ∀ p : V × V, D.Adj p.1 p.2 = D₀.Adj p.1 p.2} := by
      rw [show {D : Digraph V | ∀ p : V × V, D.Adj p.1 p.2 = D₀.Adj p.1 p.2} =
          ⋂ p : V × V, (fun D : Digraph V ↦ D.Adj p.1 p.2) ⁻¹' {D₀.Adj p.1 p.2} by ext; simp]
      exact MeasurableSet.iInter fun p ↦ (measurable_adj_apply p.1 p.2) MeasurableSet.of_discrete
    convert h using 1; ext D; simp [Digraph.ext_iff, funext_iff, Prod.forall]

private noncomputable def tournamentEquivBoolPairs (V : Type*) :
    {D : Digraph V // D.IsTournament} ≃ ({e : Sym2 V // ¬ e.IsDiag} → Bool) := by
  classical
  refine
    { toFun := fun D e ↦ decide (D.1.Adj (Quot.out e.1).1 (Quot.out e.1).2)
      invFun := fun ω ↦
        ⟨{ Adj := fun u v ↦ ∃ hne : u ≠ v,
            (if ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩
              then (Quot.out s(u, v)).1 else (Quot.out s(u, v)).2) = u },
         by
          rw [isTournament_iff_isLoopless_and_forall_ne]
          refine ⟨fun v ⟨hne, _⟩ ↦ hne rfl, fun u v hne ↦ ?_⟩
          have hp : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
          have hswap : Quot.out s(v, u) = Quot.out s(u, v) := congrArg Quot.out Sym2.eq_swap
          have hpair : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ :
              {e : Sym2 V // ¬ e.IsDiag}) =
              ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext Sym2.eq_swap
          refine ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ ?_, fun hnot ↦ ⟨hne, ?_⟩⟩
          · rw [hpair, hswap] at hv
            cases hω : ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ <;>
              simp only [hω, Bool.false_eq_true, ↓reduceIte] at hu hv <;>
              rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
          · have hnot' : (if ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true
                then (Quot.out s(u, v)).1 else (Quot.out s(u, v)).2) ≠ v := fun hv ↦
              hnot ⟨hne.symm, by rw [hpair, hswap]; exact hv⟩
            cases hω : ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ <;>
              simp only [hω, Bool.false_eq_true, ↓reduceIte] at hnot' ⊢ <;>
              rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨D, hD⟩; ext u v; dsimp only
    by_cases heq : u = v
    · subst heq
      exact ⟨fun ⟨h, _⟩ ↦ (h rfl).elim, fun h ↦ (hD.isLoopless.not_adj_self u h).elim⟩
    · have hne : u ≠ v := heq
      set a := (Quot.out s(u, v)).1; set b := (Quot.out s(u, v)).2
      have hp : s(a, b) = s(u, v) := Quot.out_eq s(u, v)
      have hiff : (if @decide (D.Adj a b) (Classical.propDecidable _) = true then a else b) = u ↔
          D.Adj u v := by
        rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> by_cases hadj : D.Adj a b
        · rw [@decide_eq_true _ (Classical.propDecidable _) hadj, ite_eq_left rfl, ha]
          exact iff_of_true rfl (ha ▸ hb ▸ hadj)
        · rw [@decide_eq_false _ (Classical.propDecidable _) hadj,
            ite_eq_right Bool.false_ne_true, hb]
          exact iff_of_false hne.symm (ha ▸ hb ▸ hadj)
        · rw [@decide_eq_true _ (Classical.propDecidable _) hadj, ite_eq_left rfl, ha]
          exact iff_of_false hne.symm (hD.isOriented.not_adj_symm (ha ▸ hb ▸ hadj))
        · rw [@decide_eq_false _ (Classical.propDecidable _) hadj,
            ite_eq_right Bool.false_ne_true, hb]
          exact iff_of_true rfl ((hD.adj_iff_not_adj hne).mpr (ha ▸ hb ▸ hadj))
      exact ⟨fun ⟨_, h⟩ ↦ hiff.mp h, fun h ↦ ⟨hne, hiff.mpr h⟩⟩
  · intro ω; ext e; dsimp only
    set a := (Quot.out e.1).1; set b := (Quot.out e.1).2
    have hp : s(a, b) = e.1 := Quot.out_eq e.1
    have hne : a ≠ b := fun h ↦ e.2 (by rw [← hp, h, Sym2.mk_isDiag_iff])
    have heq_e :
        (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : {z : Sym2 V // ¬ z.IsDiag}) = e :=
      Subtype.ext hp
    have hout_eq : Quot.out s(a, b) = Quot.out e.1 := congrArg Quot.out hp
    cases hω : ω e
    · refine @decide_eq_false _ (Classical.propDecidable _) fun ⟨_, h⟩ ↦ ?_
      simp only [heq_e, hω, Bool.false_eq_true, ↓reduceIte, hout_eq] at h; exact hne h.symm
    · refine @decide_eq_true _ (Classical.propDecidable _) ⟨hne, ?_⟩
      simp only [heq_e, hω, ↓reduceIte, hout_eq]; rfl

private lemma natCard_sym2_not_isDiag (V : Type*) [Fintype V] :
    Nat.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V),
    ← SimpleGraph.card_edgeSet]
  exact Fintype.card_congr
    { toFun := fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ⟨e.1, by
        rcases e with ⟨e1, he2⟩; induction e1 with | _ u v =>
          exact (SimpleGraph.mem_edgeSet _).mpr (Sym2.mk_isDiag_iff.not.mp he2)⟩
      invFun := fun e : (⊤ : SimpleGraph V).edgeSet ↦
        ⟨e.1, (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }

/-- The number of tournaments on a finite vertex type $V$ equals $2^{\binom{|V|}{2}}$. -/
theorem natCard_isTournament (V : Type*) [Fintype V] :
    Nat.card {D : Digraph V // D.IsTournament} = 2 ^ ((Fintype.card V).choose 2) := by
  classical
  rw [Nat.card_congr (tournamentEquivBoolPairs V), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, natCard_sym2_not_isDiag]

@[instance_reducible]
private noncomputable def fintypeDigraph (V : Type*) [Fintype V] : Fintype (Digraph V) := by
  classical
  exact Fintype.ofEquiv (V → V → Bool)
    { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
      invFun := fun D u v ↦ decide (D.Adj u v)
      left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
      right_inv := fun D ↦ by ext u v; simp }

/-- The uniform random tournament measure $\mathbb{T}(V)$ on `Digraph V` (`uniformOn {D |
D.IsTournament}`, a probability measure whenever $V$ is finite). -/
noncomputable def uniformTournamentMeasure (V : Type*) : Measure (Digraph V) :=
  ProbabilityTheory.uniformOn {D : Digraph V | D.IsTournament}

/-- Definitional unfolding of `Digraph.uniformTournamentMeasure`. -/
theorem uniformTournamentMeasure_def (V : Type*) :
    uniformTournamentMeasure V = ProbabilityTheory.uniformOn {D : Digraph V | D.IsTournament} := rfl

/-- For every finite vertex type $V$ (including empty $V$), `uniformTournamentMeasure V` is a
probability measure. -/
instance instIsProbabilityMeasureUniformTournamentMeasure (V : Type*) [Finite V] :
    IsProbabilityMeasure (uniformTournamentMeasure V) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V; let β := Fintype.equivFin V
  let l : LinearOrder V := LinearOrder.lift' β β.injective; rw [uniformTournamentMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨ofLinearOrder l, isTournament_ofLinearOrder l⟩

private lemma card_filter_isTournament {V : Type*} [Fintype V]
    (instD : Fintype (Digraph V)) (decT : DecidablePred (IsTournament (V := V))) :
    #(@Finset.filter (Digraph V) IsTournament decT (@Finset.univ (Digraph V) instD)) =
      2 ^ ((Fintype.card V).choose 2) := by
  classical
  let TFin := @Finset.filter (Digraph V) IsTournament decT (@Finset.univ (Digraph V) instD)
  have h := natCard_isTournament V
  rw [Nat.card_eq_fintype_card] at h; rw [← Fintype.card_coe, ← h]
  exact Fintype.card_congr
    { toFun := fun x : TFin ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x : {D : Digraph V // D.IsTournament} ↦
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }

/-- Under `uniformTournamentMeasure V`, each tournament $D$ on $V$ has point mass
$2^{-\binom{|V|}{2}}$. -/
theorem uniformTournamentMeasure_real_singleton_of_isTournament {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    (uniformTournamentMeasure V).real {D} = ((2 : ℝ) ^ ((Fintype.card V).choose 2))⁻¹ := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V
  let TFin := (Finset.univ : Finset (Digraph V)).filter IsTournament
  rw [uniformTournamentMeasure_def,
    show {E : Digraph V | E.IsTournament} = (TFin : Set (Digraph V)) by ext; simp [TFin],
    measureReal_def, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD⟩),
    card_filter_isTournament inferInstance inferInstance, ENNReal.toReal_inv]
  norm_cast

/-- On a finite vertex type $V$, any non-tournament digraph $D$ has point mass $0$ under
`uniformTournamentMeasure V`. -/
theorem uniformTournamentMeasure_real_singleton_of_not_isTournament {V : Type*} [Finite V]
    {D : Digraph V} (hD : ¬ D.IsTournament) :
    (uniformTournamentMeasure V).real {D} = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype (Digraph V) := fintypeDigraph V
  let TFin := (Finset.univ : Finset (Digraph V)).filter IsTournament
  rw [uniformTournamentMeasure_def,
    show {E : Digraph V | E.IsTournament} = (TFin : Set (Digraph V)) by ext; simp [TFin],
    measureReal_def, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_right (fun h ↦ hD (Finset.mem_filter.mp h).2), ENNReal.toReal_zero]

/-- **Independent fair-coin pair-orientation law**: on a finite vertex type $V$, distinct pairs
$u_i \ne v_i$ ($i \in I$) with pairwise distinct $\{u_i, v_i\}$ have joint orientation probability
$2^{-|I|}$ under `uniformTournamentMeasure V`. -/
theorem uniformTournamentMeasure_real_adj_orientation {V ι : Type*} [Finite V] (I : Finset ι)
    {u v : ι → V} (hne : ∀ i ∈ I, u i ≠ v i)
    (hinj : Set.InjOn (fun i : ι ↦ s(u i, v i)) (I : Set ι)) :
    (uniformTournamentMeasure V).real {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)} =
      ((2 : ℝ) ^ #I)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V; let φ := tournamentEquivBoolPairs V
  let TFin : Finset (Digraph V) := Finset.univ.filter IsTournament
  let E : Set (Digraph V) := {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)}
  let pairOf (i : ι) (hi : i ∈ I) : {e : Sym2 V // ¬ e.IsDiag} :=
    ⟨s(u i, v i), Sym2.mk_isDiag_iff.not.mpr (hne i hi)⟩
  let bitOf (i : ι) : Bool := decide ((Quot.out s(u i, v i)).1 = u i)
  have hiff_φ (D : {D : Digraph V // D.IsTournament}) :
      D.1 ∈ E ↔ ∀ i (hi : i ∈ I), φ D (pairOf i hi) = bitOf i := by
    have hD_eq : (φ.symm (φ D)).1 = D.1 := congrArg Subtype.val (φ.symm_apply_apply D)
    refine ⟨fun hDE i hi ↦ ?_, fun hω i hi ↦ ?_⟩
    · have hadj : (φ.symm (φ D)).1.Adj (u i) (v i) := by rw [hD_eq]; exact hDE i hi
      obtain ⟨_, heq_u⟩ := hadj
      have hp : s((Quot.out s(u i, v i)).1, (Quot.out s(u i, v i)).2) = s(u i, v i) :=
        Quot.out_eq _
      change φ D ⟨s(u i, v i), _⟩ = _
      cases hω : φ D ⟨s(u i, v i), Sym2.mk_isDiag_iff.not.mpr (hne i hi)⟩
      · simp only [hω, Bool.false_eq_true, ↓reduceIte] at heq_u
        have hnot : (Quot.out s(u i, v i)).1 ≠ u i := fun h1 ↦ hne i hi <| by
          rcases Sym2.eq_iff.mp hp with ⟨hu1, hv2⟩ | ⟨hv1, _⟩
          · exact hu1.symm.trans (h1.trans (heq_u.symm.trans hv2))
          · exact h1.symm.trans hv1
        simp [bitOf, hnot]
      · simp only [hω, ↓reduceIte] at heq_u; simp [bitOf, heq_u]
    · rw [← hD_eq]; refine ⟨hne i hi, ?_⟩
      have hp : s((Quot.out s(u i, v i)).1, (Quot.out s(u i, v i)).2) = s(u i, v i) :=
        Quot.out_eq _
      change (if φ D (pairOf i hi) = true then _ else _) = u i; rw [hω i hi]
      by_cases h1 : (Quot.out s(u i, v i)).1 = u i
      · simp [bitOf, h1]
      · have h2 : (Quot.out s(u i, v i)).2 = u i :=
          ((Sym2.eq_iff.mp hp).resolve_left fun h ↦ h1 h.1).2
        simp [bitOf, h1, h2]
  let S_pairs : Finset {e : Sym2 V // ¬ e.IsDiag} := I.attach.image (fun x ↦ pairOf x.1 x.2)
  have hS_card : #S_pairs = #I := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    exact fun x _ y _ hxy ↦ Subtype.ext
      (hinj (Finset.mem_coe.mpr x.2) (Finset.mem_coe.mpr y.2) (congrArg Subtype.val hxy))
  have hcard_good :
      #(TFin.filter (fun D ↦ D ∈ E)) * 2 ^ #I = 2 ^ ((Fintype.card V).choose 2) := by
    let GoodΩ := {ω : {e : Sym2 V // ¬ e.IsDiag} → Bool //
      ∀ i (hi : i ∈ I), ω (pairOf i hi) = bitOf i}
    have hbij : #(TFin.filter (fun D ↦ D ∈ E)) = Fintype.card GoodΩ := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨φ ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩,
            (hiff_φ _).mp (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨(φ.symm y.1).1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm y.1).2⟩,
              (hiff_φ (φ.symm y.1)).mpr (by simpa using y.2)⟩⟩
          left_inv := fun x ↦ Subtype.ext <| by
            dsimp only
            exact congrArg Subtype.val
              (φ.symm_apply_apply ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩)
          right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
    let target (e : S_pairs) : Bool := bitOf (Finset.mem_image.mp e.2).choose.1
    have hGoodΩ_equiv : GoodΩ ≃ ({e : {z : Sym2 V // ¬ z.IsDiag} // e ∉ S_pairs} → Bool) :=
      { toFun := fun ω e ↦ ω.1 e.1
        invFun := fun rest ↦
          ⟨fun e ↦ if he : e ∈ S_pairs then target ⟨e, he⟩ else rest ⟨e, he⟩, fun i hi ↦ by
            have hmem : pairOf i hi ∈ S_pairs :=
              Finset.mem_image_of_mem _ (Finset.mem_attach I ⟨i, hi⟩)
            dsimp only; rw [dite_eq_left hmem]; dsimp only [target]
            rw [hinj (Finset.mem_coe.mpr (Finset.mem_image.mp hmem).choose.2)
              (Finset.mem_coe.mpr hi)
              (congrArg Subtype.val (Finset.mem_image.mp hmem).choose_spec.2)]⟩
        left_inv := fun ω ↦ by
          ext e; dsimp only; by_cases he : e ∈ S_pairs
          · rw [dite_eq_left he]; dsimp only [target]
            set x := (Finset.mem_image.mp he).choose
            rw [← (Finset.mem_image.mp he).choose_spec.2, ω.2 x.1 x.2]
          · rw [dite_eq_right he]
        right_inv := fun rest ↦ by ext e; dsimp only; exact dite_eq_right e.2 }
    have hc_diag : Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_sym2_not_isDiag]
    rw [hbij, Fintype.card_congr hGoodΩ_equiv, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_of_subtype S_pairsᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl, hc_diag,
      hS_card, ← pow_add,
      Nat.sub_add_cancel (hS_card ▸ (Finset.card_le_univ S_pairs).trans_eq hc_diag)]
  rw [uniformTournamentMeasure_def,
    show {E : Digraph V | E.IsTournament} = (TFin : Set (Digraph V)) by ext; simp [TFin],
    show {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)} =
      ((Finset.univ.filter (fun D ↦ D ∈ E) : Finset (Digraph V)) : Set (Digraph V)) by
      ext D; simp [E],
    measureReal_def, ProbabilityTheory.uniformOn_apply_finset,
    show TFin ∩ Finset.univ.filter (fun D ↦ D ∈ E) = TFin.filter (fun D ↦ D ∈ E) by ext; simp,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_filter_isTournament inferInstance inferInstance]
  have hpow_ne : (2 : ℝ) ^ #I ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [div_eq_iff (by positivity : ((2 ^ (Fintype.card V).choose 2 : ℕ) : ℝ) ≠ 0)]
  have hcast : (#(TFin.filter (fun D ↦ D ∈ E)) : ℝ) * (2 : ℝ) ^ #I =
      ((2 ^ (Fintype.card V).choose 2 : ℕ) : ℝ) := by exact_mod_cast hcard_good
  calc (#(TFin.filter (fun D ↦ D ∈ E)) : ℝ)
      = ((#(TFin.filter (fun D ↦ D ∈ E)) : ℝ) * (2 : ℝ) ^ #I) * ((2 : ℝ) ^ #I)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    _ = ((2 : ℝ) ^ #I)⁻¹ * ((2 ^ (Fintype.card V).choose 2 : ℕ) : ℝ) := by rw [hcast, mul_comm]
end UniformTournamentMeasure

/-! ### 3. Szele's Hamiltonian Path Theorem and Erdős's Paradoxical Tournament Theorem -/
section SzeleAndParadoxical
/-- **Szele's Hamiltonian path expectation theorem (1943)**: under `uniformTournamentMeasure V` on a
finite vertex type $V$, $\mathbb{E}[h(D)] = \frac{|V|!}{2^{|V| - 1}}$. -/
theorem integral_hamiltonianChainCount_uniformTournamentMeasure (V : Type*) [Fintype V] :
    ∫ D, (D.hamiltonianChainCount : ℝ) ∂uniformTournamentMeasure V =
      ((Fintype.card V).factorial : ℝ) / (2 : ℝ) ^ (Fintype.card V - 1) := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V
  by_cases hV1 : Fintype.card V ≤ 1
  · have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
    simp_rw [hamiltonianChainCount_of_subsingleton, Nat.cast_one]
    rw [integral_const, probReal_univ, one_smul, show Fintype.card V - 1 = 0 by omega]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  · let H (f : Fin (Fintype.card V) ≃ V) : Set (Digraph V) :=
      {D : Digraph V | D.IsHamiltonianChain f}
    have hcount_sum (D : Digraph V) : (D.hamiltonianChainCount : ℝ) =
        ∑ f : Fin (Fintype.card V) ≃ V, (H f).indicator (1 : Digraph V → ℝ) D := by
      rw [hamiltonianChainCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by
        by_cases hf : D.IsHamiltonianChain f <;> simp [Set.indicator, H]
    simp_rw [hcount_sum]
    rw [integral_finsetSum Finset.univ
      (f := fun (f : Fin (Fintype.card V) ≃ V) (D : Digraph V) ↦
        (H f).indicator (1 : Digraph V → ℝ) D) (fun _ _ ↦ Integrable.of_finite)]
    have hprob_f (f : Fin (Fintype.card V) ≃ V) :
        (∫ D, (H f).indicator (1 : Digraph V → ℝ) D ∂uniformTournamentMeasure V) =
          ((2 : ℝ) ^ (Fintype.card V - 1))⁻¹ := by
      rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))]
      let I : Finset (Fin (Fintype.card V - 1)) := Finset.univ
      let u (i : Fin (Fintype.card V - 1)) : V := f ⟨i.1, by omega⟩
      let v (i : Fin (Fintype.card V - 1)) : V := f ⟨i.1 + 1, by omega⟩
      have hH_eq : H f = {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)} := by
        ext D; simp only [H, Set.mem_ofPred_eq, isHamiltonianChain_iff, I, Finset.mem_univ,
          forall_true_left, u, v]
        exact ⟨fun h i ↦ h ⟨i.1, by omega⟩ (by simpa using Nat.add_lt_of_lt_sub i.2),
          fun h i hi ↦ h ⟨i.1, Nat.lt_sub_of_add_lt hi⟩⟩
      have hne : ∀ i ∈ I, u i ≠ v i := fun i _ ↦
        f.injective.ne (fun heq ↦ by simpa using Fin.mk.inj heq)
      have hinj : Set.InjOn (fun i : Fin (Fintype.card V - 1) ↦ s(u i, v i))
          (I : Set (Fin (Fintype.card V - 1))) := fun i _ j _ hij ↦ by
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (Fin.mk.inj (f.injective h1))
        · have := Fin.mk.inj (f.injective h1); have := Fin.mk.inj (f.injective h2); omega
      rw [hH_eq, uniformTournamentMeasure_real_adj_orientation I hne hinj, Finset.card_univ,
        Fintype.card_fin]
    simp_rw [hprob_f]
    rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin V)),
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- **Szele's Hamiltonian path lower bound (1943)**: on every finite vertex type $V$, there exists a
tournament $D$ with $\frac{|V|!}{2^{|V| - 1}} \le h(D)$. -/
theorem exists_isTournament_le_hamiltonianChainCount (V : Type*) [Fintype V] :
    ∃ D : Digraph V, D.IsTournament ∧
      ((Fintype.card V).factorial : ℝ) / (2 : ℝ) ^ (Fintype.card V - 1) ≤
        (D.hamiltonianChainCount : ℝ) := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V
  let TFin : Finset (Digraph V) := Finset.univ.filter IsTournament
  let β := Fintype.equivFin V; let l : LinearOrder V := LinearOrder.lift' β β.injective
  obtain ⟨D₀, hD₀T, hle⟩ := exists_mem_le_integral_uniformOn_finset
    ⟨ofLinearOrder l,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTournament_ofLinearOrder l⟩⟩
    (fun D : Digraph V ↦ (D.hamiltonianChainCount : ℝ))
  refine ⟨D₀, (Finset.mem_filter.mp hD₀T).2, ?_⟩
  rwa [← show {E : Digraph V | E.IsTournament} = (TFin : Set (Digraph V)) by ext; simp [TFin],
    ← uniformTournamentMeasure_def,
    integral_hamiltonianChainCount_uniformTournamentMeasure] at hle

private lemma uniformTournamentMeasure_real_bad_subset_eq {V : Type*} [Fintype V]
    (S : Finset V) :
    (uniformTournamentMeasure V).real {D : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, D.Adj w u} =
      (1 - (2 : ℝ) ^ (-(#S : ℤ))) ^ (Fintype.card V - #S) := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V; let P := uniformTournamentMeasure V
  let Dom (w : V) : Set (Digraph V) := {D : Digraph V | ∀ u ∈ S, D.Adj w u}
  have hDom_inter {T : Finset V} (hTS : Disjoint T S) :
      P.real (⋂ w ∈ T, Dom w) = ((2 : ℝ) ^ (-(#S : ℤ))) ^ #T := by
    let I : Finset (V × V) := T ×ˢ S
    have hI_ne : ∀ p ∈ I, p.1 ≠ p.2 := fun p hp heq ↦
      Finset.disjoint_left.mp hTS
        (Finset.mem_product.mp hp).1 (heq ▸ (Finset.mem_product.mp hp).2)
    have hI_inj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (I : Set (V × V)) :=
      fun p hp q hq h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2) fun ⟨h1, _⟩ ↦
          (Finset.disjoint_left.mp hTS (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
            (h1 ▸ (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2)).elim
    have heq : (⋂ w ∈ T, Dom w) = {D : Digraph V | ∀ p ∈ I, D.Adj p.1 p.2} := by
      ext D; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Dom, I, Prod.forall, Finset.mem_product]
      exact ⟨fun h a b hab ↦ h a hab.1 b hab.2, fun h a ha b hb ↦ h a b ⟨ha, hb⟩⟩
    rw [heq, show P.real {D : Digraph V | ∀ p ∈ I, D.Adj p.1 p.2} = ((2 : ℝ) ^ #I)⁻¹ from
      uniformTournamentMeasure_real_adj_orientation I hI_ne hI_inj,
      Finset.card_product, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have hind_eq (D : Digraph V) :
      {E : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, E.Adj w u}.indicator (1 : Digraph V → ℝ) D =
        ∑ T ∈ Sᶜ.powerset,
          (-1 : ℝ) ^ #T * (⋂ w ∈ T, Dom w).indicator (1 : Digraph V → ℝ) D := by
    let A : Finset V := Sᶜ.filter (fun w ↦ D ∈ Dom w)
    have hsum_A : ∑ T ∈ Sᶜ.powerset,
        (-1 : ℝ) ^ #T * (⋂ w ∈ T, Dom w).indicator (1 : Digraph V → ℝ) D =
        ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T := by
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr
        (Finset.filter_subset (fun w ↦ D ∈ Dom w) Sᶜ))]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hmem : D ∈ ⋂ w ∈ T, Dom w := Set.mem_biInter fun w hw ↦
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hw)).2
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · intro T hT hnot
        have hnot_mem : D ∉ ⋂ w ∈ T, Dom w := fun hall ↦
          hnot (Finset.mem_powerset.mpr fun w hw ↦
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hT hw, Set.mem_iInter₂.mp hall w hw⟩)
        rw [Set.indicator_of_notMem hnot_mem, mul_zero]
    have hbinom : ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T = (1 + (-1 : ℝ)) ^ #A := by
      rw [A.sum_powerset_apply_card (fun k ↦ (-1 : ℝ) ^ k), add_comm 1 (-1 : ℝ),
        add_pow (-1 : ℝ) 1 #A]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm, nsmul_eq_mul]
    rw [hsum_A, hbinom, add_neg_cancel]
    by_cases hA : A = ∅
    · have hbad : D ∈ {E : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, E.Adj w u} :=
        fun ⟨w, hwS, hall⟩ ↦ Finset.eq_empty_iff_forall_notMem.mp hA w
          (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwS, hall⟩)
      rw [hA, Finset.card_empty, pow_zero, Set.indicator_of_mem hbad, Pi.one_apply]
    · obtain ⟨w, hwA⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      have hnot_bad : D ∉ {E : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, E.Adj w u} := fun h ↦
        h ⟨w, Finset.mem_compl.mp (Finset.mem_filter.mp hwA).1, (Finset.mem_filter.mp hwA).2⟩
      rw [Set.indicator_of_notMem hnot_bad, zero_pow (Finset.card_pos.mpr ⟨w, hwA⟩).ne']
  change P.real {D : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, D.Adj w u} = _
  rw [← integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))]; simp_rw [hind_eq]
  rw [integral_finsetSum Sᶜ.powerset
    (f := fun (T : Finset V) (D : Digraph V) ↦
      (-1 : ℝ) ^ #T * (⋂ w ∈ T, Dom w).indicator (1 : Digraph V → ℝ) D)
    (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ T ∈ Sᶜ.powerset,
      (∫ D, (-1 : ℝ) ^ #T * (⋂ w ∈ T, Dom w).indicator (1 : Digraph V → ℝ) D ∂P) =
        (-(2 : ℝ) ^ (-(#S : ℤ))) ^ #T := fun T hT ↦ by
    rw [integral_const_mul, integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _)),
      hDom_inter (disjoint_compl_left.mono_left (Finset.mem_powerset.mp hT)), ← mul_pow,
      neg_one_mul]
  rw [Finset.sum_congr rfl hterm,
    Sᶜ.sum_powerset_apply_card (fun k ↦ (-(2 : ℝ) ^ (-(#S : ℤ))) ^ k)]
  have hexp : (1 - (2 : ℝ) ^ (-(#S : ℤ))) ^ #Sᶜ =
      ∑ k ∈ Finset.range (#Sᶜ + 1), (#Sᶜ).choose k • (-(2 : ℝ) ^ (-(#S : ℤ))) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm, nsmul_eq_mul]
  rw [← hexp, Finset.card_compl]

/-- **Erdős's paradoxical tournament bad-event polynomial bound**: for every $k \in \mathbb{N}$
on a finite vertex type $V$,
$\mathbb{T}(V)(\neg S_k) \le \binom{|V|}{k} (1 - 2^{-k})^{|V| - k}$. -/
theorem uniformTournamentMeasure_real_not_isParadoxical_le {V : Type*} [Fintype V] (k : ℕ) :
    (uniformTournamentMeasure V).real {D : Digraph V | ¬ D.IsParadoxical k} ≤
      ((Fintype.card V).choose k : ℝ) *
        (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (Fintype.card V - k) := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V; let P := uniformTournamentMeasure V
  let B (S : Finset V) : Set (Digraph V) := {D : Digraph V | ¬ ∃ w ∉ S, ∀ u ∈ S, D.Adj w u}
  rw [show {D : Digraph V | ¬ D.IsParadoxical k} =
      ⋃ S ∈ (Finset.univ : Finset V).powersetCard k, B S by ext; simp [isParadoxical_iff, B]]
  calc P.real (⋃ S ∈ (Finset.univ : Finset V).powersetCard k, B S)
      ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard k, P.real (B S) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _ ∈ (Finset.univ : Finset V).powersetCard k,
          (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (Fintype.card V - k) :=
        Finset.sum_congr rfl fun S hS ↦ by
          simpa [P, B, Finset.mem_powersetCard_univ.mp hS] using
            uniformTournamentMeasure_real_bad_subset_eq S
    _ = ((Fintype.card V).choose k : ℝ) *
          (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (Fintype.card V - k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- **Erdős's paradoxical tournament bad-event exponential bound**: for every $k \in \mathbb{N}$ on
a finite vertex type $V$,
$\mathbb{T}(V)(\neg S_k) \le \binom{|V|}{k} \exp(-2^{-k} (|V| - k))$. -/
theorem uniformTournamentMeasure_real_not_isParadoxical_le_mul_exp {V : Type*} [Fintype V]
    (k : ℕ) :
    (uniformTournamentMeasure V).real {D : Digraph V | ¬ D.IsParadoxical k} ≤
      ((Fintype.card V).choose k : ℝ) *
        Real.exp (-(2 : ℝ) ^ (-(k : ℤ)) * ((Fintype.card V - k : ℕ) : ℝ)) := by
  refine (uniformTournamentMeasure_real_not_isParadoxical_le k).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hle1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h1sub_exp : 1 - (2 : ℝ) ^ (-(k : ℤ)) ≤ Real.exp (-(2 : ℝ) ^ (-(k : ℤ))) := by
    linarith [Real.add_one_le_exp (-(2 : ℝ) ^ (-(k : ℤ)))]
  exact (pow_le_pow_left₀ (by linarith) h1sub_exp _).trans_eq
    (by rw [← Real.exp_nat_mul, mul_comm])

private lemma uniformTournamentMeasure_real_isParadoxical_pos_of_bad_lt_one {V : Type*} [Finite V]
    {k : ℕ} (hlt : (uniformTournamentMeasure V).real {D : Digraph V | ¬ D.IsParadoxical k} < 1) :
    0 < (uniformTournamentMeasure V).real
      {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k} := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V; let P := uniformTournamentMeasure V
  have hcompl : P.real {D : Digraph V | D.IsParadoxical k} =
      1 - P.real {D : Digraph V | ¬ D.IsParadoxical k} := by
    rw [show {D : Digraph V | D.IsParadoxical k} = {D : Digraph V | ¬ D.IsParadoxical k}ᶜ by
        ext; simp,
      probReal_compl_eq_one_sub (Set.Finite.measurableSet (Set.toFinite _))]
  have hrestrict : P.real {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k} =
      P.real {D : Digraph V | D.IsParadoxical k} := by
    dsimp only [P]; rw [uniformTournamentMeasure_def, measureReal_def, measureReal_def,
      show {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k} =
        {D : Digraph V | D.IsTournament} ∩ {D : Digraph V | D.IsParadoxical k} from rfl,
      ProbabilityTheory.uniformOn_inter_self (Set.toFinite _)]
  change 0 < P.real {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k}
  change P.real {D : Digraph V | ¬ D.IsParadoxical k} < 1 at hlt; linarith

/-- **Erdős's paradoxical tournament positive-probability criterion** (polynomial form): if
$\binom{|V|}{k} (1 - 2^{-k})^{|V| - k} < 1$, then $\mathbb{T}(V)(S_k) > 0$. -/
theorem uniformTournamentMeasure_real_isParadoxical_pos_of_lt_one {V : Type*} [Fintype V] {k : ℕ}
    (hlt : ((Fintype.card V).choose k : ℝ) *
      (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (Fintype.card V - k) < 1) :
    0 < (uniformTournamentMeasure V).real {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k} :=
  uniformTournamentMeasure_real_isParadoxical_pos_of_bad_lt_one
    ((uniformTournamentMeasure_real_not_isParadoxical_le k).trans_lt hlt)

/-- **Erdős's paradoxical tournament positive-probability criterion** (exponential form): if
$\binom{|V|}{k} \exp(-2^{-k} (|V| - k)) < 1$, then $\mathbb{T}(V)(S_k) > 0$. -/
theorem uniformTournamentMeasure_real_isParadoxical_pos_of_exp_lt_one {V : Type*} [Fintype V]
    {k : ℕ} (hlt : ((Fintype.card V).choose k : ℝ) *
      Real.exp (-(2 : ℝ) ^ (-(k : ℤ)) * ((Fintype.card V - k : ℕ) : ℝ)) < 1) :
    0 < (uniformTournamentMeasure V).real {D : Digraph V | D.IsTournament ∧ D.IsParadoxical k} :=
  uniformTournamentMeasure_real_isParadoxical_pos_of_bad_lt_one
    ((uniformTournamentMeasure_real_not_isParadoxical_le_mul_exp k).trans_lt hlt)

private lemma exists_of_measureReal_pos {V : Type*} {P : Set (Digraph V)}
    (hpos : 0 < (uniformTournamentMeasure V).real P) : ∃ D, D ∈ P := by
  by_contra hno
  rw [Set.eq_empty_of_forall_notMem fun D hD ↦ hno ⟨D, hD⟩, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Erdős's paradoxical tournament existence criterion** (polynomial form): if
$\binom{|V|}{k} (1 - 2^{-k})^{|V| - k} < 1$, there exists a $k$-paradoxical tournament on $V$. -/
theorem exists_isTournament_and_isParadoxical_of_lt_one {V : Type*} [Fintype V] {k : ℕ}
    (hlt : ((Fintype.card V).choose k : ℝ) *
      (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (Fintype.card V - k) < 1) :
    ∃ D : Digraph V, D.IsTournament ∧ D.IsParadoxical k :=
  exists_of_measureReal_pos (uniformTournamentMeasure_real_isParadoxical_pos_of_lt_one hlt)

/-- **Erdős's paradoxical tournament existence criterion** (exponential form): if
$\binom{|V|}{k} \exp(-2^{-k} (|V| - k)) < 1$, there exists a $k$-paradoxical tournament on $V$. -/
theorem exists_isTournament_and_isParadoxical_of_exp_lt_one {V : Type*} [Fintype V] {k : ℕ}
    (hlt : ((Fintype.card V).choose k : ℝ) *
      Real.exp (-(2 : ℝ) ^ (-(k : ℤ)) * ((Fintype.card V - k : ℕ) : ℝ)) < 1) :
    ∃ D : Digraph V, D.IsTournament ∧ D.IsParadoxical k :=
  exists_of_measureReal_pos (uniformTournamentMeasure_real_isParadoxical_pos_of_exp_lt_one hlt)

/-- **Erdős's unconditional existence of $k$-paradoxical tournaments (1963)**: for every
$k \in \mathbb{N}$, there exist $n > k$ and a $k$-paradoxical tournament on `Fin n`. -/
theorem exists_fin_isTournament_and_isParadoxical (k : ℕ) :
    ∃ n : ℕ, k < n ∧ ∃ D : Digraph (Fin n), D.IsTournament ∧ D.IsParadoxical k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨1, Nat.zero_lt_one, ofLinearOrder inferInstance, isTournament_ofLinearOrder _,
      isParadoxical_zero_iff.mpr inferInstance⟩
  · let X : ℕ := (k + 1).factorial * 2 ^ (k * (k + 1))
    let m : ℕ := 2 ^ k * X; let n : ℕ := k + m
    have hX_gt_k : k < X := Nat.lt_of_succ_le ((mul_one (k + 1)).symm.trans_le
      (Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) (Nat.one_le_pow _ 2 (by decide))))
    have hm_gt_k : k < m := lt_of_lt_of_le hX_gt_k
      (Nat.le_mul_of_pos_left X (Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero)))
    refine ⟨n, by dsimp only [n]; omega,
      exists_isTournament_and_isParadoxical_of_exp_lt_one (V := Fin n) ?_⟩
    rw [Fintype.card_fin, show n - k = m from Nat.add_sub_cancel_left k m]
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : n.choose k * 1 ≤ n.choose k * k.factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_pos k)
      rw [mul_one, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
      exact_mod_cast h1.trans (Nat.descFactorial_le_pow n k)
    have hn_lt_2m : (n : ℝ) < 2 * (m : ℝ) := by
      exact_mod_cast (by dsimp only [n]; omega : n < 2 * m)
    have hpow_lt : (n : ℝ) ^ k < (2 * (m : ℝ)) ^ k :=
      pow_lt_pow_left₀ hn_lt_2m (Nat.cast_nonneg n) hk_pos.ne'
    have hx_eq : (2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ) = (X : ℝ) := by
      dsimp only [m]; rw [zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel_left₀ (pow_ne_zero k two_ne_zero)]
    have h2m_id : (2 * (m : ℝ)) ^ k = (X : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have h2m : 2 * (m : ℝ) = (2 : ℝ) ^ (k + 1) * (X : ℝ) := by
        dsimp only [m]; push_cast; ring
      have hX_cast : (X : ℝ) = ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k * (k + 1)) := by
        dsimp only [X]; push_cast; rfl
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [eq_div_iff hfac_pos.ne', h2m, mul_pow, ← pow_mul, mul_comm (k + 1) k,
        pow_succ' (X : ℝ) k,
        show (X : ℝ) * (X : ℝ) ^ k =
            (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k * (k + 1))) * (X : ℝ) ^ k by
          rw [← hX_cast]]
      ring
    have hlt_exp : (n.choose k : ℝ) < Real.exp (X : ℝ) := hchoose_le.trans_lt
      (hpow_lt.trans_le (h2m_id.trans_le
        (Real.pow_div_factorial_le_exp (X : ℝ) (Nat.cast_nonneg X) (k + 1))))
    rw [neg_mul, hx_eq, Real.exp_neg]
    exact (mul_lt_mul_of_pos_right hlt_exp (inv_pos.mpr (Real.exp_pos _))).trans_eq
      (mul_inv_cancel₀ (Real.exp_ne_zero _))
end SzeleAndParadoxical

/-! ### 4. Concrete `Fin 3` Witnesses -/
section FinThreeWitnesses
/-- The cyclic $3$-tournament `cycTournamentFinThree` on `Fin 3` is $1$-paradoxical. -/
theorem isParadoxical_one_cycTournamentFinThree : cycTournamentFinThree.IsParadoxical 1 := by decide

/-- `cycTournamentFinThree` has $3$ spanning directed Hamiltonian chains on `Fin 3`. -/
theorem hamiltonianChainCount_cycTournamentFinThree :
    cycTournamentFinThree.hamiltonianChainCount = 3 := by
  rw [hamiltonianChainCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

/-- The transitive tournament `ofLinearOrder inferInstance` on `Fin 3` is not $1$-paradoxical. -/
theorem not_isParadoxical_one_ofLinearOrder_fin_three :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsParadoxical 1 := fun hpar ↦
  hpar.not_isTrans le_rfl (by decide) (isTournament_ofLinearOrder _) (isTrans_ofLinearOrder _)

/-- `ofLinearOrder inferInstance` on `Fin 3` has `hamiltonianChainCount = 1`. -/
theorem hamiltonianChainCount_ofLinearOrder_fin_three :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).hamiltonianChainCount = 1 :=
  (isTournament_ofLinearOrder _).hamiltonianChainCount_eq_one_of_isTrans (isTrans_ofLinearOrder _)

/-- `[Nontrivial]` witness on `Fin 3`: for the transitive tournament `ofLinearOrder inferInstance`,
the canonical order bijection is a spanning directed Hamiltonian chain while swapping `0` and `2`
is not. -/
theorem exists_fin_three_isHamiltonianChain_and_not :
    ∃ (D : Digraph (Fin 3)) (f g : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
      D.IsTournament ∧ D.IsHamiltonianChain f ∧ ¬ D.IsHamiltonianChain g := by
  refine ⟨ofLinearOrder inferInstance, finCongr (Fintype.card_fin 3),
    (finCongr (Fintype.card_fin 3)).trans (Equiv.swap 0 2),
    isTournament_ofLinearOrder _, ?_, ?_⟩
  · intro i _
    exact Nat.lt_succ_self i.1
  · intro h
    have h0 : (Equiv.swap (0 : Fin 3) 2) 0 < (Equiv.swap (0 : Fin 3) 2) 1 :=
      h ⟨0, by decide⟩ (by decide)
    exact absurd h0 (by decide)

/-- `[Nontrivial]` witness on `Fin 3`: `cycTournamentFinThree` is $1$-paradoxical with $3$
Hamiltonian chains, while `ofLinearOrder inferInstance` is non-paradoxical with $1$ chain. -/
theorem exists_fin_three_paradoxical_and_non_paradoxical_tournaments :
    ∃ D₁ D₂ : Digraph (Fin 3),
      D₁.IsTournament ∧ D₁.IsParadoxical 1 ∧ D₁.hamiltonianChainCount = 3 ∧
      D₂.IsTournament ∧ ¬ D₂.IsParadoxical 1 ∧ D₂.hamiltonianChainCount = 1 :=
  ⟨cycTournamentFinThree, ofLinearOrder inferInstance,
    isTournament_cycTournamentFinThree, isParadoxical_one_cycTournamentFinThree,
    hamiltonianChainCount_cycTournamentFinThree,
    isTournament_ofLinearOrder _, not_isParadoxical_one_ofLinearOrder_fin_three,
    hamiltonianChainCount_ofLinearOrder_fin_three⟩
end FinThreeWitnesses

end Digraph
