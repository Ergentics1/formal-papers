module

public import PaperLib.GroupTheory.GraphOfGroups.GeneralizedBaumslagSolitar
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

import PaperLib.GroupTheory.BassSerre.Axis
import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Abstract Commensurability of Baumslag–Solitar and Ascending Multi-Loop GBS Groups

This module proves that the non-solvable Baumslag–Solitar groups $\mathrm{BS}(2, 4)$ and
$\mathrm{BS}(4, 16)$ are not abstractly commensurable
(`BaumslagSolitar.not_isAbstractlyCommensurable_two_four_four_sixteen`), deduced from a general
incommensurability theorem separating the ascending multi-loop generalized Baumslag–Solitar (GBS)
groups $\Gamma_{k, r} = \langle q, t_0, \dots, t_{k - 1} \mid t_i q t_i^{-1} = q^r \rangle$ at
$r = 2$ and $r = 4$ (`BaumslagSolitar.not_isAbstractlyCommensurable_ascendingGBS_two_four`).

We reuse `Group.IsAbstractlyCommensurable` from
`PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth`, introduce the isomorphism invariants
`Group.IsCommensurableConj` and `Group.HasUniqueSquareRootElliptic`, identify the index-$n$ kernel
of $\mathrm{BS}(n, n r) \to \mathbb{Z}/n\mathbb{Z}$ with `AscendingGBS n r hr` ($n \ge 1, r \ne 0$)
via a permutation action on `Fin n × AscendingGBS n r hr`, analyze finite-index subgroups on the
Bass–Serre tree of `AscendingGBS k r hr` ($k, r \ge 2$), and prove the square-root dichotomy
between $r = 2$ and $r = 4$.

## Main declarations

- `Group.IsAbstractlyCommensurable.congr`, `Group.IsAbstractlyCommensurable.of_finiteIndex_left`:
  isomorphism congruence and left finite-index transfer for `Group.IsAbstractlyCommensurable`.
- `Group.IsCommensurableConj`, `Group.isCommensurableConj_def`, `Group.isCommensurableConj_iff`,
  `Group.isCommensurableConj_one`, `MulEquiv.isCommensurableConj_iff`,
  `Group.HasUniqueSquareRootElliptic`, `Group.hasUniqueSquareRootElliptic_def`,
  `Group.hasUniqueSquareRootElliptic_iff`, `MulEquiv.hasUniqueSquareRootElliptic_iff`:
  conjugate-commensurable elements and the unique square-root invariant.
- `ascendingGBSGraphOfGroups`, `ascendingGBSGraphOfGroups_isGBS`, `AscendingGBS`,
  `AscendingGBS.q`, `AscendingGBS.t`, `AscendingGBS.conj_t_q`, `AscendingGBS.conj_t_inv_q`,
  `AscendingGBS.lift`, `AscendingGBS.hom_ext`, `AscendingGBS.homEquiv`,
  `AscendingGBS.closure_q_t`, `AscendingGBS.isGeneralizedBaumslagSolitar`,
  `AscendingGBS.pathEquiv`, `AscendingGBS.bassSerreGTree`,
  `AscendingGBS.isElliptic_bassSerreGTree_iff`: ascending multi-loop GBS groups and Bass–Serre tree.
- `BaumslagSolitar.bsMulModHom`, `BaumslagSolitar.bsMulKer`, `BaumslagSolitar.bsMulKer_index`,
  `BaumslagSolitar.bsMulKer_finiteIndex`, `BaumslagSolitar.bsMulKerMulEquiv`,
  `BaumslagSolitar.bs24ModTwoHom`, `BaumslagSolitar.bs24KerTwo`,
  `BaumslagSolitar.bs24KerTwoMulEquiv`, `BaumslagSolitar.bs416ModFourHom`,
  `BaumslagSolitar.bs416KerFour`, `BaumslagSolitar.bs416KerFourMulEquiv`: finite-index subgroup
  identifications of $\mathrm{BS}(n, n r)$, $\mathrm{BS}(2, 4)$, and $\mathrm{BS}(4, 16)$.
- `AscendingGBS.isCommensurableConj_iff_isElliptic`,
  `AscendingGBS.not_hasUniqueSquareRootElliptic_two`,
  `AscendingGBS.hasUniqueSquareRootElliptic_four`: elliptic characterization and square-root
  dichotomy on finite-index subgroups.
- `BaumslagSolitar.isAbstractlyCommensurable_mul_ascendingGBS`,
  `BaumslagSolitar.isAbstractlyCommensurable_two_four_ascendingGBS`,
  `BaumslagSolitar.isAbstractlyCommensurable_four_sixteen_ascendingGBS`,
  `BaumslagSolitar.not_isAbstractlyCommensurable_ascendingGBS_two_four`,
  `BaumslagSolitar.not_isAbstractlyCommensurable_two_four_four_sixteen`: commensurability
  witnesses and the main incommensurability theorems.
-/

public section

universe u v w z

/-! ### Part 1: Commensurability transfer and algebraic ellipticity invariants -/

namespace Group

/-- Abstract commensurability respects group isomorphisms in both arguments. -/
theorem IsAbstractlyCommensurable.congr {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    {H₁ : Type w} [Group H₁] {H₂ : Type z} [Group H₂] (e₁ : G₁ ≃* G₂) (e₂ : H₁ ≃* H₂) :
    IsAbstractlyCommensurable G₁ H₁ ↔ IsAbstractlyCommensurable G₂ H₂ :=
  ⟨fun h ↦ (IsAbstractlyCommensurable.of_mulEquiv e₁.symm).trans
      (h.trans (IsAbstractlyCommensurable.of_mulEquiv e₂)),
    fun h ↦ (IsAbstractlyCommensurable.of_mulEquiv e₁).trans
      (h.trans (IsAbstractlyCommensurable.of_mulEquiv e₂.symm))⟩

/-- Every finite-index subgroup `H ≤ G` is abstractly commensurable with `G` on the left. -/
theorem IsAbstractlyCommensurable.of_finiteIndex_left {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsAbstractlyCommensurable H G :=
  (IsAbstractlyCommensurable.of_finiteIndex H).symm
/-- An element `x` of a group `H` is *conjugate-commensurable* when every conjugate `h * x * h⁻¹`
shares a common nonzero integer power with `x`. -/
def IsCommensurableConj (H : Type u) [Group H] (x : H) : Prop :=
  ∀ h : H, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ (h * x * h⁻¹) ^ a = x ^ b
/-- Definitional unfolding of `Group.IsCommensurableConj`. -/
theorem isCommensurableConj_def (H : Type u) [Group H] (x : H) :
    IsCommensurableConj H x = ∀ h : H, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ (h * x * h⁻¹) ^ a = x ^ b := (rfl)
/-- Characterization of `Group.IsCommensurableConj`. -/
@[grind =] theorem isCommensurableConj_iff {H : Type u} [Group H] {x : H} :
    IsCommensurableConj H x ↔ ∀ h : H, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ (h * x * h⁻¹) ^ a = x ^ b :=
  Iff.rfl
/-- The identity element of any group satisfies `Group.IsCommensurableConj`. -/
@[simp] theorem isCommensurableConj_one (H : Type u) [Group H] : IsCommensurableConj H (1 : H) :=
  fun _ ↦ ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
/-- A group `H` satisfies `Group.HasUniqueSquareRootElliptic` if it contains a nontrivial
`IsCommensurableConj` element `x` admitting a unique square root in `H`. -/
def HasUniqueSquareRootElliptic (H : Type u) [Group H] : Prop :=
  ∃ x : H, x ≠ 1 ∧ IsCommensurableConj H x ∧ ∃! y : H, y ^ 2 = x
/-- Definitional unfolding of `Group.HasUniqueSquareRootElliptic`. -/
theorem hasUniqueSquareRootElliptic_def (H : Type u) [Group H] :
    HasUniqueSquareRootElliptic H =
      ∃ x : H, x ≠ 1 ∧ IsCommensurableConj H x ∧ ∃! y : H, y ^ 2 = x := (rfl)
/-- Characterization of `Group.HasUniqueSquareRootElliptic`. -/
@[simp, grind =] theorem hasUniqueSquareRootElliptic_iff {H : Type u} [Group H] :
    HasUniqueSquareRootElliptic H ↔
      ∃ x : H, x ≠ 1 ∧ IsCommensurableConj H x ∧ ∃! y : H, y ^ 2 = x := Iff.rfl
end Group

namespace MulEquiv
/-- Group isomorphisms preserve `Group.IsCommensurableConj`. -/
theorem isCommensurableConj_iff {H₁ : Type u} [Group H₁] {H₂ : Type v} [Group H₂]
    (e : H₁ ≃* H₂) (x : H₁) :
    Group.IsCommensurableConj H₂ (e x) ↔ Group.IsCommensurableConj H₁ x := by
  refine ⟨fun hx h ↦ ?_, fun hx h ↦ ?_⟩
  · obtain ⟨a, b, ha, hb, heq⟩ := hx (e h)
    exact ⟨a, b, ha, hb, e.injective (by simpa only [map_zpow, map_mul, map_inv] using heq)⟩
  · obtain ⟨a, b, ha, hb, heq⟩ := hx (e.symm h)
    exact ⟨a, b, ha, hb, by
      simpa only [map_zpow, map_mul, map_inv, apply_symm_apply] using congrArg e heq⟩
/-- Group isomorphisms preserve `Group.HasUniqueSquareRootElliptic`. -/
theorem hasUniqueSquareRootElliptic_iff {H₁ : Type u} [Group H₁] {H₂ : Type v} [Group H₂]
    (e : H₁ ≃* H₂) :
    Group.HasUniqueSquareRootElliptic H₁ ↔ Group.HasUniqueSquareRootElliptic H₂ := by
  refine ⟨fun ⟨x, hx1, hxc, y, hy, hyu⟩ ↦ ?_, fun ⟨x, hx1, hxc, y, hy, hyu⟩ ↦ ?_⟩
  · refine ⟨e x, fun h ↦ hx1 (e.injective (h.trans (map_one e).symm)),
      (e.isCommensurableConj_iff x).mpr hxc, e y, by dsimp only; rw [← map_pow, hy], fun z hz ↦ ?_⟩
    rw [← hyu (e.symm z) (by dsimp only at hz ⊢; rw [← map_pow, hz, symm_apply_apply]),
      apply_symm_apply]
  · refine ⟨e.symm x, fun h ↦ hx1 (e.symm.injective (h.trans (map_one e.symm).symm)),
      (e.symm.isCommensurableConj_iff x).mpr hxc, e.symm y, by dsimp only; rw [← map_pow, hy],
      fun z hz ↦ ?_⟩
    rw [← hyu (e z) (by dsimp only at hz ⊢; rw [← map_pow, hz, apply_symm_apply]),
      symm_apply_apply]
end MulEquiv

/-! ### Part 2: Ascending multi-loop GBS groups `BaumslagSolitar.AscendingGBS k r hr` -/

namespace BaumslagSolitar

section AscendingGBSDef

/-- The ascending $k$-loop generalized Baumslag–Solitar graph of groups over the $k$-petal rose
`TauCeti.SerreGraph.rose (Fin k)` with vertex group and edge groups `Multiplicative ℤ`, where each
negative dart `(i, false)` has `ω = id` and `α = (· ^ r)` (equivalently `ω (i, true) = (· ^ r)`). -/
@[expose] def ascendingGBSGraphOfGroups (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    TauCeti.GraphOfGroups.{0, 0, 0, 0} (TauCeti.SerreGraph.rose (Fin k)) where
  vertexGroup _ := Multiplicative ℤ
  edgeGroup _ := Multiplicative ℤ
  ω
    | (_, false) => MonoidHom.id (Multiplicative ℤ)
    | (_, true) => zpowGroupHom r
  ω_injective
    | (_, false) => Function.injective_id
    | (_, true) => fun x y h ↦ by
        have hadd : r * Multiplicative.toAdd x = r * Multiplicative.toAdd y := by
          simpa only [zpowGroupHom_apply, toAdd_zpow, smul_eq_mul] using
            congrArg Multiplicative.toAdd h
        exact Multiplicative.toAdd.injective (mul_left_cancel₀ hr hadd)

/-- Evaluation of `ω` on a `(i, false)` dart of `ascendingGBSGraphOfGroups`. -/
@[simp] theorem ascendingGBSGraphOfGroups_ω_false (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    (ascendingGBSGraphOfGroups k r hr).ω (i, false) = MonoidHom.id (Multiplicative ℤ) := (rfl)
/-- Evaluation of `ω` on a `(i, true)` dart of `ascendingGBSGraphOfGroups`. -/
@[simp] theorem ascendingGBSGraphOfGroups_ω_true (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    (ascendingGBSGraphOfGroups k r hr).ω (i, true) =
      (zpowGroupHom r : Multiplicative ℤ →* Multiplicative ℤ) := (rfl)
/-- Evaluation of `α` on a `(i, false)` dart of `ascendingGBSGraphOfGroups`. -/
@[simp] theorem ascendingGBSGraphOfGroups_α_false (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    (ascendingGBSGraphOfGroups k r hr).α (i, false) =
      (zpowGroupHom r : Multiplicative ℤ →* Multiplicative ℤ) :=
  MonoidHom.ext fun c ↦ (ascendingGBSGraphOfGroups k r hr).α_rev_apply (i, true) c
/-- Evaluation of `α` on a `(i, true)` dart of `ascendingGBSGraphOfGroups`. -/
@[simp] theorem ascendingGBSGraphOfGroups_α_true (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    (ascendingGBSGraphOfGroups k r hr).α (i, true) = MonoidHom.id (Multiplicative ℤ) :=
  MonoidHom.ext fun c ↦ (ascendingGBSGraphOfGroups k r hr).α_rev_apply (i, false) c
/-- Every `ascendingGBSGraphOfGroups k r hr` is a generalized Baumslag–Solitar graph of groups. -/
theorem ascendingGBSGraphOfGroups_isGBS (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    (ascendingGBSGraphOfGroups k r hr).IsGBS :=
  (TauCeti.GraphOfGroups.isGBS_iff _).mpr ⟨inferInstance, inferInstanceAs (Finite (Fin k × Bool)),
    fun _ ↦ ⟨MulEquiv.refl _⟩, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
/-- The ascending $k$-loop generalized Baumslag–Solitar group
$\Gamma_{k, r} = \langle q, t_0, \dots, t_{k - 1} \mid t_i q t_i^{-1} = q^r \rangle$. -/
abbrev AscendingGBS (k : ℕ) (r : ℤ) (hr : r ≠ 0) : Type :=
  (ascendingGBSGraphOfGroups k r hr).π₁Tree (TauCeti.SerreGraph.roseTree (Fin k)).darts
end AscendingGBSDef

namespace AscendingGBS
/-- Canonical vertex generator $q$ of `AscendingGBS k r hr`. -/
@[expose] def q (k : ℕ) (r : ℤ) (hr : r ≠ 0) : AscendingGBS k r hr :=
  TauCeti.GraphOfGroups.π₁Tree.of (TauCeti.SerreGraph.roseTree (Fin k)).darts
    (default : (TauCeti.SerreGraph.rose (Fin k)).V) (Multiplicative.ofAdd (1 : ℤ))
/-- Definitional unfolding of `AscendingGBS.q`. -/
theorem q_def (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    q k r hr = TauCeti.GraphOfGroups.π₁Tree.of (TauCeti.SerreGraph.roseTree (Fin k)).darts
      (default : (TauCeti.SerreGraph.rose (Fin k)).V) (Multiplicative.ofAdd (1 : ℤ)) := (rfl)
/-- Canonical $i$-th stable-letter generator $t_i$ of `AscendingGBS k r hr`. -/
@[expose] def t (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) : AscendingGBS k r hr :=
  TauCeti.GraphOfGroups.π₁Tree.edge (TauCeti.SerreGraph.roseTree (Fin k)).darts (i, false)
/-- Definitional unfolding of `AscendingGBS.t`. -/
theorem t_def (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    t k r hr i = TauCeti.GraphOfGroups.π₁Tree.edge (TauCeti.SerreGraph.roseTree (Fin k)).darts
      (i, false) := (rfl)
/-- Defining ascending conjugation relation $t_i q t_i^{-1} = q^r$ in `AscendingGBS k r hr`. -/
theorem conj_t_q (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    t k r hr i * q k r hr * (t k r hr i)⁻¹ = (q k r hr) ^ r := by
  let e : (TauCeti.SerreGraph.rose (Fin k)).E := (i, false)
  have h := TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv
    (𝔸 := ascendingGBSGraphOfGroups k r hr)
    (T := (TauCeti.SerreGraph.roseTree (Fin k)).darts) e (Multiplicative.ofAdd (1 : ℤ))
  have hα : (ascendingGBSGraphOfGroups k r hr).α e (Multiplicative.ofAdd (1 : ℤ)) =
      (Multiplicative.ofAdd (1 : ℤ)) ^ r :=
    congrFun (congrArg DFunLike.coe (ascendingGBSGraphOfGroups_α_false k r hr i))
      (Multiplicative.ofAdd (1 : ℤ))
  refine h.trans ?_; rw [hα]
  exact map_zpow (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := ascendingGBSGraphOfGroups k r hr)
    (TauCeti.SerreGraph.roseTree (Fin k)).darts _) (Multiplicative.ofAdd (1 : ℤ)) r
/-- Inverse conjugation relation $t_i^{-1} q^r t_i = q$ in `AscendingGBS k r hr`. -/
theorem conj_t_inv_q (k : ℕ) (r : ℤ) (hr : r ≠ 0) (i : Fin k) :
    (t k r hr i)⁻¹ * (q k r hr) ^ r * t k r hr i = q k r hr := by
  rw [← conj_t_q k r hr i]; group

section Universal

variable {G : Type*} [Group G] {k : ℕ} {r : ℤ} {hr : r ≠ 0}

/-- Universal homomorphism out of `AscendingGBS k r hr` sending `q ↦ g` and `t i ↦ h i`
whenever `h i * g * (h i)⁻¹ = g ^ r` for all `i : Fin k`. -/
def lift (g : G) (h : Fin k → G) (hrel : ∀ i : Fin k, h i * g * (h i)⁻¹ = g ^ r) :
    AscendingGBS k r hr →* G :=
  TauCeti.GraphOfGroups.π₁Tree.lift (fun _ ↦ zpowersHom G g) (fun e ↦ cond e.2 (h e.1)⁻¹ (h e.1))
    (fun _ he ↦ by simp at he) (by rintro ⟨i, _ | _⟩ <;> simp) (by
      rintro ⟨i, _ | _⟩ (c : Multiplicative ℤ)
      · have hα : (ascendingGBSGraphOfGroups k r hr).α (i, false) c = c ^ r :=
          congrFun (congrArg DFunLike.coe (ascendingGBSGraphOfGroups_α_false k r hr i)) c
        refine Eq.trans ?_ (congrArg (zpowersHom G g) hα.symm)
        change h i * g ^ Multiplicative.toAdd c * (h i)⁻¹ = g ^ (r * Multiplicative.toAdd c)
        rw [zpow_mul, ← conj_zpow, hrel i]
      · have hα : (ascendingGBSGraphOfGroups k r hr).α (i, true) c = c :=
          congrFun (congrArg DFunLike.coe (ascendingGBSGraphOfGroups_α_true k r hr i)) c
        refine Eq.trans ?_ (congrArg (zpowersHom G g) hα.symm)
        change (h i)⁻¹ * g ^ (r * Multiplicative.toAdd c) * ((h i)⁻¹)⁻¹ =
          g ^ Multiplicative.toAdd c
        have hinv : (h i)⁻¹ * g ^ r * h i = g := by rw [← hrel i]; group
        rw [inv_inv, zpow_mul]
        have hcz : ((h i)⁻¹ * g ^ r * ((h i)⁻¹)⁻¹) ^ Multiplicative.toAdd c =
            (h i)⁻¹ * (g ^ r) ^ Multiplicative.toAdd c * ((h i)⁻¹)⁻¹ := conj_zpow
        rw [inv_inv] at hcz
        rw [← hcz, hinv])

/-- Evaluation of `AscendingGBS.lift` on the base generator `q`. -/
@[simp, grind =] theorem lift_q (g : G) (h : Fin k → G)
    (hrel : ∀ i : Fin k, h i * g * (h i)⁻¹ = g ^ r) :
    lift (hr := hr) g h hrel (q k r hr) = g :=
  (TauCeti.GraphOfGroups.π₁Tree.lift_of _ _ _ _ _ _ _).trans (zpow_one g)

/-- Evaluation of `AscendingGBS.lift` on a loop generator `t i`. -/
@[simp, grind =] theorem lift_t (g : G) (h : Fin k → G)
    (hrel : ∀ i : Fin k, h i * g * (h i)⁻¹ = g ^ r) (i : Fin k) :
    lift (hr := hr) g h hrel (t k r hr i) = h i :=
  TauCeti.GraphOfGroups.π₁Tree.lift_edge (𝔸 := ascendingGBSGraphOfGroups k r hr)
    (T := (TauCeti.SerreGraph.roseTree (Fin k)).darts) _ _ _ _ _
    ((i, false) : (TauCeti.SerreGraph.rose (Fin k)).E)

/-- Two homomorphisms out of `AscendingGBS k r hr` agree if they agree on `q` and every `t i`. -/
@[ext] theorem hom_ext {φ ψ : AscendingGBS k r hr →* G}
    (hq : φ (q k r hr) = ψ (q k r hr)) (ht : ∀ i : Fin k, φ (t k r hr i) = ψ (t k r hr i)) :
    φ = ψ := by
  refine TauCeti.GraphOfGroups.π₁Tree.hom_ext (fun v ↦ ?_) (fun e ↦ ?_)
  · obtain rfl : v = (default : (TauCeti.SerreGraph.rose (Fin k)).V) := Subsingleton.elim _ _
    refine MonoidHom.ext fun c ↦ ?_
    let c' : Multiplicative ℤ := c
    have hc : c' = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd c' :=
      Multiplicative.toAdd.injective (by simp)
    have hof : TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := ascendingGBSGraphOfGroups k r hr)
        (TauCeti.SerreGraph.roseTree (Fin k)).darts default c =
        (q k r hr) ^ Multiplicative.toAdd c' := (congrArg _ hc).trans (map_zpow _ _ _)
    simp only [MonoidHom.comp_apply, hof, map_zpow, hq]
  · rcases e with ⟨i, _ | _⟩
    · exact ht i
    · have hrev : TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := ascendingGBSGraphOfGroups k r hr)
          (TauCeti.SerreGraph.roseTree (Fin k)).darts
          ((i, true) : (TauCeti.SerreGraph.rose (Fin k)).E) = (t k r hr i)⁻¹ :=
        TauCeti.GraphOfGroups.π₁Tree.edge_rev (𝔸 := ascendingGBSGraphOfGroups k r hr)
          (T := (TauCeti.SerreGraph.roseTree (Fin k)).darts)
          ((i, false) : (TauCeti.SerreGraph.rose (Fin k)).E)
      rw [hrev, map_inv, map_inv, ht i]

/-- Uniqueness of `AscendingGBS.lift`. -/
theorem lift_unique {g : G} {h : Fin k → G} (hrel : ∀ i : Fin k, h i * g * (h i)⁻¹ = g ^ r)
    (φ : AscendingGBS k r hr →* G) (hq : φ (q k r hr) = g)
    (ht : ∀ i : Fin k, φ (t k r hr i) = h i) : φ = lift (hr := hr) g h hrel :=
  hom_ext (hq.trans (lift_q g h hrel).symm) fun i ↦ (ht i).trans (lift_t g h hrel i).symm

end Universal

/-- Universal bijection identifying `AscendingGBS k r hr →* G` with pairs `(g, h)` satisfying
`h i * g * (h i)⁻¹ = g ^ r`. -/
def homEquiv (k : ℕ) (r : ℤ) (hr : r ≠ 0) (G : Type*) [Group G] :
    (AscendingGBS k r hr →* G) ≃
      {p : G × (Fin k → G) // ∀ i : Fin k, p.2 i * p.1 * (p.2 i)⁻¹ = p.1 ^ r} where
  toFun φ := ⟨(φ (q k r hr), fun i ↦ φ (t k r hr i)), fun i ↦ by
    simpa only [map_mul, map_inv, map_zpow] using congrArg φ (conj_t_q k r hr i)⟩
  invFun p := lift p.1.1 p.1.2 p.2
  left_inv φ := hom_ext (by simp) fun i ↦ by simp
  right_inv p := Subtype.ext (Prod.ext (lift_q p.1.1 p.1.2 p.2)
    (funext fun i ↦ lift_t p.1.1 p.1.2 p.2 i))

/-- Forward evaluation of `AscendingGBS.homEquiv`. -/
@[simp, grind =] theorem homEquiv_apply (k : ℕ) (r : ℤ) (hr : r ≠ 0) {G : Type*} [Group G]
    (φ : AscendingGBS k r hr →* G) :
    (homEquiv k r hr G φ : G × (Fin k → G)) = (φ (q k r hr), fun i ↦ φ (t k r hr i)) := (rfl)

/-- Evaluation of `(AscendingGBS.homEquiv k r hr G).symm p` on `q`. -/
@[simp, grind =] theorem homEquiv_symm_apply_q (k : ℕ) (r : ℤ) (hr : r ≠ 0) {G : Type*} [Group G]
    (p : {p : G × (Fin k → G) // ∀ i : Fin k, p.2 i * p.1 * (p.2 i)⁻¹ = p.1 ^ r}) :
    (homEquiv k r hr G).symm p (q k r hr) = p.1.1 := lift_q p.1.1 p.1.2 p.2

/-- Evaluation of `(AscendingGBS.homEquiv k r hr G).symm p` on `t i`. -/
@[simp, grind =] theorem homEquiv_symm_apply_t (k : ℕ) (r : ℤ) (hr : r ≠ 0) {G : Type*} [Group G]
    (p : {p : G × (Fin k → G) // ∀ i : Fin k, p.2 i * p.1 * (p.2 i)⁻¹ = p.1 ^ r}) (i : Fin k) :
    (homEquiv k r hr G).symm p (t k r hr i) = p.1.2 i := lift_t p.1.1 p.1.2 p.2 i

/-- The generators `q` and `t i` (`i : Fin k`) generate `AscendingGBS k r hr`. -/
@[simp] theorem closure_q_t (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    Subgroup.closure (insert (q k r hr) (Set.range (t k r hr))) = ⊤ := by
  set S := Subgroup.closure (insert (q k r hr) (Set.range (t k r hr)))
  let φ : AscendingGBS k r hr →* S :=
    lift ⟨q k r hr, Subgroup.subset_closure (Set.mem_insert _ _)⟩
      (fun i ↦ ⟨t k r hr i, Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩)
      fun i ↦ Subtype.ext (conj_t_q k r hr i)
  have hcomp : S.subtype.comp φ = MonoidHom.id (AscendingGBS k r hr) :=
    hom_ext (by simp [φ]) fun i ↦ by simp [φ]
  exact eq_top_iff.mpr fun x _ ↦ by
    have hx : (φ x : AscendingGBS k r hr) = x := DFunLike.congr_fun hcomp x
    exact hx ▸ (φ x).2

/-- Every `AscendingGBS k r hr` is a generalized Baumslag–Solitar group. -/
theorem isGeneralizedBaumslagSolitar (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    Group.IsGeneralizedBaumslagSolitar (AscendingGBS k r hr) :=
  (Group.isGeneralizedBaumslagSolitar_iff _).mpr
    ⟨TauCeti.SerreGraph.rose (Fin k), TauCeti.SerreGraph.rose_connected (Fin k),
      ascendingGBSGraphOfGroups k r hr, TauCeti.SerreGraph.roseTree (Fin k),
      ascendingGBSGraphOfGroups_isGBS k r hr, ⟨MulEquiv.refl _⟩⟩

/-- Canonical isomorphism between the path fundamental group of `ascendingGBSGraphOfGroups k r hr`
and `AscendingGBS k r hr`. -/
noncomputable def pathEquiv (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    TauCeti.GraphOfGroups.π₁ (ascendingGBSGraphOfGroups k r hr)
      (default : (TauCeti.SerreGraph.rose (Fin k)).V) ≃* AscendingGBS k r hr :=
  (TauCeti.SerreGraph.roseTree (Fin k)).π₁Equivπ₁Tree default (ascendingGBSGraphOfGroups k r hr)

/-- The Bass–Serre `G`-tree of `AscendingGBS k r hr`, obtained by transporting the Bass–Serre
universal covering tree along `AscendingGBS.pathEquiv`. -/
noncomputable def bassSerreGTree (k : ℕ) (r : ℤ) (hr : r ≠ 0) :
    TauCeti.GTree (AscendingGBS k r hr) where
  toSerreGraph := (ascendingGBSGraphOfGroups k r hr).bassSerrePathGraph default
  isTree := (ascendingGBSGraphOfGroups k r hr).bassSerreGraph_isTree default
  action := ((ascendingGBSGraphOfGroups k r hr).bassSerreToAut default).comp
    (pathEquiv k r hr).symm.toMonoidHom
  action_smul_ne_rev g d := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      TauCeti.GraphOfGroups.bassSerreToAut_equivE_apply]
    exact (ascendingGBSGraphOfGroups k r hr).bassSerre_no_inversion default
      ((pathEquiv k r hr).symm g) d

/-- Ellipticity in `AscendingGBS.bassSerreGTree` coincides with ellipticity in the path-model
Bass–Serre tree via `(AscendingGBS.pathEquiv k r hr).symm`. -/
theorem isElliptic_bassSerreGTree_iff (k : ℕ) (r : ℤ) (hr : r ≠ 0) (g : AscendingGBS k r hr) :
    (bassSerreGTree k r hr).IsElliptic g ↔
      ((ascendingGBSGraphOfGroups k r hr).bassSerreGTree default).IsElliptic
        ((pathEquiv k r hr).symm g) := by
  rw [TauCeti.GTree.isElliptic_iff, TauCeti.GTree.isElliptic_iff]
  refine exists_congr fun v ↦ ?_
  have h1 : @HSMul.hSMul _ (bassSerreGTree k r hr).V _ _ g v =
      @HSMul.hSMul _ ((ascendingGBSGraphOfGroups k r hr).bassSerrePathGraph default).V _ _
        ((pathEquiv k r hr).symm g) v := by
    rw [TauCeti.GTree.smul_vertex_def (bassSerreGTree k r hr) g v]
    exact (ascendingGBSGraphOfGroups k r hr).bassSerreToAut_smul_vertex default _ v
  have h2 : @HSMul.hSMul _ ((ascendingGBSGraphOfGroups k r hr).bassSerreGTree default).V _ _
      ((pathEquiv k r hr).symm g) v =
      @HSMul.hSMul _ ((ascendingGBSGraphOfGroups k r hr).bassSerrePathGraph default).V _ _
        ((pathEquiv k r hr).symm g) v := by
    rw [TauCeti.GTree.smul_vertex_def ((ascendingGBSGraphOfGroups k r hr).bassSerreGTree default)
      ((pathEquiv k r hr).symm g) v]
    exact (ascendingGBSGraphOfGroups k r hr).bassSerreToAut_smul_vertex default _ v
  rw [h1, h2]
  exact Iff.rfl

end AscendingGBS

/-! ### Part 3: Explicit finite-index subgroup identifications for `BS(n, n r)` -/

section MulModKernel

/-- Modulo-$n$ quotient homomorphism `BaumslagSolitar m₁ m₂ →* Multiplicative (ZMod n)` sending
`a ↦ ofAdd 1` and `t ↦ 1`, defined whenever `(n : ℤ) ∣ m₁` and `(n : ℤ) ∣ m₂`. -/
def bsMulModHom (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    BaumslagSolitar m₁ m₂ →* Multiplicative (ZMod n) :=
  lift (Multiplicative.ofAdd (1 : ZMod n)) 1 (Multiplicative.toAdd.injective (by
    simp only [one_mul, inv_one, mul_one, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m₁ n).mpr h₁,
      (ZMod.intCast_zmod_eq_zero_iff_dvd m₂ n).mpr h₂]))
/-- Definitional unfolding of `BaumslagSolitar.bsMulModHom`. -/
theorem bsMulModHom_def (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    bsMulModHom n h₁ h₂ = lift (Multiplicative.ofAdd (1 : ZMod n)) 1
      (Multiplicative.toAdd.injective (by
        simp only [one_mul, inv_one, mul_one, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m₁ n).mpr h₁,
          (ZMod.intCast_zmod_eq_zero_iff_dvd m₂ n).mpr h₂])) := (rfl)
/-- Evaluation of `BaumslagSolitar.bsMulModHom` on `a m₁ m₂`. -/
@[simp, grind =] theorem bsMulModHom_a (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁)
    (h₂ : (n : ℤ) ∣ m₂) : bsMulModHom n h₁ h₂ (a m₁ m₂) = Multiplicative.ofAdd (1 : ZMod n) :=
  lift_a _ _ _
/-- Evaluation of `BaumslagSolitar.bsMulModHom` on `t m₁ m₂`. -/
@[simp, grind =] theorem bsMulModHom_t (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁)
    (h₂ : (n : ℤ) ∣ m₂) : bsMulModHom n h₁ h₂ (t m₁ m₂) = 1 := lift_t _ _ _
/-- `BaumslagSolitar.bsMulModHom` is surjective onto `Multiplicative (ZMod n)`. -/
theorem bsMulModHom_surjective (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    Function.Surjective (bsMulModHom n h₁ h₂) := fun y ↦
  ⟨(a m₁ m₂) ^ (ZMod.cast (Multiplicative.toAdd y) : ℤ), Multiplicative.toAdd.injective (by
    simp only [map_zpow, bsMulModHom_a, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one,
      ZMod.intCast_zmod_cast])⟩
/-- The kernel of `BaumslagSolitar.bsMulModHom n h₁ h₂` in `BaumslagSolitar m₁ m₂`. -/
def bsMulKer (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    Subgroup (BaumslagSolitar m₁ m₂) := (bsMulModHom n h₁ h₂).ker
/-- Definitional unfolding of `BaumslagSolitar.bsMulKer`. -/
theorem bsMulKer_def (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    bsMulKer n h₁ h₂ = (bsMulModHom n h₁ h₂).ker := (rfl)
/-- Membership characterization of `BaumslagSolitar.bsMulKer`. -/
@[simp, grind =] theorem mem_bsMulKer_iff (n : ℕ) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁)
    (h₂ : (n : ℤ) ∣ m₂) {g : BaumslagSolitar m₁ m₂} :
    g ∈ bsMulKer n h₁ h₂ ↔ bsMulModHom n h₁ h₂ g = 1 := Iff.rfl
/-- For `0 < n`, `BaumslagSolitar.bsMulKer n h₁ h₂` has index `n`. -/
theorem bsMulKer_index {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁) (h₂ : (n : ℤ) ∣ m₂) :
    (bsMulKer n h₁ h₂).index = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [Subgroup.index, bsMulKer_def,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (bsMulModHom n h₁ h₂)
      (bsMulModHom_surjective n h₁ h₂)).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
/-- For `0 < n`, `BaumslagSolitar.bsMulKer n h₁ h₂` has finite index. -/
theorem bsMulKer_finiteIndex {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℤ} (h₁ : (n : ℤ) ∣ m₁)
    (h₂ : (n : ℤ) ∣ m₂) : (bsMulKer n h₁ h₂).FiniteIndex :=
  ⟨by rw [bsMulKer_index hn h₁ h₂]; exact Nat.ne_of_gt hn⟩

private def shiftPermA {n : ℕ} (hn : 0 < n) {r : ℤ} {hr : r ≠ 0} :
    Equiv.Perm (Fin n × AscendingGBS n r hr) where
  toFun p := if h : p.1.val + 1 < n then (⟨p.1.val + 1, h⟩, p.2)
    else (⟨0, hn⟩, AscendingGBS.q n r hr * p.2)
  invFun p := if h : 0 < p.1.val then (⟨p.1.val - 1, by omega⟩, p.2)
    else (⟨n - 1, by omega⟩, (AscendingGBS.q n r hr)⁻¹ * p.2)
  left_inv := fun ⟨⟨i, hi⟩, g⟩ ↦ by
    dsimp only; by_cases h : i + 1 < n
    · rw [dite_eq_left h, dite_eq_left (Nat.succ_pos i)]
      exact Prod.ext (Fin.ext (Nat.add_sub_cancel i 1)) rfl
    · rw [dite_eq_right h, dite_eq_right (Nat.lt_irrefl 0)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (inv_mul_cancel_left _ _)
  right_inv := fun ⟨⟨i, hi⟩, g⟩ ↦ by
    dsimp only; by_cases h : 0 < i
    · rw [dite_eq_left h, dite_eq_left (by dsimp; omega : (⟨i - 1, by omega⟩ : Fin n).val + 1 < n)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · rw [dite_eq_right h,
        dite_eq_right (by dsimp; omega : ¬ (⟨n - 1, by omega⟩ : Fin n).val + 1 < n)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (mul_inv_cancel_left _ _)
private def shiftPermT {n : ℕ} {r : ℤ} {hr : r ≠ 0} :
    Equiv.Perm (Fin n × AscendingGBS n r hr) where
  toFun p := (p.1, AscendingGBS.t n r hr p.1 * p.2)
  invFun p := (p.1, (AscendingGBS.t n r hr p.1)⁻¹ * p.2)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_inv_cancel_left _ _)
private theorem shiftPermA_pow_add {n : ℕ} (hn : 0 < n) {r : ℤ} {hr : r ≠ 0} :
    ∀ (m : ℕ) (i : Fin n) (h : i.val + m < n) (g : AscendingGBS n r hr),
      (shiftPermA (hr := hr) hn ^ m) (i, g) = (⟨i.val + m, h⟩, g)
  | 0, _, _, _ => by simp
  | m + 1, i, h, g => by
    rw [pow_succ, Equiv.Perm.mul_apply]; have h₁ : i.val + 1 < n := by omega
    rw [show shiftPermA (hr := hr) hn (i, g) = (⟨i.val + 1, h₁⟩, g) by simp [shiftPermA, h₁],
      shiftPermA_pow_add hn m ⟨i.val + 1, h₁⟩ (by dsimp; omega) g]
    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
private theorem shiftPermA_pow_n {n : ℕ} (hn : 0 < n) {r : ℤ} {hr : r ≠ 0}
    (p : Fin n × AscendingGBS n r hr) :
    (shiftPermA (hr := hr) hn ^ n) p = (p.1, AscendingGBS.q n r hr * p.2) := by
  rcases p with ⟨i, g⟩
  have hpow : shiftPermA (hr := hr) hn ^ n = shiftPermA (hr := hr) hn ^ i.val *
      shiftPermA (hr := hr) hn * shiftPermA (hr := hr) hn ^ (n - 1 - i.val) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have h1 : (shiftPermA (hr := hr) hn ^ (n - 1 - i.val)) (i, g) = (⟨n - 1, by omega⟩, g) :=
    (shiftPermA_pow_add (hr := hr) hn (n - 1 - i.val) i (by omega) g).trans
      (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  have h2 : shiftPermA (hr := hr) hn (⟨n - 1, by omega⟩, g) =
      (⟨0, hn⟩, AscendingGBS.q n r hr * g) := by
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp [shiftPermA, hnot]
  rw [h1, h2]
  exact (shiftPermA_pow_add (hr := hr) hn i.val ⟨0, hn⟩ (by dsimp; omega) _).trans
    (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
private theorem shiftPermA_zpow_mul {n : ℕ} (hn : 0 < n) {r : ℤ} {hr : r ≠ 0} (k : ℤ) :
    ∀ p : Fin n × AscendingGBS n r hr,
      (shiftPermA (hr := hr) hn ^ ((n : ℤ) * k)) p = (p.1, (AscendingGBS.q n r hr) ^ k * p.2) := by
  have hstep_inv : ∀ p : Fin n × AscendingGBS n r hr,
      ((shiftPermA (hr := hr) hn ^ n)⁻¹) p = (p.1, (AscendingGBS.q n r hr)⁻¹ * p.2) := fun p ↦
    (shiftPermA (hr := hr) hn ^ n).injective (by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, shiftPermA_pow_n,
        mul_inv_cancel_left])
  suffices ∀ p : Fin n × AscendingGBS n r hr,
      ((shiftPermA (hr := hr) hn ^ n) ^ k) p = (p.1, (AscendingGBS.q n r hr) ^ k * p.2) by
    simpa only [zpow_mul, zpow_natCast] using this
  induction k using Int.induction_on with
  | zero => intro p; simp
  | succ m ih => intro p; rw [zpow_add_one, Equiv.Perm.mul_apply, shiftPermA_pow_n, ih,
      ← mul_assoc, ← zpow_add_one]
  | pred m ih => intro p; rw [zpow_sub_one, Equiv.Perm.mul_apply, hstep_inv, ih,
      ← mul_assoc, ← zpow_sub_one]
private def bsMulKerFromAscendingGBS (n : ℕ) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    AscendingGBS n r hr →*
      bsMulKer n (m₁ := m₁) (m₂ := m₂) (by rw [hm₁]) (by rw [hm₂]; exact dvd_mul_right _ _) :=
  AscendingGBS.lift
    ⟨(a m₁ m₂) ^ (n : ℤ), by
      rw [mem_bsMulKer_iff, map_zpow, bsMulModHom_a]
      exact Multiplicative.toAdd.injective (by
        simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, toAdd_one,
          ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_rfl])⟩
    (fun i ↦ ⟨(a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ), by
      rw [mem_bsMulKer_iff, map_mul, map_mul, map_zpow, map_zpow, bsMulModHom_a, bsMulModHom_t,
        mul_one, zpow_neg, inv_mul_cancel]⟩)
    (fun i ↦ Subtype.ext <| by
      change (a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ) * (a m₁ m₂) ^ (n : ℤ) *
          ((a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ))⁻¹ =
        ((a m₁ m₂) ^ (n : ℤ)) ^ r
      have hrel : t m₁ m₂ * (a m₁ m₂) ^ (n : ℤ) * (t m₁ m₂)⁻¹ = (a m₁ m₂) ^ ((n : ℤ) * r) := by
        rw [← hm₂, ← hm₁]; exact conj_t_a_zpow m₁ m₂
      have hc1 : (a m₁ m₂) ^ (i.val : ℤ) * (a m₁ m₂) ^ (n : ℤ) * (a m₁ m₂) ^ (-(i.val : ℤ)) =
          (a m₁ m₂) ^ (n : ℤ) := by rw [← zpow_add, ← zpow_add]; congr 1; omega
      have hc2 : (a m₁ m₂) ^ (-(i.val : ℤ)) * (a m₁ m₂) ^ ((n : ℤ) * r) * (a m₁ m₂) ^ (i.val : ℤ) =
          (a m₁ m₂) ^ ((n : ℤ) * r) := by rw [← zpow_add, ← zpow_add]; congr 1; omega
      calc (a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ) * (a m₁ m₂) ^ (n : ℤ) *
            ((a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ))⁻¹
          = (a m₁ m₂) ^ (-(i.val : ℤ)) * (t m₁ m₂ *
              ((a m₁ m₂) ^ (i.val : ℤ) * (a m₁ m₂) ^ (n : ℤ) * (a m₁ m₂) ^ (-(i.val : ℤ))) *
              (t m₁ m₂)⁻¹) * (a m₁ m₂) ^ (i.val : ℤ) := by
            simp only [mul_inv_rev, zpow_neg, inv_inv, mul_assoc]
        _ = ((a m₁ m₂) ^ (n : ℤ)) ^ r := by rw [hc1, hrel, hc2, zpow_mul])

private theorem bsMulKerFromAscendingGBS_injective (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    Function.Injective (bsMulKerFromAscendingGBS n r hr hm₁ hm₂) := by
  let ρ : BaumslagSolitar m₁ m₂ →* Equiv.Perm (Fin n × AscendingGBS n r hr) :=
    lift (shiftPermA (hr := hr) hn) (shiftPermT (hr := hr)) (Equiv.ext fun ⟨i, g⟩ ↦ by
      rw [hm₁, hm₂, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h1 := shiftPermA_zpow_mul (hr := hr) hn 1 (shiftPermT⁻¹ (i, g))
      rw [mul_one, zpow_one] at h1; rw [h1, shiftPermA_zpow_mul (hr := hr) hn r (i, g)]
      change (i, AscendingGBS.t n r hr i * (AscendingGBS.q n r hr *
        ((AscendingGBS.t n r hr i)⁻¹ * g))) = _
      exact Prod.ext rfl (by rw [← mul_assoc, ← mul_assoc, AscendingGBS.conj_t_q]))
  let φ := bsMulKerFromAscendingGBS n r hr hm₁ hm₂
  let S : Subgroup (AscendingGBS n r hr) :=
    { carrier := {x | ∀ g : AscendingGBS n r hr,
        ρ (φ x : BaumslagSolitar m₁ m₂) (⟨0, hn⟩, g) = (⟨0, hn⟩, x * g)}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {x y} hx hy g ↦ by
        rw [map_mul, Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hy g, hx (y * g), mul_assoc]
      inv_mem' := fun {x} hx g ↦ by
        have h0 := hx (x⁻¹ * g); rw [mul_inv_cancel_left] at h0
        simpa only [← Equiv.Perm.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel,
          OneMemClass.coe_one, map_one, Equiv.Perm.one_apply] using
          (congrArg (ρ (φ x⁻¹ : BaumslagSolitar m₁ m₂)) h0).symm }
  have hS_top : S = ⊤ := eq_top_iff.mpr <| by
    rw [← AscendingGBS.closure_q_t n r hr, Subgroup.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩) g
    · have hφq : (φ (AscendingGBS.q n r hr) : BaumslagSolitar m₁ m₂) = (a m₁ m₂) ^ (n : ℤ) := by
        simp [φ, bsMulKerFromAscendingGBS]
      rw [hφq, map_zpow, show ρ (a m₁ m₂) = shiftPermA (hr := hr) hn from lift_a _ _ _]
      simpa only [mul_one, zpow_one] using shiftPermA_zpow_mul (hr := hr) hn 1 (⟨0, hn⟩, g)
    · have hφt : (φ (AscendingGBS.t n r hr i) : BaumslagSolitar m₁ m₂) =
          (a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ) := by
        simp [φ, bsMulKerFromAscendingGBS]
      rw [hφt, map_mul, map_mul, map_zpow, map_zpow,
        show ρ (a m₁ m₂) = shiftPermA (hr := hr) hn from lift_a _ _ _,
        show ρ (t m₁ m₂) = shiftPermT (hr := hr) from lift_t _ _ _,
        zpow_neg, zpow_natCast, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hwalk : ∀ x : AscendingGBS n r hr,
          (shiftPermA (hr := hr) hn ^ i.val) (⟨0, hn⟩, x) = (i, x) := fun x ↦
        (shiftPermA_pow_add (hr := hr) hn i.val ⟨0, hn⟩ (by dsimp; omega) x).trans
          (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      rw [hwalk g]; apply (shiftPermA (hr := hr) hn ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hwalk]; rfl
  intro x₁ x₂ h
  have h1 : ρ (φ x₁ : BaumslagSolitar m₁ m₂) (⟨0, hn⟩, 1) = (⟨0, hn⟩, x₁) := by
    simpa only [mul_one] using (show x₁ ∈ S from hS_top ▸ Subgroup.mem_top x₁) 1
  have h2 : ρ (φ x₂ : BaumslagSolitar m₁ m₂) (⟨0, hn⟩, 1) = (⟨0, hn⟩, x₂) := by
    simpa only [mul_one] using (show x₂ ∈ S from hS_top ▸ Subgroup.mem_top x₂) 1
  exact congrArg Prod.snd (show ((⟨0, hn⟩, x₁) : Fin n × AscendingGBS n r hr) = (⟨0, hn⟩, x₂) by
    rw [← h1, ← h2, h])

private theorem bsMulKerFromAscendingGBS_surjective (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    Function.Surjective (bsMulKerFromAscendingGBS n r hr hm₁ hm₂) := by
  let φ := bsMulKerFromAscendingGBS n r hr hm₁ hm₂
  let R : Subgroup (BaumslagSolitar m₁ m₂) := ((bsMulKer n _ _).subtype.comp φ).range
  have hqR : (a m₁ m₂) ^ (n : ℤ) ∈ R :=
    ⟨AscendingGBS.q n r hr, by simp [φ, bsMulKerFromAscendingGBS]⟩
  have htR : ∀ i : Fin n,
      (a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ) ∈ R := fun i ↦
    ⟨AscendingGBS.t n r hr i, by simp [φ, bsMulKerFromAscendingGBS]⟩
  let U : Set (BaumslagSolitar m₁ m₂) := {x | ∃ i : Fin n, (a m₁ m₂) ^ (-(i.val : ℤ)) * x ∈ R}
  have h1U : (1 : BaumslagSolitar m₁ m₂) ∈ U := ⟨⟨0, hn⟩, by simp⟩
  have haU : ∀ x ∈ U, a m₁ m₂ * x ∈ U := by
    rintro x ⟨i, hi⟩
    if hlt : i.val + 1 < n then
      refine ⟨⟨i.val + 1, hlt⟩, ?_⟩
      rwa [show (a m₁ m₂) ^ (-((i.val + 1 : ℕ) : ℤ)) * (a m₁ m₂ * x) =
        (a m₁ m₂) ^ (-(i.val : ℤ)) * x by rw [← mul_assoc, ← zpow_add_one]; congr 2; omega]
    else
      refine ⟨⟨0, hn⟩, ?_⟩
      have heq : (a m₁ m₂) ^ (-(0 : ℤ)) * (a m₁ m₂ * x) =
          (a m₁ m₂) ^ (n : ℤ) * ((a m₁ m₂) ^ (-(i.val : ℤ)) * x) := by
        rw [neg_zero, zpow_zero, one_mul, ← mul_assoc, ← zpow_add,
          show (n : ℤ) + -(i.val : ℤ) = 1 by omega, zpow_one]
      simpa only [Fin.val_mk, Nat.cast_zero, heq] using R.mul_mem hqR hi
  have haInvU : ∀ x ∈ U, (a m₁ m₂)⁻¹ * x ∈ U := by
    rintro x ⟨i, hi⟩
    if hpos : 0 < i.val then
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      rwa [show (a m₁ m₂) ^ (-((i.val - 1 : ℕ) : ℤ)) * ((a m₁ m₂)⁻¹ * x) =
        (a m₁ m₂) ^ (-(i.val : ℤ)) * x by rw [← mul_assoc, ← zpow_sub_one]; congr 2; omega]
    else
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      have hi0 : i.val = 0 := by omega
      have heq : (a m₁ m₂) ^ (-((n - 1 : ℕ) : ℤ)) * ((a m₁ m₂)⁻¹ * x) =
          ((a m₁ m₂) ^ (n : ℤ))⁻¹ * ((a m₁ m₂) ^ (-(i.val : ℤ)) * x) := by
        rw [hi0, Nat.cast_zero, neg_zero, zpow_zero, one_mul, ← mul_assoc,
          ← zpow_sub_one, ← zpow_neg]; congr 2; omega
      simpa only [Fin.val_mk, heq] using R.mul_mem (R.inv_mem hqR) hi
  let Stab : Subgroup (BaumslagSolitar m₁ m₂) :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U ∧ g⁻¹ * x ∈ U}
      one_mem' := fun x hx ↦ ⟨by simpa using hx, by simpa using hx⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ x hx ↦
        ⟨by rw [mul_assoc]; exact (h₁ _ (h₂ x hx).1).1,
          by rw [mul_inv_rev, mul_assoc]; exact (h₂ _ (h₁ x hx).2).2⟩
      inv_mem' := fun {g} hg x hx ↦ ⟨(hg x hx).2, by simpa only [inv_inv] using (hg x hx).1⟩ }
  have hStab_top : Stab = ⊤ := eq_top_iff.mpr <| by
    rw [← closure_a_t m₁ m₂, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact fun x hx ↦ ⟨haU x hx, haInvU x hx⟩
    · rintro x ⟨i, hi⟩
      refine ⟨⟨i, ?_⟩, ⟨i, ?_⟩⟩
      · rw [show (a m₁ m₂) ^ (-(i.val : ℤ)) * (t m₁ m₂ * x) =
            ((a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ)) *
              ((a m₁ m₂) ^ (-(i.val : ℤ)) * x) by
          simp only [mul_assoc, zpow_neg, mul_inv_cancel_left]]
        exact R.mul_mem (htR i) hi
      · rw [show (a m₁ m₂) ^ (-(i.val : ℤ)) * ((t m₁ m₂)⁻¹ * x) =
            ((a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ))⁻¹ *
              ((a m₁ m₂) ^ (-(i.val : ℤ)) * x) by
          simp only [mul_inv_rev, zpow_neg, inv_inv, mul_assoc, mul_inv_cancel_left]]
        exact R.mul_mem (R.inv_mem (htR i)) hi
  intro ⟨x, hx⟩
  obtain ⟨i, g, hg⟩ : x ∈ U := by
    simpa only [mul_one] using ((show x ∈ Stab from hStab_top ▸ Subgroup.mem_top x) 1 h1U).1
  have hmod : bsMulModHom n (m₁ := m₁) (m₂ := m₂) (by rw [hm₁])
      (by rw [hm₂]; exact dvd_mul_right _ _) ((a m₁ m₂) ^ (-(i.val : ℤ)) * x) = 1 := by
    rw [← hg]; exact (φ g).2
  rw [map_mul, map_zpow, bsMulModHom_a, (mem_bsMulKer_iff n _ _).mp hx, mul_one] at hmod
  have hi_zmod : (i.val : ZMod n) = 0 := by
    simpa only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, toAdd_one,
      Int.cast_neg, Int.cast_natCast, neg_eq_zero] using congrArg Multiplicative.toAdd hmod
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hi0 : i.val = 0 := by
    have hval := congrArg ZMod.val hi_zmod
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, ZMod.val_zero] at hval
  exact ⟨g, Subtype.ext (by
    simpa only [hi0, Nat.cast_zero, neg_zero, zpow_zero, one_mul, MonoidHom.comp_apply,
      Subgroup.coe_subtype] using hg)⟩

/-- Explicit isomorphism identifying the index-$n$ kernel `bsMulKer n` of
$\mathrm{BS}(n, n r) \to \mathbb{Z}/n\mathbb{Z}$ with `AscendingGBS n r hr`. -/
noncomputable def bsMulKerMulEquiv (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    bsMulKer n (m₁ := m₁) (m₂ := m₂) (by rw [hm₁]) (by rw [hm₂]; exact dvd_mul_right _ _) ≃*
      AscendingGBS n r hr :=
  (MulEquiv.ofBijective (bsMulKerFromAscendingGBS n r hr hm₁ hm₂)
    ⟨bsMulKerFromAscendingGBS_injective n hn r hr hm₁ hm₂,
      bsMulKerFromAscendingGBS_surjective n hn r hr hm₁ hm₂⟩).symm

/-- Inverse evaluation of `bsMulKerMulEquiv` on `AscendingGBS.q`. -/
@[simp, grind =] theorem bsMulKerMulEquiv_symm_q (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    ((bsMulKerMulEquiv n hn r hr hm₁ hm₂).symm (AscendingGBS.q n r hr) : BaumslagSolitar m₁ m₂) =
      (a m₁ m₂) ^ (n : ℤ) := by
  change (bsMulKerFromAscendingGBS n r hr hm₁ hm₂ (AscendingGBS.q n r hr)).1 = _
  simp [bsMulKerFromAscendingGBS]

/-- Inverse evaluation of `bsMulKerMulEquiv` on `AscendingGBS.t i`. -/
@[simp, grind =] theorem bsMulKerMulEquiv_symm_t (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) (i : Fin n) :
    ((bsMulKerMulEquiv n hn r hr hm₁ hm₂).symm (AscendingGBS.t n r hr i) : BaumslagSolitar m₁ m₂) =
      (a m₁ m₂) ^ (-(i.val : ℤ)) * t m₁ m₂ * (a m₁ m₂) ^ (i.val : ℤ) := by
  change (bsMulKerFromAscendingGBS n r hr hm₁ hm₂ (AscendingGBS.t n r hr i)).1 = _
  simp [bsMulKerFromAscendingGBS]

/-- Every `BaumslagSolitar m₁ m₂` with `m₁ = n > 0` and `m₂ = n * r` (`r ≠ 0`) is abstractly
commensurable with `AscendingGBS n r hr`. -/
theorem isAbstractlyCommensurable_mul_ascendingGBS (n : ℕ) (hn : 0 < n) (r : ℤ) (hr : r ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ = (n : ℤ)) (hm₂ : m₂ = (n : ℤ) * r) :
    Group.IsAbstractlyCommensurable (BaumslagSolitar m₁ m₂) (AscendingGBS n r hr) := by
  have : (bsMulKer n (m₁ := m₁) (m₂ := m₂) (by rw [hm₁])
      (by rw [hm₂]; exact dvd_mul_right _ _)).FiniteIndex := bsMulKer_finiteIndex hn _ _
  exact (Group.IsAbstractlyCommensurable.of_finiteIndex _).trans
    (Group.IsAbstractlyCommensurable.of_mulEquiv (bsMulKerMulEquiv n hn r hr hm₁ hm₂))

/-- Surjective modulo-2 homomorphism `BaumslagSolitar 2 4 →* Multiplicative (ZMod 2)`. -/
def bs24ModTwoHom : BaumslagSolitar 2 4 →* Multiplicative (ZMod 2) :=
  bsMulModHom 2 (by decide) (by decide)
/-- Index-2 kernel of `bs24ModTwoHom` in `BaumslagSolitar 2 4`. -/
def bs24KerTwo : Subgroup (BaumslagSolitar 2 4) := bsMulKer 2 (by decide) (by decide)
/-- The subgroup `bs24KerTwo ≤ BaumslagSolitar 2 4` has index `2`. -/
theorem bs24KerTwo_index : bs24KerTwo.index = 2 := bsMulKer_index (by decide) _ _
/-- `bs24KerTwo` has finite index in `BaumslagSolitar 2 4`. -/
instance instFiniteIndexBs24KerTwo : bs24KerTwo.FiniteIndex := bsMulKer_finiteIndex (by decide) _ _
/-- Explicit isomorphism `bs24KerTwo ≃* AscendingGBS 2 2 _`. -/
noncomputable def bs24KerTwoMulEquiv : bs24KerTwo ≃* AscendingGBS 2 2 (by decide) :=
  bsMulKerMulEquiv 2 (by decide) 2 (by decide) (by decide) (by decide)

/-- Surjective modulo-4 homomorphism `BaumslagSolitar 4 16 →* Multiplicative (ZMod 4)`. -/
def bs416ModFourHom : BaumslagSolitar 4 16 →* Multiplicative (ZMod 4) :=
  bsMulModHom 4 (by decide) (by decide)
/-- Index-4 kernel of `bs416ModFourHom` in `BaumslagSolitar 4 16`. -/
def bs416KerFour : Subgroup (BaumslagSolitar 4 16) := bsMulKer 4 (by decide) (by decide)
/-- The subgroup `bs416KerFour ≤ BaumslagSolitar 4 16` has index `4`. -/
theorem bs416KerFour_index : bs416KerFour.index = 4 := bsMulKer_index (by decide) _ _
/-- `bs416KerFour` has finite index in `BaumslagSolitar 4 16`. -/
instance instFiniteIndexBs416KerFour : bs416KerFour.FiniteIndex :=
  bsMulKer_finiteIndex (by decide) _ _
/-- Explicit isomorphism `bs416KerFour ≃* AscendingGBS 4 4 _`. -/
noncomputable def bs416KerFourMulEquiv : bs416KerFour ≃* AscendingGBS 4 4 (by decide) :=
  bsMulKerMulEquiv 4 (by decide) 4 (by decide) (by decide) (by decide)

/-- `BaumslagSolitar 2 4` is abstractly commensurable with `AscendingGBS 2 2 _`. -/
theorem isAbstractlyCommensurable_two_four_ascendingGBS :
    Group.IsAbstractlyCommensurable (BaumslagSolitar 2 4) (AscendingGBS 2 2 (by decide)) :=
  (Group.IsAbstractlyCommensurable.of_finiteIndex bs24KerTwo).trans
    (Group.IsAbstractlyCommensurable.of_mulEquiv bs24KerTwoMulEquiv)

/-- `BaumslagSolitar 4 16` is abstractly commensurable with `AscendingGBS 4 4 _`. -/
theorem isAbstractlyCommensurable_four_sixteen_ascendingGBS :
    Group.IsAbstractlyCommensurable (BaumslagSolitar 4 16) (AscendingGBS 4 4 (by decide)) :=
  (Group.IsAbstractlyCommensurable.of_finiteIndex bs416KerFour).trans
    (Group.IsAbstractlyCommensurable.of_mulEquiv bs416KerFourMulEquiv)

end MulModKernel

/-! ### Part 4: Bass–Serre tree analysis, elliptic characterization, and square-root dichotomy -/

namespace AscendingGBS

section BassSerreAnalysis

open TauCeti.GraphOfGroups TauCeti.SerreGraph TauCeti.GTree
open scoped Pointwise

local notation "v₀[" k "]" => (default : TauCeti.SerreGraph.V (TauCeti.SerreGraph.rose (Fin k)))
local notation "𝔸[" k ", " r ", " hr "]" => ascendingGBSGraphOfGroups k r hr
local notation "G[" k ", " r ", " hr "]" => π₁ (ascendingGBSGraphOfGroups k r hr) v₀[k]
local notation "T[" k ", " r ", " hr "]" =>
  TauCeti.GraphOfGroups.bassSerreGTree (ascendingGBSGraphOfGroups k r hr) v₀[k]

section TreeHelpers

variable {k : ℕ} {r : ℤ} {hr : r ≠ 0}

private theorem gtree_smul_vertex (γ : G[k, r, hr]) (v : T[k, r, hr].V) :
    γ • v = @HSMul.hSMul G[k, r, hr] (𝔸[k, r, hr].bassSerrePathGraph v₀[k]).V _ _ γ v :=
  (TauCeti.GTree.smul_vertex_def T[k, r, hr] γ v).trans
    (𝔸[k, r, hr].bassSerreToAut_smul_vertex v₀[k] γ v)
private theorem gtree_smul_dart (γ : G[k, r, hr]) (d : T[k, r, hr].E) :
    γ • d = @HSMul.hSMul G[k, r, hr] (𝔸[k, r, hr].bassSerrePathGraph v₀[k]).E _ _ γ d :=
  (TauCeti.GTree.smul_dart_def T[k, r, hr] γ d).trans
    (𝔸[k, r, hr].bassSerreToAut_smul_dart v₀[k] γ d)
private theorem gtree_src_mk (e : (TauCeti.SerreGraph.rose (Fin k)).E)
    (p : 𝔸[k, r, hr].Path ⟨v₀[k]⟩ ⟨(TauCeti.SerreGraph.rose (Fin k)).src e⟩) :
    T[k, r, hr].src (𝔸[k, r, hr].bassSerreDartMk v₀[k] e p) =
      𝔸[k, r, hr].bassSerreVertexMk v₀[k] p := 𝔸[k, r, hr].bassSerreGraph_src_mk v₀[k] e p
private theorem gtree_tgt_mk (e : (TauCeti.SerreGraph.rose (Fin k)).E)
    (p : 𝔸[k, r, hr].Path ⟨v₀[k]⟩ ⟨(TauCeti.SerreGraph.rose (Fin k)).src e⟩) :
    T[k, r, hr].tgt (𝔸[k, r, hr].bassSerreDartMk v₀[k] e p) = 𝔸[k, r, hr].bassSerreVertexMk v₀[k]
      (p.cons (.dart ((TauCeti.SerreGraph.rose (Fin k)).dart e))) :=
  𝔸[k, r, hr].bassSerreGraph_tgt_mk v₀[k] e p

private def vertexGenAux (u : (TauCeti.SerreGraph.rose (Fin k)).V)
    (q : Quotient (𝔸[k, r, hr].pathCosetSetoid (b := u) v₀[k] ⊤)) : G[k, r, hr] :=
  Quotient.liftOn q
    (fun p ↦ π₁.vertexHom p (Multiplicative.ofAdd (1 : ℤ) : 𝔸[k, r, hr].vertexGroup u))
    fun p₁ p₂ hrel ↦ by
      obtain ⟨g, -, hp⟩ := (pathCosetSetoid_rel_iff _ _ _).mp hrel
      let g' : Multiplicative ℤ := g
      let oneV : 𝔸[k, r, hr].vertexGroup u := Multiplicative.ofAdd (1 : ℤ)
      have hcomm : g * oneV * g⁻¹ = oneV := by
        change g' * Multiplicative.ofAdd (1 : ℤ) * g'⁻¹ = Multiplicative.ofAdd (1 : ℤ)
        rw [mul_comm g', mul_assoc, mul_inv_cancel, mul_one]
      have hp' : TauCeti.GraphOfGroups.Path.Homotopic p₁ (p₂.comp (Path.ofVertex g)) := by
        simpa only [Path.comp_ofVertex] using hp
      have hprev : TauCeti.GraphOfGroups.Path.Homotopic p₁.reverse
          ((Path.ofVertex g⁻¹).comp p₂.reverse) := by
        simpa only [Quiver.Path.reverse_comp, Path.reverse_ofVertex] using hp'.reverse
      change π₁.vertexHom p₁ oneV = π₁.vertexHom p₂ oneV
      rw [π₁.vertexHom_apply, π₁.vertexHom_apply, Path.comp_ofVertex, Path.comp_ofVertex]
      refine π₁.mk_eq_mk_iff.mpr (((hp'.cons _).comp hprev).trans ?_)
      rw [← Quiver.Path.comp_assoc, Path.comp_ofVertex, Path.comp_ofVertex]
      have hmul := ((TauCeti.GraphOfGroups.Path.Homotopic.mul p₂ g oneV).cons _).trans
        (TauCeti.GraphOfGroups.Path.Homotopic.mul p₂ _ g⁻¹)
      rw [hcomm] at hmul; exact hmul.comp_right p₂.reverse

private def vertexGen (v : T[k, r, hr].V) : G[k, r, hr] := vertexGenAux v.vertex v.coset
private theorem vertexGen_mk {u : (TauCeti.SerreGraph.rose (Fin k)).V}
    (p : 𝔸[k, r, hr].Path ⟨v₀[k]⟩ ⟨u⟩) :
    vertexGen (𝔸[k, r, hr].bassSerreVertexMk v₀[k] p) =
      π₁.vertexHom p (Multiplicative.ofAdd (1 : ℤ) : 𝔸[k, r, hr].vertexGroup u) := by
  change vertexGenAux (𝔸[k, r, hr].bassSerreVertexMk v₀[k] p).vertex
    (𝔸[k, r, hr].bassSerreVertexMk v₀[k] p).coset = _
  rw [bassSerreVertexMk_def]; rfl
private theorem vertexGen_zpow_mk {u : (TauCeti.SerreGraph.rose (Fin k)).V}
    (p : 𝔸[k, r, hr].Path ⟨v₀[k]⟩ ⟨u⟩) (n : ℤ) :
    (vertexGen (𝔸[k, r, hr].bassSerreVertexMk v₀[k] p)) ^ n =
      π₁.vertexHom p (Multiplicative.ofAdd n : 𝔸[k, r, hr].vertexGroup u) := by
  rw [vertexGen_mk]
  let oneV : 𝔸[k, r, hr].vertexGroup u := Multiplicative.ofAdd (1 : ℤ)
  have hz : oneV ^ n = (Multiplicative.ofAdd n : 𝔸[k, r, hr].vertexGroup u) := by
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n) = n; simp
  exact (map_zpow (π₁.vertexHom p) oneV n).symm.trans (congrArg (π₁.vertexHom p) hz)
private theorem vertexGen_zpow_injective (v : T[k, r, hr].V) :
    Function.Injective fun n : ℤ ↦ (vertexGen v) ^ n := by
  change ∀ m n : ℤ, (vertexGen v) ^ m = (vertexGen v) ^ n → m = n
  induction v using bassSerreVertex_induction_on with | h p =>
  intro m n h; rw [vertexGen_zpow_mk p m, vertexGen_zpow_mk p n] at h
  exact Multiplicative.ofAdd.injective (π₁.vertexHom_injective p h)
private theorem mem_stabilizer_iff_exists_zpow (v : T[k, r, hr].V) (g : G[k, r, hr]) :
    g • v = v ↔ ∃ n : ℤ, g = (vertexGen v) ^ n := by
  rw [gtree_smul_vertex]
  induction v using bassSerreVertex_induction_on with | @h u p =>
  change g ∈ MulAction.stabilizer G[k, r, hr] (𝔸[k, r, hr].bassSerreVertexMk v₀[k] p) ↔ _
  rw [stabilizer_bassSerreVertexMk]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Multiplicative.toAdd (c : Multiplicative ℤ), by
      rw [vertexGen_zpow_mk]; exact hc.symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨(Multiplicative.ofAdd n : 𝔸[k, r, hr].vertexGroup u), by
      rw [hn, vertexGen_zpow_mk]⟩⟩
private theorem vertexGen_smul (γ : G[k, r, hr]) (v : T[k, r, hr].V) :
    vertexGen (γ • v) = γ * vertexGen v * γ⁻¹ := by
  rw [gtree_smul_vertex]
  induction γ using π₁.induction_on with | h q =>
  induction v using bassSerreVertex_induction_on with | @h u p =>
  let oneV : 𝔸[k, r, hr].vertexGroup u := Multiplicative.ofAdd (1 : ℤ)
  rw [mk_smul_bassSerreVertexMk, vertexGen_mk, vertexGen_mk]
  change π₁.vertexHom (q.comp p) oneV = π₁.mk q * π₁.vertexHom p oneV * (π₁.mk q)⁻¹
  rw [π₁.vertexHom_apply, π₁.vertexHom_apply, ← π₁.mk_reverse, ← π₁.mk_comp, ← π₁.mk_comp,
    Quiver.Path.reverse_comp]
  simp only [Quiver.Path.comp_assoc]

private theorem vertexGen_src_of_ascending (D : T[k, r, hr].E)
    (hD : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = true) :
    vertexGen (T[k, r, hr].src D) = (vertexGen (T[k, r, hr].tgt D)) ^ r := by
  induction D using bassSerreDart_induction_on with | h e p =>
  rw [bassSerreProj_mapE_mk] at hD; rcases e with ⟨i, _ | _⟩
  · simp at hD
  · let e' : (TauCeti.SerreGraph.rose (Fin k)).E := (i, true)
    let oneE : 𝔸[k, r, hr].edgeGroup ((TauCeti.SerreGraph.rose (Fin k)).toGeomEdge e') :=
      Multiplicative.ofAdd (1 : ℤ)
    rw [gtree_src_mk (hr := hr) e' p, gtree_tgt_mk (hr := hr) e' p, vertexGen_mk, vertexGen_zpow_mk]
    have h1 := DFunLike.congr_fun
      (π₁.edgeHom_eq_vertexHom_tgt_comp_ω (𝔸 := 𝔸[k, r, hr]) e' p) oneE
    have hα : (𝔸[k, r, hr]).α e' oneE = (Multiplicative.ofAdd (1 : ℤ) :
        𝔸[k, r, hr].vertexGroup ((TauCeti.SerreGraph.rose (Fin k)).src e')) :=
      congrFun (congrArg DFunLike.coe (ascendingGBSGraphOfGroups_α_true k r hr i))
        (Multiplicative.ofAdd (1 : ℤ))
    have hω : (𝔸[k, r, hr]).ω e' oneE = (Multiplicative.ofAdd r :
        𝔸[k, r, hr].vertexGroup ((TauCeti.SerreGraph.rose (Fin k)).tgt e')) :=
      (congrFun (congrArg DFunLike.coe (ascendingGBSGraphOfGroups_ω_true k r hr i))
        (Multiplicative.ofAdd (1 : ℤ))).trans (Multiplicative.toAdd.injective <| by
        change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ r) = r; simp)
    have hL : π₁.edgeHom e' p oneE = π₁.vertexHom p (Multiplicative.ofAdd (1 : ℤ) :
        𝔸[k, r, hr].vertexGroup ((TauCeti.SerreGraph.rose (Fin k)).src e')) := by
      rw [π₁.edgeHom_apply, hα]
    have hR : ((π₁.vertexHom (p.cons (.dart ((TauCeti.SerreGraph.rose (Fin k)).dart e')))).comp
        (𝔸[k, r, hr].ω e')) oneE =
        π₁.vertexHom (p.cons (.dart ((TauCeti.SerreGraph.rose (Fin k)).dart e')))
          (Multiplicative.ofAdd r :
            𝔸[k, r, hr].vertexGroup ((TauCeti.SerreGraph.rose (Fin k)).tgt e')) := by
      rw [MonoidHom.comp_apply, hω]
    exact hL.symm.trans (h1.trans hR)
private theorem bassSerreProj_rev_snd (D : T[k, r, hr].E) :
    ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (T[k, r, hr].rev D)).2 =
      !(((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2) :=
  congrArg Prod.snd ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).map_rev D)
private theorem vertexGen_tgt_of_descending (D : T[k, r, hr].E)
    (hD : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = false) :
    vertexGen (T[k, r, hr].tgt D) = (vertexGen (T[k, r, hr].src D)) ^ r := by
  have hrev : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (T[k, r, hr].rev D)).2 = true := by
    rw [bassSerreProj_rev_snd, hD]; rfl
  simpa only [src_rev, tgt_rev] using vertexGen_src_of_ascending (T[k, r, hr].rev D) hrev

private theorem tgt_ne_of_src_eq_of_ne {Γ : TauCeti.SerreGraph} (hT : Γ.IsTree)
    {D₁ D₂ : Γ.E} (hsrc : Γ.src D₁ = Γ.src D₂) (hne : D₁ ≠ D₂) : Γ.tgt D₁ ≠ Γ.tgt D₂ := by
  intro htgt
  let e₁ : Γ.src D₁ ⟶ Γ.tgt D₁ := Γ.dart D₁
  let e₂ : Γ.tgt D₁ ⟶ Γ.src D₁ := ⟨Γ.rev D₂, by rw [src_rev, htgt], by rw [tgt_rev, hsrc]⟩
  have hred : TauCeti.SerreGraph.Path.IsReduced Γ ((Quiver.Path.nil.cons e₁).cons e₂) :=
    (TauCeti.SerreGraph.Path.isReduced_cons_cons _ _ _ _).mpr
      ⟨TauCeti.SerreGraph.Path.isReduced_toPath Γ e₁, fun h ↦ hne
        (Γ.rev_injective (by simpa only [e₁, e₂, Γ.dart_val] using h)).symm⟩
  cases hT.eq_nil_of_isReduced Γ _ hred
private theorem exists_ascending_dart (hk : 1 ≤ k) (v : T[k, r, hr].V) :
    ∃ D : T[k, r, hr].E, T[k, r, hr].src D = v ∧
      ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = true := by
  induction v using bassSerreVertex_induction_on with | @h u p =>
  let e : (TauCeti.SerreGraph.rose (Fin k)).E := (⟨0, by omega⟩, true)
  obtain rfl : u = (TauCeti.SerreGraph.rose (Fin k)).src e := Subsingleton.elim _ _
  exact ⟨𝔸[k, r, hr].bassSerreDartMk v₀[k] e p, gtree_src_mk e p, by rw [bassSerreProj_mapE_mk]⟩
private theorem exists_two_ascending_darts (hk : 2 ≤ k) (v : T[k, r, hr].V) :
    ∃ D₀ D₁ : T[k, r, hr].E, T[k, r, hr].src D₀ = v ∧ T[k, r, hr].src D₁ = v ∧ D₀ ≠ D₁ ∧
      ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D₀).2 = true ∧
      ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D₁).2 = true := by
  induction v using bassSerreVertex_induction_on with | @h u p =>
  let e₀ : (TauCeti.SerreGraph.rose (Fin k)).E := (⟨0, by omega⟩, true)
  let e₁ : (TauCeti.SerreGraph.rose (Fin k)).E := (⟨1, by omega⟩, true)
  obtain rfl : u = (TauCeti.SerreGraph.rose (Fin k)).src e₀ := Subsingleton.elim _ _
  have hsrc1 : (TauCeti.SerreGraph.rose (Fin k)).src e₁ =
      (TauCeti.SerreGraph.rose (Fin k)).src e₀ := Subsingleton.elim _ _
  refine ⟨𝔸[k, r, hr].bassSerreDartMk v₀[k] e₀ p,
    𝔸[k, r, hr].bassSerreDartMk v₀[k] e₁ (hsrc1.symm ▸ p),
    gtree_src_mk e₀ p, by rw [gtree_src_mk]; cases hsrc1; rfl, fun h ↦ ?_,
    by rw [bassSerreProj_mapE_mk], by rw [bassSerreProj_mapE_mk]⟩
  have h01 := congrArg (fun d ↦ ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE d).1.val) h
  rw [bassSerreProj_mapE_mk, bassSerreProj_mapE_mk] at h01; exact Nat.zero_ne_one h01
private theorem exists_descending_dart (hk : 1 ≤ k) (v : T[k, r, hr].V) :
    ∃ D : T[k, r, hr].E, T[k, r, hr].src D = v ∧
      ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = false := by
  induction v using bassSerreVertex_induction_on with | @h u p =>
  let e : (TauCeti.SerreGraph.rose (Fin k)).E := (⟨0, by omega⟩, false)
  obtain rfl : u = (TauCeti.SerreGraph.rose (Fin k)).src e := Subsingleton.elim _ _
  exact ⟨𝔸[k, r, hr].bassSerreDartMk v₀[k] e p, gtree_src_mk e p, by rw [bassSerreProj_mapE_mk]⟩

private theorem exists_pos_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (g : G) : ∃ m : ℕ, 0 < m ∧ m ≤ H.index ∧ g ^ (m : ℤ) ∈ H := by
  classical
  have : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hcard : Fintype.card (G ⧸ H) < Fintype.card (Fin (H.index + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (H.index + 1) ↦ (QuotientGroup.mk (g ^ (m.val : ℤ)) : G ⧸ H)) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have hmem : (g ^ (i.val : ℤ))⁻¹ * g ^ (j.val : ℤ) ∈ H := QuotientGroup.eq.mp heq
  rw [← zpow_neg, ← zpow_add] at hmem
  rwa [show ((j.val - i.val : ℕ) : ℤ) = -(i.val : ℤ) + (j.val : ℤ) by omega]

private noncomputable def vertexIndex (H : Subgroup G[k, r, hr]) [H.FiniteIndex]
    (v : T[k, r, hr].V) : ℕ := by
  classical exact Nat.find (exists_pos_pow_mem_of_finiteIndex H (vertexGen v))
private theorem vertexIndex_spec (H : Subgroup G[k, r, hr]) [H.FiniteIndex] (v : T[k, r, hr].V) :
    0 < vertexIndex H v ∧ vertexIndex H v ≤ H.index ∧
      (vertexGen v) ^ (vertexIndex H v : ℤ) ∈ H := by
  classical exact Nat.find_spec (exists_pos_pow_mem_of_finiteIndex H (vertexGen v))
private theorem vertexIndex_le_of_pos_mem (H : Subgroup G[k, r, hr]) [H.FiniteIndex]
    (v : T[k, r, hr].V) {m : ℕ} (hm : 0 < m) (hmem : (vertexGen v) ^ (m : ℤ) ∈ H) :
    vertexIndex H v ≤ m := by
  classical
  by_cases hle : m ≤ H.index
  · exact Nat.find_min' (exists_pos_pow_mem_of_finiteIndex H (vertexGen v)) ⟨hm, hle, hmem⟩
  · exact le_trans (vertexIndex_spec H v).2.1 (by omega)
private theorem vertexGen_zpow_mem_iff (H : Subgroup G[k, r, hr]) [H.FiniteIndex]
    (v : T[k, r, hr].V) (n : ℤ) : (vertexGen v) ^ n ∈ H ↔ (vertexIndex H v : ℤ) ∣ n := by
  obtain ⟨hc_pos', -, hc_mem⟩ := vertexIndex_spec H v
  refine ⟨fun hn ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · set c := vertexIndex H v
    have hc_pos : 0 < (c : ℤ) := Int.natCast_pos.mpr hc_pos'
    have hrem : (vertexGen v) ^ (n % (c : ℤ)) ∈ H := by
      have hdecomp : n % (c : ℤ) = -((c : ℤ) * (n / (c : ℤ))) + n := by
        have := Int.mul_ediv_add_emod n (c : ℤ); omega
      rw [hdecomp, zpow_add, zpow_neg, zpow_mul]
      exact H.mul_mem (H.inv_mem (H.zpow_mem hc_mem _)) hn
    have hrem_nn : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n (ne_of_gt hc_pos)
    have hrem_lt : n % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos n hc_pos
    by_cases h0 : n % (c : ℤ) = 0
    · exact Int.dvd_of_emod_eq_zero h0
    · have hle := vertexIndex_le_of_pos_mem H v (m := (n % (c : ℤ)).toNat) (by omega)
        (by rwa [Int.toNat_of_nonneg hrem_nn]); omega
  · rw [hq, zpow_mul]; exact H.zpow_mem hc_mem q

private theorem vertexIndex_tgt_eq_mul_gcd (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr]) [H.FiniteIndex]
    (D : T[k, r, hr].E) (hD : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = true) :
    vertexIndex H (T[k, r, hr].tgt D) =
      vertexIndex H (T[k, r, hr].src D) * Nat.gcd (vertexIndex H (T[k, r, hr].tgt D)) r.toNat := by
  set cv := vertexIndex H (T[k, r, hr].src D); set cw := vertexIndex H (T[k, r, hr].tgt D)
  set rN := r.toNat; have hrN : (rN : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hiff : ∀ n : ℕ, cv ∣ n ↔ cw ∣ rN * n := fun n ↦ by
    have h1 := vertexGen_zpow_mem_iff H (T[k, r, hr].src D) (n : ℤ)
    have h2 := vertexGen_zpow_mem_iff H (T[k, r, hr].tgt D) (r * (n : ℤ))
    rw [vertexGen_src_of_ascending D hD, ← zpow_mul] at h1
    have h3 : (cv : ℤ) ∣ (n : ℤ) ↔ (cw : ℤ) ∣ ((rN * n : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hrN]; exact h1.symm.trans h2
    exact ⟨fun h ↦ Int.ofNat_dvd.mp (h3.mp (Int.ofNat_dvd.mpr h)),
      fun h ↦ Int.ofNat_dvd.mp (h3.mpr (Int.ofNat_dvd.mpr h))⟩
  set d := Nat.gcd cw rN
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right cw (by omega)
  have hd_cw : d ∣ cw := Nat.gcd_dvd_left cw rN
  have hiff_q : ∀ n : ℕ, cv ∣ n ↔ cw / d ∣ n := fun n ↦ by
    rw [hiff n]
    conv_lhs => rw [← Nat.mul_div_cancel' hd_cw, ← Nat.mul_div_cancel' (Nat.gcd_dvd_right cw rN),
      mul_assoc]
    rw [Nat.mul_dvd_mul_iff_left hd_pos]; exact (Nat.coprime_div_gcd_div_gcd hd_pos).dvd_mul_left
  rw [Nat.dvd_antisymm ((hiff_q (cw / d)).mpr dvd_rfl) ((hiff_q cv).mp dvd_rfl),
    Nat.div_mul_cancel hd_cw]
private theorem vertexIndex_coprime (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (v₁ : T[k, r, hr].V) : Nat.Coprime (vertexIndex H v₁) r.toNat := by
  by_contra hnc
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
  have hpr : p ∣ r.toNat := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hstep : ∀ m : ℕ, ∃ v : T[k, r, hr].V, p ∣ vertexIndex H v ∧ m ≤ vertexIndex H v := by
    intro m; induction m with
    | zero => exact ⟨v₁, hpdvd.trans (Nat.gcd_dvd_left _ _), Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨v, hpv, hmv⟩ := ih
      obtain ⟨D, hsrc, hD⟩ := exists_ascending_dart (hr := hr) hk v
      set w := T[k, r, hr].tgt D
      have heq := vertexIndex_tgt_eq_mul_gcd hr2 H D hD; rw [hsrc] at heq
      have hpw : p ∣ vertexIndex H w := hpv.trans ⟨_, heq⟩
      have h2_le : 2 ≤ Nat.gcd (vertexIndex H w) r.toNat := hp.two_le.trans
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hpw hpr))
      have hv_pos := (vertexIndex_spec H v).1
      have hmul : vertexIndex H v * 2 ≤ vertexIndex H w := by
        rw [heq]; exact Nat.mul_le_mul_left (vertexIndex H v) h2_le
      exact ⟨w, hpw, by omega⟩
  obtain ⟨v, -, hge⟩ := hstep (H.index + 1)
  have := (vertexIndex_spec H v).2.1; omega
private theorem vertexIndex_eq_of_dart (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (D : T[k, r, hr].E) :
    vertexIndex H (T[k, r, hr].src D) = vertexIndex H (T[k, r, hr].tgt D) := by
  cases hdir : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2
  · have hrev : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (T[k, r, hr].rev D)).2 = true := by
      rw [bassSerreProj_rev_snd, hdir]; rfl
    have h := vertexIndex_tgt_eq_mul_gcd hr2 H (T[k, r, hr].rev D) hrev
    rwa [src_rev, tgt_rev, (vertexIndex_coprime hk hr2 H _).gcd_eq_one, mul_one] at h
  · have h := vertexIndex_tgt_eq_mul_gcd hr2 H D hdir
    rw [(vertexIndex_coprime hk hr2 H _).gcd_eq_one, mul_one] at h; exact h.symm
private theorem vertexIndex_const (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (v w : T[k, r, hr].V) : vertexIndex H v = vertexIndex H w := by
  obtain ⟨P⟩ := T[k, r, hr].nonempty_path v w
  induction P with
  | nil => rfl
  | cons _ e ih =>
    have hd := vertexIndex_eq_of_dart hk hr2 H e.1; rw [e.2.1, e.2.2] at hd; exact ih.trans hd

private noncomputable def hGen (H : Subgroup G[k, r, hr]) [H.FiniteIndex] (v : T[k, r, hr].V) : H :=
  ⟨(vertexGen v) ^ (vertexIndex H v : ℤ), (vertexIndex_spec H v).2.2⟩
private theorem hGen_zpow_injective (H : Subgroup G[k, r, hr]) [H.FiniteIndex] (v : T[k, r, hr].V) :
    Function.Injective fun n : ℤ ↦ (hGen H v) ^ n := fun m n h ↦ by
  have hcoe : (vertexGen v) ^ ((vertexIndex H v : ℤ) * m) =
      (vertexGen v) ^ ((vertexIndex H v : ℤ) * n) := by
    simpa only [hGen, Subgroup.coe_zpow, ← zpow_mul] using congrArg Subtype.val h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (vertexIndex_spec H v).1.ne')
    (vertexGen_zpow_injective v hcoe)
private theorem mem_stabilizer_H_iff (H : Subgroup G[k, r, hr]) [H.FiniteIndex] (v : T[k, r, hr].V)
    (x : H) : (x : G[k, r, hr]) • v = v ↔ ∃ n : ℤ, x = (hGen H v) ^ n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ (mem_stabilizer_iff_exists_zpow v x.1).mpr
    ⟨(vertexIndex H v : ℤ) * n, by rw [hn, Subgroup.coe_zpow, hGen, ← zpow_mul]⟩⟩
  obtain ⟨m, hm⟩ := (mem_stabilizer_iff_exists_zpow v x.1).mp hx
  obtain ⟨n, rfl⟩ := (vertexGen_zpow_mem_iff H v m).mp (hm ▸ x.2)
  exact ⟨n, Subtype.ext (by simp only [hGen, Subgroup.coe_zpow, ← zpow_mul, hm])⟩
private theorem hGen_src_of_ascending (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (D : T[k, r, hr].E)
    (hD : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = true) :
    hGen H (T[k, r, hr].src D) = (hGen H (T[k, r, hr].tgt D)) ^ r := by
  apply Subtype.ext; simp only [hGen, Subgroup.coe_zpow]
  rw [vertexGen_src_of_ascending D hD, vertexIndex_eq_of_dart hk hr2 H D, ← zpow_mul, ← zpow_mul,
    mul_comm]
private theorem hGen_tgt_of_descending (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (D : T[k, r, hr].E)
    (hD : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D).2 = false) :
    hGen H (T[k, r, hr].tgt D) = (hGen H (T[k, r, hr].src D)) ^ r := by
  have hrev : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (T[k, r, hr].rev D)).2 = true := by
    rw [bassSerreProj_rev_snd, hD]; rfl
  simpa only [src_rev, tgt_rev] using hGen_src_of_ascending hk hr2 H (T[k, r, hr].rev D) hrev
private theorem hGen_conj (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr]) [H.FiniteIndex]
    (h : H) (v : T[k, r, hr].V) : h * hGen H v * h⁻¹ = hGen H (h.1 • v) := by
  apply Subtype.ext; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hGen]
  rw [vertexIndex_const hk hr2 H (h.1 • v) v, vertexGen_smul, conj_zpow]
private theorem exists_common_zpow_hGen (hk : 1 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup G[k, r, hr])
    [H.FiniteIndex] (v w : T[k, r, hr].V) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ (hGen H v) ^ a = (hGen H w) ^ b := by
  obtain ⟨P⟩ := T[k, r, hr].nonempty_path v w
  induction P with
  | nil => exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  | cons _ e ih =>
    obtain ⟨a, b, ha, hb, heq⟩ := ih
    cases hdir : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE e.1).2
    · have hd := hGen_tgt_of_descending hk hr2 H e.1 hdir; rw [e.2.1, e.2.2] at hd
      refine ⟨a * r, b, mul_ne_zero ha hr, hb, ?_⟩
      rw [zpow_mul, heq, ← zpow_mul, mul_comm b r, zpow_mul, ← hd]
    · have hd := hGen_src_of_ascending hk hr2 H e.1 hdir; rw [e.2.1, e.2.2] at hd
      exact ⟨a, r * b, ha, mul_ne_zero hr hb, by rw [heq, hd, ← zpow_mul]⟩

private def loopDart (i : Fin k) : (TauCeti.SerreGraph.rose (Fin k)).E := (i, true)
private def loopElem (i : Fin k) : G[k, r, hr] :=
  π₁.mk (Path.ofDart ((TauCeti.SerreGraph.rose (Fin k)).dart (loopDart i)))
private def baseLoopDart (i : Fin k) : T[k, r, hr].E :=
  𝔸[k, r, hr].bassSerreDartMk v₀[k] (loopDart i) .nil
private def baseV : T[k, r, hr].V := 𝔸[k, r, hr].bassSerreBaseVertex v₀[k]
private theorem baseLoopDart_src (i : Fin k) :
    T[k, r, hr].src (baseLoopDart (hr := hr) i) = baseV :=
  (gtree_src_mk (loopDart i) .nil).trans (𝔸[k, r, hr].bassSerreBaseVertex_def v₀[k]).symm
private theorem baseLoopDart_tgt (i : Fin k) :
    T[k, r, hr].tgt (baseLoopDart (hr := hr) i) = loopElem (hr := hr) i • baseV := by
  have htgt := gtree_tgt_mk (hr := hr) (loopDart i) .nil
  have hsm := gtree_smul_vertex (hr := hr) (loopElem (hr := hr) i) baseV
  rw [baseLoopDart, htgt, hsm, baseV, bassSerreBaseVertex_def, loopElem,
    mk_smul_bassSerreVertexMk, Quiver.Path.comp_nil]
  have hpath : ((Quiver.Path.nil : 𝔸[k, r, hr].Path ⟨v₀[k]⟩
      ⟨(TauCeti.SerreGraph.rose (Fin k)).src (loopDart i)⟩).cons
      (.dart ((TauCeti.SerreGraph.rose (Fin k)).dart (loopDart i)))) =
      Path.ofDart ((TauCeti.SerreGraph.rose (Fin k)).dart (loopDart i)) :=
    (Path.comp_ofDart (𝔸 := 𝔸[k, r, hr]) Quiver.Path.nil
      ((TauCeti.SerreGraph.rose (Fin k)).dart (loopDart i))).symm.trans (Quiver.Path.nil_comp _)
  exact congrArg (𝔸[k, r, hr].bassSerreVertexMk v₀[k]) hpath
private theorem baseLoopDart_proj (i : Fin k) :
    (𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (baseLoopDart (hr := hr) i) = loopDart i :=
  𝔸[k, r, hr].bassSerreProj_mapE_mk v₀[k] (loopDart i) .nil
private theorem isHyperbolic_loopElem (i : Fin k) :
    T[k, r, hr].IsHyperbolic (loopElem (hr := hr) i) := by
  set D := baseLoopDart (hr := hr) i
  have hne : loopElem (hr := hr) i • (baseV : T[k, r, hr].V) ≠ baseV := by
    rw [← baseLoopDart_tgt i, ← baseLoopDart_src (hr := hr) i]
    exact (T[k, r, hr].isTree.isAcyclic.src_ne_tgt D).symm
  let e₀ : (baseV : T[k, r, hr].V) ⟶ loopElem (hr := hr) i • baseV :=
    ⟨D, baseLoopDart_src i, baseLoopDart_tgt i⟩
  refine isHyperbolic_of_isReduced (T := T[k, r, hr]) hne
    (TauCeti.SerreGraph.Path.isReduced_toPath T[k, r, hr].toSerreGraph e₀) fun e he f hf ↦ ?_
  simp only [TauCeti.SerreGraph.Path.darts_toPath, List.getLast?_singleton, List.head?_cons,
    Option.mem_def, Option.some.injEq] at he hf
  subst he; subst hf; exact T[k, r, hr].smul_ne_rev (loopElem (hr := hr) i) D
private theorem base_mem_minSet_loopElem (i : Fin k) :
    (baseV : T[k, r, hr].V) ∈ T[k, r, hr].minSet (loopElem (hr := hr) i) := by
  let e₀ : (baseV : T[k, r, hr].V) ⟶ loopElem (hr := hr) i • baseV :=
    ⟨baseLoopDart (hr := hr) i, baseLoopDart_src i, baseLoopDart_tgt i⟩
  have hdist : T[k, r, hr].dist baseV (loopElem (hr := hr) i • baseV) = 1 :=
    T[k, r, hr].isTree.isAcyclic.dist_eq_length
      (TauCeti.SerreGraph.Path.isReduced_toPath T[k, r, hr].toSerreGraph e₀)
  have hpos := translationLength_pos_iff.mpr (isHyperbolic_loopElem (hr := hr) i)
  have hle := T[k, r, hr].translationLength_le (loopElem (hr := hr) i) baseV
  rw [mem_minSet_iff]; omega

private theorem minSet_loopElem_ne (hk : 2 ≤ k) :
    T[k, r, hr].minSet (loopElem (hr := hr) ⟨0, by omega⟩) ≠
      T[k, r, hr].minSet (loopElem (hr := hr) ⟨1, by omega⟩) := by
  intro heq
  set i₀ : Fin k := ⟨0, by omega⟩; set i₁ : Fin k := ⟨1, by omega⟩
  set γ₀ := loopElem (hr := hr) i₀; set γ₁ := loopElem (hr := hr) i₁
  set vb : T[k, r, hr].V := baseV
  set D₀ : T[k, r, hr].E := baseLoopDart (hr := hr) i₀
  set D₁ : T[k, r, hr].E := baseLoopDart (hr := hr) i₁
  set Du : T[k, r, hr].E := T[k, r, hr].rev (γ₀⁻¹ • D₀)
  have hsrcu : T[k, r, hr].src Du = vb := by
    rw [TauCeti.SerreGraph.src_rev, tgt_smul, baseLoopDart_tgt i₀, inv_smul_smul]
  have htgtu : T[k, r, hr].tgt Du = γ₀⁻¹ • vb := by
    rw [TauCeti.SerreGraph.tgt_rev, src_smul, baseLoopDart_src i₀]
  have hDu_proj : ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE Du).2 = false := by
    rw [bassSerreProj_rev_snd]
    have hsm : (𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE (γ₀⁻¹ • D₀) =
        (𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE D₀ := by
      rw [gtree_smul_dart]; exact 𝔸[k, r, hr].bassSerreProj_mapE_smul v₀[k] γ₀⁻¹ D₀
    rw [hsm, baseLoopDart_proj]; rfl
  have hne01 : γ₀ • vb ≠ γ₁ • vb := by
    rw [← baseLoopDart_tgt i₀, ← baseLoopDart_tgt i₁]
    exact tgt_ne_of_src_eq_of_ne T[k, r, hr].isTree
      ((baseLoopDart_src i₀).trans (baseLoopDart_src i₁).symm) fun h ↦ by
      have h01 := congrArg (fun d ↦ ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE d).1.val) h
      rw [baseLoopDart_proj, baseLoopDart_proj] at h01; exact Nat.zero_ne_one h01
  have hneu0 : γ₀⁻¹ • vb ≠ γ₀ • vb := by
    rw [← htgtu, ← baseLoopDart_tgt i₀]
    exact tgt_ne_of_src_eq_of_ne T[k, r, hr].isTree (hsrcu.trans (baseLoopDart_src i₀).symm)
      fun h ↦ Bool.false_ne_true (hDu_proj ▸ congrArg (fun d ↦
        ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE d).2) h |>.trans
          (by rw [baseLoopDart_proj]; rfl))
  have hneu1 : γ₀⁻¹ • vb ≠ γ₁ • vb := by
    rw [← htgtu, ← baseLoopDart_tgt i₁]
    exact tgt_ne_of_src_eq_of_ne T[k, r, hr].isTree (hsrcu.trans (baseLoopDart_src i₁).symm)
      fun h ↦ Bool.false_ne_true (hDu_proj ▸ congrArg (fun d ↦
        ((𝔸[k, r, hr].bassSerrePathProj v₀[k]).mapE d).2) h |>.trans
          (by rw [baseLoopDart_proj]; rfl))
  have hv₀_mem : vb ∈ T[k, r, hr].minSet γ₀ := base_mem_minSet_loopElem i₀
  have hw₀_mem : γ₀ • vb ∈ T[k, r, hr].minSet γ₀ := g_smul_mem_minSet_iff.mpr hv₀_mem
  have hw₁_mem : γ₁ • vb ∈ T[k, r, hr].minSet γ₀ :=
    heq ▸ g_smul_mem_minSet_iff.mpr (base_mem_minSet_loopElem i₁)
  have hu₀_mem : γ₀⁻¹ • vb ∈ T[k, r, hr].minSet γ₀ := by
    rw [← T[k, r, hr].minSet_inv γ₀] at hv₀_mem ⊢; exact g_smul_mem_minSet_iff.mpr hv₀_mem
  have hd0 : T[k, r, hr].dist vb (γ₀ • vb) = 1 := T[k, r, hr].isTree.isAcyclic.dist_eq_length
    (TauCeti.SerreGraph.Path.isReduced_toPath T[k, r, hr].toSerreGraph
      (⟨D₀, baseLoopDart_src i₀, baseLoopDart_tgt i₀⟩ : vb ⟶ γ₀ • vb))
  have hd1 : T[k, r, hr].dist vb (γ₁ • vb) = 1 := T[k, r, hr].isTree.isAcyclic.dist_eq_length
    (TauCeti.SerreGraph.Path.isReduced_toPath T[k, r, hr].toSerreGraph
      (⟨D₁, baseLoopDart_src i₁, baseLoopDart_tgt i₁⟩ : vb ⟶ γ₁ • vb))
  have hdu : T[k, r, hr].dist vb (γ₀⁻¹ • vb) = 1 := T[k, r, hr].isTree.isAcyclic.dist_eq_length
    (TauCeti.SerreGraph.Path.isReduced_toPath T[k, r, hr].toSerreGraph
      (⟨Du, hsrcu, htgtu⟩ : vb ⟶ γ₀⁻¹ • vb))
  let α := (isHyperbolic_loopElem (hr := hr) i₀).axisEquiv
  set m₀ := α.symm ⟨vb, hv₀_mem⟩; set m₁ := α.symm ⟨γ₀ • vb, hw₀_mem⟩
  set m₂ := α.symm ⟨γ₁ • vb, hw₁_mem⟩; set m₃ := α.symm ⟨γ₀⁻¹ • vb, hu₀_mem⟩
  have h1 : (m₀ - m₁).natAbs = 1 := by
    simpa [m₀, m₁, α, hd0] using ((isHyperbolic_loopElem (hr := hr) i₀).dist_axisEquiv m₀ m₁).symm
  have h2 : (m₀ - m₂).natAbs = 1 := by
    simpa [m₀, m₂, α, hd1] using ((isHyperbolic_loopElem (hr := hr) i₀).dist_axisEquiv m₀ m₂).symm
  have h3 : (m₀ - m₃).natAbs = 1 := by
    simpa [m₀, m₃, α, hdu] using ((isHyperbolic_loopElem (hr := hr) i₀).dist_axisEquiv m₀ m₃).symm
  have hm12 : m₁ ≠ m₂ := fun h ↦ hne01 (congrArg Subtype.val (α.symm.injective h))
  have hm31 : m₃ ≠ m₁ := fun h ↦ hneu0 (congrArg Subtype.val (α.symm.injective h))
  have hm32 : m₃ ≠ m₂ := fun h ↦ hneu1 (congrArg Subtype.val (α.symm.injective h))
  omega

private theorem path_isCommensurableConj_iff_isElliptic (hk : 2 ≤ k) (hr2 : 2 ≤ r)
    (H : Subgroup G[k, r, hr]) [H.FiniteIndex] (x : H) :
    Group.IsCommensurableConj H x ↔ T[k, r, hr].IsElliptic x.1 := by
  refine ⟨fun hcomm ↦ ?_, fun h_ell h ↦ ?_⟩
  · by_contra hnot
    have hx_hyp : T[k, r, hr].IsHyperbolic x.1 := by rwa [← not_isHyperbolic_iff, not_not] at hnot
    have hinv_H : ∀ h : H, h.1 • T[k, r, hr].minSet x.1 = T[k, r, hr].minSet x.1 := fun h ↦ by
      obtain ⟨a, b, ha, hb, heq⟩ := hcomm h
      have hcoe : (h.1 * x.1 * h.1⁻¹) ^ a = x.1 ^ b := by
        simpa only [Subgroup.coe_zpow, Subgroup.coe_mul, InvMemClass.coe_inv] using
          congrArg Subtype.val heq
      calc h.1 • T[k, r, hr].minSet x.1 = T[k, r, hr].minSet (h.1 * x.1 * h.1⁻¹) :=
            (T[k, r, hr].minSet_conj _ _).symm
        _ = T[k, r, hr].minSet ((h.1 * x.1 * h.1⁻¹) ^ a) :=
            ((isHyperbolic_conj_iff.mpr hx_hyp).minSet_zpow ha).symm
        _ = T[k, r, hr].minSet (x.1 ^ b) := by rw [hcoe]
        _ = T[k, r, hr].minSet x.1 := hx_hyp.minSet_zpow hb
    have hmin_eq : ∀ g : H, T[k, r, hr].IsHyperbolic g.1 →
        T[k, r, hr].minSet x.1 = T[k, r, hr].minSet g.1 := fun g hg ↦
      hg.eq_minSet_of_isometric_int (fun n v hv ↦ by
        have hmem : (g ^ n : H).1 • v ∈ T[k, r, hr].minSet x.1 := by
          rw [← hinv_H (g ^ n)]; exact Set.smul_mem_smul_set hv
        simpa only [Subgroup.coe_zpow] using hmem)
        hx_hyp.axisEquiv hx_hyp.dist_axisEquiv
    obtain ⟨n₀, hn₀, -, hg₀⟩ :=
      exists_pos_pow_mem_of_finiteIndex H (loopElem (hr := hr) ⟨0, by omega⟩)
    obtain ⟨n₁, hn₁, -, hg₁⟩ :=
      exists_pos_pow_mem_of_finiteIndex H (loopElem (hr := hr) ⟨1, by omega⟩)
    have h0 := hmin_eq ⟨_, hg₀⟩ (isHyperbolic_zpow_iff.mpr
      ⟨isHyperbolic_loopElem _, Int.natCast_ne_zero.mpr hn₀.ne'⟩)
    have h1 := hmin_eq ⟨_, hg₁⟩ (isHyperbolic_zpow_iff.mpr
      ⟨isHyperbolic_loopElem _, Int.natCast_ne_zero.mpr hn₁.ne'⟩)
    rw [(isHyperbolic_loopElem (hr := hr) ⟨0, by omega⟩).minSet_zpow
        (Int.natCast_ne_zero.mpr hn₀.ne')] at h0
    rw [(isHyperbolic_loopElem (hr := hr) ⟨1, by omega⟩).minSet_zpow
        (Int.natCast_ne_zero.mpr hn₁.ne')] at h1
    exact minSet_loopElem_ne hk (h0.symm.trans h1)
  · obtain ⟨v, hv⟩ := isElliptic_iff.mp h_ell
    obtain ⟨n, rfl⟩ := (mem_stabilizer_H_iff H v x).mp hv
    obtain ⟨a, b, ha, hb, heq⟩ := exists_common_zpow_hGen (by omega) hr2 H (h.1 • v) v
    refine ⟨a, b, ha, hb, ?_⟩
    calc (h * (hGen H v) ^ n * h⁻¹) ^ a
        = ((h * hGen H v * h⁻¹) ^ n) ^ a := by rw [← conj_zpow]
      _ = ((hGen H (h.1 • v)) ^ a) ^ n := by
          rw [hGen_conj (by omega) hr2 H h v, ← zpow_mul, mul_comm n a, zpow_mul]
      _ = ((hGen H v) ^ b) ^ n := by rw [heq]
      _ = ((hGen H v) ^ n) ^ b := by rw [← zpow_mul, mul_comm b n, zpow_mul]

end TreeHelpers

private theorem exists_odd_coord_two {k : ℕ} (hk : 1 ≤ k)
    (H : Subgroup G[k, 2, (by decide)]) [H.FiniteIndex] (x : H) :
    ∀ (d : ℕ) (v : T[k, 2, (by decide)].V) (m : ℤ),
      m ≠ 0 → m.natAbs ≤ d → x = (hGen H v) ^ m →
      ∃ (u : T[k, 2, (by decide)].V) (m₀ : ℤ), ¬ (2 : ℤ) ∣ m₀ ∧ x = (hGen H u) ^ m₀ := by
  intro d; induction d using Nat.strongRecOn with | ind d ih =>
  intro v m hm hle hx
  by_cases h2 : (2 : ℤ) ∣ m
  · obtain ⟨m', rfl⟩ := h2
    have hlt : m'.natAbs < d := by
      have hnat : (2 * m').natAbs = 2 * m'.natAbs := by rw [Int.natAbs_mul]; rfl
      have : m' ≠ 0 := fun h ↦ hm (by simp [h]); omega
    obtain ⟨D, hsrc, hD⟩ := exists_descending_dart (r := 2) (hr := by decide) hk v
    have hd := hGen_tgt_of_descending hk (by decide : (2 : ℤ) ≤ 2) H D hD; rw [hsrc] at hd
    exact ih m'.natAbs hlt _ m' (fun h ↦ hm (by simp [h])) le_rfl (by rw [hx, hd, ← zpow_mul])
  · exact ⟨v, m, h2, hx⟩
private theorem path_not_hasUniqueSquareRootElliptic_two {k : ℕ} (hk : 2 ≤ k)
    (H : Subgroup G[k, 2, (by decide)]) [H.FiniteIndex] :
    ¬ Group.HasUniqueSquareRootElliptic H := by
  rintro ⟨x, hx1, hcomm, y, -, hyu⟩
  obtain ⟨v, hv⟩ := isElliptic_iff.mp
    ((path_isCommensurableConj_iff_isElliptic hk (by decide) H x).mp hcomm)
  obtain ⟨m, hxm⟩ := (mem_stabilizer_H_iff H v x).mp hv
  obtain ⟨u, m₀, hodd, hxu⟩ := exists_odd_coord_two (by omega) H x m.natAbs v m
    (fun h ↦ hx1 (by rw [hxm, h, zpow_zero])) le_rfl hxm
  obtain ⟨D₀, D₁, hsrc0, hsrc1, hDne, hD0, hD1⟩ :=
    exists_two_ascending_darts (r := 2) (hr := by decide) hk u
  have hgen0 : hGen H u = (hGen H (T[k, 2, (by decide)].tgt D₀)) ^ (2 : ℤ) :=
    hsrc0 ▸ hGen_src_of_ascending (by omega) (by decide) H D₀ hD0
  have hgen1 : hGen H u = (hGen H (T[k, 2, (by decide)].tgt D₁)) ^ (2 : ℤ) :=
    hsrc1 ▸ hGen_src_of_ascending (by omega) (by decide) H D₁ hD1
  let y₀ : H := (hGen H (T[k, 2, (by decide)].tgt D₀)) ^ m₀
  let y₁ : H := (hGen H (T[k, 2, (by decide)].tgt D₁)) ^ m₀
  have hy0_sq : y₀ ^ 2 = x := by
    rw [hxu, hgen0, ← zpow_natCast y₀ 2, ← zpow_mul, ← zpow_mul,
      show m₀ * (2 : ℕ) = 2 * m₀ by omega]
  have hy1_sq : y₁ ^ 2 = x := by
    rw [hxu, hgen1, ← zpow_natCast y₁ 2, ← zpow_mul, ← zpow_mul,
      show m₀ * (2 : ℕ) = 2 * m₀ by omega]
  have hy01 : y₀ = y₁ := (hyu y₀ hy0_sq).trans (hyu y₁ hy1_sq).symm
  let e₀ : T[k, 2, (by decide)].tgt D₀ ⟶ u :=
    ⟨T[k, 2, (by decide)].rev D₀, src_rev _ D₀, by rw [tgt_rev, hsrc0]⟩
  let e₁ : u ⟶ T[k, 2, (by decide)].tgt D₁ := ⟨D₁, hsrc1, rfl⟩
  have hred : TauCeti.SerreGraph.Path.IsReduced T[k, 2, (by decide)].toSerreGraph
      ((Quiver.Path.nil.cons e₀).cons e₁) :=
    (TauCeti.SerreGraph.Path.isReduced_cons_cons _ _ _ _).mpr
      ⟨TauCeti.SerreGraph.Path.isReduced_toPath _ e₀, fun h ↦ hDne <| by
        have : D₁ = T[k, 2, (by decide)].rev (T[k, 2, (by decide)].rev D₀) := h
        rw [rev_rev] at this; exact this.symm⟩
  have hfix_u : y₀.1 • u = u := by
    have h0 := (mem_stabilizer_H_iff H (T[k, 2, (by decide)].tgt D₀) y₀).mpr ⟨m₀, rfl⟩
    have h1 := (mem_stabilizer_H_iff H (T[k, 2, (by decide)].tgt D₁) y₀).mpr ⟨m₀, hy01⟩
    have hu := (TauCeti.SerreGraph.isConvex_iff.mp (T[k, 2, (by decide)].isConvex_fixedBy y₀.1))
      _ (MulAction.mem_fixedBy.mpr h0) _ (MulAction.mem_fixedBy.mpr h1) _ hred e₁.1 (by simp)
    rw [show T[k, 2, (by decide)].src e₁.1 = u from hsrc1] at hu; exact MulAction.mem_fixedBy.mp hu
  obtain ⟨s, hs⟩ := (mem_stabilizer_H_iff H u y₀).mp hfix_u
  refine hodd ⟨s, hGen_zpow_injective H u ?_⟩
  calc (hGen H u) ^ m₀ = x := hxu.symm
    _ = y₀ ^ 2 := hy0_sq.symm
    _ = ((hGen H u) ^ s) ^ (2 : ℤ) := by rw [hs, ← zpow_natCast]; rfl
    _ = (hGen H u) ^ (2 * s) := by rw [← zpow_mul, mul_comm s 2]
private def EvenTwoVal (b : ℤ) : Prop :=
  ∃ (t : ℕ) (m : ℤ), ¬ (2 : ℤ) ∣ m ∧ b = (4 : ℤ) ^ t * m
private theorem path_hasUniqueSquareRootElliptic_four {k : ℕ} (hk : 2 ≤ k)
    (H : Subgroup G[k, 4, (by decide)]) [H.FiniteIndex] : Group.HasUniqueSquareRootElliptic H := by
  have hr4 : (4 : ℤ) ≠ 0 := by decide
  set vb : T[k, 4, hr4].V := baseV; let y₀ : H := hGen H vb; let x : H := y₀ ^ 2
  have hx1 : x ≠ 1 := fun h ↦ (by decide : (2 : ℤ) ≠ 0) (hGen_zpow_injective H vb (by
    change (hGen H vb) ^ (2 : ℤ) = (hGen H vb) ^ (0 : ℤ)
    rw [zpow_zero]; exact (zpow_natCast (hGen H vb) 2).trans h))
  have hfix_x_v0 : x.1 • vb = vb :=
    (mem_stabilizer_H_iff H vb x).mpr ⟨2, (zpow_natCast (hGen H vb) 2).symm⟩
  refine ⟨x, hx1, (path_isCommensurableConj_iff_isElliptic hk (by decide) H x).mpr
    (isElliptic_iff.mpr ⟨vb, hfix_x_v0⟩), y₀, rfl, fun z hz ↦ ?_⟩
  have hz2_fix : (z.1 ^ (2 : ℤ)) • vb = vb := by
    have hcoe : z.1 ^ (2 : ℤ) = x.1 :=
      (zpow_natCast z.1 2).trans ((Subgroup.coe_pow H z 2).symm.trans (congrArg Subtype.val hz))
    rw [hcoe, hfix_x_v0]
  obtain ⟨u, hu⟩ := isElliptic_iff.mp
    ((isElliptic_zpow_iff.mp (isElliptic_iff.mpr ⟨vb, hz2_fix⟩)).resolve_right
      (by decide))
  have hfix_x_u : x.1 • u = u := by
    have h1 : x = z * z := by rw [← sq, hz]
    rw [(congrArg Subtype.val h1).trans (Subgroup.coe_mul _ z z), mul_smul, hu, hu]
  have hwalk : ∀ {w : T[k, 4, hr4].V} (Q : T[k, 4, hr4].Path vb w),
      (∀ e : T[k, 4, hr4].E, e ∈ TauCeti.SerreGraph.Path.darts T[k, 4, hr4].toSerreGraph Q →
        x.1 • T[k, 4, hr4].tgt e = T[k, 4, hr4].tgt e) →
      ∃ b : ℤ, EvenTwoVal b ∧ y₀ = (hGen H w) ^ b := by
    intro w Q; induction Q with
    | nil => intro _; exact ⟨1, ⟨0, 1, by decide, by norm_num⟩, (zpow_one y₀).symm⟩
    | @cons w₁ w₂ Q' e ih =>
      intro hQ
      obtain ⟨b, ⟨t, m, hodd, rfl⟩, hy_w1⟩ := ih fun d hd ↦
        hQ d (by rw [TauCeti.SerreGraph.Path.darts_cons]; exact List.mem_append_left _ hd)
      have hx_w2 : x.1 • w₂ = w₂ := by
        have hfix := hQ e.1 (by
          rw [TauCeti.SerreGraph.Path.darts_cons]
          exact List.mem_append_right _ (List.mem_singleton_self _))
        rwa [e.2.2] at hfix
      cases hdir : ((𝔸[k, 4, hr4].bassSerrePathProj v₀[k]).mapE e.1).2
      · have hd := hGen_tgt_of_descending (by omega) (by decide) H e.1 hdir; rw [e.2.1, e.2.2] at hd
        obtain ⟨n', hn'⟩ := (mem_stabilizer_H_iff H w₂ x).mp hx_w2
        have h2b : 2 * ((4 : ℤ) ^ t * m) = 4 * n' := hGen_zpow_injective H w₁ (by
          calc (hGen H w₁) ^ (2 * ((4 : ℤ) ^ t * m))
              = ((hGen H w₁) ^ ((4 : ℤ) ^ t * m)) ^ (2 : ℤ) := by rw [← zpow_mul, mul_comm]
            _ = x := by rw [← hy_w1]; exact zpow_natCast y₀ 2
            _ = (hGen H w₁) ^ (4 * n') := by rw [hn', hd, ← zpow_mul])
        cases t with
        | zero => simp only [pow_zero, one_mul] at h2b; exact (hodd ⟨n', by omega⟩).elim
        | succ t' => exact ⟨(4 : ℤ) ^ t' * m, ⟨t', m, hodd, rfl⟩, by
            rw [hy_w1, hd, ← zpow_mul, pow_succ', mul_assoc]⟩
      · have hd := hGen_src_of_ascending (by omega) (by decide) H e.1 hdir; rw [e.2.1, e.2.2] at hd
        exact ⟨4 * ((4 : ℤ) ^ t * m), ⟨t + 1, m, hodd, by rw [pow_succ', mul_assoc]⟩,
          by rw [hy_w1, hd, ← zpow_mul]⟩
  obtain ⟨b, -, hy_u⟩ := hwalk (T[k, 4, hr4].isTree.reducedPath vb u) fun e he ↦
    MulAction.mem_fixedBy.mp ((T[k, 4, hr4].isConvex_fixedBy x.1).tgt_mem
      (MulAction.mem_fixedBy.mpr hfix_x_v0) (MulAction.mem_fixedBy.mpr hfix_x_u)
      (T[k, 4, hr4].isTree.reducedPath_isReduced vb u) he)
  obtain ⟨c, hz_u⟩ := (mem_stabilizer_H_iff H u z).mp hu
  have hcb : 2 * c = 2 * b := hGen_zpow_injective H u (by
    calc (hGen H u) ^ (2 * c) = ((hGen H u) ^ c) ^ (2 : ℤ) := by rw [← zpow_mul, mul_comm]
      _ = z ^ 2 := by rw [← hz_u]; exact zpow_natCast z 2
      _ = ((hGen H u) ^ b) ^ (2 : ℤ) := by rw [hz, ← hy_u]; exact (zpow_natCast y₀ 2).symm
      _ = (hGen H u) ^ (2 * b) := by rw [← zpow_mul, mul_comm])
  rw [hz_u, hy_u, show c = b by omega]

private noncomputable def pathSubgroupIso {k : ℕ} {r : ℤ} {hr : r ≠ 0}
    (H : Subgroup (AscendingGBS k r hr)) :
    H.comap (pathEquiv k r hr).toMonoidHom ≃* H :=
  ((pathEquiv k r hr).subgroupMap _).trans (MulEquiv.subgroupCongr
    (Subgroup.map_comap_eq_self_of_surjective (pathEquiv k r hr).surjective H))

/-- **Algebraic Characterization of Ellipticity**: in any finite-index subgroup `H` of
`AscendingGBS k r hr` (`2 ≤ k`, `2 ≤ r`), an element `x : H` satisfies `Group.IsCommensurableConj`
if and only if it acts elliptically on `AscendingGBS.bassSerreGTree k r hr`. -/
theorem isCommensurableConj_iff_isElliptic {k : ℕ} {r : ℤ} {hr : r ≠ 0}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (H : Subgroup (AscendingGBS k r hr)) [H.FiniteIndex] (x : H) :
    Group.IsCommensurableConj H x ↔
      (bassSerreGTree k r hr).IsElliptic (x : AscendingGBS k r hr) := by
  let iso := pathSubgroupIso H
  let x' := iso.symm x
  have hx'_coe : x'.1 = (pathEquiv k r hr).symm x.1 := (pathEquiv k r hr).injective (by
    have h1 : pathEquiv k r hr x'.1 = (iso x').1 := rfl
    rw [h1, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
  have h1 : Group.IsCommensurableConj H x ↔ Group.IsCommensurableConj _ x' := by
    have := iso.isCommensurableConj_iff x'; rwa [MulEquiv.apply_symm_apply] at this
  rw [h1, path_isCommensurableConj_iff_isElliptic hk hr2 _ x', hx'_coe,
    ← isElliptic_bassSerreGTree_iff]

/-- **Square-Root Dichotomy ($r = 2$)**: no finite-index subgroup `H` of `AscendingGBS k 2 _`
(`2 ≤ k`) contains a nontrivial `Group.IsCommensurableConj` element with a unique square root. -/
theorem not_hasUniqueSquareRootElliptic_two {k : ℕ} (hk : 2 ≤ k)
    (H : Subgroup (AscendingGBS k 2 (by decide))) [H.FiniteIndex] :
    ¬ Group.HasUniqueSquareRootElliptic H := by
  rw [← (pathSubgroupIso H).hasUniqueSquareRootElliptic_iff]
  exact path_not_hasUniqueSquareRootElliptic_two hk _

/-- **Square-Root Dichotomy ($r = 4$)**: every finite-index subgroup `H` of `AscendingGBS k 4 _`
(`2 ≤ k`) contains a nontrivial `Group.IsCommensurableConj` element with a unique square root. -/
theorem hasUniqueSquareRootElliptic_four {k : ℕ} (hk : 2 ≤ k)
    (H : Subgroup (AscendingGBS k 4 (by decide))) [H.FiniteIndex] :
    Group.HasUniqueSquareRootElliptic H := by
  rw [← (pathSubgroupIso H).hasUniqueSquareRootElliptic_iff]
  exact path_hasUniqueSquareRootElliptic_four hk _

end BassSerreAnalysis

end AscendingGBS

/-! ### Part 5: Main incommensurability theorems -/

/-- **Incommensurability of Ascending Multi-Loop GBS Groups ($r = 2$ vs $r = 4$)**: for any
`2 ≤ k₁` and `2 ≤ k₂`, the ascending multi-loop GBS groups `AscendingGBS k₁ 2 _` and
`AscendingGBS k₂ 4 _` are not abstractly commensurable. -/
theorem not_isAbstractlyCommensurable_ascendingGBS_two_four {k₁ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    ¬ Group.IsAbstractlyCommensurable
        (AscendingGBS k₁ 2 (by decide)) (AscendingGBS k₂ 4 (by decide)) := by
  intro h
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := Group.isAbstractlyCommensurable_iff.mp h
  exact AscendingGBS.not_hasUniqueSquareRootElliptic_two hk₁ H₁
    (e.hasUniqueSquareRootElliptic_iff.mpr (AscendingGBS.hasUniqueSquareRootElliptic_four hk₂ H₂))

/-- **Incommensurability of $\mathrm{BS}(2, 4)$ and $\mathrm{BS}(4, 16)$**: the Baumslag–Solitar
groups `BaumslagSolitar 2 4` and `BaumslagSolitar 4 16` are not abstractly commensurable. -/
theorem not_isAbstractlyCommensurable_two_four_four_sixteen :
    ¬ Group.IsAbstractlyCommensurable (BaumslagSolitar 2 4) (BaumslagSolitar 4 16) := fun h ↦
  not_isAbstractlyCommensurable_ascendingGBS_two_four (by decide) (by decide)
    (isAbstractlyCommensurable_two_four_ascendingGBS.symm.trans
      (h.trans isAbstractlyCommensurable_four_sixteen_ascendingGBS))

end BaumslagSolitar
