module

public import PaperLib.Dynamics.ReactionNetwork.Kinetics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Species Reaction Networks, Arrow Diagrams, and MST Sufficiency

Reusable theory for one-species chemical reaction networks, embedded one-species
projections, arrow diagrams, and the sufficiency direction of the **Meshkat–Shiu–Torres (MST)
theorem** for rank-one mass-action networks with stable absolute concentration robustness (ACR):

1. **Arrow signs and MST patterns**: `Dynamics.ArrowSign`, `Dynamics.ArrowDiagram`,
   `Dynamics.oneSpeciesReactants`, `Dynamics.oneSpeciesOrderEmb`, `Dynamics.arrowSignAt`,
   `Dynamics.oneSpeciesArrowDiagram`, `Dynamics.ArrowDiagram.HasMstPattern`, and
   `Dynamics.ArrowDiagram.hasMstPattern_iff`.
2. **Projected one-species subnetworks**: `ReactionNetwork.projOneSpeciesReactions`,
   `ReactionNetwork.oneSpeciesSubnetwork`, `ReactionNetwork.arrowDiagramAt`, and
   `ReactionNetwork.ReactantsAgreeOutside`.
3. **Rank-one factorization and MST sufficiency**:
   `ReactionNetwork.oneSpeciesCoeff`, `ReactionNetwork.speciesRate_factor_of_rank_one`,
   `ReactionNetwork.hasStableACR_of_hasMstPattern`, and
   `ReactionNetwork.exists_posEquilibria_of_hasMstPattern`.

## Main declarations

- `Dynamics.ArrowSign`, `Dynamics.ArrowDiagram`, `Dynamics.ArrowDiagram.HasMstPattern`,
  `Dynamics.ArrowDiagram.hasMstPattern_iff`
- `Dynamics.oneSpeciesReactants`, `Dynamics.oneSpeciesOrderEmb`, `Dynamics.arrowSignAt`,
  `Dynamics.oneSpeciesArrowDiagram`
- `Dynamics.ReactionNetwork.projOneSpeciesReactions`,
  `Dynamics.ReactionNetwork.oneSpeciesSubnetwork`,
  `Dynamics.ReactionNetwork.arrowDiagramAt`, `Dynamics.ReactionNetwork.ReactantsAgreeOutside`
- `Dynamics.ReactionNetwork.oneSpeciesCoeff`,
  `Dynamics.ReactionNetwork.speciesRate_factor_of_rank_one`,
  `Dynamics.ReactionNetwork.hasStableACR_of_hasMstPattern`,
  `Dynamics.ReactionNetwork.exists_posEquilibria_of_hasMstPattern`
-/

@[expose] public section

open Finset Function

namespace Dynamics

/-! ### 1. Arrow Signs, One-Species Arrow Diagrams, and MST Patterns -/

/-- Direction label at a reactant complex of a one-species network: `.right` (`→`),
`.left` (`←`), or `.both` (`↔`). -/
inductive ArrowSign : Type
  | right
  | left
  | both
  deriving DecidableEq, Repr

/-- Arrow diagram of length `p` assigning an `ArrowSign` to each sorted reactant complex. -/
abbrev ArrowDiagram (p : ℕ) : Type := Fin p → ArrowSign

section ArrowDiagrams

/-- Distinct reactant stoichiometric coefficients appearing in a one-species reaction set `R`. -/
def oneSpeciesReactants (R : Finset (ℕ × ℕ)) : Finset ℕ := R.image Prod.fst

theorem oneSpeciesReactants_def (R : Finset (ℕ × ℕ)) :
    oneSpeciesReactants R = R.image Prod.fst := rfl

@[simp, grind =]
theorem mem_oneSpeciesReactants_iff {R : Finset (ℕ × ℕ)} {a : ℕ} :
    a ∈ oneSpeciesReactants R ↔ ∃ b : ℕ, (a, b) ∈ R := by
  simp only [oneSpeciesReactants, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨_, b, hab, h⟩ ↦ ⟨b, h ▸ hab⟩, fun ⟨b, hab⟩ ↦ ⟨a, b, hab, rfl⟩⟩

/-- Strictly increasing enumeration `a₀ < a₁ < ⋯ < a_{p-1}` of `oneSpeciesReactants R`. -/
def oneSpeciesOrderEmb (R : Finset (ℕ × ℕ)) :
    Fin (oneSpeciesReactants R).card ↪o ℕ :=
  (oneSpeciesReactants R).orderEmbOfFin rfl

theorem oneSpeciesOrderEmb_def (R : Finset (ℕ × ℕ)) :
    oneSpeciesOrderEmb R = (oneSpeciesReactants R).orderEmbOfFin rfl := rfl

theorem oneSpeciesOrderEmb_mem (R : Finset (ℕ × ℕ))
    (j : Fin (oneSpeciesReactants R).card) :
    oneSpeciesOrderEmb R j ∈ oneSpeciesReactants R :=
  Finset.orderEmbOfFin_mem (oneSpeciesReactants R) rfl j

theorem oneSpeciesOrderEmb_strictMono (R : Finset (ℕ × ℕ)) :
    StrictMono (oneSpeciesOrderEmb R) :=
  (oneSpeciesOrderEmb R).strictMono

/-- Arrow sign of a one-species reaction set `R` at reactant value `a`. -/
def arrowSignAt (R : Finset (ℕ × ℕ)) (a : ℕ) : ArrowSign :=
  if ∀ p ∈ R, p.1 = a → a < p.2 then .right
  else if ∀ p ∈ R, p.1 = a → p.2 < a then .left
  else .both

theorem arrowSignAt_def (R : Finset (ℕ × ℕ)) (a : ℕ) :
    arrowSignAt R a =
      if ∀ p ∈ R, p.1 = a → a < p.2 then .right
      else if ∀ p ∈ R, p.1 = a → p.2 < a then .left
      else .both := rfl

theorem arrowSignAt_eq_right_iff (R : Finset (ℕ × ℕ)) (a : ℕ) :
    arrowSignAt R a = .right ↔ ∀ p ∈ R, p.1 = a → a < p.2 := by
  rw [arrowSignAt_def]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

theorem arrowSignAt_eq_left_iff {R : Finset (ℕ × ℕ)} (_hloop : ∀ p ∈ R, p.1 ≠ p.2)
    {a : ℕ} (ha : a ∈ oneSpeciesReactants R) :
    arrowSignAt R a = .left ↔ ∀ p ∈ R, p.1 = a → p.2 < a := by
  rw [arrowSignAt_def]
  obtain ⟨b, hab⟩ := mem_oneSpeciesReactants_iff.mp ha
  split_ifs with h1 h2
  · refine iff_of_false (by decide) fun hlt ↦ ?_
    exact absurd (h1 (a, b) hab rfl) (not_lt_of_gt (hlt (a, b) hab rfl))
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

theorem arrowSignAt_eq_both_iff {R : Finset (ℕ × ℕ)} (hloop : ∀ p ∈ R, p.1 ≠ p.2) (a : ℕ) :
    arrowSignAt R a = .both ↔
      (∃ p ∈ R, p.1 = a ∧ a < p.2) ∧ (∃ p ∈ R, p.1 = a ∧ p.2 < a) := by
  rw [arrowSignAt_def]
  split_ifs with h1 h2
  · refine iff_of_false (by decide) ?_
    rintro ⟨_, ⟨p, hp, hpa, hlt⟩⟩
    exact absurd (h1 p hp hpa) (not_lt_of_gt hlt)
  · refine iff_of_false (by decide) ?_
    rintro ⟨⟨p, hp, hpa, hlt⟩, _⟩
    exact absurd (h2 p hp hpa) (not_lt_of_gt hlt)
  · push Not at h1 h2
    obtain ⟨p, hp, hpa, hp_le⟩ := h2
    obtain ⟨q, hq, hqa, hq_le⟩ := h1
    exact iff_of_true rfl ⟨⟨p, hp, hpa, lt_of_le_of_ne hp_le (hpa ▸ hloop p hp)⟩,
      ⟨q, hq, hqa, lt_of_le_of_ne hq_le (hqa ▸ hloop q hq).symm⟩⟩

theorem exists_right_of_arrowSignAt_eq_right {R : Finset (ℕ × ℕ)} {a : ℕ}
    (ha : a ∈ oneSpeciesReactants R) (hs : arrowSignAt R a = .right) :
    ∃ p ∈ R, p.1 = a ∧ a < p.2 := by
  obtain ⟨b, hab⟩ := mem_oneSpeciesReactants_iff.mp ha
  exact ⟨(a, b), hab, rfl, (arrowSignAt_eq_right_iff R a).mp hs (a, b) hab rfl⟩

theorem exists_left_of_arrowSignAt_eq_left {R : Finset (ℕ × ℕ)}
    (hloop : ∀ p ∈ R, p.1 ≠ p.2) {a : ℕ}
    (ha : a ∈ oneSpeciesReactants R) (hs : arrowSignAt R a = .left) :
    ∃ p ∈ R, p.1 = a ∧ p.2 < a := by
  obtain ⟨b, hab⟩ := mem_oneSpeciesReactants_iff.mp ha
  exact ⟨(a, b), hab, rfl, (arrowSignAt_eq_left_iff hloop ha).mp hs (a, b) hab rfl⟩

/-- Arrow diagram of a one-species reaction set `R`. -/
def oneSpeciesArrowDiagram (R : Finset (ℕ × ℕ)) :
    ArrowDiagram (oneSpeciesReactants R).card :=
  fun j ↦ arrowSignAt R (oneSpeciesOrderEmb R j)

theorem oneSpeciesArrowDiagram_def (R : Finset (ℕ × ℕ)) :
    oneSpeciesArrowDiagram R = fun j ↦ arrowSignAt R (oneSpeciesOrderEmb R j) := rfl

@[simp, grind =]
theorem oneSpeciesArrowDiagram_apply (R : Finset (ℕ × ℕ))
    (j : Fin (oneSpeciesReactants R).card) :
    oneSpeciesArrowDiagram R j = arrowSignAt R (oneSpeciesOrderEmb R j) := rfl

/-- An arrow diagram `ρ : ArrowDiagram p` satisfies the Meshkat–Shiu–Torres (MST) pattern if
`2 ≤ p` and `ρ` has one of the four forms `(↔, ←, …, ←)`, `(→, …, →, ↔)`,
`(→, …, →, ↔, ←, …, ←)`, or `(→, …, →, ←, …, ←)`. -/
def ArrowDiagram.HasMstPattern {p : ℕ} (ρ : ArrowDiagram p) : Prop :=
  2 ≤ p ∧ ∃ k : Fin p,
    (k.1 = 0 ∧ ρ k = .both ∧ ∀ j : Fin p, 0 < j.1 → ρ j = .left) ∨
    (k.1 + 1 = p ∧ ρ k = .both ∧ ∀ j : Fin p, j.1 < k.1 → ρ j = .right) ∨
    (0 < k.1 ∧ k.1 + 1 < p ∧ ρ k = .both ∧
      (∀ j : Fin p, j.1 < k.1 → ρ j = .right) ∧
      (∀ j : Fin p, k.1 < j.1 → ρ j = .left)) ∨
    (k.1 + 1 < p ∧ (∀ j : Fin p, j.1 ≤ k.1 → ρ j = .right) ∧
      (∀ j : Fin p, k.1 < j.1 → ρ j = .left))

theorem ArrowDiagram.hasMstPattern_def {p : ℕ} (ρ : ArrowDiagram p) :
    ArrowDiagram.HasMstPattern ρ =
      (2 ≤ p ∧ ∃ k : Fin p,
        (k.1 = 0 ∧ ρ k = .both ∧ ∀ j : Fin p, 0 < j.1 → ρ j = .left) ∨
        (k.1 + 1 = p ∧ ρ k = .both ∧ ∀ j : Fin p, j.1 < k.1 → ρ j = .right) ∨
        (0 < k.1 ∧ k.1 + 1 < p ∧ ρ k = .both ∧
          (∀ j : Fin p, j.1 < k.1 → ρ j = .right) ∧
          (∀ j : Fin p, k.1 < j.1 → ρ j = .left)) ∨
        (k.1 + 1 < p ∧ (∀ j : Fin p, j.1 ≤ k.1 → ρ j = .right) ∧
          (∀ j : Fin p, k.1 < j.1 → ρ j = .left))) := rfl

/-- Combinatorial characterization of the MST pattern by non-constancy and monotonicity. -/
theorem ArrowDiagram.hasMstPattern_iff {p : ℕ} (ρ : ArrowDiagram p) :
    ArrowDiagram.HasMstPattern ρ ↔
      2 ≤ p ∧ (∃ j : Fin p, ρ j ≠ .right) ∧ (∃ j : Fin p, ρ j ≠ .left) ∧
        ∀ s t : Fin p, s < t →
          ¬ ((ρ s = .left ∨ ρ s = .both) ∧ (ρ t = .right ∨ ρ t = .both)) := by
  classical
  constructor
  · rintro ⟨hp, k, hk | hk | hk | hk⟩
    · rcases hk with ⟨_, hkb, hleft⟩
      refine ⟨hp, ⟨k, by simp [hkb]⟩, ⟨k, by simp [hkb]⟩, fun s t hst ⟨_, ht⟩ ↦ ?_⟩
      have htl := hleft t (by omega); rcases ht with h | h <;> simp [htl] at h
    · rcases hk with ⟨_, hkb, hright⟩
      refine ⟨hp, ⟨k, by simp [hkb]⟩, ⟨k, by simp [hkb]⟩, fun s t hst ⟨hs, _⟩ ↦ ?_⟩
      have hsr := hright s (by omega); rcases hs with h | h <;> simp [hsr] at h
    · rcases hk with ⟨_, _, hkb, hright, hleft⟩
      refine ⟨hp, ⟨k, by simp [hkb]⟩, ⟨k, by simp [hkb]⟩, fun s t hst ⟨hs, ht⟩ ↦ ?_⟩
      by_cases hsk : s.1 < k.1
      · have hsr := hright s hsk; rcases hs with h | h <;> simp [hsr] at h
      · have htl := hleft t (by omega); rcases ht with h | h <;> simp [htl] at h
    · rcases hk with ⟨hkp, hright, hleft⟩
      refine ⟨hp, ⟨⟨k.1 + 1, hkp⟩, by simp [hleft ⟨k.1 + 1, hkp⟩ (by simp)]⟩,
        ⟨k, by simp [hright k le_rfl]⟩, fun s t hst ⟨hs, ht⟩ ↦ ?_⟩
      by_cases hsk : s.1 ≤ k.1
      · have hsr := hright s hsk; rcases hs with h | h <;> simp [hsr] at h
      · have htl := hleft t (by omega); rcases ht with h | h <;> simp [htl] at h
  · rintro ⟨hp, hnr, hnl, hmono⟩
    refine ⟨hp, ?_⟩
    by_cases hboth : ∃ k : Fin p, ρ k = .both
    · obtain ⟨k, hk⟩ := hboth
      have hright : ∀ j : Fin p, j.1 < k.1 → ρ j = .right := fun j hjk ↦ by
        cases hj : ρ j with
        | right => rfl
        | left => exact False.elim (hmono j k hjk ⟨Or.inl hj, Or.inr hk⟩)
        | both => exact False.elim (hmono j k hjk ⟨Or.inr hj, Or.inr hk⟩)
      have hleft : ∀ j : Fin p, k.1 < j.1 → ρ j = .left := fun j hkj ↦ by
        cases hj : ρ j with
        | right => exact False.elim (hmono k j hkj ⟨Or.inr hk, Or.inl hj⟩)
        | left => rfl
        | both => exact False.elim (hmono k j hkj ⟨Or.inr hk, Or.inr hj⟩)
      by_cases hk0 : k.1 = 0
      · exact ⟨k, Or.inl ⟨hk0, hk, fun j hj ↦ hleft j (by omega)⟩⟩
      · by_cases hkp : k.1 + 1 = p
        · exact ⟨k, Or.inr (Or.inl ⟨hkp, hk, hright⟩)⟩
        · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hk0,
            by omega, hk, hright, hleft⟩))⟩
    · push Not at hboth
      let SR : Finset (Fin p) := Finset.univ.filter fun j ↦ ρ j = .right
      have hSR_ne : SR.Nonempty := by
        obtain ⟨j, hj⟩ := hnl
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        cases hj' : ρ j with
        | right => rfl
        | left => exact False.elim (hj hj')
        | both => exact False.elim (hboth j hj')
      let k := SR.max' hSR_ne
      have hk_r : ρ k = .right := (Finset.mem_filter.mp (SR.max'_mem hSR_ne)).2
      obtain ⟨m, hm_nr⟩ := hnr
      have hm_l : ρ m = .left := by
        cases hm : ρ m with
        | right => exact False.elim (hm_nr hm)
        | left => rfl
        | both => exact False.elim (hboth m hm)
      have hkm : k < m := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hmk | hmk
        · exact hmono m k hmk ⟨Or.inl hm_l, Or.inl hk_r⟩
        · subst hmk; simp [hk_r] at hm_l
      refine ⟨k, Or.inr (Or.inr (Or.inr ⟨by omega, fun j hjk ↦ ?_, fun j hkj ↦ ?_⟩))⟩
      · cases hj : ρ j with
        | right => rfl
        | left =>
          rcases lt_or_eq_of_le hjk with hlt | heq
          · exact False.elim (hmono j k hlt ⟨Or.inl hj, Or.inl hk_r⟩)
          · have hkj : j = k := Fin.ext heq; subst hkj; simp [hk_r] at hj
        | both => exact False.elim (hboth j hj)
      · cases hj : ρ j with
        | right => exact False.elim (by
            have := SR.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩); omega)
        | left => rfl
        | both => exact False.elim (hboth j hj)

end ArrowDiagrams

/-! ### 2. Projected One-Species Subnetworks and Reactant Agreement -/

namespace ReactionNetwork

section OneSpeciesProjection
variable {S : Type*} (N : ReactionNetwork S)

/-- Projected one-species reaction set at species `i₀`, obtained by projecting endpoints to `i₀`
and discarding trivial loops `r.1 i₀ = r.2 i₀`. -/
noncomputable def projOneSpeciesReactions (i₀ : S) : Finset (ℕ × ℕ) :=
  (@Finset.filter ((S → ℕ) × (S → ℕ)) (fun r ↦ r.1 i₀ ≠ r.2 i₀)
    (Classical.decPred _) N.reactions).image fun r ↦ (r.1 i₀, r.2 i₀)

theorem projOneSpeciesReactions_def (i₀ : S) :
    N.projOneSpeciesReactions i₀ =
      (@Finset.filter ((S → ℕ) × (S → ℕ)) (fun r ↦ r.1 i₀ ≠ r.2 i₀)
        (Classical.decPred _) N.reactions).image fun r ↦ (r.1 i₀, r.2 i₀) := rfl

@[simp, grind =]
theorem mem_projOneSpeciesReactions_iff (i₀ : S) {p : ℕ × ℕ} :
    p ∈ N.projOneSpeciesReactions i₀ ↔
      ∃ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀ ∧ r.1 i₀ = p.1 ∧ r.2 i₀ = p.2 := by
  classical
  simp only [projOneSpeciesReactions, Finset.mem_image, Finset.mem_filter, Prod.ext_iff]
  exact ⟨fun ⟨r, ⟨hr, hne⟩, h1, h2⟩ ↦ ⟨r, hr, hne, h1, h2⟩,
    fun ⟨r, hr, hne, h1, h2⟩ ↦ ⟨r, ⟨hr, hne⟩, h1, h2⟩⟩

theorem ne_of_mem_projOneSpeciesReactions {i₀ : S} {p : ℕ × ℕ}
    (hp : p ∈ N.projOneSpeciesReactions i₀) : p.1 ≠ p.2 := by
  obtain ⟨_, _, hne, h1, h2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp
  rwa [← h1, ← h2]

/-- Genuine one-species `ReactionNetwork Unit` obtained from `N` by projecting onto `i₀` and
discarding trivial self-loops, whenever `N.projOneSpeciesReactions i₀` is nonempty. -/
noncomputable def oneSpeciesSubnetwork (i₀ : S)
    (hne : (N.projOneSpeciesReactions i₀).Nonempty) : ReactionNetwork Unit where
  complexes := by
    classical
    exact (N.projOneSpeciesReactions i₀).image (fun p _ ↦ p.1) ∪
      (N.projOneSpeciesReactions i₀).image (fun p _ ↦ p.2)
  reactions := by
    classical
    exact (N.projOneSpeciesReactions i₀).image fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2)
  complexes_nonempty := by
    classical obtain ⟨p, hp⟩ := hne
    exact ⟨fun _ ↦ p.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
  reactions_subset := by
    classical rintro _ hr; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
  loopless := by
    classical intro y _ hy; obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hy
    exact N.ne_of_mem_projOneSpeciesReactions hp
      (by calc p.1 = y () := congrFun (congrArg Prod.fst heq) ()
        _ = p.2 := (congrFun (congrArg Prod.snd heq) ()).symm)
  no_isolated := by
    classical intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
      exact ⟨fun _ ↦ p.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        Or.inl (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy2
      exact ⟨fun _ ↦ p.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        Or.inr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩

@[simp]
theorem projOneSpeciesReactions_oneSpeciesSubnetwork (i₀ : S)
    (hne : (N.projOneSpeciesReactions i₀).Nonempty) :
    (N.oneSpeciesSubnetwork i₀ hne).projOneSpeciesReactions () =
      N.projOneSpeciesReactions i₀ := by
  classical
  ext q
  simp only [mem_projOneSpeciesReactions_iff, oneSpeciesSubnetwork, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, h1, h2⟩
    dsimp at h1 h2
    exact (Prod.ext h1 h2) ▸ hp
  · rintro hq
    obtain ⟨r, hr, hne_r, h1, h2⟩ := hq
    have hq_mem : q ∈ N.projOneSpeciesReactions i₀ :=
      (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r, hr, hne_r, h1, h2⟩
    exact ⟨(fun _ ↦ q.1, fun _ ↦ q.2), ⟨q, ⟨r, hr, hne_r, h1, h2⟩, rfl⟩,
      N.ne_of_mem_projOneSpeciesReactions hq_mem, rfl, rfl⟩

theorem oneSpeciesSubnetwork_rank_eq_one (i₀ : S)
    (hne : (N.projOneSpeciesReactions i₀).Nonempty) :
    (N.oneSpeciesSubnetwork i₀ hne).rank = 1 := by
  rw [ReactionNetwork.rank_def]
  have ⟨p, hp⟩ := hne
  have hne_p : p.1 ≠ p.2 := N.ne_of_mem_projOneSpeciesReactions hp
  have hr0 : (fun _ : Unit ↦ p.1, fun _ : Unit ↦ p.2) ∈
      (N.oneSpeciesSubnetwork i₀ hne).reactions := by
    classical exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hrv : ReactionNetwork.reactionVector (fun _ : Unit ↦ p.1, fun _ : Unit ↦ p.2) =
      ((p.2 : ℝ) - (p.1 : ℝ)) • (fun _ : Unit ↦ (1 : ℝ)) := by
    ext ⟨⟩; simp [ReactionNetwork.reactionVector_apply]
  have hdiff_ne : (p.2 : ℝ) - (p.1 : ℝ) ≠ 0 := fun h ↦
    hne_p (Nat.cast_injective (sub_eq_zero.mp h).symm)
  have he_mem : (fun _ : Unit ↦ (1 : ℝ)) ∈ (N.oneSpeciesSubnetwork i₀ hne).stoichSubspace := by
    have h1 := ((N.oneSpeciesSubnetwork i₀ hne).stoichSubspace).smul_mem
      ((p.2 : ℝ) - (p.1 : ℝ))⁻¹
      ((N.oneSpeciesSubnetwork i₀ hne).reactionVector_mem_stoichSubspace hr0)
    rwa [hrv, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul] at h1
  let e : ↥(N.oneSpeciesSubnetwork i₀ hne).stoichSubspace := ⟨fun _ ↦ 1, he_mem⟩
  have he_ne : e ≠ 0 := fun h ↦ by simpa [e] using congrFun (congrArg Subtype.val h) ()
  refine (finrank_eq_one_iff_of_ne_zero' e he_ne).mpr fun w ↦ ⟨w.1 (), Subtype.ext ?_⟩
  ext ⟨⟩; simp [e]

/-- Arrow diagram of the projected one-species subnetwork of `N` at species `i₀`. -/
noncomputable def arrowDiagramAt (i₀ : S) :
    ArrowDiagram (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card :=
  oneSpeciesArrowDiagram (N.projOneSpeciesReactions i₀)

theorem arrowDiagramAt_def (i₀ : S) :
    N.arrowDiagramAt i₀ = oneSpeciesArrowDiagram (N.projOneSpeciesReactions i₀) := rfl

@[simp, grind =]
theorem arrowDiagramAt_apply (i₀ : S)
    (j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card) :
    N.arrowDiagramAt i₀ j =
      arrowSignAt (N.projOneSpeciesReactions i₀)
        (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) := rfl

/-- All reactant complexes of `N` agree on every species `j ≠ i₀`. -/
def ReactantsAgreeOutside (i₀ : S) : Prop :=
  ∀ y₁ ∈ N.reactantComplexes, ∀ y₂ ∈ N.reactantComplexes, ∀ j : S, j ≠ i₀ → y₁ j = y₂ j

theorem reactantsAgreeOutside_def (i₀ : S) :
    N.ReactantsAgreeOutside i₀ =
      (∀ y₁ ∈ N.reactantComplexes, ∀ y₂ ∈ N.reactantComplexes,
        ∀ j : S, j ≠ i₀ → y₁ j = y₂ j) := rfl

@[simp, grind =]
theorem reactantsAgreeOutside_iff (i₀ : S) :
    N.ReactantsAgreeOutside i₀ ↔
      ∀ y₁ ∈ N.reactantComplexes, ∀ y₂ ∈ N.reactantComplexes,
        ∀ j : S, j ≠ i₀ → y₁ j = y₂ j := Iff.rfl

end OneSpeciesProjection

/-! ### 3. Rank-One Factorization and Sufficiency -/

section RankOneFactorization
variable {S : Type*} (N : ReactionNetwork S)

/-- Choice of a nonzero basis vector `v ∈ S_N` and nonzero reaction coordinates `α` when
`N.rank = 1`. -/
theorem rank_one_basis_vec (hrank : N.rank = 1) :
    ∃ v ∈ N.stoichSubspace, v ≠ 0 ∧
      ∃ α : ↥N.reactions → ℝ, ∀ r : ↥N.reactions,
        α r ≠ 0 ∧ ReactionNetwork.reactionVector r.1 = α r • v := by
  classical
  rw [ReactionNetwork.rank_def] at hrank
  obtain ⟨w, hw_ne⟩ : ∃ w : N.stoichSubspace, w ≠ 0 := by
    by_contra h; push Not at h
    have : Subsingleton N.stoichSubspace := ⟨fun a b ↦ by rw [h a, h b]⟩
    have : Module.finrank ℝ N.stoichSubspace = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hw_ne' : w.1 ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  have hspan : ∀ r : ↥N.reactions, ∃ c : ℝ, ReactionNetwork.reactionVector r.1 = c • w.1 := by
    intro r
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' w hw_ne).mp hrank
      ⟨ReactionNetwork.reactionVector r.1, N.reactionVector_mem_stoichSubspace r.2⟩
    exact ⟨c, congrArg Subtype.val hc.symm⟩
  refine ⟨w.1, w.2, hw_ne', fun r ↦ Classical.choose (hspan r), fun r ↦ ?_⟩
  have hspec := Classical.choose_spec (hspan r)
  refine ⟨fun h0 ↦ ?_, hspec⟩
  dsimp only at h0
  rw [h0, zero_smul] at hspec
  apply N.ne_of_mem_reactions r.2
  ext s
  have hs := congrFun hspec s
  rw [ReactionNetwork.reactionVector_apply, Pi.zero_apply, sub_eq_zero] at hs
  exact Nat.cast_injective hs.symm

/-- Normalized basis vector `v ∈ S_N` with `v i₀ = 1` when `N.rank = 1` and
`projOneSpeciesReactions i₀` is nonempty. -/
theorem rank_one_basis_at (hrank : N.rank = 1) {i₀ : S}
    (hne : (N.projOneSpeciesReactions i₀).Nonempty) :
    ∃ v ∈ N.stoichSubspace, v ≠ 0 ∧ v i₀ = 1 ∧
      ∀ r ∈ N.reactions,
        ReactionNetwork.reactionVector r = ((r.2 i₀ : ℝ) - (r.1 i₀ : ℝ)) • v ∧
        r.1 i₀ ≠ r.2 i₀ := by
  obtain ⟨w, hw_mem, _, α, hα⟩ := N.rank_one_basis_vec hrank
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r₀, hr₀, hr₀_ne, _, _⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp
  have hwi : w i₀ ≠ 0 := by
    intro h0
    have hrv := congrFun (hα ⟨r₀, hr₀⟩).2 i₀
    rw [ReactionNetwork.reactionVector_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
      sub_eq_zero] at hrv
    exact hr₀_ne (Nat.cast_injective hrv).symm
  let v : S → ℝ := (w i₀)⁻¹ • w
  have hv_i0 : v i₀ = 1 := by simp [v, inv_mul_cancel₀ hwi]
  refine ⟨v, N.stoichSubspace.smul_mem _ hw_mem,
    fun h ↦ by simpa [hv_i0] using congrFun h i₀, hv_i0, fun r hr ↦ ?_⟩
  have hrv : ReactionNetwork.reactionVector r = (α ⟨r, hr⟩ * w i₀) • v := by
    rw [(hα ⟨r, hr⟩).2, show v = (w i₀)⁻¹ • w from rfl, smul_smul,
      mul_assoc, mul_inv_cancel₀ hwi, mul_one]
  have hdiff : α ⟨r, hr⟩ * w i₀ = (r.2 i₀ : ℝ) - (r.1 i₀ : ℝ) := by
    have := congrFun hrv i₀
    rw [ReactionNetwork.reactionVector_apply, Pi.smul_apply, smul_eq_mul, hv_i0, mul_one] at this
    exact this.symm
  refine ⟨by rwa [hdiff] at hrv, fun heq ↦ ?_⟩
  have := mul_ne_zero (hα ⟨r, hr⟩).1 hwi
  rw [hdiff, heq, sub_self] at this
  exact this rfl

/-- Mass-action polynomial coefficient `c_a(k) = ∑_{r, r.1 i₀ = a} k_r (r.2 i₀ - r.1 i₀)` at
reactant stoichiometry `a`. -/
noncomputable def oneSpeciesCoeff (i₀ : S) (K : MassActionKinetics N) (a : ℕ) : ℝ :=
  ∑ r : ↥N.reactions,
    @ite _ (r.1.1 i₀ = a) (Classical.dec _)
      (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0

theorem oneSpeciesCoeff_def (i₀ : S) (K : MassActionKinetics N) (a : ℕ) :
    N.oneSpeciesCoeff i₀ K a =
      ∑ r : ↥N.reactions,
        @ite _ (r.1.1 i₀ = a) (Classical.dec _)
          (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0 := rfl

theorem oneSpeciesCoeff_pos_of_arrowSign_right {i₀ : S} (K : MassActionKinetics N)
    (hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀)
    {a : ℕ} (ha : a ∈ oneSpeciesReactants (N.projOneSpeciesReactions i₀))
    (hs : arrowSignAt (N.projOneSpeciesReactions i₀) a = .right) :
    0 < N.oneSpeciesCoeff i₀ K a := by
  classical
  obtain ⟨p, hp, rfl, hp_lt⟩ := exists_right_of_arrowSignAt_eq_right ha hs
  obtain ⟨r₀, hr₀, _, hr₀1, hr₀2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp
  have hterm : ∀ r : ↥N.reactions,
      0 ≤ @ite _ (r.1.1 i₀ = p.1) (Classical.dec _)
        (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0 := fun r ↦ by
    by_cases h : r.1.1 i₀ = p.1
    · simp only [h, ite_true]
      have hpr : (r.1.1 i₀, r.1.2 i₀) ∈ N.projOneSpeciesReactions i₀ :=
        (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r.1, r.2, hrall r.1 r.2, rfl, rfl⟩
      have hlt := h ▸ (arrowSignAt_eq_right_iff _ _).mp hs _ hpr h
      exact (mul_pos (K.rateConst_pos r) (sub_pos.mpr (by exact_mod_cast hlt))).le
    · simp only [h, ite_false, le_rfl]
  have hr₀_pos : 0 < @ite _ (r₀.1 i₀ = p.1) (Classical.dec _)
      (K.rateConst ⟨r₀, hr₀⟩ * ((r₀.2 i₀ : ℝ) - (r₀.1 i₀ : ℝ))) 0 := by
    simp only [hr₀1, ite_true]
    have hlt_nat : p.1 < r₀.2 i₀ := by rw [hr₀2]; exact hp_lt
    have hlt_real : (p.1 : ℝ) < (r₀.2 i₀ : ℝ) := by exact_mod_cast hlt_nat
    exact mul_pos (K.rateConst_pos ⟨r₀, hr₀⟩) (sub_pos.mpr hlt_real)
  rw [oneSpeciesCoeff_def]
  exact Finset.sum_pos' (fun r _ ↦ hterm r) ⟨⟨r₀, hr₀⟩, Finset.mem_univ _, hr₀_pos⟩

theorem oneSpeciesCoeff_neg_of_arrowSign_left {i₀ : S} (K : MassActionKinetics N)
    (hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀)
    {a : ℕ} (ha : a ∈ oneSpeciesReactants (N.projOneSpeciesReactions i₀))
    (hs : arrowSignAt (N.projOneSpeciesReactions i₀) a = .left) :
    N.oneSpeciesCoeff i₀ K a < 0 := by
  classical
  have hloop : ∀ p ∈ N.projOneSpeciesReactions i₀, p.1 ≠ p.2 :=
    fun _ hp ↦ N.ne_of_mem_projOneSpeciesReactions hp
  obtain ⟨p, hp, rfl, hp_lt⟩ := exists_left_of_arrowSignAt_eq_left hloop ha hs
  obtain ⟨r₀, hr₀, _, hr₀1, hr₀2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp
  have hterm : ∀ r : ↥N.reactions,
      0 ≤ -(@ite _ (r.1.1 i₀ = p.1) (Classical.dec _)
        (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0) := fun r ↦ by
    by_cases h : r.1.1 i₀ = p.1
    · simp only [h, ite_true]; rw [← mul_neg, neg_sub]
      have hpr : (r.1.1 i₀, r.1.2 i₀) ∈ N.projOneSpeciesReactions i₀ :=
        (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r.1, r.2, hrall r.1 r.2, rfl, rfl⟩
      have hlt := h ▸ (arrowSignAt_eq_left_iff hloop ha).mp hs _ hpr h
      exact (mul_pos (K.rateConst_pos r) (sub_pos.mpr (by exact_mod_cast hlt))).le
    · simp only [h, ite_false, neg_zero, le_rfl]
  have hr₀_pos : 0 < -(@ite _ (r₀.1 i₀ = p.1) (Classical.dec _)
      (K.rateConst ⟨r₀, hr₀⟩ * ((r₀.2 i₀ : ℝ) - (r₀.1 i₀ : ℝ))) 0) := by
    simp only [hr₀1, ite_true]; rw [← mul_neg, neg_sub]
    have hlt_nat : r₀.2 i₀ < p.1 := by rw [hr₀2]; exact hp_lt
    have hlt_real : (r₀.2 i₀ : ℝ) < (p.1 : ℝ) := by exact_mod_cast hlt_nat
    exact mul_pos (K.rateConst_pos ⟨r₀, hr₀⟩) (sub_pos.mpr hlt_real)
  rw [oneSpeciesCoeff_def, ← neg_pos, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos' (fun r _ ↦ hterm r) ⟨⟨r₀, hr₀⟩, Finset.mem_univ _, hr₀_pos⟩

/-- One-variable mass-action polynomial `P_K(u) = ∑_j c_{a_j}(K) u^{a_j}` at species `i₀`. -/
noncomputable def oneSpeciesPoly (i₀ : S) (K : MassActionKinetics N) (u : ℝ) : ℝ :=
  ∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
    N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
      u ^ (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j)

theorem oneSpeciesPoly_apply (i₀ : S) (K : MassActionKinetics N) (u : ℝ) :
    N.oneSpeciesPoly i₀ K u =
      ∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
        N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
          u ^ (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) := rfl

/-- **Rank-one mass-action factorization**: when `rank = 1`, `projOneSpeciesReactions i₀` is
nonempty, and reactant complexes agree outside `i₀`, the species formation rate factors into an
external monomial (`β i₀ = 0`) times a one-variable polynomial in `x i₀` along a normalized
basis vector `v` with `v i₀ = 1`. -/
theorem speciesRate_factor_of_rank_one [Fintype S] (hrank : N.rank = 1) {i₀ : S}
    (hne : (N.projOneSpeciesReactions i₀).Nonempty) (hagree : N.ReactantsAgreeOutside i₀) :
    ∃ v ∈ N.stoichSubspace, v ≠ 0 ∧ v i₀ = 1 ∧ ∃ β : S → ℕ, β i₀ = 0 ∧
      ∀ (K : MassActionKinetics N) (x : S → ℝ),
        N.speciesRate K.toPowerLawKinetics.rate x =
          (∏ s : S, (x s) ^ (β s)) •
            ((∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
              N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
                (x i₀) ^ (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j)) • v) := by
  classical
  obtain ⟨v, hv_mem, hv_ne, hv_i0, hrv⟩ := N.rank_one_basis_at hrank hne
  obtain ⟨r₀, hr₀⟩ := N.reactions_nonempty
  let β : S → ℕ := fun s ↦ if s = i₀ then 0 else r₀.1 s
  refine ⟨v, hv_mem, hv_ne, hv_i0, β, by simp [β], fun K x ↦ ?_⟩
  ext s
  rw [ReactionNetwork.speciesRate_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hterm : ∀ r : ↥N.reactions,
      K.toPowerLawKinetics.rate x r * ReactionNetwork.reactionVector r.1 s =
        (∏ j : S, (x j) ^ (β j)) *
          (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ)) * (x i₀) ^ (r.1.1 i₀)) * v s := by
    intro r
    rw [MassActionKinetics.rate_eq_prod_pow]
    have hprod : (∏ j : S, (x j) ^ (r.1.1 j)) =
        (x i₀) ^ (r.1.1 i₀) * ∏ j : S, (x j) ^ (β j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (r.1.1 j)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (β j)) (Finset.mem_univ i₀),
        show (x i₀) ^ (β i₀) = 1 by simp [β], one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [β, hne_j, ite_false]
      rw [hagree r.1.1 (N.mem_reactantComplexes_iff.mpr ⟨r.1.2, r.2⟩)
        r₀.1 (N.mem_reactantComplexes_iff.mpr ⟨r₀.2, hr₀⟩) j hne_j]
    have hvec := congrFun (hrv r.1 r.2).1 s
    rw [Pi.smul_apply, smul_eq_mul] at hvec
    rw [hprod, hvec]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_part :
      (∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
        N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
          (x i₀) ^ (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j)) =
        ∑ r : ↥N.reactions,
          K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ)) * (x i₀) ^ (r.1.1 i₀) := by
    let R := N.projOneSpeciesReactions i₀
    let emb := oneSpeciesOrderEmb R
    change (∑ j : Fin (oneSpeciesReactants R).card,
      N.oneSpeciesCoeff i₀ K (emb j) * (x i₀) ^ (emb j)) = _
    have hsum_mul : (∑ j : Fin (oneSpeciesReactants R).card,
        N.oneSpeciesCoeff i₀ K (emb j) * (x i₀) ^ (emb j)) =
        ∑ r : ↥N.reactions, ∑ j : Fin (oneSpeciesReactants R).card,
          (@ite _ (r.1.1 i₀ = emb j) (Classical.dec _)
            (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0) * (x i₀) ^ (emb j) := by
      simp_rw [oneSpeciesCoeff_def, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmem : r.1.1 i₀ ∈ oneSpeciesReactants R :=
      mem_oneSpeciesReactants_iff.mpr ⟨r.1.2 i₀,
        (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r.1, r.2, (hrv r.1 r.2).2, rfl, rfl⟩⟩
    obtain ⟨j₀, hj₀⟩ := (Finset.orderIsoOfFin (oneSpeciesReactants R) rfl).surjective ⟨_, hmem⟩
    have hj₀_eq : emb j₀ = r.1.1 i₀ := congrArg Subtype.val hj₀
    rw [Finset.sum_eq_single j₀]
    · have hj₀' : r.1.1 i₀ = emb j₀ := hj₀_eq.symm
      rw [hj₀']
      simp only [ite_true]
    · intro j _ hjne
      have hne : r.1.1 i₀ ≠ emb j := fun h ↦ hjne (emb.injective (hj₀_eq.trans h)).symm
      simp only [hne, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [← hsum_part, mul_assoc]

/-- Directional derivative of `N.speciesRate K` along `v` at a root of `oneSpeciesPoly`. -/
theorem fderiv_speciesRate_at_root [Fintype S] {i₀ : S} {v : S → ℝ} (hv_i0 : v i₀ = 1)
    (β : S → ℕ) (K : MassActionKinetics N)
    (hfac : ∀ y : S → ℝ, N.speciesRate K.toPowerLawKinetics.rate y =
      (∏ s : S, (y s) ^ (β s)) • (N.oneSpeciesPoly i₀ K (y i₀) • v))
    {x : S → ℝ} (hx0 : N.oneSpeciesPoly i₀ K (x i₀) = 0)
    {dP : ℝ} (hdP : HasDerivAt (N.oneSpeciesPoly i₀ K) dP (x i₀)) :
    fderiv ℝ (N.speciesRate K.toPowerLawKinetics.rate) x v =
      ((∏ s : S, (x s) ^ (β s)) * dP) • v := by
  classical
  let φ : (S → ℝ) → ℝ := fun y ↦ ∏ s : S, (y s) ^ (β s)
  have hφ_diff : DifferentiableAt ℝ φ x := by
    have hgen : ∀ u : Finset S, DifferentiableAt ℝ (fun y ↦ ∏ s ∈ u, (y s) ^ (β s)) x := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
          a).differentiableAt).pow _).mul ih
    exact hgen Finset.univ
  have hP_fd := hdP.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i₀).hasFDerivAt
  have hprod_fd := hφ_diff.hasFDerivAt.mul hP_fd
  change HasFDerivAt _ (φ x • (dP • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i₀) +
    N.oneSpeciesPoly i₀ K (x i₀) • fderiv ℝ φ x) x at hprod_fd
  rw [hx0, zero_smul, add_zero] at hprod_fd
  have hrate_fd : HasFDerivAt (N.speciesRate K.toPowerLawKinetics.rate)
      ((φ x • (dP • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i₀)).smulRight v)
      x :=
    (hprod_fd.smul_const v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp [φ]
        rw [hfac y, smul_smul])
  rw [hrate_fd.fderiv]
  simp [φ, hv_i0]

/-- Laurent-shifted polynomial `h_K(u) = u^{-a_{k₀}} P_K(u)` at reactant index `k₀`. -/
noncomputable def mstLaurent (i₀ : S) (K : MassActionKinetics N)
    (k₀ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card) (u : ℝ) : ℝ :=
  ∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
    N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
      u ^ ((oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j : ℤ) -
        (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) k₀ : ℤ))

theorem mstLaurent_apply (i₀ : S) (K : MassActionKinetics N)
    (k₀ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card) (u : ℝ) :
    N.mstLaurent i₀ K k₀ u =
      ∑ j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card,
        N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) *
          u ^ ((oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j : ℤ) -
            (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) k₀ : ℤ)) := rfl

/-- Factorization `oneSpeciesPoly i₀ K u = u^{a_{k₀}} * mstLaurent i₀ K k₀ u` for `u ≠ 0`. -/
theorem mstLaurent_eq_poly {i₀ : S} (K : MassActionKinetics N)
    (k₀ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    {u : ℝ} (hu : u ≠ 0) :
    N.oneSpeciesPoly i₀ K u =
      u ^ (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) k₀) *
        N.mstLaurent i₀ K k₀ u := by
  rw [oneSpeciesPoly, mstLaurent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set a := oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀)
  rw [mul_left_comm, ← zpow_natCast u (a k₀), ← zpow_add₀ hu, add_sub_cancel, zpow_natCast]

private lemma mstLaurent_deriv_neg {i₀ : S} (K : MassActionKinetics N)
    (hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀)
    (k₀ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    (hp : 2 ≤ (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    (hleft : ∀ j, j < k₀ → N.arrowDiagramAt i₀ j = .right)
    (hright : ∀ j, k₀ < j → N.arrowDiagramAt i₀ j = .left)
    {u : ℝ} (hu : 0 < u) :
    ∃ d : ℝ, HasDerivAt (N.mstLaurent i₀ K k₀) d u ∧ d < 0 := by
  let R := N.projOneSpeciesReactions i₀
  let a := oneSpeciesOrderEmb R
  let c : Fin (oneSpeciesReactants R).card → ℝ := fun j ↦ N.oneSpeciesCoeff i₀ K (a j)
  let m : Fin (oneSpeciesReactants R).card → ℤ := fun j ↦ (a j : ℤ) - (a k₀ : ℤ)
  let dterm : Fin (oneSpeciesReactants R).card → ℝ := fun j ↦ c j * ((m j : ℝ) * u ^ (m j - 1))
  have hsum : HasDerivAt (N.mstLaurent i₀ K k₀) (∑ j, dterm j) u := by
    convert HasDerivAt.sum (u := Finset.univ)
      (fun j _ ↦ (hasDerivAt_zpow (m j) u (Or.inl hu.ne')).const_mul (c j)) using 1
    ext t; simp [mstLaurent, c, m, a, R]
  have hdterm_lt : ∀ j, j ≠ k₀ → dterm j < 0 := fun j hj ↦ by
    rcases lt_or_gt_of_ne hj with hjk | hkj
    · have hcpos := N.oneSpeciesCoeff_pos_of_arrowSign_right K hrall
        (oneSpeciesOrderEmb_mem R j) (hleft j hjk)
      have halt : a j < a k₀ := oneSpeciesOrderEmb_strictMono R hjk
      have hmneg : (m j : ℝ) < 0 := by exact_mod_cast (show m j < 0 by dsimp [m]; omega)
      exact mul_neg_of_pos_of_neg hcpos (mul_neg_of_neg_of_pos hmneg (zpow_pos hu _))
    · have hcneg := N.oneSpeciesCoeff_neg_of_arrowSign_left K hrall
        (oneSpeciesOrderEmb_mem R j) (hright j hkj)
      have halt : a k₀ < a j := oneSpeciesOrderEmb_strictMono R hkj
      have hmpos : 0 < (m j : ℝ) := by exact_mod_cast (show 0 < m j by dsimp [m]; omega)
      exact mul_neg_of_neg_of_pos hcneg (mul_pos hmpos (zpow_pos hu _))
  have hle : ∀ j, dterm j ≤ 0 := fun j ↦ by
    by_cases h : j = k₀
    · subst h; simp [dterm, m]
    · exact (hdterm_lt j h).le
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (oneSpeciesReactants R).card, j₀ ≠ k₀ := by
    by_cases hk0 : k₀.1 = 0
    · exact ⟨⟨1, by dsimp [R]; omega⟩, fun h ↦ by simp [Fin.ext_iff, hk0] at h⟩
    · exact ⟨⟨0, by dsimp [R]; omega⟩, fun h ↦ hk0 (congrArg Fin.val h).symm⟩
  refine ⟨∑ j, dterm j, hsum, ?_⟩
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (hle j))
    ⟨j₀, Finset.mem_univ j₀, neg_pos.mpr (hdterm_lt j₀ hj₀)⟩

private lemma hasMstPattern_extract_sides {p : ℕ} {ρ : ArrowDiagram p}
    (hpat : ArrowDiagram.HasMstPattern ρ) :
    2 ≤ p ∧ ∃ k₀ : Fin p,
      (∀ j, j < k₀ → ρ j = .right) ∧ (∀ j, k₀ < j → ρ j = .left) := by
  obtain ⟨hp, k₀, hk | hk | hk | hk⟩ := hpat
  · exact ⟨hp, k₀, fun j hj ↦ absurd hj (by omega), fun j hj ↦ hk.2.2 j (by omega)⟩
  · exact ⟨hp, k₀, fun j hj ↦ hk.2.2 j hj, fun j hj ↦ absurd hj (by omega)⟩
  · exact ⟨hp, k₀, fun j hj ↦ hk.2.2.2.1 j hj, fun j hj ↦ hk.2.2.2.2 j hj⟩
  · exact ⟨hp, k₀, fun j hj ↦ hk.2.1 j hj.le, fun j hj ↦ hk.2.2 j hj⟩

/-- **MST sufficiency (part 1)**: if a rank-one CRN satisfies conditions (2)(a) and (2)(b) at
species `i₀`, then *every* mass-action kinetics admitting a positive steady state has stable ACR
specifically in `i₀`. -/
theorem hasStableACR_of_hasMstPattern [Fintype S] (hrank : N.rank = 1) {i₀ : S}
    (hne : (N.projOneSpeciesReactions i₀).Nonempty)
    (hpat : ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀))
    (hagree : N.ReactantsAgreeOutside i₀) (K : MassActionKinetics N)
    (hpos : (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty) :
    N.HasStableACR K.toPowerLawKinetics.rate i₀ := by
  obtain ⟨_, _, _, _, hrv⟩ := N.rank_one_basis_at hrank hne
  have hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀ := fun r hr ↦ (hrv r hr).2
  obtain ⟨v, hv_mem, hv_ne, hv_i0, β, _, hfac⟩ :=
    N.speciesRate_factor_of_rank_one hrank hne hagree
  obtain ⟨hp, k₀, hleft, hright⟩ := hasMstPattern_extract_sides hpat
  have hcont : ContinuousOn (N.mstLaurent i₀ K k₀) (Set.Ioi 0) :=
    continuousOn_finsetSum _ fun j _ u (hu : 0 < u) ↦
      (continuousAt_const.mul (continuousAt_zpow₀ u _ (Or.inl hu.ne'))).continuousWithinAt
  have hanti : StrictAntiOn (N.mstLaurent i₀ K k₀) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun u hu ↦ by
      obtain ⟨d, hd, hdneg⟩ := N.mstLaurent_deriv_neg K hrall k₀ hp hleft hright (by simpa using hu)
      rwa [hd.deriv]
  have hzero_iff : ∀ x : S → ℝ, (∀ s, 0 < x s) →
      (N.speciesRate K.toPowerLawKinetics.rate x = 0 ↔ N.mstLaurent i₀ K k₀ (x i₀) = 0) := by
    intro x hx; rw [hfac K x]
    have hext_pos : 0 < ∏ s : S, (x s) ^ (β s) := Finset.prod_pos fun s _ ↦ pow_pos (hx s) _
    change _ • ((N.oneSpeciesPoly i₀ K (x i₀)) • v) = 0 ↔ _
    refine ⟨fun h0 ↦ ?_, fun hl ↦ ?_⟩
    · have hP := (smul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hext_pos.ne')).resolve_right
        hv_ne
      rw [N.mstLaurent_eq_poly K k₀ (hx i₀).ne', mul_eq_zero] at hP
      exact hP.resolve_left (pow_ne_zero _ (hx i₀).ne')
    · have hP : N.oneSpeciesPoly i₀ K (x i₀) = 0 := by
        rw [N.mstLaurent_eq_poly K k₀ (hx i₀).ne', hl, mul_zero]
      rw [hP, zero_smul, smul_zero]
  rw [ReactionNetwork.hasStableACR_iff]
  refine ⟨⟨hpos, fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [ReactionNetwork.mem_posEquilibria_iff] at hx hy
    exact hanti.injOn (hx.1 i₀) (hy.1 i₀)
      (((hzero_iff x hx.1).mp hx.2).trans ((hzero_iff y hy.1).mp hy.2).symm)
  · rw [ReactionNetwork.mem_posEquilibria_iff] at hx
    have hl0 : N.mstLaurent i₀ K k₀ (x i₀) = 0 := (hzero_iff x hx.1).mp hx.2
    obtain ⟨d, hd_has, hd_neg⟩ := N.mstLaurent_deriv_neg K hrall k₀ hp hleft hright (hx.1 i₀)
    let m₀ := oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) k₀
    have hP0 : N.oneSpeciesPoly i₀ K (x i₀) = 0 := by
      rw [N.mstLaurent_eq_poly K k₀ (hx.1 i₀).ne', hl0, mul_zero]
    have hP_has : HasDerivAt (N.oneSpeciesPoly i₀ K) ((x i₀) ^ m₀ * d) (x i₀) := by
      have hmul := (hasDerivAt_pow m₀ (x i₀)).mul hd_has
      rw [hl0, mul_zero, zero_add] at hmul
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds (hx.1 i₀)] with u (hu : 0 < u)
        exact N.mstLaurent_eq_poly K k₀ hu.ne')
    have hμ := N.fderiv_speciesRate_at_root hv_i0 β K (hfac K) hP0 hP_has
    rw [N.isLinearlyStableOnStoich_iff_of_rank_one hrank _ x hv_mem hv_ne hμ]
    exact ⟨K.toPowerLawKinetics.differentiableAt_speciesRate hx.1,
      mul_neg_of_pos_of_neg (Finset.prod_pos fun s _ ↦ pow_pos (hx.1 s) _)
        (mul_neg_of_pos_of_neg (pow_pos (hx.1 i₀) _) hd_neg)⟩

private noncomputable def tuneCoeffAt (N : ReactionNetwork S)
    (r₀ : ↥N.reactions) (val : ℝ) (hval : 0 < val) : MassActionKinetics N where
  rateConst r := by classical exact if r = r₀ then val else 1
  rateConst_pos r := by classical split_ifs <;> [exact hval; exact one_pos]

private lemma exists_oneSpeciesCoeff_sign {i₀ : S}
    (j : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    (hj : N.arrowDiagramAt i₀ j = .both) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ K : MassActionKinetics N,
      0 < sgn * N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j) := by
  classical
  let R := N.projOneSpeciesReactions i₀
  let a := oneSpeciesOrderEmb R
  have hloop : ∀ p ∈ R, p.1 ≠ p.2 := fun _ hp ↦ N.ne_of_mem_projOneSpeciesReactions hp
  have hj_sign : arrowSignAt R (a j) = .both := hj
  obtain ⟨hp_pos, hp_neg⟩ := (arrowSignAt_eq_both_iff hloop (a j)).mp hj_sign
  obtain ⟨p, hp, hpa, hp_lt⟩ : ∃ p ∈ R, p.1 = a j ∧ 0 < sgn * ((p.2 : ℝ) - (p.1 : ℝ)) := by
    rcases hsgn with rfl | rfl
    · obtain ⟨p, hp, hpa, hlt⟩ := hp_pos
      have hlt' : p.1 < p.2 := by rw [hpa]; exact hlt
      exact ⟨p, hp, hpa, by rw [one_mul, sub_pos]; exact_mod_cast hlt'⟩
    · obtain ⟨p, hp, hpa, hlt⟩ := hp_neg
      have hlt' : p.2 < p.1 := by rw [hpa]; exact hlt
      exact ⟨p, hp, hpa, by rw [neg_one_mul, neg_sub, sub_pos]; exact_mod_cast hlt'⟩
  obtain ⟨r₀, hr₀, _, hr₀1, hr₀2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp
  let r_sub : ↥N.reactions := ⟨r₀, hr₀⟩
  let rest : ℝ := ∑ r : ↥N.reactions,
    if r.1.1 i₀ = a j ∧ r ≠ r_sub then sgn * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ)) else 0
  let K := N.tuneCoeffAt r_sub (1 + |rest|) (by positivity)
  refine ⟨K, ?_⟩
  have hdiff : 1 ≤ sgn * ((r_sub.1.2 i₀ : ℝ) - (r_sub.1.1 i₀ : ℝ)) := by
    rcases hsgn with rfl | rfl
    · have hlt_nat : r_sub.1.1 i₀ < r_sub.1.2 i₀ := by
        rw [hr₀1, hr₀2]; rw [one_mul, sub_pos] at hp_lt; exact_mod_cast hp_lt
      have h1 : (r_sub.1.1 i₀ : ℝ) + 1 ≤ r_sub.1.2 i₀ := by exact_mod_cast hlt_nat
      rw [one_mul]; linarith
    · have hlt_nat : r_sub.1.2 i₀ < r_sub.1.1 i₀ := by
        rw [hr₀1, hr₀2]; rw [neg_one_mul, neg_sub, sub_pos] at hp_lt; exact_mod_cast hp_lt
      have h1 : (r_sub.1.2 i₀ : ℝ) + 1 ≤ r_sub.1.1 i₀ := by exact_mod_cast hlt_nat
      rw [neg_one_mul, neg_sub]; linarith
  rw [oneSpeciesCoeff_def, Finset.mul_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_sub)]
  have hrest_eq : (∑ r ∈ Finset.univ.erase r_sub,
      sgn * @ite _ (r.1.1 i₀ = a j) (Classical.dec _)
        (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0) = rest := by
    dsimp only [rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_sub)]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrne : r ≠ r_sub := (Finset.mem_erase.mp hr).1
    by_cases h1 : r.1.1 i₀ = a j <;> simp [h1, hrne, K, tuneCoeffAt]
  have hr₀_eq : r_sub.1.1 i₀ = a j := hr₀1.trans hpa
  change 0 < (sgn * @ite _ (r_sub.1.1 i₀ = a j) (Classical.dec _)
      (K.rateConst r_sub * ((r_sub.1.2 i₀ : ℝ) - (r_sub.1.1 i₀ : ℝ))) 0) +
    ∑ r ∈ Finset.univ.erase r_sub,
      sgn * @ite _ (r.1.1 i₀ = a j) (Classical.dec _)
        (K.rateConst r * ((r.1.2 i₀ : ℝ) - (r.1.1 i₀ : ℝ))) 0
  rw [hrest_eq]
  simp only [hr₀_eq, ite_true, K, tuneCoeffAt]
  rw [← mul_assoc, mul_comm sgn (1 + |rest|), mul_assoc]
  have h1 : 1 + |rest| ≤ (1 + |rest|) * (sgn * ((r_sub.1.2 i₀ : ℝ) - (r_sub.1.1 i₀ : ℝ))) :=
    le_mul_of_one_le_right (by positivity) hdiff
  rw [hr₀_eq] at h1
  linarith [neg_abs_le rest]

private lemma exists_pos_root_of_end_signs {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (hrank : N.rank = 1) {i₀ : S} (hne : (N.projOneSpeciesReactions i₀).Nonempty)
    (hagree : N.ReactantsAgreeOutside i₀) (K : MassActionKinetics N)
    (hp : 2 ≤ (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    (h0 : 0 < N.oneSpeciesCoeff i₀ K
      (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) ⟨0, by omega⟩))
    (hlast : N.oneSpeciesCoeff i₀ K (oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀)
      ⟨(oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card - 1, by omega⟩) < 0) :
    (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty := by
  classical
  obtain ⟨v, _, _, _, β, _, hfac⟩ := N.speciesRate_factor_of_rank_one hrank hne hagree
  set R := N.projOneSpeciesReactions i₀
  let a := oneSpeciesOrderEmb R
  let c : Fin (oneSpeciesReactants R).card → ℝ := fun j ↦ N.oneSpeciesCoeff i₀ K (a j)
  let M : ℝ := ∑ j, |c j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let j₀ : Fin (oneSpeciesReactants R).card := ⟨0, by omega⟩
  let j₁ : Fin (oneSpeciesReactants R).card := ⟨(oneSpeciesReactants R).card - 1, by omega⟩
  let u₁ : ℝ := min (1 / 2) (c j₀ / (2 * (M + 1)))
  have hu₁ : 0 < u₁ := lt_min (by norm_num) (div_pos h0 (by positivity))
  have hu₁_le : u₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let u₂ : ℝ := max 2 ((2 * (M + 1)) / (-c j₁))
  have hu₂ : 1 ≤ u₂ := le_trans (by norm_num) (le_max_left _ _)
  have hu₁₂ : u₁ ≤ u₂ := (min_le_left _ _).trans (le_trans (by norm_num) (le_max_left _ _))
  have hlow : 0 < N.oneSpeciesPoly i₀ K u₁ := by
    have hL : 0 < ∑ j, c j * u₁ ^ ((a j : ℤ) - (a j₀ : ℤ)) := by
      have ht : ∀ j, (if j = j₀ then c j₀ else -u₁ * |c j|) ≤
          c j * u₁ ^ ((a j : ℤ) - (a j₀ : ℤ)) := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp
        · simp only [hj, ite_false]
          have hj_lt : j₀ < j := by
            rw [Fin.lt_def]; dsimp [j₀]; exact Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
          have halt : a j₀ < a j := oneSpeciesOrderEmb_strictMono R hj_lt
          have hp_le : u₁ ^ (a j - a j₀) ≤ u₁ :=
            (pow_le_pow_of_le_one hu₁.le hu₁_le (by omega)).trans_eq (pow_one u₁)
          rw [show (a j : ℤ) - (a j₀ : ℤ) = ((a j - a j₀ : ℕ) : ℤ) by omega, zpow_natCast]
          calc -u₁ * |c j| = -(|c j| * u₁) := by ring
            _ ≤ -(|c j| * u₁ ^ (a j - a j₀)) :=
                neg_le_neg (mul_le_mul_of_nonneg_left hp_le (abs_nonneg _))
            _ = (-|c j|) * u₁ ^ (a j - a j₀) := by ring
            _ ≤ c j * u₁ ^ (a j - a j₀) :=
                mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hu₁.le _)
      have hsub : c j₀ - u₁ * M ≤ ∑ j, (if j = j₀ then c j₀ else -u₁ * |c j|) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = j₀ then c j₀ else -u₁ * |c j|)
          (Finset.mem_univ j₀)]
        simp only [ite_true]
        have h1 : -u₁ * M ≤ ∑ j ∈ Finset.univ.erase j₀, (-u₁ * |c j|) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonpos_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _) (by linarith)
        have h2 : (∑ j ∈ Finset.univ.erase j₀, if j = j₀ then c j₀ else -u₁ * |c j|) =
            ∑ j ∈ Finset.univ.erase j₀, (-u₁ * |c j|) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        linarith
      have hM_le : M ≤ M + 1 := by linarith
      have hposM : 0 < M + 1 := by positivity
      have hu₁M : u₁ * M ≤ c j₀ / 2 := calc
        u₁ * M ≤ (c j₀ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM
        _ ≤ (c j₀ / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_left hM_le (div_nonneg h0.le (by positivity))
        _ = c j₀ / 2 := by field_simp [hposM.ne']
      linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ ht j]
    rw [N.mstLaurent_eq_poly K j₀ hu₁.ne']
    exact mul_pos (pow_pos hu₁ _) hL
  have hhigh : N.oneSpeciesPoly i₀ K u₂ < 0 := by
    have hL : ∑ j, c j * u₂ ^ ((a j : ℤ) - (a j₁ : ℤ)) < 0 := by
      have ht : ∀ j, c j * u₂ ^ ((a j : ℤ) - (a j₁ : ℤ)) ≤
          if j = j₁ then c j₁ else |c j| * u₂⁻¹ := fun j ↦ by
        by_cases hj : j = j₁
        · subst hj; simp
        · simp only [hj, ite_false]
          have hj_lt : j < j₁ := by
            rw [Fin.lt_def]; dsimp [j₁]
            have hlt := j.isLt
            have hne : j.1 ≠ (oneSpeciesReactants R).card - 1 := fun h ↦ hj (Fin.ext h)
            omega
          have halt : a j < a j₁ := oneSpeciesOrderEmb_strictMono R hj_lt
          have hp_le : u₂ ^ ((a j : ℤ) - (a j₁ : ℤ)) ≤ u₂⁻¹ := by
            rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hu₂ (by omega)
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_nonneg (by linarith) _)).trans
            (mul_le_mul_of_nonneg_left hp_le (abs_nonneg _))
      have hsub : (∑ j, if j = j₁ then c j₁ else |c j| * u₂⁻¹) ≤ c j₁ + M * u₂⁻¹ := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if j = j₁ then c j₁ else |c j| * u₂⁻¹) (Finset.mem_univ j₁)]
        simp only [ite_true]
        have h1 : ∑ j ∈ Finset.univ.erase j₁, (if j = j₁ then c j₁ else |c j| * u₂⁻¹) ≤
            M * u₂⁻¹ := by
          calc _ = (∑ j ∈ Finset.univ.erase j₁, |c j|) * u₂⁻¹ := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ by
                  simp [(Finset.mem_erase.mp hj).1]
            _ ≤ M * u₂⁻¹ := mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _) (by positivity)
        linarith
      have hc1 : 0 < -c j₁ := neg_pos.mpr hlast
      have hposM : 0 < M + 1 := by positivity
      have hc1' : c j₁ ≠ 0 := by linarith
      have hinv : u₂⁻¹ ≤ (-c j₁) / (2 * (M + 1)) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        calc (1 : ℝ) = ((2 * (M + 1)) / (-c j₁)) * ((-c j₁) / (2 * (M + 1))) := by
              field_simp [hc1', hposM.ne']
          _ ≤ u₂ * ((-c j₁) / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = ((-c j₁) / (2 * (M + 1))) * u₂ := mul_comm _ _
      have hM_le : M ≤ M + 1 := by linarith
      have hu₂M : M * u₂⁻¹ ≤ (-c j₁) / 2 := calc
        M * u₂⁻¹ ≤ M * ((-c j₁) / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hinv hM
        _ ≤ (M + 1) * ((-c j₁) / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_right hM_le (by positivity)
        _ = (-c j₁) / 2 := by field_simp [hposM.ne']
      linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ ht j]
    rw [N.mstLaurent_eq_poly K j₁ (by linarith)]
    exact mul_neg_of_pos_of_neg (pow_pos (by linarith) _) hL
  have hcont : ContinuousOn (N.oneSpeciesPoly i₀ K) (Set.Icc u₁ u₂) :=
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow _)).continuousOn
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc' hu₁₂ hcont ⟨hhigh.le, hlow.le⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₁ huIcc.1
  refine ⟨fun s ↦ if s = i₀ then u else 1,
    fun s ↦ by by_cases hs : s = i₀ <;> simp [hs, hu_pos], ?_⟩
  rw [hfac K]
  change _ • (N.oneSpeciesPoly i₀ K ((fun s ↦ if s = i₀ then u else 1) i₀) • v) = 0
  simp [hu0]

/-- **MST sufficiency (part 2)**: under conditions (2)(a) and (2)(b), there exists a mass-action
kinetics admitting a positive steady state. -/
theorem exists_posEquilibria_of_hasMstPattern [Fintype S] (hrank : N.rank = 1) {i₀ : S}
    (hne : (N.projOneSpeciesReactions i₀).Nonempty)
    (hpat : ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀))
    (hagree : N.ReactantsAgreeOutside i₀) :
    ∃ K : MassActionKinetics N, (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty := by
  obtain ⟨_, _, _, _, hrv⟩ := N.rank_one_basis_at hrank hne
  have hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀ := fun r hr ↦ (hrv r hr).2
  let R := N.projOneSpeciesReactions i₀
  obtain ⟨hp, k₀, hk | hk | hk | hk⟩ := hpat
  · obtain ⟨hk0, hkb, hleft⟩ := hk
    obtain ⟨K, hK⟩ := N.exists_oneSpeciesCoeff_sign k₀ hkb 1 (Or.inl rfl)
    have hk_eq : k₀ = ⟨0, by omega⟩ := Fin.ext hk0
    rw [one_mul, hk_eq] at hK
    have hlt_last : (0 : ℕ) < (oneSpeciesReactants R).card - 1 :=
      Nat.sub_pos_of_lt (lt_of_lt_of_le one_lt_two hp)
    exact ⟨K, N.exists_pos_root_of_end_signs hrank hne hagree K hp hK
      (N.oneSpeciesCoeff_neg_of_arrowSign_left K hrall (oneSpeciesOrderEmb_mem R _)
        (hleft ⟨(oneSpeciesReactants R).card - 1,
          Nat.sub_lt (lt_of_lt_of_le zero_lt_two hp) zero_lt_one⟩ hlt_last))⟩
  · obtain ⟨hkp, hkb, hright⟩ := hk
    obtain ⟨K, hK⟩ := N.exists_oneSpeciesCoeff_sign k₀ hkb (-1) (Or.inr rfl)
    have hp' : 2 ≤ (oneSpeciesReactants R).card := hp
    have hkp' : k₀.1 + 1 = (oneSpeciesReactants R).card := hkp
    have hk_eq : k₀ = ⟨(oneSpeciesReactants R).card - 1,
        Nat.sub_lt (lt_of_lt_of_le zero_lt_two hp') zero_lt_one⟩ :=
      Fin.ext (by change k₀.1 = (oneSpeciesReactants R).card - 1; omega)
    rw [hk_eq] at hK
    have hlt_zero : (0 : ℕ) < k₀.1 := by omega
    exact ⟨K, N.exists_pos_root_of_end_signs hrank hne hagree K hp
      (N.oneSpeciesCoeff_pos_of_arrowSign_right K hrall (oneSpeciesOrderEmb_mem R _)
        (hright ⟨0, lt_of_lt_of_le zero_lt_two hp⟩ hlt_zero))
      (by linarith)⟩
  · obtain ⟨hk0, hkp, _, hright, hleft⟩ := hk
    let K : MassActionKinetics N := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
    have hlt_last : k₀.1 < (oneSpeciesReactants R).card - 1 := by
      change k₀.1 < (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card - 1; omega
    exact ⟨K, N.exists_pos_root_of_end_signs hrank hne hagree K hp
      (N.oneSpeciesCoeff_pos_of_arrowSign_right K hrall (oneSpeciesOrderEmb_mem R _)
        (hright ⟨0, lt_of_lt_of_le zero_lt_two hp⟩ hk0))
      (N.oneSpeciesCoeff_neg_of_arrowSign_left K hrall (oneSpeciesOrderEmb_mem R _)
        (hleft ⟨(oneSpeciesReactants R).card - 1,
          Nat.sub_lt (lt_of_lt_of_le zero_lt_two hp) zero_lt_one⟩ hlt_last))⟩
  · obtain ⟨hkp, hright, hleft⟩ := hk
    let K : MassActionKinetics N := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
    have hle_zero : (0 : ℕ) ≤ k₀.1 := Nat.zero_le _
    have hlt_last : k₀.1 < (oneSpeciesReactants R).card - 1 := by
      change k₀.1 < (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card - 1; omega
    exact ⟨K, N.exists_pos_root_of_end_signs hrank hne hagree K hp
      (N.oneSpeciesCoeff_pos_of_arrowSign_right K hrall (oneSpeciesOrderEmb_mem R _)
        (hright ⟨0, lt_of_lt_of_le zero_lt_two hp⟩ hle_zero))
      (N.oneSpeciesCoeff_neg_of_arrowSign_left K hrall (oneSpeciesOrderEmb_mem R _)
        (hleft ⟨(oneSpeciesReactants R).card - 1,
          Nat.sub_lt (lt_of_lt_of_le zero_lt_two hp) zero_lt_one⟩ hlt_last))⟩

end RankOneFactorization


end ReactionNetwork

end Dynamics
