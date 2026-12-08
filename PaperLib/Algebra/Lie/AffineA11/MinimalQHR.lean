module

public import PaperLib.Algebra.Lie.AffineA11.AffineA11Characters

/-!
# Minimal Quantum Hamiltonian Reduction from $\widehat{A}(1,1)$ to Small $N=4$ Algebras

Packages complex `ZMod 2`-graded modules over `SmallN4SCA ℂ σ` (`SmallN4Supermodule σ`), proves
general representation-theoretic and character positivity theorems under standard Lean axioms, and
formalizes the Kac--Roan--Wakimoto / Arakawa minimal quantum Hamiltonian reduction pillar for
$\widehat{A}(1,1)$ associated with the highest root nilpotent $f_\theta = e_{-\theta}$ and grading
element $x_{\mathrm{QHR}} = \frac{1}{2}\theta$.

1. **Standard-Lean-axioms module operations, positivity, and sharpness**:
   - `SmallN4Supermodule`: bundled `SmallN4SCA ℂ σ`-supermodule with constructors `zero`, `irred`,
     `parityShift`, and `prod` (`M ⊕ N`), equivalence `Equiv`, `IsZero`, `IsIrreducible`,
     `HasFiniteWeightSpaces`, `IsPositiveEnergyAt`, `SummableAt`, and normalized character `char`.
   - `SmallN4Supermodule.not_isIrreducible_zero`, `SmallN4Supermodule.prod_isIrreducible_iff`:
     the zero module is not irreducible, and a direct sum `V₁.prod V₂` is irreducible iff one
     summand is irreducible and the other is zero.
   - `SmallN4Supermodule.isZero_of_char_true_eq_zero`: positive-energy positivity theorem proving
     that any `SmallN4Supermodule σ` with finite-dimensional weight spaces, positive-energy weight
     decomposition, summable `(+)` character at `(I, -I / 4)`, and `V.char true I (-I / 4) = 0` is
     zero (`V.IsZero`).
   - `SmallN4Supermodule.exists_not_isZero_of_char_false_eq_zero`: hypothesis-sharpness
     counterexample showing that replacing `sign = true` (`ch^{(+)}`) by `sign = false` (`ch^{(-)}`)
     falsifies positivity due to boson--fermion cancellation on `L(0, 0, 0; 0) ⊕ Π L(0, 0, 0; 0)`.
2. **Canonical published external pillars (`megatheorem`) and corollaries**:
   - `bilinearForm_add_rho_self_eq_zero_iff`, `bilinearForm_integrableWeight_add_rho_self`,
     `bilinearForm_principalAdmissibleWeight_add_rho_self`,
     `exists_noncritical_not_casimirNormalized`: standard-Lean-axioms Sugawara Casimir
     normalization equivalence, automatic satisfaction on integrable and principal admissible
     weights, and Casimir-normalization sharpness.
   - `kac_roan_wakimoto_minimal_qhr`: Kac--Roan--Wakimoto / Arakawa minimal QHR existence,
     positive-energy weight decomposition, Euler--Poincaré character specialization, and
     irreducibility for non-$\alpha_0$-integrable principal admissible weights under
     `lam.lam0 ≠ 0` and `bilinearForm (lam + rho) (lam + rho) = 0`.
   - `arakawa_kac_wakimoto_minimal_qhr_irred`, `qhrReducedModule`,
     `qhrReducedModule_one_eq_parityShift`, `qhrReducedModule_isZero_of_isIntegrableAt_alpha0`:
     canonical reduced module family $H(L(\lambda; p_0))$, Arakawa--KRW irreducibility corollary,
     parity-shift identity, and Wakimoto's vanishing theorem when `lam` is integrable at
     $\alpha_0$, derived from `kac_roan_wakimoto_minimal_qhr`,
     `kac_wakimoto_a11_alpha0_integrable_wall_limit`, `tendsto_a11Denom_qhrReg_zero`, and
     `SmallN4Supermodule.isZero_of_char_true_eq_zero`.

## Main declarations

- `PaperLib.Algebra.Lie.AffineA11.SmallN4Supermodule`,
  `PaperLib.Algebra.Lie.AffineA11.SmallN4Supermodule.not_isIrreducible_zero`,
  `PaperLib.Algebra.Lie.AffineA11.SmallN4Supermodule.prod_isIrreducible_iff`,
  `PaperLib.Algebra.Lie.AffineA11.SmallN4Supermodule.isZero_of_char_true_eq_zero`,
  `PaperLib.Algebra.Lie.AffineA11.SmallN4Supermodule.exists_not_isZero_of_char_false_eq_zero`
- `PaperLib.Algebra.Lie.AffineA11.bilinearForm_add_rho_self_eq_zero_iff`,
  `PaperLib.Algebra.Lie.AffineA11.bilinearForm_integrableWeight_add_rho_self`,
  `PaperLib.Algebra.Lie.AffineA11.bilinearForm_principalAdmissibleWeight_add_rho_self`,
  `PaperLib.Algebra.Lie.AffineA11.exists_noncritical_not_casimirNormalized`
- `PaperLib.Algebra.Lie.AffineA11.kac_roan_wakimoto_minimal_qhr`,
  `PaperLib.Algebra.Lie.AffineA11.arakawa_kac_wakimoto_minimal_qhr_irred`,
  `PaperLib.Algebra.Lie.AffineA11.qhrReducedModule`,
  `PaperLib.Algebra.Lie.AffineA11.qhrReducedModule_one_eq_parityShift`,
  `PaperLib.Algebra.Lie.AffineA11.qhrReducedModule_isZero_of_isIntegrableAt_alpha0`

## References

- V. G. Kac, S.-S. Roan, M. Wakimoto, *Quantum reduction for affine superalgebras*, Commun. Math.
  Phys. 241 (2003), 307--342, §2.2 & Thm. 2.4.
- V. G. Kac, M. Wakimoto, *Quantum reduction and representation theory of superconformal algebras*,
  Adv. Math. 185 (2004), 400--458 (and Corrigendum, Adv. Math. 193 (2005), 453--455); *On
  rationality of $W$-algebras*, Transform. Groups 13 (2008), 671--713, Thm. 6.2.
- T. Arakawa, *Representation theory of superconformal algebras and the Kac--Roan--Wakimoto
  conjecture*, Duke Math. J. 130 (2005), 435--478, Thm. 6.7.
-/

public section

noncomputable section

namespace PaperLib.Algebra.Lie.AffineA11

open Superalgebra LieSuperalgebra Complex ModularForm Filter Set Topology
open PaperLib.Algebra.Vertex.SmallN4
open scoped DirectSum Real ModularForm

/-! ### 1. Bundled Complex `SmallN4SCA`-Supermodules and Standard Operations -/

/-- Bundled complex `ZMod 2`-graded representation of `SmallN4SCA ℂ σ`. -/
structure SmallN4Supermodule (σ : SmallN4Sector) where
  /-- Underlying complex vector space. -/
  Carrier : Type
  /-- Additive group structure on `Carrier`. -/
  [instAddCommGroup : AddCommGroup Carrier]
  /-- Complex vector space structure on `Carrier`. -/
  [instModule : Module ℂ Carrier]
  /-- `ZMod 2`-parity grading on `Carrier`. -/
  grading : ZMod 2 → Submodule ℂ Carrier
  /-- Direct-sum decomposition `Carrier = grading 0 ⊕ grading 1`. -/
  [instDecomposition : DirectSum.Decomposition grading]
  /-- Graded Lie supermodule action of `SmallN4SCA ℂ σ`. -/
  [instLieSupermodule : GradedLieSupermodule ℂ (smallN4Grading ℂ σ) grading]

attribute [instance] SmallN4Supermodule.instAddCommGroup SmallN4Supermodule.instModule
  SmallN4Supermodule.instDecomposition SmallN4Supermodule.instLieSupermodule

namespace SmallN4Supermodule

/-- Degree-`0` graded isomorphism between two bundled `SmallN4Supermodule σ`s. -/
abbrev Equiv {σ : SmallN4Sector} (V W : SmallN4Supermodule σ) :=
  LieSupermoduleEquiv (smallN4Grading ℂ σ) V.grading W.grading

/-- A `SmallN4Supermodule σ` is zero when its underlying carrier is a subsingleton. -/
def IsZero {σ : SmallN4Sector} (V : SmallN4Supermodule σ) : Prop :=
  Subsingleton V.Carrier

theorem isZero_iff {σ : SmallN4Sector} (V : SmallN4Supermodule σ) :
    V.IsZero ↔ Subsingleton V.Carrier := Iff.rfl

/-- Graded irreducibility of a bundled `SmallN4Supermodule σ`. -/
def IsIrreducible {σ : SmallN4Sector} (V : SmallN4Supermodule σ) : Prop :=
  GradedLieSupermodule.IsIrreducible ℂ (smallN4Grading ℂ σ) V.grading

theorem isIrreducible_iff {σ : SmallN4Sector} (V : SmallN4Supermodule σ) :
    V.IsIrreducible ↔ GradedLieSupermodule.IsIrreducible ℂ (smallN4Grading ℂ σ) V.grading := Iff.rfl

/-- Finite-dimensionality of all Cartan weight spaces of `V`. -/
def HasFiniteWeightSpaces {σ : SmallN4Sector} (V : SmallN4Supermodule σ) : Prop :=
  LieSuperalgebra.HasFiniteWeightSpaces (smallN4Triangular ℂ σ) V.grading

theorem hasFiniteWeightSpaces_iff {σ : SmallN4Sector} (V : SmallN4Supermodule σ) :
    V.HasFiniteWeightSpaces ↔
      LieSuperalgebra.HasFiniteWeightSpaces (smallN4Triangular ℂ σ) V.grading :=
  Iff.rfl

/-- Positive-energy Cartan weight-space decomposition of `V` anchored at `(c₀, h₀, s₀)`: the weight
spaces span `V`, and every nonzero weight space has weight
`smallN4Weight ℂ σ c₀ (h₀ + n / 2) (s₀ + k)` for some `n : ℕ` and `k : ℤ`. -/
def IsPositiveEnergyAt {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (c₀ h₀ s₀ : ℂ) : Prop :=
  (⨆ mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ,
      weightSpace (smallN4Triangular ℂ σ) V.grading mu = ⊤) ∧
    ∀ mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ,
      weightSpace (smallN4Triangular ℂ σ) V.grading mu ≠ ⊥ →
      ∃ (n : ℕ) (k : ℤ),
        mu = smallN4Weight ℂ σ c₀ (h₀ + (n : ℂ) / 2) (s₀ + (k : ℂ))

theorem isPositiveEnergyAt_iff {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (c₀ h₀ s₀ : ℂ) :
    V.IsPositiveEnergyAt c₀ h₀ s₀ ↔
      (⨆ mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ,
          weightSpace (smallN4Triangular ℂ σ) V.grading mu = ⊤) ∧
        ∀ mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ,
          weightSpace (smallN4Triangular ℂ σ) V.grading mu ≠ ⊥ →
          ∃ (n : ℕ) (k : ℤ),
            mu = smallN4Weight ℂ σ c₀ (h₀ + (n : ℂ) / 2) (s₀ + (k : ℂ)) :=
  Iff.rfl

/-- Summability of the `(±)` character weight series of `V` at `(τ, z)`. -/
def SummableAt {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (sign : Bool) (τ z : ℂ) : Prop :=
  Summable fun mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ ↦
    ((weightEvenDim (smallN4Triangular ℂ σ) V.grading mu : ℂ) +
      (if sign then (1 : ℂ) else -1) *
        (weightOddDim (smallN4Triangular ℂ σ) V.grading mu : ℂ)) *
      smallN4WeightVal σ τ z mu

theorem summableAt_iff {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (sign : Bool) (τ z : ℂ) :
    V.SummableAt sign τ z ↔
      Summable fun mu : ↥(smallN4Triangular ℂ σ).H →ₗ[ℂ] ℂ ↦
        ((weightEvenDim (smallN4Triangular ℂ σ) V.grading mu : ℂ) +
          (if sign then (1 : ℂ) else -1) *
            (weightOddDim (smallN4Triangular ℂ σ) V.grading mu : ℂ)) *
          smallN4WeightVal σ τ z mu :=
  Iff.rfl

/-- Normalized `(±)` character of `V` at `(τ, z)`. -/
def char {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (sign : Bool) (τ z : ℂ) : ℂ :=
  smallN4Char σ sign V.grading τ z

theorem char_def {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (sign : Bool) (τ z : ℂ) :
    V.char sign τ z = smallN4Char σ sign V.grading τ z := (rfl)

private def zeroGrading : ZMod 2 → Submodule ℂ PUnit.{1} := fun _ ↦ ⊥

private instance zeroDecomposition : DirectSum.Decomposition zeroGrading :=
  DirectSum.Decomposition.ofLinearMap zeroGrading 0
    (LinearMap.ext fun x ↦ Subsingleton.elim _ x)
    (DirectSum.linearMap_ext ℂ fun _ ↦ LinearMap.ext fun y ↦ by
      rw [show y = 0 from Subtype.ext rfl]; simp)

@[instance_reducible]
private def zeroLieSupermodule (σ : SmallN4Sector) :
    GradedLieSupermodule ℂ (smallN4Grading ℂ σ) zeroGrading where
  act := 0
  act_mem_grading := fun {_ _ _ _} _ _ ↦ Submodule.zero_mem _
  act_bracket := fun {_ _ _ _} _ _ _ ↦ Subsingleton.elim _ _

/-- The zero `SmallN4Supermodule σ` on `PUnit`. -/
def zero (σ : SmallN4Sector) : SmallN4Supermodule σ where
  Carrier := PUnit.{1}
  grading := zeroGrading
  instDecomposition := zeroDecomposition
  instLieSupermodule := zeroLieSupermodule σ

/-- Bundled irreducible highest-weight `SmallN4SCA ℂ σ`-module `L(c, h, s; p₀)`. -/
@[expose] def irred (σ : SmallN4Sector) (c h s : ℂ) (p₀ : ZMod 2) : SmallN4Supermodule σ where
  Carrier := SmallN4Irred ℂ σ c h s p₀
  grading := smallN4IrredGrading ℂ σ c h s p₀

/-- Parity-reversed `SmallN4Supermodule σ` (`Π V`). -/
@[expose] def parityShift {σ : SmallN4Sector} (V : SmallN4Supermodule σ) :
    SmallN4Supermodule σ where
  Carrier := V.Carrier
  grading := LieSuperalgebra.parityShift V.grading

/-- Direct sum `V ⊕ W` of two `SmallN4Supermodule σ`s. -/
@[expose] def prod {σ : SmallN4Sector} (V W : SmallN4Supermodule σ) : SmallN4Supermodule σ where
  Carrier := V.Carrier × W.Carrier
  grading := prodGrading V.grading W.grading

theorem isZero_zero (σ : SmallN4Sector) : (zero σ).IsZero := by
  rw [isZero_iff, zero]
  infer_instance

/-- The zero `SmallN4Supermodule σ` is never irreducible. -/
theorem not_isIrreducible_zero (σ : SmallN4Sector) : ¬ (zero σ).IsIrreducible := fun hirr ↦
  @false_of_nontrivial_of_subsingleton (zero σ).Carrier hirr.nontrivial (isZero_zero σ)

theorem isIrreducible_irred (σ : SmallN4Sector) (c h s : ℂ) (p₀ : ZMod 2) :
    (irred σ c h s p₀).IsIrreducible :=
  instIsIrreducibleSmallN4IrredGrading ℂ σ c h s p₀

theorem not_isZero_of_isIrreducible {σ : SmallN4Sector} {V : SmallN4Supermodule σ}
    (hV : V.IsIrreducible) : ¬ V.IsZero := fun hsub ↦
  @false_of_nontrivial_of_subsingleton V.Carrier hV.nontrivial hsub

theorem not_isZero_irred (σ : SmallN4Sector) (c h s : ℂ) (p₀ : ZMod 2) :
    ¬ (irred σ c h s p₀).IsZero :=
  not_isZero_of_isIrreducible (isIrreducible_irred σ c h s p₀)

theorem isZero_congr {σ : SmallN4Sector} {V W : SmallN4Supermodule σ} (e : V.Equiv W) :
    V.IsZero ↔ W.IsZero :=
  e.toLinearEquiv.toEquiv.subsingleton_congr

private theorem isIrreducible_of_equiv {σ : SmallN4Sector} {V W : SmallN4Supermodule σ}
    (e : V.Equiv W) (h : V.IsIrreducible) : W.IsIrreducible where
  nontrivial := by
    obtain ⟨v₁, v₂, hne⟩ := h.nontrivial
    exact ⟨e v₁, e v₂, fun heq ↦ hne (e.injective heq)⟩
  eq_bot_or_eq_top N hN := by
    let P : Submodule ℂ V.Carrier := N.comap e.toLinearMap
    have hP : IsLieSuperSubmodule (smallN4Grading ℂ σ) V.grading P :=
      ⟨fun i v hv ↦ by
        change e (proj V.grading i v) ∈ N
        have heproj : e (proj V.grading i v) = proj W.grading i (e v) := by
          have hsum : e (proj V.grading 0 v) + e (proj V.grading 1 v) = e v := by
            rw [← map_add, proj_zero_add_proj_one]
          rcases eq_zero_or_eq_one i with rfl | rfl
          · conv_rhs => rw [← hsum, map_add]
            rw [proj_of_mem_same _ (e.map_mem (proj_mem V.grading 0 v)),
              proj_of_mem_ne _ (e.map_mem (proj_mem V.grading 1 v)) (by decide), add_zero]
          · conv_rhs => rw [← hsum, map_add]
            rw [proj_of_mem_ne _ (e.map_mem (proj_mem V.grading 0 v)) (by decide),
              proj_of_mem_same _ (e.map_mem (proj_mem V.grading 1 v)), zero_add]
        rw [heproj]
        exact hN.1 i (e v) hv,
       fun x v hv ↦ by
        change e (GradedLieSupermodule.act (smallN4Grading ℂ σ) V.grading x v) ∈ N
        rw [e.map_act]
        exact hN.2 x (e v) hv⟩
    rcases h.eq_bot_or_eq_top P hP with hbot | htop
    · refine Or.inl (le_antisymm (fun w hw ↦ ?_) bot_le)
      have hm : e.symm w ∈ P := by change e (e.symm w) ∈ N; rwa [e.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hm
      rw [Submodule.mem_bot, ← e.apply_symm_apply w, hm, map_zero]
    · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
      have hm : e.symm w ∈ P := htop ▸ Submodule.mem_top
      change e (e.symm w) ∈ N at hm
      rwa [e.apply_symm_apply] at hm

theorem isIrreducible_congr {σ : SmallN4Sector} {V W : SmallN4Supermodule σ} (e : V.Equiv W) :
    V.IsIrreducible ↔ W.IsIrreducible :=
  ⟨isIrreducible_of_equiv e, isIrreducible_of_equiv e.symm⟩

theorem isIrreducible_parityShift {σ : SmallN4Sector} (V : SmallN4Supermodule σ) :
    V.parityShift.IsIrreducible ↔ V.IsIrreducible := by
  have hsub : ∀ N : Submodule ℂ V.Carrier,
      IsLieSuperSubmodule (smallN4Grading ℂ σ) (LieSuperalgebra.parityShift V.grading) N ↔
        IsLieSuperSubmodule (smallN4Grading ℂ σ) V.grading N := fun N ↦ by
    have hproj : ∀ (i : ZMod 2) (v : V.Carrier),
        proj (LieSuperalgebra.parityShift V.grading) i v = proj V.grading (i + 1) v := by
      intro i v
      have hsum : proj V.grading 0 v + proj V.grading 1 v = v := proj_zero_add_proj_one V.grading v
      rcases eq_zero_or_eq_one i with rfl | rfl
      · conv_lhs => rw [← hsum, map_add]
        have h0 : proj V.grading 0 v ∈ LieSuperalgebra.parityShift V.grading 1 := by
          rw [mem_parityShift_iff, show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem _ 0 v
        have h1 : proj V.grading 1 v ∈ LieSuperalgebra.parityShift V.grading 0 := by
          rw [mem_parityShift_iff, zero_add]; exact proj_mem _ 1 v
        rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add, zero_add]
      · conv_lhs => rw [← hsum, map_add]
        have h0 : proj V.grading 0 v ∈ LieSuperalgebra.parityShift V.grading 1 := by
          rw [mem_parityShift_iff, show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem _ 0 v
        have h1 : proj V.grading 1 v ∈ LieSuperalgebra.parityShift V.grading 0 := by
          rw [mem_parityShift_iff, zero_add]; exact proj_mem _ 1 v
        rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero,
          show (1 : ZMod 2) + 1 = 0 by decide]
    constructor <;> rintro ⟨hg, ha⟩
    · refine ⟨fun i v hv ↦ ?_, ha⟩
      have hmem := hg (i + 1) v hv
      change proj (LieSuperalgebra.parityShift V.grading) (i + 1) v ∈ N at hmem
      rwa [hproj, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero] at hmem
    · refine ⟨fun i v hv ↦ ?_, ha⟩
      change proj (LieSuperalgebra.parityShift V.grading) i v ∈ N
      rw [hproj]
      exact hg (i + 1) v hv
  exact ⟨fun h ↦ ⟨h.nontrivial, fun N hN ↦ h.eq_bot_or_eq_top N ((hsub N).mpr hN)⟩,
    fun h ↦ ⟨h.nontrivial, fun N hN ↦ h.eq_bot_or_eq_top N ((hsub N).mp hN)⟩⟩

theorem char_congr {σ : SmallN4Sector} {V W : SmallN4Supermodule σ} (e : V.Equiv W)
    (sign : Bool) (τ z : ℂ) : V.char sign τ z = W.char sign τ z :=
  smallN4Char_congr e τ z

theorem char_parityShift {σ : SmallN4Sector} (V : SmallN4Supermodule σ) (sign : Bool) (τ z : ℂ) :
    V.parityShift.char sign τ z = (if sign then (1 : ℂ) else -1) * V.char sign τ z :=
  smallN4Char_parityShift σ sign V.grading τ z

@[simp] theorem char_zero (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) :
    (zero σ).char sign τ z = 0 := by
  have : Subsingleton (zero σ).Carrier := isZero_zero σ
  have h0 : ∀ mu, weightEvenDim (smallN4Triangular ℂ σ) (zero σ).grading mu = 0 ∧
      weightOddDim (smallN4Triangular ℂ σ) (zero σ).grading mu = 0 := fun mu ↦ by
    rw [weightEvenDim_def, weightOddDim_def]
    exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩
  rw [char_def, smallN4Char_def, signedCharacter_def]
  cases sign <;> simp [character_def, superCharacter_def, (h0 _).1, (h0 _).2]

theorem char_irred_zero (σ : SmallN4Sector) (sign : Bool) (p₀ : ZMod 2) (τ z : ℂ) :
    (irred σ 0 0 0 p₀).char sign τ z = if sign ∨ p₀ = 0 then 1 else -1 :=
  smallN4Char_irred_zero σ sign p₀ τ z

theorem char_prod {σ : SmallN4Sector} {V W : SmallN4Supermodule σ}
    (hV : V.HasFiniteWeightSpaces) (hW : W.HasFiniteWeightSpaces)
    (sign : Bool) (τ z : ℂ) (hsV : V.SummableAt sign τ z) (hsW : W.SummableAt sign τ z) :
    (V.prod W).char sign τ z = V.char sign τ z + W.char sign τ z := by
  rw [char_def, char_def, char_def, smallN4Char_def, smallN4Char_def, smallN4Char_def]
  exact signedCharacter_prodGrading (smallN4Triangular ℂ σ) V.grading hV hW sign
    (smallN4WeightVal σ τ z) hsV hsW

/-- Every zero `SmallN4Supermodule σ` is graded-isomorphic to `zero σ`. -/
def equivZeroOfIsZero {σ : SmallN4Sector} {V : SmallN4Supermodule σ} (hV : V.IsZero) :
    V.Equiv (zero σ) :=
  have h1 : Subsingleton V.Carrier := hV
  have h2 : Subsingleton (zero σ).Carrier := isZero_zero σ
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun v ↦ @Subsingleton.elim _ h1 _ v
    right_inv := fun u ↦ @Subsingleton.elim _ h2 _ u
    map_add' := fun _ _ ↦ @Subsingleton.elim _ h2 _ _
    map_smul' := fun _ _ ↦ @Subsingleton.elim _ h2 _ _
    map_mem' := fun {_ _} _ ↦ zero_mem _
    map_act' := fun _ _ ↦ @Subsingleton.elim _ h2 _ _ }

theorem equivZeroOfIsZero_apply {σ : SmallN4Sector} {V : SmallN4Supermodule σ} (hV : V.IsZero)
    (v : V.Carrier) : equivZeroOfIsZero hV v = 0 := by rfl

@[simp] theorem char_eq_zero_of_isZero {σ : SmallN4Sector} {V : SmallN4Supermodule σ}
    (hV : V.IsZero) (sign : Bool) (τ z : ℂ) : V.char sign τ z = 0 := by
  rw [char_congr (equivZeroOfIsZero hV), char_zero]

/-- Direct-sum irreducibility dichotomy: `V.prod W` is irreducible iff
`(V.IsIrreducible ∧ W.IsZero)` or `(V.IsZero ∧ W.IsIrreducible)`. -/
theorem prod_isIrreducible_iff {σ : SmallN4Sector} (V W : SmallN4Supermodule σ) :
    (V.prod W).IsIrreducible ↔
      (V.IsIrreducible ∧ W.IsZero) ∨ (V.IsZero ∧ W.IsIrreducible) := by
  have hproj : ∀ (i : ZMod 2) (vw : V.Carrier × W.Carrier),
      proj (prodGrading V.grading W.grading) i vw =
        (proj V.grading i vw.1, proj W.grading i vw.2) := fun i vw ↦ by
    have hsum : (proj V.grading 0 vw.1, proj W.grading 0 vw.2) +
        (proj V.grading 1 vw.1, proj W.grading 1 vw.2) = vw :=
      Prod.ext (proj_zero_add_proj_one V.grading vw.1) (proj_zero_add_proj_one W.grading vw.2)
    have h0 : (proj V.grading 0 vw.1, proj W.grading 0 vw.2) ∈
        prodGrading V.grading W.grading 0 := ⟨proj_mem _ 0 _, proj_mem _ 0 _⟩
    have h1 : (proj V.grading 1 vw.1, proj W.grading 1 vw.2) ∈
        prodGrading V.grading W.grading 1 := ⟨proj_mem _ 1 _, proj_mem _ 1 _⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · conv_lhs => rw [← hsum, map_add]
      rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
    · conv_lhs => rw [← hsum, map_add]
      rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]
  constructor
  · intro hirr
    have hirr' : GradedLieSupermodule.IsIrreducible ℂ (smallN4Grading ℂ σ)
        (prodGrading V.grading W.grading) := hirr
    let N₁ : Submodule ℂ (V.Carrier × W.Carrier) := (⊤ : Submodule ℂ V.Carrier).prod ⊥
    have hN₁ : IsLieSuperSubmodule (smallN4Grading ℂ σ) (prodGrading V.grading W.grading) N₁ :=
      ⟨fun i vw hvw ↦ by
        rw [hproj]
        have hw0 : vw.2 = 0 := (Submodule.mem_bot ℂ).mp hvw.2
        rw [hw0, map_zero]
        exact ⟨trivial, Submodule.zero_mem ⊥⟩,
       fun x vw hvw ↦ by
        rw [prodGrading_act]
        have hw0 : vw.2 = 0 := (Submodule.mem_bot ℂ).mp hvw.2
        rw [hw0, map_zero]
        exact ⟨trivial, Submodule.zero_mem ⊥⟩⟩
    rcases hirr'.eq_bot_or_eq_top N₁ hN₁ with hbot | htop
    · right
      have hV0 : V.IsZero := ⟨fun v₁ v₂ ↦ by
        have hv1 : (v₁, (0 : W.Carrier)) ∈ (⊥ : Submodule ℂ (V.Carrier × W.Carrier)) :=
          hbot ▸ ⟨trivial, rfl⟩
        have hv2 : (v₂, (0 : W.Carrier)) ∈ (⊥ : Submodule ℂ (V.Carrier × W.Carrier)) :=
          hbot ▸ ⟨trivial, rfl⟩
        rw [Submodule.mem_bot] at hv1 hv2
        exact (Prod.mk.inj hv1).1.trans (Prod.mk.inj hv2).1.symm⟩
      have : Subsingleton V.Carrier := hV0
      let e : (V.prod W).Equiv W :=
        { toFun := Prod.snd
          invFun := fun w ↦ (0, w)
          left_inv := fun ⟨v, _⟩ ↦ Prod.ext (Subsingleton.elim 0 v) rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_mem' := fun {_ _} h ↦ h.2
          map_act' := fun _ _ ↦ rfl }
      exact ⟨hV0, (isIrreducible_congr e).mp hirr⟩
    · left
      have hW0 : W.IsZero := ⟨fun w₁ w₂ ↦ by
        have hw1 : ((0 : V.Carrier), w₁) ∈ N₁ := htop.symm ▸ trivial
        have hw2 : ((0 : V.Carrier), w₂) ∈ N₁ := htop.symm ▸ trivial
        have h1 : w₁ = 0 := (Submodule.mem_bot ℂ).mp hw1.2
        have h2 : w₂ = 0 := (Submodule.mem_bot ℂ).mp hw2.2
        exact h1.trans h2.symm⟩
      have : Subsingleton W.Carrier := hW0
      let e : (V.prod W).Equiv V :=
        { toFun := Prod.fst
          invFun := fun v ↦ (v, 0)
          left_inv := fun ⟨_, w⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 w)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_mem' := fun {_ _} h ↦ h.1
          map_act' := fun _ _ ↦ rfl }
      exact ⟨(isIrreducible_congr e).mp hirr, hW0⟩
  · rintro (⟨hV, hW0⟩ | ⟨hV0, hW⟩)
    · have : Subsingleton W.Carrier := hW0
      let e : V.Equiv (V.prod W) :=
        { toFun := fun v ↦ (v, 0)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, w⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 w)
          map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
          map_smul' := fun c _ ↦ Prod.ext rfl (smul_zero c).symm
          map_mem' := fun {_ _} hv ↦ ⟨hv, zero_mem _⟩
          map_act' := fun _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _) }
      exact (isIrreducible_congr e).mp hV
    · have : Subsingleton V.Carrier := hV0
      let e : W.Equiv (V.prod W) :=
        { toFun := fun w ↦ (0, w)
          invFun := Prod.snd
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨v, _⟩ ↦ Prod.ext (Subsingleton.elim 0 v) rfl
          map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
          map_smul' := fun c _ ↦ Prod.ext (smul_zero c).symm rfl
          map_mem' := fun {_ _} hw ↦ ⟨zero_mem _, hw⟩
          map_act' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
      exact (isIrreducible_congr e).mp hW

/-! ### 2. Positive-Energy Character Positivity and Supercharacter Sharpness -/

/-- **Positive-energy character positivity (under standard Lean axioms)**: if a
`SmallN4Supermodule σ` has finite-dimensional weight spaces, positive-energy Cartan weight
decomposition `IsPositiveEnergyAt c₀ h₀ s₀`, summable `(+)` character at `(τ, z) = (I, -I / 4)`,
and `V.char true I (-I / 4) = 0`, then `V.IsZero`. -/
theorem isZero_of_char_true_eq_zero {σ : SmallN4Sector} {V : SmallN4Supermodule σ}
    {c₀ h₀ s₀ : ℂ} (hfin : V.HasFiniteWeightSpaces) (hpos : V.IsPositiveEnergyAt c₀ h₀ s₀)
    (hsum : V.SummableAt true I (-I / 4)) (hchar : V.char true I (-I / 4) = 0) :
    V.IsZero := by
  let D := smallN4Triangular ℂ σ
  let C₀ : ℂ := cexp (2 * π * I * I * (h₀ - c₀ / 24) + 2 * π * I * (-I / 4) * s₀)
  have hC₀_ne : C₀ ≠ 0 := Complex.exp_ne_zero _
  let d : (↥D.H →ₗ[ℂ] ℂ) → ℕ := fun mu ↦
    weightEvenDim D V.grading mu + weightOddDim D V.grading mu
  have hd_zero_of_bot : ∀ mu, weightSpace D V.grading mu = ⊥ → d mu = 0 := fun mu hbot ↦ by
    dsimp only [d]
    rw [weightEvenDim_def, weightOddDim_def, hbot, bot_inf_eq, bot_inf_eq,
      Module.finrank_zero_of_subsingleton, zero_add]
  have hterm_real : ∀ mu, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ d mu = 0) ∧
      ((weightEvenDim D V.grading mu : ℂ) + (weightOddDim D V.grading mu : ℂ)) *
        smallN4WeightVal σ I (-I / 4) mu = C₀ * (r : ℂ) := by
    intro mu
    by_cases hbot : weightSpace D V.grading mu = ⊥
    · refine ⟨0, le_rfl, ⟨fun _ ↦ hd_zero_of_bot mu hbot, fun _ ↦ rfl⟩, ?_⟩
      have hd0 : weightEvenDim D V.grading mu + weightOddDim D V.grading mu = 0 :=
        hd_zero_of_bot mu hbot
      have he0 : weightEvenDim D V.grading mu = 0 := by omega
      have ho0 : weightOddDim D V.grading mu = 0 := by omega
      simp [he0, ho0]
    · obtain ⟨n, k, hmu_eq⟩ := hpos.2 mu hbot
      let E : ℝ := Real.exp (-π * (n : ℝ) + π * (k : ℝ) / 2)
      have hE_pos : 0 < E := Real.exp_pos _
      refine ⟨(d mu : ℝ) * E, by positivity, ?_, ?_⟩
      · simp [hE_pos.ne']
      · have hval : smallN4WeightVal σ I (-I / 4) mu = C₀ * (E : ℂ) := by
          rw [hmu_eq, smallN4WeightVal_smallN4Weight]
          dsimp only [C₀, E]
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          have hI2 : (I : ℂ) * I = -1 := I_mul_I
          calc 2 * π * I * I * (h₀ + (n : ℂ) / 2 - c₀ / 24) +
                2 * π * I * (-I / 4) * (s₀ + (k : ℂ))
              = (2 * π * I * I * (h₀ - c₀ / 24) + 2 * π * I * (-I / 4) * s₀) +
                (I * I) * (π * (n : ℂ) - π * (k : ℂ) / 2) := by ring
            _ = (2 * π * I * I * (h₀ - c₀ / 24) + 2 * π * I * (-I / 4) * s₀) +
                ↑(-π * (n : ℝ) + π * (k : ℝ) / 2) := by
                  rw [hI2]; push_cast; ring
        rw [hval]
        dsimp only [d]
        push_cast
        ring
  choose r hr_nn hr_zero hr_eq using hterm_real
  have hsum_C : Summable (fun mu ↦ (r mu : ℂ)) := by
    have hs1 : Summable fun mu ↦ C₀ * (r mu : ℂ) := by
      refine hsum.congr fun mu ↦ ?_
      simpa only [↓reduceIte, one_mul] using hr_eq mu
    simpa only [inv_mul_cancel_left₀ hC₀_ne] using hs1.mul_left C₀⁻¹
  have hsum_R : Summable r := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable hsum_C
  have htsum_C : C₀ * (∑' mu, (r mu : ℂ)) = 0 := by
    rw [← tsum_mul_left, ← hchar, char_def, smallN4Char_def, signedCharacter_true, character_def]
    exact tsum_congr fun mu ↦ (hr_eq mu).symm
  have htsum_R : (∑' mu, r mu) = 0 := by
    have h0 := (mul_eq_zero.mp htsum_C).resolve_left hC₀_ne
    have hre := congrArg Complex.re h0
    rwa [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_C,
      show (fun x ↦ Complex.reCLM (r x : ℂ)) = r from funext fun _ ↦ Complex.ofReal_re _,
      Complex.zero_re] at hre
  have hr_all0 : ∀ mu, r mu = 0 := fun mu ↦
    le_antisymm ((hsum_R.le_tsum mu fun j _ ↦ hr_nn j).trans htsum_R.le) (hr_nn mu)
  have hwt_bot : ∀ mu, weightSpace D V.grading mu = ⊥ := fun mu ↦ by
    have hd0 : weightEvenDim D V.grading mu + weightOddDim D V.grading mu = 0 :=
      (hr_zero mu).mp (hr_all0 mu)
    have he0 : Module.finrank ℂ ↥(weightSpace D V.grading mu ⊓ V.grading 0) = 0 := by
      rw [← weightEvenDim_def]; omega
    have ho0 : Module.finrank ℂ ↥(weightSpace D V.grading mu ⊓ V.grading 1) = 0 := by
      rw [← weightOddDim_def]; omega
    have : Module.Finite ℂ ↥(weightSpace D V.grading mu) :=
      (hasFiniteWeightSpaces_def D V.grading).mp hfin mu
    have : Module.Finite ℂ ↥(weightSpace D V.grading mu ⊓ V.grading 0) :=
      Submodule.finiteDimensional_inf_left _ _
    have : Module.Finite ℂ ↥(weightSpace D V.grading mu ⊓ V.grading 1) :=
      Submodule.finiteDimensional_inf_left _ _
    have hb0 : weightSpace D V.grading mu ⊓ V.grading 0 = ⊥ := Submodule.finrank_eq_zero.mp he0
    have hb1 : weightSpace D V.grading mu ⊓ V.grading 1 = ⊥ := Submodule.finrank_eq_zero.mp ho0
    refine eq_bot_iff.mpr fun v hv ↦ ?_
    have h0 : proj V.grading 0 v ∈ weightSpace D V.grading mu ⊓ V.grading 0 :=
      ⟨isGradedSubmodule_weightSpace D V.grading mu 0 v hv, proj_mem V.grading 0 v⟩
    have h1 : proj V.grading 1 v ∈ weightSpace D V.grading mu ⊓ V.grading 1 :=
      ⟨isGradedSubmodule_weightSpace D V.grading mu 1 v hv, proj_mem V.grading 1 v⟩
    rw [hb0, Submodule.mem_bot] at h0
    rw [hb1, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot, ← proj_zero_add_proj_one V.grading v, h0, h1, add_zero]
  have htop_bot : (⊤ : Submodule ℂ V.Carrier) = ⊥ := by
    rw [← hpos.1]
    exact iSup_eq_bot.mpr hwt_bot
  exact ⟨fun v₁ v₂ ↦ by
    have hv1 : v₁ = 0 := (Submodule.mem_bot ℂ).mp (htop_bot ▸ Submodule.mem_top)
    have hv2 : v₂ = 0 := (Submodule.mem_bot ℂ).mp (htop_bot ▸ Submodule.mem_top)
    exact hv1.trans hv2.symm⟩

/-- **Hypothesis sharpness for `sign = true` (under standard Lean axioms)**: replacing the
untwisted character `sign = true` (`ch^{(+)}`) by the supercharacter `sign = false` (`ch^{(-)}`) in
`isZero_of_char_true_eq_zero` fails on `L(0, 0, 0; 0) ⊕ L(0, 0, 0; 1)`. -/
theorem exists_not_isZero_of_char_false_eq_zero (σ : SmallN4Sector) :
    ∃ V : SmallN4Supermodule σ,
      V.HasFiniteWeightSpaces ∧ V.IsPositiveEnergyAt 0 0 0 ∧
      V.SummableAt false I (-I / 4) ∧ V.char false I (-I / 4) = 0 ∧ ¬ V.IsZero := by
  classical
  let V₀ := irred σ 0 0 0 0
  let V₁ := irred σ 0 0 0 1
  let V := V₀.prod V₁
  let D := smallN4Triangular ℂ σ
  have hw_eq : ∀ p₀ : ZMod 2, ∀ mu : ↥D.H →ₗ[ℂ] ℂ,
      weightSpace D (irred σ 0 0 0 p₀).grading mu = if mu = 0 then ⊤ else ⊥ := by
    intro p₀ mu
    have haux : ∀ (nu : ↥D.H →ₗ[ℂ] ℂ), nu = 0 →
        weightSpace D (superIrreducibleGrading D nu p₀) mu = if mu = 0 then ⊤ else ⊥ := by
      intro nu hnu; subst hnu
      let e := superIrreducibleZeroEquivTrivial D p₀
      by_cases hmu : mu = 0
      · subst hmu; simp only [↓reduceIte]
        refine eq_top_iff.mpr fun v _ ↦ (mem_weightSpace_map_iff D _ e 0 v).mp ?_
        rw [mem_weightSpace_iff]; intro _; simp
      · simp only [hmu, ↓reduceIte]
        refine eq_bot_iff.mpr fun v hv ↦ ?_
        have htriv := (mem_weightSpace_map_iff D _ e mu v).mpr hv
        rw [mem_weightSpace_iff] at htriv
        have hdiff : ∃ h : ↥D.H, mu h ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hmu (LinearMap.ext hcon)
        obtain ⟨h, hh⟩ := hdiff
        have he0 : e v = 0 := (mul_eq_zero.mp (htriv h).symm).resolve_left hh
        exact (Submodule.mem_bot ℂ).mpr (e.injective (he0.trans (map_zero e).symm))
    exact haux (smallN4Weight ℂ σ 0 0 0) (smallN4Weight_zero ℂ σ)
  have hfin_p : ∀ p₀ : ZMod 2, (irred σ 0 0 0 p₀).HasFiniteWeightSpaces := fun p₀ ↦
    (hasFiniteWeightSpaces_def D _).mpr fun mu ↦ by
      have haux : ∀ (nu : ↥D.H →ₗ[ℂ] ℂ), nu = 0 →
          Module.Finite ℂ ↥(weightSpace D (superIrreducibleGrading D nu p₀) mu) := by
        intro nu hnu; subst hnu
        have : Module.Finite ℂ (SuperIrreducibleQuotient D 0 p₀) :=
          Module.Finite.equiv (superIrreducibleZeroEquivTrivial D p₀).toLinearEquiv.symm
        infer_instance
      exact haux (smallN4Weight ℂ σ 0 0 0) (smallN4Weight_zero ℂ σ)
  have hfin : V.HasFiniteWeightSpaces := hasFiniteWeightSpaces_prodGrading D _ (hfin_p 0) (hfin_p 1)
  have hpos : V.IsPositiveEnergyAt 0 0 0 := by
    refine ⟨?_, fun mu hne ↦ ?_⟩
    · refine eq_top_iff.mpr fun vw _ ↦ Submodule.mem_iSup_of_mem (0 : ↥D.H →ₗ[ℂ] ℂ) ?_
      change vw ∈ weightSpace D (prodGrading V₀.grading V₁.grading) 0
      rw [weightSpace_prodGrading, hw_eq 0 0, hw_eq 1 0]
      simp only [↓reduceIte]
      exact ⟨trivial, trivial⟩
    · change weightSpace D (prodGrading V₀.grading V₁.grading) mu ≠ ⊥ at hne
      rw [weightSpace_prodGrading] at hne
      by_cases hmu : mu = 0
      · subst hmu
        exact ⟨0, 0, by simp⟩
      · have h00 : weightSpace D V₀.grading mu = ⊥ := by rw [hw_eq]; simp [hmu]
        have h10 : weightSpace D V₁.grading mu = ⊥ := by rw [hw_eq]; simp [hmu]
        rw [h00, h10] at hne
        exact False.elim (hne (by ext ⟨a, b⟩; simp))
  have hsum_p : ∀ p₀ : ZMod 2, (irred σ 0 0 0 p₀).SummableAt false I (-I / 4) := fun p₀ ↦ by
    refine summable_of_ne_finset_zero (s := {(0 : ↥D.H →ₗ[ℂ] ℂ)}) fun mu hmu ↦ ?_
    simp only [Finset.mem_singleton] at hmu
    have hbot : weightSpace D (irred σ 0 0 0 p₀).grading mu = ⊥ := by
      rw [hw_eq]; simp [hmu]
    have he0 : weightEvenDim D (irred σ 0 0 0 p₀).grading mu = 0 := by
      rw [weightEvenDim_def, hbot, bot_inf_eq]; exact Module.finrank_zero_of_subsingleton
    have ho0 : weightOddDim D (irred σ 0 0 0 p₀).grading mu = 0 := by
      rw [weightOddDim_def, hbot, bot_inf_eq]; exact Module.finrank_zero_of_subsingleton
    change ((weightEvenDim D (irred σ 0 0 0 p₀).grading mu : ℂ) +
      (if false then (1 : ℂ) else -1) *
        (weightOddDim D (irred σ 0 0 0 p₀).grading mu : ℂ)) *
      smallN4WeightVal σ I (-I / 4) mu = 0
    rw [he0, ho0]
    simp
  have hsum : V.SummableAt false I (-I / 4) := by
    refine ((hsum_p 0).add (hsum_p 1)).congr fun mu ↦ ?_
    have hve := weightEvenDim_prodGrading D V₀.grading (hfin_p 0) (hfin_p 1) mu
    have hvo := weightOddDim_prodGrading D V₀.grading (hfin_p 0) (hfin_p 1) mu
    change ((weightEvenDim D V₀.grading mu : ℂ) +
        (if false then (1 : ℂ) else -1) * (weightOddDim D V₀.grading mu : ℂ)) *
          smallN4WeightVal σ I (-I / 4) mu +
      ((weightEvenDim D V₁.grading mu : ℂ) +
        (if false then (1 : ℂ) else -1) * (weightOddDim D V₁.grading mu : ℂ)) *
          smallN4WeightVal σ I (-I / 4) mu =
      ((weightEvenDim D (prodGrading V₀.grading V₁.grading) mu : ℂ) +
        (if false then (1 : ℂ) else -1) *
          (weightOddDim D (prodGrading V₀.grading V₁.grading) mu : ℂ)) *
        smallN4WeightVal σ I (-I / 4) mu
    rw [hve, hvo]
    push_cast; ring
  have hchar0 : V.char false I (-I / 4) = 0 := by
    rw [char_prod (hfin_p 0) (hfin_p 1) false I (-I / 4) (hsum_p 0) (hsum_p 1),
      char_irred_zero, char_irred_zero]
    simp
  have hnz : ¬ V.IsZero := fun hsub ↦ not_isZero_irred σ 0 0 0 0 ⟨fun a b ↦ by
    have : Subsingleton (V₀.Carrier × V₁.Carrier) := hsub
    exact (Prod.mk.inj (Subsingleton.elim (a, (0 : V₁.Carrier)) (b, 0))).1⟩
  exact ⟨V, hfin, hpos, hsum, hchar0, hnz⟩

end SmallN4Supermodule

/-! ### 3. Kac--Roan--Wakimoto / Arakawa Minimal QHR Pillar and Vanishing Theorem -/

/-- For a non-critical weight `lam : Cartan` (`lam.lam0 ≠ 0`), the Sugawara Casimir normalization
`bilinearForm (lam + rho) (lam + rho) = 0` is equivalent to
`lam.delta = -bilinearForm lam.finitePart (lam.finitePart + (2 : ℂ) • rho) / (2 * lam.lam0)`. -/
theorem bilinearForm_add_rho_self_eq_zero_iff {lam : Cartan} (hlam : lam.lam0 ≠ 0) :
    bilinearForm (lam + rho) (lam + rho) = 0 ↔
      lam.delta =
        -bilinearForm lam.finitePart (lam.finitePart + (2 : ℂ) • rho) / (2 * lam.lam0) := by
  have h2 : (2 : ℂ) * lam.lam0 ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hexp : bilinearForm (lam + rho) (lam + rho) =
      2 * lam.lam0 * lam.delta +
        bilinearForm lam.finitePart (lam.finitePart + (2 : ℂ) • rho) := by
    simp only [bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2,
      Cartan.add_delta, Cartan.finitePart_lam0, Cartan.finitePart_theta,
      Cartan.finitePart_alpha2, Cartan.finitePart_delta, Cartan.smul_lam0, Cartan.smul_theta,
      Cartan.smul_alpha2, Cartan.smul_delta, rho_lam0, rho_theta, rho_alpha2, rho_delta]
    ring
  rw [hexp, eq_div_iff h2]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Every integrable weight `integrableWeight m m₂` satisfies the Sugawara Casimir normalization
`bilinearForm (integrableWeight m m₂ + rho) (integrableWeight m m₂ + rho) = 0`. -/
theorem bilinearForm_integrableWeight_add_rho_self (m m₂ : ℂ) :
    bilinearForm (integrableWeight m m₂ + rho) (integrableWeight m m₂ + rho) = 0 := by
  simp only [bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2,
    Cartan.add_delta, integrableWeight_lam0, integrableWeight_theta, integrableWeight_alpha2,
    integrableWeight_delta, rho_lam0, rho_theta, rho_alpha2, rho_delta]
  ring

/-- Every principal admissible weight `principalAdmissibleWeight tp M m m₂ k₁ k₂` satisfies the
Sugawara Casimir normalization
`bilinearForm (principalAdmissibleWeight tp M m m₂ k₁ k₂ + rho) _ = 0`. -/
theorem bilinearForm_principalAdmissibleWeight_add_rho_self (tp : AdmissibleType)
    (M m m₂ k₁ k₂ : ℂ) :
    bilinearForm (principalAdmissibleWeight tp M m m₂ k₁ k₂ + rho)
      (principalAdmissibleWeight tp M m m₂ k₁ k₂ + rho) = 0 := by
  rw [principalAdmissibleWeight_def, dotAction_def, sub_add_cancel,
    AdmissibleType.admissibleTransform_preserves_bilinearForm]
  simp only [bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2,
    Cartan.add_delta, Cartan.sub_lam0, Cartan.sub_theta, Cartan.sub_alpha2, Cartan.sub_delta,
    Cartan.smul_lam0, Cartan.smul_theta, Cartan.smul_alpha2, Cartan.smul_delta,
    integrableWeight_lam0, integrableWeight_theta, integrableWeight_alpha2,
    integrableWeight_delta, Lambda0_lam0, Lambda0_theta, Lambda0_alpha2, Lambda0_delta,
    rho_lam0, rho_theta, rho_alpha2, rho_delta]
  ring

/-- Non-degenerate joint-hypothesis witness (under standard Lean axioms) for
`kac_roan_wakimoto_minimal_qhr` (in both non-$\alpha_0$-integrable and $\alpha_0$-integrable
regimes), `arakawa_kac_wakimoto_minimal_qhr_irred`, and
`qhrReducedModule_isZero_of_isIntegrableAt_alpha0`. -/
private theorem exists_kac_roan_wakimoto_minimal_qhr_witness :
    (∃ lam : Cartan,
      lam.lam0 ≠ 0 ∧ bilinearForm (lam + rho) (lam + rho) = 0 ∧ ¬ IsIntegrableAt lam alpha0) ∧
    (∃ lam : Cartan,
      lam.lam0 ≠ 0 ∧ bilinearForm (lam + rho) (lam + rho) = 0 ∧ IsIntegrableAt lam alpha0) := by
  constructor
  · refine ⟨principalAdmissibleWeight .II 3 1 0 1 1, ?_,
      bilinearForm_principalAdmissibleWeight_add_rho_self .II 3 1 0 1 1, ?_⟩
    · have hM : (3 : ℂ) ≠ 0 := by norm_num
      rw [principalAdmissibleWeight_eq .II hM]
      simp [AdmissibleType.weylElem_def, AdmissibleType.shiftVec_def]
    · intro h
      obtain ⟨n, _, hn⟩ := (isIntegrableAt_alpha0_iff _).mp h
      have hval :=
        exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
          .II (M := 3) (m := 1) (m₂ := 0) (k₁ := 1) (k₂ := 1)
          (by decide) (by decide) (by decide) (by decide)
          (by simp [AdmissibleType.paramRange_def])
      obtain ⟨ht, _, _⟩ := hval.mp ⟨n, by omega, by simpa using hn⟩
      simp at ht
  · refine ⟨integrableWeight 1 1, by simp,
      bilinearForm_integrableWeight_add_rho_self 1 1, ?_⟩
    refine ⟨by simp, 0, ?_⟩
    simp

/-- **Sharpness of the Sugawara Casimir hypothesis (`hcasimir`) under standard Lean axioms**:
shifting `-Lambda0` by `delta` preserves `lam.lam0 = -1 ≠ 0` and all reduced invariants
`(centralCharge, conformalWeight, conformalWeightTw, jCharge, jChargeTw)`, while violating
`bilinearForm (lam + rho) (lam + rho) = 0` (`= -2`) and multiplying the affine weight valuation on
`qhrCoord τ z` by `cexp (-2 * π * I * τ)`. -/
theorem exists_noncritical_not_casimirNormalized :
    ∃ lam : Cartan, lam.lam0 ≠ 0 ∧ bilinearForm (lam + rho) (lam + rho) ≠ 0 ∧
      centralCharge lam = centralCharge (-Lambda0) ∧
      conformalWeight lam = conformalWeight (-Lambda0) ∧
      conformalWeightTw lam = conformalWeightTw (-Lambda0) ∧
      jCharge lam = jCharge (-Lambda0) ∧
      jChargeTw lam = jChargeTw (-Lambda0) ∧
      ∀ τ z : ℂ, a11WeightVal (qhrCoord τ z) (a11Weight lam) =
        cexp (-2 * π * I * τ) * a11WeightVal (qhrCoord τ z) (a11Weight (-Lambda0)) := by
  have hfin : (-Lambda0 + delta).finitePart = (-Lambda0).finitePart := by ext <;> simp
  have hdel : bilinearForm (-Lambda0 + delta) delta = bilinearForm (-Lambda0) delta := by
    simp only [bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2,
      Cartan.add_delta, Cartan.neg_lam0, Cartan.neg_theta, Cartan.neg_alpha2, Cartan.neg_delta,
      Lambda0_lam0, Lambda0_theta, Lambda0_alpha2, Lambda0_delta, delta_lam0, delta_theta,
      delta_alpha2, delta_delta]
    ring
  have hc : centralCharge (-Lambda0 + delta) = centralCharge (-Lambda0) := by
    rw [centralCharge_def, centralCharge_def, hdel]
  have hh : conformalWeight (-Lambda0 + delta) = conformalWeight (-Lambda0) := by
    rw [conformalWeight_def, conformalWeight_def, hfin, hdel]
  have hj : jCharge (-Lambda0 + delta) = jCharge (-Lambda0) := by
    simp only [jCharge_def, bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta,
      Cartan.add_alpha2, Cartan.add_delta, Cartan.neg_lam0, Cartan.neg_theta, Cartan.neg_alpha2,
      Cartan.neg_delta, Lambda0_lam0, Lambda0_theta, Lambda0_alpha2, Lambda0_delta, delta_lam0,
      delta_theta, delta_alpha2, delta_delta, alpha2_lam0, alpha2_theta, alpha2_alpha2,
      alpha2_delta]
    ring
  refine ⟨-Lambda0 + delta, by simp, ?_, hc, hh, ?_, hj, ?_, fun τ z ↦ ?_⟩
  · have hval : bilinearForm (-Lambda0 + delta + rho) (-Lambda0 + delta + rho) = (-2 : ℂ) := by
      simp only [bilinearForm_apply, Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2,
        Cartan.add_delta, Cartan.neg_lam0, Cartan.neg_theta, Cartan.neg_alpha2, Cartan.neg_delta,
        Lambda0_lam0, Lambda0_theta, Lambda0_alpha2, Lambda0_delta, delta_lam0, delta_theta,
        delta_alpha2, delta_delta, rho_lam0, rho_theta, rho_alpha2, rho_delta]
      norm_num
    rw [hval]
    norm_num
  · rw [conformalWeightTw_def, conformalWeightTw_def, hh, hj, hc]
  · rw [jChargeTw_def, jChargeTw_def, map_add, w0_delta]; simp
  · rw [a11WeightVal_a11Weight, a11WeightVal_a11Weight, ← Complex.exp_add]
    congr 1
    rw [qhrCoord_eq_coord]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      bilinearForm_delta_coord, bilinearForm_Lambda0_coord]
    ring

/-- **Kac--Roan--Wakimoto / Arakawa Minimal Quantum Hamiltonian Reduction Pillar.**
For every sector `σ ∈ {.NS, .R}` and every non-critical weight `lam : Cartan` (`lam.lam0 ≠ 0`, since
the dual Coxeter number of $\mathfrak{psl}(2\mid 2)$ is $h^\vee = 0$) satisfying the Sugawara
Casimir normalization `bilinearForm (lam + rho) (lam + rho) = 0` (equivalently
`lam.delta = -bilinearForm lam.finitePart (lam.finitePart + 2 • rho) / (2 * lam.lam0)`), the minimal
quantum Hamiltonian reduction $H^{\mathrm{min}}_{f_\theta}(L(\lambda; 0))$ (untwisted for `.NS`,
$w_0$-twisted Ramond for `.R`) defines a bundled `SmallN4Supermodule σ` `V` satisfying:
1. Finite-dimensional Cartan weight spaces `V.HasFiniteWeightSpaces`.
2. Positive-energy weight decomposition `V.IsPositiveEnergyAt` anchored at
   `(centralCharge lam, conformalWeight(Tw) lam, jCharge(Tw) lam)`.
3. **Euler--Poincaré character specialization**: on `InSmallN4Strip τ z`, both `(±)` character
   series are summable (`V.SummableAt sign τ z`) and along `qhrRegCoord σ τ z r`,
   `a11Denom * a11Char` converges as $r \to 0^+$ to
   `(if σ = .NS ∧ sign = false then -1 else 1) * smallN4Denom σ sign τ z * V.char sign τ z`.
4. **Arakawa--KRW irreducibility**: whenever `lam = principalAdmissibleWeight tp M m m₂ k₁ k₂`
   (`0 < M`, `0 < m`, `Nat.Coprime M m`, `m₂ ≤ m`, `tp.paramRange M k₁ k₂`) is not integrable at
   $\alpha_0 = \delta - \theta$, `V` is graded-isomorphic to the irreducible highest-weight $N=4$
   supermodule `SmallN4Supermodule.irred σ (centralCharge lam) ... 0`.

Citations: V. G. Kac, S.-S. Roan, M. Wakimoto, *Commun. Math. Phys.* 241 (2003), 307--342, §2.2 &
Thm. 2.4; V. G. Kac, M. Wakimoto, *Adv. Math.* 185 (2004), 400--458 (Corrigendum, *Adv. Math.* 193
(2005), 453--455); T. Arakawa, *Duke Math. J.* 130 (2005), 435--478, Thm. 6.7; V. G. Kac,
M. Wakimoto, *Transform. Groups* 13 (2008), 671--713, Thm. 6.2 (`\label{thm:krw-minimal-qhr}`). -/
megatheorem kac_roan_wakimoto_minimal_qhr
    (σ : SmallN4Sector) (lam : Cartan) (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) :
    ∃ V : SmallN4Supermodule σ,
      V.HasFiniteWeightSpaces ∧
      V.IsPositiveEnergyAt (centralCharge lam)
        (if σ = .NS then conformalWeight lam else conformalWeightTw lam)
        (if σ = .NS then jCharge lam else jChargeTw lam) ∧
      (∀ {τ z : ℂ}, InSmallN4Strip τ z → ∀ sign : Bool,
        V.SummableAt sign τ z ∧
        Tendsto
          (fun r : ℝ ↦
            a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
              a11Char sign (a11IrredGrading lam 0) (qhrRegCoord σ τ z r))
          (𝓝[>] 0)
          (𝓝 ((if σ = .NS ∧ sign = false then -1 else 1) *
            smallN4Denom σ sign τ z * V.char sign τ z))) ∧
      (∀ (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ},
        0 < M → 0 < m → Nat.Coprime M m → m₂ ≤ m → tp.paramRange M k₁ k₂ →
        lam = principalAdmissibleWeight tp M m m₂ k₁ k₂ →
        ¬ IsIntegrableAt lam alpha0 →
        Nonempty (V.Equiv (.irred σ (centralCharge lam)
          (if σ = .NS then conformalWeight lam else conformalWeightTw lam)
          (if σ = .NS then jCharge lam else jChargeTw lam) 0)))

/-- Canonical minimal quantum Hamiltonian reduction module $H(L(\lambda; p_0))$ in sector `σ` for
any non-critical Sugawara-normalized weight `lam` (`lam.lam0 ≠ 0` and
`bilinearForm (lam + rho) (lam + rho) = 0`, defaulting to `SmallN4Supermodule.zero σ` outside that
locus) and vacuum parity `p₀ : ZMod 2`. -/
@[megatheorem_corollary]
def qhrReducedModule (σ : SmallN4Sector) (lam : Cartan) (p₀ : ZMod 2) : SmallN4Supermodule σ := by
  classical
  exact if h : lam.lam0 ≠ 0 ∧ bilinearForm (lam + rho) (lam + rho) = 0 then
    let V := (kac_roan_wakimoto_minimal_qhr σ lam h.1 h.2).choose
    if p₀ = 0 then V else V.parityShift
  else
    SmallN4Supermodule.zero σ

@[megatheorem_corollary]
private theorem qhrReducedModule_eq_of_ne_zero (σ : SmallN4Sector) {lam : Cartan}
    (hlam : lam.lam0 ≠ 0) (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) (p₀ : ZMod 2) :
    qhrReducedModule σ lam p₀ =
      if p₀ = 0 then (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose
      else (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose.parityShift := by
  classical
  unfold qhrReducedModule
  exact dite_eq_left_of_eq_true (eq_true ⟨hlam, hcasimir⟩)

/-- At odd vacuum parity `p₀ = 1`, `qhrReducedModule σ lam 1` equals the parity shift of
`qhrReducedModule σ lam 0` for every non-critical Sugawara-normalized weight `lam`. -/
@[megatheorem_corollary]
theorem qhrReducedModule_one_eq_parityShift (σ : SmallN4Sector) {lam : Cartan}
    (hlam : lam.lam0 ≠ 0) (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) :
    qhrReducedModule σ lam 1 = (qhrReducedModule σ lam 0).parityShift := by
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir 1,
    qhrReducedModule_eq_of_ne_zero σ hlam hcasimir 0]
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]

@[megatheorem_corollary]
theorem qhrReducedModule_hasFiniteWeightSpaces (σ : SmallN4Sector) {lam : Cartan}
    (hlam : lam.lam0 ≠ 0) (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) (p₀ : ZMod 2) :
    (qhrReducedModule σ lam p₀).HasFiniteWeightSpaces := by
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir p₀]
  have hspec := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose_spec
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · simpa using hspec.1
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    set V := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose
    change LieSuperalgebra.HasFiniteWeightSpaces (smallN4Triangular ℂ σ)
      (LieSuperalgebra.parityShift V.grading)
    exact hasFiniteWeightSpaces_parityShift (smallN4Triangular ℂ σ) V.grading hspec.1

@[megatheorem_corollary]
theorem qhrReducedModule_isPositiveEnergyAt (σ : SmallN4Sector) {lam : Cartan}
    (hlam : lam.lam0 ≠ 0) (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) (p₀ : ZMod 2) :
    (qhrReducedModule σ lam p₀).IsPositiveEnergyAt (centralCharge lam)
      (if σ = .NS then conformalWeight lam else conformalWeightTw lam)
      (if σ = .NS then jCharge lam else jChargeTw lam) := by
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir p₀]
  have hspec := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose_spec
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · simpa using hspec.2.1
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    set V := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose
    refine ⟨?_, fun mu hne ↦ hspec.2.1.2 mu ?_⟩
    · change ⨆ mu, weightSpace (smallN4Triangular ℂ σ)
          (LieSuperalgebra.parityShift V.grading) mu = ⊤
      simp_rw [weightSpace_parityShift]
      exact hspec.2.1.1
    · change weightSpace (smallN4Triangular ℂ σ)
          (LieSuperalgebra.parityShift V.grading) mu ≠ ⊥ at hne
      rwa [weightSpace_parityShift] at hne

@[megatheorem_corollary]
theorem qhrReducedModule_summableAt (σ : SmallN4Sector) {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0)
    (p₀ : ZMod 2) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    (qhrReducedModule σ lam p₀).SummableAt sign τ z := by
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir p₀]
  have hspec := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose_spec
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · simpa using (hspec.2.2.1 hz sign).1
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    set V := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose
    have hs : V.SummableAt sign τ z := (hspec.2.2.1 hz sign).1
    cases sign
    · refine hs.neg.congr fun mu ↦ ?_
      change -(((weightEvenDim (smallN4Triangular ℂ σ) V.grading mu : ℂ) +
          (if false then (1 : ℂ) else -1) *
            (weightOddDim (smallN4Triangular ℂ σ) V.grading mu : ℂ)) *
          smallN4WeightVal σ τ z mu) =
        ((weightEvenDim (smallN4Triangular ℂ σ) (LieSuperalgebra.parityShift V.grading) mu : ℂ) +
          (if false then (1 : ℂ) else -1) *
            (weightOddDim (smallN4Triangular ℂ σ) (LieSuperalgebra.parityShift V.grading) mu : ℂ)) *
          smallN4WeightVal σ τ z mu
      rw [weightEvenDim_parityShift, weightOddDim_parityShift]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · refine hs.congr fun mu ↦ ?_
      change ((weightEvenDim (smallN4Triangular ℂ σ) V.grading mu : ℂ) +
          (if true then (1 : ℂ) else -1) *
            (weightOddDim (smallN4Triangular ℂ σ) V.grading mu : ℂ)) *
          smallN4WeightVal σ τ z mu =
        ((weightEvenDim (smallN4Triangular ℂ σ) (LieSuperalgebra.parityShift V.grading) mu : ℂ) +
          (if true then (1 : ℂ) else -1) *
            (weightOddDim (smallN4Triangular ℂ σ) (LieSuperalgebra.parityShift V.grading) mu : ℂ)) *
          smallN4WeightVal σ τ z mu
      rw [weightEvenDim_parityShift, weightOddDim_parityShift]
      simp only [↓reduceIte]
      ring

@[megatheorem_corollary]
theorem qhrReducedModule_tendsto_char (σ : SmallN4Sector) {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0)
    (p₀ : ZMod 2) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    Tendsto
      (fun r : ℝ ↦
        a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
          a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r))
      (𝓝[>] 0)
      (𝓝 ((if σ = .NS ∧ sign = false then -1 else 1) *
        smallN4Denom σ sign τ z * (qhrReducedModule σ lam p₀).char sign τ z)) := by
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir p₀]
  have hspec := (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose_spec
  have ht0 := (hspec.2.2.1 hz sign).2
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · simpa using ht0
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    have hshift : ∀ r : ℝ,
        a11Char sign (a11IrredGrading lam 1) (qhrRegCoord σ τ z r) =
          (if sign then (1 : ℂ) else -1) *
            a11Char sign (a11IrredGrading lam 0) (qhrRegCoord σ τ z r) := fun r ↦ by
      rw [show (1 : ZMod 2) = 0 + 1 by decide, a11Char_def,
        signedCharacter_congr a11Triangular _ (a11IrredParityShiftEquiv lam 0),
        signedCharacter_parityShift, ← a11Char_def]
    have hfun : (fun r : ℝ ↦ a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
          a11Char sign (a11IrredGrading lam 1) (qhrRegCoord σ τ z r)) =
        fun r : ℝ ↦ (if sign then (1 : ℂ) else -1) *
          (a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
            a11Char sign (a11IrredGrading lam 0) (qhrRegCoord σ τ z r)) := by
      ext r; rw [hshift]; ring
    rw [hfun, SmallN4Supermodule.char_parityShift]
    convert ht0.const_mul (if sign then (1 : ℂ) else -1) using 2
    ring

/-- **Arakawa--Kac--Wakimoto Irreducibility of Minimal QHR for Non-$\alpha_0$-Integrable Principal
Admissible Weights.**
Whenever `lam = principalAdmissibleWeight tp M m m₂ k₁ k₂` (`0 < M`, `0 < m`, `Nat.Coprime M m`,
`m₂ ≤ m`, `tp.paramRange M k₁ k₂`) is not integrable at $\alpha_0 = \delta - \theta$, the minimal
quantum Hamiltonian reduction `qhrReducedModule σ lam 0` is isomorphic to the irreducible
highest-weight $N=4$ supermodule `SmallN4Supermodule.irred σ (centralCharge lam) ... 0`
(`\label{thm:arakawa-krw-minimal-qhr-irred}`). -/
@[megatheorem_corollary]
theorem arakawa_kac_wakimoto_minimal_qhr_irred
    (σ : SmallN4Sector) (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂)
    (hnot : ¬ IsIntegrableAt (principalAdmissibleWeight tp M m m₂ k₁ k₂) alpha0) :
    Nonempty
      ((qhrReducedModule σ (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0).Equiv
        (.irred σ (centralCharge (principalAdmissibleWeight tp M m m₂ k₁ k₂))
          (if σ = .NS then
            conformalWeight (principalAdmissibleWeight tp M m m₂ k₁ k₂)
          else
            conformalWeightTw (principalAdmissibleWeight tp M m m₂ k₁ k₂))
          (if σ = .NS then
            jCharge (principalAdmissibleWeight tp M m m₂ k₁ k₂)
          else
            jChargeTw (principalAdmissibleWeight tp M m m₂ k₁ k₂))
          0)) := by
  set lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlam : lam.lam0 ≠ 0 := by
    have heq : lam.lam0 = -(m : ℂ) / M := by
      dsimp only [lam]
      rw [principalAdmissibleWeight_eq tp hM0, ← neg_div]
      cases tp <;> simp [AdmissibleType.weylElem_def, AdmissibleType.shiftVec_def]
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr hm0) hM0
  have hcasimir : bilinearForm (lam + rho) (lam + rho) = 0 :=
    bilinearForm_principalAdmissibleWeight_add_rho_self tp M m m₂ k₁ k₂
  rw [qhrReducedModule_eq_of_ne_zero σ hlam hcasimir 0]
  simp only [↓reduceIte]
  exact (kac_roan_wakimoto_minimal_qhr σ lam hlam hcasimir).choose_spec.2.2.2
    tp hM hm hcop hm₂ hrange rfl hnot

@[megatheorem_corollary]
theorem qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    (σ : SmallN4Sector) (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂)
    (hnot : ¬ IsIntegrableAt (principalAdmissibleWeight tp M m m₂ k₁ k₂) alpha0)
    (p₀ : ZMod 2) :
    let lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
    Nonempty ((qhrReducedModule σ lam p₀).Equiv
      (.irred σ (centralCharge lam)
        (if σ = .NS then conformalWeight lam else conformalWeightTw lam)
        (if σ = .NS then jCharge lam else jChargeTw lam) p₀)) := by
  dsimp only
  set lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
  obtain ⟨e₀⟩ := arakawa_kac_wakimoto_minimal_qhr_irred σ tp hM hm hcop hm₂ hrange hnot
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · exact ⟨e₀⟩
  · have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hlam : lam.lam0 ≠ 0 := by
      have heq : lam.lam0 = -(m : ℂ) / M := by
        dsimp only [lam]
        rw [principalAdmissibleWeight_eq tp hM0, ← neg_div]
        cases tp <;> simp [AdmissibleType.weylElem_def, AdmissibleType.shiftVec_def]
      rw [heq]
      exact div_ne_zero (neg_ne_zero.mpr hm0) hM0
    have hcasimir : bilinearForm (lam + rho) (lam + rho) = 0 :=
      bilinearForm_principalAdmissibleWeight_add_rho_self tp M m m₂ k₁ k₂
    rw [qhrReducedModule_one_eq_parityShift σ hlam hcasimir]
    let e_shift :
        ((qhrReducedModule σ lam 0).parityShift).Equiv
          ((SmallN4Supermodule.irred σ (centralCharge lam)
            (if σ = .NS then conformalWeight lam else conformalWeightTw lam)
            (if σ = .NS then jCharge lam else jChargeTw lam) 0).parityShift) :=
      { toLinearEquiv := e₀.toLinearEquiv
        map_mem' := fun {_ _} hv ↦ e₀.map_mem hv
        map_act' := e₀.map_act }
    exact ⟨e_shift.trans (show (0 : ZMod 2) + 1 = 1 by decide ▸
      (smallN4IrredParityShiftEquiv ℂ σ _ _ _ 0).symm)⟩

/-- **Wakimoto's $\alpha_0$-Integrability Vanishing Theorem**: whenever a non-critical
Sugawara-normalized weight `lam : Cartan` (`lam.lam0 ≠ 0` and
`bilinearForm (lam + rho) (lam + rho) = 0`) is integrable with respect to
$\alpha_0 = \delta - \theta$, both the untwisted (`.NS`) and $w_0$-twisted Ramond (`.R`) quantum
Hamiltonian reductions `qhrReducedModule σ lam p₀` vanish (`IsZero`), proved by combining the
Euler--Poincaré limit, `tendsto_a11Denom_qhrReg_zero`,
`kac_wakimoto_a11_alpha0_integrable_wall_limit`, and
`SmallN4Supermodule.isZero_of_char_true_eq_zero`. -/
@[megatheorem_corollary]
theorem qhrReducedModule_isZero_of_isIntegrableAt_alpha0
    (σ : SmallN4Sector) {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0)
    (hα0 : IsIntegrableAt lam alpha0) (p₀ : ZMod 2) :
    (qhrReducedModule σ lam p₀).IsZero := by
  have hstrip : InSmallN4Strip I (-I / 4) := by
    rw [inSmallN4Strip_iff]; simp; norm_num
  obtain ⟨L, hL⟩ := kac_wakimoto_a11_alpha0_integrable_wall_limit lam hα0 p₀ σ true hstrip
  have hden0 := tendsto_a11Denom_qhrReg_zero σ true hstrip
  have hprod0 : Tendsto
      (fun r : ℝ ↦
        a11Denom true I (qhrRegZ1 σ I (-I / 4) r) (qhrRegZ2 σ I (-I / 4)) *
          a11Char true (a11IrredGrading lam p₀) (qhrRegCoord σ I (-I / 4) r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hden0.mul hL
  have hkrw := qhrReducedModule_tendsto_char σ hlam hcasimir p₀ hstrip true
  have heq0 := tendsto_nhds_unique hkrw hprod0
  simp only [Bool.true_eq_false, and_false, ↓reduceIte, one_mul] at heq0
  have hchar0 : (qhrReducedModule σ lam p₀).char true I (-I / 4) = 0 :=
    (mul_eq_zero.mp heq0).resolve_left (smallN4Denom_ne_zero_of_inSmallN4Strip σ true hstrip)
  exact SmallN4Supermodule.isZero_of_char_true_eq_zero
    (qhrReducedModule_hasFiniteWeightSpaces σ hlam hcasimir p₀)
    (qhrReducedModule_isPositiveEnergyAt σ hlam hcasimir p₀)
    (qhrReducedModule_summableAt σ hlam hcasimir p₀ hstrip true)
    hchar0

end PaperLib.Algebra.Lie.AffineA11
