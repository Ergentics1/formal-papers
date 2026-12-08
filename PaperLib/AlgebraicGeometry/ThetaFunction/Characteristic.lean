module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Theta Characteristics, Quadratic Refinements, Arf Invariant, and Walsh–Hadamard Inversion

This module develops the $\mathbb{F}_2$-symplectic geometry of theta characteristics, quadratic
refinements, the Arf invariant, hyperelliptic Weierstrass subsets, Schrödinger eigenspaces, and
Walsh–Hadamard duality over $(\mathbb{Z}/2\mathbb{Z})^g \times (\mathbb{Z}/2\mathbb{Z})^g$:

1. **Mod-$2$ Symplectic Form, Quadratic Refinements, and Arf Invariant**:
   For arbitrary genus $g$, we define the standard symplectic pairing `symplecticPairing2` on
   $V_g = (\mathrm{Fin}\,g \to \mathrm{ZMod}\,2)^2$, the quadratic refinement predicate
   `IsQuadraticRefinement2`, the Mumford quadratic form `mumfordQuadForm`, the Arf invariant
   `arfInvariant`, even/odd characteristic predicates `IsEvenThetaChar` / `IsOddThetaChar`, their
   shift laws, the genus-$3$ counts $64 = 36 + 28$, and the unique determination of the
   distinguished even characteristic $\delta$ from base-vector parities and hyperelliptic
   Weierstrass subset cardinalities.
2. **Schrödinger Basis & $2$-Torsion Action**:
   Using `zmod2Sign` ($\chi(x) = (-1)^x \in R$), we define the asymmetric $2$-torsion pairing
   `twoTorsionSignPairing`, the Schrödinger basis vectors
   $\theta_P = \sum_{Q \in W_2} d(P, Q) \tilde{f}_{P+Q}$, prove the theta-group action formula
   $(Q, \tilde{f}_Q) \cdot \theta_P = d(Q' + P, Q'') \theta_{P + Q'}$, Fourier inversion back to
   $\tilde{f}_{(P, Q)}$, and the Kummer coordinate permutation-up-to-sign law.
3. **Walsh–Hadamard Inversion & Abstract Koizumi Equivalence**:
   We define the Walsh character `walshSign` on $(\mathrm{Fin}\,g \to \mathrm{ZMod}\,2)^2$, prove
   character orthogonality and Walsh–Hadamard inversion over any commutative ring in which $2$ is
   invertible, and prove the exact equivalence (`koizumi_schroedinger_to_iff_to_schroedinger`)
   between the forward and inverse Koizumi addition identities.

## Main declarations

- `AlgebraicGeometry.symplecticPairing2`, `AlgebraicGeometry.IsQuadraticRefinement2`,
  `AlgebraicGeometry.mumfordQuadForm`, `AlgebraicGeometry.arfInvariant`,
  `AlgebraicGeometry.IsEvenThetaChar`, `AlgebraicGeometry.IsOddThetaChar`.
- `AlgebraicGeometry.card_thetaChar_three`, `AlgebraicGeometry.card_evenThetaChar_three`,
  `AlgebraicGeometry.card_oddThetaChar_three`,
  `AlgebraicGeometry.unique_delta_char_of_base_parity`,
  `AlgebraicGeometry.unique_delta_char_of_weierstrass_congruence`.
- `AlgebraicGeometry.zmod2Sign`, `AlgebraicGeometry.twoTorsionSignPairing`,
  `AlgebraicGeometry.schroedingerTheta`, `AlgebraicGeometry.kummerTwoTorsionAct`,
  `AlgebraicGeometry.thetaGroupAct_schroedingerTheta`,
  `AlgebraicGeometry.thetaGroupAct_schroedingerTheta_kummer`,
  `AlgebraicGeometry.kummerCoord_translate_weilCocycle`,
  `AlgebraicGeometry.recover_weilSection_from_schroedinger`.
- `AlgebraicGeometry.walshSign`, `AlgebraicGeometry.walshHadamard_inversion`,
  `AlgebraicGeometry.koizumi_schroedinger_to_iff_to_schroedinger`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators

/-! ### Mod-2 Symplectic Form, Quadratic Refinements, and Arf Invariant -/

section ThetaCharacteristics

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

/-- The standard symplectic pairing on $V_g = (\mathrm{Fin}\,g \to \mathrm{ZMod}\,2)^2$:
`e₂((a₁, b₁), (a₂, b₂)) = ∑ i, (a₁ i * b₂ i + b₁ i * a₂ i)`. -/
def symplecticPairing2 (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : ZMod 2 :=
  ∑ i : Fin g, (u.1 i * v.2 i + u.2 i * v.1 i)

/-- Unfolding identity for `symplecticPairing2`. -/
theorem symplecticPairing2_def (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    symplecticPairing2 g u v = ∑ i : Fin g, (u.1 i * v.2 i + u.2 i * v.1 i) := (rfl)

@[simp, grind =]
lemma symplecticPairing2_apply (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    symplecticPairing2 g u v = ∑ i : Fin g, (u.1 i * v.2 i + u.2 i * v.1 i) := (rfl)

@[grind =]
lemma symplecticPairing2_self (g : ℕ) (u : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    symplecticPairing2 g u u = 0 := by
  simp only [symplecticPairing2_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm (u.2 i), zmod2_add_self]

theorem symplecticPairing2_symm (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    symplecticPairing2 g u v = symplecticPairing2 g v u := by
  simp only [symplecticPairing2_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem symplecticPairing2_add_left (g : ℕ)
    (u₁ u₂ v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    symplecticPairing2 g (u₁ + u₂) v =
      symplecticPairing2 g u₁ v + symplecticPairing2 g u₂ v := by
  simp only [symplecticPairing2_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A function `q : V_g → ZMod 2` is a quadratic refinement of `symplecticPairing2 g` if
`q(u + v) = q(u) + q(v) + symplecticPairing2 g u v` for all `u, v`. -/
def IsQuadraticRefinement2 (g : ℕ)
    (q : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ZMod 2) : Prop :=
  ∀ u v, q (u + v) = q u + q v + symplecticPairing2 g u v

/-- Unfolding identity for `IsQuadraticRefinement2`. -/
theorem isQuadraticRefinement2_def (g : ℕ)
    (q : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ZMod 2) :
    IsQuadraticRefinement2 g q =
      (∀ u v, q (u + v) = q u + q v + symplecticPairing2 g u v) := (rfl)

@[simp, grind =]
lemma isQuadraticRefinement2_iff (g : ℕ)
    (q : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ZMod 2) :
    IsQuadraticRefinement2 g q ↔
      ∀ u v, q (u + v) = q u + q v + symplecticPairing2 g u v := Iff.rfl

/-- The Arf invariant `Arf(a, b) = ∑ i, a i * b i ∈ ZMod 2` of a theta characteristic
`(a, b)`. -/
def arfInvariant (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : ZMod 2 :=
  ∑ i : Fin g, c.1 i * c.2 i

/-- Unfolding identity for `arfInvariant`. -/
theorem arfInvariant_def (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    arfInvariant g c = ∑ i : Fin g, c.1 i * c.2 i := (rfl)

@[simp, grind =]
lemma arfInvariant_apply (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    arfInvariant g c = ∑ i : Fin g, c.1 i * c.2 i := (rfl)

/-- Shift law for the Arf invariant: `Arf(c + v) = Arf(c) + Arf(v) + e₂(c, v)`. -/
theorem arfInvariant_add (g : ℕ) (c v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    arfInvariant g (c + v) = arfInvariant g c + arfInvariant g v + symplecticPairing2 g c v := by
  simp only [arfInvariant_apply, symplecticPairing2_apply, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Mumford quadratic form `q_c(v) = Arf(v) + e₂(c, v)` attached to a theta characteristic
`c ∈ V_g`. -/
def mumfordQuadForm (g : ℕ) (c v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : ZMod 2 :=
  arfInvariant g v + symplecticPairing2 g c v

/-- Unfolding identity for `mumfordQuadForm`. -/
theorem mumfordQuadForm_def (g : ℕ) (c v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    mumfordQuadForm g c v = arfInvariant g v + symplecticPairing2 g c v := (rfl)

@[simp, grind =]
lemma mumfordQuadForm_apply (g : ℕ) (c v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    mumfordQuadForm g c v = arfInvariant g v + symplecticPairing2 g c v := (rfl)

@[grind =]
lemma mumfordQuadForm_zero_right (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    mumfordQuadForm g c 0 = 0 := by
  simp [mumfordQuadForm_apply]

/-- Every Mumford quadratic form `q_c` is a quadratic refinement of `symplecticPairing2 g`. -/
theorem isQuadraticRefinement2_mumfordQuadForm (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsQuadraticRefinement2 g (mumfordQuadForm g c) := by
  intro u v
  simp only [mumfordQuadForm_apply, arfInvariant_add, symplecticPairing2_symm g c (u + v),
    symplecticPairing2_add_left, symplecticPairing2_symm g u c, symplecticPairing2_symm g v c]
  ring

/-- The map `c ↦ mumfordQuadForm g c` is injective on `V_g`. -/
theorem mumfordQuadForm_injective (g : ℕ) :
    Function.Injective (mumfordQuadForm g) := by
  intro c₁ c₂ h
  ext i
  · have h2 := congrFun h (0, Pi.single i 1)
    simp only [mumfordQuadForm_apply, arfInvariant_apply, symplecticPairing2_apply] at h2
    simpa [Pi.single_apply] using h2
  · have h1 := congrFun h (Pi.single i 1, 0)
    simp only [mumfordQuadForm_apply, arfInvariant_apply, symplecticPairing2_apply] at h1
    simpa [Pi.single_apply] using h1

/-- A theta characteristic `c ∈ V_g` is even if `arfInvariant g c = 0`. -/
def IsEvenThetaChar (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : Prop :=
  arfInvariant g c = 0

/-- Unfolding identity for `IsEvenThetaChar`. -/
theorem isEvenThetaChar_def (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsEvenThetaChar g c = (arfInvariant g c = 0) := (rfl)

@[simp, grind =]
lemma isEvenThetaChar_iff (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsEvenThetaChar g c ↔ arfInvariant g c = 0 := Iff.rfl

/-- Decidability of `IsEvenThetaChar` on finite `V_g`. -/
instance instDecidablePredIsEvenThetaChar (g : ℕ) : DecidablePred (IsEvenThetaChar g) :=
  fun c ↦ inferInstanceAs (Decidable (arfInvariant g c = 0))

/-- A theta characteristic `c ∈ V_g` is odd if `arfInvariant g c = 1`. -/
def IsOddThetaChar (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : Prop :=
  arfInvariant g c = 1

/-- Unfolding identity for `IsOddThetaChar`. -/
theorem isOddThetaChar_def (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsOddThetaChar g c = (arfInvariant g c = 1) := (rfl)

@[simp, grind =]
lemma isOddThetaChar_iff (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsOddThetaChar g c ↔ arfInvariant g c = 1 := Iff.rfl

/-- Decidability of `IsOddThetaChar` on finite `V_g`. -/
instance instDecidablePredIsOddThetaChar (g : ℕ) : DecidablePred (IsOddThetaChar g) :=
  fun c ↦ inferInstanceAs (Decidable (arfInvariant g c = 1))

theorem isOddThetaChar_iff_not_isEvenThetaChar (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsOddThetaChar g c ↔ ¬ IsEvenThetaChar g c := by
  simp only [isOddThetaChar_iff, isEvenThetaChar_iff]
  generalize arfInvariant g c = x
  fin_cases x
  · exact ⟨fun h ↦ (zero_ne_one h).elim, fun h ↦ (h rfl).elim⟩
  · exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ rfl⟩

/-- Shifting a theta characteristic by a basis vector `e_i` in the first block adds `c.2 i` to the
Arf invariant. -/
theorem arfInvariant_add_basis_fst (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) (i : Fin g) :
    arfInvariant g (c + (Pi.single i 1, 0)) = arfInvariant g c + c.2 i := by
  rw [arfInvariant_add]
  simp [arfInvariant_apply, symplecticPairing2_apply, Pi.single_apply]

/-- Shifting a theta characteristic by a basis vector `e_i` in the second block adds `c.1 i` to
the Arf invariant. -/
theorem arfInvariant_add_basis_snd (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) (i : Fin g) :
    arfInvariant g (c + (0, Pi.single i 1)) = arfInvariant g c + c.1 i := by
  rw [arfInvariant_add]
  simp [arfInvariant_apply, symplecticPairing2_apply, Pi.single_apply]

/-- At genus `g = 3`, there are `64` theta characteristics in total. -/
theorem card_thetaChar_three :
    Fintype.card ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) = 64 := by
  decide

/-- At genus `g = 3`, there are `36` even theta characteristics. -/
theorem card_evenThetaChar_three :
    (Finset.univ.filter (IsEvenThetaChar 3)).card = 36 := by
  decide

/-- At genus `g = 3`, there are `28` odd theta characteristics. -/
theorem card_oddThetaChar_three :
    (Finset.univ.filter (IsOddThetaChar 3)).card = 28 := by
  decide

/-- Parity of a Weierstrass theta subset `T` of a genus-$g$ hyperelliptic curve:
`((#T - (g + 1)) / 2 : ℤ) mod 2` (for `#T ≡ g + 1 (mod 2)`). -/
def weierstrassThetaParity (g cardT : ℕ) : ZMod 2 :=
  ((((cardT : ℤ) - (g + 1 : ℤ)) / 2 : ℤ) : ZMod 2)

/-- Unfolding identity for `weierstrassThetaParity`. -/
theorem weierstrassThetaParity_def (g cardT : ℕ) :
    weierstrassThetaParity g cardT = ((((cardT : ℤ) - (g + 1 : ℤ)) / 2 : ℤ) : ZMod 2) := (rfl)

@[simp, grind =]
lemma weierstrassThetaParity_apply (g cardT : ℕ) :
    weierstrassThetaParity g cardT = ((((cardT : ℤ) - (g + 1 : ℤ)) / 2 : ℤ) : ZMod 2) := (rfl)

/-- For a valid Weierstrass subset (`#T ≡ g + 1 (mod 2)`), `weierstrassThetaParity g cardT = 0` if
and only if `#T ≡ g + 1 (mod 4)`. -/
theorem weierstrassThetaParity_eq_zero_iff (g cardT : ℕ)
    (hvalid : (cardT : ℤ) % 2 = (g + 1 : ℤ) % 2) :
    weierstrassThetaParity g cardT = 0 ↔ (cardT : ℤ) % 4 = (g + 1 : ℤ) % 4 := by
  simp only [weierstrassThetaParity_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    omega
  · intro h
    refine ⟨((cardT : ℤ) - (g + 1 : ℤ)) / 4, ?_⟩
    omega

/-- Unique determination of an even theta characteristic `ε ∈ V_g` from the Arf-shifted basis
parities `ε.2 i + Arf(ε) = p₁ i` and `ε.1 i + Arf(ε) = p₂ i` when `Arf(p₂, p₁) = 0`. -/
theorem unique_delta_char_of_base_parity (g : ℕ) (p₁ p₂ : Fin g → ZMod 2)
    (heven : IsEvenThetaChar g (p₂, p₁)) :
    ∃! ε : (Fin g → ZMod 2) × (Fin g → ZMod 2),
      IsEvenThetaChar g ε ∧
      (∀ i : Fin g, ε.2 i + arfInvariant g ε = p₁ i) ∧
      (∀ i : Fin g, ε.1 i + arfInvariant g ε = p₂ i) := by
  refine ⟨(p₂, p₁), ?_, ?_⟩
  · have harf : arfInvariant g (p₂, p₁) = 0 := heven
    refine ⟨heven, fun i ↦ by simp only [harf, add_zero],
      fun i ↦ by simp only [harf, add_zero]⟩
  · rintro ⟨a, b⟩ ⟨hεeven, hb, ha⟩
    have harf : arfInvariant g (a, b) = 0 := hεeven
    ext i
    · simpa only [harf, add_zero] using ha i
    · simpa only [harf, add_zero] using hb i

/-- Unique determination of the binary coefficient vector `ε` of $S_\delta$ from the Weierstrass
congruences when the base point $\theta_\emptyset = (g-1)(\infty)$ has parity `Arf(ε) = 0`
(i.e. $S_\delta$ is even). -/
theorem unique_delta_char_of_weierstrass_congruence (g : ℕ) (cardT₁ cardT₂ : Fin g → ℕ)
    (heven : IsEvenThetaChar g
      (fun i ↦ weierstrassThetaParity g (cardT₂ i),
       fun i ↦ weierstrassThetaParity g (cardT₁ i))) :
    ∃! ε : (Fin g → ZMod 2) × (Fin g → ZMod 2),
      IsEvenThetaChar g ε ∧
      (∀ i : Fin g, ε.2 i + arfInvariant g ε = weierstrassThetaParity g (cardT₁ i)) ∧
      (∀ i : Fin g, ε.1 i + arfInvariant g ε = weierstrassThetaParity g (cardT₂ i)) :=
  unique_delta_char_of_base_parity g
    (fun i ↦ weierstrassThetaParity g (cardT₁ i))
    (fun i ↦ weierstrassThetaParity g (cardT₂ i)) heven

end ThetaCharacteristics

/-! ### Schrödinger Basis, Theta-Group Action, and Walsh–Hadamard Inversion -/

section SchroedingerSigns

variable (R : Type*) [CommRing R]

/-- The additive-to-multiplicative sign character `zmod2Sign x = (-1)^x.val ∈ R` on `ZMod 2`. -/
def zmod2Sign (x : ZMod 2) : R :=
  (-1 : R) ^ x.val

/-- Unfolding identity for `zmod2Sign`. -/
theorem zmod2Sign_def (x : ZMod 2) :
    zmod2Sign R x = (-1 : R) ^ x.val := (rfl)

/-- The asymmetric level-$2$ pairing `d((a₁, b₁), (a₂, b₂)) = (-1)^{a₁ · b₂}`
in `R`. -/
def twoTorsionSignPairing (g : ℕ)
    (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) : R :=
  zmod2Sign R (∑ i : Fin g, u.1 i * v.2 i)

/-- The Walsh character `χ(a, b) = (-1)^{a · b}` on `(Fin g → ZMod 2)^2`. -/
def walshSign (g : ℕ) (a b : Fin g → ZMod 2) : R :=
  zmod2Sign R (∑ i : Fin g, a i * b i)

end SchroedingerSigns

section SchroedingerSignLemmas

variable {R : Type*} [CommRing R]

@[simp, grind =]
lemma zmod2Sign_zero : zmod2Sign R 0 = 1 := by
  simp [zmod2Sign]

@[simp, grind =]
lemma zmod2Sign_one : zmod2Sign R 1 = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [zmod2Sign, h1]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2Sign_add (x y : ZMod 2) :
    zmod2Sign R (x + y) = zmod2Sign R x * zmod2Sign R y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [h11]

@[simp, grind =]
lemma zmod2Sign_mul_self (x : ZMod 2) : zmod2Sign R x * zmod2Sign R x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign R (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign R (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

/-- Unfolding identity for `twoTorsionSignPairing`. -/
theorem twoTorsionSignPairing_def (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g u v = zmod2Sign R (∑ i : Fin g, u.1 i * v.2 i) := (rfl)

@[simp, grind =]
lemma twoTorsionSignPairing_apply (g : ℕ) (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g u v = zmod2Sign R (∑ i : Fin g, u.1 i * v.2 i) := (rfl)

theorem twoTorsionSignPairing_add_left (g : ℕ)
    (u₁ u₂ v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g (u₁ + u₂) v =
      twoTorsionSignPairing R g u₁ v * twoTorsionSignPairing R g u₂ v := by
  simp only [twoTorsionSignPairing_apply, Prod.fst_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, zmod2Sign_add]

theorem twoTorsionSignPairing_add_right (g : ℕ)
    (u v₁ v₂ : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g u (v₁ + v₂) =
      twoTorsionSignPairing R g u v₁ * twoTorsionSignPairing R g u v₂ := by
  simp only [twoTorsionSignPairing_apply, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, zmod2Sign_add]

@[grind =]
lemma twoTorsionSignPairing_mul_self (g : ℕ)
    (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g u v * twoTorsionSignPairing R g u v = 1 :=
  zmod2Sign_mul_self _

/-- Commutator relation between the asymmetric pairing `twoTorsionSignPairing` and the standard
mod-$2$ symplectic pairing `symplecticPairing2`:
`d(u, v) * d(v, u) = (-1)^{e₂(u, v)}`. -/
theorem twoTorsionSignPairing_mul_swap (g : ℕ)
    (u v : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    twoTorsionSignPairing R g u v * twoTorsionSignPairing R g v u =
      zmod2Sign R (symplecticPairing2 g u v) := by
  simp only [twoTorsionSignPairing_apply, symplecticPairing2_apply, ← zmod2Sign_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Unfolding identity for `walshSign`. -/
theorem walshSign_def (g : ℕ) (a b : Fin g → ZMod 2) :
    walshSign R g a b = zmod2Sign R (∑ i : Fin g, a i * b i) := (rfl)

@[simp, grind =]
lemma walshSign_apply (g : ℕ) (a b : Fin g → ZMod 2) :
    walshSign R g a b = zmod2Sign R (∑ i : Fin g, a i * b i) := (rfl)

theorem walshSign_symm (g : ℕ) (a b : Fin g → ZMod 2) :
    walshSign R g a b = walshSign R g b a := by
  simp only [walshSign_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (b i)

@[grind =]
lemma walshSign_zero_left (g : ℕ) (b : Fin g → ZMod 2) : walshSign R g 0 b = 1 := by
  simp [walshSign_apply]

@[grind =]
lemma walshSign_zero_right (g : ℕ) (a : Fin g → ZMod 2) : walshSign R g a 0 = 1 := by
  simp [walshSign_apply]

theorem walshSign_add_left (g : ℕ) (a₁ a₂ b : Fin g → ZMod 2) :
    walshSign R g (a₁ + a₂) b = walshSign R g a₁ b * walshSign R g a₂ b := by
  simp only [walshSign_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, zmod2Sign_add]

theorem walshSign_add_right (g : ℕ) (a b₁ b₂ : Fin g → ZMod 2) :
    walshSign R g a (b₁ + b₂) = walshSign R g a b₁ * walshSign R g a b₂ := by
  simp only [walshSign_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, zmod2Sign_add]

@[grind =]
lemma walshSign_mul_self (g : ℕ) (a b : Fin g → ZMod 2) :
    walshSign R g a b * walshSign R g a b = 1 :=
  zmod2Sign_mul_self _

/-- Character orthogonality for Walsh signs: `∑ b, χ(a, b) = 2^g` if `a = 0`, else `0`. -/
theorem sum_walshSign (g : ℕ) (a : Fin g → ZMod 2) :
    (∑ b : Fin g → ZMod 2, walshSign R g a b) = if a = 0 then (2 : R) ^ g else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [Finset.sum_const, Fintype.card_pi, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin g, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨i, hi⟩
    have hai : a i = 1 := by
      rcases zmod2_eq_zero_or_one (a i) with h | h
      · exact (hi h).elim
      · exact h
    have hprod :
        (∑ b : Fin g → ZMod 2, walshSign R g a b) =
          ∏ j : Fin g, ∑ x : ZMod 2, zmod2Sign R (a j * x) := by
      simp only [walshSign_apply, zmod2Sign_sum]
      exact (Fintype.prod_sum (fun j x ↦ zmod2Sign R (a j * x))).symm
    rw [hprod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hai]
    have hfin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfin, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp

/-- Orthogonality of two Walsh characters: `∑ β, χ(β, a) * χ(β, c) = 2^g` if `a = c`,
else `0`. -/
theorem sum_walshSign_mul_walshSign (g : ℕ) (a c : Fin g → ZMod 2) :
    (∑ β : Fin g → ZMod 2, walshSign R g β a * walshSign R g β c) =
      if a = c then (2 : R) ^ g else 0 := by
  have hrew :
      ∑ β : Fin g → ZMod 2, walshSign R g β a * walshSign R g β c =
        ∑ β : Fin g → ZMod 2, walshSign R g (a + c) β := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← walshSign_add_right, walshSign_symm]
  rw [hrew, sum_walshSign]
  have hiff : a + c = 0 ↔ a = c := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      have h1 : a i + c i + c i = 0 + c i := congrArg (· + c i) hi
      rwa [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
    · intro h
      subst h
      ext i
      exact zmod2_add_self (a i)
  simp only [hiff]

end SchroedingerSignLemmas

section SchroedingerThetaDef

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The Schrödinger basis vector `θ_P = ∑ Q ∈ W₂, d((P, 0), (0, Q)) • f (P, Q)` built from
a level-$2$ Weil set `f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M`. -/
def schroedingerTheta (g : ℕ) (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (P : Fin g → ZMod 2) : M :=
  ∑ Q : Fin g → ZMod 2, twoTorsionSignPairing R g (P, 0) (0, Q) • f (P, Q)

/-- The $2$-torsion signed-permutation action on Kummer / Schrödinger coordinate tuples
`X : (Fin g → ZMod 2) → M`:
`((Q₁, Q₂) · X)_P = (-1)^{Q₂ · P} • X_{P + Q₁}`. -/
def kummerTwoTorsionAct (g : ℕ)
    (Q : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → M) (P : Fin g → ZMod 2) : M :=
  walshSign R g Q.2 P • X (P + Q.1)

end SchroedingerThetaDef

section SchroedingerModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Walsh–Hadamard inversion formula on `(Fin g → ZMod 2) → M`:
`∑ b, χ(a, b) • (∑ c, χ(b, c) • φ c) = (2^g : R) • φ a`. -/
theorem walshHadamard_inversion (g : ℕ) (φ : (Fin g → ZMod 2) → M) (a : Fin g → ZMod 2) :
    (∑ b : Fin g → ZMod 2,
      walshSign R g a b • ∑ c : Fin g → ZMod 2, walshSign R g b c • φ c) =
      ((2 : R) ^ g) • φ a := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ c : Fin g → ZMod 2,
      (∑ b : Fin g → ZMod 2, (walshSign R g a b * walshSign R g b c) • φ c) =
        (if a = c then (2 : R) ^ g else 0) • φ c := by
    intro c
    rw [← Finset.sum_smul]
    congr 1
    calc
      ∑ b : Fin g → ZMod 2, walshSign R g a b * walshSign R g b c
        = ∑ b : Fin g → ZMod 2, walshSign R g b a * walshSign R g b c := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [walshSign_symm g a b]
      _ = if a = c then (2 : R) ^ g else 0 := sum_walshSign_mul_walshSign g a c
  simp only [hinner, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Unfolding identity for `schroedingerTheta`. -/
theorem schroedingerTheta_def (g : ℕ) (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (P : Fin g → ZMod 2) :
    schroedingerTheta R g f P =
      ∑ Q : Fin g → ZMod 2, twoTorsionSignPairing R g (P, 0) (0, Q) • f (P, Q) := (rfl)

@[simp, grind =]
lemma schroedingerTheta_apply (g : ℕ) (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (P : Fin g → ZMod 2) :
    schroedingerTheta R g f P =
      ∑ Q : Fin g → ZMod 2, twoTorsionSignPairing R g (P, 0) (0, Q) • f (P, Q) := (rfl)

/-- Unfolding identity for `kummerTwoTorsionAct`. -/
theorem kummerTwoTorsionAct_def (g : ℕ)
    (Q : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → M) (P : Fin g → ZMod 2) :
    kummerTwoTorsionAct R g Q X P = walshSign R g Q.2 P • X (P + Q.1) := (rfl)

@[simp, grind =]
lemma kummerTwoTorsionAct_apply (g : ℕ)
    (Q : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → M) (P : Fin g → ZMod 2) :
    kummerTwoTorsionAct R g Q X P = walshSign R g Q.2 P • X (P + Q.1) := (rfl)

/-- Projective $2$-torsion composition law on Kummer coordinates:
`Q · (Q' · X) = d(Q, Q') • ((Q + Q') · X)`. -/
theorem kummerTwoTorsionAct_comp (g : ℕ)
    (Q Q' : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → M) (P : Fin g → ZMod 2) :
    kummerTwoTorsionAct R g Q (kummerTwoTorsionAct R g Q' X) P =
      twoTorsionSignPairing R g Q Q' • kummerTwoTorsionAct R g (Q + Q') X P := by
  simp only [kummerTwoTorsionAct_apply, smul_smul, Prod.fst_add, Prod.snd_add, add_assoc]
  congr 1
  rw [walshSign_add_right, walshSign_add_left, walshSign_symm g Q'.2 Q.1]
  have hd : twoTorsionSignPairing R g Q Q' = walshSign R g Q.1 Q'.2 := rfl
  rw [hd]
  ring

/-- Symplectic commutator law for the $2$-torsion action on Kummer coordinates:
`Q · (Q' · X) = (-1)^{e₂(Q, Q')} • (Q' · (Q · X))`. -/
theorem kummerTwoTorsionAct_comm (g : ℕ)
    (Q Q' : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → M) (P : Fin g → ZMod 2) :
    kummerTwoTorsionAct R g Q (kummerTwoTorsionAct R g Q' X) P =
      zmod2Sign R (symplecticPairing2 g Q Q') •
        kummerTwoTorsionAct R g Q' (kummerTwoTorsionAct R g Q X) P := by
  rw [kummerTwoTorsionAct_comp, kummerTwoTorsionAct_comp, add_comm Q' Q, smul_smul,
    ← twoTorsionSignPairing_mul_swap, mul_assoc, twoTorsionSignPairing_mul_self, mul_one]

/-- Squaring scalar Kummer coordinates eliminates the Walsh signs, leaving a pure coordinate
permutation `P ↦ P + Q.1`. -/
theorem kummerTwoTorsionAct_sq (g : ℕ)
    (Q : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (X : (Fin g → ZMod 2) → R) (P : Fin g → ZMod 2) :
    (kummerTwoTorsionAct R g Q X P) ^ 2 = (X (P + Q.1)) ^ 2 := by
  simp only [kummerTwoTorsionAct_apply, smul_eq_mul, mul_pow, sq (walshSign R g Q.2 P),
    walshSign_mul_self, one_mul]

/-- Theta-group action formula on the Schrödinger basis: if `act Q` acts $R$-linearly on `M` with
`act Q (f S) = d(Q, S) • f (Q + S)`, then
`act (Q₁, Q₂) (θ_P) = d((Q₁ + P, 0), (0, Q₂)) • θ_{P + Q₁}`. -/
theorem thetaGroupAct_schroedingerTheta (g : ℕ)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M →ₗ[R] M)
    (hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S))
    (Q₁ Q₂ P : Fin g → ZMod 2) :
    act (Q₁, Q₂) (schroedingerTheta R g f P) =
      twoTorsionSignPairing R g (Q₁ + P, 0) (0, Q₂) • schroedingerTheta R g f (P + Q₁) := by
  simp only [schroedingerTheta_apply, map_sum, map_smul, hact, smul_smul, Finset.smul_sum]
  have hterm : ∀ Q : Fin g → ZMod 2,
      (twoTorsionSignPairing R g (P, 0) (0, Q) *
        twoTorsionSignPairing R g (Q₁, Q₂) (P, Q)) • f ((Q₁, Q₂) + (P, Q)) =
      (twoTorsionSignPairing R g (Q₁ + P, 0) (0, Q₂) *
        twoTorsionSignPairing R g (P + Q₁, 0) (0, Q₂ + Q)) • f (P + Q₁, Q₂ + Q) := by
    intro Q
    have hp : (Q₁, Q₂) + (P, Q) = (P + Q₁, Q₂ + Q) := by
      ext i <;> simp [add_comm]
    rw [hp]
    congr 1
    simp only [twoTorsionSignPairing_apply, ← zmod2Sign_add]
    congr 1
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    have hcalc : P i * Q i + Q₁ i * Q i =
        (Q₁ i + P i) * Q₂ i + (P i + Q₁ i) * (Q₂ i + Q i) := by
      calc
        P i * Q i + Q₁ i * Q i
          = (P i + Q₁ i) * Q i := by ring
        _ = ((Q₁ i + P i) * Q₂ i + (Q₁ i + P i) * Q₂ i) + (P i + Q₁ i) * Q i := by
              rw [h2, zero_add]
        _ = (Q₁ i + P i) * Q₂ i + (P i + Q₁ i) * (Q₂ i + Q i) := by ring
    exact hcalc
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addLeft Q₂) _ _ (fun _ ↦ rfl)

/-- Kummer coordinate permutation-up-to-sign law for the Schrödinger basis: `act (Q₁, Q₂)` acts on
`P ↦ θ_P` as the signed permutation `kummerTwoTorsionAct R g (Q₁, Q₂)` up to the `P`-independent
global sign `d((Q₁, 0), (0, Q₂))`. -/
theorem thetaGroupAct_schroedingerTheta_kummer (g : ℕ)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M →ₗ[R] M)
    (hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S))
    (Q₁ Q₂ P : Fin g → ZMod 2) :
    act (Q₁, Q₂) (schroedingerTheta R g f P) =
      twoTorsionSignPairing R g (Q₁, 0) (0, Q₂) •
        kummerTwoTorsionAct R g (Q₁, Q₂) (schroedingerTheta R g f) P := by
  rw [thetaGroupAct_schroedingerTheta g f act hact Q₁ Q₂ P, kummerTwoTorsionAct_apply, smul_smul]
  congr 1
  have hadd : (Q₁ + P, (0 : Fin g → ZMod 2)) = (Q₁, 0) + (P, 0) := by
    ext i <;> simp
  rw [hadd, twoTorsionSignPairing_add_left]
  congr 1
  rw [twoTorsionSignPairing_apply, ← walshSign_apply, walshSign_symm]

/-- Kummer coordinate permutation-up-to-sign translation law for a level-$2$ normal Weil cocycle:
if `f Q x * f S (x + ι Q) = d(Q, S) * f (Q + S) x`, then translating the Schrödinger coordinate
tuple `P ↦ θ_P(x)` by `ι (Q₁, Q₂)` permutes coordinates by `P ↦ P + Q₁` up to the Walsh signs
`(-1)^{Q₂ · P}` and the `P`-independent projective factor `d((Q₁, 0), (0, Q₂)) * f (Q₁, Q₂) x`. -/
theorem kummerCoord_translate_weilCocycle {A : Type*} [Add A] (g : ℕ)
    (ι : (Fin g → ZMod 2) × (Fin g → ZMod 2) → A)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → A → R)
    (hcocycle : ∀ Q S x,
      f Q x * f S (x + ι Q) = twoTorsionSignPairing R g Q S * f (Q + S) x)
    (Q₁ Q₂ : Fin g → ZMod 2) (x : A) (P : Fin g → ZMod 2) :
    (twoTorsionSignPairing R g (Q₁, 0) (0, Q₂) * f (Q₁, Q₂) x) *
      schroedingerTheta R g (fun S ↦ f S (x + ι (Q₁, Q₂))) P =
      kummerTwoTorsionAct R g (Q₁, Q₂) (schroedingerTheta R g (fun S ↦ f S x)) P := by
  let act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → (A → R) →ₗ[R] (A → R) := fun Q ↦
    { toFun := fun s y ↦ f Q y * s (y + ι Q)
      map_add' := fun s₁ s₂ ↦ funext fun y ↦ mul_add _ _ _
      map_smul' := fun r s ↦ funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S) := fun Q S ↦
    funext fun y ↦ hcocycle Q S y
  have htheta := congrFun (thetaGroupAct_schroedingerTheta_kummer g f act hact Q₁ Q₂ P) x
  have heval : ∀ (y : A) (R₁ : Fin g → ZMod 2),
      schroedingerTheta R g f R₁ y = schroedingerTheta R g (fun S ↦ f S y) R₁ := fun y R₁ ↦ by
    simp only [schroedingerTheta_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    kummerTwoTorsionAct_apply, heval] at htheta
  rw [mul_assoc, htheta, ← mul_assoc, twoTorsionSignPairing_mul_self, one_mul]
  rfl

/-- Under a level-$2$ theta-group action `act`, every `W₂`-average `∑ S, f (Δ, S)` is invariant
under `act (0, Q₂)`. -/
theorem thetaGroupAct_sum_weilSection_snd (g : ℕ)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M →ₗ[R] M)
    (hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S))
    (Δ Q₂ : Fin g → ZMod 2) :
    act (0, Q₂) (∑ S : Fin g → ZMod 2, f (Δ, S)) = ∑ S : Fin g → ZMod 2, f (Δ, S) := by
  simp only [map_sum, hact]
  have hterm : ∀ S : Fin g → ZMod 2,
      twoTorsionSignPairing R g (0, Q₂) (Δ, S) • f ((0, Q₂) + (Δ, S)) = f (Δ, Q₂ + S) := by
    intro S
    have hsign : twoTorsionSignPairing R g (0, Q₂) (Δ, S) = 1 := by
      simp [twoTorsionSignPairing_apply]
    have hp : ((0 : Fin g → ZMod 2), Q₂) + (Δ, S) = (Δ, Q₂ + S) := by
      ext i <;> simp
    rw [hsign, one_smul, hp]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addLeft Q₂) _ _ (fun _ ↦ rfl)

/-- Transporting the `W₂`-average `∑ S, f (P + R₁, S)` by `act (R₁, 0)` produces the `R₁`-th
Walsh–Fourier component of `S ↦ f (P, S)`. -/
theorem thetaGroupAct_fst_sum_weilSection (g : ℕ)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M →ₗ[R] M)
    (hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S))
    (P R₁ : Fin g → ZMod 2) :
    act (R₁, 0) (∑ S : Fin g → ZMod 2, f (P + R₁, S)) =
      ∑ S : Fin g → ZMod 2, twoTorsionSignPairing R g (R₁, 0) (0, S) • f (P, S) := by
  simp only [map_sum, hact]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hp : (R₁, (0 : Fin g → ZMod 2)) + (P + R₁, S) = (P, S) := by
    ext i
    · simp only [Prod.fst_add, Pi.add_apply]
      calc
        R₁ i + (P i + R₁ i) = P i + (R₁ i + R₁ i) := by ring
        _ = P i := by rw [zmod2_add_self, add_zero]
    · simp
  rw [hp]
  rfl

/-- Recovering every Weil section `f (P, Q)` from the Schrödinger basis
`{schroedingerTheta R g f R₁}` (up to the scalar `2^g`): under the level-$2$ theta-group action
`act`, if each `W₂`-invariant average `∑ S, f (Δ, S)` lies in the `1`-dimensional eigenspace
`R • θ₀` with scalar ratio `c Δ` (i.e. `∑ S, f (Δ, S) = c Δ • θ₀`), then transport by
`act (R₁, 0)` and Walsh–Hadamard inversion express `((2 : R) ^ g) • f (P, Q)` directly in terms
of `schroedingerTheta R g f R₁`. -/
theorem recover_weilSection_from_schroedinger (g : ℕ)
    (f : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M)
    (act : (Fin g → ZMod 2) × (Fin g → ZMod 2) → M →ₗ[R] M)
    (hact : ∀ Q S, act Q (f S) = twoTorsionSignPairing R g Q S • f (Q + S))
    (c : (Fin g → ZMod 2) → R)
    (hinv : ∀ Δ : Fin g → ZMod 2,
      (∑ S : Fin g → ZMod 2, f (Δ, S)) = c Δ • schroedingerTheta R g f 0)
    (P Q : Fin g → ZMod 2) :
    (∑ R₁ : Fin g → ZMod 2,
      (twoTorsionSignPairing R g (R₁, 0) (0, Q) * c (P + R₁)) •
        schroedingerTheta R g f R₁) =
      ((2 : R) ^ g) • f (P, Q) := by
  have hcomp : ∀ R₁ : Fin g → ZMod 2,
      c (P + R₁) • schroedingerTheta R g f R₁ =
        ∑ S : Fin g → ZMod 2, twoTorsionSignPairing R g (R₁, 0) (0, S) • f (P, S) := by
    intro R₁
    have h1 := congrArg (act (R₁, 0)) (hinv (P + R₁))
    rw [thetaGroupAct_fst_sum_weilSection g f act hact P R₁, map_smul,
      thetaGroupAct_schroedingerTheta g f act hact R₁ 0 0] at h1
    have hsign : twoTorsionSignPairing R g (R₁ + 0, 0) (0, 0) = 1 := by
      simp [twoTorsionSignPairing_apply]
    rw [hsign, one_smul, zero_add] at h1
    exact h1.symm
  have h := walshHadamard_inversion (R := R) g (fun S ↦ f (P, S)) Q
  rw [← h]
  refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
  rw [mul_smul, hcomp R₁, twoTorsionSignPairing_apply, ← walshSign_apply, walshSign_symm]
  rfl

end SchroedingerModule

section Koizumi

variable {R : Type*} [CommRing R]

/-- Exact equivalence between the forward and inverse Koizumi addition identities over any
commutative ring in which `(2 : R)` is invertible (e.g. `ℂ`). -/
theorem koizumi_schroedinger_to_iff_to_schroedinger (g : ℕ)
    (h2 : IsUnit (2 : R))
    (X₀ Xz : (Fin g → ZMod 2) → R)
    (Tsq : (Fin g → ZMod 2) → (Fin g → ZMod 2) → R) :
    (∀ a b : Fin g → ZMod 2,
      Tsq a b = ∑ β : Fin g → ZMod 2, walshSign R g β b * (Xz β * X₀ (β + a))) ↔
    (∀ a b : Fin g → ZMod 2,
      (2 : R) ^ g * (Xz a * X₀ b) =
        ∑ β : Fin g → ZMod 2, walshSign R g β a * Tsq (a + b) β) := by
  have h2g : IsUnit ((2 : R) ^ g) := h2.pow g
  constructor
  · intro hfwd a b
    symm
    calc
      ∑ β : Fin g → ZMod 2, walshSign R g β a * Tsq (a + b) β
        = ∑ β : Fin g → ZMod 2,
            walshSign R g β a *
              ∑ γ : Fin g → ZMod 2, walshSign R g γ β * (Xz γ * X₀ (γ + (a + b))) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hfwd (a + b) β]
      _ = ∑ β : Fin g → ZMod 2,
            walshSign R g a β •
              ∑ γ : Fin g → ZMod 2, walshSign R g β γ • (Xz γ * X₀ (γ + (a + b))) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [walshSign_symm g a β, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [walshSign_symm g β γ, smul_eq_mul]
      _ = ((2 : R) ^ g) • (Xz a * X₀ (a + (a + b))) :=
            walshHadamard_inversion (R := R) g (fun γ ↦ Xz γ * X₀ (γ + (a + b))) a
      _ = (2 : R) ^ g * (Xz a * X₀ b) := by
            rw [smul_eq_mul]
            have hab : a + (a + b) = b := by
              ext i
              simp [← add_assoc, zmod2_add_self]
            rw [hab]
  · intro hrev a b
    apply h2g.mul_left_cancel
    have hstep :
        (2 : R) ^ g *
          (∑ β : Fin g → ZMod 2, walshSign R g β b * (Xz β * X₀ (β + a))) =
        ∑ β : Fin g → ZMod 2,
          walshSign R g β b * ((2 : R) ^ g * (Xz β * X₀ (β + a))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hstep]
    have hsub : ∀ β : Fin g → ZMod 2, β + (β + a) = a := fun β ↦ by
      ext i
      simp [← add_assoc, zmod2_add_self]
    calc
      (2 : R) ^ g * Tsq a b
        = ((2 : R) ^ g) • Tsq a b := by rw [smul_eq_mul]
      _ = ∑ β : Fin g → ZMod 2,
            walshSign R g b β • ∑ γ : Fin g → ZMod 2, walshSign R g β γ • Tsq a γ :=
            (walshHadamard_inversion (R := R) g (fun γ ↦ Tsq a γ) b).symm
      _ = ∑ β : Fin g → ZMod 2,
            walshSign R g β b *
              ∑ γ : Fin g → ZMod 2, walshSign R g γ β * Tsq (β + (β + a)) γ := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [walshSign_symm g b β, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [walshSign_symm g β γ, smul_eq_mul, hsub β]
      _ = ∑ β : Fin g → ZMod 2,
            walshSign R g β b * ((2 : R) ^ g * (Xz β * X₀ (β + a))) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hrev β (β + a)]

end Koizumi

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsQuadraticRefinement2`, `IsEvenThetaChar`, and
`IsOddThetaChar` on nontrivial genus-$1$ characteristics `V_1 = (ZMod 2)^2`. -/
theorem exists_nontrivial_thetaChar_witnesses :
    (∃ q, IsQuadraticRefinement2 1 q) ∧
    (∃ q, ¬ IsQuadraticRefinement2 1 q) ∧
    (∃ c, IsEvenThetaChar 1 c) ∧
    (∃ c, ¬ IsEvenThetaChar 1 c) ∧
    (∃ c, IsOddThetaChar 1 c) ∧
    (∃ c, ¬ IsOddThetaChar 1 c) := by
  refine ⟨⟨mumfordQuadForm 1 0, isQuadraticRefinement2_mumfordQuadForm 1 0⟩,
    ⟨fun _ ↦ 0, ?_⟩,
    ⟨(0, 0), by decide⟩,
    ⟨(fun _ ↦ 1, fun _ ↦ 1), by decide⟩,
    ⟨(fun _ ↦ 1, fun _ ↦ 1), by decide⟩,
    ⟨(0, 0), by decide⟩⟩
  intro h
  have h1 := h (fun _ ↦ 1, 0) (0, fun _ ↦ 1)
  have h2 : symplecticPairing2 1 (fun _ ↦ 1, 0) (0, fun _ ↦ 1) = 1 := by decide
  rw [h2] at h1
  norm_num at h1

/-- Non-vacuity witness for `recover_weilSection_from_schroedinger` and
`kummerCoord_translate_weilCocycle` at genus `g = 1` over `ℤ`: a genuine level-$2$ Weil family
with nonconstant ratios `c` and nonzero Schrödinger basis vectors, together with a nontrivial
normal Weil cocycle. -/
private theorem exists_nontrivial_schroedinger_recovery_witness :
    (∃ (f : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) → ℤ)
       (act : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) →
         ((Fin 1 → ZMod 2) → ℤ) →ₗ[ℤ] ((Fin 1 → ZMod 2) → ℤ))
       (c : (Fin 1 → ZMod 2) → ℤ),
      (∀ Q S, act Q (f S) = twoTorsionSignPairing ℤ 1 Q S • f (Q + S)) ∧
      (∀ Δ, (∑ S : Fin 1 → ZMod 2, f (Δ, S)) = c Δ • schroedingerTheta ℤ 1 f 0) ∧
      schroedingerTheta ℤ 1 f 0 ≠ 0 ∧
      schroedingerTheta ℤ 1 f (fun _ ↦ 1) ≠ 0 ∧
      c 0 ≠ c (fun _ ↦ 1)) ∧
    (∃ f : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) →
        (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) → ℤ,
      (∀ Q S x, f Q x * f S (x + Q) = twoTorsionSignPairing ℤ 1 Q S * f (Q + S) x) ∧
      schroedingerTheta ℤ 1 (fun S ↦ f S (0, 0)) 0 ≠ 0) := by
  constructor
  · let c : (Fin 1 → ZMod 2) → ℤ := fun x ↦ if x 0 = 0 then 1 else 2
    let f : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) → ℤ :=
      fun S x ↦ twoTorsionSignPairing ℤ 1 (x, 0) (0, S.2) * c (x + S.1)
    let act : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) →
        ((Fin 1 → ZMod 2) → ℤ) →ₗ[ℤ] ((Fin 1 → ZMod 2) → ℤ) := fun Q ↦
      { toFun := fun φ x ↦ twoTorsionSignPairing ℤ 1 (x, 0) (0, Q.2) * φ (x + Q.1)
        map_add' := fun φ₁ φ₂ ↦ funext fun x ↦ mul_add _ _ _
        map_smul' := fun r φ ↦ funext fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    refine ⟨f, act, c, ?_, ?_, ?_, ?_, ?_⟩
    · intro Q S
      funext x
      simp only [act, f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Prod.fst_add, Prod.snd_add]
      have harg : x + Q.1 + S.1 = x + (Q.1 + S.1) := add_assoc _ _ _
      rw [harg, ← mul_assoc, ← mul_assoc]
      congr 1
      have hsplit : twoTorsionSignPairing ℤ 1 (x + Q.1, 0) (0, S.2) =
          twoTorsionSignPairing ℤ 1 (x, 0) (0, S.2) *
            twoTorsionSignPairing ℤ 1 (Q.1, 0) (0, S.2) := by
        have hadd : (x + Q.1, (0 : Fin 1 → ZMod 2)) = (x, 0) + (Q.1, 0) := by
          ext i <;> simp
        rw [hadd, twoTorsionSignPairing_add_left]
      have hsplit2 : twoTorsionSignPairing ℤ 1 (x, 0) (0, Q.2 + S.2) =
          twoTorsionSignPairing ℤ 1 (x, 0) (0, Q.2) *
            twoTorsionSignPairing ℤ 1 (x, 0) (0, S.2) := by
        have hadd : ((0 : Fin 1 → ZMod 2), Q.2 + S.2) = (0, Q.2) + (0, S.2) := by
          ext i <;> simp
        rw [hadd, twoTorsionSignPairing_add_right]
      have hQ : twoTorsionSignPairing ℤ 1 Q S = twoTorsionSignPairing ℤ 1 (Q.1, 0) (0, S.2) := rfl
      rw [hsplit, hsplit2, hQ]
      ring
    · intro Δ
      funext x
      have hsum : ∀ (P : Fin 1 → ZMod 2),
          (∑ S : Fin 1 → ZMod 2, f (P, S)) x =
            if x = 0 then (2 : ℤ) * c P else 0 := fun P ↦ by
        simp only [f, Finset.sum_apply, ← Finset.sum_mul]
        have hwalsh :
            (∑ S : Fin 1 → ZMod 2, twoTorsionSignPairing ℤ 1 (x, 0) (0, S)) =
              if x = 0 then (2 : ℤ) ^ 1 else 0 := by
          simpa only [twoTorsionSignPairing_apply, ← walshSign_apply] using
            sum_walshSign (R := ℤ) 1 x
        rw [hwalsh]
        split_ifs with hx
        · subst hx; simp
        · simp
      have hθ0 : schroedingerTheta ℤ 1 f 0 x = if x = 0 then (2 : ℤ) * c 0 else 0 := by
        have h0 : schroedingerTheta ℤ 1 f 0 = ∑ S : Fin 1 → ZMod 2, f (0, S) := by
          simp [schroedingerTheta_apply]
        rw [h0, hsum 0]
      rw [hsum Δ, Pi.smul_apply, smul_eq_mul, hθ0]
      have hc0 : c 0 = 1 := rfl
      rw [hc0]
      split_ifs <;> ring
    · intro h
      have h0 := congrFun h 0
      have hval : schroedingerTheta ℤ 1 f 0 0 = 2 := by
        have hsum0 : schroedingerTheta ℤ 1 f 0 0 =
            ∑ S : Fin 1 → ZMod 2, f (0, S) 0 := by
          simp [schroedingerTheta_apply, Finset.sum_apply]
        rw [hsum0]
        decide
      rw [hval] at h0
      norm_num at h0
    · intro h
      have h1 := congrFun h (fun _ ↦ 1)
      have hval : schroedingerTheta ℤ 1 f (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by
        simp only [schroedingerTheta_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        decide
      rw [hval] at h1
      norm_num at h1
    · decide
  · refine ⟨fun Q x ↦ twoTorsionSignPairing ℤ 1 x Q, ?_, ?_⟩
    · intro Q S x
      dsimp only
      rw [twoTorsionSignPairing_add_left, twoTorsionSignPairing_add_right]
      ring
    · have hval : schroedingerTheta ℤ 1
          (fun S ↦ twoTorsionSignPairing ℤ 1 (0, 0) S) 0 = 2 := by
        simp only [schroedingerTheta_apply, smul_eq_mul]
        decide
      rw [hval]
      norm_num

end Witnesses

end AlgebraicGeometry
