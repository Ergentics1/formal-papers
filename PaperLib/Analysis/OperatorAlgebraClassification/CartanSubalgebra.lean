module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra.ConditionalExpectation
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Cartan Subalgebras, Strong Solidity, Popa Intertwining, and $W^*$-Superrigidity

Foundations (under standard Lean axioms) for abelian concrete von Neumann algebras, relative
commutants, the
diffuseness obstruction to finite-dimensionality, maximal abelian subalgebras (MASAs), unitary
normalizers and normalizer von Neumann algebras, Cartan subalgebras, Ozawa–Popa strong solidity,
commuting Type $\mathrm{II}_1$ factor decompositions, prime factors, Popa's asymptotic orthogonality
and intertwining-by-bimodules relation ($Q \prec_M B$), and $W^*$-superrigidity of countable
discrete groups.

## Main declarations

* Abelian subalgebras, relative commutants, and diffuseness: `IsAbelian`, `relCommutant`,
  `not_finiteDimensional_of_isDiffuse`, `not_isDiffuse_bot`, `not_isDiffuse_top_euclideanSpace`,
  `not_isDiffuse_diagVonNeumannAlgebra` (plus `_def`/`_iff`, lattice, and spatial-transfer lemmas).
* MASAs, unitary normalizers, faithful normal conditional expectations, and Cartan subalgebras:
  `IsMaximalAbelianSubalgebra`, `unitaryNormalizer`, `normalizerVonNeumannAlgebra`,
  `normalizerVonNeumannAlgebra_le`, `le_normalizerVonNeumannAlgebra_self`,
  `relCommutant_le_normalizerVonNeumannAlgebra`, `le_normalizerVonNeumannAlgebra_of_commuting`,
  `IsFaithfulConditionalExpectation`, `IsNormalConditionalExpectation`,
  `HasFaithfulNormalConditionalExpectation`, `isNormalConditionalExpectation_of_finiteDimensional`,
  `IsCartanSubalgebra`, `not_isFaithfulConditionalExpectation_top_of_isDiffuse`,
  `not_isCartanSubalgebra_top_of_isDiffuse`, and concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)` (`isMaximalAbelianSubalgebra_diagVonNeumannAlgebra_top`,
  `isCartanSubalgebra_diagVonNeumannAlgebra_top`,
  `not_isMaximalAbelianSubalgebra_bot_top_fin_two`, `not_isCartanSubalgebra_bot_top_fin_two`).
* Strong solidity, commuting Type $\mathrm{II}_1$ decompositions, and primeness:
  `IsStronglySolid`, `isStronglySolid_of_finiteDimensional`, `IsCommutingTypeII1Decomposition`,
  `IsPrimeFactor`, `not_isCartanSubalgebra_of_isStronglySolid`,
  `not_isCommutingTypeII1Decomposition_of_isStronglySolid`, and spatial-conjugation invariance.
* Popa intertwining and $W^*$-superrigidity: `PopaAsymptoticOrthogonal`, `PopaIntertwinesIn`,
  `popaIntertwinesIn_self`, `popaIntertwinesIn_of_unitary_conj`, `scalarExpectation`,
  `popaAsymptoticOrthogonal_bot_of_infinite`, `IsWStarSuperrigidGroup`,
  `isWStarSuperrigidGroup_punit`, `not_isWStarSuperrigidGroup_zmod_four`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Abelian Subalgebras, Relative Commutants, and Diffuseness Obstruction -/

section AbelianAndRelCommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M : VonNeumannAlgebra H` is **abelian** if $M \le M'$. -/
def IsAbelian (M : VonNeumannAlgebra H) : Prop := M ≤ M.commutant

/-- Definitional equality for `VonNeumannAlgebra.IsAbelian`. -/
theorem isAbelian_def (M : VonNeumannAlgebra H) : M.IsAbelian = (M ≤ M.commutant) := rfl

/-- A concrete von Neumann algebra is abelian iff it is contained in its commutant. -/
@[grind =] theorem isAbelian_iff {M : VonNeumannAlgebra H} : M.IsAbelian ↔ M ≤ M.commutant :=
  Iff.rfl

/-- Any two elements of an abelian concrete von Neumann algebra commute. -/
theorem IsAbelian.comm {M : VonNeumannAlgebra H} (hM : M.IsAbelian) {x y : H →L[ℂ] H}
    (hx : x ∈ M) (hy : y ∈ M) : x * y = y * x := (mem_commutant_iff.mp (hM hx) y hy).symm

/-- The scalar von Neumann algebra $\mathbb{C} \cdot 1_H = \bot$ is abelian. -/
theorem isAbelian_bot : (⊥ : VonNeumannAlgebra H).IsAbelian := by
  rw [isAbelian_iff, commutant_bot]; exact le_top

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is abelian. -/
theorem isAbelian_diagVonNeumannAlgebra : diagVonNeumannAlgebra.IsAbelian := by
  rw [isAbelian_iff, commutant_diagVonNeumannAlgebra]

/-- On `EuclideanSpace ℂ (Fin 2)`, $\mathcal{B}(\mathbb{C}^2) = \top$ is not abelian. -/
theorem not_isAbelian_top_fin_two :
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsAbelian := by
  intro hab; rw [isAbelian_iff, commutant_top] at hab
  exact not_isFactor_diagVonNeumannAlgebra (isFactor_iff.mpr <| by
    rw [center_diagVonNeumannAlgebra]; exact le_bot_iff.mp (le_top.trans hab))

/-- The **relative commutant** $Q' \cap M$ of `Q` inside `M`. -/
noncomputable def relCommutant (M Q : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  M ⊓ Q.commutant

/-- Definitional equality for `VonNeumannAlgebra.relCommutant`. -/
theorem relCommutant_def (M Q : VonNeumannAlgebra H) : relCommutant M Q = M ⊓ Q.commutant := rfl

/-- Membership characterization for the relative commutant `relCommutant M Q`. -/
@[simp, grind =] theorem mem_relCommutant_iff {M Q : VonNeumannAlgebra H} {x : H →L[ℂ] H} :
    x ∈ relCommutant M Q ↔ x ∈ M ∧ x ∈ Q.commutant := by rw [relCommutant_def, mem_inf]

/-- The relative commutant $Q' \cap M$ is contained in `M`. -/
theorem relCommutant_le_left (M Q : VonNeumannAlgebra H) : relCommutant M Q ≤ M := inf_le_left

/-- The relative commutant $Q' \cap M$ is contained in `Q.commutant`. -/
theorem relCommutant_le_commutant (M Q : VonNeumannAlgebra H) :
    relCommutant M Q ≤ Q.commutant := inf_le_right

/-- Relative commutants are antitone in the second argument. -/
theorem relCommutant_antitone_right {M Q₁ Q₂ : VonNeumannAlgebra H} (h : Q₁ ≤ Q₂) :
    relCommutant M Q₂ ≤ relCommutant M Q₁ := inf_le_inf_left M (commutant_le_commutant h)

/-- The relative commutant of `M` inside itself equals its center $Z(M)$. -/
@[simp] theorem relCommutant_self_eq_center (M : VonNeumannAlgebra H) :
    relCommutant M M = M.center := rfl

private lemma exists_ortho_proj_split {M : Type*} [Ring M] [StarRing M]
    (hdiff : StarProjection.IsDiffuse M) {r : M} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ e r' : M, IsStarProjection e ∧ e ≠ 0 ∧ StarProjection.ProjLe e r ∧
      IsStarProjection r' ∧ r' ≠ 0 ∧ StarProjection.ProjLe r' r ∧ e * r' = 0 := by
  have hnot := hdiff r; rw [StarProjection.isMinimalProjection_iff] at hnot; push Not at hnot
  obtain ⟨q, hq, hqr, hq0, hqne⟩ := hnot hr0 hr
  refine ⟨q, r - q, hq, hq0, hqr, hqr.isStarProjection_sub hq hr, sub_ne_zero.mpr hqne.symm, ?_,
    hqr.mul_sub hq⟩
  rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, hqr.mul_eq]

/-- **Diffuseness obstruction to finite-dimensionality (under standard Lean axioms).** Every
nontrivial diffuse
concrete von Neumann algebra `M : VonNeumannAlgebra H` is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_of_isDiffuse {M : VonNeumannAlgebra H} [Nontrivial M]
    (hM : StarProjection.IsDiffuse M) : ¬ FiniteDimensional ℂ M := fun hfin ↦ by
  let P := {x : M // IsStarProjection x ∧ x ≠ 0}
  have hsplit (x : P) : ∃ p : P × P,
      StarProjection.ProjLe p.1.1 x.1 ∧ StarProjection.ProjLe p.2.1 x.1 ∧ p.1.1 * p.2.1 = 0 := by
    obtain ⟨e, r', he, he0, her, hr', hr'0, hr'r, her'⟩ := exists_ortho_proj_split hM x.2.1 x.2.2
    exact ⟨(⟨e, he, he0⟩, ⟨r', hr', hr'0⟩), her, hr'r, her'⟩
  let split : P → P × P := fun x ↦ (hsplit x).choose
  have hspec (x : P) := (hsplit x).choose_spec
  let seq : ℕ → P := Nat.rec ⟨1, .one M, one_ne_zero⟩ fun _ prev ↦ (split prev).2
  let e : ℕ → M := fun n ↦ (split (seq n)).1.1
  have hseq_le (n k : ℕ) : StarProjection.ProjLe (seq (n + k)).1 (seq n).1 := by
    induction k with
    | zero => exact StarProjection.projLe_refl (seq n).2.1
    | succ k ih => exact (hspec (seq (n + k))).2.1.trans ih
  have hortho_lt {i j : ℕ} (hij : i < j) : e i * e j = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    have hmul_r : (seq (i + 1)).1 * e (i + 1 + k) = e (i + 1 + k) :=
      ((hspec (seq (i + 1 + k))).1.trans (hseq_le (i + 1) k)).mul_eq_right
        (split (seq (i + 1 + k))).1.2.1 (seq (i + 1)).2.1
    rw [← hmul_r, ← mul_assoc, (hspec (seq i)).2.2, zero_mul]
  have hortho {i j : ℕ} (hij : i ≠ j) : e i * e j = 0 :=
    (lt_or_gt_of_ne hij).elim hortho_lt fun hgt ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection
        (split (seq _)).1.2.1 (split (seq _)).1.2.1 (hortho_lt hgt)
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']; intro s c hsum j hj
    have hmul : e j * (∑ i ∈ s, c i • e i) = 0 := by rw [hsum, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single j] at hmul
    · rw [mul_smul_comm, (split (seq j)).1.2.1.isIdempotentElem.eq] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (split (seq j)).1.2.2
    · intro i _ hij; rw [mul_smul_comm, hortho hij.symm, smul_zero]
    · intro hj'; exact (hj' hj).elim
  have : Finite ℕ := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finiteDimensional
  exact not_finite ℕ

private lemma nontrivial_of_nontrivial_hilbert [Nontrivial H] (M : VonNeumannAlgebra H) :
    Nontrivial M := ⟨⟨0, 1, fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val h).symm)⟩⟩

/-- On any nontrivial Hilbert space `H`, the scalar von Neumann algebra $\bot$ is not diffuse. -/
theorem not_isDiffuse_bot [Nontrivial H] :
    ¬ StarProjection.IsDiffuse (⊥ : VonNeumannAlgebra H) := by
  have := nontrivial_of_nontrivial_hilbert (⊥ : VonNeumannAlgebra H)
  have hfin : FiniteDimensional ℂ (⊥ : VonNeumannAlgebra H) :=
    Module.Finite.of_surjective (Algebra.linearMap ℂ (⊥ : VonNeumannAlgebra H))
      fun ⟨_, hx⟩ ↦ by obtain ⟨c, rfl⟩ := mem_bot.mp hx; exact ⟨c, rfl⟩
  exact fun h ↦ not_finiteDimensional_of_isDiffuse h hfin

private lemma not_isDiffuse_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) : ¬ StarProjection.IsDiffuse M := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨⟨0, PiLp.single 2 ⟨0, hn⟩ (1 : ℂ), fun h ↦ (zero_ne_one (α := ℂ))
      (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, hn⟩) h)⟩⟩
  have := nontrivial_of_nontrivial_hilbert M
  have : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have hfin : FiniteDimensional ℂ M :=
    Module.Finite.of_injective M.toStarSubalgebra.toSubmodule.subtype Subtype.val_injective
  exact fun h ↦ not_finiteDimensional_of_isDiffuse h hfin

/-- For every $n \ge 1$, the matrix algebra $\mathcal{B}(\mathbb{C}^n)$ is not diffuse. -/
theorem not_isDiffuse_top_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ StarProjection.IsDiffuse (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) :=
  not_isDiffuse_euclideanSpace hn ⊤

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is not diffuse. -/
theorem not_isDiffuse_diagVonNeumannAlgebra : ¬ StarProjection.IsDiffuse diagVonNeumannAlgebra :=
  not_isDiffuse_euclideanSpace (by decide : 1 ≤ 2) diagVonNeumannAlgebra

end AbelianAndRelCommutant

/-! ### Section 2: MASAs, Unitary Normalizers, and Cartan Subalgebras -/

section MASAsAndCartan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann subalgebra `A` of `M` is a **maximal abelian subalgebra (MASA)** if $A \le M$
and $A' \cap M = A$. -/
def IsMaximalAbelianSubalgebra (M A : VonNeumannAlgebra H) : Prop :=
  A ≤ M ∧ relCommutant M A = A

/-- Definitional equality for `VonNeumannAlgebra.IsMaximalAbelianSubalgebra`. -/
theorem isMaximalAbelianSubalgebra_def (M A : VonNeumannAlgebra H) :
    IsMaximalAbelianSubalgebra M A = (A ≤ M ∧ relCommutant M A = A) := rfl

/-- A subalgebra `A` is a MASA in `M` iff `A ≤ M` and `relCommutant M A = A`. -/
@[grind =] theorem isMaximalAbelianSubalgebra_iff {M A : VonNeumannAlgebra H} :
    IsMaximalAbelianSubalgebra M A ↔ A ≤ M ∧ relCommutant M A = A := Iff.rfl

/-- Every MASA of `M` is contained in `M`. -/
theorem IsMaximalAbelianSubalgebra.le {M A : VonNeumannAlgebra H}
    (h : IsMaximalAbelianSubalgebra M A) : A ≤ M := h.1

/-- Every MASA of `M` is abelian. -/
theorem IsMaximalAbelianSubalgebra.isAbelian {M A : VonNeumannAlgebra H}
    (h : IsMaximalAbelianSubalgebra M A) : A.IsAbelian := by
  rw [isAbelian_iff]; nth_rw 1 [← h.2]; exact relCommutant_le_commutant M A

/-- The **unitary normalizer** $\mathcal{N}_M(Q) = \{u \in \mathcal{U}(M) : u Q u^* = Q\}$ of a
von Neumann subalgebra `Q` inside `M`. -/
def unitaryNormalizer (M Q : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {u | u ∈ M ∧ u ∈ unitary (H →L[ℂ] H) ∧ ∀ x ∈ Q, u * x * star u ∈ Q ∧ star u * x * u ∈ Q}

/-- Definitional equality for `VonNeumannAlgebra.unitaryNormalizer`. -/
theorem unitaryNormalizer_def (M Q : VonNeumannAlgebra H) :
    unitaryNormalizer M Q =
      {u | u ∈ M ∧ u ∈ unitary (H →L[ℂ] H) ∧ ∀ x ∈ Q, u * x * star u ∈ Q ∧ star u * x * u ∈ Q} :=
  rfl

/-- Membership characterization for the unitary normalizer `unitaryNormalizer M Q`. -/
@[grind =] theorem mem_unitaryNormalizer_iff {M Q : VonNeumannAlgebra H} {u : H →L[ℂ] H} :
    u ∈ unitaryNormalizer M Q ↔
      u ∈ M ∧ u ∈ unitary (H →L[ℂ] H) ∧ ∀ x ∈ Q, u * x * star u ∈ Q ∧ star u * x * u ∈ Q :=
  Iff.rfl

/-- The **normalizer von Neumann algebra** $\mathcal{N}_M(Q)''$ generated by the unitary normalizer
of `Q` inside `M`. -/
noncomputable def normalizerVonNeumannAlgebra (M Q : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  adjoin (unitaryNormalizer M Q)

/-- Definitional equality for `VonNeumannAlgebra.normalizerVonNeumannAlgebra`. -/
theorem normalizerVonNeumannAlgebra_def (M Q : VonNeumannAlgebra H) :
    normalizerVonNeumannAlgebra M Q = adjoin (unitaryNormalizer M Q) := rfl

/-- The normalizer von Neumann algebra $\mathcal{N}_M(Q)''$ is contained in `M`. -/
theorem normalizerVonNeumannAlgebra_le (M Q : VonNeumannAlgebra H) :
    normalizerVonNeumannAlgebra M Q ≤ M := adjoin_le_iff.mpr fun _ hu ↦ hu.1

private lemma le_of_unitary_subset {N K : VonNeumannAlgebra H}
    (h : ∀ u : unitary N, (u.1 : H →L[ℂ] H) ∈ K) : N ≤ K := by
  intro x hx
  have hmem : (⟨x, hx⟩ : N) ∈ Submodule.span ℂ (unitary N : Set N) := by
    rw [CStarAlgebra.span_unitary]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun (y : N) _ ↦ (y : H →L[ℂ] H) ∈ K)
    (fun u hu ↦ h ⟨u, hu⟩) (zero_mem K) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
    (fun c _ _ ha ↦ SMulMemClass.smul_mem c ha) hmem

/-- Any subalgebra `Q ≤ M` is contained in its own normalizer von Neumann algebra. -/
theorem le_normalizerVonNeumannAlgebra_self {M Q : VonNeumannAlgebra H} (hQM : Q ≤ M) :
    Q ≤ normalizerVonNeumannAlgebra M Q := by
  refine le_of_unitary_subset fun u ↦ subset_adjoin _ ?_
  rw [mem_unitaryNormalizer_iff]
  refine ⟨hQM u.1.2, Unitary.mem_iff.mpr
      ⟨congrArg Subtype.val (Unitary.coe_star_mul_self u),
       congrArg Subtype.val (Unitary.coe_mul_star_self u)⟩,
    fun x hx ↦ ⟨mul_mem (mul_mem u.1.2 hx) (star_mem u.1.2),
      mul_mem (mul_mem (star_mem u.1.2) hx) u.1.2⟩⟩

/-- Every element of the relative commutant $Q' \cap M$ lies in the normalizer von Neumann algebra
$\mathcal{N}_M(Q)''$ (via the unitary-span decomposition of the $C^*$-algebra $Q' \cap M$). -/
theorem relCommutant_le_normalizerVonNeumannAlgebra (M Q : VonNeumannAlgebra H) :
    relCommutant M Q ≤ normalizerVonNeumannAlgebra M Q := by
  refine le_of_unitary_subset fun u ↦ subset_adjoin _ ?_
  have hu_mem : (u.1 : H →L[ℂ] H) ∈ M := (mem_relCommutant_iff.mp u.1.2).1
  have hu_comm : (u.1 : H →L[ℂ] H) ∈ Q.commutant := (mem_relCommutant_iff.mp u.1.2).2
  have hu_sm : star (u.1 : H →L[ℂ] H) * u.1 = 1 :=
    congrArg Subtype.val (Unitary.coe_star_mul_self u)
  have hu_ms : (u.1 : H →L[ℂ] H) * star (u.1 : H →L[ℂ] H) = 1 :=
    congrArg Subtype.val (Unitary.coe_mul_star_self u)
  rw [mem_unitaryNormalizer_iff]
  refine ⟨hu_mem, Unitary.mem_iff.mpr ⟨hu_sm, hu_ms⟩, fun x hx ↦ ?_⟩
  have hcx : x * u.1 = u.1 * x := mem_commutant_iff.mp hu_comm x hx
  have hcx' : x * star (u.1 : H →L[ℂ] H) = star (u.1 : H →L[ℂ] H) * x :=
    mem_commutant_iff.mp (star_mem hu_comm) x hx
  exact ⟨by rw [← hcx, mul_assoc, hu_ms, mul_one]; exact hx,
    by rw [← hcx', mul_assoc, hu_sm, mul_one]; exact hx⟩

/-- Any von Neumann subalgebra `N ≤ M` commuting with `Q` lies in $\mathcal{N}_M(Q)''$. -/
theorem le_normalizerVonNeumannAlgebra_of_commuting {M Q N : VonNeumannAlgebra H}
    (hNM : N ≤ M) (hNQ : N ≤ Q.commutant) : N ≤ normalizerVonNeumannAlgebra M Q :=
  (le_inf hNM hNQ).trans (relCommutant_le_normalizerVonNeumannAlgebra M Q)

/-- A von Neumann subalgebra `A` of `M` is a **Cartan subalgebra** (in the sense of
Feldman–Moore) if `A` is a MASA in `M`, its unitary normalizer generates `M`
($\mathcal{N}_M(A)'' = M$), and there exists a faithful normal conditional expectation
$E : M \to A$. -/
def IsCartanSubalgebra (M A : VonNeumannAlgebra H) : Prop :=
  IsMaximalAbelianSubalgebra M A ∧ normalizerVonNeumannAlgebra M A = M ∧
    HasFaithfulNormalConditionalExpectation M A

/-- Definitional equality for `VonNeumannAlgebra.IsCartanSubalgebra`. -/
theorem isCartanSubalgebra_def (M A : VonNeumannAlgebra H) :
    IsCartanSubalgebra M A =
      (IsMaximalAbelianSubalgebra M A ∧ normalizerVonNeumannAlgebra M A = M ∧
        HasFaithfulNormalConditionalExpectation M A) := rfl

/-- A subalgebra `A` is Cartan in `M` iff it is a MASA whose normalizer generates `M` and that
admits a faithful normal conditional expectation from `M`. -/
@[grind =] theorem isCartanSubalgebra_iff {M A : VonNeumannAlgebra H} :
    IsCartanSubalgebra M A ↔
      IsMaximalAbelianSubalgebra M A ∧ normalizerVonNeumannAlgebra M A = M ∧
        HasFaithfulNormalConditionalExpectation M A := Iff.rfl

/-- Every Cartan subalgebra of `M` is a maximal abelian subalgebra of `M`. -/
theorem IsCartanSubalgebra.isMaximalAbelianSubalgebra {M A : VonNeumannAlgebra H}
    (h : IsCartanSubalgebra M A) : IsMaximalAbelianSubalgebra M A := h.1

/-- The normalizer von Neumann algebra of a Cartan subalgebra equals `M`. -/
theorem IsCartanSubalgebra.normalizer_eq {M A : VonNeumannAlgebra H}
    (h : IsCartanSubalgebra M A) : normalizerVonNeumannAlgebra M A = M := h.2.1

/-- Every Cartan subalgebra of `M` admits a faithful normal conditional expectation from `M`. -/
theorem IsCartanSubalgebra.hasFaithfulNormalConditionalExpectation {M A : VonNeumannAlgebra H}
    (h : IsCartanSubalgebra M A) : HasFaithfulNormalConditionalExpectation M A := h.2.2

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is a MASA of
$\mathcal{B}(\mathbb{C}^2) = \top$. -/
theorem isMaximalAbelianSubalgebra_diagVonNeumannAlgebra_top :
    IsMaximalAbelianSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      diagVonNeumannAlgebra := by
  rw [isMaximalAbelianSubalgebra_iff, relCommutant_def, commutant_diagVonNeumannAlgebra,
    top_inf_eq]
  exact ⟨le_top, rfl⟩

private lemma diagTwoProj_mem (i : Fin 2) :
    diagTwoStarAlgHom (Pi.single i (1 : ℂ)) ∈ diagVonNeumannAlgebra := ⟨Pi.single i 1, rfl⟩

private lemma diagTwoProj_star (i : Fin 2) :
    star (⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) =
      ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ := Subtype.ext <| by
  change star (diagTwoStarAlgHom (Pi.single i 1)) = diagTwoStarAlgHom (Pi.single i 1)
  rw [← map_star]; congr 1; ext j; by_cases h : j = i <;> simp [h]

private lemma diagTwoProj_sq (i : Fin 2) :
    (⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) *
      ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ =
      ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ := Subtype.ext <| by
  change diagTwoStarAlgHom (Pi.single i 1) * diagTwoStarAlgHom (Pi.single i 1) = _
  rw [← map_mul]; congr 1; ext j; by_cases h : j = i <;> simp [h]

private lemma diagTwoProj_sum :
    (⟨diagTwoStarAlgHom (Pi.single 0 1), mem_top⟩ :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) +
      ⟨diagTwoStarAlgHom (Pi.single 1 1), mem_top⟩ = 1 := Subtype.ext <| by
  change diagTwoStarAlgHom (Pi.single 0 1) + diagTwoStarAlgHom (Pi.single 1 1) = 1
  rw [← map_add, ← map_one diagTwoStarAlgHom]; congr 1; ext j; fin_cases j <;> simp

private lemma diagTwoProj_conj_mem (i : Fin 2)
    (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    ((⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) * T *
      ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩).1 ∈ diagVonNeumannAlgebra := by
  let e : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 i (1 : ℂ)
  refine mem_diagVonNeumannAlgebra_iff.mpr ⟨Pi.single i ((T.1 e) i), fun v j ↦ ?_⟩
  have hPv (w : EuclideanSpace ℂ (Fin 2)) : diagTwoStarAlgHom (Pi.single i 1) w = w i • e := by
    ext k; by_cases h : k = i <;> simp [e, h]
  change (diagTwoStarAlgHom (Pi.single i 1) (T.1 (diagTwoStarAlgHom (Pi.single i 1) v))) j = _
  rw [hPv v, map_smul, map_smul, hPv (T.1 e)]
  by_cases h : j = i <;> simp [e, h, mul_comm]

private lemma diagTwoProj_conj_nonneg (i : Fin 2)
    {T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))} (hT : 0 ≤ T) :
    0 ≤ (⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) * T *
      ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩ := by
  let P : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have hP_star : star P = P := diagTwoProj_star i
  change 0 ≤ P * T * P
  rw [hs, show P * (star s * s) * P = star (s * P) * (s * P) by
    simp [star_mul, hP_star, mul_assoc]]
  exact star_mul_self_nonneg (s * P)

private lemma hasFaithfulNormalConditionalExpectation_diagVonNeumannAlgebra_top :
    HasFaithfulNormalConditionalExpectation
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) diagVonNeumannAlgebra := by
  let P (i : Fin 2) : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨diagTwoStarAlgHom (Pi.single i 1), mem_top⟩
  let pin : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₗ[ℂ] diagVonNeumannAlgebra :=
    { toFun := fun T ↦ ⟨(P 0 * T * P 0 + P 1 * T * P 1).1,
        add_mem (diagTwoProj_conj_mem 0 T) (diagTwoProj_conj_mem 1 T)⟩
      map_add' := fun T S ↦ Subtype.ext <| by
        change (P 0 * (T + S) * P 0 + P 1 * (T + S) * P 1).1 =
          (P 0 * T * P 0 + P 1 * T * P 1 + (P 0 * S * P 0 + P 1 * S * P 1)).1
        congr 1; noncomm_ring
      map_smul' := fun c T ↦ Subtype.ext <| by
        change (P 0 * (c • T) * P 0 + P 1 * (c • T) * P 1).1 =
          (c • (P 0 * T * P 0 + P 1 * T * P 1)).1
        congr 1; simp [smul_add] }
  have hP_comm (i : Fin 2) (b : diagVonNeumannAlgebra) :
      P i * inclusion le_top b = inclusion le_top b * P i :=
    Subtype.ext (isAbelian_diagVonNeumannAlgebra.comm (diagTwoProj_mem i) b.2)
  have hml (b : diagVonNeumannAlgebra)
      (a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
      P 0 * (inclusion le_top b * a) * P 0 + P 1 * (inclusion le_top b * a) * P 1 =
        inclusion le_top b * (P 0 * a * P 0 + P 1 * a * P 1) := by
    rw [mul_add, ← mul_assoc (P 0), hP_comm 0 b, ← mul_assoc (P 1), hP_comm 1 b]
    simp only [mul_assoc]
  have hmr (a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))
      (b : diagVonNeumannAlgebra) :
      P 0 * (a * inclusion le_top b) * P 0 + P 1 * (a * inclusion le_top b) * P 1 =
        (P 0 * a * P 0 + P 1 * a * P 1) * inclusion le_top b := by
    rw [add_mul, mul_assoc (P 0 * a), hP_comm 0 b, mul_assoc (P 1 * a), hP_comm 1 b]
    simp only [mul_assoc]
  have hpin_nonneg (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) (hT : 0 ≤ T) :
      0 ≤ pin T := by
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
    have hsum' : (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))).1 ≤
        (P 0 * T * P 0 + P 1 * T * P 1).1 :=
      Subtype.coe_le_coe.mpr
        (add_nonneg (diagTwoProj_conj_nonneg 0 hT) (diagTwoProj_conj_nonneg 1 hT))
    rw [ZeroMemClass.coe_zero] at hsum'
    exact hsum'
  let E : CStarConditionalExpectation (inclusion (le_top : diagVonNeumannAlgebra ≤ ⊤)) :=
    { toPositiveLinearMap := PositiveLinearMap.mk₀ pin hpin_nonneg
      map_one' := Subtype.ext <| by
        change (P 0 * 1 * P 0 + P 1 * 1 * P 1).1 =
          (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))).1
        rw [mul_one, mul_one, diagTwoProj_sq 0, diagTwoProj_sq 1, diagTwoProj_sum]
      map_mul_left' := fun b a ↦ Subtype.ext <|
        congrArg (fun T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ↦ T.1) (hml b a)
      map_mul_right' := fun a b ↦ Subtype.ext <|
        congrArg (fun T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ↦ T.1) (hmr a b) }
  have hE_faith : IsFaithfulConditionalExpectation E := fun x hx ↦ by
    have hsum0 : P 0 * (star x * x) * P 0 + P 1 * (star x * x) * P 1 = 0 :=
      Subtype.ext (congrArg (fun T : diagVonNeumannAlgebra ↦ T.1) hx)
    have h0 := diagTwoProj_conj_nonneg 0 (star_mul_self_nonneg x)
    have h1 := diagTwoProj_conj_nonneg 1 (star_mul_self_nonneg x)
    have hkill (i : Fin 2) (hi : P i * (star x * x) * P i = 0) : x * P i = 0 := by
      have hst : star (x * P i).1 * (x * P i).1 = 0 := by
        have hPi : star (P i) = P i := diagTwoProj_star i
        have : star (x * P i) * (x * P i) = 0 := by
          simpa [star_mul, hPi, mul_assoc] using hi
        exact congrArg Subtype.val this
      exact Subtype.ext <| ContinuousLinearMap.ext fun v ↦ by
        rw [ZeroMemClass.coe_zero, zero_apply, ← inner_self_eq_zero (𝕜 := ℂ),
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        change ⟪v, (star (x * P i).1 * (x * P i).1) v⟫_ℂ = 0
        rw [hst, zero_apply, inner_zero_right]
    have hx0 := hkill 0 (le_antisymm ((le_add_of_nonneg_right h1).trans_eq hsum0) h0)
    have hx1 := hkill 1 (le_antisymm ((le_add_of_nonneg_left h0).trans_eq hsum0) h1)
    rw [← mul_one x, ← diagTwoProj_sum, mul_add, hx0, hx1, add_zero]
  have : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have : FiniteDimensional ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    Module.Finite.of_injective
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  exact ⟨le_top, E, hE_faith, isNormalConditionalExpectation_of_finiteDimensional E⟩

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is a Cartan subalgebra of
$\mathcal{B}(\mathbb{C}^2) = \top$. -/
theorem isCartanSubalgebra_diagVonNeumannAlgebra_top :
    IsCartanSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      diagVonNeumannAlgebra := by
  refine ⟨isMaximalAbelianSubalgebra_diagVonNeumannAlgebra_top, ?_,
    hasFaithfulNormalConditionalExpectation_diagVonNeumannAlgebra_top⟩
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (σ i)),
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toContinuousLinearMap
  have hS_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : S v i = v (σ i) := rfl
  have hS_sq : S * S = 1 := by ext v i; simp [mul_apply_eq_comp, hS_apply, σ]
  have hS_star : star S = S := by
    ext1 v; apply ext_inner_left ℂ; intro w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hS_apply, σ, add_comm]
  have hS_mem : S ∈ unitaryNormalizer (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      diagVonNeumannAlgebra := by
    refine ⟨mem_top, Unitary.mem_iff.mpr ⟨by rw [hS_star, hS_sq], by rw [hS_star, hS_sq]⟩,
      fun x hx ↦ ?_⟩
    obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp hx
    have hconj : S * x * S ∈ diagVonNeumannAlgebra :=
      mem_diagVonNeumannAlgebra_iff.mpr ⟨fun i ↦ d (σ i), fun v i ↦ by
        simp [mul_apply_eq_comp, hS_apply, hd, σ]⟩
    rw [hS_star]; exact ⟨hconj, hconj⟩
  have hcomm_le : (normalizerVonNeumannAlgebra
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      diagVonNeumannAlgebra).commutant ≤ ⊥ := fun T hT ↦ by
    have hT_diag : T ∈ diagVonNeumannAlgebra := by
      rw [← commutant_diagVonNeumannAlgebra]
      exact commutant_le_commutant (le_normalizerVonNeumannAlgebra_self le_top) hT
    obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp hT_diag
    have hTS := DFunLike.congr_fun
      (mem_commutant_iff.mp hT S (subset_adjoin _ hS_mem)) (PiLp.single 2 0 (1 : ℂ))
    have hd_eq : d 0 = d 1 := by
      simpa [mul_apply_eq_comp, hS_apply, hd, σ] using
        congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hTS
    rw [mem_bot]; refine ⟨d 0, ?_⟩; ext v i
    have hdi : d i = d 0 := by fin_cases i <;> [rfl; exact hd_eq.symm]
    simp [Algebra.algebraMap_eq_smul_one, hd, hdi]
  have htop_le := commutant_le_commutant hcomm_le
  rw [commutant_bot, commutant_commutant] at htop_le; exact eq_top_iff.mpr htop_le

/-- On `EuclideanSpace ℂ (Fin 2)`, the scalar subalgebra $\bot$ is not a MASA of
$\mathcal{B}(\mathbb{C}^2) = \top$. -/
theorem not_isMaximalAbelianSubalgebra_bot_top_fin_two :
    ¬ IsMaximalAbelianSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ⊥ := by
  intro h
  have htop : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
    simpa [relCommutant_def, commutant_bot] using h.2
  exact not_isAbelian_top_fin_two (htop ▸ isAbelian_bot)

/-- On `EuclideanSpace ℂ (Fin 2)`, the scalar subalgebra $\bot$ is not a Cartan subalgebra of
$\mathcal{B}(\mathbb{C}^2) = \top$. -/
theorem not_isCartanSubalgebra_bot_top_fin_two :
    ¬ IsCartanSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ⊥ :=
  fun h ↦ not_isMaximalAbelianSubalgebra_bot_top_fin_two h.1

/-- On any nontrivial complex Hilbert space `H`, no diffuse von Neumann subalgebra `A` is a
Cartan subalgebra of $\mathcal{B}(H) = \top$ (even when `A` is a regular MASA, such as
$L^\infty(\mathbb{R}) \subset \mathcal{B}(L^2(\mathbb{R}))$). -/
theorem not_isCartanSubalgebra_top_of_isDiffuse [Nontrivial H] {A : VonNeumannAlgebra H}
    (hAdiff : StarProjection.IsDiffuse A) :
    ¬ IsCartanSubalgebra (⊤ : VonNeumannAlgebra H) A := by
  intro hC
  obtain ⟨_, E, hfaith, _⟩ := hC.hasFaithfulNormalConditionalExpectation
  exact not_isFaithfulConditionalExpectation_top_of_isDiffuse hAdiff E hfaith

end MASAsAndCartan

/-! ### Section 3: Strong Solidity, Primeness, and Spatial Covariance -/

section StrongSolidityAndPrimeness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M : VonNeumannAlgebra H` is **strongly solid** (in the sense of
Ozawa–Popa) if for every diffuse injective von Neumann subalgebra $Q \le M$, the normalizer von
Neumann algebra $\mathcal{N}_M(Q)''$ is injective. -/
def IsStronglySolid (M : VonNeumannAlgebra H) : Prop :=
  ∀ Q : VonNeumannAlgebra H,
    Q ≤ M → StarProjection.IsDiffuse Q → Q.IsInjective →
      (normalizerVonNeumannAlgebra M Q).IsInjective

/-- Definitional equality for `VonNeumannAlgebra.IsStronglySolid`. -/
theorem isStronglySolid_def (M : VonNeumannAlgebra H) :
    M.IsStronglySolid = (∀ Q : VonNeumannAlgebra H, Q ≤ M → StarProjection.IsDiffuse Q →
      Q.IsInjective → (normalizerVonNeumannAlgebra M Q).IsInjective) := rfl

/-- Characterization of strong solidity via injectivity of normalizers of diffuse injective
subalgebras. -/
@[grind =] theorem isStronglySolid_iff {M : VonNeumannAlgebra H} :
    M.IsStronglySolid ↔ ∀ Q : VonNeumannAlgebra H, Q ≤ M → StarProjection.IsDiffuse Q →
      Q.IsInjective → (normalizerVonNeumannAlgebra M Q).IsInjective := Iff.rfl

/-- Every finite-dimensional concrete von Neumann algebra is strongly solid. -/
theorem isStronglySolid_of_finiteDimensional {M : VonNeumannAlgebra H} [FiniteDimensional ℂ M] :
    M.IsStronglySolid := by
  intro Q hQM hQdiff _
  by_cases hH : Nontrivial H
  · have := nontrivial_of_nontrivial_hilbert Q
    have hfinQ : FiniteDimensional ℂ Q := Module.Finite.of_injective
      (inclusion hQM).toLinearMap (StarSubalgebra.inclusion_injective hQM)
    exact (not_finiteDimensional_of_isDiffuse hQdiff hfinQ).elim
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have : Subsingleton (H →L[ℂ] H) := inferInstance
    have hbot : normalizerVonNeumannAlgebra M Q = ⊥ := by ext T; simp [Subsingleton.elim T 0]
    rw [hbot]; exact isInjective_bot

/-- A **commuting Type $\mathrm{II}_1$ decomposition** of `M` consists of commuting Type
$\mathrm{II}_1$ factor subalgebras $N_1, N_2 \le M$ generating $M = N_1 \vee N_2$. -/
def IsCommutingTypeII1Decomposition (M N₁ N₂ : VonNeumannAlgebra H) : Prop :=
  N₁ ≤ M ∧ N₂ ≤ M ∧ N₁ ≤ N₂.commutant ∧ N₁ ⊔ N₂ = M ∧
    (∃ D₁, StarProjection.IsTypeII1Factor N₁ D₁) ∧ (∃ D₂, StarProjection.IsTypeII1Factor N₂ D₂)

/-- Definitional equality for `VonNeumannAlgebra.IsCommutingTypeII1Decomposition`. -/
theorem isCommutingTypeII1Decomposition_def (M N₁ N₂ : VonNeumannAlgebra H) :
    IsCommutingTypeII1Decomposition M N₁ N₂ =
      (N₁ ≤ M ∧ N₂ ≤ M ∧ N₁ ≤ N₂.commutant ∧ N₁ ⊔ N₂ = M ∧
        (∃ D₁, StarProjection.IsTypeII1Factor N₁ D₁) ∧
        (∃ D₂, StarProjection.IsTypeII1Factor N₂ D₂)) := rfl

/-- Characterization of commuting Type $\mathrm{II}_1$ decompositions. -/
@[grind =] theorem isCommutingTypeII1Decomposition_iff {M N₁ N₂ : VonNeumannAlgebra H} :
    IsCommutingTypeII1Decomposition M N₁ N₂ ↔
      N₁ ≤ M ∧ N₂ ≤ M ∧ N₁ ≤ N₂.commutant ∧ N₁ ⊔ N₂ = M ∧
        (∃ D₁, StarProjection.IsTypeII1Factor N₁ D₁) ∧
        (∃ D₂, StarProjection.IsTypeII1Factor N₂ D₂) := Iff.rfl

/-- Symmetry of commuting Type $\mathrm{II}_1$ decompositions in `(N₁, N₂)`. -/
theorem IsCommutingTypeII1Decomposition.symm {M N₁ N₂ : VonNeumannAlgebra H}
    (h : IsCommutingTypeII1Decomposition M N₁ N₂) : IsCommutingTypeII1Decomposition M N₂ N₁ :=
  ⟨h.2.1, h.1, le_commutant_comm.mp h.2.2.1, (sup_comm (a := N₂) (b := N₁)).trans h.2.2.2.1,
    h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- A Type $\mathrm{II}_1$ factor `M` is **prime** if it admits no commuting Type $\mathrm{II}_1$
decomposition $M = N_1 \vee N_2$. -/
def IsPrimeFactor (M : VonNeumannAlgebra H) : Prop :=
  (∃ D, StarProjection.IsTypeII1Factor M D) ∧ ¬ ∃ N₁ N₂, IsCommutingTypeII1Decomposition M N₁ N₂

/-- Definitional equality for `VonNeumannAlgebra.IsPrimeFactor`. -/
theorem isPrimeFactor_def (M : VonNeumannAlgebra H) :
    M.IsPrimeFactor = ((∃ D, StarProjection.IsTypeII1Factor M D) ∧
      ¬ ∃ N₁ N₂, IsCommutingTypeII1Decomposition M N₁ N₂) := rfl

/-- Characterization of prime Type $\mathrm{II}_1$ factors. -/
@[grind =] theorem isPrimeFactor_iff {M : VonNeumannAlgebra H} :
    M.IsPrimeFactor ↔ (∃ D, StarProjection.IsTypeII1Factor M D) ∧
      ¬ ∃ N₁ N₂, IsCommutingTypeII1Decomposition M N₁ N₂ := Iff.rfl

/-- **Strongly solid obstruction to Cartan subalgebras (under standard Lean axioms).** A
non-injective strongly solid
concrete von Neumann algebra admits no diffuse injective Cartan subalgebra. -/
theorem not_isCartanSubalgebra_of_isStronglySolid {M A : VonNeumannAlgebra H}
    (hss : M.IsStronglySolid) (hni : ¬ M.IsInjective) (hAdiff : StarProjection.IsDiffuse A)
    (hAinj : A.IsInjective) : ¬ IsCartanSubalgebra M A := fun hC ↦
  hni (hC.normalizer_eq ▸ hss A hC.1.le hAdiff hAinj)

/-- **Strongly solid obstruction to commuting decompositions (under standard Lean axioms).** A
non-injective strongly
solid concrete von Neumann algebra admits no commuting Type $\mathrm{II}_1$ decomposition with an
injective factor. -/
theorem not_isCommutingTypeII1Decomposition_of_isStronglySolid {M N₁ N₂ : VonNeumannAlgebra H}
    (hss : M.IsStronglySolid) (hni : ¬ M.IsInjective) (hN₁inj : N₁.IsInjective) :
    ¬ IsCommutingTypeII1Decomposition M N₁ N₂ := by
  rintro ⟨h1M, h2M, hcomm, hsup, ⟨D₁, hD₁⟩, _⟩
  have hnorm_eq : normalizerVonNeumannAlgebra M N₁ = M := by
    apply le_antisymm (normalizerVonNeumannAlgebra_le M N₁); nth_rw 1 [← hsup]
    exact sup_le (le_normalizerVonNeumannAlgebra_self h1M)
      (le_normalizerVonNeumannAlgebra_of_commuting h2M (le_commutant_comm.mp hcomm))
  exact hni (hnorm_eq ▸ hss N₁ h1M hD₁.2.1 hN₁inj)

end StrongSolidityAndPrimeness

section SpatialTransfer

private lemma isMinimalProjection_of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) {p : A}
    (hp : StarProjection.IsMinimalProjection p) :
    StarProjection.IsMinimalProjection (e p) := by
  rw [StarProjection.isMinimalProjection_iff] at hp ⊢
  refine ⟨fun h0 ↦ hp.1 (e.injective (h0.trans (map_zero e).symm)), hp.2.1.map e, fun q hq hqp ↦ ?_⟩
  have hqp' : StarProjection.ProjLe (e.symm q) p := by
    have h := hqp.map e.symm; rwa [e.symm_apply_apply] at h
  rcases hp.2.2 (e.symm q) (hq.map e.symm) hqp' with h0 | heq
  · left; exact e.symm.injective (h0.trans (map_zero e.symm).symm)
  · right; exact e.symm.injective (heq.trans (e.symm_apply_apply p).symm)

private lemma isDiffuse_of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) (hA : StarProjection.IsDiffuse A) :
    StarProjection.IsDiffuse B :=
  fun q hq ↦ hA (e.symm q) (isMinimalProjection_of_starAlgEquiv e.symm hq)

private lemma isTypeII1Factor_of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) {D : A → ℝ≥0∞}
    (hA : StarProjection.IsTypeII1Factor A D) :
    StarProjection.IsTypeII1Factor B (fun y ↦ D (e.symm y)) := by
  obtain ⟨hcent, hdiff, hdim, hrange⟩ := hA
  refine ⟨⟨fun h10 ↦ hcent.one_ne_zero (e.injective (by simpa using h10)), fun z hz ↦ ?_⟩,
    isDiffuse_of_starAlgEquiv e hdiff,
    ⟨by simp [hdim.apply_zero],
      fun p hp hp0 ↦ hdim.pos_of_ne_zero (hp.map e.symm)
        (fun h0 ↦ hp0 (e.symm.injective (h0.trans (map_zero e.symm).symm))),
      fun p q hp hq hpq ↦ by
        dsimp only; rw [map_add]
        exact hdim.map_add_of_mul_eq_zero (hp.map e.symm) (hq.map e.symm)
          (by rw [← map_mul, hpq, map_zero]),
      fun p q hp hq heq ↦ hdim.congr_of_murrayVonNeumannEquiv (hp.map e.symm) (hq.map e.symm)
        (heq.map e.symm),
      fun p hp ↦ by
        have hmem : D (e.symm p) ∈ StarProjection.dimensionRange A D :=
          StarProjection.mem_dimensionRange_iff.mpr ⟨e.symm p, hp.isStarProjection.map e.symm, rfl⟩
        rw [hrange, StarProjection.mem_typeII1Range_iff] at hmem
        exact lt_of_le_of_lt hmem ENNReal.one_lt_top⟩, by
    rw [← hrange]; ext x; simp only [StarProjection.mem_dimensionRange_iff]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨e.symm p, hp.map e.symm, hpx⟩,
      fun ⟨q, hq, hqx⟩ ↦ ⟨e q, hq.map e, by simpa using hqx⟩⟩⟩
  have hz' : StarProjection.IsCentralStarProjection (e.symm z) :=
    ⟨hz.isStarProjection.map e.symm, fun x ↦ e.injective <| by
      rw [map_mul, map_mul]; change e x * e (e.symm z) = e (e.symm z) * e x
      rw [e.apply_symm_apply, hz.mul_comm (e x)]⟩
  exact (hcent.eq_zero_or_eq_one hz').imp
    (fun h0 ↦ e.symm.injective (h0.trans (map_zero e.symm).symm))
    (fun h1 ↦ e.symm.injective (h1.trans (map_one e.symm).symm))

private lemma mem_unitary_of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) {w : A} (hw : w ∈ unitary A) :
    e w ∈ unitary B := by
  rw [Unitary.mem_iff] at hw ⊢
  exact ⟨by rw [← map_star, ← map_mul, hw.1, map_one],
    by rw [← map_star, ← map_mul, hw.2, map_one]⟩

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Spatial unitary conjugation commutes with taking commutants: $(U M U^*)' = U M' U^*$. -/
theorem commutant_mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    (M.mapLinearIsometryEquiv U).commutant = M.commutant.mapLinearIsometryEquiv U := by
  ext T; rw [mem_commutant_iff, mem_mapLinearIsometryEquiv_iff, mem_commutant_iff]
  constructor
  · intro hT S hS
    apply U.conjStarAlgEquiv.injective; rw [map_mul, map_mul]
    change U.conjStarAlgEquiv S * U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm T) =
      U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm T) * U.conjStarAlgEquiv S
    rw [U.conjStarAlgEquiv.apply_symm_apply]
    exact hT (U.conjStarAlgEquiv S)
      (by rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]; exact hS)
  · intro hT S hS
    simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using congrArg U.conjStarAlgEquiv
      (hT (U.conjStarAlgEquiv.symm S) (mem_mapLinearIsometryEquiv_iff.mp hS))

/-- Spatial unitary conjugation preserves and reflects inclusion of von Neumann algebras. -/
@[simp, grind =] theorem mapLinearIsometryEquiv_le_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {M N : VonNeumannAlgebra H₁} :
    M.mapLinearIsometryEquiv U ≤ N.mapLinearIsometryEquiv U ↔ M ≤ N := by
  refine ⟨fun h T hT ↦ ?_,
    fun h T hT ↦ mem_mapLinearIsometryEquiv_iff.mpr (h (mem_mapLinearIsometryEquiv_iff.mp hT))⟩
  have hN := mem_mapLinearIsometryEquiv_iff.mp (h (by
    rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]; exact hT))
  rwa [U.conjStarAlgEquiv.symm_apply_apply] at hN

/-- Spatial unitary conjugation commutes with binary meets. -/
theorem mapLinearIsometryEquiv_inf (U : H₁ ≃ₗᵢ[ℂ] H₂) (M N : VonNeumannAlgebra H₁) :
    (M ⊓ N).mapLinearIsometryEquiv U =
      M.mapLinearIsometryEquiv U ⊓ N.mapLinearIsometryEquiv U := by
  ext T; simp only [mem_mapLinearIsometryEquiv_iff, mem_inf]

/-- Spatial unitary conjugation commutes with binary joins. -/
theorem mapLinearIsometryEquiv_sup (U : H₁ ≃ₗᵢ[ℂ] H₂) (M N : VonNeumannAlgebra H₁) :
    (M ⊔ N).mapLinearIsometryEquiv U =
      M.mapLinearIsometryEquiv U ⊔ N.mapLinearIsometryEquiv U := by
  rw [sup_eq_adjoin, sup_eq_adjoin, mapLinearIsometryEquiv_adjoin, Set.image_union,
    coe_mapLinearIsometryEquiv, coe_mapLinearIsometryEquiv]

/-- Unital $*$-algebra isomorphism `M ≃⋆ₐ[ℂ] M.mapLinearIsometryEquiv U` induced by `U`. -/
noncomputable def mapLinearIsometryEquivStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) : M ≃⋆ₐ[ℂ] M.mapLinearIsometryEquiv U where
  toFun x := ⟨U.conjStarAlgEquiv x.1, by
    rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨U.conjStarAlgEquiv.symm y.1, mem_mapLinearIsometryEquiv_iff.mp y.2⟩
  left_inv x := Subtype.ext (U.conjStarAlgEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (U.conjStarAlgEquiv.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul U.conjStarAlgEquiv x.1 y.1)
  map_add' x y := Subtype.ext (map_add U.conjStarAlgEquiv x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul U.conjStarAlgEquiv c x.1)
  map_star' x := Subtype.ext (map_star U.conjStarAlgEquiv x.1)

/-- Underlying operator of `mapLinearIsometryEquivStarAlgEquiv U M x`. -/
@[simp, grind =] theorem coe_mapLinearIsometryEquivStarAlgEquiv_apply (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (x : M) :
    ((mapLinearIsometryEquivStarAlgEquiv U M x : M.mapLinearIsometryEquiv U) : H₂ →L[ℂ] H₂) =
      U.conjStarAlgEquiv x.1 := rfl

/-- Underlying operator of `(mapLinearIsometryEquivStarAlgEquiv U M).symm y`. -/
@[simp, grind =] theorem coe_mapLinearIsometryEquivStarAlgEquiv_symm_apply (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (y : M.mapLinearIsometryEquiv U) :
    (((mapLinearIsometryEquivStarAlgEquiv U M).symm y : M) : H₁ →L[ℂ] H₁) =
      U.conjStarAlgEquiv.symm y.1 := rfl

/-- Commutativity is invariant under spatial unitary equivalence. -/
theorem isAbelian_mapLinearIsometryEquiv_iff {M : VonNeumannAlgebra H₁} (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (M.mapLinearIsometryEquiv U).IsAbelian ↔ M.IsAbelian := by
  rw [isAbelian_iff, commutant_mapLinearIsometryEquiv, mapLinearIsometryEquiv_le_iff, isAbelian_iff]

/-- Spatial unitary conjugation commutes with taking relative commutants. -/
theorem relCommutant_mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) (M Q : VonNeumannAlgebra H₁) :
    relCommutant (M.mapLinearIsometryEquiv U) (Q.mapLinearIsometryEquiv U) =
      (relCommutant M Q).mapLinearIsometryEquiv U := by
  rw [relCommutant_def, commutant_mapLinearIsometryEquiv, ← mapLinearIsometryEquiv_inf,
    relCommutant_def]

/-- Spatial unitary conjugation preserves maximal abelian subalgebras. -/
theorem IsMaximalAbelianSubalgebra.mapLinearIsometryEquiv {M A : VonNeumannAlgebra H₁}
    (h : IsMaximalAbelianSubalgebra M A) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsMaximalAbelianSubalgebra (M.mapLinearIsometryEquiv U) (A.mapLinearIsometryEquiv U) :=
  ⟨(mapLinearIsometryEquiv_le_iff U).mpr h.1, by rw [relCommutant_mapLinearIsometryEquiv, h.2]⟩

/-- Spatial unitary conjugation commutes with forming the normalizer von Neumann algebra. -/
theorem normalizerVonNeumannAlgebra_mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M Q : VonNeumannAlgebra H₁) :
    normalizerVonNeumannAlgebra (M.mapLinearIsometryEquiv U) (Q.mapLinearIsometryEquiv U) =
      (normalizerVonNeumannAlgebra M Q).mapLinearIsometryEquiv U := by
  rw [normalizerVonNeumannAlgebra_def, normalizerVonNeumannAlgebra_def,
    mapLinearIsometryEquiv_adjoin]
  congr 1; ext v
  simp only [mem_unitaryNormalizer_iff, Set.mem_image, mem_mapLinearIsometryEquiv_iff]
  constructor
  · rintro ⟨hvM, hvU, hvQ⟩
    refine ⟨U.conjStarAlgEquiv.symm v,
      ⟨hvM, mem_unitary_of_starAlgEquiv U.conjStarAlgEquiv.symm hvU, fun x hx ↦ ?_⟩,
      U.conjStarAlgEquiv.apply_symm_apply v⟩
    obtain ⟨h1, h2⟩ := hvQ (U.conjStarAlgEquiv x) (by rwa [U.conjStarAlgEquiv.symm_apply_apply])
    rw [map_mul, map_mul, map_star, U.conjStarAlgEquiv.symm_apply_apply] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨u, ⟨huM, huU, huQ⟩, rfl⟩
    refine ⟨by rwa [U.conjStarAlgEquiv.symm_apply_apply],
      mem_unitary_of_starAlgEquiv U.conjStarAlgEquiv huU, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := huQ (U.conjStarAlgEquiv.symm y) hy
    exact ⟨by simpa only [map_mul, map_star, StarAlgEquiv.symm_apply_apply] using h1,
      by simpa only [map_mul, map_star, StarAlgEquiv.symm_apply_apply] using h2⟩

private lemma starAlgEquiv_le_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {x y : A} : e x ≤ e y ↔ x ≤ y := by
  have h0 (a : A) : 0 ≤ e a ↔ 0 ≤ a := by
    simp only [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, e.injective ?_⟩,
      fun ⟨c, hc⟩ ↦ ⟨e c, by rw [hc, map_mul, map_star]⟩⟩
    calc e a = star b * b := hb
      _ = star (e (e.symm b)) * e (e.symm b) := by rw [e.apply_symm_apply]
      _ = e (star (e.symm b) * e.symm b) := by rw [map_mul, map_star]
  rw [← sub_nonneg, ← map_sub, h0, sub_nonneg]

/-- Spatial unitary conjugation preserves the existence of a faithful normal conditional
expectation. -/
theorem HasFaithfulNormalConditionalExpectation.mapLinearIsometryEquiv
    {M A : VonNeumannAlgebra H₁} (h : HasFaithfulNormalConditionalExpectation M A)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    HasFaithfulNormalConditionalExpectation (M.mapLinearIsometryEquiv U)
      (A.mapLinearIsometryEquiv U) := by
  obtain ⟨hAM, E, hfaith, hnorm⟩ := h
  have hAM' : A.mapLinearIsometryEquiv U ≤ M.mapLinearIsometryEquiv U :=
    (mapLinearIsometryEquiv_le_iff U).mpr hAM
  let eM := mapLinearIsometryEquivStarAlgEquiv U M
  let eA := mapLinearIsometryEquivStarAlgEquiv U A
  have hleM : ∀ x y : M, eM x ≤ eM y ↔ x ≤ y := fun _ _ ↦ starAlgEquiv_le_iff eM
  have hleA : ∀ x y : A, eA x ≤ eA y ↔ x ≤ y := fun _ _ ↦ starAlgEquiv_le_iff eA
  have hleM' (x y : M.mapLinearIsometryEquiv U) : eM.symm x ≤ eM.symm y ↔ x ≤ y := by
    rw [← hleM, eM.apply_symm_apply, eM.apply_symm_apply]
  have hM0 : eM.symm 0 = 0 := Subtype.ext (map_zero U.conjStarAlgEquiv.symm)
  have hmulA (u v : A) : eA (u * v) = eA u * eA v :=
    Subtype.ext (map_mul U.conjStarAlgEquiv u.1 v.1)
  let fLin : (M.mapLinearIsometryEquiv U) →ₗ[ℂ] (A.mapLinearIsometryEquiv U) :=
    { toFun := fun x ↦ eA (E (eM.symm x))
      map_add' := fun x y ↦ by
        have hadd : eM.symm (x + y) = eM.symm x + eM.symm y :=
          Subtype.ext (map_add U.conjStarAlgEquiv.symm x.1 y.1)
        rw [hadd, map_add]; exact Subtype.ext (map_add U.conjStarAlgEquiv _ _)
      map_smul' := fun c x ↦ by
        have hsmul : eM.symm (c • x) = c • eM.symm x :=
          Subtype.ext (map_smul U.conjStarAlgEquiv.symm c x.1)
        rw [hsmul, map_smul]; exact Subtype.ext (map_smul U.conjStarAlgEquiv c _) }
  let E' : CStarConditionalExpectation (inclusion hAM') :=
    { toPositiveLinearMap := PositiveLinearMap.mk₀ fLin fun x hx ↦ by
        have hx0 : 0 ≤ eM.symm x := hM0 ▸ (hleM' 0 x).mpr hx
        have h0 : eA 0 = 0 := Subtype.ext (map_zero U.conjStarAlgEquiv)
        exact h0 ▸ (hleA 0 (E (eM.symm x))).mpr (map_nonneg E hx0)
      map_one' := by
        have h1 : eM.symm 1 = 1 := Subtype.ext (map_one U.conjStarAlgEquiv.symm)
        change eA (E (eM.symm 1)) = 1
        rw [h1, map_one]; exact Subtype.ext (map_one U.conjStarAlgEquiv)
      map_mul_left' := fun b a ↦ by
        change eA (E (eM.symm (inclusion hAM' b * a))) = b * eA (E (eM.symm a))
        have hmul : eM.symm (inclusion hAM' b * a) = inclusion hAM (eA.symm b) * eM.symm a :=
          Subtype.ext (map_mul U.conjStarAlgEquiv.symm b.1 a.1)
        rw [hmul, E.map_mul_left, hmulA, eA.apply_symm_apply]
      map_mul_right' := fun a b ↦ by
        change eA (E (eM.symm (a * inclusion hAM' b))) = eA (E (eM.symm a)) * b
        have hmul : eM.symm (a * inclusion hAM' b) = eM.symm a * inclusion hAM (eA.symm b) :=
          Subtype.ext (map_mul U.conjStarAlgEquiv.symm a.1 b.1)
        rw [hmul, E.map_mul_right, hmulA, eA.apply_symm_apply] }
  have hE'_apply (t : M.mapLinearIsometryEquiv U) : E' t = eA (E (eM.symm t)) := rfl
  refine ⟨hAM', E', fun x hx ↦ ?_, fun S x hne hpos hdir hlub ↦ ?_⟩
  · have hst : eM.symm (star x * x) = star (eM.symm x) * eM.symm x := Subtype.ext <| by
      change U.conjStarAlgEquiv.symm (star x.1 * x.1) =
        star (U.conjStarAlgEquiv.symm x.1) * U.conjStarAlgEquiv.symm x.1
      rw [map_mul, map_star]
    have h0 : E (star (eM.symm x) * eM.symm x) = 0 := eA.injective <| by
      rw [hE'_apply, hst] at hx; exact hx.trans (Subtype.ext (map_zero U.conjStarAlgEquiv)).symm
    exact eM.symm.injective ((hfaith (eM.symm x) h0).trans hM0.symm)
  · have hS_pos : ∀ s ∈ eM.symm '' S, 0 ≤ s := by
      rintro _ ⟨t, htS, rfl⟩; exact hM0 ▸ (hleM' 0 t).mpr (hpos t htS)
    have hS_dir : DirectedOn (· ≤ ·) (eM.symm '' S) := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
      obtain ⟨c, hcS, hac, hbc⟩ := hdir a haS b hbS
      exact ⟨eM.symm c, ⟨c, hcS, rfl⟩, (hleM' a c).mpr hac, (hleM' b c).mpr hbc⟩
    have hS_lub : IsLUB (eM.symm '' S) (eM.symm x) :=
      ⟨by rintro _ ⟨t, htS, rfl⟩; exact (hleM' t x).mpr (hlub.1 htS), fun b hb ↦ by
        have hb' : eM b ∈ upperBounds S := fun t htS ↦
          (hleM' t (eM b)).mp (by rw [eM.symm_apply_apply]; exact hb ⟨t, htS, rfl⟩)
        exact (hleM (eM.symm x) b).mp (by rw [eM.apply_symm_apply]; exact hlub.2 hb')⟩
    have hElub := hnorm (eM.symm '' S) (eM.symm x) (hne.image _) hS_pos hS_dir hS_lub
    refine ⟨by
      rintro _ ⟨t, htS, rfl⟩
      exact (hleA _ _).mpr (hElub.1 ⟨eM.symm t, ⟨t, htS, rfl⟩, rfl⟩), fun b hb ↦ ?_⟩
    have hb' : eA.symm b ∈ upperBounds (E '' (eM.symm '' S)) := by
      rintro _ ⟨_, ⟨t, htS, rfl⟩, rfl⟩
      exact (hleA _ _).mp (by rw [eA.apply_symm_apply]; exact hb ⟨t, htS, rfl⟩)
    exact (eA.apply_symm_apply b) ▸ (hleA _ _).mpr (hElub.2 hb')

/-- Spatial unitary conjugation preserves Cartan subalgebras. -/
theorem IsCartanSubalgebra.mapLinearIsometryEquiv {M A : VonNeumannAlgebra H₁}
    (h : IsCartanSubalgebra M A) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsCartanSubalgebra (M.mapLinearIsometryEquiv U) (A.mapLinearIsometryEquiv U) :=
  ⟨h.1.mapLinearIsometryEquiv U, by rw [normalizerVonNeumannAlgebra_mapLinearIsometryEquiv, h.2.1],
    h.2.2.mapLinearIsometryEquiv U⟩

/-- Spatial unitary conjugation preserves strong solidity. -/
theorem IsStronglySolid.mapLinearIsometryEquiv {M : VonNeumannAlgebra H₁} (hM : M.IsStronglySolid)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (M.mapLinearIsometryEquiv U).IsStronglySolid := by
  intro Q hQM hQdiff hQinj
  let Q₀ : VonNeumannAlgebra H₁ := Q.mapLinearIsometryEquiv U.symm
  have hQ₀_eq : Q₀.mapLinearIsometryEquiv U = Q := by simp [Q₀, ← mapLinearIsometryEquiv_trans]
  have hQ₀M : Q₀ ≤ M := by rw [← mapLinearIsometryEquiv_le_iff U, hQ₀_eq]; exact hQM
  have hnorm := hM Q₀ hQ₀M
    (isDiffuse_of_starAlgEquiv (mapLinearIsometryEquivStarAlgEquiv U.symm Q) hQdiff)
    ((isInjective_mapLinearIsometryEquiv_iff U.symm).mpr hQinj)
  rw [← hQ₀_eq, normalizerVonNeumannAlgebra_mapLinearIsometryEquiv]
  exact hnorm.mapLinearIsometryEquiv U

/-- Spatial unitary conjugation preserves commuting Type $\mathrm{II}_1$ decompositions. -/
theorem IsCommutingTypeII1Decomposition.mapLinearIsometryEquiv {M N₁ N₂ : VonNeumannAlgebra H₁}
    (h : IsCommutingTypeII1Decomposition M N₁ N₂) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsCommutingTypeII1Decomposition (M.mapLinearIsometryEquiv U) (N₁.mapLinearIsometryEquiv U)
      (N₂.mapLinearIsometryEquiv U) := by
  obtain ⟨h1M, h2M, hcomm, hsup, ⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ := h
  exact ⟨(mapLinearIsometryEquiv_le_iff U).mpr h1M, (mapLinearIsometryEquiv_le_iff U).mpr h2M,
    by rw [commutant_mapLinearIsometryEquiv, mapLinearIsometryEquiv_le_iff]; exact hcomm,
    by rw [← mapLinearIsometryEquiv_sup, hsup],
    ⟨_, isTypeII1Factor_of_starAlgEquiv (mapLinearIsometryEquivStarAlgEquiv U N₁) hD₁⟩,
    ⟨_, isTypeII1Factor_of_starAlgEquiv (mapLinearIsometryEquivStarAlgEquiv U N₂) hD₂⟩⟩

/-- Spatial unitary conjugation preserves primeness of Type $\mathrm{II}_1$ factors. -/
theorem IsPrimeFactor.mapLinearIsometryEquiv {M : VonNeumannAlgebra H₁} (hM : M.IsPrimeFactor)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (M.mapLinearIsometryEquiv U).IsPrimeFactor := by
  obtain ⟨⟨D, hD⟩, hnp⟩ := hM
  refine ⟨⟨_, isTypeII1Factor_of_starAlgEquiv (mapLinearIsometryEquivStarAlgEquiv U M) hD⟩, ?_⟩
  rintro ⟨N₁, N₂, hdec⟩
  have hdec' := hdec.mapLinearIsometryEquiv U.symm
  rw [mapLinearIsometryEquiv_symm_apply] at hdec'
  exact hnp ⟨_, _, hdec'⟩

end SpatialTransfer

/-! ### Section 4: Popa Intertwining-by-Bimodules and $W^*$-Superrigidity -/

section PopaIntertwining

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Popa's asymptotic orthogonality condition** ($Q \not\prec_M B$): for every finite subsets
$F_1, F_2 \subseteq M$ and every $\varepsilon > 0$, there exists a unitary $u \in \mathcal{U}(Q)$
such that $\|E_B(a u b)\|_{2, \tau}^2 < \varepsilon$ for all $a \in F_1$ and $b \in F_2$. -/
def PopaAsymptoticOrthogonal {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M) (hBM : B ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) : Prop :=
  ∀ (F₁ F₂ : Finset M) (ε : ℝ), 0 < ε →
    ∃ u : unitary Q, ∀ a ∈ F₁, ∀ b ∈ F₂,
      (τ (star (inclusion hBM (E (a * inclusion hQM u.1 * b))) *
        inclusion hBM (E (a * inclusion hQM u.1 * b)))).re < ε

/-- Definitional equality for `VonNeumannAlgebra.PopaAsymptoticOrthogonal`. -/
theorem popaAsymptoticOrthogonal_def {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M) (hBM : B ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) :
    PopaAsymptoticOrthogonal hQM hBM τ E =
      (∀ (F₁ F₂ : Finset M) (ε : ℝ), 0 < ε → ∃ u : unitary Q, ∀ a ∈ F₁, ∀ b ∈ F₂,
        (τ (star (inclusion hBM (E (a * inclusion hQM u.1 * b))) *
          inclusion hBM (E (a * inclusion hQM u.1 * b)))).re < ε) := rfl

/-- Unfolded characterization of `PopaAsymptoticOrthogonal`. -/
@[grind =] theorem popaAsymptoticOrthogonal_iff {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M)
    (hBM : B ≤ M) (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) :
    PopaAsymptoticOrthogonal hQM hBM τ E ↔
      ∀ (F₁ F₂ : Finset M) (ε : ℝ), 0 < ε → ∃ u : unitary Q, ∀ a ∈ F₁, ∀ b ∈ F₂,
        (τ (star (inclusion hBM (E (a * inclusion hQM u.1 * b))) *
          inclusion hBM (E (a * inclusion hQM u.1 * b)))).re < ε := Iff.rfl

/-- **Popa's intertwining-by-bimodules relation** ($Q \prec_M B$), defined as the negation of
asymptotic orthogonality `PopaAsymptoticOrthogonal`. -/
def PopaIntertwinesIn {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M) (hBM : B ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) : Prop :=
  ¬ PopaAsymptoticOrthogonal hQM hBM τ E

/-- Definitional equality for `VonNeumannAlgebra.PopaIntertwinesIn`. -/
theorem popaIntertwinesIn_def {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M) (hBM : B ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) :
    PopaIntertwinesIn hQM hBM τ E = ¬ PopaAsymptoticOrthogonal hQM hBM τ E := rfl

/-- Popa intertwining `PopaIntertwinesIn` is the negation of `PopaAsymptoticOrthogonal`. -/
@[grind =] theorem popaIntertwinesIn_iff {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M) (hBM : B ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (E : CStarConditionalExpectation (inclusion hBM)) :
    PopaIntertwinesIn hQM hBM τ E ↔ ¬ PopaAsymptoticOrthogonal hQM hBM τ E := Iff.rfl

/-- If a unitary $u \in \mathcal{U}(M)$ conjugates $Q$ into $B$ ($u Q u^* \subseteq B$) and $\tau$
is a state ($\tau(1) = 1$), then $Q \prec_M B$. -/
theorem popaIntertwinesIn_of_unitary_conj {M Q B : VonNeumannAlgebra H} (hQM : Q ≤ M)
    (hBM : B ≤ M) {τ : M →ₚ[ℂ] ℂ} (hτ : τ 1 = 1)
    (E : CStarConditionalExpectation (inclusion hBM)) (u : unitary M)
    (hu : ∀ q ∈ Q, (u.1 : H →L[ℂ] H) * q * star (u.1 : H →L[ℂ] H) ∈ B) :
    PopaIntertwinesIn hQM hBM τ E := fun horth ↦ by
  obtain ⟨v, hv⟩ := horth {u.1} {star u.1} 1 one_pos
  have hlt := hv u.1 (Finset.mem_singleton_self _) (star u.1) (Finset.mem_singleton_self _)
  let b : B := ⟨(u.1 : H →L[ℂ] H) * (v.1 : H →L[ℂ] H) * star (u.1 : H →L[ℂ] H), hu v.1.1 v.1.2⟩
  have hE : inclusion hBM (E (u.1 * inclusion hQM v.1 * star u.1)) =
      u.1 * inclusion hQM v.1 * star u.1 := by
    rw [show u.1 * inclusion hQM v.1 * star u.1 = inclusion hBM b from Subtype.ext rfl,
      E.map_inclusion]
  have hunit : star (u.1 * inclusion hQM v.1 * star u.1) * (u.1 * inclusion hQM v.1 * star u.1) =
      1 := calc
    _ = u.1 * (star (inclusion hQM v.1) * ((star u.1 * u.1) * inclusion hQM v.1)) * star u.1 := by
        simp only [star_mul, star_star, mul_assoc]
    _ = u.1 * (inclusion hQM (star v.1 * v.1)) * star u.1 := by
        rw [(Unitary.mem_iff.mp u.2).1, one_mul, map_mul, map_star]
    _ = 1 := by rw [(Unitary.mem_iff.mp v.2).1, map_one, mul_one, (Unitary.mem_iff.mp u.2).2]
  rw [hE, hunit, hτ, Complex.one_re] at hlt; exact lt_irrefl _ hlt

/-- Every von Neumann subalgebra $B \le M$ intertwines into itself ($B \prec_M B$) with respect to
any state $\tau$ ($\tau(1) = 1$) and conditional expectation $E : M \to B$. -/
theorem popaIntertwinesIn_self {M B : VonNeumannAlgebra H} (hBM : B ≤ M) {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ 1 = 1) (E : CStarConditionalExpectation (inclusion hBM)) :
    PopaIntertwinesIn hBM hBM τ E :=
  popaIntertwinesIn_of_unitary_conj hBM hBM hτ E 1 fun q hq ↦ by simpa using hq

/-- Scalar conditional expectation $x \mapsto \tau(x) \cdot 1$ from `M` onto $\bot$ induced by any
state $\tau$ on `M` ($\tau(1) = 1$). -/
noncomputable def scalarExpectation {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) :
    CStarConditionalExpectation (inclusion (bot_le : ⊥ ≤ M)) where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun x ↦ algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [map_smul, RingHom.id_apply, smul_eq_mul, map_mul, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] }
    fun x hx ↦ by
      change 0 ≤ algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ x)
      rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg (map_nonneg τ hx) zero_le_one
  map_one' := by change algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ 1) = 1; rw [hτ, map_one]
  map_mul_left' := fun b a ↦ by
    obtain ⟨c, hc⟩ := mem_bot.mp b.2
    have hba : inclusion bot_le b * a = c • a := Subtype.ext <| by
      change b.1 * a.1 = c • a.1; rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ (inclusion bot_le b * a)) =
      b * algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ a)
    rw [hba, map_smul, smul_eq_mul, map_mul, show algebraMap ℂ (⊥ : VonNeumannAlgebra H) c = b from
      Subtype.ext hc]
  map_mul_right' := fun a b ↦ by
    obtain ⟨c, hc⟩ := mem_bot.mp b.2
    have hab : a * inclusion bot_le b = c • a := Subtype.ext <| by
      change a.1 * b.1 = c • a.1; rw [← hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    change algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ (a * inclusion bot_le b)) =
      algebraMap ℂ (⊥ : VonNeumannAlgebra H) (τ a) * b
    rw [hab, map_smul, smul_eq_mul, mul_comm, map_mul,
      show algebraMap ℂ (⊥ : VonNeumannAlgebra H) c = b from Subtype.ext hc]

private lemma scalarExpectation_norm_sq {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (x : M) :
    (τ (star (inclusion bot_le (scalarExpectation τ hτ x)) *
      inclusion bot_le (scalarExpectation τ hτ x))).re = ‖τ x‖ ^ 2 := by
  have hE : inclusion bot_le (scalarExpectation τ hτ x) = algebraMap ℂ M (τ x) := Subtype.ext rfl
  rw [hE, Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_smul_comm, mul_one,
    map_smul, hτ, smul_eq_mul, mul_one, RCLike.star_def,
    show (starRingEnd ℂ) (τ x) * τ x = (‖τ x‖ ^ 2 : ℝ) by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq], Complex.ofReal_re]

end PopaIntertwining

section PopaWitnessAndSuperrigidity

/-- Positive witness for `PopaAsymptoticOrthogonal`: for every infinite group $G$, the group von
Neumann algebra $L(G)$ is asymptotically orthogonal to $\bot$ under `scalarExpectation`. -/
theorem popaAsymptoticOrthogonal_bot_of_infinite (G : Type*) [Group G] [Infinite G] :
    PopaAsymptoticOrthogonal (le_refl (groupVonNeumannAlgebra G)) bot_le (groupTrace G)
      (scalarExpectation (groupTrace G) (isTracialState_groupTrace G).map_one) := by
  intro F₁ F₂ ε hε; classical
  have hfin_pair : ∀ p : groupVonNeumannAlgebra G × groupVonNeumannAlgebra G,
      Set.Finite {g : G | ε ≤ ‖((star (p.2 * p.1)).1 (groupDelta (1 : G))) g‖ ^ 2} := fun p ↦ by
    let ξ := (star (p.2 * p.1)).1 (groupDelta (1 : G))
    have hsumm : Summable fun g : G ↦ ‖ξ g‖ ^ 2 := by
      have h := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h; simpa using h
    exact (hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)).subset
      fun g (hg : ε ≤ ‖ξ g‖ ^ 2) (hlt : ‖ξ g‖ ^ 2 < ε) ↦ not_lt.mpr hg hlt
  have hfin_union : Set.Finite (⋃ p ∈ (F₁ ×ˢ F₂ : Finset _),
      {g : G | ε ≤ ‖((star (p.2 * p.1)).1 (groupDelta (1 : G))) g‖ ^ 2}) :=
    (F₁ ×ˢ F₂).finite_toSet.biUnion fun p _ ↦ hfin_pair p
  obtain ⟨g, hg⟩ := (Set.infinite_univ.sdiff hfin_union).nonempty
  refine ⟨⟨leftRegularElem G g, Unitary.mem_iff.mpr
      ⟨Subtype.ext (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).1,
       Subtype.ext (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).2⟩⟩,
    fun a ha b hb ↦ ?_⟩
  rw [scalarExpectation_norm_sq]
  have hcoeff : groupTrace G (a * inclusion le_rfl (leftRegularElem G g) * b) =
      (starRingEnd ℂ) (((star (b * a)).1 (groupDelta (1 : G))) g) := by
    calc groupTrace G (a * inclusion le_rfl (leftRegularElem G g) * b)
        = groupTrace G (b * a * leftRegularElem G g) := by
          rw [(isTracialState_groupTrace G).map_mul_comm, ← mul_assoc]; rfl
      _ = ⟪(star (b * a)).1 (groupDelta (1 : G)), groupDelta g⟫_ℂ := by
          change ⟪groupDelta (1 : G), ((b * a).1 * leftRegularCLM G g) (groupDelta (1 : G))⟫_ℂ = _
          simp only [mul_apply_eq_comp, leftRegularCLM_groupDelta, mul_one, StarMemClass.coe_star,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = (starRingEnd ℂ) (((star (b * a)).1 (groupDelta (1 : G))) g) := by
          rw [← inner_conj_symm, inner_groupDelta_left]
  rw [hcoeff, RCLike.norm_conj]; by_contra hge
  exact hg.2 (Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, not_lt.mp hge⟩)

/-- A countable discrete group $G$ is **$W^*$-superrigid** if $G$ is countable and every countable
discrete group $H$ whose group von Neumann algebra $L(H)$ is $*$-isomorphic to $L(G)$ is isomorphic
to $G$. -/
def IsWStarSuperrigidGroup (G : Type) [Group G] : Prop :=
  Countable G ∧
    ∀ (H : Type) [Group H] [Countable H],
      Nonempty (groupVonNeumannAlgebra G ≃⋆ₐ[ℂ] groupVonNeumannAlgebra H) →
      Nonempty (G ≃* H)

/-- Definitional equality for `VonNeumannAlgebra.IsWStarSuperrigidGroup`. -/
theorem isWStarSuperrigidGroup_def (G : Type) [Group G] :
    IsWStarSuperrigidGroup G =
      (Countable G ∧
        ∀ (H : Type) [Group H] [Countable H],
          Nonempty (groupVonNeumannAlgebra G ≃⋆ₐ[ℂ] groupVonNeumannAlgebra H) →
          Nonempty (G ≃* H)) := rfl

/-- Characterization of $W^*$-superrigid countable discrete groups. -/
@[grind =] theorem isWStarSuperrigidGroup_iff {G : Type} [Group G] :
    IsWStarSuperrigidGroup G ↔
      Countable G ∧
        ∀ (H : Type) [Group H] [Countable H],
          Nonempty (groupVonNeumannAlgebra G ≃⋆ₐ[ℂ] groupVonNeumannAlgebra H) →
          Nonempty (G ≃* H) := Iff.rfl

/-- **Base case (under standard Lean axioms):** the trivial group `PUnit` is $W^*$-superrigid. -/
theorem isWStarSuperrigidGroup_punit : IsWStarSuperrigidGroup PUnit :=
  ⟨inferInstance, fun H _ _ ⟨e⟩ ↦ by
  have hbot : groupVonNeumannAlgebra PUnit ≤ ⊥ := by
    rw [groupVonNeumannAlgebra_def]; refine adjoin_le_iff.mpr ?_
    rintro _ ⟨g, rfl⟩; rw [show g = 1 from rfl, leftRegularCLM_one]; exact one_mem _
  have hall_one (h : H) : h = 1 := by
    obtain ⟨c, hc⟩ := mem_bot.mp (hbot (e.symm (leftRegularElem H h)).2)
    have hlem : leftRegularElem H h = algebraMap ℂ _ c := by
      simpa [Algebra.algebraMap_eq_smul_one] using
        congrArg e (show e.symm (leftRegularElem H h) = algebraMap ℂ _ c from Subtype.ext hc.symm)
    by_contra hh; classical
    have hv := congrArg (fun T : lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2 ↦
      T (groupDelta (1 : H)) h) (congrArg Subtype.val hlem)
    have hlhs : leftRegularCLM H h (groupDelta (1 : H)) h = 1 := by
      rw [leftRegularCLM_groupDelta, mul_one, groupDelta_eq_single, lp.single_apply_self]
    have hrhs : (algebraMap ℂ (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2) c)
        (groupDelta (1 : H)) h = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, groupDelta_eq_single,
        lp.single_apply_ne (E := fun _ : H ↦ ℂ) 2 1 1 hh, mul_zero]
    exact one_ne_zero (hlhs.symm.trans (hv.trans hrhs))
  exact ⟨MulEquiv.mk ⟨fun _ ↦ 1, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun h ↦ (hall_one h).symm⟩
    fun _ _ ↦ (mul_one 1).symm⟩⟩

private lemma lp_sum_apply {G ι : Type*} (s : Finset ι) (f : ι → lp (fun _ : G ↦ ℂ) 2) (h : G) :
    (∑ i ∈ s, f i) h = ∑ i ∈ s, f i h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private noncomputable def groupVNStarAlgEquivFin {G : Type} [CommGroup G] [Fintype G]
    [DecidableEq G] {n : ℕ} [NeZero n] (χ : Fin n → (G →* ℂ))
    (hortho_col : ∀ i j, ∑ g : G, star (χ i g) * χ j g = if i = j then (n : ℂ) else 0)
    (hdual_one : ∀ h : G, ∑ i : Fin n, χ i h⁻¹ = if h = 1 then (n : ℂ) else 0) :
    groupVonNeumannAlgebra G ≃⋆ₐ[ℂ] (Fin n → ℂ) := by
  let ψ : Fin n → lp (fun _ : G ↦ ℂ) 2 := fun i ↦
    ⟨fun h ↦ χ i h⁻¹, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (hasSum_fintype _).summable⟩
  have hψ_apply (i : Fin n) (h : G) : ψ i h = χ i h⁻¹ := rfl
  have hψ_eig (i : Fin n) (g : G) : leftRegularCLM G g (ψ i) = (χ i g) • ψ i := by
    ext h; simp only [leftRegularCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hψ_apply,
      mul_inv_rev, inv_inv, map_mul, mul_comm]
  have hcoe_sum (f : G → groupVonNeumannAlgebra G) : (∑ g : G, f g).1 = ∑ g : G, (f g).1 :=
    map_sum (groupVonNeumannAlgebra G).toStarSubalgebra.subtype.toAddMonoidHom f Finset.univ
  have hzero_of_delta (z : groupVonNeumannAlgebra G) (hz : z.1 (groupDelta (1 : G)) = 0) :
      z = 0 := isFaithful_groupTrace G z <| by
    rw [groupTrace_apply]
    change ⟪groupDelta (1 : G), (star z.1 * z.1) (groupDelta (1 : G))⟫_ℂ = 0
    rw [mul_apply_eq_comp, hz, map_zero, inner_zero_right]
  have hdecomp (x : groupVonNeumannAlgebra G) :
      x = ∑ g : G, (x.1 (groupDelta (1 : G)) g) • leftRegularElem G g := by
    let y := ∑ g : G, (x.1 (groupDelta (1 : G)) g) • leftRegularElem G g
    refine sub_eq_zero.mp (hzero_of_delta (x - y) ?_)
    ext h
    have hy : y.1 (groupDelta (1 : G)) h = x.1 (groupDelta (1 : G)) h := by
      have hcoe : y.1 = ∑ g : G, (x.1 (groupDelta (1 : G)) g) • leftRegularCLM G g :=
        hcoe_sum fun g ↦ (x.1 (groupDelta (1 : G)) g) • leftRegularElem G g
      rw [hcoe, sum_apply, lp_sum_apply, Finset.sum_eq_single h]
      · simp [groupDelta_eq_single]
      · intro g _ hgh; simp [groupDelta_eq_single, Pi.single_eq_of_ne (Ne.symm hgh)]
      · intro hh; exact (hh (Finset.mem_univ h)).elim
    simp [hy]
  have hx_eig (x : groupVonNeumannAlgebra G) (i : Fin n) : x.1 (ψ i) = (x.1 (ψ i) 1) • ψ i := by
    have hx_sum : x.1 (ψ i) = (∑ g : G, x.1 (groupDelta (1 : G)) g * χ i g) • ψ i := by
      conv_lhs => rw [hdecomp x]
      have hcoe := hcoe_sum fun g ↦ (x.1 (groupDelta (1 : G)) g) • leftRegularElem G g
      change (∑ g : G, (x.1 (groupDelta (1 : G)) g) • leftRegularElem G g).1 (ψ i) = _
      rw [hcoe, sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      change ((x.1 (groupDelta (1 : G)) g) • leftRegularCLM G g) (ψ i) = _
      rw [smul_apply, hψ_eig, smul_smul]
    have h1 : x.1 (ψ i) 1 = ∑ g : G, x.1 (groupDelta (1 : G)) g * χ i g := by
      rw [hx_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hψ_apply, inv_one, map_one, mul_one]
    rw [h1, hx_sum]
  have hψ_ne (i : Fin n) : ⟪ψ i, ψ i⟫_ℂ ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun v : lp (fun _ : G ↦ ℂ) 2 ↦ v 1) (inner_self_eq_zero.mp h0)
    simp [hψ_apply] at hz
  let Φ : groupVonNeumannAlgebra G →⋆ₐ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ x.1 (ψ i) 1, map_one' := by ext i; simp [hψ_apply]
      map_mul' := fun x y ↦ by
        ext i; change (x.1 (y.1 (ψ i))) 1 = x.1 (ψ i) 1 * y.1 (ψ i) 1
        conv_lhs => rw [hx_eig y i]
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      map_zero' := by ext i; simp, map_add' := fun x y ↦ by ext i; simp
      commutes' := fun c ↦ by ext i; simp [Algebra.algebraMap_eq_smul_one, hψ_apply]
      map_star' := fun x ↦ by
        ext i
        have hinner : ⟪ψ i, (star x).1 (ψ i)⟫_ℂ = ⟪x.1 (ψ i), ψ i⟫_ℂ := by
          rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
        rw [hx_eig (star x) i, hx_eig x i, inner_smul_right, inner_smul_left] at hinner
        exact mul_right_cancel₀ (hψ_ne i) hinner }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hsum_ψ : ∑ i : Fin n, ψ i = (n : ℂ) • groupDelta (1 : G) := by
      ext h
      rw [lp_sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, groupDelta_eq_single]
      change ∑ i : Fin n, χ i h⁻¹ = (n : ℂ) * lp.single (E := fun _ : G ↦ ℂ) 2 1 1 h
      rw [hdual_one h]; by_cases hh : h = 1 <;> simp [hh]
    have hx_sum0 : x.1 (∑ i : Fin n, ψ i) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hx_eig x i, show x.1 (ψ i) 1 = 0 from congrFun hx i, zero_smul]
    rw [hsum_ψ, map_smul] at hx_sum0
    exact hzero_of_delta x ((smul_eq_zero.mp hx_sum0).resolve_left
      (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  have hΦ_surj : Function.Surjective Φ := fun f ↦ by
    let x : groupVonNeumannAlgebra G :=
      (n : ℂ)⁻¹ • ∑ g : G, (∑ j : Fin n, f j * star (χ j g)) • leftRegularElem G g
    refine ⟨x, ?_⟩; ext i
    have hΦ_lreg (g : G) : Φ (leftRegularElem G g) i = χ i g := by
      change (leftRegularCLM G g (ψ i)) 1 = χ i g
      rw [hψ_eig, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hψ_apply, inv_one, map_one, mul_one]
    have hcalc : Φ x i = (n : ℂ)⁻¹ * ∑ j : Fin n, f j * (∑ g : G, star (χ j g) * χ i g) := by
      simp only [x, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hΦ_lreg]
      congr 1; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcalc, Finset.sum_eq_single i]
    · rw [hortho_col i i]; simp only [↓reduceIte]
      rw [← mul_assoc, mul_comm (n : ℂ)⁻¹ (f i), mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), mul_one]
    · intro j _ hji; rw [hortho_col j i]; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact StarAlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

/-- **Negative witness for $W^*$-superrigidity (under standard Lean axioms):** the cyclic group
$\mathbb{Z}/4\mathbb{Z}$ (`Multiplicative (ZMod 4)`) is not $W^*$-superrigid, because
$L(\mathbb{Z}/4\mathbb{Z}) \cong \mathbb{C}^4 \cong L(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ via finite Fourier diagonalization, whereas $\mathbb{Z}/4\mathbb{Z}
\not\cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem not_isWStarSuperrigidGroup_zmod_four :
    ¬ IsWStarSuperrigidGroup (Multiplicative (ZMod 4)) := by
  intro ⟨_, hsup⟩
  let G₁ := Multiplicative (ZMod 4)
  let G₂ := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hz4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hv4 : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hneg4 : (-0 : ZMod 4) = 0 ∧ (-1 : ZMod 4) = 3 ∧
      (-2 : ZMod 4) = 2 ∧ (-3 : ZMod 4) = 1 := by decide
  have hv21 : (1 : ZMod 2).val = 1 := rfl
  have hneg2 : (-0 : ZMod 2) = 0 ∧ (-1 : ZMod 2) = 1 := by decide
  have hI_mod (m : ℕ) : (Complex.I : ℂ) ^ (m % 4) = Complex.I ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  let χ₁ : Fin 4 → (G₁ →* ℂ) := fun i ↦
    { toFun := fun g ↦ Complex.I ^ (i.1 * g.toAdd.val), map_one' := by simp
      map_mul' := fun g h ↦ by
        change Complex.I ^ (i.1 * (g.toAdd + h.toAdd).val) =
          Complex.I ^ (i.1 * g.toAdd.val) * Complex.I ^ (i.1 * h.toAdd.val)
        rw [← pow_add, ← mul_add, ← hI_mod, ← hI_mod (i.1 * (g.toAdd.val + h.toAdd.val)),
          ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] }
  have hsum4 (f : ZMod 4 → ℂ) : ∑ a : ZMod 4, f a = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  have hsum2 (f : ZMod 2 → ℂ) : ∑ a : ZMod 2, f a = f 0 + f 1 := Fin.sum_univ_two f
  have hχ₁_col (i j : Fin 4) :
      ∑ g : G₁, star (χ₁ i g) * χ₁ j g = if i = j then (4 : ℂ) else 0 := by
    rw [← Equiv.sum_comp Multiplicative.ofAdd (fun g ↦ star (χ₁ i g) * χ₁ j g), hsum4]
    fin_cases i <;> fin_cases j <;>
      (dsimp [χ₁]; simp only [hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2];
       norm_num [pow_succ, Complex.I_sq])
  have hχ₁_dual : ∀ h : G₁, ∑ i : Fin 4, χ₁ i h⁻¹ = if h = 1 then (4 : ℂ) else 0 := by
    refine Multiplicative.ofAdd.surjective.forall.mpr fun a ↦ ?_
    have hinv : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) := rfl
    rw [hinv, Fin.sum_univ_four]
    rcases hz4 a with rfl | rfl | rfl | rfl
    · rw [hneg4.1, ofAdd_zero]; dsimp [χ₁]; rw [hv4.1]; norm_num
    · rw [hneg4.2.1]; dsimp [χ₁]; rw [hv4.2.2.2]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp h) (by decide);
        norm_num [pow_succ, Complex.I_sq]]
    · rw [hneg4.2.2.1]; dsimp [χ₁]; rw [hv4.2.2.1]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp h) (by decide);
        norm_num [pow_succ, Complex.I_sq]]
    · rw [hneg4.2.2.2]; dsimp [χ₁]; rw [hv4.2.1]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp h) (by decide);
        norm_num [pow_succ, Complex.I_sq]]
  let e₁ := groupVNStarAlgEquivFin χ₁ hχ₁_col hχ₁_dual
  have hneg1_mod (m : ℕ) : (-1 : ℂ) ^ (m % 2) = (-1 : ℂ) ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  let χ₂ : Fin 4 → (G₂ →* ℂ) := fun i ↦
    { toFun := fun g ↦ (-1 : ℂ) ^ ((i.1 % 2) * g.1.toAdd.val + (i.1 / 2) * g.2.toAdd.val)
      map_one' := by simp
      map_mul' := fun g h ↦ by
        change (-1 : ℂ) ^ ((i.1 % 2) * (g.1.toAdd + h.1.toAdd).val +
            (i.1 / 2) * (g.2.toAdd + h.2.toAdd).val) = _
        rw [← pow_add, ← hneg1_mod, ← hneg1_mod (_ + _), ZMod.val_add, ZMod.val_add]
        congr 1; fin_cases i <;> (dsimp only; omega) }
  have hχ₂_col (i j : Fin 4) :
      ∑ g : G₂, star (χ₂ i g) * χ₂ j g = if i = j then (4 : ℂ) else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd)
      (fun g ↦ star (χ₂ i g) * χ₂ j g), Fintype.sum_prod_type]
    simp only [hsum2]
    fin_cases i <;> fin_cases j <;> (dsimp [χ₂]; norm_num [hv21])
  have hχ₂_dual : ∀ h : G₂, ∑ i : Fin 4, χ₂ i h⁻¹ = if h = 1 then (4 : ℂ) else 0 := by
    rintro ⟨g₁, g₂⟩; revert g₁ g₂
    refine Multiplicative.ofAdd.surjective.forall.mpr fun a ↦
      Multiplicative.ofAdd.surjective.forall.mpr fun b ↦ ?_
    have hinv : (Multiplicative.ofAdd a, Multiplicative.ofAdd b)⁻¹ =
        (Multiplicative.ofAdd (-a), Multiplicative.ofAdd (-b)) := rfl
    rw [hinv, Fin.sum_univ_four]
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · rw [hneg2.1]; dsimp [χ₂]; split_ifs with h <;> [norm_num; exact (h rfl).elim]
    · rw [hneg2.1, hneg2.2]; dsimp [χ₂]; rw [hv21]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp (congrArg Prod.snd h)) (by decide);
        norm_num]
    · rw [hneg2.1, hneg2.2]; dsimp [χ₂]; rw [hv21]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp (congrArg Prod.fst h)) (by decide);
        norm_num]
    · rw [hneg2.2]; dsimp [χ₂]; rw [hv21]
      split_ifs with h <;> [exact absurd (ofAdd_eq_one.mp (congrArg Prod.fst h)) (by decide);
        norm_num]
  obtain ⟨φ⟩ := hsup G₂ ⟨e₁.trans (groupVNStarAlgEquivFin χ₂ hχ₂_col hχ₂_dual).symm⟩
  have hsq_one : ∀ x : G₂, x ^ 2 = 1 := by
    rintro ⟨g₁, g₂⟩; revert g₁ g₂
    refine Multiplicative.ofAdd.surjective.forall.mpr fun a ↦
      Multiplicative.ofAdd.surjective.forall.mpr fun b ↦ ?_
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> decide
  have hgen_sq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 :=
    φ.injective (by rw [map_pow, hsq_one (φ _), map_one])
  have h1 := congrArg Multiplicative.toAdd hgen_sq
  rw [sq, toAdd_mul, toAdd_ofAdd, toAdd_one] at h1
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h1

end PopaWitnessAndSuperrigidity

end VonNeumannAlgebra
