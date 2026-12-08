module

public import PaperLib.Algebra.LieSuperalgebra.LocalMaps
public import PaperLib.Algebra.LieSuperalgebra.RelativeEnvelopingPBW
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Graded Lie Supermodules, Triangular Decompositions, and Super Verma Modules

Develops the foundational highest-weight representation theory of Lie superalgebras over commutative
rings and characteristic-zero fields:

1. **Graded Lie supermodules**: `GradedLieSupermodule`, graded submodules `IsLieSuperSubmodule`,
   graded hull `gradedHull`, quotient supermodules `M ⧸ N`, parity shifts `parityShift` and
   `shiftGrading`, degree-`0` morphisms `LieSupermoduleHom` and `LieSupermoduleEquiv`,
   irreducibility `GradedLieSupermodule.IsIrreducible`, and the enveloping algebra dictionary
   (`envelopingAct`, `envelopingOrbit`).
2. **Triangular decompositions**: `SuperTriangularDecomposition` with purely even abelian Cartan
   subalgebra `H`, graded nilradicals `nNeg` and `nPos`, regular Cartan grading element
   `gradingElem : ↥H` grading `nNeg` by strictly negative integers, and canonical Borel character
   extension `borelChar`.
3. **Verma modules and highest-weight vectors**: `IsHighestWeightSuperVector`,
   `superVermaIdeal`, `SuperVermaModule`, `superVermaGrading`, `superVermaGenerator`, and the
   universal property `superVermaLift` / `existsUnique_lieSupermoduleHom_of_isHighestWeight`.

## Main declarations

- `LieSuperalgebra.GradedLieSupermodule`, `LieSuperalgebra.IsLieSuperSubmodule`,
  `LieSuperalgebra.gradedHull`, `LieSuperalgebra.GradedLieSupermodule.IsIrreducible`,
  `LieSuperalgebra.quotientLieSupermodule`, `LieSuperalgebra.parityShift`,
  `LieSuperalgebra.shiftGrading`, `LieSuperalgebra.LieSupermoduleHom`,
  `LieSuperalgebra.LieSupermoduleEquiv`, `LieSuperalgebra.envelopingAct`,
  `LieSuperalgebra.envelopingOrbit`.
- `LieSuperalgebra.SuperTriangularDecomposition`,
  `LieSuperalgebra.SuperTriangularDecomposition.borelSubmodule`,
  `LieSuperalgebra.SuperTriangularDecomposition.borelChar`.
- `LieSuperalgebra.IsHighestWeightSuperVector`, `LieSuperalgebra.superVermaIdeal`,
  `LieSuperalgebra.SuperVermaModule`, `LieSuperalgebra.superVermaGrading`,
  `LieSuperalgebra.superVermaMk`, `LieSuperalgebra.superVermaGenerator`,
  `LieSuperalgebra.superVermaLift`,
  `LieSuperalgebra.existsUnique_lieSupermoduleHom_of_isHighestWeight`.
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum

private lemma map_units_smul_linear {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma proj_zero_add_of_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {a b : M}
    (ha : a ∈ ℳ 0) (hb : b ∈ ℳ 1) : proj ℳ 0 (a + b) = a := by
  rw [map_add, proj_of_mem_same ℳ ha, proj_of_mem_ne ℳ hb (by decide : (1 : ZMod 2) ≠ 0),
    add_zero]

private lemma proj_one_add_of_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {a b : M}
    (ha : a ∈ ℳ 0) (hb : b ∈ ℳ 1) : proj ℳ 1 (a + b) = b := by
  rw [map_add, proj_of_mem_ne ℳ ha (by decide : (0 : ZMod 2) ≠ 1), proj_of_mem_same ℳ hb,
    zero_add]

/-! ### 1. Graded Lie supermodules, submodules, quotients, shifts, and morphisms -/

/-- A graded Lie supermodule over `(L, ℒ)` on an internally `ZMod 2`-graded `R`-module `(M, ℳ)`
consists of an `R`-bilinear action `act : L →ₗ[R] M →ₗ[R] M` compatible with the grading and the
superbracket. -/
class GradedLieSupermodule (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] where
  /-- The `R`-bilinear action `L →ₗ[R] M →ₗ[R] M`. -/
  act : L →ₗ[R] M →ₗ[R] M
  /-- The action sends `ℒ i × ℳ j` into `ℳ (i + j)`. -/
  act_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x : L⦄ ⦃m : M⦄, x ∈ ℒ i → m ∈ ℳ j → act x m ∈ ℳ (i + j)
  /-- Graded Lie module compatibility:
  `act [x, y] m = act x (act y m) - koszulSign i j • act y (act x m)`. -/
  act_bracket :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (m : M), x ∈ ℒ i → y ∈ ℒ j →
      act (bracket ℒ x y) m = act x (act y m) - koszulSign i j • act y (act x m)

section BasicSupermodule

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]

/-- An `R`-submodule `N ≤ M` is a graded Lie super-submodule if it is `ZMod 2`-graded and closed
under `GradedLieSupermodule.act ℒ ℳ`. -/
structure IsLieSuperSubmodule (N : Submodule R M) : Prop where
  /-- `N` is preserved by the homogeneous projections `proj ℳ i`. -/
  graded : IsGradedSubmodule ℳ N
  /-- `N` is closed under the action of `L`. -/
  act_mem : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N

@[simp, grind =] theorem isLieSuperSubmodule_iff {N : Submodule R M} :
    IsLieSuperSubmodule ℒ ℳ N ↔
      IsGradedSubmodule ℳ N ∧ ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Both `⊥` and `⊤` are graded Lie super-submodules. -/
theorem isLieSuperSubmodule_bot : IsLieSuperSubmodule ℒ ℳ ⊥ :=
  ⟨fun _ _ hx ↦ by simp only [Submodule.mem_bot] at hx; simp [hx],
   fun _ _ hx ↦ by simp only [Submodule.mem_bot] at hx; simp [hx]⟩

theorem isLieSuperSubmodule_top : IsLieSuperSubmodule ℒ ℳ ⊤ :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The supremum of any family of graded Lie super-submodules is a graded Lie super-submodule. -/
theorem isLieSuperSubmodule_sSup {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, IsLieSuperSubmodule ℒ ℳ N) : IsLieSuperSubmodule ℒ ℳ (sSup S) := by
  refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
  · change sSup S ≤ (sSup S).comap (proj ℳ i)
    exact sSup_le fun N hN m hm ↦ Submodule.mem_comap.mpr (le_sSup hN ((hS N hN).1 i m hm))
  · change sSup S ≤ (sSup S).comap (GradedLieSupermodule.act ℒ ℳ x)
    exact sSup_le fun N hN m hm ↦ Submodule.mem_comap.mpr (le_sSup hN ((hS N hN).2 x m hm))

/-- The smallest graded submodule containing `N`, namely `N.map (proj ℳ 0) ⊔ N.map (proj ℳ 1)`. -/
def gradedHull (N : Submodule R M) : Submodule R M :=
  N.map (proj ℳ 0) ⊔ N.map (proj ℳ 1)

theorem gradedHull_def (N : Submodule R M) :
    gradedHull ℳ N = N.map (proj ℳ 0) ⊔ N.map (proj ℳ 1) := (rfl)

theorem le_gradedHull (N : Submodule R M) : N ≤ gradedHull ℳ N := fun m hm ↦ by
  rw [← proj_zero_add_proj_one ℳ m, gradedHull_def]
  exact Submodule.add_mem_sup ⟨m, hm, rfl⟩ ⟨m, hm, rfl⟩

theorem isGradedSubmodule_gradedHull (N : Submodule R M) :
    IsGradedSubmodule ℳ (gradedHull ℳ N) := fun i m hm ↦ by
  rw [gradedHull_def, Submodule.mem_sup] at hm
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := hm
  rw [map_add, gradedHull_def]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_proj_self, proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1), add_zero]
    exact Submodule.mem_sup_left ⟨a, ha, rfl⟩
  · rw [proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0), proj_proj_self, zero_add]
    exact Submodule.mem_sup_right ⟨b, hb, rfl⟩

theorem gradedHull_le_of_isGradedSubmodule {N Q : Submodule R M} (hNQ : N ≤ Q)
    (hQ : IsGradedSubmodule ℳ Q) : gradedHull ℳ N ≤ Q :=
  sup_le (Submodule.map_le_iff_le_comap.mpr fun _ hm ↦ hQ 0 _ (hNQ hm))
    (Submodule.map_le_iff_le_comap.mpr fun _ hm ↦ hQ 1 _ (hNQ hm))

/-- If `N` is closed under `act ℒ ℳ`, then `gradedHull ℳ N` is a graded Lie super-submodule. -/
theorem isLieSuperSubmodule_gradedHull {N : Submodule R M}
    (hact : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N) :
    IsLieSuperSubmodule ℒ ℳ (gradedHull ℳ N) := by
  refine ⟨isGradedSubmodule_gradedHull ℳ N, fun x m hm ↦ ?_⟩
  have hhom : ∀ {i p : ZMod 2} {y : L} {n : M}, y ∈ ℒ i → n ∈ N →
      GradedLieSupermodule.act ℒ ℳ y (proj ℳ p n) ∈ gradedHull ℳ N := fun {i p y n} hy hn ↦ by
    have hsum : GradedLieSupermodule.act ℒ ℳ y (proj ℳ 0 n) +
        GradedLieSupermodule.act ℒ ℳ y (proj ℳ 1 n) =
        GradedLieSupermodule.act ℒ ℳ y n := by rw [← map_add, proj_zero_add_proj_one]
    have h0 : GradedLieSupermodule.act ℒ ℳ y (proj ℳ 0 n) ∈ ℳ i := by
      simpa only [add_zero] using GradedLieSupermodule.act_mem_grading (ℳ := ℳ) hy (proj_mem ℳ 0 n)
    have h1 : GradedLieSupermodule.act ℒ ℳ y (proj ℳ 1 n) ∈ ℳ (i + 1) :=
      GradedLieSupermodule.act_mem_grading (ℳ := ℳ) hy (proj_mem ℳ 1 n)
    have hp_mem : ∀ k, proj ℳ k (GradedLieSupermodule.act ℒ ℳ y n) ∈ gradedHull ℳ N := fun k ↦ by
      rcases eq_zero_or_eq_one k with rfl | rfl
      · exact Submodule.mem_sup_left ⟨_, hact y n hn, rfl⟩
      · exact Submodule.mem_sup_right ⟨_, hact y n hn, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl
    · have heq := proj_zero_add_of_mem ℳ h0 h1; rw [hsum] at heq; exact heq ▸ hp_mem 0
    · have heq := proj_one_add_of_mem ℳ h0 h1; rw [hsum] at heq; exact heq ▸ hp_mem 1
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
      have heq := proj_one_add_of_mem ℳ h1 h0; rw [add_comm, hsum] at heq; exact heq ▸ hp_mem 1
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
      have heq := proj_zero_add_of_mem ℳ h1 h0; rw [add_comm, hsum] at heq; exact heq ▸ hp_mem 0
  rw [gradedHull_def, Submodule.mem_sup] at hm
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := hm
  rw [map_add, ← proj_zero_add_proj_one ℒ x]
  simp only [map_add, LinearMap.add_apply]
  exact add_mem (add_mem (hhom (proj_mem ℒ 0 x) ha) (hhom (proj_mem ℒ 1 x) ha))
    (add_mem (hhom (proj_mem ℒ 0 x) hb) (hhom (proj_mem ℒ 1 x) hb))

/-- Any eigenspace of the action of an even element `x ∈ ℒ 0` on `(M, ℳ)` is a graded
submodule. -/
theorem isGradedSubmodule_eigenspace_of_act_zero {x : L} (hx : x ∈ ℒ 0) (c : R) :
    IsGradedSubmodule ℳ (Module.End.eigenspace (GradedLieSupermodule.act ℒ ℳ x) c) := by
  intro i m hm
  rw [Module.End.mem_eigenspace_iff] at hm ⊢
  have hsum : (GradedLieSupermodule.act ℒ ℳ x (proj ℳ 0 m) - c • proj ℳ 0 m) +
      (GradedLieSupermodule.act ℒ ℳ x (proj ℳ 1 m) - c • proj ℳ 1 m) = 0 := by
    calc _ = GradedLieSupermodule.act ℒ ℳ x (proj ℳ 0 m + proj ℳ 1 m) -
          c • (proj ℳ 0 m + proj ℳ 1 m) := by simp only [map_add, smul_add]; abel
      _ = 0 := by rw [proj_zero_add_proj_one, hm, sub_self]
  have h0 : GradedLieSupermodule.act ℒ ℳ x (proj ℳ 0 m) - c • proj ℳ 0 m ∈ ℳ 0 :=
    sub_mem (by simpa only [zero_add] using
      GradedLieSupermodule.act_mem_grading (ℳ := ℳ) hx (proj_mem ℳ 0 m))
      ((ℳ 0).smul_mem c (proj_mem ℳ 0 m))
  have h1 : GradedLieSupermodule.act ℒ ℳ x (proj ℳ 1 m) - c • proj ℳ 1 m ∈ ℳ 1 :=
    sub_mem (by simpa only [zero_add] using
      GradedLieSupermodule.act_mem_grading (ℳ := ℳ) hx (proj_mem ℳ 1 m))
      ((ℳ 1).smul_mem c (proj_mem ℳ 1 m))
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hp := proj_zero_add_of_mem ℳ h0 h1
    rw [hsum, map_zero] at hp; exact sub_eq_zero.mp hp.symm
  · have hp := proj_one_add_of_mem ℳ h0 h1
    rw [hsum, map_zero] at hp; exact sub_eq_zero.mp hp.symm

end BasicSupermodule

section IrreducibleClass

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]

/-- A graded Lie supermodule `(M, ℳ)` is irreducible if `M` is nontrivial and has no proper
nonzero graded Lie super-submodules. -/
class GradedLieSupermodule.IsIrreducible : Prop where
  nontrivial : Nontrivial M
  eq_bot_or_eq_top : ∀ N : Submodule R M, IsLieSuperSubmodule ℒ ℳ N → N = ⊥ ∨ N = ⊤

theorem GradedLieSupermodule.isIrreducible_iff :
    GradedLieSupermodule.IsIrreducible R ℒ ℳ ↔
      Nontrivial M ∧ ∀ N : Submodule R M, IsLieSuperSubmodule ℒ ℳ N → N = ⊥ ∨ N = ⊤ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end IrreducibleClass

section QuotientSupermodule

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)

theorem mkQ_mem_quotientGrading_of_mem {N : Submodule R M} {i : ZMod 2} {x : M}
    (hx : x ∈ ℳ i) : Submodule.Quotient.mk (p := N) x ∈ quotientGrading ℳ N i :=
  mem_quotientGrading_mk ℳ hx

omit [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] in
theorem proj_quotientGrading_mk [DirectSum.Decomposition ℳ] {N : Submodule R M}
    [DirectSum.Decomposition (quotientGrading ℳ N)] (i : ZMod 2) (x : M) :
    proj (quotientGrading ℳ N) i (Submodule.Quotient.mk (p := N) x) =
      Submodule.Quotient.mk (p := N) (proj ℳ i x) :=
  coe_proj_quotientGrading ℳ i x

/-- Quotient `GradedLieSupermodule` on `M ⧸ N` for a graded Lie super-submodule `N`. -/
@[instance_reducible]
def quotientLieSupermodule [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    {N : Submodule R M} (hN : IsLieSuperSubmodule ℒ ℳ N)
    [DirectSum.Decomposition (quotientGrading ℳ N)] :
    GradedLieSupermodule R ℒ (quotientGrading ℳ N) where
  act :=
    { toFun := fun x ↦ N.liftQ (N.mkQ.comp (GradedLieSupermodule.act ℒ ℳ x)) fun m hm ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hN.2 x m hm
      map_add' := fun x y ↦ LinearMap.ext fun q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q; simp
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q; simp }
  act_mem_grading {i j x q} hx hq := by
    obtain ⟨m, hm, rfl⟩ := mem_quotientGrading_iff.mp hq
    exact mem_quotientGrading_mk ℳ (GradedLieSupermodule.act_mem_grading hx hm)
  act_bracket {i j x y} q hx hy := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change N.mkQ (GradedLieSupermodule.act ℒ ℳ (bracket ℒ x y) m) =
      N.mkQ (GradedLieSupermodule.act ℒ ℳ x (GradedLieSupermodule.act ℒ ℳ y m)) -
        koszulSign i j • N.mkQ (GradedLieSupermodule.act ℒ ℳ y (GradedLieSupermodule.act ℒ ℳ x m))
    rw [← map_units_smul_linear N.mkQ, ← map_sub,
      GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hx hy]

@[simp] theorem quotientLieSupermodule_act_mk [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule R ℒ ℳ] {N : Submodule R M} (hN : IsLieSuperSubmodule ℒ ℳ N)
    [DirectSum.Decomposition (quotientGrading ℳ N)] (x : L) (m : M) :
    let _ := quotientLieSupermodule ℒ ℳ hN
    GradedLieSupermodule.act ℒ (quotientGrading ℳ N) x (Submodule.Quotient.mk (p := N) m) =
      Submodule.Quotient.mk (p := N) (GradedLieSupermodule.act ℒ ℳ x m) := (rfl)

end QuotientSupermodule

section ParityShift

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)

/-- Parity shift of a `ZMod 2`-grading by `p₀ : ZMod 2`: degree `i` is `ℳ (i - p₀)`. -/
@[expose] def shiftGrading (p₀ i : ZMod 2) : Submodule R M := ℳ (i - p₀)

theorem shiftGrading_def (p₀ i : ZMod 2) : shiftGrading ℳ p₀ i = ℳ (i - p₀) := (rfl)

@[simp, grind =] theorem mem_shiftGrading_iff {p₀ i : ZMod 2} {m : M} :
    m ∈ shiftGrading ℳ p₀ i ↔ m ∈ ℳ (i - p₀) := Iff.rfl

/-- Parity-flip twist `Π M` exchanging even and odd subspaces (`i ↦ ℳ (i + 1)`). -/
@[expose] def parityShift (i : ZMod 2) : Submodule R M := ℳ (i + 1)

theorem parityShift_def (i : ZMod 2) : parityShift ℳ i = ℳ (i + 1) := (rfl)

@[simp, grind =] theorem mem_parityShift_iff {i : ZMod 2} {m : M} :
    m ∈ parityShift ℳ i ↔ m ∈ ℳ (i + 1) := Iff.rfl

theorem parityShift_eq_shiftGrading_one : parityShift ℳ = shiftGrading ℳ 1 := by
  ext i m; simp [parityShift_def, shiftGrading_def, sub_eq_add_neg]

private lemma shiftGrading_proj_add [DirectSum.Decomposition ℳ] (p₀ : ZMod 2) (x : M) :
    proj ℳ (0 - p₀) x + proj ℳ (1 - p₀) x = x := by
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · simp [proj_zero_add_proj_one]
  · simp only [zero_sub, sub_self, show -(1 : ZMod 2) = 1 by decide]
    rw [add_comm, proj_zero_add_proj_one]

instance instDecompositionShiftGrading [DirectSum.Decomposition ℳ] (p₀ : ZMod 2) :
    DirectSum.Decomposition (shiftGrading ℳ p₀) :=
  let p (i : ZMod 2) : M →ₗ[R] ↥(shiftGrading ℳ p₀ i) :=
    (proj ℳ (i - p₀)).codRestrict (shiftGrading ℳ p₀ i) (proj_mem ℳ (i - p₀))
  DirectSum.Decomposition.ofLinearMap (shiftGrading ℳ p₀)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(shiftGrading ℳ p₀ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(shiftGrading ℳ p₀ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      change proj ℳ (0 - p₀) x + proj ℳ (1 - p₀) x = x
      exact shiftGrading_proj_add ℳ p₀ x)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [p, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hy : (y : M) ∈ ℳ (i - p₀) := y.2
      rcases eq_zero_or_eq_one p₀ with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        have h1 : p 1 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) - 0 ≠ 1 - 0))
        rw [h0, h1, LinearMap.map_zero, add_zero]
      · have h0 : p 0 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) - 0 ≠ 0 - 0))
        have h1 : p 1 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        rw [h0, h1, LinearMap.map_zero, zero_add]
      · have h0 : p 0 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        have h1 : p 1 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) - 1 ≠ 1 - 1))
        rw [h0, h1, LinearMap.map_zero, add_zero]
      · have h0 : p 0 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) - 1 ≠ 0 - 1))
        have h1 : p 1 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        rw [h0, h1, LinearMap.map_zero, zero_add])

instance instDecompositionParityShift [DirectSum.Decomposition ℳ] :
    DirectSum.Decomposition (parityShift ℳ) :=
  let p (i : ZMod 2) : M →ₗ[R] ↥(parityShift ℳ i) :=
    (proj ℳ (i + 1)).codRestrict (parityShift ℳ i) (proj_mem ℳ (i + 1))
  DirectSum.Decomposition.ofLinearMap (parityShift ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShift ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShift ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.codRestrict_apply, LinearMap.id_apply, zero_add,
        show (1 : ZMod 2) + 1 = 0 by decide]
      rw [add_comm, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [p, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hy : (y : M) ∈ ℳ (i + 1) := y.2
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        have h1 : p 1 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) + 1 ≠ 1 + 1))
        rw [h0, h1, LinearMap.map_zero, add_zero]
      · have h0 : p 0 (y : M) = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) + 1 ≠ 0 + 1))
        have h1 : p 1 (y : M) = y := Subtype.ext (proj_of_mem_same ℳ hy)
        rw [h0, h1, LinearMap.map_zero, zero_add])

instance instLieSupermoduleShiftGrading [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    (p₀ : ZMod 2) : GradedLieSupermodule R ℒ (shiftGrading ℳ p₀) where
  act := GradedLieSupermodule.act ℒ ℳ
  act_mem_grading {i j x m} hx hm := by
    rw [mem_shiftGrading_iff, add_sub_assoc]
    exact GradedLieSupermodule.act_mem_grading hx ((mem_shiftGrading_iff ℳ).mp hm)
  act_bracket {i j x y} m hx hy := GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hx hy

instance instLieSupermoduleParityShift [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ] :
    GradedLieSupermodule R ℒ (parityShift ℳ) where
  act := GradedLieSupermodule.act ℒ ℳ
  act_mem_grading {i j x m} hx hm := by
    rw [mem_parityShift_iff, add_assoc]
    exact GradedLieSupermodule.act_mem_grading hx ((mem_parityShift_iff ℳ).mp hm)
  act_bracket {i j x y} m hx hy := GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hx hy

@[simp, grind =] theorem shiftGrading_act [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    (p₀ : ZMod 2) (x : L) (m : M) :
    GradedLieSupermodule.act ℒ (shiftGrading ℳ p₀) x m = GradedLieSupermodule.act ℒ ℳ x m := (rfl)

@[simp, grind =] theorem parityShift_act [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    (x : L) (m : M) :
    GradedLieSupermodule.act ℒ (parityShift ℳ) x m = GradedLieSupermodule.act ℒ ℳ x m := (rfl)

end ParityShift

section HomAndEquiv

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M N Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
variable (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition 𝒩] [GradedLieSupermodule R ℒ 𝒩]
variable (𝒬 : ZMod 2 → Submodule R Q) [DirectSum.Decomposition 𝒬] [GradedLieSupermodule R ℒ 𝒬]

/-- Degree-`0` (parity-preserving) `R`-linear `L`-equivariant homomorphism of graded Lie
supermodules. -/
structure LieSupermoduleHom extends M →ₗ[R] N where
  /-- Parity preservation: maps `ℳ i` into `𝒩 i`. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃m : M⦄, m ∈ ℳ i → toLinearMap m ∈ 𝒩 i
  /-- Equivariance for the Lie superalgebra action. -/
  map_act' : ∀ (x : L) (m : M),
    toLinearMap (GradedLieSupermodule.act ℒ ℳ x m) = GradedLieSupermodule.act ℒ 𝒩 x (toLinearMap m)

/-- Degree-`0` (parity-preserving) `R`-linear `L`-equivariant isomorphism of graded Lie
supermodules. -/
structure LieSupermoduleEquiv extends M ≃ₗ[R] N where
  /-- Parity preservation: maps `ℳ i` into `𝒩 i`. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃m : M⦄, m ∈ ℳ i → toLinearEquiv m ∈ 𝒩 i
  /-- Equivariance for the Lie superalgebra action. -/
  map_act' : ∀ (x : L) (m : M),
    toLinearEquiv (GradedLieSupermodule.act ℒ ℳ x m) =
      GradedLieSupermodule.act ℒ 𝒩 x (toLinearEquiv m)

namespace LieSupermoduleHom

instance instFunLike : FunLike (LieSupermoduleHom ℒ ℳ 𝒩) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (LieSupermoduleHom ℒ ℳ 𝒩) R M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[ext] theorem ext {f g : LieSupermoduleHom ℒ ℳ 𝒩} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

variable {ℒ ℳ 𝒩 𝒬}

theorem map_mem (f : LieSupermoduleHom ℒ ℳ 𝒩) {i : ZMod 2} {m : M} (hm : m ∈ ℳ i) :
    f m ∈ 𝒩 i := f.map_mem' hm

@[simp, grind =] theorem map_act (f : LieSupermoduleHom ℒ ℳ 𝒩) (x : L) (m : M) :
    f (GradedLieSupermodule.act ℒ ℳ x m) = GradedLieSupermodule.act ℒ 𝒩 x (f m) := f.map_act' x m

theorem map_proj (f : LieSupermoduleHom ℒ ℳ 𝒩) (i : ZMod 2) (m : M) :
    f (proj ℳ i m) = proj 𝒩 i (f m) := by
  have hsum : f (proj ℳ 0 m) + f (proj ℳ 1 m) = f m := by rw [← map_add, proj_zero_add_proj_one]
  rw [← hsum]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact (proj_zero_add_of_mem 𝒩 (f.map_mem (proj_mem ℳ 0 m))
      (f.map_mem (proj_mem ℳ 1 m))).symm
  · exact (proj_one_add_of_mem 𝒩 (f.map_mem (proj_mem ℳ 0 m))
      (f.map_mem (proj_mem ℳ 1 m))).symm

/-- Identity morphism on a graded Lie supermodule. -/
def id : LieSupermoduleHom ℒ ℳ ℳ where
  __ := LinearMap.id
  map_mem' _ _ hm := hm
  map_act' _ _ := rfl

@[simp, grind =] theorem id_apply (m : M) : (id : LieSupermoduleHom ℒ ℳ ℳ) m = m := (rfl)

/-- Composition of graded Lie supermodule homomorphisms. -/
def comp (g : LieSupermoduleHom ℒ 𝒩 𝒬) (f : LieSupermoduleHom ℒ ℳ 𝒩) :
    LieSupermoduleHom ℒ ℳ 𝒬 where
  __ := g.toLinearMap.comp f.toLinearMap
  map_mem' _ _ hm := g.map_mem (f.map_mem hm)
  map_act' x m := by
    change g (f (GradedLieSupermodule.act ℒ ℳ x m)) = GradedLieSupermodule.act ℒ 𝒬 x (g (f m)); simp

@[simp, grind =] theorem comp_apply (g : LieSupermoduleHom ℒ 𝒩 𝒬) (f : LieSupermoduleHom ℒ ℳ 𝒩)
    (m : M) : (g.comp f) m = g (f m) := (rfl)

/-- The kernel of a `LieSupermoduleHom` is a graded Lie super-submodule. -/
theorem isLieSuperSubmodule_ker (f : LieSupermoduleHom ℒ ℳ 𝒩) :
    IsLieSuperSubmodule ℒ ℳ (LinearMap.ker f.toLinearMap) :=
  ⟨fun i m hm ↦ by
    rw [LinearMap.mem_ker] at hm ⊢
    change f (proj ℳ i m) = 0
    rw [f.map_proj, show f m = 0 from hm, map_zero],
   fun x m hm ↦ by
    rw [LinearMap.mem_ker] at hm ⊢
    change f (GradedLieSupermodule.act ℒ ℳ x m) = 0
    rw [f.map_act, show f m = 0 from hm, map_zero]⟩

/-- The range of a `LieSupermoduleHom` is a graded Lie super-submodule. -/
theorem isLieSuperSubmodule_range (f : LieSupermoduleHom ℒ ℳ 𝒩) :
    IsLieSuperSubmodule ℒ 𝒩 (LinearMap.range f.toLinearMap) :=
  ⟨fun i _ ⟨m, hm⟩ ↦ ⟨proj ℳ i m, by
     change f (proj ℳ i m) = proj 𝒩 i _; rw [f.map_proj, ← hm]; rfl⟩,
   fun x _ ⟨m, hm⟩ ↦ ⟨GradedLieSupermodule.act ℒ ℳ x m, by
     change f (GradedLieSupermodule.act ℒ ℳ x m) = _; rw [f.map_act, ← hm]; rfl⟩⟩

/-- The image of a graded Lie super-submodule under a `LieSupermoduleHom` is one. -/
theorem isLieSuperSubmodule_map (f : LieSupermoduleHom ℒ ℳ 𝒩) {P : Submodule R M}
    (hP : IsLieSuperSubmodule ℒ ℳ P) :
    IsLieSuperSubmodule ℒ 𝒩 (P.map f.toLinearMap) :=
  ⟨fun i _ ⟨m, hm, hfm⟩ ↦ ⟨proj ℳ i m, hP.1 i m hm, by
     change f (proj ℳ i m) = proj 𝒩 i _; rw [f.map_proj, ← hfm]; rfl⟩,
   fun x _ ⟨m, hm, hfm⟩ ↦ ⟨GradedLieSupermodule.act ℒ ℳ x m, hP.2 x m hm, by
     change f (GradedLieSupermodule.act ℒ ℳ x m) = _; rw [f.map_act, ← hfm]; rfl⟩⟩

end LieSupermoduleHom

namespace LieSupermoduleEquiv

instance instEquivLike : EquivLike (LieSupermoduleEquiv ℒ ℳ 𝒩) M N where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance instLinearEquivClass : LinearEquivClass (LieSupermoduleEquiv ℒ ℳ 𝒩) R M N where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[ext] theorem ext {e₁ e₂ : LieSupermoduleEquiv ℒ ℳ 𝒩} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable {ℒ ℳ 𝒩 𝒬}

theorem map_mem (e : LieSupermoduleEquiv ℒ ℳ 𝒩) {i : ZMod 2} {m : M} (hm : m ∈ ℳ i) :
    e m ∈ 𝒩 i := e.map_mem' hm

@[simp, grind =] theorem map_act (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (x : L) (m : M) :
    e (GradedLieSupermodule.act ℒ ℳ x m) = GradedLieSupermodule.act ℒ 𝒩 x (e m) := e.map_act' x m

/-- View a `LieSupermoduleEquiv` as a `LieSupermoduleHom`. -/
def toLieSupermoduleHom (e : LieSupermoduleEquiv ℒ ℳ 𝒩) : LieSupermoduleHom ℒ ℳ 𝒩 where
  __ := e.toLinearEquiv.toLinearMap
  map_mem' := e.map_mem'
  map_act' := e.map_act'

/-- Identity equivalence on a graded Lie supermodule. -/
def refl : LieSupermoduleEquiv ℒ ℳ ℳ where
  __ := LinearEquiv.refl R M
  map_mem' _ _ hm := hm
  map_act' _ _ := rfl

@[simp, grind =] theorem refl_apply (m : M) : (refl : LieSupermoduleEquiv ℒ ℳ ℳ) m = m := (rfl)

/-- Inverse of a graded Lie supermodule equivalence. -/
def symm (e : LieSupermoduleEquiv ℒ ℳ 𝒩) : LieSupermoduleEquiv ℒ 𝒩 ℳ where
  __ := e.toLinearEquiv.symm
  map_mem' {i n} hn := by
    let x := e.toLinearEquiv.symm n
    have hproj : proj ℳ i x = x := e.toLinearEquiv.injective <| by
      change e.toLieSupermoduleHom (proj ℳ i x) = e.toLinearEquiv (e.toLinearEquiv.symm n)
      rw [e.toLieSupermoduleHom.map_proj,
        show e.toLieSupermoduleHom x = n from e.toLinearEquiv.apply_symm_apply n,
        proj_of_mem_same 𝒩 hn, e.toLinearEquiv.apply_symm_apply n]
    change x ∈ ℳ i
    rw [← hproj]
    exact proj_mem ℳ i x
  map_act' x n := e.toLinearEquiv.injective <| by
    change e.toLinearEquiv (e.toLinearEquiv.symm (GradedLieSupermodule.act ℒ 𝒩 x n)) =
      e.toLinearEquiv (GradedLieSupermodule.act ℒ ℳ x (e.toLinearEquiv.symm n))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_act', e.toLinearEquiv.apply_symm_apply]

@[simp, grind =] theorem symm_apply_apply (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (m : M) :
    e.symm (e m) = m := e.toLinearEquiv.symm_apply_apply m

@[simp, grind =] theorem apply_symm_apply (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (n : N) :
    e (e.symm n) = n := e.toLinearEquiv.apply_symm_apply n

/-- Composition of graded Lie supermodule equivalences. -/
def trans (e₁ : LieSupermoduleEquiv ℒ ℳ 𝒩) (e₂ : LieSupermoduleEquiv ℒ 𝒩 𝒬) :
    LieSupermoduleEquiv ℒ ℳ 𝒬 where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem' _ _ hm := e₂.map_mem (e₁.map_mem hm)
  map_act' x m := by
    change e₂ (e₁ (GradedLieSupermodule.act ℒ ℳ x m)) = GradedLieSupermodule.act ℒ 𝒬 x (e₂ (e₁ m))
    rw [e₁.map_act, e₂.map_act]

@[simp, grind =] theorem trans_apply (e₁ : LieSupermoduleEquiv ℒ ℳ 𝒩)
    (e₂ : LieSupermoduleEquiv ℒ 𝒩 𝒬) (m : M) : (e₁.trans e₂) m = e₂ (e₁ m) := (rfl)

/-- Promote a bijective `LieSupermoduleHom` to a `LieSupermoduleEquiv`. -/
noncomputable def ofBijective (f : LieSupermoduleHom ℒ ℳ 𝒩) (hf : Function.Bijective f) :
    LieSupermoduleEquiv ℒ ℳ 𝒩 where
  __ := LinearEquiv.ofBijective f.toLinearMap hf
  map_mem' := f.map_mem'
  map_act' := f.map_act'

@[simp, grind =] theorem ofBijective_apply (f : LieSupermoduleHom ℒ ℳ 𝒩)
    (hf : Function.Bijective f) (m : M) : ofBijective f hf m = f m := (rfl)

end LieSupermoduleEquiv

end HomAndEquiv

section EnvelopingDictionary

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

section LiftToEnveloping

variable {M : Type*} [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]

/-- Universal enveloping algebra representation `U(L) →ₐ[R] End_R(M)` attached to any graded Lie
supermodule `(M, ℳ)`. -/
def envelopingAct : EnvelopingSuperalgebra R ℒ →ₐ[R] Module.End R M :=
  envelopingLiftAlgHom R ℒ (GradedLieSupermodule.act ℒ ℳ) fun {i j x y} hx hy ↦
    LinearMap.ext fun m ↦ by
      rw [supercommutator_linearMap_apply,
        GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hx hy]

theorem envelopingAct_def :
    envelopingAct ℒ ℳ = envelopingLiftAlgHom R ℒ (GradedLieSupermodule.act ℒ ℳ)
      (fun {i j x y} hx hy ↦ LinearMap.ext fun m ↦ by
        rw [supercommutator_linearMap_apply,
          GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hx hy]) := (rfl)

@[simp, grind =] theorem envelopingAct_ι (x : L) (m : M) :
    envelopingAct ℒ ℳ (envelopingι R ℒ x) m = GradedLieSupermodule.act ℒ ℳ x m := by
  rw [envelopingAct_def, envelopingLiftAlgHom_ι]

theorem envelopingAct_mem_grading {i j : ZMod 2} {u : EnvelopingSuperalgebra R ℒ} {m : M}
    (hu : u ∈ envelopingSuperGrading R ℒ i) (hm : m ∈ ℳ j) :
    envelopingAct ℒ ℳ u m ∈ ℳ (i + j) := by
  rw [envelopingSuperGrading_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    have hlist : ∀ t : List (Σ k : ZMod 2, ↥(ℒ k)),
        envelopingAct ℒ ℳ (t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod m ∈
          ℳ ((t.map Sigma.fst).sum + j) := fun t ↦ by
      induction t with
      | nil => simpa using hm
      | cons z t ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, mul_apply_eq_comp,
          envelopingAct_ι, add_assoc]
        exact GradedLieSupermodule.act_mem_grading z.2.2 ih
    exact hl ▸ hlist l
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r _ _ ha =>
    change envelopingAct ℒ ℳ (r • _) m ∈ ℳ (i + j)
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

theorem envelopingAct_mem_of_act_mem {N : Submodule R M}
    (hN : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N)
    (u : EnvelopingSuperalgebra R ℒ) {m : M} (hm : m ∈ N) :
    envelopingAct ℒ ℳ u m ∈ N := by
  induction u using enveloping_induction R ℒ generalizing m with
  | algebraMap r => rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact N.smul_mem r hm
  | ι x => rw [envelopingAct_ι]; exact hN x m hm
  | add _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha hm) (hb hm)
  | mul _ _ ha hb => rw [map_mul, mul_apply_eq_comp]; exact ha (hb hm)

/-- The `U(L)`-orbit submodule `{envelopingAct ℒ ℳ u v | u ∈ U(L)}` generated by `v : M`. -/
def envelopingOrbit (v : M) : Submodule R M :=
  LinearMap.range ((LinearMap.applyₗ v).comp (envelopingAct ℒ ℳ).toLinearMap)

theorem mem_envelopingOrbit_iff {v m : M} :
    m ∈ envelopingOrbit ℒ ℳ v ↔ ∃ u : EnvelopingSuperalgebra R ℒ, envelopingAct ℒ ℳ u v = m :=
  Iff.rfl

theorem mem_envelopingOrbit_self (v : M) : v ∈ envelopingOrbit ℒ ℳ v :=
  ⟨1, by simp⟩

theorem envelopingOrbit_le_of_act_mem {v : M} {N : Submodule R M} (hv : v ∈ N)
    (hN : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N) :
    envelopingOrbit ℒ ℳ v ≤ N := by
  rintro _ ⟨u, rfl⟩; exact envelopingAct_mem_of_act_mem ℒ ℳ hN u hv

theorem isLieSuperSubmodule_envelopingOrbit {p₀ : ZMod 2} {v : M} (hv : v ∈ ℳ p₀) :
    IsLieSuperSubmodule ℒ ℳ (envelopingOrbit ℒ ℳ v) := by
  refine ⟨fun i _ ⟨u, hu⟩ ↦ ?_, fun x _ ⟨u, hu⟩ ↦ ?_⟩
  · have hsum : envelopingAct ℒ ℳ (proj (envelopingSuperGrading R ℒ) 0 u) v +
        envelopingAct ℒ ℳ (proj (envelopingSuperGrading R ℒ) 1 u) v =
        envelopingAct ℒ ℳ u v := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one]
    have h0 : envelopingAct ℒ ℳ (proj (envelopingSuperGrading R ℒ) 0 u) v ∈ ℳ p₀ := by
      simpa only [zero_add] using
        envelopingAct_mem_grading ℒ ℳ (proj_mem (envelopingSuperGrading R ℒ) 0 u) hv
    have h1 : envelopingAct ℒ ℳ (proj (envelopingSuperGrading R ℒ) 1 u) v ∈ ℳ (1 + p₀) :=
      envelopingAct_mem_grading ℒ ℳ (proj_mem (envelopingSuperGrading R ℒ) 1 u) hv
    rw [← hu, mem_envelopingOrbit_iff]
    change ∃ w, envelopingAct ℒ ℳ w v = proj ℳ i (envelopingAct ℒ ℳ u v)
    rcases eq_zero_or_eq_one p₀ with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl
    · exact ⟨_, (hsum ▸ proj_zero_add_of_mem ℳ h0 h1).symm⟩
    · exact ⟨_, (hsum ▸ proj_one_add_of_mem ℳ h0 h1).symm⟩
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
      rw [add_comm] at hsum
      exact ⟨_, (hsum ▸ proj_zero_add_of_mem ℳ h1 h0).symm⟩
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
      rw [add_comm] at hsum
      exact ⟨_, (hsum ▸ proj_one_add_of_mem ℳ h1 h0).symm⟩
  · rw [← hu, mem_envelopingOrbit_iff]
    exact ⟨envelopingι R ℒ x * u, by simp⟩

end LiftToEnveloping

/-- The regular graded Lie supermodule structure on `EnvelopingSuperalgebra R ℒ` via left
multiplication by `envelopingι R ℒ`. -/
instance instLieSupermoduleEnvelopingSuperGrading :
    GradedLieSupermodule R ℒ (envelopingSuperGrading R ℒ) where
  act := LinearMap.mk₂ R (fun x u ↦ envelopingι R ℒ x * u)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
  act_mem_grading {i j x u} hx hu := SetLike.mul_mem_graded (envelopingι_mem R ℒ hx) hu
  act_bracket {i j x y} u hx hy := by
    change envelopingι R ℒ (bracket ℒ x y) * u =
      envelopingι R ℒ x * (envelopingι R ℒ y * u) -
        koszulSign i j • (envelopingι R ℒ y * (envelopingι R ℒ x * u))
    rw [← envelopingι_supercommutator R ℒ hx hy, sub_mul, mul_assoc]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, mul_assoc]

@[simp, grind =] theorem envelopingSuperGrading_act_apply (x : L)
    (u : EnvelopingSuperalgebra R ℒ) :
    GradedLieSupermodule.act ℒ (envelopingSuperGrading R ℒ) x u = envelopingι R ℒ x * u := (rfl)

/-- Any left ideal `I` of `U(L)` that is graded as an `R`-submodule is a graded Lie
super-submodule of `(U(L), envelopingSuperGrading R ℒ)`, so `U(L) ⧸ I` inherits a
`GradedLieSupermodule`. -/
theorem isLieSuperSubmodule_of_graded_leftIdeal
    (I : Submodule (EnvelopingSuperalgebra R ℒ) (EnvelopingSuperalgebra R ℒ))
    (hI : IsGradedSubmodule (envelopingSuperGrading R ℒ) (I.restrictScalars R)) :
    IsLieSuperSubmodule ℒ (envelopingSuperGrading R ℒ) (I.restrictScalars R) :=
  ⟨hI, fun x _ hm ↦ I.smul_mem (envelopingι R ℒ x) hm⟩

end EnvelopingDictionary

section MapEnvelopingAct

/-- Any `LieSupermoduleHom` commutes with the enveloping algebra representation. -/
theorem LieSupermoduleHom.map_envelopingAct {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule R ℒ ℳ] {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition 𝒩]
    [GradedLieSupermodule R ℒ 𝒩] (f : LieSupermoduleHom ℒ ℳ 𝒩)
    (u : EnvelopingSuperalgebra R ℒ) (m : M) :
    f (envelopingAct ℒ ℳ u m) = envelopingAct ℒ 𝒩 u (f m) := by
  induction u using enveloping_induction R ℒ generalizing m with
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | ι x => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul _ _ ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

end MapEnvelopingAct

/-! ### 2. Super triangular decomposition and character-extended Borel -/

/-- A super triangular decomposition `(H, nNeg, nPos)` of a Lie superalgebra `(L, ℒ)` over a
commutative ring `R`, with purely even abelian Cartan `H`, complementary decomposition
`L = nNeg ⊕ (H ⊔ nPos)`, and regular Cartan grading element `gradingElem : ↥H` grading `nNeg`
by strictly negative integers. -/
structure SuperTriangularDecomposition (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] where
  /-- Cartan subalgebra `H ≤ L`. -/
  H : Submodule R L
  /-- Negative nilradical `N⁻ ≤ L`. -/
  nNeg : Submodule R L
  /-- Positive nilradical `N⁺ ≤ L`. -/
  nPos : Submodule R L
  /-- The Cartan subalgebra is purely even: `H ≤ ℒ 0`. -/
  H_even : H ≤ ℒ 0
  /-- The Cartan subalgebra is abelian: `[H, H] = 0`. -/
  H_abelian : IsAbelianSubalgebra ℒ H
  /-- `N⁻` is a graded submodule. -/
  nNeg_graded : IsGradedSubmodule ℒ nNeg
  /-- `N⁻` is closed under the superbracket. -/
  nNeg_sub : ∀ x ∈ nNeg, ∀ y ∈ nNeg, bracket ℒ x y ∈ nNeg
  /-- `N⁺` is a graded submodule. -/
  nPos_graded : IsGradedSubmodule ℒ nPos
  /-- `N⁺` is closed under the superbracket. -/
  nPos_sub : ∀ x ∈ nPos, ∀ y ∈ nPos, bracket ℒ x y ∈ nPos
  /-- `H` normalizes `N⁺`: `[H, N⁺] ≤ N⁺`. -/
  borel_mul : ∀ x ∈ H, ∀ y ∈ nPos, bracket ℒ x y ∈ nPos
  /-- `H` and `N⁺` meet trivially. -/
  H_inf_nPos : H ⊓ nPos = ⊥
  /-- Complementary decomposition `L = N⁻ ⊕ (H ⊔ N⁺)`. -/
  isCompl : IsCompl nNeg (H ⊔ nPos)
  /-- Regular Cartan grading element `h₀ ∈ H`. -/
  gradingElem : ↥H
  /-- `N⁻` lies in the sum of strictly negative integer `ad(h₀)`-eigenspaces. -/
  nNeg_graded_by_elem :
    nNeg ≤ ⨆ n : ℕ+, Module.End.eigenspace (bracket ℒ (gradingElem : L)) (-((n : ℕ) : R))

namespace SuperTriangularDecomposition

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable (D : SuperTriangularDecomposition R L ℒ)

/-- The positive Borel subalgebra `B⁺ := H ⊔ N⁺`. -/
def borelSubmodule : Submodule R L := D.H ⊔ D.nPos

theorem borelSubmodule_def : D.borelSubmodule = D.H ⊔ D.nPos := (rfl)

theorem mem_borelSubmodule_of_H {x : L} (hx : x ∈ D.H) : x ∈ D.borelSubmodule :=
  Submodule.mem_sup_left hx

theorem mem_borelSubmodule_of_nPos {x : L} (hx : x ∈ D.nPos) : x ∈ D.borelSubmodule :=
  Submodule.mem_sup_right hx

theorem H_graded : IsGradedSubmodule ℒ D.H := fun i x hx ↦ by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ (D.H_even hx)]; exact hx
  · rw [proj_of_mem_ne ℒ (D.H_even hx) (by decide : (0 : ZMod 2) ≠ 1)]; exact zero_mem _

theorem borel_graded : IsGradedSubmodule ℒ D.borelSubmodule := fun i x hx ↦ by
  rw [borelSubmodule_def, Submodule.mem_sup] at hx
  obtain ⟨h, hh, n, hn, rfl⟩ := hx
  rw [map_add, borelSubmodule_def]
  exact Submodule.add_mem_sup (D.H_graded i h hh) (D.nPos_graded i n hn)

theorem borel_bracket_mem_nPos {x y : L} (hx : x ∈ D.borelSubmodule) (hy : y ∈ D.borelSubmodule) :
    bracket ℒ x y ∈ D.nPos := by
  rw [borelSubmodule_def, Submodule.mem_sup] at hx hy
  obtain ⟨h₁, hh₁, n₁, hn₁, rfl⟩ := hx
  obtain ⟨h₂, hh₂, n₂, hn₂, rfl⟩ := hy
  have h11 : bracket ℒ h₁ h₂ = 0 := D.H_abelian h₁ hh₁ h₂ hh₂
  have h21 : bracket ℒ n₁ h₂ ∈ D.nPos := by
    rw [bracket_skew_of_mem_zero_right ℒ n₁ (D.H_even hh₂)]
    exact neg_mem (D.borel_mul h₂ hh₂ n₁ hn₁)
  have hsum : bracket ℒ (h₁ + n₁) (h₂ + n₂) =
      bracket ℒ h₁ n₂ + (bracket ℒ n₁ h₂ + bracket ℒ n₁ n₂) := by
    simp only [map_add, LinearMap.add_apply, h11, zero_add]; abel
  rw [hsum]
  exact add_mem (D.borel_mul h₁ hh₁ n₂ hn₂) (add_mem h21 (D.nPos_sub n₁ hn₁ n₂ hn₂))

theorem borel_sub : ∀ x ∈ D.borelSubmodule, ∀ y ∈ D.borelSubmodule,
    bracket ℒ x y ∈ D.borelSubmodule :=
  fun _ hx _ hy ↦ D.mem_borelSubmodule_of_nPos (D.borel_bracket_mem_nPos hx hy)

private lemma isCompl_H_nPos_in_borel :
    IsCompl (D.H.comap D.borelSubmodule.subtype) (D.nPos.comap D.borelSubmodule.subtype) := by
  refine ⟨disjoint_iff_inf_le.mpr fun z ⟨hzH, hzN⟩ ↦ Subtype.ext ?_,
    codisjoint_iff_le_sup.mpr fun z _ ↦ ?_⟩
  · have hz : (z : L) ∈ D.H ⊓ D.nPos := ⟨hzH, hzN⟩
    rwa [D.H_inf_nPos, Submodule.mem_bot] at hz
  · obtain ⟨h, hh, n, hn, hhn⟩ := Submodule.mem_sup.mp (show (z : L) ∈ D.H ⊔ D.nPos from z.2)
    exact Submodule.mem_sup.mpr ⟨⟨h, D.mem_borelSubmodule_of_H hh⟩, hh,
      ⟨n, D.mem_borelSubmodule_of_nPos hn⟩, hn, Subtype.ext hhn⟩

/-- Extend a Cartan functional `lam : ↥D.H →ₗ[R] R` to a character `↥D.borelSubmodule →ₗ[R] R`
vanishing on `nPos`, on odd elements, and on `[B⁺, B⁺]`. -/
noncomputable def borelChar (lam : ↥D.H →ₗ[R] R) : ↥D.borelSubmodule →ₗ[R] R :=
  let projH := Submodule.projectionOnto _ _ D.isCompl_H_nPos_in_borel
  let toH : ↥(D.H.comap D.borelSubmodule.subtype) →ₗ[R] ↥D.H :=
    { toFun := fun z ↦ ⟨(z : L), z.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  lam.comp (toH.comp projH)

@[simp, grind =] theorem borelChar_apply_H (lam : ↥D.H →ₗ[R] R) (h : ↥D.H) :
    D.borelChar lam ⟨(h : L), D.mem_borelSubmodule_of_H h.2⟩ = lam h := by
  dsimp only [borelChar, LinearMap.comp_apply]
  rw [Submodule.projectionOnto_apply_left D.isCompl_H_nPos_in_borel
    ⟨⟨(h : L), D.mem_borelSubmodule_of_H h.2⟩, h.2⟩]; rfl

@[simp, grind =] theorem borelChar_apply_nPos (lam : ↥D.H →ₗ[R] R) {n : L} (hn : n ∈ D.nPos) :
    D.borelChar lam ⟨n, D.mem_borelSubmodule_of_nPos hn⟩ = 0 := by
  dsimp only [borelChar, LinearMap.comp_apply]
  rw [Submodule.projectionOnto_apply_right D.isCompl_H_nPos_in_borel
    ⟨⟨n, D.mem_borelSubmodule_of_nPos hn⟩, hn⟩, map_zero, map_zero]

theorem borelChar_eq_zero_of_mem_one (lam : ↥D.H →ₗ[R] R) (z : ↥D.borelSubmodule)
    (hz1 : (z : L) ∈ ℒ 1) : D.borelChar lam z = 0 := by
  obtain ⟨h, hh, n, hn, hhn⟩ := Submodule.mem_sup.mp (show (z : L) ∈ D.H ⊔ D.nPos from z.2)
  have h1 : (z : L) = proj ℒ 1 n := by
    calc (z : L) = proj ℒ 1 (z : L) := (proj_of_mem_same ℒ hz1).symm
      _ = proj ℒ 1 h + proj ℒ 1 n := by rw [← hhn, map_add]
      _ = proj ℒ 1 n := by
          rw [proj_of_mem_ne ℒ (D.H_even hh) (by decide : (0 : ZMod 2) ≠ 1), zero_add]
  have hzN : (z : L) ∈ D.nPos := h1 ▸ D.nPos_graded 1 n hn
  have hsub : z = ⟨(z : L), D.mem_borelSubmodule_of_nPos hzN⟩ := Subtype.ext rfl
  rw [hsub, D.borelChar_apply_nPos lam hzN]

theorem borelChar_bracket (lam : ↥D.H →ₗ[R] R) (z₁ z₂ : ↥D.borelSubmodule) :
    D.borelChar lam ⟨bracket ℒ (z₁ : L) (z₂ : L), D.borel_sub _ z₁.2 _ z₂.2⟩ = 0 :=
  D.borelChar_apply_nPos lam (D.borel_bracket_mem_nPos z₁.2 z₂.2)

end SuperTriangularDecomposition

/-! ### 3. Highest-weight vectors and super Verma modules -/

section HighestWeightVector

variable {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- A vector `v` in a graded Lie supermodule `(M, ℳ)` is a highest-weight supervector of weight
`lam` and parity `p₀` if `v ≠ 0`, `v ∈ ℳ p₀`, `H` acts by `lam`, and `N⁺` annihilates `v`. -/
structure IsHighestWeightSuperVector (D : SuperTriangularDecomposition K L ℒ)
    {M : Type*} [AddCommGroup M] [Module K M] (ℳ : ZMod 2 → Submodule K M)
    [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (v : M) : Prop where
  /-- Nonzero vector. -/
  ne_zero : v ≠ 0
  /-- Homogeneous of parity `p₀`. -/
  mem_grading : v ∈ ℳ p₀
  /-- Cartan subalgebra acts by the weight `lam`. -/
  act_H : ∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) v = lam h • v
  /-- Positive nilradical annihilates `v`. -/
  act_nPos : ∀ n ∈ D.nPos, GradedLieSupermodule.act ℒ ℳ n v = 0

@[simp, grind =] theorem isHighestWeightSuperVector_iff
    (D : SuperTriangularDecomposition K L ℒ)
    {M : Type*} [AddCommGroup M] [Module K M] (ℳ : ZMod 2 → Submodule K M)
    [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (v : M) :
    IsHighestWeightSuperVector D ℳ lam p₀ v ↔
      v ≠ 0 ∧ v ∈ ℳ p₀ ∧ (∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) v = lam h • v) ∧
        ∀ n ∈ D.nPos, GradedLieSupermodule.act ℒ ℳ n v = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsHighestWeightSuperVector.map {D : SuperTriangularDecomposition K L ℒ}
    {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ℳ : ZMod 2 → Submodule K M} [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) (f : LieSupermoduleHom ℒ ℳ 𝒩)
    (hfv : f v ≠ 0) : IsHighestWeightSuperVector D 𝒩 lam p₀ (f v) :=
  ⟨hfv, f.map_mem hv.mem_grading, fun h ↦ by rw [← f.map_act, hv.act_H h, map_smul],
   fun n hn ↦ by rw [← f.map_act, hv.act_nPos n hn, map_zero]⟩

theorem IsHighestWeightSuperVector.congr {D : SuperTriangularDecomposition K L ℒ}
    {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ℳ : ZMod 2 → Submodule K M} [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) (e : LieSupermoduleEquiv ℒ ℳ 𝒩) :
    IsHighestWeightSuperVector D 𝒩 lam p₀ (e v) :=
  hv.map e.toLieSupermoduleHom ((map_ne_zero_iff e e.toLinearEquiv.injective).mpr hv.ne_zero)

end HighestWeightVector

section VermaAndHighestWeight

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)

/-- The character-induced left ideal defining the Verma module of weight `lam`. -/
noncomputable def superVermaIdeal (lam : ↥D.H →ₗ[K] K) :
    Submodule (EnvelopingSuperalgebra K ℒ) (EnvelopingSuperalgebra K ℒ) :=
  inducedCharacterLeftIdeal K ℒ D.borelSubmodule (D.borelChar lam)

omit [CharZero K] in
theorem superVermaIdeal_def (lam : ↥D.H →ₗ[K] K) :
    superVermaIdeal D lam =
      inducedCharacterLeftIdeal K ℒ D.borelSubmodule (D.borelChar lam) := (rfl)

omit [CharZero K] in
theorem isGradedSubmodule_superVermaIdeal (lam : ↥D.H →ₗ[K] K) :
    IsGradedSubmodule (envelopingSuperGrading K ℒ) ((superVermaIdeal D lam).restrictScalars K) :=
  isGradedSubmodule_inducedCharacterLeftIdeal K ℒ D.borel_graded (D.borelChar lam)
    (D.borelChar_eq_zero_of_mem_one lam)

theorem superVermaIdeal_ne_top (lam : ↥D.H →ₗ[K] K) : superVermaIdeal D lam ≠ ⊤ :=
  inducedCharacterLeftIdeal_ne_top ℒ D.nNeg_graded D.nNeg_sub D.borel_graded D.borel_sub
    D.isCompl (D.borelChar lam) (D.borelChar_eq_zero_of_mem_one lam) (D.borelChar_bracket lam)

/-- The super Verma module `M(lam, p₀) = U(L) / I(B⁺, lam)` with generator parity `p₀`. -/
noncomputable abbrev SuperVermaModule (lam : ↥D.H →ₗ[K] K) (_p₀ : ZMod 2) :=
  EnvelopingSuperalgebra K ℒ ⧸ (superVermaIdeal D lam).restrictScalars K

/-- Canonical `ZMod 2`-grading on `SuperVermaModule D lam p₀` shifted by `p₀`. -/
@[expose] noncomputable def superVermaGrading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    ZMod 2 → Submodule K (SuperVermaModule D lam p₀) :=
  shiftGrading (quotientGrading (envelopingSuperGrading K ℒ)
    ((superVermaIdeal D lam).restrictScalars K)) p₀

omit [CharZero K] in
theorem superVermaGrading_def (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superVermaGrading D lam p₀ = shiftGrading (quotientGrading (envelopingSuperGrading K ℒ)
      ((superVermaIdeal D lam).restrictScalars K)) p₀ := (rfl)

omit [CharZero K] in
noncomputable instance instDecompositionSuperVermaGrading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    DirectSum.Decomposition (superVermaGrading D lam p₀) :=
  let _ := decompositionQuotientGrading (envelopingSuperGrading K ℒ)
    (isGradedSubmodule_superVermaIdeal D lam)
  instDecompositionShiftGrading (quotientGrading (envelopingSuperGrading K ℒ)
    ((superVermaIdeal D lam).restrictScalars K)) p₀

omit [CharZero K] in
noncomputable instance instLieSupermoduleSuperVermaGrading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    GradedLieSupermodule K ℒ (superVermaGrading D lam p₀) :=
  let _ := decompositionQuotientGrading (envelopingSuperGrading K ℒ)
    (isGradedSubmodule_superVermaIdeal D lam)
  let _ := quotientLieSupermodule ℒ (envelopingSuperGrading K ℒ)
    (isLieSuperSubmodule_of_graded_leftIdeal ℒ (superVermaIdeal D lam)
      (isGradedSubmodule_superVermaIdeal D lam))
  instLieSupermoduleShiftGrading ℒ (quotientGrading (envelopingSuperGrading K ℒ)
    ((superVermaIdeal D lam).restrictScalars K)) p₀

/-- Canonical quotient map `U(L) →ₗ[K] SuperVermaModule D lam p₀`. -/
noncomputable def superVermaMk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    EnvelopingSuperalgebra K ℒ →ₗ[K] SuperVermaModule D lam p₀ :=
  ((superVermaIdeal D lam).restrictScalars K).mkQ

omit [CharZero K] in
theorem superVermaMk_surjective (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    Function.Surjective (superVermaMk D lam p₀) :=
  Submodule.Quotient.mk_surjective _

/-- Canonical highest-weight generator `v_{lam, p₀} = [1]` of `SuperVermaModule D lam p₀`. -/
noncomputable def superVermaGenerator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    SuperVermaModule D lam p₀ :=
  superVermaMk D lam p₀ 1

omit [CharZero K] in
theorem superVermaGenerator_def (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superVermaGenerator D lam p₀ = superVermaMk D lam p₀ 1 := (rfl)

omit [CharZero K] in
@[simp, grind =] theorem superVermaMk_eq_zero_iff (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    {u : EnvelopingSuperalgebra K ℒ} :
    superVermaMk D lam p₀ u = 0 ↔ u ∈ superVermaIdeal D lam :=
  Submodule.Quotient.mk_eq_zero _

theorem superVermaGenerator_ne_zero (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superVermaGenerator D lam p₀ ≠ 0 := fun h0 ↦ by
  rw [superVermaGenerator_def, superVermaMk_eq_zero_iff] at h0
  exact superVermaIdeal_ne_top D lam (eq_top_iff.mpr fun u _ ↦ by
    simpa only [smul_eq_mul, mul_one] using (superVermaIdeal D lam).smul_mem u h0)

omit [CharZero K] in
theorem superVermaGenerator_mem_grading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superVermaGenerator D lam p₀ ∈ superVermaGrading D lam p₀ p₀ := by
  rw [superVermaGenerator_def, superVermaGrading_def, mem_shiftGrading_iff, sub_self]
  exact mkQ_mem_quotientGrading_of_mem (envelopingSuperGrading K ℒ) (SetLike.one_mem_graded _)

omit [CharZero K] in
@[simp] theorem superVerma_act_mk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (x : L)
    (u : EnvelopingSuperalgebra K ℒ) :
    GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x (superVermaMk D lam p₀ u) =
      superVermaMk D lam p₀ (envelopingι K ℒ x * u) := (rfl)

omit [CharZero K] in
@[simp, grind =] theorem superVerma_envelopingAct_mk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    (v u : EnvelopingSuperalgebra K ℒ) :
    envelopingAct ℒ (superVermaGrading D lam p₀) v (superVermaMk D lam p₀ u) =
      superVermaMk D lam p₀ (v * u) := by
  induction v using enveloping_induction K ℒ generalizing u with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul]
  | ι x => rw [envelopingAct_ι, superVerma_act_mk]
  | add _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_mul, map_add]
  | mul _ _ ha hb => rw [map_mul, mul_apply_eq_comp, hb, ha, mul_assoc]

omit [CharZero K] in
@[simp, grind =] theorem superVerma_envelopingAct_generator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    (u : EnvelopingSuperalgebra K ℒ) :
    envelopingAct ℒ (superVermaGrading D lam p₀) u (superVermaGenerator D lam p₀) =
      superVermaMk D lam p₀ u := by
  rw [superVermaGenerator_def, superVerma_envelopingAct_mk, mul_one]

omit [CharZero K] in
theorem envelopingOrbit_superVermaGenerator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    envelopingOrbit ℒ (superVermaGrading D lam p₀) (superVermaGenerator D lam p₀) = ⊤ :=
  eq_top_iff.mpr fun m _ ↦ by
    obtain ⟨u, rfl⟩ := superVermaMk_surjective D lam p₀ m
    exact ⟨u, superVerma_envelopingAct_generator D lam p₀ u⟩

theorem superVermaMk_injective_on_envelopingSubalgebra_nNeg (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    {a : ↥(envelopingSubalgebra K ℒ D.nNeg)} (ha : superVermaMk D lam p₀ (a : _) = 0) :
    a = 0 := by
  let e := inducedCharacterLinearEquiv ℒ D.nNeg_graded D.nNeg_sub D.borel_graded D.borel_sub
    (show IsCompl D.nNeg D.borelSubmodule from D.isCompl) (D.borelChar lam)
    (D.borelChar_eq_zero_of_mem_one lam) (D.borelChar_bracket lam)
  apply e.injective
  dsimp only [e]
  rw [inducedCharacterLinearEquiv_apply, map_zero]
  exact ha

theorem isHighestWeightSuperVector_superVermaGenerator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    IsHighestWeightSuperVector D (superVermaGrading D lam p₀) lam p₀
      (superVermaGenerator D lam p₀) := by
  refine ⟨superVermaGenerator_ne_zero D lam p₀, superVermaGenerator_mem_grading D lam p₀,
    fun h ↦ ?_, fun n hn ↦ ?_⟩
  · rw [superVermaGenerator_def, superVerma_act_mk, mul_one]
    have hm := envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal K ℒ
      D.borelSubmodule (D.borelChar lam) ⟨(h : L), D.mem_borelSubmodule_of_H h.2⟩
    rw [D.borelChar_apply_H] at hm
    change superVermaMk D lam p₀ (envelopingι K ℒ (h : L)) =
      lam h • superVermaMk D lam p₀ 1
    rw [← map_smul, ← Algebra.algebraMap_eq_smul_one, superVermaMk, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hm
  · rw [superVermaGenerator_def, superVerma_act_mk, mul_one, superVermaMk_eq_zero_iff,
      superVermaIdeal_def]
    have hm := envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal K ℒ
      D.borelSubmodule (D.borelChar lam) ⟨n, D.mem_borelSubmodule_of_nPos hn⟩
    simpa [D.borelChar_apply_nPos lam hn] using hm

/-- Universal lift out of `SuperVermaModule D lam p₀` determined by any vector satisfying the
highest-weight equations (possibly zero). -/
noncomputable def superVermaLift {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (v : M) (hv_mem : v ∈ ℳ p₀)
    (hvH : ∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) v = lam h • v)
    (hvN : ∀ n ∈ D.nPos, GradedLieSupermodule.act ℒ ℳ n v = 0) :
    LieSupermoduleHom ℒ (superVermaGrading D lam p₀) ℳ :=
  let φ : EnvelopingSuperalgebra K ℒ →ₗ[K] M :=
    (LinearMap.applyₗ v).comp (envelopingAct ℒ ℳ).toLinearMap
  have hker : (superVermaIdeal D lam).restrictScalars K ≤ LinearMap.ker φ := fun s hs ↦ by
    change s ∈ superVermaIdeal D lam at hs
    rw [superVermaIdeal_def, inducedCharacterLeftIdeal_def] at hs
    rw [LinearMap.mem_ker]
    induction hs using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨b, rfl⟩ := hy
      obtain ⟨h, hh, n, hn, hhn⟩ := Submodule.mem_sup.mp (show (b : L) ∈ D.H ⊔ D.nPos from b.2)
      have hchar : D.borelChar lam b = lam ⟨h, hh⟩ := by
        rw [show b = ⟨h, D.mem_borelSubmodule_of_H hh⟩ +
            ⟨n, D.mem_borelSubmodule_of_nPos hn⟩ from Subtype.ext hhn.symm,
          map_add, D.borelChar_apply_H lam ⟨h, hh⟩, D.borelChar_apply_nPos lam hn, add_zero]
      change envelopingAct ℒ ℳ (envelopingι K ℒ (b : L) -
        Algebra.algebraMap K _ (D.borelChar lam b)) v = 0
      rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, envelopingAct_ι,
        Module.algebraMap_end_apply, ← hhn, map_add, LinearMap.add_apply, hvH ⟨h, hh⟩,
        hvN n hn, add_zero, hchar, sub_self]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul u _ _ hs' =>
      change envelopingAct ℒ ℳ (u * _) v = 0
      rw [map_mul, mul_apply_eq_comp, show envelopingAct ℒ ℳ _ v = 0 from hs', map_zero]
  let liftL : SuperVermaModule D lam p₀ →ₗ[K] M :=
    ((superVermaIdeal D lam).restrictScalars K).liftQ φ hker
  { toLinearMap := liftL
    map_mem' := fun {i q} hq ↦ by
      rw [superVermaGrading_def, mem_shiftGrading_iff, quotientGrading_def,
        Submodule.mem_map] at hq
      obtain ⟨u, hu, rfl⟩ := hq
      change φ u ∈ ℳ i
      simpa only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
        sub_add_cancel] using envelopingAct_mem_grading ℒ ℳ hu hv_mem
    map_act' := fun x q ↦ by
      obtain ⟨u, rfl⟩ := superVermaMk_surjective D lam p₀ q
      change liftL (GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x
          (superVermaMk D lam p₀ u)) =
        GradedLieSupermodule.act ℒ ℳ x (liftL (superVermaMk D lam p₀ u))
      rw [superVerma_act_mk]
      simp only [liftL, superVermaMk, Submodule.liftQ_apply, Submodule.mkQ_apply]
      change envelopingAct ℒ ℳ (envelopingι K ℒ x * u) v =
        GradedLieSupermodule.act ℒ ℳ x (envelopingAct ℒ ℳ u v)
      rw [map_mul, mul_apply_eq_comp, envelopingAct_ι] }

omit [CharZero K] in
@[simp, grind =] theorem superVermaLift_apply_mk {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (v : M) (hv_mem : v ∈ ℳ p₀)
    (hvH : ∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) v = lam h • v)
    (hvN : ∀ n ∈ D.nPos, GradedLieSupermodule.act ℒ ℳ n v = 0)
    (u : EnvelopingSuperalgebra K ℒ) :
    superVermaLift D ℳ lam p₀ v hv_mem hvH hvN (superVermaMk D lam p₀ u) =
      envelopingAct ℒ ℳ u v := (rfl)

omit [CharZero K] in
@[simp, grind =] theorem superVermaLift_apply_generator {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (v : M) (hv_mem : v ∈ ℳ p₀)
    (hvH : ∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) v = lam h • v)
    (hvN : ∀ n ∈ D.nPos, GradedLieSupermodule.act ℒ ℳ n v = 0) :
    superVermaLift D ℳ lam p₀ v hv_mem hvH hvN (superVermaGenerator D lam p₀) = v := by
  rw [superVermaGenerator_def, superVermaLift_apply_mk, map_one]; rfl

omit [CharZero K] in
/-- Universal property of `SuperVermaModule`: a unique graded Lie supermodule homomorphism sends
the canonical generator `superVermaGenerator D lam p₀` to any given highest-weight vector `v`. -/
theorem existsUnique_lieSupermoduleHom_of_isHighestWeight
    {M : Type*} [AddCommGroup M] [Module K M] (ℳ : ZMod 2 → Submodule K M)
    [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ] {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2}
    {v : M} (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    ∃! f : LieSupermoduleHom ℒ (superVermaGrading D lam p₀) ℳ,
      f (superVermaGenerator D lam p₀) = v := by
  refine ⟨superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos,
    superVermaLift_apply_generator D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos,
    fun f hf ↦ ?_⟩
  ext q
  obtain ⟨u, rfl⟩ := superVermaMk_surjective D lam p₀ q
  calc f (superVermaMk D lam p₀ u)
      = f (envelopingAct ℒ (superVermaGrading D lam p₀) u (superVermaGenerator D lam p₀)) := by
          rw [superVerma_envelopingAct_generator]
    _ = envelopingAct ℒ ℳ u (f (superVermaGenerator D lam p₀)) := f.map_envelopingAct u _
    _ = envelopingAct ℒ ℳ u v := by rw [hf]
    _ = superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
          (superVermaMk D lam p₀ u) := (superVermaLift_apply_mk ..).symm

end VermaAndHighestWeight

end LieSuperalgebra
