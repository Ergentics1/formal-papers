module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.OrbitStructure
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerElliptic
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerLocus
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite

/-!
# Elliptic Orbit Counts for the Projective Moonshine Group ($X_0(N)^+$)

Exact elliptic-orbit stabilizer classification and cardinality formulas for
`(moonshineGroup N).detOnePSLImage` at squarefree level $N > 0$.

## Main declarations

- `ModularForm.cardStabilizerOnOrbit_mem_of_moonshineGroup`: elliptic stabilizers on $X_0(N)^+$
  have order in $\{2, 3, 4, 6\}$.
- `ModularForm.IsAtkinLehnerOrderTwoOrbit`, `ModularForm.card_atkinLehnerOrderTwoOrbit`.
- `ModularForm.card_orderTwoElliptic_moonshineGroup`,
  `ModularForm.card_orderThreeElliptic_moonshineGroup`,
  `ModularForm.card_orderFourElliptic_moonshineGroup`,
  `ModularForm.card_orderSixElliptic_moonshineGroup`.
- `ModularForm.finsum_ellipticOrbits_moonshineGroup_eq_cards`.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Complex Matrix Matrix.SpecialLinearGroup Real Subgroup UpperHalfPlane
open PaperLib.AutomorphicForm
open scoped MatrixGroups Pointwise TauCeti.ExactDivisor

private lemma glPosToPSL2R_atkinLehnerGL {N e : ℕ} (he : e ∥ N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : TauCeti.IsAtkinLehnerMatrix N e M) :
    glPosToPSL2R ⟨atkinLehnerGL N e M hM he.pos,
        HasDetOne.le_glPos (moonshineGroup N) (atkinLehnerGL_mem_moonshineGroup he M hM)⟩ =
      PaperLib.ModularForm.atkinLehnerMatrixPSL he hM := by
  apply eq_of_smul_eq_smul (α := ℍ); intro z
  rw [UpperHalfPlane.glPosToPSL2R_smul, PaperLib.ModularForm.atkinLehnerMatrixPSL_smul]
  refine UpperHalfPlane.smul_eq_smul_of_coe_eq_smul (c := (Real.sqrt e)⁻¹) ?_ z
  ext i j
  simp [atkinLehnerGL_apply, TauCeti.coe_atkinLehnerGL, div_eq_inv_mul]

private lemma atkinLehnerPSL_eq_atkinLehnerMatrixPSL {N e : ℕ} (he : e ∥ N) :
    PaperLib.ModularForm.atkinLehnerPSL he =
      PaperLib.ModularForm.atkinLehnerMatrixPSL he
        (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he) := by
  apply eq_of_smul_eq_smul (α := ℍ); intro z
  rw [PaperLib.ModularForm.atkinLehnerPSL_smul, PaperLib.ModularForm.atkinLehnerMatrixPSL_smul]

private lemma atkinLehnerMatrixPSL_mem_moonshinePSL {N e : ℕ} (he : e ∥ N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : TauCeti.IsAtkinLehnerMatrix N e M) :
    PaperLib.ModularForm.atkinLehnerMatrixPSL he hM ∈ (moonshineGroup N).detOnePSLImage :=
  Subgroup.mem_detOnePSLImage_iff.mpr
    ⟨atkinLehnerGL N e M hM he.pos, atkinLehnerGL_mem_moonshineGroup he M hM,
      glPosToPSL2R_atkinLehnerGL he M hM⟩

private lemma atkinLehnerPSL_mem_moonshinePSL {N e : ℕ} (he : e ∥ N) :
    PaperLib.ModularForm.atkinLehnerPSL he ∈ (moonshineGroup N).detOnePSLImage := by
  rw [atkinLehnerPSL_eq_atkinLehnerMatrixPSL he]
  exact atkinLehnerMatrixPSL_mem_moonshinePSL he _
    (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he)

private lemma moonshinePSLExactDivisorHom_atkinLehnerMatrixPSL {N e : ℕ} (he : e ∥ N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : TauCeti.IsAtkinLehnerMatrix N e M) :
    moonshinePSLExactDivisorHom N
      ⟨PaperLib.ModularForm.atkinLehnerMatrixPSL he hM,
        atkinLehnerMatrixPSL_mem_moonshinePSL he M hM⟩ = ⟨e, he⟩ := by
  let g : moonshineGroup N := ⟨atkinLehnerGL N e M hM he.pos,
    atkinLehnerGL_mem_moonshineGroup he M hM⟩
  have hsub : (⟨PaperLib.ModularForm.atkinLehnerMatrixPSL he hM,
      atkinLehnerMatrixPSL_mem_moonshinePSL he M hM⟩ : (moonshineGroup N).detOnePSLImage) =
      ⟨glPosToPSL2R ⟨g.1, HasDetOne.le_glPos (moonshineGroup N) g.2⟩,
        Subgroup.mem_detOnePSLImage_iff.mpr ⟨g.1, g.2, rfl⟩⟩ :=
    Subtype.ext (glPosToPSL2R_atkinLehnerGL he M hM).symm
  rw [hsub, moonshinePSLExactDivisorHom_glPosToPSL2R (g := g)]
  exact moonshineExactDivisorHom_atkinLehnerGL he M hM

private lemma moonshinePSLExactDivisorHom_atkinLehnerPSL {N e : ℕ} (he : e ∥ N) :
    moonshinePSLExactDivisorHom N
      ⟨PaperLib.ModularForm.atkinLehnerPSL he, atkinLehnerPSL_mem_moonshinePSL he⟩ = ⟨e, he⟩ := by
  have hsub : (⟨PaperLib.ModularForm.atkinLehnerPSL he, atkinLehnerPSL_mem_moonshinePSL he⟩ :
      (moonshineGroup N).detOnePSLImage) =
      ⟨PaperLib.ModularForm.atkinLehnerMatrixPSL he
          (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he),
        atkinLehnerMatrixPSL_mem_moonshinePSL he _
          (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he)⟩ :=
    Subtype.ext (atkinLehnerPSL_eq_atkinLehnerMatrixPSL he)
  rw [hsub]
  exact moonshinePSLExactDivisorHom_atkinLehnerMatrixPSL he _
    (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he)

private lemma mem_moonshinePSLExactDivisorHom_stabilizer_iff {N : ℕ} (z : ℍ)
    (d : TauCeti.Nat.ExactDivisor N) :
    d ∈ (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N) ↔
      PaperLib.ModularForm.atkinLehnerBiholomorph d.2 (.ofQuotient (Quotient.mk'' z)) =
        .ofQuotient (Quotient.mk'' z) := by
  rw [Subgroup.mem_map, PaperLib.ModularForm.atkinLehnerBiholomorph_ofQuotient_mk]
  constructor
  · rintro ⟨g, hg, hgd⟩
    have hw_mem : PaperLib.ModularForm.atkinLehnerPSL d.2 ∈ (moonshineGroup N).detOnePSLImage :=
      atkinLehnerPSL_mem_moonshinePSL d.2
    let w : (moonshineGroup N).detOnePSLImage := ⟨PaperLib.ModularForm.atkinLehnerPSL d.2, hw_mem⟩
    have hker : w * g⁻¹ ∈ (moonshinePSLExactDivisorHom N).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hgd, moonshinePSLExactDivisorHom_atkinLehnerPSL,
        mul_inv_cancel]
    rw [ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf] at hker
    refine congrArg Subgroup.CompactifiedQuotient.ofQuotient (Quotient.sound' ?_)
    refine MulAction.orbitRel_apply.mpr
      ⟨⟨(w * g⁻¹ : (moonshineGroup N).detOnePSLImage).1, hker⟩, ?_⟩
    change (PaperLib.ModularForm.atkinLehnerPSL d.2 * g.1⁻¹) • z =
      PaperLib.ModularForm.atkinLehnerPSL d.2 • z
    have hgz : g.1 • z = z := hg
    rw [mul_smul]
    have hginv : g.1⁻¹ • z = z := by rw [inv_smul_eq_iff, hgz]
    rw [hginv]
  · intro heq
    have hq : (Quotient.mk'' (PaperLib.ModularForm.atkinLehnerPSL d.2 • z) :
        MulAction.orbitRel.Quotient ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ) =
        Quotient.mk'' z :=
      Subgroup.CompactifiedQuotient.ofQuotient.inj heq
    obtain ⟨⟨δ, hδ⟩, hδz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    have hδz' : δ • z = PaperLib.ModularForm.atkinLehnerPSL d.2 • z := hδz
    have hδw : (δ⁻¹ * PaperLib.ModularForm.atkinLehnerPSL d.2) • z = z := by
      rw [mul_smul, ← hδz', inv_smul_smul]
    let gδ : (moonshineGroup N).detOnePSLImage := ⟨δ, gamma0PSL_le_moonshinePSL N hδ⟩
    let gw : (moonshineGroup N).detOnePSLImage :=
      ⟨PaperLib.ModularForm.atkinLehnerPSL d.2, atkinLehnerPSL_mem_moonshinePSL d.2⟩
    refine ⟨gδ⁻¹ * gw, ?_, ?_⟩
    · change (δ⁻¹ * PaperLib.ModularForm.atkinLehnerPSL d.2) • z = z; exact hδw
    · rw [map_mul, map_inv]
      have hker : moonshinePSLExactDivisorHom N gδ = 1 := by
        rw [← MonoidHom.mem_ker, ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf]
        exact hδ
      rw [hker, inv_one, one_mul, moonshinePSLExactDivisorHom_atkinLehnerPSL]

private lemma map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two {N : ℕ} (hsq : Squarefree N)
    {z : ℍ} (hz : Nat.card (MulAction.stabilizer
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2) :
    Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = if 2 ∣ N then 2 else 1 := by
  classical
  let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
    (moonshinePSLExactDivisorHom N)
  have hmem : ∀ d : TauCeti.Nat.ExactDivisor N, d ∈ H ↔ d = 1 ∨ d.1 = 2 := fun d ↦ by
    by_cases hd1 : d.1 = 1
    · have h1 : d = 1 := TauCeti.Nat.ExactDivisor.ext hd1
      subst h1; simp
    · rw [mem_moonshinePSLExactDivisorHom_stabilizer_iff,
        (PaperLib.ModularForm.atkinLehner_orderTwo_fixed_iff d.2 hd1 hz).1]
      exact ⟨fun h ↦ Or.inr h,
        fun h ↦ h.resolve_left (fun h1 ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h1))⟩
  split_ifs with h2
  · have h2ex : 2 ∥ N := exactDivisor_of_dvd_of_squarefree hsq h2
    let d2 : TauCeti.Nat.ExactDivisor N := ⟨2, h2ex⟩
    have h2ne1 : d2 ≠ 1 := fun h ↦ by
      have := congrArg TauCeti.Nat.ExactDivisor.val h; norm_num at this
    have heq : H ≃ Bool :=
      { toFun := fun ⟨d, _⟩ ↦ decide (d = d2)
        invFun := fun b ↦ if b then ⟨d2, (hmem d2).mpr (Or.inr rfl)⟩ else ⟨1, Subgroup.one_mem _⟩
        left_inv := fun ⟨d, hd⟩ ↦ by
          rcases (hmem d).mp hd with rfl | hd2
          · simp [h2ne1.symm]
          · have hdd2 : d = d2 := TauCeti.Nat.ExactDivisor.ext hd2
            subst hdd2; simp
        right_inv := fun b ↦ by cases b <;> simp [h2ne1.symm] }
    rw [Nat.card_congr heq]; simp
  · have hbot : H = ⊥ := by
      ext d; rw [Subgroup.mem_bot, hmem d]
      exact ⟨fun h ↦ h.resolve_right fun h2d ↦ h2 (h2d ▸ d.2.dvd), Or.inl⟩
    change Nat.card H = 1
    rw [hbot]; simp

private lemma map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three {N : ℕ} (hsq : Squarefree N)
    {z : ℍ} (hz : Nat.card (MulAction.stabilizer
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 3) :
    Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = if 3 ∣ N then 2 else 1 := by
  classical
  let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
    (moonshinePSLExactDivisorHom N)
  have hmem : ∀ d : TauCeti.Nat.ExactDivisor N, d ∈ H ↔ d = 1 ∨ d.1 = 3 := fun d ↦ by
    by_cases hd1 : d.1 = 1
    · have h1 : d = 1 := TauCeti.Nat.ExactDivisor.ext hd1
      subst h1; simp
    · rw [mem_moonshinePSLExactDivisorHom_stabilizer_iff,
        (PaperLib.ModularForm.atkinLehner_orderThree_fixed_iff d.2 hd1 hz).1]
      exact ⟨fun h ↦ Or.inr h,
        fun h ↦ h.resolve_left (fun h1 ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h1))⟩
  split_ifs with h3
  · have h3ex : 3 ∥ N := exactDivisor_of_dvd_of_squarefree hsq h3
    let d3 : TauCeti.Nat.ExactDivisor N := ⟨3, h3ex⟩
    have h3ne1 : d3 ≠ 1 := fun h ↦ by
      have := congrArg TauCeti.Nat.ExactDivisor.val h; norm_num at this
    have heq : H ≃ Bool :=
      { toFun := fun ⟨d, _⟩ ↦ decide (d = d3)
        invFun := fun b ↦ if b then ⟨d3, (hmem d3).mpr (Or.inr rfl)⟩ else ⟨1, Subgroup.one_mem _⟩
        left_inv := fun ⟨d, hd⟩ ↦ by
          rcases (hmem d).mp hd with rfl | hd3
          · simp [h3ne1.symm]
          · have hdd3 : d = d3 := TauCeti.Nat.ExactDivisor.ext hd3
            subst hdd3; simp
        right_inv := fun b ↦ by cases b <;> simp [h3ne1.symm] }
    rw [Nat.card_congr heq]; simp
  · have hbot : H = ⊥ := by
      ext d; rw [Subgroup.mem_bot, hmem d]
      exact ⟨fun h ↦ h.resolve_right fun h3d ↦ h3 (h3d ▸ d.2.dvd), Or.inl⟩
    change Nat.card H = 1
    rw [hbot]; simp

private lemma card_stabilizer_gamma0_cases {N : ℕ} (z : ℍ) :
    Nat.card (MulAction.stabilizer
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 1 ∨
    Nat.card (MulAction.stabilizer
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∨
    Nat.card (MulAction.stabilizer
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 3 := by
  by_cases h1 : Nat.card (MulAction.stabilizer
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 1
  · exact Or.inl h1
  · right
    rcases (CongruenceSubgroup.Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one h1 with
      ⟨_, _, h2⟩ | ⟨_, _, h3⟩
    · exact Or.inl h2
    · exact Or.inr h3

/-- For squarefree $N > 0$, every stabilizer order in `(moonshineGroup N).detOnePSLImage` belongs
to `{1, 2, 3, 4, 6}`. -/
theorem cardStabilizerOnOrbit_mem_of_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) :
    TauCeti.cardStabilizerOnOrbit q ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  have _ := hN
  refine Quotient.inductionOn' q fun z ↦ ?_
  rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq]
  rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2 | h3
  · rw [h1, one_mul]
    have hle := card_map_stabilizer_moonshinePSL_le_two (N := N) z
    have hpos : 0 < Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) := Nat.card_pos
    have h12 : Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = 1 ∨
        Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = 2 := by omega
    rcases h12 with h | h <;> rw [h] <;> simp
  · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2, h2]
    split_ifs <;> simp
  · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3, h3]
    split_ifs <;> simp

/-- An orbit `q` of `(moonshineGroup N).detOnePSLImage` on `ℍ` is an order-$2$ Atkin–Lehner
elliptic orbit attached to the exact divisor `d ∥ N` ($d \ne 1$) if a representative has trivial
$\Gamma_0(N)/\{\pm 1\}$-stabilizer and its `(moonshineGroup N).detOnePSLImage`-stabilizer maps onto
`d` under `moonshinePSLExactDivisorHom N`. -/
def IsAtkinLehnerOrderTwoOrbit (N d : ℕ)
    (q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) : Prop :=
  d ≠ 1 ∧ ∃ (hd : d ∥ N) (z : ℍ), Quotient.mk'' z = q ∧
    Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 1 ∧
    (⟨d, hd⟩ : TauCeti.Nat.ExactDivisor N) ∈
      (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)

private lemma isAtkinLehnerOrderTwoOrbit_mk_iff {N d : ℕ} (hd : d ∥ N) (hd1 : d ≠ 1) (z : ℍ) :
    IsAtkinLehnerOrderTwoOrbit N d (Quotient.mk'' z) ↔
      Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 1 ∧
      PaperLib.ModularForm.atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z)) =
        .ofQuotient (Quotient.mk'' z) := by
  constructor
  · rintro ⟨_, hd', w, hw, hw1, hwd⟩
    have hq : gamma0ToMoonshineOrbit N (Quotient.mk'' w) = Quotient.mk'' z := hw
    rw [card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hq] at hw1
    rw [map_stabilizer_eq_of_gamma0ToMoonshineOrbit_eq hq] at hwd
    exact ⟨hw1, (mem_moonshinePSLExactDivisorHom_stabilizer_iff z ⟨d, hd⟩).mp hwd⟩
  · rintro ⟨hz1, hfix⟩
    exact ⟨hd1, hd, z, rfl, hz1,
      (mem_moonshinePSLExactDivisorHom_stabilizer_iff z ⟨d, hd⟩).mpr hfix⟩

private lemma finite_moonshine_elliptic_card {N m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) :
    Finite { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
      TauCeti.cardStabilizerOnOrbit q = m } := by
  have hfin := (isCofinite_moonshinePSL hN).finite_ellipticOrbits
  have hsub : { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ |
      TauCeti.cardStabilizerOnOrbit q = m } ⊆ (moonshineGroup N).detOnePSLImage.ellipticOrbits := by
    intro q hq
    refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
    change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' z) = m at hz
    rw [Quotient.mk''_eq_mk, Subgroup.quotientMk_mem_ellipticOrbits_iff, TauCeti.mem_freeLocus,
      ← Subgroup.card_eq_one]
    rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
    omega
  exact (hfin.subset hsub).to_subtype

private lemma card_map_stabilizer_eq_two_of_mem_ne_one {N : ℕ} {z : ℍ}
    {d : TauCeti.Nat.ExactDivisor N} (hd1 : d ≠ 1)
    (hmem : d ∈ (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
      (moonshinePSLExactDivisorHom N)) :
    Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
      (moonshinePSLExactDivisorHom N)) = 2 := by
  classical
  let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
    (moonshinePSLExactDivisorHom N)
  have hle : Nat.card H ≤ 2 := card_map_stabilizer_moonshinePSL_le_two (N := N) z
  have hge : 2 ≤ Nat.card H := by
    let _ : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card]
    have hne : (⟨d, hmem⟩ : H) ≠ ⟨1, Subgroup.one_mem H⟩ := fun h ↦
      hd1 (congrArg Subtype.val h)
    calc 2 = ({⟨d, hmem⟩, ⟨1, Subgroup.one_mem H⟩} : Finset H).card :=
          (Finset.card_pair hne).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
  change Nat.card H = 2
  omega

private lemma primeFactors_erase_two_add_eq {N d : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (hd : d ∣ N) (hd1 : d ≠ 1) :
    ((N / d).primeFactors.erase 2).card +
        (if 2 ∣ N / d then d.primeFactors.card else d.primeFactors.card - 1) =
      N.primeFactors.card - 1 := by
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hd; omega
  have hq0 : N / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hN hd⟩
  have hcop : Nat.Coprime d (N / d) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ hsq)
  have hdisj : Disjoint d.primeFactors (N / d).primeFactors :=
    hcop.disjoint_primeFactors
  have hsum : N.primeFactors.card = d.primeFactors.card + (N / d).primeFactors.card := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    rw [Nat.primeFactors_mul hd0 hq0, Finset.card_union_of_disjoint hdisj]
  have hd_pos : 1 ≤ d.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  split_ifs with h2
  · have h2mem : 2 ∈ (N / d).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hq0⟩
    have h1 : 1 ≤ (N / d).primeFactors.card := Finset.card_pos.mpr ⟨2, h2mem⟩
    rw [Finset.card_erase_of_mem h2mem]
    omega
  · have h2nmem : 2 ∉ (N / d).primeFactors := fun h ↦ h2 (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.erase_eq_of_notMem h2nmem]
    omega

private lemma card_fix1_atkinLehner {N d : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 1 ∧
        PaperLib.ModularForm.atkinLehnerBiholomorph hd (.ofQuotient q) = .ofQuotient q } : ℚ) =
      (if 2 ∣ N / d then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
        else TauCeti.hurwitzClassNumber (4 * d)) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) -
      (if d = 3 then (1 / 3 : ℚ) * (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 } : ℚ) else 0) := by
  have : NeZero N := ⟨hN.ne'⟩
  let Fix := { x : PaperLib.ModularCurve.X0 N //
    PaperLib.ModularForm.atkinLehnerBiholomorph hd x = x }
  have : Finite Fix := PaperLib.ModularForm.finite_fixedPoints_atkinLehnerBiholomorph hsq hd hd1
  let _ : Fintype Fix := Fintype.ofFinite Fix
  let Q1 := { q : MulAction.orbitRel.Quotient
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 1 ∧
      PaperLib.ModularForm.atkinLehnerBiholomorph hd (.ofQuotient q) = .ofQuotient q }
  let Q2 := { q : MulAction.orbitRel.Quotient
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2 ∧
      PaperLib.ModularForm.atkinLehnerBiholomorph hd (.ofQuotient q) = .ofQuotient q }
  let Q3 := { q : MulAction.orbitRel.Quotient
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3 ∧
      PaperLib.ModularForm.atkinLehnerBiholomorph hd (.ofQuotient q) = .ofQuotient q }
  have hsplit : Fix ≃ Q1 ⊕ Q2 ⊕ Q3 :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .ofCusp C, hx =>
          False.elim (PaperLib.ModularForm.atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C hx)
        | .ofQuotient q, hx =>
          if h1 : TauCeti.cardStabilizerOnOrbit q = 1 then .inl ⟨q, h1, hx⟩
          else if h2 : TauCeti.cardStabilizerOnOrbit q = 2 then .inr (.inl ⟨q, h2, hx⟩)
          else .inr (.inr ⟨q, by
            refine Quotient.inductionOn' q (fun z h1' h2' ↦ ?_) h1 h2
            rw [TauCeti.cardStabilizerOnOrbit_mk] at h1' h2' ⊢
            rcases card_stabilizer_gamma0_cases (N := N) z with h | h | h
            · exact absurd h h1'
            · exact absurd h h2'
            · exact h, hx⟩)
      invFun := fun s ↦ match s with
        | .inl ⟨q, _, hx⟩ => ⟨.ofQuotient q, hx⟩
        | .inr (.inl ⟨q, _, hx⟩) => ⟨.ofQuotient q, hx⟩
        | .inr (.inr ⟨q, _, hx⟩) => ⟨.ofQuotient q, hx⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | ofCusp C =>
          exact False.elim (PaperLib.ModularForm.atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C hx)
        | ofQuotient q => dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨q, h1, hx⟩ | ⟨q, h2, hx⟩ | ⟨q, h3, hx⟩
        · simp [h1]
        · simp [h2]
        · simp [h3] }
  have : Finite (Q1 ⊕ Q2 ⊕ Q3) := Finite.of_equiv Fix hsplit
  have : Finite Q1 := Finite.of_injective (Sum.inl : Q1 → Q1 ⊕ Q2 ⊕ Q3) Sum.inl_injective
  have : Finite (Q2 ⊕ Q3) :=
    Finite.of_injective (Sum.inr : Q2 ⊕ Q3 → Q1 ⊕ Q2 ⊕ Q3) Sum.inr_injective
  have : Finite Q2 := Finite.of_injective (Sum.inl : Q2 → Q2 ⊕ Q3) Sum.inl_injective
  have : Finite Q3 := Finite.of_injective (Sum.inr : Q3 → Q2 ⊕ Q3) Sum.inr_injective
  have hcard_sum : Nat.card Fix = Nat.card Q1 + Nat.card Q2 + Nat.card Q3 := by
    rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_sum, add_assoc]
  have hQ2 : (Nat.card Q2 : ℚ) =
      if d = 2 then (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 } : ℚ) else 0 := by
    by_cases hd2 : d = 2
    · simp only [hd2, ↓reduceIte]
      refine congrArg Nat.cast (Nat.card_congr
        { toFun := fun ⟨q, h2, _⟩ ↦ ⟨q, h2⟩
          invFun := fun ⟨q, h2⟩ ↦ ⟨q, h2, Quotient.inductionOn' q (fun z hz ↦ by
            rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
            exact (PaperLib.ModularForm.atkinLehner_orderTwo_fixed_iff hd hd1 hz).1.mpr hd2) h2⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl })
    · simp only [hd2, ↓reduceIte]
      have h0 : Nat.card Q2 = 0 := Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, h2, hfix⟩ ↦
        Quotient.inductionOn' q (fun z hz hfix' ↦ by
          rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
          exact hd2 ((PaperLib.ModularForm.atkinLehner_orderTwo_fixed_iff hd hd1 hz).1.mp hfix'))
          h2 hfix⟩)
      simp [h0]
  have hQ3 : (Nat.card Q3 : ℚ) =
      if d = 3 then (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } : ℚ) else 0 := by
    by_cases hd3 : d = 3
    · simp only [hd3, ↓reduceIte]
      refine congrArg Nat.cast (Nat.card_congr
        { toFun := fun ⟨q, h3, _⟩ ↦ ⟨q, h3⟩
          invFun := fun ⟨q, h3⟩ ↦ ⟨q, h3, Quotient.inductionOn' q (fun z hz ↦ by
            rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
            exact (PaperLib.ModularForm.atkinLehner_orderThree_fixed_iff hd hd1 hz).1.mpr hd3) h3⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl })
    · simp only [hd3, ↓reduceIte]
      have h0 : Nat.card Q3 = 0 := Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, h3, hfix⟩ ↦
        Quotient.inductionOn' q (fun z hz hfix' ↦ by
          rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
          exact hd3 ((PaperLib.ModularForm.atkinLehner_orderThree_fixed_iff hd hd1 hz).1.mp hfix'))
          h3 hfix⟩)
      simp [h0]
  have hFix := PaperLib.ModularForm.card_fixedPoints_atkinLehnerBiholomorph hsq hd hd1
  have hcard_sumQ : (Nat.card Fix : ℚ) =
      (Nat.card Q1 : ℚ) + (Nat.card Q2 : ℚ) + (Nat.card Q3 : ℚ) := by
    exact_mod_cast hcard_sum
  rw [hcard_sumQ, hQ2, hQ3] at hFix
  change (Nat.card Q1 : ℚ) = _
  by_cases hd3 : d = 3 <;> simp only [hd3, ↓reduceIte] at hFix ⊢ <;> linarith

private lemma card_gamma0_orderThree_eq_prod_jacobi_of_three_dvd {N : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) (h3 : 3 ∣ N) :
    (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 } : ℚ) =
      if 2 ∣ N / 3 then 0
      else ∏ p ∈ (N / 3).primeFactors.erase 2, (1 + (jacobiSym (-3 : ℤ) p : ℚ)) := by
  have hnot9 : ¬ 9 ∣ N := fun h9 ↦
    Nat.prime_three.ne_one (Nat.isUnit_iff.mp (hsq 3 (by simpa [sq] using h9)))
  have hq0 : N / 3 ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by decide, Nat.le_of_dvd hN h3⟩
  have hcop : Nat.Coprime 3 (N / 3) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' h3).symm ▸ hsq)
  have h3nmem : 3 ∉ (N / 3).primeFactors := fun h ↦
    Nat.prime_three.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
  have hpf : N.primeFactors = insert 3 (N / 3).primeFactors := by
    conv_lhs => rw [← Nat.mul_div_cancel' h3]
    rw [Nat.primeFactors_mul (by decide) hq0, Nat.Prime.primeFactors Nat.prime_three,
      Finset.singleton_union]
  have hprod_N : (Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 } : ℚ) =
      ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) := by
    have hZ : (Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } : ℤ) =
        ∏ p ∈ N.primeFactors, (1 + legendreSym 3 (p : ℤ)) := by
      rw [TauCeti.card_orderThreeElliptic_Gamma0_eq_prod]
      simp only [hnot9, ↓reduceIte]
    have hQ : (Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } : ℚ) =
        ∏ p ∈ N.primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) := by
      exact_mod_cast hZ
    rw [hQ, hpf, Finset.prod_insert h3nmem]
    have hleg3 : legendreSym 3 ((3 : ℕ) : ℤ) = 0 :=
      (legendreSym.eq_zero_iff 3 3).mpr (by decide)
    change (1 + (legendreSym 3 ((3 : ℕ) : ℤ) : ℚ)) * _ = _
    rw [hleg3]; simp
  rw [hprod_N]
  split_ifs with h2
  · have h2mem : 2 ∈ (N / 3).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hq0⟩
    refine Finset.prod_eq_zero h2mem ?_
    have hleg2 : legendreSym 3 ((2 : ℕ) : ℤ) = -1 := by decide
    change (1 : ℚ) + (legendreSym 3 ((2 : ℕ) : ℤ) : ℚ) = 0
    rw [hleg2]; norm_num
  · have h2nmem : 2 ∉ (N / 3).primeFactors := fun h ↦ h2 (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.erase_eq_of_notMem h2nmem]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h ↦ h2nmem (h ▸ hp)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hjac : jacobiSym (-3 : ℤ) p = legendreSym p (-3 : ℤ) :=
      (jacobiSym.legendreSym.to_jacobiSym p (-3)).symm
    have hqr : legendreSym p (-3 : ℤ) = legendreSym 3 (p : ℤ) := by
      rw [show (-3 : ℤ) = (-1 : ℤ) * (3 : ℕ) by norm_num, legendreSym.mul,
        legendreSym.at_neg_one hp2,
        ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)),
        legendreSym.quadratic_reciprocity' (p := p) (q := 3) hp2 (by decide)]
      have h3div : (3 : ℕ) / 2 = 1 := by decide
      rw [h3div, mul_one]
    rw [hjac, hqr]

/-- Exact count of order-$2$ Atkin–Lehner elliptic orbits of `(moonshineGroup N).detOnePSLImage`
attached to an exact divisor $d \mid N$ ($d > 1$) for squarefree $N > 0$. -/
theorem card_atkinLehnerOrderTwoOrbit {N d : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (hd : d ∈ N.divisors.erase 1) (hH3 : TauCeti.hurwitzClassNumber 3 = 1 / 3) :
    (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        IsAtkinLehnerOrderTwoOrbit N d q } : ℚ) =
      ((if 2 ∣ N / d then
          (TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d) /
            (2 ^ d.primeFactors.card : ℚ)
        else
          (TauCeti.hurwitzClassNumber (4 * d) -
              (if d = 3 then TauCeti.hurwitzClassNumber 3 else 0)) /
            (2 ^ (d.primeFactors.card - 1) : ℚ)) *
        ∏ p ∈ (N / d).primeFactors.erase 2,
          (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) / 2) := by
  have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hddvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  have hdex : d ∥ N := exactDivisor_of_dvd_of_squarefree hsq hddvd
  have : NeZero N := ⟨hN.ne'⟩
  let Q1 := { q : MulAction.orbitRel.Quotient
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 1 ∧
      PaperLib.ModularForm.atkinLehnerBiholomorph hdex (.ofQuotient q) = .ofQuotient q }
  let O2 := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
      IsAtkinLehnerOrderTwoOrbit N d q }
  have : Finite Q1 := by
    let Fix := { x : PaperLib.ModularCurve.X0 N //
      PaperLib.ModularForm.atkinLehnerBiholomorph hdex x = x }
    have : Finite Fix :=
      PaperLib.ModularForm.finite_fixedPoints_atkinLehnerBiholomorph hsq hdex hd1
    exact Finite.of_injective (fun q : Q1 ↦ (⟨.ofQuotient q.1, q.2.2⟩ : Fix)) fun a b h ↦
      Subtype.ext (Subgroup.CompactifiedQuotient.ofQuotient.inj (congrArg Subtype.val h))
  have : Finite O2 := by
    have := finite_moonshine_elliptic_card (N := N) (m := 2) hN (by decide)
    refine Finite.of_injective (fun ⟨q, hq⟩ ↦ (⟨q, by
        rcases hq with ⟨_, hd', z, hqz, hz1, hmem⟩
        rw [← hqz, TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq, hz1, one_mul]
        exact card_map_stabilizer_eq_two_of_mem_ne_one
          (fun h ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h)) hmem⟩ :
        { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 })) fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (by simpa using congrArg Subtype.val h)
  let proj : Q1 → O2 := fun q ↦ ⟨gamma0ToMoonshineOrbit N q.1, by
    refine Quotient.inductionOn' q.1 (fun z h1 hfix ↦ ?_) q.2.1 q.2.2
    rw [TauCeti.cardStabilizerOnOrbit_mk] at h1
    exact (isAtkinLehnerOrderTwoOrbit_mk_iff hdex hd1 z).mpr ⟨h1, hfix⟩⟩
  have hfib : ∀ b : O2, Nat.card { a : Q1 // proj a = b } = 2 ^ (N.primeFactors.card - 1) := by
    intro ⟨q, hq⟩
    refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
    obtain ⟨hz1, hfix⟩ := (isAtkinLehnerOrderTwoOrbit_mk_iff hdex hd1 z).mp hz
    have hmem : (⟨d, hdex⟩ : TauCeti.Nat.ExactDivisor N) ∈
        (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
          (moonshinePSLExactDivisorHom N) :=
      (mem_moonshinePSLExactDivisorHom_stabilizer_iff z ⟨d, hdex⟩).mpr hfix
    have hcard2 : Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = 2 :=
      card_map_stabilizer_eq_two_of_mem_ne_one
        (fun h ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h)) hmem
    have hN_pf : 1 ≤ N.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by
        have hle := Nat.le_of_dvd hN hddvd
        have hd_pos := hdex.pos
        omega))
    have heq_fib : { a : Q1 // proj a = ⟨Quotient.mk'' z, hz⟩ } ≃
        { q : MulAction.orbitRel.Quotient
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          gamma0ToMoonshineOrbit N q = Quotient.mk'' z } :=
      { toFun := fun ⟨⟨q', _, _⟩, h⟩ ↦ ⟨q', congrArg Subtype.val h⟩
        invFun := fun ⟨q', hq'⟩ ↦ ⟨⟨q', Quotient.inductionOn' q' (fun w hw ↦ by
            have h1w := card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw
            have hmw := map_stabilizer_eq_of_gamma0ToMoonshineOrbit_eq hw
            refine ⟨by rw [TauCeti.cardStabilizerOnOrbit_mk, h1w]; exact hz1,
              (mem_moonshinePSLExactDivisorHom_stabilizer_iff w ⟨d, hdex⟩).mp
                (hmw.symm ▸ hmem)⟩) hq'⟩, Subtype.ext hq'⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq_fib]
    have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
    rw [hcard2] at hcf
    have hpow : 2 ^ N.primeFactors.card = 2 ^ (N.primeFactors.card - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hN_pf, pow_succ]
    omega
  have hcnt := card_mul_eq_card_of_fiber_card proj (2 ^ (N.primeFactors.card - 1)) hfib
  have hcntQ : (2 ^ (N.primeFactors.card - 1) : ℚ) * (Nat.card O2 : ℚ) = (Nat.card Q1 : ℚ) := by
    exact_mod_cast hcnt
  have hQ1 := card_fix1_atkinLehner hN hsq hdex hd1
  have hsplit_eq : (∏ p ∈ (N / d).primeFactors.erase 2,
      (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) / 2) =
      (∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) /
        (2 ^ ((N / d).primeFactors.erase 2).card : ℚ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hsplit_eq]
  have hexp := primeFactors_erase_two_add_eq hN hsq hddvd hd1
  have h2pow_ne : (2 ^ (N.primeFactors.card - 1) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2pow_ne
  rw [hcntQ, hQ1]
  by_cases h2 : 2 ∣ N / d
  · simp only [h2, ↓reduceIte] at hexp ⊢
    have hpow : (2 ^ (N.primeFactors.card - 1) : ℚ) =
        (2 ^ ((N / d).primeFactors.erase 2).card : ℚ) * (2 ^ d.primeFactors.card : ℚ) := by
      rw [← pow_add, hexp]
    by_cases hd3 : d = 3
    · subst hd3
      rw [card_gamma0_orderThree_eq_prod_jacobi_of_three_dvd hN hsq hddvd]
      simp only [h2, ↓reduceIte, mul_zero, sub_zero]
      rw [hpow]
      field_simp [show (2 ^ ((N / 3).primeFactors.erase 2).card : ℚ) ≠ 0 by positivity,
        show (2 ^ (3 : ℕ).primeFactors.card : ℚ) ≠ 0 by positivity]
    · simp only [hd3, ↓reduceIte, sub_zero]
      rw [hpow]
      field_simp [show (2 ^ ((N / d).primeFactors.erase 2).card : ℚ) ≠ 0 by positivity,
        show (2 ^ d.primeFactors.card : ℚ) ≠ 0 by positivity]
  · simp only [h2, ↓reduceIte] at hexp ⊢
    have hpow : (2 ^ (N.primeFactors.card - 1) : ℚ) =
        (2 ^ ((N / d).primeFactors.erase 2).card : ℚ) * (2 ^ (d.primeFactors.card - 1) : ℚ) := by
      rw [← pow_add, hexp]
    by_cases hd3 : d = 3
    · subst hd3
      rw [card_gamma0_orderThree_eq_prod_jacobi_of_three_dvd hN hsq hddvd]
      simp only [h2, ↓reduceIte, hH3, Nat.cast_ofNat]
      have h3pf : (3 : ℕ).primeFactors.card - 1 = 0 := by
        rw [Nat.Prime.primeFactors Nat.prime_three, Finset.card_singleton]
      rw [hpow, h3pf, pow_zero, mul_one]
      field_simp [show (2 ^ ((N / 3).primeFactors.erase 2).card : ℚ) ≠ 0 by positivity]
    · simp only [hd3, ↓reduceIte, sub_zero]
      rw [hpow]
      field_simp [show (2 ^ ((N / d).primeFactors.erase 2).card : ℚ) ≠ 0 by positivity,
        show (2 ^ (d.primeFactors.card - 1) : ℚ) ≠ 0 by positivity]

/-- Exact count of order-$2$ elliptic orbits of `(moonshineGroup N).detOnePSLImage` for
squarefree $N > 0$. -/
theorem card_orderTwoElliptic_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2 } : ℚ) =
      (if 2 ∣ N then 0
        else (Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 } : ℚ) / (2 ^ N.primeFactors.card : ℚ)) +
      ∑ d ∈ N.divisors.erase 1,
        (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          IsAtkinLehnerOrderTwoOrbit N d q } : ℚ) := by
  have : NeZero N := ⟨hN.ne'⟩
  let O2 := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    TauCeti.cardStabilizerOnOrbit q = 2 }
  have : Finite O2 := finite_moonshine_elliptic_card hN (by decide)
  let O2_base := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    ∃ z : ℍ, Quotient.mk'' z = q ∧
      Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∧
      ¬ 2 ∣ N }
  let O2_al (d : ℕ) := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    IsAtkinLehnerOrderTwoOrbit N d q }
  have hbase_card : (if 2 ∣ N then (0 : ℚ)
      else (Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 } : ℚ) / (2 ^ N.primeFactors.card : ℚ)) =
      (Nat.card O2_base : ℚ) := by
    by_cases h2 : 2 ∣ N
    · simp only [h2, ↓reduceIte]
      have h0 : Nat.card O2_base = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, _, _, _, hn2⟩ ↦ hn2 h2⟩)
      simp [h0]
    · simp only [h2, ↓reduceIte]
      let G2 := { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 }
      have : Finite G2 :=
        Finite.of_equiv { x : ZMod N // x ^ 2 + 1 = 0 } (TauCeti.gamma0OrderTwoEllipticEquiv N)
      have : Finite O2_base := by
        refine Finite.of_injective (fun ⟨q, hq⟩ ↦ (⟨q, by
            rcases hq with ⟨z, hqz, hz2, hn2⟩
            rw [← hqz, TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq,
              map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq hz2]
            simp only [hn2, ↓reduceIte, hz2, mul_one]⟩ : O2)) fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Subtype.ext (by simpa using congrArg Subtype.val h)
      let proj : G2 → O2_base := fun q ↦ ⟨gamma0ToMoonshineOrbit N q.1,
        Quotient.inductionOn' q.1 (fun z hz ↦
          ⟨z, rfl, by rwa [TauCeti.cardStabilizerOnOrbit_mk] at hz, h2⟩) q.2⟩
      have hfib : ∀ b : O2_base, Nat.card { a : G2 // proj a = b } = 2 ^ N.primeFactors.card := by
        rintro ⟨q, z, rfl, hz2, _⟩
        have heq : { a : G2 // proj a = ⟨Quotient.mk'' z, ⟨z, rfl, hz2, h2⟩⟩ } ≃
            { q' : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
                gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
          { toFun := fun ⟨⟨q', _⟩, h⟩ ↦ ⟨q', congrArg Subtype.val h⟩
            invFun := fun ⟨q', hq'⟩ ↦ ⟨⟨q', Quotient.inductionOn' q' (fun w hw ↦ by
                rw [TauCeti.cardStabilizerOnOrbit_mk,
                  card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw]
                exact hz2) hq'⟩, Subtype.ext hq'⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Nat.card_congr heq]
        have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
        rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq hz2] at hcf
        simp only [h2, ↓reduceIte, mul_one] at hcf
        exact hcf
      have hcnt := card_mul_eq_card_of_fiber_card proj (2 ^ N.primeFactors.card) hfib
      have hcntQ : (2 ^ N.primeFactors.card : ℚ) * (Nat.card O2_base : ℚ) = (Nat.card G2 : ℚ) := by
        exact_mod_cast hcnt
      rw [← hcntQ, mul_div_cancel_left₀ _ (by positivity)]
  rw [hbase_card]
  have hpart : O2 ≃ O2_base ⊕ Σ d : N.divisors.erase 1, O2_al d.1 := by
    have hchar : ∀ q : O2,
        (∃ z : ℍ, Quotient.mk'' z = q.1 ∧
          Nat.card (MulAction.stabilizer
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∧ ¬ 2 ∣ N) ∨
        (∃ d ∈ N.divisors.erase 1, IsAtkinLehnerOrderTwoOrbit N d q.1) := by
      rintro ⟨q, hq2⟩
      refine Quotient.inductionOn' q (fun z hz2 ↦ ?_) hq2
      rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz2
      rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2 | h3
      · right
        rw [h1, one_mul] at hz2
        have hne_bot : (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
            (moonshinePSLExactDivisorHom N) ≠ ⊥ := fun hbot ↦ by
          rw [hbot, Nat.card_unique] at hz2; omega
        obtain ⟨⟨d, hd_mem⟩, hd1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne_bot
        have hd_ne1 : d.1 ≠ 1 := fun h ↦ hd1 (Subtype.ext (TauCeti.Nat.ExactDivisor.ext h))
        refine ⟨d.1, Finset.mem_erase.mpr ⟨hd_ne1, Nat.mem_divisors.mpr ⟨d.2.dvd, hN.ne'⟩⟩,
          hd_ne1, d.2, z, rfl, h1, hd_mem⟩
      · left
        rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2, h2] at hz2
        by_cases h2N : 2 ∣ N
        · simp only [h2N, ↓reduceIte] at hz2; omega
        · exact ⟨z, rfl, h2, h2N⟩
      · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3, h3] at hz2
        split_ifs at hz2 <;> omega
    have hunique : ∀ q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ,
        ∀ d₁ d₂, IsAtkinLehnerOrderTwoOrbit N d₁ q → IsAtkinLehnerOrderTwoOrbit N d₂ q →
          d₁ = d₂ := by
      classical
      intro q d₁ d₂ h₁ h₂
      refine Quotient.inductionOn' q (fun z h₁' h₂' ↦ ?_) h₁ h₂
      rcases h₁' with ⟨hd1, hd1ex, w₁, hw₁, -, hmem₁⟩
      rcases h₂' with ⟨hd2, hd2ex, w₂, hw₂, -, hmem₂⟩
      rw [map_stabilizer_eq_of_gamma0ToMoonshineOrbit_eq (z := w₁) (w := z) hw₁] at hmem₁
      rw [map_stabilizer_eq_of_gamma0ToMoonshineOrbit_eq (z := w₂) (w := z) hw₂] at hmem₂
      let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)
      have hcard2 : Nat.card H = 2 :=
        card_map_stabilizer_eq_two_of_mem_ne_one
          (fun h ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h)) hmem₁
      let _ : Fintype H := Fintype.ofFinite H
      have hne1 : (⟨⟨d₁, hd1ex⟩, hmem₁⟩ : H) ≠ ⟨1, Subgroup.one_mem H⟩ := fun h ↦
        hd1 (congrArg (fun x : H ↦ x.1.1) h)
      have hpair : ({⟨⟨d₁, hd1ex⟩, hmem₁⟩, ⟨1, Subgroup.one_mem H⟩} : Finset H) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hne1, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard2]
      have hmem2' : (⟨⟨d₂, hd2ex⟩, hmem₂⟩ : H) ∈
          ({⟨⟨d₁, hd1ex⟩, hmem₁⟩, ⟨1, Subgroup.one_mem H⟩} : Finset H) := by
        rw [hpair]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem2'
      rcases hmem2' with heq | h1
      · exact (congrArg TauCeti.Nat.ExactDivisor.val heq).symm
      · exact absurd (congrArg TauCeti.Nat.ExactDivisor.val h1) hd2
    have hdisj : ∀ q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ,
        ∀ d, (∃ z : ℍ, Quotient.mk'' z = q ∧
          Nat.card (MulAction.stabilizer
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∧ ¬ 2 ∣ N) →
          ¬ IsAtkinLehnerOrderTwoOrbit N d q := by
      rintro q d ⟨z, rfl, hz2, _⟩ ⟨_, _, w, hw, hw1, _⟩
      rw [card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw] at hw1
      omega
    have hsigma_eq : ∀ {a b : N.divisors.erase 1} (h : a = b) (x : O2_al a.1) (y : O2_al b.1),
        x.1 = y.1 → (⟨a, x⟩ : Σ d : N.divisors.erase 1, O2_al d.1) = ⟨b, y⟩ := by
      rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ hxy
      congr 1; exact Subtype.ext hxy
    classical
    refine
      { toFun := fun q ↦
          if hb : ∃ z : ℍ, Quotient.mk'' z = q.1 ∧
              Nat.card (MulAction.stabilizer
                ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∧ ¬ 2 ∣ N then
            .inl ⟨q.1, hb⟩
          else
            let hex := (hchar q).resolve_left hb
            .inr ⟨⟨hex.choose, hex.choose_spec.1⟩, ⟨q.1, hex.choose_spec.2⟩⟩
        invFun := fun s ↦ match s with
          | .inl ⟨q, hq⟩ => ⟨q, by
              rcases hq with ⟨z, hqz, hz2, hn2⟩
              rw [← hqz, TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq,
                map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq hz2]
              simp only [hn2, ↓reduceIte, hz2, mul_one]⟩
          | .inr ⟨⟨d, hd⟩, ⟨q, hq⟩⟩ => ⟨q, by
              rcases hq with ⟨hd1, hdex, z, hqz, hz1, hmem⟩
              rw [← hqz, TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq, hz1,
                one_mul]
              exact card_map_stabilizer_eq_two_of_mem_ne_one
                (fun h ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h)) hmem⟩
        left_inv := fun q ↦ by
          dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨q, hb⟩ | ⟨⟨d, hd⟩, ⟨q, hq⟩⟩
          · dsimp only; simp only [hb, ↓reduceDIte]
          · have hnb : ¬ (∃ z : ℍ, Quotient.mk'' z = q ∧
                Nat.card (MulAction.stabilizer
                  ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 ∧ ¬ 2 ∣ N) :=
              fun hb ↦ hdisj q d hb hq
            dsimp only; simp only [hnb, ↓reduceDIte]
            congr 1
            refine hsigma_eq (Subtype.ext ?_) _ _ rfl
            have hex := (hchar ⟨q, by
              rcases hq with ⟨hd1, hdex, z, hqz, hz1, hmem⟩
              rw [← hqz, TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq, hz1,
                one_mul]
              exact card_map_stabilizer_eq_two_of_mem_ne_one
                (fun h ↦ hd1 (congrArg TauCeti.Nat.ExactDivisor.val h)) hmem⟩).resolve_left hnb
            exact hunique q _ _ hex.choose_spec.2 hq }
  have : Finite (O2_base ⊕ Σ d : N.divisors.erase 1, O2_al d.1) := Finite.of_equiv O2 hpart
  have : Finite O2_base :=
    Finite.of_injective (Sum.inl : O2_base → O2_base ⊕ Σ d : N.divisors.erase 1, O2_al d.1)
      Sum.inl_injective
  have : Finite (Σ d : N.divisors.erase 1, O2_al d.1) :=
    Finite.of_injective
      (Sum.inr : (Σ d : N.divisors.erase 1, O2_al d.1) →
        O2_base ⊕ Σ d : N.divisors.erase 1, O2_al d.1)
      Sum.inr_injective
  have : ∀ d : N.divisors.erase 1, Finite (O2_al d.1) := fun d ↦
    Finite.of_injective
      (fun x : O2_al d.1 ↦ (⟨d, x⟩ : Σ d' : N.divisors.erase 1, O2_al d'.1))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hcard_eq : Nat.card O2 = Nat.card O2_base +
      ∑ d ∈ N.divisors.erase 1, Nat.card (O2_al d) := by
    rw [Nat.card_congr hpart, Nat.card_sum]
    congr 1
    let _ : ∀ d : N.divisors.erase 1, Fintype (O2_al d.1) := fun d ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_coe_sort (N.divisors.erase 1)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  exact_mod_cast hcard_eq

/-- Exact count of order-$3$ elliptic orbits of `(moonshineGroup N).detOnePSLImage` for
squarefree $N > 0$. -/
theorem card_orderThreeElliptic_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 } =
      if 3 ∣ N then 0
      else Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } / 2 ^ N.primeFactors.card := by
  have : NeZero N := ⟨hN.ne'⟩
  let O3 := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    TauCeti.cardStabilizerOnOrbit q = 3 }
  have : Finite O3 := finite_moonshine_elliptic_card hN (by decide)
  by_cases h3 : 3 ∣ N
  · simp only [h3, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩)
    refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
    rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
    rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2 | h3'
    · rw [h1, one_mul] at hz
      have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2, h2] at hz
      split_ifs at hz <;> omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3', h3'] at hz
      simp only [h3, ↓reduceIte] at hz; omega
  · simp only [h3, ↓reduceIte]
    let G3 := { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 }
    have : Finite G3 :=
      Finite.of_equiv { x : ZMod N // x ^ 2 - x + 1 = 0 } (TauCeti.gamma0OrderThreeEllipticEquiv N)
    let proj : G3 → O3 := fun q ↦ ⟨gamma0ToMoonshineOrbit N q.1,
      Quotient.inductionOn' q.1 (fun z hz ↦ by
        rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
        change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' z :
            MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) = 3
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq,
          map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq hz]
        simp only [h3, ↓reduceIte, hz, mul_one]) q.2⟩
    have hfib : ∀ b : O3, Nat.card { a : G3 // proj a = b } = 2 ^ N.primeFactors.card := by
      rintro ⟨q, hq⟩
      refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
      have hz3 : Nat.card (MulAction.stabilizer
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 3 := by
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
        rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2 | h3'
        · rw [h1, one_mul] at hz
          have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
        · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2, h2] at hz
          split_ifs at hz <;> omega
        · exact h3'
      have heq : { a : G3 // proj a = ⟨Quotient.mk'' z, hz⟩ } ≃
          { q' : MulAction.orbitRel.Quotient
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
              gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
        { toFun := fun ⟨⟨q', _⟩, h⟩ ↦ ⟨q', congrArg Subtype.val h⟩
          invFun := fun ⟨q', hq'⟩ ↦ ⟨⟨q', Quotient.inductionOn' q' (fun w hw ↦ by
              rw [TauCeti.cardStabilizerOnOrbit_mk,
                card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw]
              exact hz3) hq'⟩, Subtype.ext hq'⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq]
      have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
      rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq hz3] at hcf
      simp only [h3, ↓reduceIte, mul_one] at hcf
      exact hcf
    have hcnt := card_mul_eq_card_of_fiber_card proj (2 ^ N.primeFactors.card) hfib
    symm
    rw [← hcnt, Nat.mul_div_cancel_left _ (by positivity)]

/-- Exact count of order-$4$ elliptic orbits of `(moonshineGroup N).detOnePSLImage` for
squarefree $N > 0$. -/
theorem card_orderFourElliptic_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 4 } =
      if 2 ∣ N then
        Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 } / 2 ^ (N.primeFactors.card - 1)
      else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  let O4 := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    TauCeti.cardStabilizerOnOrbit q = 4 }
  have : Finite O4 := finite_moonshine_elliptic_card hN (by decide)
  by_cases h2 : 2 ∣ N
  · simp only [h2, ↓reduceIte]
    let G2 := { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2 }
    have : Finite G2 :=
      Finite.of_equiv { x : ZMod N // x ^ 2 + 1 = 0 } (TauCeti.gamma0OrderTwoEllipticEquiv N)
    let proj : G2 → O4 := fun q ↦ ⟨gamma0ToMoonshineOrbit N q.1,
      Quotient.inductionOn' q.1 (fun z hz ↦ by
        rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
        change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' z :
            MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) = 4
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq,
          map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq hz]
        simp only [h2, ↓reduceIte, hz]) q.2⟩
    have hN_pf : 1 ≤ N.primeFactors.card :=
      Finset.card_pos.mpr ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hN.ne'⟩⟩
    have hfib : ∀ b : O4, Nat.card { a : G2 // proj a = b } = 2 ^ (N.primeFactors.card - 1) := by
      rintro ⟨q, hq⟩
      refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
      have hz2 : Nat.card (MulAction.stabilizer
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 := by
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
        rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2' | h3'
        · rw [h1, one_mul] at hz
          have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
        · exact h2'
        · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3', h3'] at hz
          split_ifs at hz <;> omega
      have heq : { a : G2 // proj a = ⟨Quotient.mk'' z, hz⟩ } ≃
          { q' : MulAction.orbitRel.Quotient
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
              gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
        { toFun := fun ⟨⟨q', _⟩, h⟩ ↦ ⟨q', congrArg Subtype.val h⟩
          invFun := fun ⟨q', hq'⟩ ↦ ⟨⟨q', Quotient.inductionOn' q' (fun w hw ↦ by
              rw [TauCeti.cardStabilizerOnOrbit_mk,
                card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw]
              exact hz2) hq'⟩, Subtype.ext hq'⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq]
      have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
      rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq hz2] at hcf
      simp only [h2, ↓reduceIte] at hcf
      have hpow : 2 ^ N.primeFactors.card = 2 ^ (N.primeFactors.card - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hN_pf, pow_succ]
      omega
    have hcnt := card_mul_eq_card_of_fiber_card proj (2 ^ (N.primeFactors.card - 1)) hfib
    symm
    rw [← hcnt, Nat.mul_div_cancel_left _ (by positivity)]
  · simp only [h2, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩)
    refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
    rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
    rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2' | h3'
    · rw [h1, one_mul] at hz
      have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2', h2'] at hz
      simp only [h2, ↓reduceIte] at hz; omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3', h3'] at hz
      split_ifs at hz <;> omega

/-- Exact count of order-$6$ elliptic orbits of `(moonshineGroup N).detOnePSLImage` for
squarefree $N > 0$. -/
theorem card_orderSixElliptic_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 6 } =
      if 3 ∣ N then
        Nat.card { q : MulAction.orbitRel.Quotient
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } / 2 ^ (N.primeFactors.card - 1)
      else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  let O6 := { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
    TauCeti.cardStabilizerOnOrbit q = 6 }
  have : Finite O6 := finite_moonshine_elliptic_card hN (by decide)
  by_cases h3 : 3 ∣ N
  · simp only [h3, ↓reduceIte]
    let G3 := { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 }
    have : Finite G3 :=
      Finite.of_equiv { x : ZMod N // x ^ 2 - x + 1 = 0 } (TauCeti.gamma0OrderThreeEllipticEquiv N)
    let proj : G3 → O6 := fun q ↦ ⟨gamma0ToMoonshineOrbit N q.1,
      Quotient.inductionOn' q.1 (fun z hz ↦ by
        rw [TauCeti.cardStabilizerOnOrbit_mk] at hz
        change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' z :
            MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) = 6
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq,
          map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq hz]
        simp only [h3, ↓reduceIte, hz]) q.2⟩
    have hN_pf : 1 ≤ N.primeFactors.card :=
      Finset.card_pos.mpr ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hN.ne'⟩⟩
    have hfib : ∀ b : O6, Nat.card { a : G3 // proj a = b } = 2 ^ (N.primeFactors.card - 1) := by
      rintro ⟨q, hq⟩
      refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
      have hz3 : Nat.card (MulAction.stabilizer
          ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) = 3 := by
        rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
        rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2' | h3'
        · rw [h1, one_mul] at hz
          have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
        · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2', h2'] at hz
          split_ifs at hz <;> omega
        · exact h3'
      have heq : { a : G3 // proj a = ⟨Quotient.mk'' z, hz⟩ } ≃
          { q' : MulAction.orbitRel.Quotient
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
              gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
        { toFun := fun ⟨⟨q', _⟩, h⟩ ↦ ⟨q', congrArg Subtype.val h⟩
          invFun := fun ⟨q', hq'⟩ ↦ ⟨⟨q', Quotient.inductionOn' q' (fun w hw ↦ by
              rw [TauCeti.cardStabilizerOnOrbit_mk,
                card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq hw]
              exact hz3) hq'⟩, Subtype.ext hq'⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq]
      have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
      rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq hz3] at hcf
      simp only [h3, ↓reduceIte] at hcf
      have hpow : 2 ^ N.primeFactors.card = 2 ^ (N.primeFactors.card - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hN_pf, pow_succ]
      omega
    have hcnt := card_mul_eq_card_of_fiber_card proj (2 ^ (N.primeFactors.card - 1)) hfib
    symm
    rw [← hcnt, Nat.mul_div_cancel_left _ (by positivity)]
  · simp only [h3, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩)
    refine Quotient.inductionOn' q (fun z hz ↦ ?_) hq
    rw [TauCeti.cardStabilizerOnOrbit_mk, card_stabilizer_moonshinePSL_eq] at hz
    rcases card_stabilizer_gamma0_cases (N := N) z with h1 | h2' | h3'
    · rw [h1, one_mul] at hz
      have := card_map_stabilizer_moonshinePSL_le_two (N := N) z; omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_two hsq h2', h2'] at hz
      split_ifs at hz <;> omega
    · rw [map_stabilizer_eq_of_card_stabilizer_gamma0_eq_three hsq h3', h3'] at hz
      simp only [h3, ↓reduceIte] at hz; omega

/-- Exact elliptic defect sum over all elliptic orbits of `(moonshineGroup N).detOnePSLImage`,
expressed in terms of the counts of orbits of stabilizer orders $2, 3, 4, 6$. -/
theorem finsum_ellipticOrbits_moonshineGroup_eq_cards {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    ∑ᶠ q ∈ (moonshineGroup N).detOnePSLImage.ellipticOrbits,
        (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2 } : ℝ) / 2 +
      2 * (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3 } : ℝ) / 3 +
      3 * (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = 4 } : ℝ) / 4 +
      5 * (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = 6 } : ℝ) / 6 := by
  have hfin := (isCofinite_moonshinePSL hN).finite_ellipticOrbits
  let S (m : ℕ) : Set (MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ) :=
    { q | TauCeti.cardStabilizerOnOrbit q = m }
  have hunion : (moonshineGroup N).detOnePSLImage.ellipticOrbits =
      ((S 2 ∪ S 3) ∪ S 4) ∪ S 6 := by
    ext q
    refine Quotient.inductionOn' q fun z ↦ ?_
    rw [Quotient.mk''_eq_mk, Subgroup.quotientMk_mem_ellipticOrbits_iff, TauCeti.mem_freeLocus,
      ← Subgroup.card_eq_one, ← Quotient.mk''_eq_mk]
    have hmem := cardStabilizerOnOrbit_mem_of_moonshineGroup hN hsq (Quotient.mk'' z)
    rw [TauCeti.cardStabilizerOnOrbit_mk] at hmem
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, TauCeti.cardStabilizerOnOrbit_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    omega
  have hfinS (m : ℕ) (hm : m ∈ ({2, 3, 4, 6} : Set ℕ)) : (S m).Finite :=
    hfin.subset (hunion ▸ fun q hq ↦ by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> tauto)
  have hsumS (m : ℕ) (hSm : (S m).Finite) :
      ∑ᶠ q ∈ S m, (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
        (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
          TauCeti.cardStabilizerOnOrbit q = m } : ℝ) * (1 - (m : ℝ)⁻¹) := by
    have hcongr : ∑ᶠ q ∈ S m, (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
        ∑ᶠ _ ∈ S m, (1 - (m : ℝ)⁻¹) :=
      finsum_mem_congr rfl fun q hq ↦ by rw [show TauCeti.cardStabilizerOnOrbit q = m from hq]
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hSm, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card (S m) hSm, ← Nat.card_coe_set_eq (S m)]
    rfl
  have hdisj23 : Disjoint (S 2) (S 3) := Set.disjoint_left.mpr fun q h2 h3 ↦ by
    change TauCeti.cardStabilizerOnOrbit q = 2 at h2
    change TauCeti.cardStabilizerOnOrbit q = 3 at h3; omega
  have hdisj234 : Disjoint (S 2 ∪ S 3) (S 4) := Set.disjoint_left.mpr fun q h23 h4 ↦ by
    change TauCeti.cardStabilizerOnOrbit q = 4 at h4
    rcases h23 with h2 | h3
    · change TauCeti.cardStabilizerOnOrbit q = 2 at h2; omega
    · change TauCeti.cardStabilizerOnOrbit q = 3 at h3; omega
  have hdisj2346 : Disjoint ((S 2 ∪ S 3) ∪ S 4) (S 6) :=
    Set.disjoint_left.mpr fun q h234 h6 ↦ by
      change TauCeti.cardStabilizerOnOrbit q = 6 at h6
      rcases h234 with (h2 | h3) | h4
      · change TauCeti.cardStabilizerOnOrbit q = 2 at h2; omega
      · change TauCeti.cardStabilizerOnOrbit q = 3 at h3; omega
      · change TauCeti.cardStabilizerOnOrbit q = 4 at h4; omega
  have hfin2 := hfinS 2 (by simp)
  have hfin3 := hfinS 3 (by simp)
  have hfin4 := hfinS 4 (by simp)
  have hfin6 := hfinS 6 (by simp)
  rw [hunion, finsum_mem_union hdisj2346 ((hfin2.union hfin3).union hfin4) hfin6,
    finsum_mem_union hdisj234 (hfin2.union hfin3) hfin4,
    finsum_mem_union hdisj23 hfin2 hfin3,
    hsumS 2 hfin2, hsumS 3 hfin3, hsumS 4 hfin4, hsumS 6 hfin6]
  ring

end ModularForm
