module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Holomorphic
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite

import Mathlib.Data.Nat.Squarefree
import PaperLib.NumberTheory.LanglandsTrace.SelbergScattering
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.FiniteIndex
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Projective Moonshine Group Structure ($X_0(N)^+$)

Group-theoretic, cusp, and stabilizer structure for the projective moonshine group
`(moonshineGroup N).detOnePSLImage` ($\Gamma_0(N)^+ / \{\pm 1\}$).

## Main declarations

- `ModularForm.moonshineCurve`: the compactified modular curve $X_0(N)^+$.
- `ModularForm.isArithmetic_moonshineGroup`, `ModularForm.discreteTopology_moonshinePSL`,
  `ModularForm.isCofinite_moonshinePSL`, `ModularForm.gamma0PSL_le_moonshinePSL`.
- `ModularForm.moonshinePSLExactDivisorHom`, `ModularForm.surjective_moonshinePSLExactDivisorHom`,
  `ModularForm.ker_moonshinePSLExactDivisorHom`, `ModularForm.index_gamma0PSL_in_moonshinePSL`.
- `ModularForm.card_cuspOrbit_moonshineGroup`: $X_0(N)^+$ has a unique cusp for squarefree $N > 0$.
- `ModularForm.card_stabilizer_moonshinePSL_eq`, `ModularForm.exactDivisor_of_dvd_of_squarefree`.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Complex Matrix Matrix.SpecialLinearGroup Real Subgroup UpperHalfPlane
open PaperLib.AutomorphicForm
open scoped MatrixGroups Pointwise TauCeti.ExactDivisor

/-- The compactified modular curve $X_0(N)^+$ associated with the projective moonshine group
`(moonshineGroup N).detOnePSLImage`. -/
abbrev moonshineCurve (N : ℕ) : Type :=
  (moonshineGroup N).detOnePSLImage.CompactifiedQuotient

/-- For every level $N > 0$, `moonshineGroup N` is an arithmetic subgroup of `GL (Fin 2) ℝ`. -/
theorem isArithmetic_moonshineGroup (N : ℕ) [NeZero N] :
    (moonshineGroup N).IsArithmetic := by
  have hle := gamma0_le_moonshineGroup N
  have hfin₁ : (moonshineGroup N).IsFiniteRelIndex
      (CongruenceSubgroup.Gamma0 N |>.map (mapGL ℝ)) :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex_eq_one.mpr hle]; norm_num)
  have hfin₂ : (CongruenceSubgroup.Gamma0 N |>.map (mapGL ℝ)).IsFiniteRelIndex
      (moonshineGroup N) :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex, index_gamma0_in_moonshineGroup N]; positivity)
  exact ⟨Subgroup.Commensurable.trans ⟨hfin₁, hfin₂⟩ Subgroup.IsArithmetic.is_commensurable⟩

/-- For every level $N \in \mathbb{N}$, the projective moonshine group
`(moonshineGroup N).detOnePSLImage` is discrete in `PSL(2, ℝ)`. -/
instance discreteTopology_moonshinePSL (N : ℕ) :
    DiscreteTopology (moonshineGroup N).detOnePSLImage := by
  by_cases h0 : N = 0
  · subst h0
    have hle : (moonshineGroup 0).detOnePSLImage ≤
        (CongruenceSubgroup.Gamma0 1).map _root_.sl2zToPSL2R := by
      intro p hp
      obtain ⟨g, ⟨e, he, M, hM, rfl⟩, rfl⟩ := Subgroup.mem_detOnePSLImage_iff.mp hp
      have he1 : e = 1 := by
        have hcop := he.coprime
        simp only [Nat.zero_div, Nat.coprime_zero_right] at hcop
        exact hcop
      have hM1 : TauCeti.IsAtkinLehnerMatrix 0 1 M := he1 ▸ hM
      let γ : SL(2, ℤ) := ⟨M, by simpa using hM1.det_eq⟩
      refine ⟨γ, Subsingleton.elim _ _, ?_⟩
      apply eq_of_smul_eq_smul (α := ℍ); intro z
      rw [UpperHalfPlane.glPosToPSL2R_smul, UpperHalfPlane.sl2zToPSL2R_smul]
      have hEq : atkinLehnerGL 0 e M hM he.pos = mapGL ℝ γ :=
        (atkinLehnerGL_congr he1 rfl).trans (atkinLehnerGL_one_eq_mapGL γ hM1)
      change mapGL ℝ γ • z = atkinLehnerGL 0 e M hM he.pos • z
      rw [hEq]
    exact DiscreteTopology.of_subset
      (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma0 1)) hle
  · have : NeZero N := ⟨h0⟩
    have := isArithmetic_moonshineGroup N
    exact Subgroup.discreteTopology_detOnePSLImage (moonshineGroup N)

/-- For every $N > 0$, `(moonshineGroup N).detOnePSLImage` is a cofinite Fuchsian group. -/
theorem isCofinite_moonshinePSL {N : ℕ} (hN : 0 < N) :
    (moonshineGroup N).detOnePSLImage.IsCofinite := by
  have : NeZero N := ⟨hN.ne'⟩
  have := isArithmetic_moonshineGroup N
  exact Subgroup.isCofinite_detOnePSLImage (moonshineGroup N)

/-- For every level $N$, the projective image of $\Gamma_0(N)$ is contained in the projective
moonshine group `(moonshineGroup N).detOnePSLImage`. -/
theorem gamma0PSL_le_moonshinePSL (N : ℕ) :
    (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R ≤ (moonshineGroup N).detOnePSLImage :=
  Subgroup.map_sl2zToPSL2R_le_detOnePSLImage (gamma0_le_moonshineGroup N)

private lemma moonshineExactDivisorHom_eq_of_glPosToPSL2R_eq {N : ℕ}
    {g₁ g₂ : moonshineGroup N}
    (h : glPosToPSL2R ⟨g₁.1, HasDetOne.le_glPos (moonshineGroup N) g₁.2⟩ =
        glPosToPSL2R ⟨g₂.1, HasDetOne.le_glPos (moonshineGroup N) g₂.2⟩) :
    moonshineExactDivisorHom N g₁ = moonshineExactDivisorHom N g₂ := by
  have hcent : (g₁⁻¹ * g₂ : moonshineGroup N).1 ∈ Subgroup.center (GL (Fin 2) ℝ) := by
    refine UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun z ↦ ?_
    change (g₁.1⁻¹ * g₂.1) • z = z
    rw [mul_smul, inv_smul_eq_iff]
    have h1 := UpperHalfPlane.glPosToPSL2R_smul
      ⟨g₁.1, HasDetOne.le_glPos (moonshineGroup N) g₁.2⟩ z
    have h2 := UpperHalfPlane.glPosToPSL2R_smul
      ⟨g₂.1, HasDetOne.le_glPos (moonshineGroup N) g₂.2⟩ z
    change (⟨g₂.1, HasDetOne.le_glPos (moonshineGroup N) g₂.2⟩ : GL(2, ℝ)⁺) • z =
      (⟨g₁.1, HasDetOne.le_glPos (moonshineGroup N) g₁.2⟩ : GL(2, ℝ)⁺) • z
    rw [← h1, ← h2, h]
  obtain ⟨c, hcs⟩ := Matrix.GeneralLinearGroup.center_eq_range_scalar.le hcent
  have hc2 : (c : ℝ) ^ 2 = 1 := by
    have hdet := congrArg (fun m : GL (Fin 2) ℝ ↦ (m.det : ℝ)) hcs
    have hdet1 : ((g₁⁻¹ * g₂ : moonshineGroup N).1.det : ℝ) = 1 :=
      congrArg Units.val (det_eq_one_of_mem_moonshineGroup (g₁⁻¹ * g₂).2)
    rw [hdet1] at hdet
    simpa [sq] using hdet
  have hmem_ker : g₁⁻¹ * g₂ ∈ (moonshineExactDivisorHom N).ker := by
    rw [ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf]
    rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
    · have h1 : (g₁⁻¹ * g₂ : moonshineGroup N).1 = 1 := by
        rw [← hcs]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hc1]
      rw [h1]; exact Subgroup.one_mem _
    · have hm1 : (g₁⁻¹ * g₂ : moonshineGroup N).1 = mapGL ℝ (-1 : SL(2, ℤ)) := by
        rw [← hcs]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hc1]
      rw [hm1]; exact Subgroup.mem_map_of_mem _ (by simp [CongruenceSubgroup.Gamma0_mem])
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem_ker
  exact hmem_ker

/-- Canonical surjective homomorphism from the projective moonshine group
`(moonshineGroup N).detOnePSLImage` onto `TauCeti.Nat.ExactDivisor N`, factoring
`moonshineExactDivisorHom N` through `glPosToPSL2R`. -/
noncomputable def moonshinePSLExactDivisorHom (N : ℕ) :
    (moonshineGroup N).detOnePSLImage →* TauCeti.Nat.ExactDivisor N where
  toFun p :=
    let h := Subgroup.mem_detOnePSLImage_iff.mp p.2
    moonshineExactDivisorHom N ⟨h.choose, h.choose_spec.1⟩
  map_one' := by
    have h := Subgroup.mem_detOnePSLImage_iff.mp (1 : (moonshineGroup N).detOnePSLImage).2
    refine (moonshineExactDivisorHom_eq_of_glPosToPSL2R_eq (N := N)
      (g₁ := ⟨h.choose, h.choose_spec.1⟩) (g₂ := 1) ?_).trans (map_one _)
    rw [h.choose_spec.2]
    exact (map_one glPosToPSL2R).symm
  map_mul' p₁ p₂ := by
    have h₁ := Subgroup.mem_detOnePSLImage_iff.mp p₁.2
    have h₂ := Subgroup.mem_detOnePSLImage_iff.mp p₂.2
    have h₁₂ := Subgroup.mem_detOnePSLImage_iff.mp (p₁ * p₂).2
    let g₁ : moonshineGroup N := ⟨h₁.choose, h₁.choose_spec.1⟩
    let g₂ : moonshineGroup N := ⟨h₂.choose, h₂.choose_spec.1⟩
    let g₁₂ : moonshineGroup N := ⟨h₁₂.choose, h₁₂.choose_spec.1⟩
    have heq : glPosToPSL2R ⟨g₁₂.1, HasDetOne.le_glPos (moonshineGroup N) g₁₂.2⟩ =
        glPosToPSL2R ⟨(g₁ * g₂).1, HasDetOne.le_glPos (moonshineGroup N) (g₁ * g₂).2⟩ := by
      have hm : (⟨(g₁ * g₂).1, HasDetOne.le_glPos (moonshineGroup N) (g₁ * g₂).2⟩ : GL(2, ℝ)⁺) =
          ⟨g₁.1, HasDetOne.le_glPos (moonshineGroup N) g₁.2⟩ *
          ⟨g₂.1, HasDetOne.le_glPos (moonshineGroup N) g₂.2⟩ := rfl
      rw [hm, map_mul, h₁.choose_spec.2, h₂.choose_spec.2, h₁₂.choose_spec.2]; rfl
    exact (moonshineExactDivisorHom_eq_of_glPosToPSL2R_eq (N := N) (g₁ := g₁₂)
      (g₂ := g₁ * g₂) heq).trans (map_mul _ _ _)

theorem moonshinePSLExactDivisorHom_glPosToPSL2R {N : ℕ} (g : moonshineGroup N) :
    moonshinePSLExactDivisorHom N
      ⟨glPosToPSL2R ⟨g.1, HasDetOne.le_glPos (moonshineGroup N) g.2⟩,
        Subgroup.mem_detOnePSLImage_iff.mpr ⟨g.1, g.2, rfl⟩⟩ =
      moonshineExactDivisorHom N g := by
  dsimp only [moonshinePSLExactDivisorHom, MonoidHom.coe_mk, OneHom.coe_mk]
  have h := Subgroup.mem_detOnePSLImage_iff.mp
    (Subgroup.mem_detOnePSLImage_iff.mpr ⟨g.1, g.2, rfl⟩ :
      glPosToPSL2R ⟨g.1, HasDetOne.le_glPos (moonshineGroup N) g.2⟩ ∈
        (moonshineGroup N).detOnePSLImage)
  exact moonshineExactDivisorHom_eq_of_glPosToPSL2R_eq (g₁ := ⟨h.choose, h.choose_spec.1⟩)
    (g₂ := g) h.choose_spec.2

/-- `moonshinePSLExactDivisorHom N` is surjective onto `TauCeti.Nat.ExactDivisor N`. -/
theorem surjective_moonshinePSLExactDivisorHom (N : ℕ) :
    Function.Surjective (moonshinePSLExactDivisorHom N) := fun ⟨e, he⟩ ↦ by
  let M := TauCeti.atkinLehnerMatrix N e
  have hM := TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix he
  let g : moonshineGroup N := ⟨atkinLehnerGL N e M hM he.pos,
    atkinLehnerGL_mem_moonshineGroup he M hM⟩
  refine ⟨⟨glPosToPSL2R ⟨g.1, HasDetOne.le_glPos (moonshineGroup N) g.2⟩,
    Subgroup.mem_detOnePSLImage_iff.mpr ⟨g.1, g.2, rfl⟩⟩, ?_⟩
  rw [moonshinePSLExactDivisorHom_glPosToPSL2R (g := g)]
  exact moonshineExactDivisorHom_atkinLehnerGL he M hM

/-- The kernel of `moonshinePSLExactDivisorHom N` is precisely the projective image of
$\Gamma_0(N)$ inside `(moonshineGroup N).detOnePSLImage`. -/
theorem ker_moonshinePSLExactDivisorHom (N : ℕ) :
    (moonshinePSLExactDivisorHom N).ker =
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
        (moonshineGroup N).detOnePSLImage := by
  ext ⟨p, hp⟩
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_detOnePSLImage_iff.mp hp
  have hval := moonshinePSLExactDivisorHom_glPosToPSL2R (N := N) ⟨g, hg⟩
  constructor
  · intro hker
    rw [hval] at hker
    have hmem : (⟨g, hg⟩ : moonshineGroup N) ∈ (moonshineExactDivisorHom N).ker := hker
    rw [ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf] at hmem
    rw [← Subgroup.detOnePSLImage_map_mapGL (CongruenceSubgroup.Gamma0 N)]
    exact Subgroup.mem_detOnePSLImage_iff.mpr ⟨g, hmem, rfl⟩
  · intro hmem
    rw [← Subgroup.detOnePSLImage_map_mapGL (CongruenceSubgroup.Gamma0 N)] at hmem
    obtain ⟨g', hg', hEq⟩ := Subgroup.mem_detOnePSLImage_iff.mp hmem
    have hEq' := moonshineExactDivisorHom_eq_of_glPosToPSL2R_eq (N := N)
      (g₁ := ⟨g, hg⟩) (g₂ := ⟨g', gamma0_le_moonshineGroup N hg'⟩) hEq.symm
    have hk' : (⟨g', gamma0_le_moonshineGroup N hg'⟩ : moonshineGroup N) ∈
        (moonshineExactDivisorHom N).ker := by
      rw [ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf]; exact hg'
    rw [hval, hEq']; exact hk'

/-- Exact projective index
$[\Gamma_0(N)^+ / \{\pm 1\} : \Gamma_0(N) / \{\pm 1\}] = 2^{\omega(N)}$. -/
theorem index_gamma0PSL_in_moonshinePSL (N : ℕ) :
    (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
      (moonshineGroup N).detOnePSLImage).index = 2 ^ N.primeFactors.card := by
  rw [← ker_moonshinePSLExactDivisorHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_moonshinePSLExactDivisorHom N),
    Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_congr (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

instance finite_exactDivisor (N : ℕ) : Finite (TauCeti.Nat.ExactDivisor N) :=
  Finite.of_equiv (N.primeFactors.powerset : Finset (Finset ℕ))
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset).trans
      (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N).symm)

theorem card_exactDivisor (N : ℕ) :
    Nat.card (TauCeti.Nat.ExactDivisor N) = 2 ^ N.primeFactors.card := by
  rw [Nat.card_congr (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

theorem moonshinePSL_normalizes_gamma0PSL (N : ℕ)
    (g : (moonshineGroup N).detOnePSLImage) :
    ConjAct.toConjAct (g : PSL(2, ℝ)) • ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) =
      (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R := by
  have hnorm : (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
      (moonshineGroup N).detOnePSLImage).Normal := by
    rw [← ker_moonshinePSLExactDivisorHom]; infer_instance
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv]
  constructor
  · intro hy
    have hmem : (⟨g.1⁻¹ * y * g.1, gamma0PSL_le_moonshinePSL N hy⟩ :
        (moonshineGroup N).detOnePSLImage) ∈
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
          (moonshineGroup N).detOnePSLImage := hy
    have hconj := hnorm.conj_mem _ hmem g
    have hval : (g * ⟨g.1⁻¹ * y * g.1, gamma0PSL_le_moonshinePSL N hy⟩ * g⁻¹ :
        (moonshineGroup N).detOnePSLImage).1 = y := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
    simpa [Subgroup.mem_subgroupOf, hval] using hconj
  · intro hy
    have hmem : (⟨y, gamma0PSL_le_moonshinePSL N hy⟩ : (moonshineGroup N).detOnePSLImage) ∈
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
          (moonshineGroup N).detOnePSLImage := hy
    have hconj := hnorm.conj_mem _ hmem g⁻¹
    simpa [Subgroup.mem_subgroupOf] using hconj

private lemma glPosToPSL2R_smul_onePoint_of_det_eq_one {h : GL (Fin 2) ℝ}
    (hdet : (h.det : ℝ) = 1) (hh : h ∈ GL(2, ℝ)⁺) (x : OnePoint ℝ) :
    glPosToPSL2R ⟨h, hh⟩ • x = h • x := by
  rw [glPosToPSL2R_apply, OnePoint.pslMk_smul]
  have hmap : mapGL ℝ (glPosToSL2R ⟨h, hh⟩) = h := by
    apply Units.ext
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, glPosToSL2R_coe_matrix, hdet]
  change (mapGL ℝ (glPosToSL2R ⟨h, hh⟩) : GL (Fin 2) ℝ) • x = h • x
  rw [hmap]

/-- For every squarefree $N > 0$, `(moonshineGroup N).detOnePSLImage` has a unique cusp orbit. -/
theorem card_cuspOrbit_moonshineGroup {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    Nat.card (moonshineGroup N).detOnePSLImage.CuspOrbit = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hsingle := (isCofiniteOneCuspGroup_moonshineGroup hN hsq).isSingleCuspAtInfty
  have : ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).IsFiniteRelIndex
      (moonshineGroup N).detOnePSLImage :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [Subgroup.relIndex, index_gamma0PSL_in_moonshinePSL N]; positivity)
  have hinf_cusp : (OnePoint.infty : OnePoint ℝ) ∈
      (moonshineGroup N).detOnePSLImage.cuspPoints := by
    rw [Subgroup.mem_cuspPoints]
    have hT := (CongruenceSubgroup.Gamma0 N).isCuspPoint_map_sl2zToPSL2R_smul_infty 1
    simp only [map_one, one_smul] at hT
    exact hT.mono (gamma0PSL_le_moonshinePSL N)
  let C₀ : (moonshineGroup N).detOnePSLImage.CuspOrbit :=
    (moonshineGroup N).detOnePSLImage.cuspOrbitMk ⟨OnePoint.infty, hinf_cusp⟩
  have hsub : Subsingleton (moonshineGroup N).detOnePSLImage.CuspOrbit := by
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    suffices h : ∀ C : (moonshineGroup N).detOnePSLImage.CuspOrbit, C = C₀ by
      rw [h C₁, h C₂]
    intro C
    obtain ⟨⟨c, hc⟩, rfl⟩ := (moonshineGroup N).detOnePSLImage.cuspOrbitMk_surjective C
    have hcΔ : ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).IsCuspPoint c :=
      (Subgroup.isCuspPoint_iff_of_isFiniteRelIndex (gamma0PSL_le_moonshinePSL N)).mpr
        (Subgroup.mem_cuspPoints.mp hc)
    obtain ⟨⟨p, g, rfl⟩, rfl⟩ :=
      ((CongruenceSubgroup.Gamma0 N).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty c).mp hcΔ
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    have hp_eq : psl2zToPSL2R (QuotientGroup.mk a) = _root_.sl2zToPSL2R a := psl2zToPSL2R_mk a
    have ha_eq : (⟨psl2zToPSL2R (QuotientGroup.mk a), ⟨QuotientGroup.mk a, rfl⟩⟩ :
        psl2zToPSL2R.range) • (OnePoint.infty : OnePoint ℝ) =
        mapGL ℝ a • (OnePoint.infty : OnePoint ℝ) := by
      change psl2zToPSL2R (QuotientGroup.mk a) • (OnePoint.infty : OnePoint ℝ) = _
      rw [hp_eq, sl2zToPSL2R_apply, OnePoint.pslMk_smul]; rfl
    have hcusp_gl : IsCusp ((⟨psl2zToPSL2R (QuotientGroup.mk a), ⟨QuotientGroup.mk a, rfl⟩⟩ :
        psl2zToPSL2R.range) • (OnePoint.infty : OnePoint ℝ)) (moonshineGroup N) :=
      IsCusp.mono (gamma0_le_moonshineGroup N)
        (AutomorphicForm.isCusp_of_rat_gamma0GL hN _
          (isCusp_SL2Z_iff'.mpr ⟨a, ha_eq⟩))
    obtain ⟨h, hh, hhc⟩ := ((isSingleCuspAtInfty_iff _).mp hsingle).2 _ hcusp_gl
    have hhi : h⁻¹ ∈ moonshineGroup N := Subgroup.inv_mem _ hh
    have hp_h : glPosToPSL2R ⟨h⁻¹, HasDetOne.le_glPos (moonshineGroup N) hhi⟩ ∈
        (moonshineGroup N).detOnePSLImage :=
      Subgroup.mem_detOnePSLImage_iff.mpr ⟨h⁻¹, hhi, rfl⟩
    apply Subtype.ext
    rw [Subgroup.cuspOrbitMk_val, Subgroup.cuspOrbitMk_val]
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨⟨_, hp_h⟩, ?_⟩
    change glPosToPSL2R ⟨h⁻¹, HasDetOne.le_glPos (moonshineGroup N) hhi⟩ •
        (OnePoint.infty : OnePoint ℝ) = _
    rw [glPosToPSL2R_smul_onePoint_of_det_eq_one
      (congrArg Units.val (det_eq_one_of_mem_moonshineGroup hhi))]
    exact inv_smul_eq_iff.mpr hhc.symm
  have : Unique (moonshineGroup N).detOnePSLImage.CuspOrbit := uniqueOfSubsingleton C₀
  exact Nat.card_unique

theorem card_mul_eq_card_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (k : ℕ) (hfib : ∀ b : β, Nat.card { a : α // f a = b } = k) :
    k * Nat.card β = Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have h1 : Nat.card α = ∑ b : β, Nat.card { a : α // f a = b } := by
    rw [Nat.card_eq_fintype_card, Fintype.card,
      Finset.card_eq_sum_card_fiberwise (f := f) (fun a _ ↦ Finset.mem_univ (f a))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    mul_comm]

/-- The stabilizer of $z \in \mathbb{H}$ in `(moonshineGroup N).detOnePSLImage` has order equal to
the product of its $\Gamma_0(N)/\{\pm 1\}$-stabilizer order and the order of its image under
`moonshinePSLExactDivisorHom N`. -/
theorem card_stabilizer_moonshinePSL_eq {N : ℕ} (z : ℍ) :
    Nat.card (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z) =
      Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) *
        Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
          (moonshinePSLExactDivisorHom N)) := by
  let Γ := (moonshineGroup N).detOnePSLImage
  let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
  let φ : MulAction.stabilizer Γ z →* TauCeti.Nat.ExactDivisor N :=
    (moonshinePSLExactDivisorHom N).comp (MulAction.stabilizer Γ z).subtype
  have hrange : φ.range = (MulAction.stabilizer Γ z).map (moonshinePSLExactDivisorHom N) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker_equiv : φ.ker ≃ MulAction.stabilizer Δ z :=
    { toFun := fun ⟨⟨g, hg⟩, hker⟩ ↦
        ⟨⟨g.1, by
            have hk : g ∈ (moonshinePSLExactDivisorHom N).ker := hker
            rw [ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf] at hk
            exact hk⟩, hg⟩
      invFun := fun ⟨⟨g, hδ⟩, hgz⟩ ↦
        ⟨⟨⟨g, gamma0PSL_le_moonshinePSL N hδ⟩, hgz⟩, by
          change (⟨g, gamma0PSL_le_moonshinePSL N hδ⟩ : Γ) ∈ (moonshinePSLExactDivisorHom N).ker
          rw [ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf]; exact hδ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange,
    Nat.card_congr hker_equiv, mul_comm] at hlag
  exact hlag

private lemma card_le_two_of_isCyclic_of_sq_eq_one {G : Type*} [Group G] [IsCyclic G]
    (hsq : ∀ x : G, x * x = 1) : Nat.card G ≤ 2 := by
  classical
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have hsub : ∀ x : G, x = 1 ∨ x = a := fun x ↦ by
    obtain ⟨n, rfl⟩ := ha x
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      dsimp only
      rw [← two_mul, _root_.zpow_mul, zpow_two, hsq a, _root_.one_zpow]
    · right
      dsimp only
      rw [_root_.zpow_add, _root_.zpow_mul, zpow_two, hsq a, _root_.one_zpow, one_mul, zpow_one]
  have hfin : Finite G := by
    refine Finite.of_injective (fun x : G ↦ if x = 1 then false else true) fun x y hxy ↦ ?_
    rcases hsub x with rfl | rfl <;> rcases hsub y with rfl | rfl <;> simp_all
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card G = (Finset.univ : Finset G).card := rfl
    _ ≤ ({1, a} : Finset G).card :=
      Finset.card_le_card fun x _ ↦ by simpa using hsub x
    _ ≤ 2 := Finset.card_le_two

theorem card_map_stabilizer_moonshinePSL_le_two {N : ℕ} (z : ℍ) :
    Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
      (moonshinePSLExactDivisorHom N)) ≤ 2 := by
  have : Finite (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  have : IsCyclic (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z) :=
    Subgroup.isCyclic_stabilizer (moonshineGroup N).detOnePSLImage z
  let φ : MulAction.stabilizer (moonshineGroup N).detOnePSLImage z →*
      ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) :=
    (moonshinePSLExactDivisorHom N).subgroupMap (MulAction.stabilizer _ z)
  have hsurj : Function.Surjective φ := fun ⟨d, hd⟩ ↦ by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hd
    exact ⟨⟨g, hg⟩, rfl⟩
  have : IsCyclic ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
      (moonshinePSLExactDivisorHom N)) :=
    isCyclic_of_surjective φ hsurj
  refine card_le_two_of_isCyclic_of_sq_eq_one fun ⟨d, _⟩ ↦ ?_
  apply Subtype.ext
  exact mul_inv_cancel d

/-- For squarefree $N$, every divisor $d \mid N$ is an exact divisor $d \parallel N$. -/
theorem exactDivisor_of_dvd_of_squarefree {N d : ℕ} (hsq : Squarefree N) (hd : d ∣ N) :
    d ∥ N := by
  refine ⟨hd, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [zero_dvd_iff] at hd
    exact absurd (hd ▸ hsq) (by simp)
  · exact Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ hsq)

/-- Canonical projection from $\Gamma_0(N)/\{\pm 1\}$-orbits on $\mathbb{H}$ to
`(moonshineGroup N).detOnePSLImage`-orbits on $\mathbb{H}$. -/
noncomputable def gamma0ToMoonshineOrbit (N : ℕ) :
    MulAction.orbitRel.Quotient ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ →
      MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ :=
  Quotient.map' id fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ ⟨⟨g, gamma0PSL_le_moonshinePSL N hg⟩, h⟩

private noncomputable def fiber_gamma0ToMoonshineOrbit_equiv {N : ℕ} (z : ℍ) :
    let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
      (moonshinePSLExactDivisorHom N)
    { q : MulAction.orbitRel.Quotient ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        gamma0ToMoonshineOrbit N q = Quotient.mk'' z } ≃
      (TauCeti.Nat.ExactDivisor N ⧸ H) := by
  intro H
  let Γ := (moonshineGroup N).detOnePSLImage
  let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
  let sec (d : TauCeti.Nat.ExactDivisor N) : Γ :=
    (surjective_moonshinePSLExactDivisorHom N d).choose
  have hsec (d : TauCeti.Nat.ExactDivisor N) : moonshinePSLExactDivisorHom N (sec d) = d :=
    (surjective_moonshinePSLExactDivisorHom N d).choose_spec
  let toOrb : TauCeti.Nat.ExactDivisor N ⧸ H →
      { q : MulAction.orbitRel.Quotient Δ ℍ // gamma0ToMoonshineOrbit N q = Quotient.mk'' z } :=
    Quotient.lift
      (fun d : TauCeti.Nat.ExactDivisor N ↦
        (⟨Quotient.mk'' ((sec d).1 • z), by
          change Quotient.mk'' ((sec d).1 • z) = Quotient.mk'' z
          exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨sec d, rfl⟩)⟩ :
          { q : MulAction.orbitRel.Quotient Δ ℍ //
            gamma0ToMoonshineOrbit N q = Quotient.mk'' z }))
      fun d₁ d₂ hrel ↦ by
        apply Subtype.ext
        have hmem : d₁⁻¹ * d₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        obtain ⟨g, hgz, hgd⟩ := Subgroup.mem_map.mp hmem
        have hker : sec d₁ * g * (sec d₂)⁻¹ ∈ (moonshinePSLExactDivisorHom N).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hgd, hsec, hsec]
          group
        rw [ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf] at hker
        refine Quotient.sound'
          (MulAction.orbitRel_apply.mpr ⟨⟨(sec d₁ * g * (sec d₂)⁻¹ : Γ).1, hker⟩, ?_⟩)
        change ((sec d₁).1 * g.1 * (sec d₂).1⁻¹) • ((sec d₂).1 • z) = (sec d₁).1 • z
        have hgz' : g.1 • z = z := hgz
        rw [mul_smul, mul_smul, inv_smul_smul, hgz']
  have hbij : Function.Bijective toOrb := by
    constructor
    · intro x₁ x₂ hx
      refine QuotientGroup.induction_on x₁
        (fun d₁ ↦ QuotientGroup.induction_on x₂ (fun d₂ h ↦ ?_)) hx
      have hq : (Quotient.mk'' ((sec d₁).1 • z) : MulAction.orbitRel.Quotient Δ ℍ) =
          Quotient.mk'' ((sec d₂).1 • z) :=
        congrArg Subtype.val h
      obtain ⟨⟨δ, hδ⟩, hδz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
      let gδ : Γ := ⟨δ, gamma0PSL_le_moonshinePSL N hδ⟩
      have hstab : (sec d₁)⁻¹ * gδ * sec d₂ ∈ MulAction.stabilizer Γ z := by
        change ((sec d₁).1⁻¹ * δ * (sec d₂).1) • z = z
        rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact hδz
      have hmap : moonshinePSLExactDivisorHom N ((sec d₁)⁻¹ * gδ * sec d₂) = d₁⁻¹ * d₂ := by
        have hk : moonshinePSLExactDivisorHom N gδ = 1 := by
          rw [← MonoidHom.mem_ker, ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf]
          exact hδ
        rw [map_mul, map_mul, map_inv, hk, mul_one, hsec, hsec]
      exact QuotientGroup.eq.mpr ⟨(sec d₁)⁻¹ * gδ * sec d₂, hstab, hmap⟩
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn' q (fun w hw ↦ ?_) hq
      obtain ⟨g, hgw⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hw)
      let d := moonshinePSLExactDivisorHom N g
      refine ⟨QuotientGroup.mk d, Subtype.ext ?_⟩
      have hker : sec d * g⁻¹ ∈ (moonshinePSLExactDivisorHom N).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hsec]
        exact mul_inv_cancel d
      rw [ker_moonshinePSLExactDivisorHom, Subgroup.mem_subgroupOf] at hker
      refine Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨(sec d * g⁻¹ : Γ).1, hker⟩, ?_⟩)
      change ((sec d).1 * g.1⁻¹) • w = (sec d).1 • z
      have hgw' : g.1 • z = w := hgw
      rw [← hgw', mul_smul, inv_smul_smul]
  exact (Equiv.ofBijective toOrb hbij).symm

/-- The fiber of `gamma0ToMoonshineOrbit N` over the orbit of $z$ has cardinality
$2^{\omega(N)} / |\mathrm{im}(\mathrm{Stab}_{\Gamma_0(N)^+}(z))|$. -/
theorem card_fiber_gamma0ToMoonshineOrbit {N : ℕ} (z : ℍ) :
    Nat.card { q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          gamma0ToMoonshineOrbit N q = Quotient.mk'' z } *
      Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N)) = 2 ^ N.primeFactors.card := by
  let H := (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
    (moonshinePSLExactDivisorHom N)
  rw [Nat.card_congr (fiber_gamma0ToMoonshineOrbit_equiv z)]
  change Nat.card (TauCeti.Nat.ExactDivisor N ⧸ H) * Nat.card H = 2 ^ N.primeFactors.card
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup H, card_exactDivisor]

theorem card_stabilizer_gamma0_eq_of_gamma0ToMoonshineOrbit_eq {N : ℕ} {z w : ℍ}
    (h : gamma0ToMoonshineOrbit N (Quotient.mk'' z) = Quotient.mk'' w) :
    Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) =
      Nat.card (MulAction.stabilizer ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) w) := by
  obtain ⟨g, hgw⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' h)
  have hgw' : g.1 • w = z := hgw
  let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
  have hnorm : ∀ x : PSL(2, ℝ), x ∈ Δ ↔ g.1 * x * g.1⁻¹ ∈ Δ := fun x ↦ by
    have hn := moonshinePSL_normalizes_gamma0PSL N g
    have hmem : g.1 * x * g.1⁻¹ ∈ ConjAct.toConjAct g.1 • Δ ↔ x ∈ Δ := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp [ConjAct.smul_def, mul_assoc]
    rw [hn] at hmem; exact hmem.symm
  refine Nat.card_congr
    { toFun := fun ⟨⟨x, hx⟩, hxz⟩ ↦
        ⟨⟨g.1⁻¹ * x * g.1,
            (hnorm (g.1⁻¹ * x * g.1)).mpr (by
              rw [show g.1 * (g.1⁻¹ * x * g.1) * g.1⁻¹ = x by group]; exact hx)⟩, by
          change (g.1⁻¹ * x * g.1) • w = w
          rw [mul_smul, mul_smul, hgw', inv_smul_eq_iff, hgw']
          exact MulAction.mem_stabilizer_iff.mp hxz⟩
      invFun := fun ⟨⟨y, hy⟩, hyw⟩ ↦
        ⟨⟨g.1 * y * g.1⁻¹, (hnorm y).mp hy⟩, by
          change (g.1 * y * g.1⁻¹) • z = z
          rw [← hgw', mul_smul, mul_smul, inv_smul_smul]
          exact congrArg (g.1 • ·) (MulAction.mem_stabilizer_iff.mp hyw)⟩
      left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by apply Subtype.ext; apply Subtype.ext; group
      right_inv := fun ⟨⟨y, _⟩, _⟩ ↦ by apply Subtype.ext; apply Subtype.ext; group }

theorem map_stabilizer_eq_of_gamma0ToMoonshineOrbit_eq {N : ℕ} {z w : ℍ}
    (h : gamma0ToMoonshineOrbit N (Quotient.mk'' z) = Quotient.mk'' w) :
    (MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
        (moonshinePSLExactDivisorHom N) =
      (MulAction.stabilizer (moonshineGroup N).detOnePSLImage w).map
        (moonshinePSLExactDivisorHom N) := by
  obtain ⟨g, hgw⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' h)
  have hgw' : g.1 • w = z := hgw
  ext d
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨s, hsz, rfl⟩
    refine ⟨g⁻¹ * s * g, ?_, ?_⟩
    · change (g.1⁻¹ * s.1 * g.1) • w = w
      rw [mul_smul, mul_smul, hgw', inv_smul_eq_iff, hgw']
      exact MulAction.mem_stabilizer_iff.mp hsz
    · rw [map_mul, map_mul, map_inv, mul_comm (moonshinePSLExactDivisorHom N g)⁻¹,
        mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨s, hsw, rfl⟩
    refine ⟨g * s * g⁻¹, ?_, ?_⟩
    · change (g.1 * s.1 * g.1⁻¹) • z = z
      rw [← hgw', mul_smul, mul_smul, inv_smul_smul]
      exact congrArg (g.1 • ·) (MulAction.mem_stabilizer_iff.mp hsw)
    · rw [map_mul, map_mul, map_inv, mul_comm (moonshinePSLExactDivisorHom N g),
        mul_assoc, mul_inv_cancel, mul_one]


end ModularForm
