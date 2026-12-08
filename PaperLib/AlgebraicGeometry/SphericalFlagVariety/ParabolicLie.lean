module
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.GenericTransitivity
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.Height
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.DiagramAutomorphism.Root.Subgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Dimension
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Weyl
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Parabolic Lie Subalgebras and Lie-Algebraic Double-Flag Sphericity

For a valid Dynkin type `t : DynkinType`, this module builds the Lie-algebraic framework for
spherical double flag varieties over `ℚ` (Chevalley basis, parabolic height, parabolic root sets,
rational parabolic subalgebra), over any field `K` (the linear-algebraic surjectivity criterion),
and over any field `K` of characteristic zero (`K ⊗[ℚ] t.lieAlgebra ht`, parabolic and Borel Lie
subalgebras, inner automorphism group, and `IsLieSphericalDoubleFlag`; no `[IsAlgClosed K]` needed).

## Main declarations

Under `TauCeti.DynkinType`:
- Chevalley basis and dimensions: `chevalleyVec`, `chevalleyBasis`, `chevalleyBasisK`,
  `instModuleFiniteLieAlgebraBaseChange`, `finrank_lieAlgebra_baseChange`.
- Parabolic roots and subalgebras: `parabolicHeight`, `parabolicRootSet`, `leviPosRootSet`,
  `leviNegRootSet`, `parabolicLieSubalgebraRat`, `parabolicLieSubalgebra`, `borelLieSubalgebra`,
  `two_mul_ncard_posRoots`, `ncard_parabolicRootSet`, `finrank_parabolicLieSubalgebra`,
  `finrank_borelLieSubalgebra`.
- Inner automorphisms: `rootExpAut`, `rootExpGL`, `innerAutGroup`, `innerAutLieEquiv`, `weylGL`,
  `rootExpGL_mem_innerAutGroup`, `weylGL_mem_innerAutGroup`.
- Lie-algebraic sphericity and witness: `exists_sub_pair_iff_sup_and_inf`,
  `IsLieSphericalDoubleFlag`, `isLieSphericalDoubleFlag_iff_sup_and_inf`,
  `isLieSphericalDoubleFlag_mono`, `diagramLieEquivK`,
  `ncard_posRoots_le_two_mul_ncard_leviPosRootSet_add_rank_of_isLieSphericalDoubleFlag`,
  `isLieSphericalDoubleFlag_diagramSymmetry_iff`, `witness_A1_and_A2_rat`.
-/

public section

open scoped TensorProduct
open LieAlgebra LieAlgebra.IsKilling LieModule

namespace TauCeti.DynkinType

universe u

noncomputable section

variable {t : DynkinType} {ht : t.Valid}

/-! ### Chevalley basis of `t.lieAlgebra ht` and its scalar extension -/

section ChevalleyBasis

variable (t ht)

/-- The indexing vector family `(h_i, e_γ)` of the Chevalley basis of `t.lieAlgebra ht`. -/
@[expose] def chevalleyVec : Fin t.rank ⊕ Fin t.numRoots → t.lieAlgebra ht
  | .inl i => (t.lieBasis ht).h i
  | .inr γ => t.chevalleySystem ht γ

/-- On `.inl i`, `chevalleyVec` evaluates to the Cartan generator `h_i`. -/
@[simp] theorem chevalleyVec_inl (i : Fin t.rank) :
    t.chevalleyVec ht (.inl i) = (t.lieBasis ht).h i := rfl

/-- On `.inr γ`, `chevalleyVec` evaluates to the Chevalley root vector `e_γ`. -/
@[simp] theorem chevalleyVec_inr (γ : Fin t.numRoots) :
    t.chevalleyVec ht (.inr γ) = t.chevalleySystem ht γ := rfl

/-- The Chevalley family `(h_i, e_γ)` is linearly independent over `ℚ`. -/
theorem linearIndependent_chevalleyVec :
    LinearIndependent ℚ (t.chevalleyVec ht) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : (∑ i : Fin t.rank, c (.inl i) • (t.lieBasis ht).h i) +
      ∑ γ : Fin t.numRoots, c (.inr γ) • t.chevalleySystem ht γ = 0 := by
    simpa only [Fintype.sum_sum_type, chevalleyVec_inl, chevalleyVec_inr] using hc
  let H := t.cartanSubalgebra ht
  let wt : Option (Fin t.numRoots) → (H → ℚ)
    | none => 0
    | some γ => (t.rootEquiv ht γ : Weight ℚ H (t.lieAlgebra ht))
  have hwt_inj : Function.Injective wt := by
    rintro (none | α) (none | β) h
    · rfl
    · exact (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht β) h.symm).elim
    · exact (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht α) h).elim
    · exact congrArg some ((t.rootEquiv ht).injective (Subtype.ext (Weight.ext (congrFun h))))
  have hindep : iSupIndep fun o : Option (Fin t.numRoots) ↦
      (rootSpace H (wt o) : Submodule ℚ (t.lieAlgebra ht)) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr
      (LieModule.iSupIndep_genWeightSpace ℚ H (t.lieAlgebra ht))).comp hwt_inj
  let v : Option (Fin t.numRoots) → t.lieAlgebra ht
    | none => ∑ i : Fin t.rank, c (.inl i) • (t.lieBasis ht).h i
    | some γ => c (.inr γ) • t.chevalleySystem ht γ
  have hv_mem : ∀ o : Option (Fin t.numRoots),
      v o ∈ (rootSpace H (wt o) : Submodule ℚ (t.lieAlgebra ht)) := by
    rintro (none | γ)
    · rw [LieSubmodule.mem_toSubmodule, rootSpace_zero_eq ℚ (t.lieAlgebra ht) H,
        LieSubalgebra.mem_toLieSubmodule]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [← t.coe_cartanBasis ht i]; exact (t.cartanBasis ht i).2
    · exact Submodule.smul_mem _ _ (t.chevalleySystem_mem_rootSpace ht γ)
  have hzero : ∀ o ∈ (Finset.univ : Finset (Option (Fin t.numRoots))), v o = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hindep Finset.univ v
      (fun o _ ↦ hv_mem o) (by rw [Fintype.sum_option]; exact hsum)
  rintro (i | γ)
  · have h0H : (∑ j : Fin t.rank, c (.inl j) • t.cartanBasis ht j : H) = 0 := by
      apply Subtype.ext
      change H.incl (∑ j : Fin t.rank, c (.inl j) • t.cartanBasis ht j) = 0
      rw [map_sum]
      simpa only [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis] using
        hzero none (Finset.mem_univ none)
    exact (Fintype.linearIndependent_iff.mp (t.cartanBasis ht).linearIndependent)
      (fun j ↦ c (.inl j)) h0H i
  · exact (smul_eq_zero.mp (hzero (some γ) (Finset.mem_univ (some γ)))).resolve_right
      (t.isSl2Triple_chevalleySystem ht γ).e_ne_zero

/-- The Chevalley family `(h_i, e_γ)` spans `t.lieAlgebra ht` over `ℚ`. -/
theorem span_chevalleyVec_eq_top :
    Submodule.span ℚ (Set.range (t.chevalleyVec ht)) = ⊤ := by
  let H := t.cartanSubalgebra ht
  have htop : (⨆ χ : Weight ℚ H (t.lieAlgebra ht),
      (rootSpace H χ : Submodule ℚ (t.lieAlgebra ht))) = ⊤ :=
    LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℚ H _)
  rw [eq_top_iff, ← htop, iSup_le_iff]
  intro χ x hx
  by_cases hχ : χ.IsZero
  · rw [LieSubmodule.mem_toSubmodule, hχ.eq, rootSpace_zero_eq ℚ (t.lieAlgebra ht) H,
      LieSubalgebra.mem_toLieSubmodule] at hx
    have hrepr := congrArg H.incl ((t.cartanBasis ht).sum_repr ⟨x, hx⟩)
    rw [map_sum] at hrepr
    change ∑ i, H.incl (((t.cartanBasis ht).repr ⟨x, hx⟩) i • t.cartanBasis ht i) = x at hrepr
    rw [← hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)
  · have hmem : χ ∈ H.root := by simpa [LieSubalgebra.root] using hχ
    let γ := (t.rootEquiv ht).symm ⟨χ, hmem⟩
    have he_mem : t.chevalleySystem ht γ ∈ rootSpace H χ := by
      have hm := t.chevalleySystem_mem_rootSpace ht γ
      rwa [(t.rootEquiv ht).apply_symm_apply ⟨χ, hmem⟩] at hm
    have he_ne : (⟨t.chevalleySystem ht γ, he_mem⟩ : rootSpace H χ) ≠ 0 := fun h0 ↦
      (t.isSl2Triple_chevalleySystem ht γ).e_ne_zero (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨t.chevalleySystem ht γ, he_mem⟩ he_ne).mp
      (finrank_rootSpace_eq_one χ hχ) ⟨x, hx⟩
    have hx_eq : x = c • t.chevalleySystem ht γ := (congrArg Subtype.val hc).symm
    rw [hx_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨.inr γ, rfl⟩)

/-- **The Chevalley basis `(h_i, e_γ)` of the pinned rational Lie algebra `t.lieAlgebra ht`.** -/
def chevalleyBasis : Module.Basis (Fin t.rank ⊕ Fin t.numRoots) ℚ (t.lieAlgebra ht) :=
  Module.Basis.mk (t.linearIndependent_chevalleyVec ht)
    (t.span_chevalleyVec_eq_top ht).ge

/-- The `(.inl i)`-th element of `chevalleyBasis` is the Cartan generator `h_i`. -/
@[simp] theorem chevalleyBasis_inl (i : Fin t.rank) :
    t.chevalleyBasis ht (.inl i) = (t.lieBasis ht).h i := by simp [chevalleyBasis]

/-- The `(.inr γ)`-th element of `chevalleyBasis` is the root vector `e_γ`. -/
@[simp] theorem chevalleyBasis_inr (γ : Fin t.numRoots) :
    t.chevalleyBasis ht (.inr γ) = t.chevalleySystem ht γ := by simp [chevalleyBasis]

/-- Base-changed Chevalley basis of `K ⊗[ℚ] t.lieAlgebra ht`. -/
def chevalleyBasisK (K : Type u) [Field K] [CharZero K] :
    Module.Basis (Fin t.rank ⊕ Fin t.numRoots) K (K ⊗[ℚ] t.lieAlgebra ht) :=
  (t.chevalleyBasis ht).baseChange K

/-- On `.inl i`, the base-changed Chevalley basis over `K` gives `1 ⊗ₜ h_i`. -/
@[simp] theorem chevalleyBasisK_inl (K : Type u) [Field K] [CharZero K] (i : Fin t.rank) :
    t.chevalleyBasisK ht K (.inl i) = (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i := by simp [chevalleyBasisK]

/-- On `.inr γ`, the base-changed Chevalley basis over `K` gives `1 ⊗ₜ e_γ`. -/
@[simp] theorem chevalleyBasisK_inr (K : Type u) [Field K] [CharZero K] (γ : Fin t.numRoots) :
    t.chevalleyBasisK ht K (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
  simp [chevalleyBasisK]

/-- Over a characteristic-zero field `K`, `K ⊗[ℚ] t.lieAlgebra ht` is finite-dimensional. -/
instance instModuleFiniteLieAlgebraBaseChange (K : Type u) [Field K] [CharZero K] :
    Module.Finite K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Module.Finite.of_basis (t.chevalleyBasisK ht K)

/-- Over a characteristic-zero field `K`, the dimension of `K ⊗[ℚ] 𝔤` is `t.rank + t.numRoots`. -/
theorem finrank_lieAlgebra_baseChange (K : Type u) [Field K] [CharZero K] :
    Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = t.rank + t.numRoots := by
  rw [Module.finrank_eq_card_basis (t.chevalleyBasisK ht K), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

end ChevalleyBasis

/-! ### Parabolic height and root subsets -/

section ParabolicRoots

variable (t ht)

/-- The parabolic height linear functional on rational weights, sending a simple root `α_i` to `0`
if `i ∈ J` and to `1` if `i ∉ J`. -/
def parabolicHeight (J : Set (Fin t.rank)) : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ := by
  classical
  exact (t.rationalBase ht).toWeightBasis.constr ℚ
    (fun s ↦ if (t.simpleSupportEquiv ht).symm s ∈ J then (0 : ℚ) else 1)

/-- On simple root `α_i`, `parabolicHeight J` is `0` if `i ∈ J` and `1` if `i ∉ J`. -/
theorem parabolicHeight_root_simpleIndex (J : Set (Fin t.rank)) (i : Fin t.rank) :
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) =
      by classical exact if i ∈ J then 0 else 1 := by
  classical
  have h1 : (t.rationalRootSystem ht).root (t.simpleIndex ht i) =
      (t.rationalBase ht).toWeightBasis (t.simpleSupportEquiv ht i) := by
    rw [RootPairing.Base.toWeightBasis_apply, coe_simpleSupportEquiv]
  rw [h1, parabolicHeight, Module.Basis.constr_basis, Equiv.symm_apply_apply]

/-- On simple root `α_i` with `i ∈ J`, `parabolicHeight J` vanishes. -/
theorem parabolicHeight_root_simpleIndex_of_mem {J : Set (Fin t.rank)} {i : Fin t.rank}
    (hi : i ∈ J) :
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) = 0 := by
  classical
  rw [t.parabolicHeight_root_simpleIndex ht J i]
  simp [hi]

/-- On simple root `α_i` with `i ∉ J`, `parabolicHeight J` equals `1`. -/
theorem parabolicHeight_root_simpleIndex_of_notMem {J : Set (Fin t.rank)} {i : Fin t.rank}
    (hi : i ∉ J) :
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) = 1 := by
  classical
  rw [t.parabolicHeight_root_simpleIndex ht J i]
  simp [hi]

/-- Negating a root via `reflectionPerm γ γ` negates its `J`-parabolic height. -/
theorem parabolicHeight_root_reflectionPerm_self (J : Set (Fin t.rank)) (γ : Fin t.numRoots) :
    t.parabolicHeight ht J
        ((t.rationalRootSystem ht).root ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) =
      -t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
  rw [← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, map_neg]

/-- On negative simple root `-α_i`, `parabolicHeight J` is `0` if `i ∈ J` and `-1` if `i ∉ J`. -/
theorem parabolicHeight_root_negSimpleIndex (J : Set (Fin t.rank)) (i : Fin t.rank) :
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root (t.negSimpleIndex ht i)) =
      -(by classical exact if i ∈ J then (0 : ℚ) else 1) := by
  rw [negSimpleIndex_def, parabolicHeight_root_reflectionPerm_self,
    parabolicHeight_root_simpleIndex]

/-- On every positive root, `parabolicHeight J` is nonnegative. -/
theorem parabolicHeight_root_nonneg_of_isPos (J : Set (Fin t.rank)) {γ : Fin t.numRoots}
    (hγ : (t.rationalBase ht).IsPos γ) :
    0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
  classical
  obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots
    (P := t.rationalRootSystem ht) (b := t.rationalBase ht) ((mem_posRoots _ _ _).mpr hγ)
  rw [hf, map_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hs
  rw [t.parabolicHeight_root_simpleIndex ht J i]
  split_ifs <;> norm_num

/-- On every negative root, `parabolicHeight J` is nonpositive. -/
theorem parabolicHeight_root_nonpos_of_not_isPos (J : Set (Fin t.rank)) {γ : Fin t.numRoots}
    (hγ : ¬ (t.rationalBase ht).IsPos γ) :
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) ≤ 0 := by
  have hpos : (t.rationalBase ht).IsPos ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) := by
    rw [← reflectionPerm_rationalRootSystem]
    exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left hγ
  have h := t.parabolicHeight_root_nonneg_of_isPos ht J hpos
  rw [t.parabolicHeight_root_reflectionPerm_self ht J γ] at h
  linarith

/-- For `J = ∅`, `parabolicHeight ∅` equals `heightLinearMap`, hence root height. -/
theorem parabolicHeight_empty_eq_heightLinearMap :
    t.parabolicHeight ht ∅ = heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht) := by
  classical
  apply (t.rationalBase ht).toWeightBasis.ext
  intro s
  rw [parabolicHeight, Module.Basis.constr_basis, RootPairing.Base.toWeightBasis_apply,
    heightLinearMap_simpleRoot]
  simp

/-- For `J = ∅`, `parabolicHeight ∅` on a root `γ` equals its integer root height. -/
theorem parabolicHeight_empty_root (γ : Fin t.numRoots) :
    t.parabolicHeight ht ∅ ((t.rationalRootSystem ht).root γ) =
      ((t.rationalBase ht).height γ : ℚ) := by
  rw [parabolicHeight_empty_eq_heightLinearMap, heightLinearMap_root]

/-- The set of roots of the standard parabolic `P_J`: those with nonnegative `J`-height. -/
def parabolicRootSet (J : Set (Fin t.rank)) : Set (Fin t.numRoots) :=
  {γ | 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ)}

/-- The set of positive Levi roots of `P_J`: positive roots with zero `J`-height. -/
def leviPosRootSet (J : Set (Fin t.rank)) : Set (Fin t.numRoots) :=
  {γ | (t.rationalBase ht).IsPos γ ∧
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0}

/-- The set of negative Levi roots of `P_J`: negative roots with zero `J`-height. -/
def leviNegRootSet (J : Set (Fin t.rank)) : Set (Fin t.numRoots) :=
  {γ | ¬ (t.rationalBase ht).IsPos γ ∧
    t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0}

/-- A root `γ` belongs to `parabolicRootSet J` iff its `J`-parabolic height is nonnegative. -/
theorem mem_parabolicRootSet_iff (J : Set (Fin t.rank)) {γ : Fin t.numRoots} :
    γ ∈ t.parabolicRootSet ht J ↔
      0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
  rfl

/-- Every negative simple root `-α_i` with `i ∈ J` belongs to `parabolicRootSet J`. -/
theorem negSimpleIndex_mem_parabolicRootSet {J : Set (Fin t.rank)} {i : Fin t.rank} (hi : i ∈ J) :
    t.negSimpleIndex ht i ∈ t.parabolicRootSet ht J := by
  rw [t.mem_parabolicRootSet_iff ht J, t.parabolicHeight_root_negSimpleIndex ht J i]
  simp [hi]

/-- Every positive root belongs to `parabolicRootSet J`. -/
theorem posRoots_subset_parabolicRootSet (J : Set (Fin t.rank)) :
    posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ⊆ t.parabolicRootSet ht J :=
  fun _ hγ ↦ t.parabolicHeight_root_nonneg_of_isPos ht J ((mem_posRoots _ _ _).mp hγ)

/-- For `J = ∅`, `parabolicRootSet ∅` equals the set of positive roots. -/
theorem parabolicRootSet_empty :
    t.parabolicRootSet ht ∅ = posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  ext γ
  rw [mem_posRoots]
  change 0 ≤ t.parabolicHeight ht ∅ ((t.rationalRootSystem ht).root γ) ↔
    (t.rationalBase ht).IsPos γ
  rw [parabolicHeight_empty_root, RootPairing.Base.isPos_iff]
  have hne : (t.rationalBase ht).height γ ≠ 0 := (t.rationalBase ht).height_ne_zero γ
  constructor
  · intro h
    have h' : (0 : ℤ) ≤ (t.rationalBase ht).height γ := by exact_mod_cast h
    omega
  · intro h
    exact_mod_cast h.le

/-- The parabolic root set `parabolicRootSet J` is monotone in `J`. -/
theorem parabolicRootSet_mono {I J : Set (Fin t.rank)} (hIJ : I ⊆ J) :
    t.parabolicRootSet ht I ⊆ t.parabolicRootSet ht J := by
  classical
  intro γ hγ
  by_cases hpos : (t.rationalBase ht).IsPos γ
  · exact t.parabolicHeight_root_nonneg_of_isPos ht J hpos
  · have hzero : t.parabolicHeight ht I ((t.rationalRootSystem ht).root γ) = 0 :=
      le_antisymm (t.parabolicHeight_root_nonpos_of_not_isPos ht I hpos) hγ
    have hpos_neg : (t.rationalBase ht).IsPos
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) := by
      rw [← reflectionPerm_rationalRootSystem]
      exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left hpos
    obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots
      (P := t.rationalRootSystem ht) (b := t.rationalBase ht) ((mem_posRoots _ _ _).mpr hpos_neg)
    have hI0 : t.parabolicHeight ht I ((t.rationalRootSystem ht).root
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) = 0 := by
      rw [parabolicHeight_root_reflectionPerm_self, hzero, neg_zero]
    rw [hf, map_sum] at hI0
    have hterms : ∀ s ∈ (t.rationalBase ht).support,
        (f s : ℚ) * t.parabolicHeight ht I ((t.rationalRootSystem ht).root s) = 0 := by
      have hnn : ∀ s ∈ (t.rationalBase ht).support,
          0 ≤ (f s : ℚ) * t.parabolicHeight ht I ((t.rationalRootSystem ht).root s) := by
        intro s hs; obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hs
        rw [parabolicHeight_root_simpleIndex]
        exact mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
      refine (Finset.sum_eq_zero_iff_of_nonneg hnn).mp ?_
      rw [← hI0]; exact Finset.sum_congr rfl fun s _ ↦ by rw [map_nsmul, nsmul_eq_mul]
    have hJ0 : t.parabolicHeight ht J ((t.rationalRootSystem ht).root
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) = 0 := by
      rw [hf, map_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [map_nsmul, nsmul_eq_mul]; have hts := hterms s hs
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hs
      rw [parabolicHeight_root_simpleIndex] at hts ⊢
      by_cases hi : i ∈ I
      · simp [hIJ hi]
      · simp only [hi, ↓reduceIte, mul_one] at hts; rw [hts, zero_mul]
    change 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ)
    rw [parabolicHeight_root_reflectionPerm_self] at hJ0; linarith

/-- The parabolic root set is the union of positive roots and negative Levi roots. -/
theorem parabolicRootSet_eq_posRoots_union_leviNegRootSet (J : Set (Fin t.rank)) :
    t.parabolicRootSet ht J =
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∪ t.leviNegRootSet ht J := by
  ext γ; constructor
  · intro hγ
    by_cases hpos : (t.rationalBase ht).IsPos γ
    · exact Or.inl ((mem_posRoots _ _ _).mpr hpos)
    · exact Or.inr ⟨hpos, le_antisymm (t.parabolicHeight_root_nonpos_of_not_isPos ht J hpos) hγ⟩
  · rintro (hpos | ⟨-, h0⟩)
    · exact t.parabolicHeight_root_nonneg_of_isPos ht J ((mem_posRoots _ _ _).mp hpos)
    · exact h0.ge

/-- Twice the number of positive roots equals `t.numRoots`. -/
theorem two_mul_ncard_posRoots :
    2 * (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard = t.numRoots := by
  classical
  let P := (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toFinset
  let N := {γ : Fin t.numRoots | ¬ (t.rationalBase ht).IsPos γ}.toFinset
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun γ hP hN ↦ by
    rw [Set.mem_toFinset, mem_posRoots] at hP; rw [Set.mem_toFinset] at hN; exact hN hP
  have hunion : P ∪ N = Finset.univ := by
    ext γ; simp only [P, N, Finset.mem_union, Set.mem_toFinset, mem_posRoots, Set.mem_ofPred_eq,
      Finset.mem_univ, iff_true]; exact em _
  have hcardN : N.card = P.card := by
    refine Finset.card_bij (fun γ _ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ) ?_ ?_ ?_
    · intro γ hγ; rw [Set.mem_toFinset] at hγ
      rw [Set.mem_toFinset, mem_posRoots, ← reflectionPerm_rationalRootSystem]
      exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left hγ
    · intro a _ b _ hab
      simpa only [RootPairing.reflectionPerm_reflectionPerm_self] using
        congrArg (fun x ↦ (t.simplyConnectedRootDatum ht).reflectionPerm x x) hab
    · intro γ hγ; rw [Set.mem_toFinset] at hγ
      refine ⟨(t.simplyConnectedRootDatum ht).reflectionPerm γ γ, ?_,
        (t.simplyConnectedRootDatum ht).reflectionPerm_reflectionPerm_self γ⟩
      rw [Set.mem_toFinset]
      change ¬ (t.rationalBase ht).IsPos ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
      rw [← reflectionPerm_rationalRootSystem, ← mem_posRoots (t.rationalRootSystem ht)]
      exact reflectionPerm_self_notMem_posRoots (t.rationalRootSystem ht) (t.rationalBase ht) hγ
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, hcardN] at htot
  rw [Set.ncard_eq_toFinset_card' (posRoots (t.rationalRootSystem ht) (t.rationalBase ht))]
  change 2 * P.card = t.numRoots; omega

/-- The cardinality of `parabolicRootSet J` equals `|Φ^+| + |Φ_J^+|`. -/
theorem ncard_parabolicRootSet (J : Set (Fin t.rank)) :
    (t.parabolicRootSet ht J).ncard =
      (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard +
        (t.leviPosRootSet ht J).ncard := by
  classical
  have hdisj : Disjoint (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toFinset
      (t.leviNegRootSet ht J).toFinset := Finset.disjoint_left.mpr fun γ hP hN ↦ by
    rw [Set.mem_toFinset, mem_posRoots] at hP; rw [Set.mem_toFinset] at hN; exact hN.1 hP
  have hunion : (t.parabolicRootSet ht J).toFinset =
      (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toFinset ∪
        (t.leviNegRootSet ht J).toFinset := by
    ext γ; simp only [Finset.mem_union, Set.mem_toFinset]
    exact Set.ext_iff.mp (t.parabolicRootSet_eq_posRoots_union_leviNegRootSet ht J) γ
  have hcard : (t.leviNegRootSet ht J).toFinset.card = (t.leviPosRootSet ht J).toFinset.card := by
    refine Finset.card_bij (fun γ _ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ) ?_ ?_ ?_
    · intro γ hγ; rw [Set.mem_toFinset] at hγ ⊢
      refine ⟨?_, by rw [parabolicHeight_root_reflectionPerm_self, hγ.2, neg_zero]⟩
      rw [← reflectionPerm_rationalRootSystem]
      exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left hγ.1
    · intro a _ b _ hab
      simpa only [RootPairing.reflectionPerm_reflectionPerm_self] using
        congrArg (fun x ↦ (t.simplyConnectedRootDatum ht).reflectionPerm x x) hab
    · intro γ hγ; rw [Set.mem_toFinset] at hγ
      refine ⟨(t.simplyConnectedRootDatum ht).reflectionPerm γ γ, ?_,
        (t.simplyConnectedRootDatum ht).reflectionPerm_reflectionPerm_self γ⟩
      rw [Set.mem_toFinset]
      refine ⟨?_, by rw [parabolicHeight_root_reflectionPerm_self, hγ.2, neg_zero]⟩
      rw [← reflectionPerm_rationalRootSystem, ← mem_posRoots (t.rationalRootSystem ht)]
      exact reflectionPerm_self_notMem_posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
        ((mem_posRoots _ _ _).mpr hγ.1)
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    hunion, Finset.card_union_of_disjoint hdisj, hcard]

end ParabolicRoots

/-! ### Standard parabolic and Borel Lie subalgebras -/

section ParabolicSubalgebra

variable (t ht)

/-- The `ℚ`-submodule spanned by the Cartan generators `h_i` and the root vectors `e_γ` for
`γ ∈ t.parabolicRootSet ht J`. -/
def parabolicSubmoduleRat (J : Set (Fin t.rank)) : Submodule ℚ (t.lieAlgebra ht) :=
  Submodule.span ℚ
    (Set.range (fun i : Fin t.rank ↦ (t.lieBasis ht).h i) ∪
      t.chevalleySystem ht '' t.parabolicRootSet ht J)

private theorem parabolicSubmoduleRat_lie_mem (J : Set (Fin t.rank))
    {x y : t.lieAlgebra ht}
    (hx : x ∈ t.parabolicSubmoduleRat ht J) (hy : y ∈ t.parabolicSubmoduleRat ht J) :
    ⁅x, y⁆ ∈ t.parabolicSubmoduleRat ht J := by
  let P := t.parabolicSubmoduleRat ht J
  have hh_mem : ∀ i : Fin t.rank, (t.lieBasis ht).h i ∈ P := fun i ↦
    Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have he_mem : ∀ γ ∈ t.parabolicRootSet ht J, t.chevalleySystem ht γ ∈ P := fun γ hγ ↦
    Submodule.subset_span (Or.inr ⟨γ, hγ, rfl⟩)
  have hcartan_le : (t.cartanSubalgebra ht : Submodule ℚ (t.lieAlgebra ht)) ≤ P := by
    intro z hz
    have hrepr := congrArg (t.cartanSubalgebra ht).incl ((t.cartanBasis ht).sum_repr ⟨z, hz⟩)
    rw [map_sum] at hrepr
    change ∑ i, (t.cartanSubalgebra ht).incl
      (((t.cartanBasis ht).repr ⟨z, hz⟩) i • t.cartanBasis ht i) = z at hrepr
    rw [← hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis]
    exact Submodule.smul_mem _ _ (hh_mem i)
  have hgen : ∀ a ∈ Set.range (fun i : Fin t.rank ↦ (t.lieBasis ht).h i) ∪
        t.chevalleySystem ht '' t.parabolicRootSet ht J,
      ∀ b ∈ Set.range (fun i : Fin t.rank ↦ (t.lieBasis ht).h i) ∪
        t.chevalleySystem ht '' t.parabolicRootSet ht J, ⁅a, b⁆ ∈ P := by
    rintro a (⟨i, rfl⟩ | ⟨α, hα, rfl⟩) b (⟨j, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [LieAlgebra.Basis.lie_h_h (t.lieBasis ht) i j]; exact P.zero_mem
    · rw [t.lie_lieBasis_h_chevalleySystem ht β i]; exact Submodule.smul_mem _ _ (he_mem β hβ)
    · rw [← lie_skew, t.lie_lieBasis_h_chevalleySystem ht α j]
      exact P.neg_mem (Submodule.smul_mem _ _ (he_mem α hα))
    · by_cases hsum : (t.simplyConnectedRootDatum ht).root α +
          (t.simplyConnectedRootDatum ht).root β ∈
          Set.range (t.simplyConnectedRootDatum ht).root
      · obtain ⟨γ, hγ⟩ := hsum
        rw [lie_chevalleySystem_eq_structureConstant_zsmul hγ, ← Int.cast_smul_eq_zsmul ℚ]
        refine Submodule.smul_mem P _ (he_mem γ ?_)
        change 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ)
        have hγ_rat : (t.rationalRootSystem ht).root γ =
            (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
          ext k; have hk := congrFun hγ k; simp only [Pi.add_apply] at hk
          simp only [root_rationalRootSystem, Pi.add_apply]; exact_mod_cast hk
        rw [hγ_rat, map_add]; exact add_nonneg hα hβ
      · by_cases hzero : (t.simplyConnectedRootDatum ht).root α +
            (t.simplyConnectedRootDatum ht).root β = 0
        · have hβ_eq : β = (t.simplyConnectedRootDatum ht).reflectionPerm α α := by
            apply (t.simplyConnectedRootDatum ht).root.injective
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            exact eq_neg_of_add_eq_zero_right hzero
          rw [hβ_eq, t.lie_chevalleySystem_reflectionPerm_self ht α]
          exact hcartan_le (coroot _).2
        · rw [lie_chevalleySystem_eq_zero hsum hzero]; exact P.zero_mem
  have hleft : ∀ a ∈ Set.range (fun i : Fin t.rank ↦ (t.lieBasis ht).h i) ∪
        t.chevalleySystem ht '' t.parabolicRootSet ht J,
      ∀ v ∈ P, ⁅a, v⁆ ∈ P := fun a ha v hv ↦ by
    refine Submodule.span_induction (fun b hb ↦ hgen a ha b hb) ?_ ?_ ?_ hv
    · rw [lie_zero]; exact P.zero_mem
    · intro u w _ _ hu hw; rw [lie_add]; exact P.add_mem hu hw
    · intro c u _ hu; rw [lie_smul]; exact P.smul_mem c hu
  refine Submodule.span_induction (fun a ha ↦ hleft a ha y hy) ?_ ?_ ?_ hx
  · rw [zero_lie]; exact P.zero_mem
  · intro u w _ _ hu hw; rw [add_lie]; exact P.add_mem hu hw
  · intro c u _ hu; rw [smul_lie]; exact P.smul_mem c hu

/-- The standard parabolic Lie subalgebra `𝔭_J` over `ℚ`. -/
def parabolicLieSubalgebraRat (J : Set (Fin t.rank)) : LieSubalgebra ℚ (t.lieAlgebra ht) :=
  { toSubmodule := t.parabolicSubmoduleRat ht J
    lie_mem' := fun hx hy ↦ t.parabolicSubmoduleRat_lie_mem ht J hx hy }

/-- The `K`-submodule spanned by `(1 ⊗ₜ h_i)` and `(1 ⊗ₜ e_γ)` for `γ ∈ t.parabolicRootSet ht J`.
-/
def parabolicSubmodule (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Submodule.span K
    (Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) ∪
      (fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicRootSet ht J)

private theorem parabolicSubmodule_lie_mem (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) {x y : K ⊗[ℚ] t.lieAlgebra ht}
    (hx : x ∈ t.parabolicSubmodule ht K J) (hy : y ∈ t.parabolicSubmodule ht K J) :
    ⁅x, y⁆ ∈ t.parabolicSubmodule ht K J := by
  let S : Set (K ⊗[ℚ] t.lieAlgebra ht) :=
    Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) ∪
      (fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicRootSet ht J
  let P : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) := t.parabolicSubmodule ht K J
  have hmap : ∀ z ∈ t.parabolicLieSubalgebraRat ht J, (1 : K) ⊗ₜ[ℚ] z ∈ P := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨i, rfl⟩ | ⟨γ, hγ, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨γ, hγ, rfl⟩)
    · rw [TensorProduct.tmul_zero]; exact P.zero_mem
    · intro u v _ _ hu hv; rw [TensorProduct.tmul_add]; exact P.add_mem hu hv
    · intro q u _ hu
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K q]
      exact P.smul_mem _ hu
  have hgen : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ P := by
    rintro a (⟨i, rfl⟩ | ⟨α, hα, rfl⟩) b (⟨j, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      exact hmap _ ((t.parabolicLieSubalgebraRat ht J).lie_mem
        (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      exact hmap _ ((t.parabolicLieSubalgebraRat ht J).lie_mem
        (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨β, hβ, rfl⟩)))
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      exact hmap _ ((t.parabolicLieSubalgebraRat ht J).lie_mem
        (Submodule.subset_span (Or.inr ⟨α, hα, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      exact hmap _ ((t.parabolicLieSubalgebraRat ht J).lie_mem
        (Submodule.subset_span (Or.inr ⟨α, hα, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨β, hβ, rfl⟩)))
  have hleft : ∀ a ∈ S, ∀ v ∈ P, ⁅a, v⁆ ∈ P := by
    intro a ha v hv
    refine Submodule.span_induction (fun b hb ↦ hgen a ha b hb) ?_ ?_ ?_ hv
    · rw [lie_zero]; exact P.zero_mem
    · intro u w _ _ hu hw; rw [lie_add]; exact P.add_mem hu hw
    · intro c u _ hu; rw [lie_smul]; exact P.smul_mem c hu
  refine Submodule.span_induction (fun a ha ↦ hleft a ha y hy) ?_ ?_ ?_ hx
  · rw [zero_lie]; exact P.zero_mem
  · intro u w _ _ hu hw; rw [add_lie]; exact P.add_mem hu hw
  · intro c u _ hu; rw [smul_lie]; exact P.smul_mem c hu

/-- The standard parabolic Lie subalgebra `𝔭_J` over a characteristic-zero field `K`. -/
def parabolicLieSubalgebra (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) :=
  { toSubmodule := t.parabolicSubmodule ht K J
    lie_mem' := fun hx hy ↦ t.parabolicSubmodule_lie_mem ht K J hx hy }

/-- The standard Borel Lie subalgebra `𝔟 = 𝔭_∅` over `K`. -/
abbrev borelLieSubalgebra (K : Type u) [Field K] [CharZero K] :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) :=
  t.parabolicLieSubalgebra ht K ∅

/-- Every Cartan basis vector `1 ⊗ₜ h_i` lies in `parabolicLieSubalgebra K J`. -/
theorem tmul_h_mem_parabolicLieSubalgebra (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) (i : Fin t.rank) :
    (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i ∈ t.parabolicLieSubalgebra ht K J :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

/-- Every root vector `1 ⊗ₜ e_γ` with `γ ∈ parabolicRootSet J` lies in `𝔭_J`. -/
theorem tmul_chevalleySystem_mem_parabolicLieSubalgebra (K : Type u) [Field K] [CharZero K]
    {J : Set (Fin t.rank)} {γ : Fin t.numRoots} (hγ : γ ∈ t.parabolicRootSet ht J) :
    (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ ∈ t.parabolicLieSubalgebra ht K J :=
  Submodule.subset_span (Or.inr ⟨γ, hγ, rfl⟩)

/-- Over a characteristic-zero field `K`, `parabolicLieSubalgebra K J` is monotone in `J`. -/
theorem parabolicLieSubalgebra_mono (K : Type u) [Field K] [CharZero K]
    {I J : Set (Fin t.rank)} (hIJ : I ⊆ J) :
    t.parabolicLieSubalgebra ht K I ≤ t.parabolicLieSubalgebra ht K J := by
  change (t.parabolicLieSubalgebra ht K I).toSubmodule ≤
    (t.parabolicLieSubalgebra ht K J).toSubmodule
  apply Submodule.span_mono
  exact Set.union_subset_union_right _ (Set.image_mono (t.parabolicRootSet_mono ht hIJ))

/-- Characterization of membership in `t.parabolicLieSubalgebra ht K J` via coordinates in the
Chevalley basis `t.chevalleyBasisK ht K`. -/
theorem mem_parabolicLieSubalgebra_iff_repr (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ t.parabolicLieSubalgebra ht K J ↔
      ∀ γ : Fin t.numRoots, γ ∉ t.parabolicRootSet ht J →
        (t.chevalleyBasisK ht K).repr x (.inr γ) = 0 := by
  let b := t.chevalleyBasisK ht K
  let Iset : Set (Fin t.rank ⊕ Fin t.numRoots) :=
    Set.range Sum.inl ∪ Sum.inr '' t.parabolicRootSet ht J
  have hspan_eq : (t.parabolicLieSubalgebra ht K J).toSubmodule =
      Submodule.span K (b '' Iset) := by
    change Submodule.span K _ = Submodule.span K _
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, Iset, b]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨γ, hγ, rfl⟩)
      · exact ⟨.inl i, Or.inl ⟨i, rfl⟩, by simp⟩
      · exact ⟨.inr γ, Or.inr ⟨γ, hγ, rfl⟩, by simp⟩
    · rintro ⟨a, (⟨i, rfl⟩ | ⟨γ, hγ, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, by simp⟩
      · exact Or.inr ⟨γ, hγ, by simp⟩
  change x ∈ (t.parabolicLieSubalgebra ht K J).toSubmodule ↔ _
  rw [hspan_eq, Module.Basis.mem_span_image]
  constructor
  · intro hx γ hγ
    by_contra hne
    have hmem : Sum.inr γ ∈ Iset := hx (Finsupp.mem_support_iff.mpr hne)
    rcases hmem with ⟨i, hi⟩ | ⟨δ, hδ, hδγ⟩
    · exact Sum.inl_ne_inr hi
    · exact hγ (Sum.inr.inj hδγ ▸ hδ)
  · intro hx a ha
    rcases a with i | γ
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨γ, ?_, rfl⟩
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp ha) (hx γ hnot)

/-- The exact dimension of the standard parabolic Lie subalgebra `𝔭_J`. -/
theorem finrank_parabolicLieSubalgebra (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) :
    Module.finrank K (t.parabolicLieSubalgebra ht K J) =
      t.rank + (t.parabolicRootSet ht J).ncard := by
  classical
  let b := t.chevalleyBasisK ht K
  let idx : Type := Fin t.rank ⊕ {γ : Fin t.numRoots // γ ∈ t.parabolicRootSet ht J}
  let f : idx → Fin t.rank ⊕ Fin t.numRoots := Sum.elim Sum.inl (fun γ ↦ Sum.inr γ.1)
  have hf_inj : Function.Injective f := by
    rintro (i | ⟨α, hα⟩) (j | ⟨β, hβ⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have hspan_eq : (t.parabolicLieSubalgebra ht K J).toSubmodule =
      Submodule.span K (Set.range (b ∘ f)) := by
    change Submodule.span K _ = Submodule.span K _
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, Function.comp_apply, b]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨γ, hγ, rfl⟩)
      · exact ⟨.inl i, by simp [f]⟩
      · exact ⟨.inr ⟨γ, hγ⟩, by simp [f]⟩
    · rintro ⟨i | ⟨γ, hγ⟩, rfl⟩
      · exact Or.inl ⟨i, by simp [f]⟩
      · exact Or.inr ⟨γ, hγ, by simp [f]⟩
  have hli : LinearIndependent K (b ∘ f) := b.linearIndependent.comp f hf_inj
  have hfin : Module.finrank K (t.parabolicLieSubalgebra ht K J) = Fintype.card idx := by
    change Module.finrank K (t.parabolicLieSubalgebra ht K J).toSubmodule = _
    rw [hspan_eq, finrank_span_eq_card hli]
  rw [hfin, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, Set.ncard_eq_toFinset_card']
  congr 1
  congr 1
  ext γ
  simp

/-- Over a characteristic-zero field `K`, the dimension of `𝔟` is `t.rank + |Φ^+|`. -/
theorem finrank_borelLieSubalgebra (K : Type u) [Field K] [CharZero K] :
    Module.finrank K (t.borelLieSubalgebra ht K) =
      t.rank + (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard := by
  rw [t.finrank_parabolicLieSubalgebra ht K ∅, t.parabolicRootSet_empty ht]

end ParabolicSubalgebra

/-! ### Inner automorphism group `Int(g_K)` and root exponentials -/

section InnerAut

variable (t ht) (K : Type u) [Field K] [CharZero K]

/-- Iterated adjoint action of `c ⊗ₜ e_γ` on a pure tensor `a ⊗ₜ x`. -/
theorem ad_tmul_chevalleySystem_pow (γ : Fin t.numRoots) (c a : K) (x : t.lieAlgebra ht) (k : ℕ) :
    ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) (c ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^ k)
        (a ⊗ₜ[ℚ] x) =
      (c ^ k * a) ⊗ₜ[ℚ] ((LieAlgebra.ad ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)) ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      pow_succ' (LieAlgebra.ad ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)), mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
      pow_succ', mul_assoc]

/-- The adjoint endomorphism `ad (c ⊗ₜ e_γ)` on `K ⊗[ℚ] t.lieAlgebra ht` is nilpotent. -/
theorem isNilpotent_ad_tmul_chevalleySystem (γ : Fin t.numRoots) (c : K) :
    IsNilpotent (LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) (c ⊗ₜ[ℚ] t.chevalleySystem ht γ)) := by
  obtain ⟨n, hn⟩ := t.isNilpotent_ad_chevalleySystem ht γ
  refine ⟨n, LinearMap.ext fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [t.ad_tmul_chevalleySystem_pow ht K γ c a x n, hn, LinearMap.zero_apply,
      TensorProduct.tmul_zero, LinearMap.zero_apply]
  | add u v hu hv =>
    simp only [map_add, LinearMap.zero_apply, hu, hv, add_zero]

/-- The root exponential inner automorphism `exp(ad(c ⊗ₜ e_γ))` on `K ⊗[ℚ] t.lieAlgebra ht`. -/
def rootExpAut (γ : Fin t.numRoots) (c : K) :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht) :=
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  TauCeti.expAd (K := K) (c ⊗ₜ[ℚ] t.chevalleySystem ht γ)
    (t.isNilpotent_ad_tmul_chevalleySystem ht K γ c).exists_pow_apply_eq_zero

/-- The root exponential viewed as an element of `GL_K(K ⊗[ℚ] t.lieAlgebra ht)`. -/
@[expose] def rootExpGL (γ : Fin t.numRoots) (c : K) :
    LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (t.rootExpAut ht K γ c).toLinearEquiv

/-- The `GL_K` action of `rootExpGL K γ c` equals evaluation of `rootExpAut K γ c`. -/
@[simp] theorem rootExpGL_smul (γ : Fin t.numRoots) (c : K) (z : K ⊗[ℚ] t.lieAlgebra ht) :
    t.rootExpGL ht K γ c • z = t.rootExpAut ht K γ c z := rfl

/-- Expresses `rootExpGL K γ c • z` directly as `TauCeti.expAd` of `c ⊗ₜ e_γ`. -/
theorem rootExpGL_smul_eq_expAd (γ : Fin t.numRoots) (c : K) (z : K ⊗[ℚ] t.lieAlgebra ht) :
    let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
      TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
    t.rootExpGL ht K γ c • z =
      TauCeti.expAd (K := K) (c ⊗ₜ[ℚ] t.chevalleySystem ht γ)
        (t.isNilpotent_ad_tmul_chevalleySystem ht K γ c).exists_pow_apply_eq_zero z := by rfl

/-- At parameter `0`, the root exponential automorphism `rootExpAut K γ 0` is the identity. -/
theorem rootExpAut_zero (γ : Fin t.numRoots) : t.rootExpAut ht K γ 0 = LieEquiv.refl := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  ext z; change TauCeti.expAd (K := K) ((0 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) _ z = z
  exact TauCeti.expAd_apply_of_lie_eq_zero _ (by rw [TensorProduct.zero_tmul, zero_lie])

/-- At parameter `0`, the root exponential `rootExpGL K γ 0` is `1`. -/
theorem rootExpGL_zero (γ : Fin t.numRoots) : t.rootExpGL ht K γ 0 = 1 := by
  apply Units.ext; apply LinearMap.ext; intro z
  change t.rootExpAut ht K γ 0 z = z; rw [t.rootExpAut_zero ht K γ]; rfl

/-- The inverse Lie automorphism of `rootExpAut K γ c` is `rootExpAut K γ (-c)`. -/
theorem rootExpAut_symm (γ : Fin t.numRoots) (c : K) :
    (t.rootExpAut ht K γ c).symm = t.rootExpAut ht K γ (-c) := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  ext z
  have h := congrArg (fun e : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht) ↦ e z)
    (TauCeti.expAd_symm (K := K) (c ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      (t.isNilpotent_ad_tmul_chevalleySystem ht K γ c).exists_pow_apply_eq_zero)
  simpa only [rootExpAut, TensorProduct.neg_tmul] using h

/-- The group inverse of `rootExpGL K γ c` is `rootExpGL K γ (-c)`. -/
theorem rootExpGL_inv (γ : Fin t.numRoots) (c : K) :
    (t.rootExpGL ht K γ c)⁻¹ = t.rootExpGL ht K γ (-c) := by
  apply Units.ext; apply LinearMap.ext; intro z
  change (t.rootExpAut ht K γ c).symm z = t.rootExpAut ht K γ (-c) z
  rw [t.rootExpAut_symm ht K γ c]

/-- The inner automorphism group `Int(g_K)` generated by the simple positive and negative root
exponentials `exp(ad(c ⊗ₜ e_{±α_i}))`, as a subgroup of `GL_K(K ⊗[ℚ] t.lieAlgebra ht)`. -/
def innerAutGroup : Subgroup (LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)) :=
  Subgroup.closure (⋃ i : Fin t.rank,
    Set.range (t.rootExpGL ht K (t.simpleIndex ht i)) ∪
      Set.range (t.rootExpGL ht K (t.negSimpleIndex ht i)))

/-- Definitional equality expressing `innerAutGroup` as closure of simple root exponentials. -/
theorem innerAutGroup_eq_closure :
    t.innerAutGroup ht K = Subgroup.closure (⋃ i : Fin t.rank,
      Set.range (t.rootExpGL ht K (t.simpleIndex ht i)) ∪
        Set.range (t.rootExpGL ht K (t.negSimpleIndex ht i))) := by rfl

/-- Every element of `t.innerAutGroup ht K` belongs to `TauCeti.intLieAlgebra`. -/
theorem innerAutGroup_le_intLieAlgebra :
    let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
      TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
    t.innerAutGroup ht K ≤ TauCeti.intLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht) := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  rw [innerAutGroup, Subgroup.closure_le]
  intro g hg; rw [Set.mem_iUnion] at hg
  rcases hg with ⟨i, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩
  · exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra _
      (t.isNilpotent_ad_tmul_chevalleySystem ht K (t.simpleIndex ht i) c)
  · exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra _
      (t.isNilpotent_ad_tmul_chevalleySystem ht K (t.negSimpleIndex ht i) c)

/-- Every element of `t.innerAutGroup ht K` preserves the Lie bracket. -/
theorem map_lie_of_mem_innerAutGroup
    {g : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)}
    (hg : g ∈ t.innerAutGroup ht K) (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    g • ⁅x, y⁆ = ⁅g • x, g • y⁆ := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  exact TauCeti.map_lie_of_mem_intLieAlgebra (t.innerAutGroup_le_intLieAlgebra ht K hg) x y

/-- View an element of `t.innerAutGroup ht K` as a `K`-Lie algebra automorphism. -/
@[expose] def innerAutLieEquiv (g : t.innerAutGroup ht K) :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht) :=
  { (g.1 : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)).toLinearEquiv with
    map_lie' := fun {x y} ↦ t.map_lie_of_mem_innerAutGroup ht K g.2 x y }

/-- Applying `innerAutLieEquiv K g` equals scalar multiplication by `g.1`. -/
@[simp] theorem innerAutLieEquiv_apply (g : t.innerAutGroup ht K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    t.innerAutLieEquiv ht K g x = g.1 • x := rfl

/-- The Weyl element `w_α = exp(ad e_α) ∘ exp(ad (-e_{-α})) ∘ exp(ad e_α)` in
`GL_K(K ⊗[ℚ] t.lieAlgebra ht)`. -/
def weylGL (α : Fin t.numRoots) :
    LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) :=
  t.rootExpGL ht K α 1 *
    t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm α α) (-1) *
    t.rootExpGL ht K α 1

private theorem rat_smul_eq_algebraMap_smul {M : Type*} [AddCommGroup M] [Module K M]
    (inst : Module ℚ M) (q : ℚ) (v : M) :
    let _ := inst
    q • v = (algebraMap ℚ K q) • v := by
  have heq : inst = Module.compHom M (algebraMap ℚ K) := Subsingleton.elim _ _
  subst heq
  rfl

private theorem tmul_inv_factorial_pow (q : ℚ) (n : ℕ) (v : t.lieAlgebra ht) :
    (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • (((algebraMap ℚ K q) ^ n) ⊗ₜ[ℚ] v) =
      (1 : K) ⊗ₜ[ℚ] ((n.factorial : ℚ)⁻¹ • (q ^ n • v)) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_pow, ← map_mul,
    ← mul_one (algebraMap ℚ K _), ← Algebra.smul_def, TensorProduct.smul_tmul, smul_smul]

private theorem rootExpGL_rat_tmul (γ : Fin t.numRoots) (q : ℚ) (y : t.lieAlgebra ht)
    (hq : ∀ z, ∃ k, ((LieAlgebra.ad ℚ (t.lieAlgebra ht) (q • t.chevalleySystem ht γ)) ^ k) z = 0) :
    t.rootExpGL ht K γ (algebraMap ℚ K q) • ((1 : K) ⊗ₜ[ℚ] y) =
      (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) (q • t.chevalleySystem ht γ) hq y := by
  let instLie : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  obtain ⟨k, hk⟩ := t.isNilpotent_ad_chevalleySystem ht γ
  have had_smul : ∀ n : ℕ,
      ((LieAlgebra.ad ℚ (t.lieAlgebra ht) (q • t.chevalleySystem ht γ)) ^ n) y =
        q ^ n • ((LieAlgebra.ad ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)) ^ n) y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        pow_succ' (LieAlgebra.ad ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)), mul_apply_eq_comp,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply, smul_lie, lie_smul, smul_smul, pow_succ']
  have hkK : ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht)
      ((algebraMap ℚ K q) ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^ k) ((1 : K) ⊗ₜ[ℚ] y) = 0 := by
    rw [t.ad_tmul_chevalleySystem_pow ht K γ (algebraMap ℚ K q) 1 y k, hk, LinearMap.zero_apply,
      TensorProduct.tmul_zero]
  have hkQ : ((LieAlgebra.ad ℚ (t.lieAlgebra ht) (q • t.chevalleySystem ht γ)) ^ k) y = 0 := by
    rw [had_smul k, hk, LinearMap.zero_apply, smul_zero]
  have hlhs : t.rootExpGL ht K γ (algebraMap ℚ K q) • ((1 : K) ⊗ₜ[ℚ] y) =
      ∑ i ∈ Finset.range k,
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          ((LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht)
            ((algebraMap ℚ K q) ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^ i) ((1 : K) ⊗ₜ[ℚ] y) := by
    have hsum := @TauCeti.expAd_apply_eq_sum K (K ⊗[ℚ] t.lieAlgebra ht) _ _ _ instLie
      ((algebraMap ℚ K q) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      (t.isNilpotent_ad_tmul_chevalleySystem ht K γ (algebraMap ℚ K q)).exists_pow_apply_eq_zero
      k ((1 : K) ⊗ₜ[ℚ] y) hkK
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact rat_smul_eq_algebraMap_smul K instLie.toModule (i.factorial : ℚ)⁻¹ _
  rw [hlhs, TauCeti.expAd_apply_eq_sum hq hkQ, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [t.ad_tmul_chevalleySystem_pow ht K γ (algebraMap ℚ K q) 1 y n, had_smul n, mul_one]
  exact t.tmul_inv_factorial_pow ht K q n _

/-- `t.weylGL ht K α` is the scalar extension of `weylAut` on `t.lieAlgebra ht`. -/
theorem weylGL_tmul (α : Fin t.numRoots) (a : K) (x : t.lieAlgebra ht) :
    t.weylGL ht K α • (a ⊗ₜ[ℚ] x) =
      a ⊗ₜ[ℚ]
        weylAut (t.isSl2Triple_chevalleySystem ht α)
          (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
          (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero x := by
  have hsm : ∀ y : t.lieAlgebra ht, a ⊗ₜ[ℚ] y = a • ((1 : K) ⊗ₜ[ℚ] y) := fun y ↦ by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsmul_comm : t.weylGL ht K α • (a • ((1 : K) ⊗ₜ[ℚ] x)) =
      a • (t.weylGL ht K α • ((1 : K) ⊗ₜ[ℚ] x)) :=
    map_smul (t.weylGL ht K α : Module.End K _) a ((1 : K) ⊗ₜ[ℚ] x)
  rw [hsm x, hsm, hsmul_comm]; congr 1
  simp only [weylGL, mul_smul]
  have hnil1 : ∀ z, ∃ k, ((LieAlgebra.ad ℚ (t.lieAlgebra ht)
      ((1 : ℚ) • t.chevalleySystem ht α)) ^ k) z = 0 := by
    simpa only [one_smul] using (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
  have hnilneg1 : ∀ z, ∃ k, ((LieAlgebra.ad ℚ (t.lieAlgebra ht)
      ((-1 : ℚ) • t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α))) ^ k) z = 0 := fun z ↦ by
    obtain ⟨k, hk⟩ := (t.isNilpotent_ad_chevalleySystem ht
      ((t.simplyConnectedRootDatum ht).reflectionPerm α α)).exists_pow_apply_eq_zero z
    exact ⟨k, by rw [neg_one_smul, map_neg, neg_pow, mul_apply_eq_comp, hk, map_zero]⟩
  have hcongr : ∀ {u v : t.lieAlgebra ht} {hu hv} (z : t.lieAlgebra ht),
      u = v → TauCeti.expAd (K := ℚ) u hu z = TauCeti.expAd (K := ℚ) v hv z := by
    rintro u _ hu hv z rfl; rfl
  have hstep1 : ∀ y : t.lieAlgebra ht,
      t.rootExpGL ht K α 1 • ((1 : K) ⊗ₜ[ℚ] y) =
        (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) (t.chevalleySystem ht α)
          (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero y := fun y ↦ by
    have h := t.rootExpGL_rat_tmul ht K α 1 y hnil1
    rw [map_one] at h
    exact h.trans (congrArg ((1 : K) ⊗ₜ[ℚ] ·) (hcongr y (one_smul ℚ _)))
  have hstep2 : ∀ y : t.lieAlgebra ht,
      t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm α α) (-1) •
          ((1 : K) ⊗ₜ[ℚ] y) =
        (1 : K) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ)
          (-t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α α))
          (fun z ↦ ((t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero z).imp
            fun _ ↦ ad_neg_pow_apply_eq_zero) y := fun y ↦ by
    have h := t.rootExpGL_rat_tmul ht K
      ((t.simplyConnectedRootDatum ht).reflectionPerm α α) (-1) y hnilneg1
    rw [map_neg, map_one] at h
    exact h.trans (congrArg ((1 : K) ⊗ₜ[ℚ] ·) (hcongr y (neg_one_smul ℚ _)))
  refine (congrArg (t.rootExpGL ht K α 1 • ·) (congrArg (t.rootExpGL ht K
    ((t.simplyConnectedRootDatum ht).reflectionPerm α α) (-1) • ·) (hstep1 x))).trans ?_
  exact (congrArg (t.rootExpGL ht K α 1 • ·) (hstep2 _)).trans
    ((hstep1 _).trans (by rw [weylAut_apply]))

/-- Action of the Weyl element `weylGL K α` on a root vector `1 ⊗ₜ e_β`. -/
theorem weylGL_chevalleySystem (α β : Fin t.numRoots) :
    t.weylGL ht K α • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β) =
      (t.chevalleyWeylSign ht α β : ℤ) •
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm α β)) := by
  rw [t.weylGL_tmul ht K α 1 (t.chevalleySystem ht β), t.weylAut_chevalleySystem ht α β]
  exact map_zsmul (TensorProduct.mk ℚ K (t.lieAlgebra ht) 1) _ _

/-- Conjugating `rootExpGL` by any Lie automorphism `φ` sends `exp(ad(c ⊗ₜ e_γ))` to
`exp(ad(φ(c ⊗ₜ e_γ)))`. -/
theorem conj_rootExpGL_eq_rootExpGL
    {φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht)}
    {γ δ : Fin t.numRoots} {s : K} (hφ : φ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)) (c : K) :
    LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv *
        t.rootExpGL ht K γ c *
        (LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv)⁻¹ =
      t.rootExpGL ht K δ (c * s) := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  have hc : φ (c ⊗ₜ[ℚ] t.chevalleySystem ht γ) = (c * s) ⊗ₜ[ℚ] t.chevalleySystem ht δ := by
    have h1 : c ⊗ₜ[ℚ] t.chevalleySystem ht γ = c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, hφ, smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [rootExpGL, rootExpAut,
    LieEquiv.ofLinearEquiv_mul_ofLinearEquiv_expAd φ
      (t.isNilpotent_ad_tmul_chevalleySystem ht K γ c), mul_inv_cancel_right]
  apply Units.ext; apply LinearMap.ext; intro z
  have hexp_congr : ∀ {u v : K ⊗[ℚ] t.lieAlgebra ht} {hu hv},
      u = v → TauCeti.expAd (K := K) u hu z = TauCeti.expAd (K := K) v hv z := by
    rintro u _ hu hv rfl; rfl
  exact hexp_congr hc

/-- Every root exponential `t.rootExpGL ht K γ c` lies in `t.innerAutGroup ht K`. -/
theorem rootExpGL_mem_innerAutGroup (γ : Fin t.numRoots) (c : K) :
    t.rootExpGL ht K γ c ∈ t.innerAutGroup ht K := by
  have hsimple_weyl : ∀ i : Fin t.rank,
      t.weylGL ht K (t.simpleIndex ht i) ∈ t.innerAutGroup ht K := fun i ↦
    Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨1, rfl⟩⟩))
      (Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨-1, rfl⟩⟩)))
      (Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨1, rfl⟩⟩))
  let p : Fin t.numRoots → Prop := fun β ↦ ∀ d : K, t.rootExpGL ht K β d ∈ t.innerAutGroup ht K
  suffices hp : p γ from hp c
  refine (t.rationalBase ht).induction_simple_reflect γ (p := p) (fun β hβ d ↦ ?_)
    (fun β j hβ hj d ↦ ?_)
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hβ
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨d, rfl⟩⟩)
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hj
    let w : t.innerAutGroup ht K := ⟨t.weylGL ht K (t.simpleIndex ht i), hsimple_weyl i⟩
    let φ := t.innerAutLieEquiv ht K w
    let ε : ℤˣ := t.chevalleyWeylSign ht (t.simpleIndex ht i) β
    have hφ_of : LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv = w.1 := by
      apply Units.ext; apply LinearMap.ext; intro z; rfl
    have hφ_apply : φ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β) =
        ((ε : ℤ) : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) β)) := by
      change t.weylGL ht K (t.simpleIndex ht i) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β) = _
      rw [t.weylGL_chevalleySystem ht K (t.simpleIndex ht i) β, Int.cast_smul_eq_zsmul]
    have hε_sq : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
      have : (ε : ℤ) * (ε : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      exact_mod_cast this
    have hd : d * ((ε : ℤ) : K) * ((ε : ℤ) : K) = d := by rw [mul_assoc, hε_sq, mul_one]
    have hconj := t.conj_rootExpGL_eq_rootExpGL ht K hφ_apply (d * ((ε : ℤ) : K))
    rw [hφ_of, hd] at hconj
    rw [reflectionPerm_rationalRootSystem, ← hconj]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ w.2 (hβ _)) (Subgroup.inv_mem _ w.2)

/-- Every Weyl element `t.weylGL ht K α` lies in `t.innerAutGroup ht K`. -/
theorem weylGL_mem_innerAutGroup (α : Fin t.numRoots) :
    t.weylGL ht K α ∈ t.innerAutGroup ht K :=
  Subgroup.mul_mem _
    (Subgroup.mul_mem _ (t.rootExpGL_mem_innerAutGroup ht K α 1)
      (t.rootExpGL_mem_innerAutGroup ht K _ (-1)))
    (t.rootExpGL_mem_innerAutGroup ht K α 1)

end InnerAut

/-! ### Lie-algebraic spherical double-flag criterion and structural properties -/

section LieSpherical

/-- Pure linear-algebra reformulation: `(X, Y₁, Y₂) ↦ (X - Y₁, X - Y₂)` maps `W × V₁ × V₂`
surjectively onto `E × E` if and only if `V₁ + V₂ = E` and `W + (V₁ ∩ V₂) = E`. -/
theorem exists_sub_pair_iff_sup_and_inf (K : Type u) [Field K]
    {E : Type*} [AddCommGroup E] [Module K E] (W V₁ V₂ : Submodule K E) :
    (∀ z₁ z₂ : E, ∃ x ∈ W, ∃ y₁ ∈ V₁, ∃ y₂ ∈ V₂, x - y₁ = z₁ ∧ x - y₂ = z₂) ↔
      V₁ ⊔ V₂ = ⊤ ∧ W ⊔ (V₁ ⊓ V₂) = ⊤ := by
  constructor
  · intro hsurj
    constructor
    · rw [eq_top_iff]
      intro z _
      obtain ⟨x, -, y₁, hy₁, y₂, hy₂, h1, h2⟩ := hsurj 0 z
      have hz : z = y₁ + (-y₂) := by
        have hx : x = y₁ := sub_eq_zero.mp h1
        rw [← h2, hx, sub_eq_add_neg]
      rw [hz]
      exact Submodule.add_mem_sup hy₁ (V₂.neg_mem hy₂)
    · rw [eq_top_iff]
      intro z _
      obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ := hsurj z z
      have hy : y₁ = y₂ := sub_right_inj.mp (h1.trans h2.symm)
      have hy_inf : y₁ ∈ V₁ ⊓ V₂ := ⟨hy₁, hy ▸ hy₂⟩
      have hz : z = x + (-y₁) := by rw [← h1, sub_eq_add_neg]
      rw [hz]
      exact Submodule.add_mem_sup hx ((V₁ ⊓ V₂).neg_mem hy_inf)
  · rintro ⟨hV, hW⟩ z₁ z₂
    have hdiff : z₂ - z₁ ∈ V₁ ⊔ V₂ := by rw [hV]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, hdu⟩ := Submodule.mem_sup.mp hdiff
    have hw_mem : z₁ + u₁ ∈ W ⊔ (V₁ ⊓ V₂) := by rw [hW]; trivial
    obtain ⟨x, hx, v, ⟨hv₁, hv₂⟩, hxv⟩ := Submodule.mem_sup.mp hw_mem
    refine ⟨x, hx, u₁ - v, V₁.sub_mem hu₁ hv₁, -u₂ - v, V₂.sub_mem (V₂.neg_mem hu₂) hv₂, ?_, ?_⟩
    · calc x - (u₁ - v) = (x + v) - u₁ := by abel
        _ = (z₁ + u₁) - u₁ := by rw [hxv]
        _ = z₁ := by abel
    · calc x - (-u₂ - v) = (x + v) + u₂ := by abel
        _ = (z₁ + u₁) + u₂ := by rw [hxv]
        _ = z₁ + (u₁ + u₂) := by abel
        _ = z₁ + (z₂ - z₁) := by rw [hdu]
        _ = z₂ := by abel

variable (t ht) (K : Type u) [Field K] [CharZero K]

/-- The Lie-algebraic double-flag surjectivity condition: there exist inner automorphisms
`φ₁, φ₂ ∈ Int(g_K)` such that `(X, Y₁, Y₂) ↦ (X - φ₁ • Y₁, X - φ₂ • Y₂)` maps
`𝔟 × 𝔭_J × 𝔭_J` surjectively onto `𝔤 × 𝔤`. -/
def IsLieSphericalDoubleFlag (J : Set (Fin t.rank)) : Prop :=
  ∃ φ₁ φ₂ : t.innerAutGroup ht K,
    ∀ z₁ z₂ : K ⊗[ℚ] t.lieAlgebra ht,
      ∃ x ∈ t.borelLieSubalgebra ht K,
      ∃ y₁ ∈ t.parabolicLieSubalgebra ht K J,
      ∃ y₂ ∈ t.parabolicLieSubalgebra ht K J,
        x - φ₁.1 • y₁ = z₁ ∧ x - φ₂.1 • y₂ = z₂

/-- Intersection reformulation of `IsLieSphericalDoubleFlag`: there exist `φ₁, φ₂ ∈ Int(g_K)`
with `φ₁(𝔭_J) + φ₂(𝔭_J) = 𝔤` and `𝔟 + (φ₁(𝔭_J) ∩ φ₂(𝔭_J)) = 𝔤`. -/
theorem isLieSphericalDoubleFlag_iff_sup_and_inf (J : Set (Fin t.rank)) :
    t.IsLieSphericalDoubleFlag ht K J ↔
      ∃ φ₁ φ₂ : t.innerAutGroup ht K,
        ((t.parabolicLieSubalgebra ht K J).toSubmodule.map
            (φ₁.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))) ⊔
          ((t.parabolicLieSubalgebra ht K J).toSubmodule.map
            (φ₂.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))) = ⊤ ∧
        (t.borelLieSubalgebra ht K).toSubmodule ⊔
          (((t.parabolicLieSubalgebra ht K J).toSubmodule.map
              (φ₁.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))) ⊓
            ((t.parabolicLieSubalgebra ht K J).toSubmodule.map
              (φ₂.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht)))) = ⊤ := by
  constructor
  · rintro ⟨φ₁, φ₂, hsurj⟩
    refine ⟨φ₁, φ₂, (exists_sub_pair_iff_sup_and_inf K _ _ _).mp fun z₁ z₂ ↦ ?_⟩
    obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ := hsurj z₁ z₂
    exact ⟨x, hx, φ₁.1 • y₁, ⟨y₁, hy₁, rfl⟩, φ₂.1 • y₂, ⟨y₂, hy₂, rfl⟩, h1, h2⟩
  · rintro ⟨φ₁, φ₂, hV, hW⟩
    refine ⟨φ₁, φ₂, fun z₁ z₂ ↦ ?_⟩
    have hsurj := (exists_sub_pair_iff_sup_and_inf K
      (t.borelLieSubalgebra ht K).toSubmodule
      ((t.parabolicLieSubalgebra ht K J).toSubmodule.map
        (φ₁.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht)))
      ((t.parabolicLieSubalgebra ht K J).toSubmodule.map
        (φ₂.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht)))).mpr ⟨hV, hW⟩
    obtain ⟨x, hx, w₁, hw₁, w₂, hw₂, h1, h2⟩ := hsurj z₁ z₂
    obtain ⟨y₁, hy₁, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨y₂, hy₂, rfl⟩ := Submodule.mem_map.mp hw₂
    exact ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩

/-- Monotonicity of `IsLieSphericalDoubleFlag` in the parabolic subset `J`. -/
theorem isLieSphericalDoubleFlag_mono {I J : Set (Fin t.rank)} (hIJ : I ⊆ J)
    (hI : t.IsLieSphericalDoubleFlag ht K I) :
    t.IsLieSphericalDoubleFlag ht K J := by
  obtain ⟨φ₁, φ₂, hsurj⟩ := hI
  refine ⟨φ₁, φ₂, fun z₁ z₂ ↦ ?_⟩
  obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ := hsurj z₁ z₂
  exact ⟨x, hx, y₁, t.parabolicLieSubalgebra_mono ht K hIJ hy₁,
    y₂, t.parabolicLieSubalgebra_mono ht K hIJ hy₂, h1, h2⟩

/-- **Root-count dimension bound**: if `t.IsLieSphericalDoubleFlag ht K J`, then
`|Φ^+| ≤ 2 |Φ_J^+| + t.rank`. -/
theorem ncard_posRoots_le_two_mul_ncard_leviPosRootSet_add_rank_of_isLieSphericalDoubleFlag
    {J : Set (Fin t.rank)} (h : t.IsLieSphericalDoubleFlag ht K J) :
    (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard ≤
      2 * (t.leviPosRootSet ht J).ncard + t.rank := by
  obtain ⟨φ₁, φ₂, hV, hW⟩ := (t.isLieSphericalDoubleFlag_iff_sup_and_inf ht K J).mp h
  let P : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) := (t.parabolicLieSubalgebra ht K J).toSubmodule
  let W : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) := (t.borelLieSubalgebra ht K).toSubmodule
  let V₁ : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
    P.map (φ₁.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))
  let V₂ : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
    P.map (φ₂.1 : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))
  have hdim1 : Module.finrank K V₁ = Module.finrank K P :=
    LinearEquiv.finrank_eq (φ₁.1.toLinearEquiv.submoduleMap P).symm
  have hdim2 : Module.finrank K V₂ = Module.finrank K P :=
    LinearEquiv.finrank_eq (φ₂.1.toLinearEquiv.submoduleMap P).symm
  have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  rw [hV, finrank_top, hdim1, hdim2] at hsup1
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq W (V₁ ⊓ V₂)
  rw [hW, finrank_top] at hsup2
  have hP : Module.finrank K P = t.rank + (t.parabolicRootSet ht J).ncard :=
    t.finrank_parabolicLieSubalgebra ht K J
  have hWdim : Module.finrank K W =
      t.rank + (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).ncard :=
    t.finrank_borelLieSubalgebra ht K
  have hG : Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = t.rank + t.numRoots :=
    t.finrank_lieAlgebra_baseChange ht K
  have hpar := t.ncard_parabolicRootSet ht J
  have hnum := t.two_mul_ncard_posRoots ht
  omega

/-- Scalar extension of `t.diagramLieEquiv ht hτ` to `K ⊗[ℚ] t.lieAlgebra ht`. -/
def diagramLieEquivK {τ : Equiv.Perm (Fin t.rank)} (hτ : τ ∈ t.diagramSymmetry) :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht) :=
  let ψℚ : t.lieAlgebra ht ≃ₗ⁅ℚ⁆ t.lieAlgebra ht := t.diagramLieEquiv ht hτ
  let ψLin : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ[K] (K ⊗[ℚ] t.lieAlgebra ht) :=
    LinearEquiv.ofLinearMap (ψℚ.toLinearEquiv.toLinearMap.baseChange K)
      (ψℚ.symm.toLinearEquiv.toLinearMap.baseChange K)
      (by
        apply LinearMap.ext; intro z
        induction z using TensorProduct.inductionOn with
        | tmul c u =>
          change c ⊗ₜ[ℚ] ψℚ (ψℚ.symm u) = c ⊗ₜ[ℚ] u
          rw [LieEquiv.apply_symm_apply]
        | add a b ha hb => simp only [map_add, ha, hb])
      (by
        apply LinearMap.ext; intro z
        induction z using TensorProduct.inductionOn with
        | tmul c u =>
          change c ⊗ₜ[ℚ] ψℚ.symm (ψℚ u) = c ⊗ₜ[ℚ] u
          rw [LieEquiv.symm_apply_apply]
        | add a b ha hb => simp only [map_add, ha, hb])
  { ψLin with
    map_lie' := fun {x y} ↦ by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
        change ψLin ⁅a + b, y⁆ = ⁅ψLin (a + b), ψLin y⁆
        rw [add_lie, map_add, map_add, add_lie]
        exact congrArg₂ (· + ·) ha hb
      | tmul c₁ u₁ =>
        induction y using TensorProduct.inductionOn with
        | add a b ha hb =>
          change ψLin ⁅c₁ ⊗ₜ[ℚ] u₁, a + b⁆ = ⁅ψLin (c₁ ⊗ₜ[ℚ] u₁), ψLin (a + b)⁆
          rw [lie_add, map_add, map_add, lie_add]
          exact congrArg₂ (· + ·) ha hb
        | tmul c₂ u₂ =>
          change (c₁ * c₂) ⊗ₜ[ℚ] ψℚ ⁅u₁, u₂⁆ = ⁅c₁ ⊗ₜ[ℚ] ψℚ u₁, c₂ ⊗ₜ[ℚ] ψℚ u₂⁆
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LieEquiv.map_lie] }

/-- Evaluation of the base-changed diagram automorphism `diagramLieEquivK` on pure tensors. -/
theorem diagramLieEquivK_tmul {τ : Equiv.Perm (Fin t.rank)} (hτ : τ ∈ t.diagramSymmetry)
    (c : K) (u : t.lieAlgebra ht) :
    t.diagramLieEquivK ht K hτ (c ⊗ₜ[ℚ] u) = c ⊗ₜ[ℚ] t.diagramLieEquiv ht hτ u :=
  LinearMap.baseChange_tmul _ _ _

private theorem parabolicHeight_diagramRootPerm {τ : Equiv.Perm (Fin t.rank)}
    (hτ : τ ∈ t.diagramSymmetry) (S : Set (Fin t.rank)) (γ : Fin t.numRoots) :
    t.parabolicHeight ht (τ '' S)
        ((t.rationalRootSystem ht).root (t.diagramRootPerm ht hτ γ)) =
      t.parabolicHeight ht S ((t.rationalRootSystem ht).root γ) := by
  let F : (Fin t.rank → ℚ) →ₗ[ℚ] (Fin t.rank → ℚ) :=
    (LinearEquiv.funCongrLeft ℚ ℚ τ.symm).toLinearMap
  have hroot_F : ∀ δ : Fin t.numRoots,
      (t.rationalRootSystem ht).root (t.diagramRootPerm ht hτ δ) =
        F ((t.rationalRootSystem ht).root δ) := by
    intro δ
    have hZ := congrArg (fun f ↦ f δ) (t.diagramAut ht hτ).toHom.root_weightMap
    simp only [Function.comp_apply, diagramAut_indexEquiv, diagramAut_weightMap] at hZ
    ext k
    have hZk : (t.simplyConnectedRootDatum ht).root δ (τ.symm k) =
        (t.simplyConnectedRootDatum ht).root (t.diagramRootPerm ht hτ δ) k := congrFun hZ k
    simp only [root_rationalRootSystem, F, LinearEquiv.coe_toLinearMap,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    exact_mod_cast hZk.symm
  have hcomp : (t.parabolicHeight ht (τ '' S)).comp F = t.parabolicHeight ht S := by
    apply (t.rationalBase ht).toWeightBasis.ext
    intro s
    obtain ⟨i, hi⟩ := exists_simpleIndex_eq_of_mem_support s.2
    have hsb : (t.rationalBase ht).toWeightBasis s =
        (t.rationalRootSystem ht).root (t.simpleIndex ht i) := by
      rw [RootPairing.Base.toWeightBasis_apply, hi]
    rw [LinearMap.comp_apply, hsb, ← hroot_F, diagramRootPerm_simpleIndex,
      parabolicHeight_root_simpleIndex, parabolicHeight_root_simpleIndex]
    classical
    have hmem_iff : τ i ∈ τ '' S ↔ i ∈ S :=
      ⟨fun ⟨j, hj, hji⟩ ↦ τ.injective hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
    simp only [hmem_iff]
  rw [hroot_F, ← LinearMap.comp_apply, hcomp]

private theorem isLieSphericalDoubleFlag_diagramSymmetry_fwd {τ : Equiv.Perm (Fin t.rank)}
    (hτ : τ ∈ t.diagramSymmetry) {I : Set (Fin t.rank)}
    (hI : t.IsLieSphericalDoubleFlag ht K I) :
    t.IsLieSphericalDoubleFlag ht K (τ '' I) := by
  obtain ⟨φ₁, φ₂, hsurj⟩ := hI
  let ψ := t.diagramLieEquivK ht K hτ
  let ψGL : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv ψ.toLinearEquiv
  have hψ_conj : ∀ φ ∈ t.innerAutGroup ht K, ψGL * φ * ψGL⁻¹ ∈ t.innerAutGroup ht K := by
    intro φ hφ
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hφ
    · intro g hg
      rw [Set.mem_iUnion] at hg
      rcases hg with ⟨i, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩
      · have h1 : ψ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.simpleIndex ht i)) =
            (1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.simpleIndex ht (τ i))) := by
          rw [one_smul, diagramLieEquivK_tmul, chevalleySystem_simpleIndex,
            chevalleySystem_simpleIndex, diagramLieEquiv_lieBasis_e]
        rw [t.conj_rootExpGL_eq_rootExpGL ht K h1 c, mul_one]
        exact t.rootExpGL_mem_innerAutGroup ht K _ c
      · have h1 : ψ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.negSimpleIndex ht i)) =
            (1 : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.negSimpleIndex ht (τ i))) := by
          rw [one_smul, diagramLieEquivK_tmul, negSimpleIndex_def, negSimpleIndex_def,
            chevalleySystem_reflectionPerm_simpleIndex,
            chevalleySystem_reflectionPerm_simpleIndex, diagramLieEquiv_lieBasis_f]
        rw [t.conj_rootExpGL_eq_rootExpGL ht K h1 c, mul_one]
        exact t.rootExpGL_mem_innerAutGroup ht K _ c
    · simp
    · intro a b _ _ ha hb
      have : ψGL * (a * b) * ψGL⁻¹ = (ψGL * a * ψGL⁻¹) * (ψGL * b * ψGL⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ ha hb
    · intro a _ ha
      have : ψGL * a⁻¹ * ψGL⁻¹ = (ψGL * a * ψGL⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ ha
  have hψ_parab : ∀ (S : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht),
      x ∈ t.parabolicLieSubalgebra ht K S → ψ x ∈ t.parabolicLieSubalgebra ht K (τ '' S) := by
    intro S x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨i, rfl⟩ | ⟨γ, hγ, rfl⟩)
      · rw [diagramLieEquivK_tmul, diagramLieEquiv_lieBasis_h]
        exact t.tmul_h_mem_parabolicLieSubalgebra ht K (τ '' S) (τ i)
      · have hzsmul : (1 : K) ⊗ₜ[ℚ]
            ((t.chevalleyDiagramSign ht hτ γ : ℤ) •
              t.chevalleySystem ht (t.diagramRootPerm ht hτ γ)) =
            (t.chevalleyDiagramSign ht hτ γ : ℤ) •
              ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.diagramRootPerm ht hτ γ)) :=
          map_zsmul (TensorProduct.mk ℚ K (t.lieAlgebra ht) 1) _ _
        rw [diagramLieEquivK_tmul, diagramLieEquiv_chevalleySystem, hzsmul,
          ← Int.cast_smul_eq_zsmul K]
        refine (t.parabolicLieSubalgebra ht K (τ '' S)).smul_mem _
          (t.tmul_chevalleySystem_mem_parabolicLieSubalgebra ht K ?_)
        change 0 ≤ t.parabolicHeight ht (τ '' S)
          ((t.rationalRootSystem ht).root (t.diagramRootPerm ht hτ γ))
        rw [t.parabolicHeight_diagramRootPerm ht hτ S γ]; exact hγ
    · rw [map_zero]; exact (t.parabolicLieSubalgebra ht K (τ '' S)).zero_mem
    · intro u v _ _ hu hv
      rw [map_add]; exact (t.parabolicLieSubalgebra ht K (τ '' S)).add_mem hu hv
    · intro c u _ hu
      rw [map_smul]; exact (t.parabolicLieSubalgebra ht K (τ '' S)).smul_mem c hu
  refine ⟨⟨ψGL * φ₁.1 * ψGL⁻¹, hψ_conj φ₁.1 φ₁.2⟩,
    ⟨ψGL * φ₂.1 * ψGL⁻¹, hψ_conj φ₂.1 φ₂.2⟩, fun z₁ z₂ ↦ ?_⟩
  obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ := hsurj (ψ.symm z₁) (ψ.symm z₂)
  have hxB : ψ x ∈ t.borelLieSubalgebra ht K := by
    have h := hψ_parab ∅ x hx; rwa [Set.image_empty] at h
  have hact : ∀ (g : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht))
      (v : K ⊗[ℚ] t.lieAlgebra ht), (ψGL * g * ψGL⁻¹) • (ψ v) = ψ (g • v) := fun g v ↦ by
    simp only [mul_smul]
    have hinv : ψGL⁻¹ • (ψ v) = v := LieEquiv.symm_apply_apply ψ v
    rw [hinv]; rfl
  refine ⟨ψ x, hxB, ψ y₁, hψ_parab I y₁ hy₁, ψ y₂, hψ_parab I y₂ hy₂,
    by rw [hact, ← map_sub, h1, LieEquiv.apply_symm_apply],
    by rw [hact, ← map_sub, h2, LieEquiv.apply_symm_apply]⟩

/-- Diagram-symmetry invariance: any diagram symmetry `σ ∈ t.diagramSymmetry` preserves
`IsLieSphericalDoubleFlag`. -/
theorem isLieSphericalDoubleFlag_diagramSymmetry_iff {σ : Equiv.Perm (Fin t.rank)}
    (hσ : σ ∈ t.diagramSymmetry) (J : Set (Fin t.rank)) :
    t.IsLieSphericalDoubleFlag ht K J ↔ t.IsLieSphericalDoubleFlag ht K (σ '' J) := by
  refine ⟨t.isLieSphericalDoubleFlag_diagramSymmetry_fwd ht K hσ, fun h ↦ ?_⟩
  have hinv : σ⁻¹ ∈ t.diagramSymmetry := Subgroup.inv_mem _ hσ
  have himg : (σ⁻¹ : Equiv.Perm (Fin t.rank)) '' (σ '' J) = J := by
    rw [Set.image_image]
    have hid : ∀ x : Fin t.rank, σ⁻¹ (σ x) = x := fun x ↦ Equiv.symm_apply_apply σ x
    simp [hid]
  simpa only [himg] using t.isLieSphericalDoubleFlag_diagramSymmetry_fwd ht K hinv h

end LieSpherical

/-- Positive and negative non-vacuity witnesses for `IsLieSphericalDoubleFlag` over `ℚ`:
1. In `A₁` (`dim 𝔤 = 3`, `dim 𝔟 = 2`), the **proper** parabolic `J = ∅ ≠ Set.univ` is Lie-spherical
   (witnessed by the nontrivial inner automorphisms `weylGL α` and `rootExpGL (-α) (-1)`).
2. In `A₂` (`dim 𝔤 = 8`), the proper parabolic `J = ∅` is **not** Lie-spherical (`3 > 2·0 + 2`). -/
theorem witness_A1_and_A2_rat :
    (∃ ht : (DynkinType.A 1).Valid, Nontrivial ((DynkinType.A 1).lieAlgebra ht) ∧
      Module.finrank ℚ ((DynkinType.A 1).lieAlgebra ht) = 3 ∧
      Module.finrank ℚ ((DynkinType.A 1).borelLieSubalgebra ht ℚ) = 2 ∧
      (∅ : Set (Fin (DynkinType.A 1).rank)) ≠ Set.univ ∧
      (DynkinType.A 1).IsLieSphericalDoubleFlag ht ℚ ∅) ∧
    (∃ ht : (DynkinType.A 2).Valid, Nontrivial ((DynkinType.A 2).lieAlgebra ht) ∧
      ¬ (DynkinType.A 2).IsLieSphericalDoubleFlag ht ℚ ∅) := by
  constructor
  · have ht : (DynkinType.A 1).Valid := by decide
    have hfin : Module.finrank ℚ ((DynkinType.A 1).lieAlgebra ht) = 3 := by
      rw [(DynkinType.A 1).finrank_lieAlgebra ht]; rfl
    have hpos : (posRoots ((DynkinType.A 1).rationalRootSystem ht)
        ((DynkinType.A 1).rationalBase ht)).ncard = 1 := by
      have h2 := (DynkinType.A 1).two_mul_ncard_posRoots ht; change 2 * _ = 2 at h2; omega
    have hne : (∅ : Set (Fin (DynkinType.A 1).rank)) ≠ Set.univ := fun h ↦
      Set.notMem_empty (⟨0, by decide⟩ : Fin (DynkinType.A 1).rank) (h.symm ▸ Set.mem_univ _)
    refine ⟨ht, Module.nontrivial_of_finrank_pos (R := ℚ) (by omega), hfin,
      by rw [(DynkinType.A 1).finrank_borelLieSubalgebra ht ℚ, hpos]; rfl, hne, ?_⟩
    rw [(DynkinType.A 1).isLieSphericalDoubleFlag_iff_sup_and_inf ht ℚ ∅]
    let i0 : Fin (DynkinType.A 1).rank := ⟨0, by decide⟩
    let α := (DynkinType.A 1).simpleIndex ht i0
    let nα := (DynkinType.A 1).negSimpleIndex ht i0
    have htr := (DynkinType.A 1).isSl2Triple_chevalleySystem ht α
    let h0c := LieAlgebra.IsKilling.coroot (L := (DynkinType.A 1).lieAlgebra ht)
      (H := (DynkinType.A 1).cartanSubalgebra ht) (((DynkinType.A 1).rootEquiv ht α).1)
    let h0 : (DynkinType.A 1).lieAlgebra ht := h0c
    let e0 := (DynkinType.A 1).chevalleySystem ht α
    let f0 := (DynkinType.A 1).chevalleySystem ht nα
    let hK : ℚ ⊗[ℚ] (DynkinType.A 1).lieAlgebra ht := (1 : ℚ) ⊗ₜ[ℚ] h0
    let eK : ℚ ⊗[ℚ] (DynkinType.A 1).lieAlgebra ht := (1 : ℚ) ⊗ₜ[ℚ] e0
    let fK : ℚ ⊗[ℚ] (DynkinType.A 1).lieAlgebra ht := (1 : ℚ) ⊗ₜ[ℚ] f0
    let c0 : ℚ := ((DynkinType.A 1).cartanBasis ht).repr h0c i0
    have hrank1 : ∀ j : Fin (DynkinType.A 1).rank, j = i0 := fun j ↦
      Fin.ext (by have hj : j.1 < 1 := j.2; change j.1 = 0; omega)
    have hh0_eq : h0 = c0 • ((DynkinType.A 1).lieBasis ht).h i0 := by
      have hr := congrArg ((DynkinType.A 1).cartanSubalgebra ht).incl
        (((DynkinType.A 1).cartanBasis ht).sum_repr h0c)
      have huniv : (Finset.univ : Finset (Fin (DynkinType.A 1).rank)) = {i0} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, hrank1 j]
      rw [huniv, Finset.sum_singleton] at hr
      simpa only [h0, c0, map_smul, LieSubalgebra.coe_incl, coe_cartanBasis] using hr.symm
    have hc0 : c0 ≠ 0 := fun hz ↦ htr.h_ne_zero (by change h0 = 0; rw [hh0_eq, hz, zero_smul])
    have hhK_B : hK ∈ ((DynkinType.A 1).parabolicLieSubalgebra ht ℚ ∅).toSubmodule := by
      have h1 : hK = c0 • ((1 : ℚ) ⊗ₜ[ℚ] ((DynkinType.A 1).lieBasis ht).h i0) := by
        change (1 : ℚ) ⊗ₜ[ℚ] h0 = _; rw [hh0_eq, TensorProduct.tmul_smul]
      rw [h1]; exact Submodule.smul_mem _ _
        ((DynkinType.A 1).tmul_h_mem_parabolicLieSubalgebra ht ℚ ∅ i0)
    have heK_B : eK ∈ ((DynkinType.A 1).parabolicLieSubalgebra ht ℚ ∅).toSubmodule :=
      (DynkinType.A 1).tmul_chevalleySystem_mem_parabolicLieSubalgebra ht ℚ
        (((DynkinType.A 1).mem_parabolicRootSet_iff ht ∅).mpr (by
          rw [(DynkinType.A 1).parabolicHeight_root_simpleIndex ht ∅ i0]
          simp only [Set.notMem_empty, ↓reduceIte]; exact zero_le_one))
    have hα_ne : α ≠ nα := fun heq ↦ by
      have h1 := (DynkinType.A 1).parabolicHeight_root_simpleIndex ht ∅ i0
      have h2 := (DynkinType.A 1).parabolicHeight_root_negSimpleIndex ht ∅ i0
      have h3 := congrArg (fun x ↦ ((DynkinType.A 1).parabolicHeight ht ∅)
        (((DynkinType.A 1).rationalRootSystem ht).root x)) heq
      simp only [Set.notMem_empty, ↓reduceIte] at h1 h2; linarith
    have htop : ∀ S : Submodule ℚ (ℚ ⊗[ℚ] (DynkinType.A 1).lieAlgebra ht),
        hK ∈ S → eK ∈ S → fK ∈ S → S = ⊤ := fun S hh he hf ↦ by
      rw [eq_top_iff]; intro z _
      rw [← ((DynkinType.A 1).chevalleyBasisK ht ℚ).sum_repr z]
      refine S.sum_mem fun x _ ↦ S.smul_mem _ ?_
      rcases x with i | γ
      · have heq : (1 : ℚ) ⊗ₜ[ℚ] ((DynkinType.A 1).lieBasis ht).h i0 = c0⁻¹ • hK := by
          change _ = c0⁻¹ • ((1 : ℚ) ⊗ₜ[ℚ] h0)
          rw [hh0_eq, TensorProduct.tmul_smul, inv_smul_smul₀ hc0]
        simpa only [chevalleyBasisK_inl, hrank1 i, heq] using S.smul_mem c0⁻¹ hh
      · have hγ : γ = α ∨ γ = nα := by
          have : γ.1 < 2 := γ.2; have : α.1 < 2 := α.2; have : nα.1 < 2 := nα.2
          have : α.1 ≠ nα.1 := fun he ↦ hα_ne (Fin.ext he)
          by_cases hga : γ.1 = α.1
          · exact Or.inl (Fin.ext hga)
          · exact Or.inr (Fin.ext (by omega))
        rcases hγ with rfl | rfl
        · simpa only [chevalleyBasisK_inr] using he
        · simpa only [chevalleyBasisK_inr] using hf
    let φ₁ : (DynkinType.A 1).innerAutGroup ht ℚ :=
      ⟨(DynkinType.A 1).weylGL ht ℚ α, (DynkinType.A 1).weylGL_mem_innerAutGroup ht ℚ α⟩
    let φ₂ : (DynkinType.A 1).innerAutGroup ht ℚ :=
      ⟨(DynkinType.A 1).rootExpGL ht ℚ nα (-1),
        (DynkinType.A 1).rootExpGL_mem_innerAutGroup ht ℚ nα (-1)⟩
    have hφ₁_h : φ₁.1 • hK = -hK := by
      change (DynkinType.A 1).weylGL ht ℚ α • ((1 : ℚ) ⊗ₜ[ℚ] h0) = -((1 : ℚ) ⊗ₜ[ℚ] h0)
      rw [(DynkinType.A 1).weylGL_tmul ht ℚ α 1 h0,
        TauCeti.weylAut_apply_h (t := htr) _ _, TensorProduct.tmul_neg]
    have hφ₁_e : φ₁.1 • eK = -fK := by
      change (DynkinType.A 1).weylGL ht ℚ α • ((1 : ℚ) ⊗ₜ[ℚ] e0) = -((1 : ℚ) ⊗ₜ[ℚ] f0)
      rw [(DynkinType.A 1).weylGL_tmul ht ℚ α 1 e0,
        TauCeti.weylAut_apply_e (t := htr) _ _, TensorProduct.tmul_neg]; rfl
    have hnil_neg : ∀ z, ∃ k,
        ((LieAlgebra.ad ℚ ((DynkinType.A 1).lieAlgebra ht) (-f0)) ^ k) z = 0 := fun z ↦
      (((DynkinType.A 1).isNilpotent_ad_chevalleySystem ht nα).exists_pow_apply_eq_zero z).imp
        fun _ ↦ ad_neg_pow_apply_eq_zero
    have hφ₂_eq : ∀ y : (DynkinType.A 1).lieAlgebra ht,
        φ₂.1 • ((1 : ℚ) ⊗ₜ[ℚ] y) = (1 : ℚ) ⊗ₜ[ℚ] TauCeti.expAd (K := ℚ) (-f0) hnil_neg y := by
      intro y
      have hq : ∀ z, ∃ k,
          ((LieAlgebra.ad ℚ ((DynkinType.A 1).lieAlgebra ht) ((-1 : ℚ) • f0)) ^ k) z = 0 := by
        simpa only [neg_one_smul] using hnil_neg
      have hcongr : ∀ {u v : (DynkinType.A 1).lieAlgebra ht} {hu hv},
          u = v → TauCeti.expAd (K := ℚ) u hu y = TauCeti.expAd (K := ℚ) v hv y := by
        rintro u _ hu hv rfl; rfl
      exact ((DynkinType.A 1).rootExpGL_rat_tmul ht ℚ nα (-1) y hq).trans
        (congrArg ((1 : ℚ) ⊗ₜ[ℚ] ·) (hcongr (neg_one_smul ℚ f0)))
    have hφ₂_h : φ₂.1 • hK = hK - (2 : ℚ) • fK := by
      rw [hφ₂_eq h0, TauCeti.expAd_neg_f_apply_h (t := htr) hnil_neg, TensorProduct.tmul_sub]
      simp only [hK, fK, two_smul, TensorProduct.tmul_add]; rfl
    have hφ₂_e : φ₂.1 • eK = eK + hK - fK := by
      rw [hφ₂_eq e0, TauCeti.expAd_neg_f_apply_e (t := htr) hnil_neg,
        TensorProduct.tmul_sub, TensorProduct.tmul_add]
    let B : Submodule ℚ (ℚ ⊗[ℚ] (DynkinType.A 1).lieAlgebra ht) :=
      ((DynkinType.A 1).parabolicLieSubalgebra ht ℚ ∅).toSubmodule
    let V₁ := B.map (φ₁.1 : Module.End ℚ _); let V₂ := B.map (φ₂.1 : Module.End ℚ _)
    have hhV₁ : hK ∈ V₁ := ⟨-hK, B.neg_mem hhK_B, by
      change φ₁.1 • (-hK) = hK; rw [smul_neg, hφ₁_h, neg_neg]⟩
    have hfV₁ : fK ∈ V₁ := ⟨-eK, B.neg_mem heK_B, by
      change φ₁.1 • (-eK) = fK; rw [smul_neg, hφ₁_e, neg_neg]⟩
    refine ⟨φ₁, φ₂, ?_, ?_⟩
    · refine htop (V₁ ⊔ V₂) (Submodule.mem_sup_left hhV₁) ?_ (Submodule.mem_sup_left hfV₁)
      have hsum := (V₁ ⊔ V₂).add_mem ((V₁ ⊔ V₂).sub_mem (Submodule.mem_sup_right ⟨eK, heK_B, hφ₂_e⟩)
        (Submodule.mem_sup_left hhV₁)) (Submodule.mem_sup_left hfV₁)
      have he_eq : eK + hK - fK - hK + fK = eK := by abel
      rwa [he_eq] at hsum
    · refine htop (B ⊔ (V₁ ⊓ V₂)) (Submodule.mem_sup_left hhK_B) (Submodule.mem_sup_left heK_B) ?_
      have hinf : hK - (2 : ℚ) • fK ∈ V₁ ⊓ V₂ :=
        ⟨V₁.sub_mem hhV₁ (V₁.smul_mem 2 hfV₁), ⟨hK, hhK_B, hφ₂_h⟩⟩
      have h2f : (2 : ℚ) • fK ∈ B ⊔ (V₁ ⊓ V₂) := by
        simpa only [sub_sub_cancel] using (B ⊔ (V₁ ⊓ V₂)).sub_mem
          (Submodule.mem_sup_left hhK_B) (Submodule.mem_sup_right hinf)
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul] using
        (B ⊔ (V₁ ⊓ V₂)).smul_mem (2 : ℚ)⁻¹ h2f
  · have ht : (DynkinType.A 2).Valid := by decide
    refine ⟨ht, Module.nontrivial_of_finrank_pos (R := ℚ) (by
      rw [(DynkinType.A 2).finrank_lieAlgebra ht]; decide), fun h ↦ ?_⟩
    have hbound :=
      ncard_posRoots_le_two_mul_ncard_leviPosRootSet_add_rank_of_isLieSphericalDoubleFlag
        (DynkinType.A 2) ht ℚ h
    have h2 := (DynkinType.A 2).two_mul_ncard_posRoots ht; change 2 * _ = 6 at h2
    have hlevi : (DynkinType.A 2).leviPosRootSet ht ∅ = ∅ := by
      ext γ
      simp only [leviPosRootSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hh; rw [(DynkinType.A 2).parabolicHeight_empty_root ht γ] at hh
      exact ((DynkinType.A 2).rationalBase ht).height_ne_zero γ (by exact_mod_cast hh)
    rw [hlevi, Set.ncard_empty] at hbound; change _ ≤ _ + 2 at hbound; omega

end

end TauCeti.DynkinType
