module

public import PaperLib.Algebra.Lie.Witt.OneVariable
public import PaperLib.Algebra.Lie.Witt.TensorField
public import TauCeti.Algebra.Lie.GeneralLinear.Classification

import PaperLib.Algebra.Lie.Witt.Reductive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Augmentation Quotients and Multivariate Finite-Jet Vanishing for $A \rtimes \mathrm{Der}_K(A)$

For $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ and $\mathcal{W}_n = \mathrm{Der}_K(A)$ over a field
$K$ of characteristic zero, this module develops the structural prerequisites for Eswara Rao's
classification of irreducible associative-compatible weight modules $V$ over
$A \rtimes \mathcal{W}_n$: the augmentation quotient $V / \mathfrak{m}V$, the isomorphism
$V_{\lambda_\alpha} \simeq_K V / \mathfrak{m}V$ and its irreducibility over
$\mathfrak{m}\mathcal{W}_n$, and multivariate finite-jet annihilation and
$\mathfrak{m}^2 \mathcal{W}_n$-vanishing. The headline classification $V \simeq F^\alpha(L(\mu))$
with unique dominant integral $\mu \in K^n$ is completed in
`PaperLib.Algebra.Lie.Witt.WeightClassification`.

## Main declarations

* `Derivation.augActionSubmodule`, `Derivation.AugQuotient`, `Derivation.lie_mk_augQuotient`,
  `Derivation.augActionSubmodule_le_iff`: augmentation submodule $\mathfrak{m}V \le V$ and
  quotient $V / \mathfrak{m}V$.
* `Derivation.augQuotEquivWeightSpace`, `Derivation.isIrreducible_augQuotient`:
  identification $V_{\lambda_\alpha} \simeq_K V / \mathfrak{m}V$ and irreducibility.
* `Derivation.exists_forall_mem_augIdealDerivIdeal_lie_eq_zero_general`,
  `Derivation.forall_mem_augIdealDerivIdeal_two_lie_eq_zero_general`:
  multivariate finite-jet annihilation and $\mathfrak{m}^2 \mathcal{W}_n$-vanishing.

## References

* S. Eswara Rao, J. Algebra **182** (1996), 401–421, Theorem 2.9;
  J. Math. Phys. **45** (2004), 3322–3333.
-/

public section
namespace Derivation
private abbrev LAlg (K : Type*) (n : ℕ) [CommSemiring K] := AddMonoidAlgebra K (Fin n → ℤ)
private abbrev WDer (K : Type*) (n : ℕ) [CommRing K] :=
  Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))

section AugmentationQuotient
variable (K : Type*) (n : ℕ) (V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]

/-- The augmentation action submodule $\mathfrak{m}V \le V$, spanned over `K` by
`(single r 1 - 1) • v` for `r : Fin n → ℤ` and `v : V`. -/
noncomputable def augActionSubmodule : Submodule K V :=
  Submodule.span K {w | ∃ (r : Fin n → ℤ) (v : V),
    (AddMonoidAlgebra.single r (1 : K) - 1) • v = w}

/-- The augmentation quotient $V / \mathfrak{m}V$. -/
abbrev AugQuotient := V ⧸ augActionSubmodule K n V

variable {K n V}

omit [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V] in
/-- Every `(single r 1 - 1) • v` belongs to `augActionSubmodule K n V`. -/
theorem single_sub_one_smul_mem_augActionSubmodule (r : Fin n → ℤ) (v : V) :
    (AddMonoidAlgebra.single r (1 : K) - 1) • v ∈ augActionSubmodule K n V :=
  Submodule.subset_span ⟨r, v, rfl⟩

omit [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V] in
/-- Characterization of submodules containing `augActionSubmodule K n V`. -/
theorem augActionSubmodule_le_iff {S : Submodule K V} :
    augActionSubmodule K n V ≤ S ↔
      ∀ (r : Fin n → ℤ) (v : V), (AddMonoidAlgebra.single r (1 : K) - 1) • v ∈ S := by
  rw [augActionSubmodule, Submodule.span_le]
  exact ⟨fun h r v ↦ h ⟨r, v, rfl⟩, fun h _ ⟨r, v, hr⟩ ↦ hr ▸ h r v⟩

/-- Every `f • v` with `f ∈ augIdealAtOne K n` belongs to `augActionSubmodule K n V`. -/
theorem mem_augIdealAtOne_smul_mem_augActionSubmodule
    {f : AddMonoidAlgebra K (Fin n → ℤ)} (hf : f ∈ AddMonoidAlgebra.augIdealAtOne K n) (v : V) :
    f • v ∈ augActionSubmodule K n V := by
  have hsmul_closed : ∀ (g : AddMonoidAlgebra K (Fin n → ℤ)) {w : V},
      w ∈ augActionSubmodule K n V → g • w ∈ augActionSubmodule K n V := by
    intro g w hw
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_smul]; exact (augActionSubmodule K n V).add_mem ha hb
    | single r c =>
      rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc]
      refine (augActionSubmodule K n V).smul_mem c ?_
      rw [show AddMonoidAlgebra.single r (1 : K) = (AddMonoidAlgebra.single r 1 - 1) + 1 by abel,
        add_smul, one_smul]
      exact (augActionSubmodule K n V).add_mem (single_sub_one_smul_mem_augActionSubmodule r w) hw
  rw [AddMonoidAlgebra.augIdealAtOne_eq_span, Ideal.mem_span_range_iff_exists_fun] at hf
  rcases hf with ⟨c, rfl⟩
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_smul]
  exact hsmul_closed (c i) (single_sub_one_smul_mem_augActionSubmodule (Pi.single i 1) v)

private theorem augDeriv_apply_mem_augIdealAtOne
    (x : augIdealDerivSubalgebra K n 1 le_rfl) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    (x : WDer K n) f ∈ AddMonoidAlgebra.augIdealAtOne K n := by
  rw [eq_sum_smul_wittBasisDeriv_zero x.1]
  change (∑ i : Fin n,
      (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
        x.1 (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
        wittBasisDeriv i 0) f ∈ AddMonoidAlgebra.augIdealAtOne K n
  have hsum : (∑ i : Fin n,
      (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
        x.1 (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
        wittBasisDeriv i 0) f =
      ∑ i : Fin n,
        (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
          x.1 (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) *
          wittBasisDeriv i 0 f := by
    simp [smul_apply, smul_eq_mul]
  rw [hsum]
  refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_
  simpa only [pow_one] using (mem_augIdealDerivSubalgebra_iff.mp x.2) i

variable [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
  [IsAssociativeWittSemiDirectModule K n V]

/-- The Lie subalgebra $\mathfrak{m}\mathcal{W}_n$ preserves `augActionSubmodule K n V`. -/
theorem augDeriv_lie_mem_augActionSubmodule
    (x : augIdealDerivSubalgebra K n 1 le_rfl) {w : V} (hw : w ∈ augActionSubmodule K n V) :
    ⁅wittInr x.1, w⁆ ∈ augActionSubmodule K n V := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨r, v, rfl⟩
    rw [← IsAssociativeWittSemiDirectModule.wittInl_lie, wittInr_lie_wittInl_lie,
      IsAssociativeWittSemiDirectModule.wittInl_lie,
      IsAssociativeWittSemiDirectModule.wittInl_lie]
    exact (augActionSubmodule K n V).add_mem
      (mem_augIdealAtOne_smul_mem_augActionSubmodule (augDeriv_apply_mem_augIdealAtOne x _) v)
      (single_sub_one_smul_mem_augActionSubmodule r _)
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ =>
    rw [lie_add]
    exact (augActionSubmodule K n V).add_mem hu₁ hu₂
  | smul c u _ hu =>
    rw [lie_smul]
    exact (augActionSubmodule K n V).smul_mem c hu

/-- `LieRingModule` structure on `AugQuotient K n V` over `augIdealDerivSubalgebra K n 1 le_rfl`. -/
@[instance_reducible] noncomputable def instLieRingModuleAugQuotient :
    LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) (AugQuotient K n V) where
  bracket x q := Submodule.liftQ (augActionSubmodule K n V)
    ((augActionSubmodule K n V).mkQ.comp
      (LieModule.toEnd K (wittSemiDirect K n) V (wittInr x.1)))
    (fun v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact augDeriv_lie_mem_augActionSubmodule x hv) q
  add_lie x y q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change (Submodule.Quotient.mk ⁅wittInr (x.1 + y.1), v⁆ : AugQuotient K n V) =
        Submodule.Quotient.mk ⁅wittInr x.1, v⁆ + Submodule.Quotient.mk ⁅wittInr y.1, v⁆
      rw [wittInr_add, add_lie, Submodule.Quotient.mk_add]
  lie_add x q₁ q₂ := map_add (Submodule.liftQ (augActionSubmodule K n V) _ _) q₁ q₂
  leibniz_lie x y q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change (Submodule.Quotient.mk ⁅wittInr x.1, ⁅wittInr y.1, v⁆⁆ : AugQuotient K n V) =
        Submodule.Quotient.mk ⁅wittInr ⁅x.1, y.1⁆, v⁆ +
          Submodule.Quotient.mk ⁅wittInr y.1, ⁅wittInr x.1, v⁆⁆
      rw [← lie_wittInr, leibniz_lie, Submodule.Quotient.mk_add]

/-- `LieModule` structure on `AugQuotient K n V` over `augIdealDerivSubalgebra K n 1 le_rfl`. -/
theorem instLieModuleAugQuotient :
    let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
    LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) (AugQuotient K n V) :=
  let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
  { smul_lie := fun c x q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change (Submodule.Quotient.mk ⁅wittInr (c • x).1, v⁆ : AugQuotient K n V) =
          c • Submodule.Quotient.mk ⁅wittInr x.1, v⁆
        rw [Submodule.coe_smul, wittInr_smul, smul_lie, Submodule.Quotient.mk_smul]
    lie_smul := fun c x q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change (Submodule.Quotient.mk ⁅wittInr x.1, c • v⁆ : AugQuotient K n V) =
          c • Submodule.Quotient.mk ⁅wittInr x.1, v⁆
        rw [lie_smul, Submodule.Quotient.mk_smul] }

@[simp] theorem lie_mk_augQuotient (x : augIdealDerivSubalgebra K n 1 le_rfl) (v : V) :
    (let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
     ⁅x, (Submodule.Quotient.mk v : AugQuotient K n V)⁆) =
      Submodule.Quotient.mk ⁅wittInr x.1, v⁆ := by rfl

end AugmentationQuotient

section WeightSpaceQuotientAndIrreducibility

variable {K : Type*} {n : ℕ} {V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
  [IsAssociativeWittSemiDirectModule K n V]

private noncomputable def shiftBackFromWeightSpace (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K))))) :
    V →ₗ[K] LieModule.weightSpace V (wittCartanWeight K n α) :=
  (DirectSum.toModule K (Fin n → ℤ)
      (LieModule.weightSpace V (wittCartanWeight K n α))
      (fun m ↦ (wittWeightSpaceEquiv (V := V) α m).symm.toLinearMap)) ∘ₗ
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap
        (fun m : Fin n → ℤ ↦
          (LieModule.weightSpace V
            (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule))
      hdir).symm.toLinearMap

omit [CharZero K] in
private theorem shiftBackFromWeightSpace_apply_zero (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))))
    (u : LieModule.weightSpace V (wittCartanWeight K n α)) :
    shiftBackFromWeightSpace α hdir (u : V) = u := by
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule
  have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
  have hu₀_mem : (u : V) ∈ W 0 := by
    change (u : V) ∈
      LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ ((0 : Fin n → ℤ) i : K)))
    rw [h0]; exact u.2
  let u₀ : W 0 := ⟨(u : V), hu₀_mem⟩
  have hcoe : DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) (0 : Fin n → ℤ) u₀) =
      (u₀ : V) := DirectSum.coeLinearMap_of W (0 : Fin n → ℤ) u₀
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir).symm (u : V) =
      DirectSum.of (fun i ↦ W i) (0 : Fin n → ℤ) u₀ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir).symm_apply_eq.mpr hcoe.symm
  change DirectSum.toModule K (Fin n → ℤ) _
    (fun m ↦ (wittWeightSpaceEquiv (V := V) α m).symm.toLinearMap)
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir).symm (u : V)) = u
  rw [hsymm, ← DirectSum.lof_eq_of (R := K)]; erw [DirectSum.toModule_lof]
  apply Subtype.ext; erw [wittWeightSpaceEquiv_symm_apply]; rw [neg_zero, wittMonomial_zero_lie]

omit [CharZero K] in
private theorem shiftBackFromWeightSpace_lie_wittMonomial (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))))
    (r : Fin n → ℤ) (v : V) :
    shiftBackFromWeightSpace α hdir ⁅wittMonomial (K := K) r, v⁆ =
      shiftBackFromWeightSpace α hdir v := by
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hv : v = DirectSum.coeLinearMap W (e.symm v) := (e.apply_symm_apply v).symm
  generalize e.symm v = d at hv
  rw [hv]; clear hv
  induction d using DirectSum.induction_on with
  | zero => simp
  | of m w =>
    rw [DirectSum.coeLinearMap_of]
    have hshift : (α + fun i ↦ (m i : K)) + (fun i ↦ (r i : K)) =
        α + fun i ↦ ((m + r) i : K) := by ext i; simp [add_assoc]
    have hw_mem : ⁅wittMonomial (K := K) r, (w : V)⁆ ∈ W (m + r) := by
      change ⁅wittMonomial (K := K) r, (w : V)⁆ ∈
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ ((m + r) i : K)))
      rw [← hshift]; exact lie_wittMonomial_mem_weightSpace w.2 r
    let w' : W (m + r) := ⟨⁅wittMonomial (K := K) r, (w : V)⁆, hw_mem⟩
    have hcoe1 : DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) (m + r) w') = (w' : V) :=
      DirectSum.coeLinearMap_of W (m + r) w'
    have hcoe2 : DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) m w) = (w : V) :=
      DirectSum.coeLinearMap_of W m w
    have hsymm1 : e.symm ⁅wittMonomial (K := K) r, (w : V)⁆ =
        DirectSum.of (fun i ↦ W i) (m + r) w' := e.symm_apply_eq.mpr hcoe1.symm
    have hsymm2 : e.symm (w : V) = DirectSum.of (fun i ↦ W i) m w :=
      e.symm_apply_eq.mpr hcoe2.symm
    change DirectSum.toModule K (Fin n → ℤ) _
      (fun k ↦ (wittWeightSpaceEquiv (V := V) α k).symm.toLinearMap)
      (e.symm ⁅wittMonomial (K := K) r, (w : V)⁆) =
      DirectSum.toModule K (Fin n → ℤ) _
        (fun k ↦ (wittWeightSpaceEquiv (V := V) α k).symm.toLinearMap) (e.symm (w : V))
    rw [hsymm1, hsymm2, ← DirectSum.lof_eq_of (R := K), ← DirectSum.lof_eq_of (R := K)]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    apply Subtype.ext
    erw [wittWeightSpaceEquiv_symm_apply, wittWeightSpaceEquiv_symm_apply]
    rw [wittMonomial_lie_wittMonomial_lie, neg_add_rev, add_comm (-r) (-m), add_assoc,
      neg_add_cancel, add_zero]
  | add d₁ d₂ hd₁ hd₂ =>
    rw [_root_.map_add, lie_add, _root_.map_add, _root_.map_add, hd₁, hd₂]

/-- For an associative-compatible module $V$ decomposing as $\bigoplus_{m \in \mathbb{Z}^n}
V_{\lambda_{\alpha+m}}$, the quotient map restricts to a $K$-linear isomorphism
$V_{\lambda_\alpha} \simeq_K V / \mathfrak{m}V$. -/
noncomputable def augQuotEquivWeightSpace (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K))))) :
    LieModule.weightSpace V (wittCartanWeight K n α) ≃ₗ[K] AugQuotient K n V := by
  let Φ := shiftBackFromWeightSpace α hdir
  have hker : augActionSubmodule K n V ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, v, rfl⟩
    change Φ ((AddMonoidAlgebra.single r (1 : K) - 1) • v) = 0
    rw [sub_smul, one_smul, ← lie_wittMonomial_eq_smul, _root_.map_sub,
      shiftBackFromWeightSpace_lie_wittMonomial, sub_self]
  let invMap : AugQuotient K n V →ₗ[K] LieModule.weightSpace V (wittCartanWeight K n α) :=
    Submodule.liftQ (augActionSubmodule K n V) Φ hker
  refine LinearEquiv.ofLinearMap
    ((augActionSubmodule K n V).mkQ.comp (LieModule.weightSpace V (wittCartanWeight K n α)).subtype)
    invMap
    (LinearMap.ext fun q ↦ ?_)
    (LinearMap.ext fun u ↦ shiftBackFromWeightSpace_apply_zero α hdir u)
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    let W : (Fin n → ℤ) → Submodule K V := fun m ↦
      (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
    have hv : v = DirectSum.coeLinearMap W (e.symm v) := (e.apply_symm_apply v).symm
    generalize e.symm v = d at hv
    rw [hv]; clear hv
    induction d using DirectSum.induction_on with
    | zero => simp
    | of m w =>
      rw [DirectSum.coeLinearMap_of]
      have hcoe : DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) m w) = (w : V) :=
        DirectSum.coeLinearMap_of W m w
      have hsymm : e.symm (w : V) = DirectSum.of (fun i ↦ W i) m w :=
        e.symm_apply_eq.mpr hcoe.symm
      set u : LieModule.weightSpace V (wittCartanWeight K n α) :=
        (wittWeightSpaceEquiv (V := V) α m).symm w
      have hinv : invMap (Submodule.Quotient.mk (w : V)) = u := by
        change DirectSum.toModule K (Fin n → ℤ) _
          (fun k ↦ (wittWeightSpaceEquiv (V := V) α k).symm.toLinearMap) (e.symm (w : V)) = u
        rw [hsymm, ← DirectSum.lof_eq_of (R := K)]
        erw [DirectSum.toModule_lof]; rfl
      change Submodule.Quotient.mk ((invMap (Submodule.Quotient.mk (w : V)) :
          LieModule.weightSpace V (wittCartanWeight K n α)) : V) =
        Submodule.Quotient.mk (w : V)
      rw [hinv]; symm; rw [Submodule.Quotient.eq]
      have hw_eq : (w : V) = ⁅wittMonomial (K := K) m, (u : V)⁆ := by
        rw [wittWeightSpaceEquiv_symm_apply, wittMonomial_lie_wittMonomial_lie, add_neg_cancel,
          wittMonomial_zero_lie]
      have hsub_u : (AddMonoidAlgebra.single m (1 : K) - 1) • (u : V) =
          AddMonoidAlgebra.single m (1 : K) • (u : V) - (u : V) := by rw [sub_smul, one_smul]
      rw [hw_eq, lie_wittMonomial_eq_smul, ← hsub_u]
      exact single_sub_one_smul_mem_augActionSubmodule m (u : V)
    | add d₁ d₂ hd₁ hd₂ =>
      simp only [_root_.map_add, Submodule.Quotient.mk_add]; rw [hd₁, hd₂]

omit [CharZero K] in
@[simp] theorem augQuotEquivWeightSpace_apply (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))))
    (u : LieModule.weightSpace V (wittCartanWeight K n α)) :
    augQuotEquivWeightSpace α hdir u = Submodule.Quotient.mk (u : V) := by
  rfl

omit [CharZero K] [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V] in
private theorem wittSemiDirectBasisDeriv_lie_mem_weightSpace
    {α : Fin n → K} {v : V}
    (hv : v ∈ LieModule.weightSpace V (wittCartanWeight K n α))
    (i : Fin n) (r : Fin n → ℤ) :
    ⁅wittSemiDirectBasisDeriv (K := K) i r, v⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
  have had : ∀ x : wittSemiDirectCartan K n,
      ⁅(x : wittSemiDirect K n), wittSemiDirectBasisDeriv (K := K) i r⁆ =
        (wittCartanWeight K n (fun j ↦ (r j : K)) x - wittCartanWeight K n 0 x) •
          wittSemiDirectBasisDeriv (K := K) i r := fun x ↦ by
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.2
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.2⟩ := Subtype.ext hcu.symm
    have hz : ⁅wittMonomial (K := K) (0 : Fin n → ℤ),
        wittSemiDirectBasisDeriv (K := K) i r⁆ = 0 := by
      rw [← lie_skew, lie_wittSemiDirectBasisDeriv_wittMonomial, Pi.zero_apply, Int.cast_zero,
        zero_smul, neg_zero]
    have hdef : wittSemiDirectBasisDeriv (K := K) i r =
        wittSemiDirectDeriv (Pi.single i 1) r := by
      rw [wittSemiDirectBasisDeriv_def, wittSemiDirectDeriv_def, wittBasisDeriv_def]
    rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
      add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add, hdef,
      lie_wittSemiDirectDeriv, zero_add]
    have hdot0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin n → ℤ) j : K)) = 0 := by simp
    rw [hdot0, zero_smul, sub_zero, wittSemiDirectDeriv_smul_left]
  have hshift :
      (⇑(wittCartanWeight K n (fun j ↦ (r j : K)) - wittCartanWeight K n 0) +
        ⇑(wittCartanWeight K n α)) =
      ⇑(wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
    ext x
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.2
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.2⟩ := Subtype.ext hcu.symm
    simp only [hx, Pi.add_apply, LinearMap.sub_apply, wittCartanWeight_apply_mk, dotProduct_zero,
      add_zero, dotProduct_add]
    ring
  rw [← hshift]; exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace had hv

omit [CharZero K] in
/-- If $V$ is an irreducible associative-compatible $(A \rtimes \mathcal{W}_n)$-module decomposing
into $\mathbb{Z}^n$-shifted weight spaces, then $V / \mathfrak{m}V$ is an irreducible
$\mathfrak{m}\mathcal{W}_n$-module. -/
theorem isIrreducible_augQuotient [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K))))) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := n) (V := V)
    LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) (AugQuotient K n V) := by
  let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
  have _ := instLieModuleAugQuotient (K := K) (n := n) (V := V)
  refine
    { exists_pair_ne := by
        have hntV : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K n) V
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
        let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun m : Fin n → ℤ ↦
          (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule)
          hdir
        have hd_ne : e.symm v₀ ≠ 0 := fun h ↦ hv₀ (by
          have h' := congrArg e h; rwa [e.apply_symm_apply] at h')
        obtain ⟨m₀, hm₀⟩ : ∃ m₀, e.symm v₀ m₀ ≠ 0 := by by_contra! h; exact hd_ne (DFinsupp.ext h)
        let u₀ := (wittWeightSpaceEquiv (V := V) α m₀).symm (e.symm v₀ m₀)
        have hu₀_ne : u₀ ≠ 0 := fun h ↦ hm₀ (by
          simpa [u₀] using congrArg (wittWeightSpaceEquiv (V := V) α m₀) h)
        let q₀ : AugQuotient K n V := augQuotEquivWeightSpace α hdir u₀
        have hq₀ : q₀ ≠ 0 := fun h ↦ hu₀_ne ((augQuotEquivWeightSpace α hdir).injective
          (h.trans (map_zero _).symm))
        refine ⟨⊥, ⊤, fun h ↦ hq₀ ?_⟩
        have hmem : q₀ ∈ (⊥ : LieSubmodule K (augIdealDerivSubalgebra K n 1 le_rfl)
            (AugQuotient K n V)) := h ▸ Submodule.mem_top
        rwa [LieSubmodule.mem_bot] at hmem
      eq_bot_or_eq_top := fun Nbar ↦ ?_ }
  by_cases hNbar : Nbar = ⊥
  · exact Or.inl hNbar
  · right
    let W₀ := LieModule.weightSpace V (wittCartanWeight K n α)
    let N₀ : Submodule K W₀ :=
      { carrier := {u₀ : W₀ | (Submodule.Quotient.mk (u₀ : V) : AugQuotient K n V) ∈ Nbar}
        add_mem' := fun {a b} ha hb ↦ by
          change (Submodule.Quotient.mk ((a : V) + b) : AugQuotient K n V) ∈ Nbar
          rw [Submodule.Quotient.mk_add]; exact Nbar.add_mem ha hb
        zero_mem' := by
          change (Submodule.Quotient.mk (0 : V) : AugQuotient K n V) ∈ Nbar
          rw [Submodule.Quotient.mk_zero]; exact Nbar.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change (Submodule.Quotient.mk (c • (a : V)) : AugQuotient K n V) ∈ Nbar
          rw [Submodule.Quotient.mk_smul]; exact Nbar.smul_mem c ha }
    obtain ⟨q₀, hq₀N, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show (Nbar : Submodule K (AugQuotient K n V)) ≠ ⊥ from
        fun h ↦ hNbar (LieSubmodule.toSubmodule_injective h))
    let u₀ : W₀ := (augQuotEquivWeightSpace α hdir).symm q₀
    have hu₀_mk : (Submodule.Quotient.mk (u₀ : V) : AugQuotient K n V) = q₀ :=
      (augQuotEquivWeightSpace α hdir).apply_symm_apply q₀
    have hu₀N₀ : u₀ ∈ N₀ := by change _ ∈ Nbar; rw [hu₀_mk]; exact hq₀N
    have hu₀_ne : (u₀ : V) ≠ 0 := fun h ↦ hq₀_ne (by rw [← hu₀_mk, h, Submodule.Quotient.mk_zero])
    let S : Submodule K V :=
      Submodule.span K {w | ∃ (m : Fin n → ℤ) (u : W₀),
        u ∈ N₀ ∧ ⁅wittMonomial (K := K) m, (u : V)⁆ = w}
    have hgen_mem : ∀ (m : Fin n → ℤ) (u : W₀), u ∈ N₀ →
        ⁅wittMonomial (K := K) m, (u : V)⁆ ∈ S := fun m u hu ↦
      Submodule.subset_span ⟨m, u, hu, rfl⟩
    have hlie_gen : ∀ (x : wittSemiDirect K n) (m : Fin n → ℤ) (u : W₀), u ∈ N₀ →
        ⁅x, ⁅wittMonomial (K := K) m, (u : V)⁆⁆ ∈ S := by
      let _ : LieRing (AddMonoidAlgebra K (Fin n → ℤ)) := LieRing.ofAssociativeRing
      intro x m u hu
      have hx_split : x = wittInl x.left + wittInr x.right := by ext <;> simp
      rw [hx_split, add_lie]
      set fL := x.left
      set D := x.right
      refine S.add_mem ?_ ?_
      · induction fL using AddMonoidAlgebra.induction_linear with
        | zero => rw [wittInl_zero, zero_lie]; exact S.zero_mem
        | add a b ha hb => rw [wittInl_add, add_lie]; exact S.add_mem ha hb
        | single r c =>
          have hsc : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsc, wittInl_smul, smul_lie]
          refine S.smul_mem c ?_
          rw [← wittMonomial_def, wittMonomial_lie_wittMonomial_lie]
          exact hgen_mem (r + m) u hu
      · rw [eq_sum_smul_wittBasisDeriv_zero D]
        have hsum : ∀ F : Finset (Fin n),
            ⁅wittInr (∑ i ∈ F,
                (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  D (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0),
              ⁅wittMonomial (K := K) m, (u : V)⁆⁆ ∈ S := fun F ↦ by
          induction F using Finset.cons_induction with
          | empty =>
            rw [Finset.sum_empty, wittInr_zero (K := K) (n := n), zero_lie]; exact S.zero_mem
          | cons i F _ ih =>
            rw [Finset.sum_cons, wittInr_add, add_lie]
            refine S.add_mem ?_ ih
            set f : AddMonoidAlgebra K (Fin n → ℤ) :=
              AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                D (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
            induction f using AddMonoidAlgebra.induction_linear with
            | zero =>
              rw [zero_smul, wittInr_zero (K := K) (n := n), zero_lie]; exact S.zero_mem
            | add a b ha hb => rw [add_smul, wittInr_add, add_lie]; exact S.add_mem ha hb
            | single r c =>
              rw [single_smul_wittBasisDeriv, add_zero, wittInr_smul (K := K) (n := n),
                smul_lie]
              refine S.smul_mem c ?_
              rw [← wittSemiDirectBasisDeriv_def, leibniz_lie,
                lie_wittSemiDirectBasisDeriv_wittMonomial, smul_lie]
              refine S.add_mem (S.smul_mem _ (hgen_mem (r + m) u hu)) ?_
              let v₁ : V := ⁅wittSemiDirectBasisDeriv (K := K) i r, (u : V)⁆
              have hv₁ : v₁ ∈
                  LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) :=
                wittSemiDirectBasisDeriv_lie_mem_weightSpace u.2 i r
              let u₁ : W₀ := (wittWeightSpaceEquiv (V := V) α r).symm ⟨v₁, hv₁⟩
              have hv₁_eq : v₁ = ⁅wittMonomial (K := K) r, (u₁ : V)⁆ := by
                rw [wittWeightSpaceEquiv_symm_apply, wittMonomial_lie_wittMonomial_lie,
                  add_neg_cancel, wittMonomial_zero_lie]
              have hu₁_mk : (Submodule.Quotient.mk (u₁ : V) : AugQuotient K n V) =
                  Submodule.Quotient.mk v₁ := by
                symm
                have hsub1 : (AddMonoidAlgebra.single r (1 : K) - 1) • (u₁ : V) =
                    AddMonoidAlgebra.single r (1 : K) • (u₁ : V) - (u₁ : V) := by
                  rw [sub_smul, one_smul]
                rw [Submodule.Quotient.eq, hv₁_eq, lie_wittMonomial_eq_smul, ← hsub1]
                exact single_sub_one_smul_mem_augActionSubmodule r (u₁ : V)
              have hsub_mem : wittBasisDeriv (K := K) i r - wittBasisDeriv i 0 ∈
                  augIdealDerivSubalgebra K n 1 le_rfl := by
                rw [show wittBasisDeriv (K := K) i r - wittBasisDeriv i 0 =
                    (AddMonoidAlgebra.single r (1 : K) - 1) • wittBasisDeriv i 0 by
                  rw [sub_smul, single_smul_wittBasisDeriv, add_zero, one_smul, one_smul]]
                refine smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl ?_ i
                rw [pow_one]
                exact AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne (K := K) r
              have hv₁_split : v₁ =
                  ⁅wittInr (wittBasisDeriv (K := K) i r - wittBasisDeriv i 0), (u : V)⁆ +
                    α i • (u : V) := by
                have h0 := (LieModule.mem_weightSpace (wittCartanWeight K n α) (u : V)).mp u.2
                  ⟨wittSemiDirectBasisDeriv i 0,
                    wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩
                rw [LieSubalgebra.coe_bracket_of_module,
                  wittCartanWeight_apply_wittSemiDirectBasisDeriv_zero] at h0
                have hd_eq : wittSemiDirectBasisDeriv (K := K) i r =
                    wittInr (wittBasisDeriv i r - wittBasisDeriv i 0) +
                      wittSemiDirectBasisDeriv i 0 := by
                  rw [wittSemiDirectBasisDeriv_def, wittSemiDirectBasisDeriv_def,
                    ← wittInr_add, sub_add_cancel]
                change ⁅wittSemiDirectBasisDeriv (K := K) i r, (u : V)⁆ = _
                rw [hd_eq, add_lie, h0]
              have hu₁N₀ : u₁ ∈ N₀ := by
                change (Submodule.Quotient.mk (u₁ : V) : AugQuotient K n V) ∈ Nbar
                rw [hu₁_mk, hv₁_split, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
                exact Nbar.add_mem
                  (Nbar.lie_mem (x := ⟨wittBasisDeriv i r - wittBasisDeriv i 0, hsub_mem⟩) hu)
                  (Nbar.smul_mem (α i) hu)
              change ⁅wittMonomial (K := K) m, v₁⁆ ∈ S
              rw [hv₁_eq, wittMonomial_lie_wittMonomial_lie]; exact hgen_mem (m + r) u₁ hu₁N₀
        exact hsum Finset.univ
    let N : LieSubmodule K (wittSemiDirect K n) V :=
      { toSubmodule := S
        lie_mem := fun {x v} hv ↦ by
          induction hv using Submodule.span_induction with
          | mem _ h => rcases h with ⟨m, u, hu, rfl⟩; exact hlie_gen x m u hu
          | zero => simp
          | add a b _ _ ha hb => rw [lie_add]; exact S.add_mem ha hb
          | smul c a _ ha => rw [lie_smul]; exact S.smul_mem c ha }
    have hu₀_N : (u₀ : V) ∈ N := by
      have h0 : (u₀ : V) = ⁅wittMonomial (K := K) 0, (u₀ : V)⁆ :=
        (wittMonomial_zero_lie (K := K) (n := n) (u₀ : V)).symm
      rw [h0]; exact hgen_mem 0 u₀ hu₀N₀
    have hN_top : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun hbot ↦
      hu₀_ne (by rw [hbot] at hu₀_N; exact hu₀_N)
    rw [eq_top_iff]; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      intro hq; clear hq
      have hvS : v ∈ S := show v ∈ N from hN_top ▸ Submodule.mem_top
      induction hvS using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨m, u, hu, rfl⟩
        have hmk_eq : (Submodule.Quotient.mk ⁅wittMonomial (K := K) m, (u : V)⁆ :
            AugQuotient K n V) = Submodule.Quotient.mk (u : V) := by
          rw [Submodule.Quotient.eq, lie_wittMonomial_eq_smul,
            show AddMonoidAlgebra.single m (1 : K) • (u : V) - (u : V) =
              (AddMonoidAlgebra.single m (1 : K) - 1) • (u : V) by rw [sub_smul, one_smul]]
          exact single_sub_one_smul_mem_augActionSubmodule m (u : V)
        rw [hmk_eq]; exact hu
      | zero => rw [Submodule.Quotient.mk_zero]; exact Nbar.zero_mem
      | add a b _ _ ha hb => rw [Submodule.Quotient.mk_add]; exact Nbar.add_mem ha hb
      | smul c a _ ha => rw [Submodule.Quotient.mk_smul]; exact Nbar.smul_mem c ha
end WeightSpaceQuotientAndIrreducibility

section MultivariateFiniteJet
private def coordAddHom (n : ℕ) (j : Fin n) : (Fin 1 → ℤ) →+ (Fin n → ℤ) where
  toFun m := Pi.single j (m 0)
  map_zero' := by ext k; simp
  map_add' a b := by ext k; by_cases hk : k = j <;> simp [hk]

private noncomputable def coordEmbedAlgHom (K : Type*) (n : ℕ) [CommRing K] (j : Fin n) :
    AddMonoidAlgebra K (Fin 1 → ℤ) →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (coordAddHom n j)

private theorem coordEmbedAlgHom_single {K : Type*} {n : ℕ} [CommRing K] (j : Fin n)
    (m : Fin 1 → ℤ) (c : K) :
    coordEmbedAlgHom K n j (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (Pi.single j (m 0)) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem evalOneAlgHom_coordEmbedAlgHom {K : Type*} {n : ℕ} [CommRing K] (j : Fin n)
    (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    AddMonoidAlgebra.evalOneAlgHom K n (coordEmbedAlgHom K n j f) =
      AddMonoidAlgebra.evalOneAlgHom K 1 f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [_root_.map_add, ha, hb]
  | single m c => simp [coordEmbedAlgHom_single]

private theorem coordEmbedAlgHom_mem_augIdealAtOne {K : Type*} {n : ℕ} [CommRing K] (j : Fin n)
    {f : AddMonoidAlgebra K (Fin 1 → ℤ)} (hf : f ∈ AddMonoidAlgebra.augIdealAtOne K 1) :
    coordEmbedAlgHom K n j f ∈ AddMonoidAlgebra.augIdealAtOne K n := by
  rw [AddMonoidAlgebra.mem_augIdealAtOne_iff, evalOneAlgHom_coordEmbedAlgHom]
  exact AddMonoidAlgebra.mem_augIdealAtOne_iff.mp hf

private theorem wittBasisDeriv_zero_coordEmbedAlgHom {K : Type*} {n : ℕ} [CommRing K] (j : Fin n)
    (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    wittBasisDeriv (K := K) j 0 (coordEmbedAlgHom K n j f) =
      coordEmbedAlgHom K n j (wittBasisDeriv 0 0 f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [_root_.map_add, ha, hb]
  | single m c => simp [coordEmbedAlgHom_single, wittBasisDeriv_apply_single]

private noncomputable def coordAugDerivLieHom (K : Type*) (n : ℕ) [CommRing K] (j : Fin n) :
    augIdealDerivSubalgebra K 1 1 le_rfl →ₗ⁅K⁆ augIdealDerivSubalgebra K n 1 le_rfl where
  toFun x :=
    ⟨coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          x.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0,
      smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
        (by
          rw [pow_one]
          exact coordEmbedAlgHom_mem_augIdealAtOne j
            (by simpa only [pow_one] using (mem_augIdealDerivSubalgebra_iff.mp x.2) 0)) j⟩
  map_add' x y := Subtype.ext <| by
    change coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          (x.1 + y.1) (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0 =
      coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          x.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0 +
      coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          y.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0
    simp only [add_apply, mul_add, _root_.map_add, add_smul]
  map_smul' c x := Subtype.ext <| by
    change coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          (c • x.1) (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0 =
      c • (coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          x.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
        wittBasisDeriv j 0)
    simp only [smul_apply, mul_smul_comm, _root_.map_smul, smul_assoc]
  map_lie' {x y} := Subtype.ext <| by
    set fx : AddMonoidAlgebra K (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
        x.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)
    set fy : AddMonoidAlgebra K (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
        y.1 (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)
    have hx_eq : x.1 = fx • wittBasisDeriv 0 0 := by
      have h := eq_sum_smul_wittBasisDeriv_zero x.1; simpa [fx] using h
    have hy_eq : y.1 = fy • wittBasisDeriv 0 0 := by
      have h := eq_sum_smul_wittBasisDeriv_zero y.1; simpa [fy] using h
    have hbr1 : ⁅x.1, y.1⁆ =
        (fx * wittBasisDeriv 0 0 fy - fy * wittBasisDeriv 0 0 fx) • wittBasisDeriv 0 0 := by
      rw [hx_eq, hy_eq]; refine Derivation.ext fun g ↦ ?_
      simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, leibniz]; ring
    have hcoeff1 :
        AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          ⁅x.1, y.1⁆ (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1) =
        fx * wittBasisDeriv 0 0 fy - fy * wittBasisDeriv 0 0 fx := by
      rw [hbr1, smul_apply, wittBasisDeriv_apply_single, zero_add, Pi.single_eq_same,
        Int.cast_one, one_smul, smul_eq_mul, mul_left_comm, AddMonoidAlgebra.single_mul_single,
        neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, mul_one]
    have hfy_comm : coordEmbedAlgHom K n j (wittBasisDeriv 0 0 fy) =
        wittBasisDeriv (K := K) j 0 (coordEmbedAlgHom K n j fy) :=
      (wittBasisDeriv_zero_coordEmbedAlgHom (K := K) j fy).symm
    have hfx_comm : coordEmbedAlgHom K n j (wittBasisDeriv 0 0 fx) =
        wittBasisDeriv (K := K) j 0 (coordEmbedAlgHom K n j fx) :=
      (wittBasisDeriv_zero_coordEmbedAlgHom (K := K) j fx).symm
    change (coordEmbedAlgHom K n j
        (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
          ⁅x.1, y.1⁆ (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1))) •
        wittBasisDeriv j 0 =
      ⁅coordEmbedAlgHom K n j fx • wittBasisDeriv j 0,
        coordEmbedAlgHom K n j fy • wittBasisDeriv j 0⁆
    rw [hcoeff1]
    clear_value fx fy
    rw [map_sub, map_mul (coordEmbedAlgHom K n j), map_mul (coordEmbedAlgHom K n j),
      hfy_comm, hfx_comm]
    refine Derivation.ext fun g ↦ ?_
    simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, leibniz]; ring

private theorem lie_coord_offDiag {K : Type*} {n : ℕ} [CommRing K] {i j : Fin n} (hij : i ≠ j)
    (b : ℕ) :
    ⁅((AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ b *
          AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) 1) •
        wittBasisDeriv (K := K) j 0,
      (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) •
        wittBasisDeriv (K := K) i 0⁆ =
      (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ b •
        wittBasisDeriv (K := K) i 0 := by
  set tj : LAlg K n := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
  set tjinv : LAlg K n := AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) 1
  have hDi_tj : wittBasisDeriv (K := K) i 0 tj = 0 := by simp [tj, Pi.single_eq_of_ne hij]
  have hDi_inv : wittBasisDeriv (K := K) i 0 tjinv = 0 := by simp [tjinv, Pi.single_eq_of_ne hij]
  have hDi_f : wittBasisDeriv (K := K) i 0 ((tj - 1) ^ b * tjinv) = 0 := by
    rw [leibniz, smul_eq_mul, smul_eq_mul, hDi_inv, mul_zero, zero_add]
    have hpow0 : ∀ m : ℕ, wittBasisDeriv (K := K) i 0 ((tj - 1) ^ m) = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, leibniz, smul_eq_mul, smul_eq_mul]; simp [ih, hDi_tj]
    rw [hpow0, mul_zero]
  have hDj_tj : wittBasisDeriv (K := K) j 0 (tj - 1) = tj := by simp [tj, map_sub]
  have htt : tjinv * tj = 1 := by
    simp [tj, tjinv, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
  refine Derivation.ext fun g ↦ ?_
  have hcomm : wittBasisDeriv (K := K) j 0 (wittBasisDeriv i 0 g) =
      wittBasisDeriv i 0 (wittBasisDeriv j 0 g) := by
    have hbr := DFunLike.congr_fun (lie_wittBasisDeriv (K := K) j i 0 0) g
    simpa only [Derivation.commutator_apply, Pi.zero_apply, Int.cast_zero,
      zero_smul, sub_self, zero_apply, sub_eq_zero] using hbr
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, leibniz, hDi_f, hDj_tj,
    mul_zero, add_zero, hcomm]
  calc (tj - 1) ^ b * tjinv * ((tj - 1) * wittBasisDeriv i 0 (wittBasisDeriv j 0 g) +
          wittBasisDeriv i 0 g * tj) -
        (tj - 1) * ((tj - 1) ^ b * tjinv * wittBasisDeriv i 0 (wittBasisDeriv j 0 g))
      = (tj - 1) ^ b * (tjinv * tj) * wittBasisDeriv i 0 g := by ring
    _ = (tj - 1) ^ b * wittBasisDeriv i 0 g := by rw [htt, mul_one]

private theorem lie_smul_wittBasisDeriv_zero {K : Type*} {n : ℕ} [CommRing K]
    (f h : LAlg K n) (a c : Fin n) :
    ⁅f • wittBasisDeriv (K := K) a 0, h • wittBasisDeriv (K := K) c 0⁆ =
      (f * wittBasisDeriv (K := K) a 0 h) • wittBasisDeriv (K := K) c 0 -
      (h * wittBasisDeriv (K := K) c 0 f) • wittBasisDeriv (K := K) a 0 := by
  refine Derivation.ext fun g ↦ ?_
  have hcomm : wittBasisDeriv (K := K) a 0 (wittBasisDeriv c 0 g) =
      wittBasisDeriv c 0 (wittBasisDeriv a 0 g) := by
    have hbr := DFunLike.congr_fun (lie_wittBasisDeriv (K := K) a c 0 0) g
    simpa only [Derivation.commutator_apply, Pi.zero_apply, Int.cast_zero,
      zero_smul, sub_self, zero_apply, sub_eq_zero] using hbr
  simp only [Derivation.commutator_apply, sub_apply, smul_apply, smul_eq_mul, leibniz, hcomm]
  ring

private theorem wittBasisDeriv_pow_sub_one {K : Type*} {n : ℕ} [CommRing K]
    (a j : Fin n) (m : ℕ) :
    wittBasisDeriv (K := K) a 0
        ((AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ m) =
      if a = j then
        (m : K) • ((AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (m - 1) *
          AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1)
      else 0 := by
  set tj : LAlg K n := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
  have hbase : wittBasisDeriv (K := K) a 0 (tj - 1) = if a = j then tj else 0 := by
    rw [map_sub, map_one_eq_zero, sub_zero, wittBasisDeriv_apply_single, zero_add]
    by_cases haj : a = j
    · subst haj; simp [tj]
    · simp [tj, haj]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, leibniz, smul_eq_mul, smul_eq_mul, ih, hbase]
    by_cases haj : a = j
    · subst haj
      cases m with
      | zero => simp
      | succ m =>
        simp only [↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul,
          one_smul, mul_add, mul_smul_comm, ← mul_assoc (tj - 1), ← pow_succ']
        abel
    · simp [haj]

private theorem mem_pow_augIdealAtOne_span_generators {K : Type*} {n : ℕ} [CommRing K]
    {m : ℕ} {f : LAlg K n} (hf : f ∈ AddMonoidAlgebra.augIdealAtOne K n ^ m) :
    f ∈ Submodule.span K {h : LAlg K n |
      ∃ (g : LAlg K n) (idx : Fin m → Fin n),
        g * ∏ a : Fin m,
          (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1) = h} := by
  induction m generalizing f with
  | zero => exact Submodule.subset_span ⟨f, Fin.elim0, by simp⟩
  | succ m ih =>
    rw [pow_succ'] at hf
    have h1_span : ∀ {x : LAlg K n}, x ∈ AddMonoidAlgebra.augIdealAtOne K n →
        x ∈ Submodule.span K {u : LAlg K n |
          ∃ (r : LAlg K n) (i : Fin n),
            r * (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) = u} := by
      intro x hx
      rw [AddMonoidAlgebra.augIdealAtOne_eq_span] at hx
      let S₁ : Submodule K (LAlg K n) := Submodule.span K {u : LAlg K n |
        ∃ (r : LAlg K n) (i : Fin n),
          r * (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) = u}
      let I₁ : Ideal (LAlg K n) :=
        { carrier := S₁, add_mem' := S₁.add_mem', zero_mem' := S₁.zero_mem'
          smul_mem' := fun c {z} hz ↦ by
            change c * z ∈ S₁
            induction hz using Submodule.span_induction with
            | mem _ h => rcases h with ⟨r, i, rfl⟩; exact Submodule.subset_span ⟨c * r, i, by ring⟩
            | zero => simp
            | add _ _ _ _ ha hb => rw [mul_add]; exact S₁.add_mem ha hb
            | smul a _ _ hz' =>
              rw [Algebra.smul_def, ← mul_assoc, mul_comm c, mul_assoc, ← Algebra.smul_def]
              exact S₁.smul_mem a hz' }
      have hideal : Ideal.span (Set.range fun i : Fin n ↦
            AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) ≤ I₁ :=
        Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨1, i, by simpa using hi⟩
      exact hideal hx
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_)
      (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    have hx' := h1_span hx; have hy' := ih hy; clear hx hy
    induction hx' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨r, i₀, rfl⟩
      induction hy' using Submodule.span_induction with
      | mem _ h2 =>
        rcases h2 with ⟨g, idx, rfl⟩
        refine Submodule.subset_span ⟨r * g, Fin.cons i₀ idx, ?_⟩
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c _ _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hz

/-- Over a field `K` of characteristic zero, on any finite-dimensional
$\mathfrak{m}\mathcal{W}_n$-module `M`, there exists $k_0 \in \mathbb{N}$ such that
$\mathfrak{m}^{k_0 + 1} \mathcal{W}_n$ annihilates `M`. -/
theorem exists_forall_mem_augIdealDerivIdeal_lie_eq_zero_general
    {K : Type*} {n : ℕ} {M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) M]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) M]
    [FiniteDimensional K M] :
    ∃ k₀ : ℕ, ∀ x ∈ augIdealDerivIdeal K n (k₀ + 1) (by omega), ∀ v : M, ⁅x, v⁆ = 0 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    refine ⟨0, fun x _ v ↦ ?_⟩
    have hx0 : x = 0 := by apply Subtype.ext; rw [eq_sum_smul_wittBasisDeriv_zero x.1]; simp
    rw [hx0, zero_lie]
  · exact exists_forall_mem_augIdealDerivIdeal_lie_eq_zero
  · let L := augIdealDerivSubalgebra K n 1 le_rfl
    have hcoord : ∀ j : Fin n, ∃ kj : ℕ, ∀ v : M,
        ⁅(⟨((AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (kj + 1) *
              AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) 1) •
            wittBasisDeriv (K := K) j 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
            (by rw [pow_one]
                exact Ideal.mul_mem_right _ _
                  (Ideal.pow_le_self (by omega : kj + 1 ≠ 0)
                    (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) _)))
            j⟩ : L), v⁆ = 0 := by
      intro j
      let _ : LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) M :=
        LieRingModule.compLieHom M (coordAugDerivLieHom K n j)
      let _ : LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) M :=
        LieModule.compLieHom M (coordAugDerivLieHom K n j)
      obtain ⟨kj, hkj⟩ := exists_forall_mem_augIdealDerivIdeal_lie_eq_zero (K := K) (M := M)
      let u₁ : AddMonoidAlgebra K (Fin 1 → ℤ) :=
        AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1 - 1
      have hu₁_mem : u₁ ∈ AddMonoidAlgebra.augIdealAtOne K 1 :=
        AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _
      let d₁ : augIdealDerivSubalgebra K 1 1 le_rfl :=
        ⟨(u₁ ^ (kj + 1) * AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) 1) •
            wittBasisDeriv 0 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
            (by rw [pow_one]
                exact Ideal.mul_mem_right _ _
                  (Ideal.pow_le_self (by omega : kj + 1 ≠ 0) (Ideal.pow_mem_pow hu₁_mem _))) 0⟩
      have hd₁_mem : d₁ ∈ augIdealDerivIdeal K 1 (kj + 1) (by omega) := by
        rw [mem_augIdealDerivIdeal_iff]
        exact smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (by omega : 1 ≤ kj + 1)
          (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu₁_mem _)) 0
      have hmap : coordAugDerivLieHom K n j d₁ =
          ⟨((AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (kj + 1) *
                AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) 1) •
              wittBasisDeriv (K := K) j 0,
            smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
              (by rw [pow_one]
                  exact Ideal.mul_mem_right _ _
                    (Ideal.pow_le_self (by omega : kj + 1 ≠ 0)
                      (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) _)))
              j⟩ := by
        apply Subtype.ext
        change coordEmbedAlgHom K n j
            (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
              ((u₁ ^ (kj + 1) * AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) 1) •
                wittBasisDeriv 0 0) (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) •
            wittBasisDeriv j 0 = _
        congr 1
        rw [smul_apply, wittBasisDeriv_apply_single, zero_add, Pi.single_eq_same, Int.cast_one,
          one_smul, smul_eq_mul, mul_left_comm, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
          mul_one, ← AddMonoidAlgebra.one_def, mul_one, _root_.map_mul, map_pow, map_sub, map_one,
          coordEmbedAlgHom_single, coordEmbedAlgHom_single, Pi.single_eq_same, Pi.neg_apply,
          Pi.single_eq_same, Pi.single_neg]
      refine ⟨kj, fun v ↦ ?_⟩
      rw [← hmap]; exact hkj d₁ hd₁_mem v
    choose k hk using hcoord
    let K₀ : ℕ := Finset.univ.sup k
    have hmem_gen : ∀ (g : LAlg K n) (j i : Fin n) (b : ℕ), 1 ≤ b →
        (g * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ b) •
          wittBasisDeriv (K := K) i 0 ∈ L := fun g j i b hb ↦
      smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
        (by rw [pow_one]
            exact Ideal.mul_mem_left _ g (Ideal.pow_le_self (by omega)
              (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) b))) i
    have hk_all : ∀ (j i : Fin n) (v : M),
        ⁅(⟨(1 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4)) •
            wittBasisDeriv (K := K) i 0,
          hmem_gen 1 j i (K₀ + 4) (by omega)⟩ : L), v⁆ = 0 := by
      intro j i v
      have hkj_le : k j ≤ K₀ := Finset.le_sup (Finset.mem_univ j)
      let tj : AddMonoidAlgebra K (Fin n → ℤ) :=
        AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
      let tjinv : AddMonoidAlgebra K (Fin n → ℤ) :=
        AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) 1
      let yp : ∀ (p : ℕ), 1 ≤ p → L := fun p hp ↦
        ⟨((tj - 1) ^ p) • wittBasisDeriv (K := K) j 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (le_rfl : 1 ≤ 1)
            (by rw [pow_one]
                exact Ideal.pow_le_self (by omega : p ≠ 0) (Ideal.pow_mem_pow
                  (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne (K := K)
                    (Pi.single j 1 : Fin n → ℤ)) p)) j⟩
      let zm : ∀ (m : ℕ), 1 ≤ m → L := fun m hm ↦
        ⟨((tj - 1) ^ m * tjinv) • wittBasisDeriv (K := K) j 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
            (by rw [pow_one]
                exact Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega : m ≠ 0)
                  (Ideal.pow_mem_pow
                    (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne (K := K)
                      (Pi.single j 1 : Fin n → ℤ)) m))) j⟩
      have hzm_eq : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b), a = b → zm a ha = zm b hb :=
        fun _ _ h ↦ by subst h; rfl
      have htt : tj * tjinv = 1 := by
        simp [tj, tjinv, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
      have hbr_yp_zm : ∀ (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m),
          ⁅yp p hp, zm m hm⁆ =
            ((m : K) - (p : K) - 1) • zm (p + m) (by omega) +
            ((m : K) - (p : K)) • zm (p + m - 1) (by omega) := by
        intro p m hp hm; apply Subtype.ext
        change ⁅((tj - 1) ^ p) • wittBasisDeriv (K := K) j 0,
            ((tj - 1) ^ m * tjinv) • wittBasisDeriv j 0⁆ =
          ((m : K) - (p : K) - 1) • (((tj - 1) ^ (p + m) * tjinv) • wittBasisDeriv j 0) +
          ((m : K) - (p : K)) • (((tj - 1) ^ (p + m - 1) * tjinv) • wittBasisDeriv j 0)
        have htjinv : wittBasisDeriv (K := K) j 0 tjinv = -tjinv := by
          simp [tjinv, wittBasisDeriv_apply_single, neg_smul]
        rw [lie_smul_wittBasisDeriv_zero, leibniz, smul_eq_mul, smul_eq_mul,
          wittBasisDeriv_pow_sub_one, wittBasisDeriv_pow_sub_one, htjinv]
        simp only [↓reduceIte, ← smul_assoc, ← sub_smul, ← add_smul]
        refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) j 0) ?_
        have hpm1 : p + m - 1 = p + (m - 1) := by omega
        have hpm2 : p + m - 1 = (p - 1) + m := by omega
        have hterm1 : (tj - 1) ^ p * (tjinv * ((m : K) • ((tj - 1) ^ (m - 1) * tj))) =
            (m : K) • (tj - 1) ^ (p + m - 1) := by
          rw [mul_comm tjinv, smul_mul_assoc, mul_smul_comm, hpm1, pow_add]
          refine congrArg (fun z : LAlg K n ↦ (m : K) • z) ?_
          calc (tj - 1) ^ p * ((tj - 1) ^ (m - 1) * tj * tjinv)
              = (tj - 1) ^ p * ((tj - 1) ^ (m - 1) * (tj * tjinv)) := by ring
            _ = (tj - 1) ^ p * (tj - 1) ^ (m - 1) := by rw [htt, mul_one]
        have hterm2 : (tj - 1) ^ m * tjinv * ((p : K) • ((tj - 1) ^ (p - 1) * tj)) =
            (p : K) • (tj - 1) ^ (p + m - 1) := by
          rw [mul_smul_comm, hpm2, pow_add]
          refine congrArg (fun z : LAlg K n ↦ (p : K) • z) ?_
          calc (tj - 1) ^ m * tjinv * ((tj - 1) ^ (p - 1) * tj)
              = (tj - 1) ^ (p - 1) * ((tj - 1) ^ m * (tj * tjinv)) := by ring
            _ = (tj - 1) ^ (p - 1) * (tj - 1) ^ m := by rw [htt, mul_one]
        have hterm3 : (tj - 1) ^ p * ((tj - 1) ^ m * -tjinv) = -((tj - 1) ^ (p + m) * tjinv) := by
          rw [pow_add]; ring
        have hsplit : (tj - 1) ^ (p + m - 1) =
            (tj - 1) ^ (p + m) * tjinv + (tj - 1) ^ (p + m - 1) * tjinv := by
          have hpms : p + m = (p + m - 1) + 1 := by omega
          calc (tj - 1) ^ (p + m - 1)
              = (tj - 1) ^ (p + m - 1) * (tj * tjinv) := by rw [htt, mul_one]
            _ = ((tj - 1) + 1) * ((tj - 1) ^ (p + m - 1) * tjinv) := by
                rw [sub_add_cancel]; ac_rfl
            _ = (tj - 1) ^ (p + m) * tjinv + (tj - 1) ^ (p + m - 1) * tjinv := by
                rw [add_mul, one_mul, hpms, pow_succ', Nat.add_sub_cancel, mul_assoc]
        rw [mul_add, hterm3, hterm1, hterm2]
        conv_lhs => rw [hsplit]
        rw [smul_add, smul_add, sub_smul, sub_smul, sub_smul, one_smul]; abel
      have hz_init : ∀ w' : M, ⁅zm (k j + 1) (by omega), w'⁆ = 0 := fun w' ↦ by
        convert hk j w' using 2
      have hstep2_4 : (∀ w' : M, ⁅zm 2 (by omega), w'⁆ = 0) →
          ∀ w' : M, ⁅zm 4 (by omega), w'⁆ = 0 := fun hm2 w' ↦ by
        have hz := lie_lie (yp 2 (by omega)) (zm 2 (by omega)) w'
        have hbr := hbr_yp_zm 2 2 (by omega) (by omega)
        norm_num at hbr
        rw [hm2 w', hm2 _, lie_zero, sub_zero, hbr, neg_lie, neg_eq_zero] at hz
        exact hz
      let m₀ := max (k j + 1) 4
      have hm₀ : ∀ w' : M, ⁅zm m₀ (by omega), w'⁆ = 0 := by
        rcases eq_or_ne (k j) 0 with hk0 | hk0
        · have hm1 : ∀ w' : M, ⁅zm 1 le_rfl, w'⁆ = 0 := fun w' ↦ by
            rw [← hzm_eq (by omega) le_rfl (by omega : k j + 1 = 1)]; exact hz_init w'
          have hm2 : ∀ w' : M, ⁅zm 2 (by omega), w'⁆ = 0 := fun w' ↦ by
            have hz := lie_lie (yp 1 le_rfl) (zm 1 le_rfl) w'
            have hbr := hbr_yp_zm 1 1 le_rfl le_rfl; norm_num at hbr
            rw [hm1 w', hm1 _, lie_zero, sub_zero, hbr, neg_lie, neg_eq_zero] at hz; exact hz
          intro w'; rw [hzm_eq (by omega) (by omega) (Nat.max_eq_right (by omega) : m₀ = 4)]
          exact hstep2_4 hm2 w'
        · rcases eq_or_ne (k j) 1 with hk1 | hk1
          · have hm2 : ∀ w' : M, ⁅zm 2 (by omega), w'⁆ = 0 := fun w' ↦ by
              rw [← hzm_eq (by omega) (by omega) (by omega : k j + 1 = 2)]; exact hz_init w'
            intro w'; rw [hzm_eq (by omega) (by omega) (Nat.max_eq_right (by omega) : m₀ = 4)]
            exact hstep2_4 hm2 w'
          · rcases eq_or_ne (k j) 2 with hk2 | hk2
            · have hm3 : ∀ w' : M, ⁅zm 3 (by omega), w'⁆ = 0 := fun w' ↦ by
                rw [← hzm_eq (by omega) (by omega) (by omega : k j + 1 = 3)]; exact hz_init w'
              intro w'; rw [hzm_eq (by omega) (by omega) (Nat.max_eq_right (by omega) : m₀ = 4)]
              have hz := lie_lie (yp 1 le_rfl) (zm 3 (by omega)) w'
              have hbr := hbr_yp_zm 1 3 le_rfl (by omega); norm_num at hbr
              rw [hm3 w', hm3 _, lie_zero, sub_zero, hbr, add_lie, smul_lie, hm3 w',
                smul_zero, add_zero] at hz; exact hz
            · intro w'
              rw [hzm_eq (by omega) (by omega) (Nat.max_eq_left (by omega) : m₀ = k j + 1)]
              exact hz_init w'
      have hiter : ∀ (d : ℕ) (w' : M), ⁅zm (m₀ + d) (by omega), w'⁆ = 0 := by
        intro d; induction d with
        | zero => intro w'; rw [hzm_eq (by omega) (by omega) (Nat.add_zero m₀)]; exact hm₀ w'
        | succ d ih =>
          intro w'
          have hz := lie_lie (yp 1 le_rfl) (zm (m₀ + d) (by omega)) w'
          have hbr := hbr_yp_zm 1 (m₀ + d) le_rfl (by omega)
          rw [ih w', ih _, lie_zero, sub_zero, hbr, add_lie, smul_lie, smul_lie,
            hzm_eq (by omega) (by omega) (by omega : 1 + (m₀ + d) - 1 = m₀ + d),
            hzm_eq (by omega) (by omega) (by omega : 1 + (m₀ + d) = m₀ + (d + 1)),
            ih w', smul_zero, add_zero] at hz
          have hne0 : (((m₀ + d : ℕ) : K) - ((1 : ℕ) : K) - 1) ≠ 0 := by
            have hcast : (((m₀ + d : ℕ) : K) - ((1 : ℕ) : K) - 1) = ((m₀ + d - 2 : ℕ) : K) := by
              have : m₀ + d = (m₀ + d - 2) + 2 := by omega
              rw [this]; push_cast; ring
            rw [hcast]; exact_mod_cast (by omega : m₀ + d - 2 ≠ 0)
          exact smul_right_injective M hne0 (hz.trans (smul_zero _).symm)
      have hinv_ann : ∀ (m : ℕ) (hm : K₀ + 4 ≤ m) (w : M), ⁅zm m (by omega), w⁆ = 0 :=
        fun m hm w ↦ by
          rw [hzm_eq (by omega) (by omega) (by omega : m = m₀ + (m - m₀))]; exact hiter (m - m₀) w
      by_cases hij : i = j
      · subst hij
        have hpoly_split : 1 * (tj - 1) ^ (K₀ + 4) =
            (tj - 1) ^ (K₀ + 5) * tjinv + (tj - 1) ^ (K₀ + 4) * tjinv := by
          calc 1 * (tj - 1) ^ (K₀ + 4) = (tj - 1) ^ (K₀ + 4) * (tj * tjinv) := by rw [htt]; ring
            _ = (tj - 1) ^ (K₀ + 5) * tjinv + (tj - 1) ^ (K₀ + 4) * tjinv := by rw [pow_succ]; ring
        have hsum_L : (⟨(1 * (tj - 1) ^ (K₀ + 4)) • wittBasisDeriv (K := K) i 0,
              hmem_gen 1 i i (K₀ + 4) (by omega)⟩ : L) =
            zm (K₀ + 5) (by omega) + zm (K₀ + 4) (by omega) := by
          apply Subtype.ext
          change (1 * (tj - 1) ^ (K₀ + 4)) • wittBasisDeriv (K := K) i 0 =
            ((tj - 1) ^ (K₀ + 5) * tjinv) • wittBasisDeriv i 0 +
            ((tj - 1) ^ (K₀ + 4) * tjinv) • wittBasisDeriv i 0
          rw [hpoly_split, add_smul]
        rw [hsum_L, add_lie, hinv_ann (K₀ + 5) (by omega) v,
          hinv_ann (K₀ + 4) (by omega) v, add_zero]
      · let d1 : L := ⟨(tj - 1) • wittBasisDeriv (K := K) i 0,
          by simpa only [one_mul, pow_one] using hmem_gen 1 j i 1 le_rfl⟩
        have hbr : ⁅zm (K₀ + 4) (by omega), d1⁆ =
            (⟨(1 * (tj - 1) ^ (K₀ + 4)) • wittBasisDeriv (K := K) i 0,
              hmem_gen 1 j i (K₀ + 4) (by omega)⟩ : L) := by
          apply Subtype.ext
          change ⁅((tj - 1) ^ (K₀ + 4) * tjinv) • wittBasisDeriv (K := K) j 0,
              (tj - 1) • wittBasisDeriv i 0⁆ = (1 * (tj - 1) ^ (K₀ + 4)) • wittBasisDeriv i 0
          rw [one_mul]; exact lie_coord_offDiag (K := K) hij (K₀ + 4)
        rw [← hbr, lie_lie, hinv_ann (K₀ + 4) (by omega),
          hinv_ann (K₀ + 4) (by omega), lie_zero, sub_zero]
    have hbr_step : ∀ (m : ℕ) (hm : 1 ≤ m) (j i : Fin n),
        ⁅(⟨(AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) •
            wittBasisDeriv (K := K) j 0,
          by simpa only [one_mul, pow_one] using hmem_gen 1 j j 1 le_rfl⟩ : L),
         (⟨(1 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ m) •
            wittBasisDeriv (K := K) i 0, hmem_gen 1 j i m hm⟩ : L)⁆ =
          (if i = j then (m : K) - 1 else (m : K)) •
            (⟨(AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) *
                (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ m) •
                wittBasisDeriv (K := K) i 0, hmem_gen _ j i m hm⟩ : L) := by
      intro m hm j i; set tj : LAlg K n := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
      apply Subtype.ext
      change ⁅(tj - 1) • wittBasisDeriv (K := K) j 0, (1 * (tj - 1) ^ m) • wittBasisDeriv i 0⁆ =
        (if i = j then (m : K) - 1 else (m : K)) •
          ((tj * (tj - 1) ^ m) • wittBasisDeriv (K := K) i 0)
      rw [lie_smul_wittBasisDeriv_zero, one_mul, wittBasisDeriv_pow_sub_one,
        show wittBasisDeriv (K := K) i 0 (tj - 1) = if i = j then tj else 0 by
          have h := wittBasisDeriv_pow_sub_one (K := K) i j 1
          simpa only [pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul] using h]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ← sub_smul, ← smul_assoc]
        refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) i 0) ?_
        have hexp : m - 1 + 1 = m := by omega
        calc (tj - 1) * ((m : K) • ((tj - 1) ^ (m - 1) * tj)) - (tj - 1) ^ m * tj
            = (m : K) • (tj * ((tj - 1) ^ (m - 1) * (tj - 1))) -
                (1 : K) • (tj * (tj - 1) ^ m) := by
              rw [mul_smul_comm, one_smul]; congr 1
              · refine congrArg (fun z : LAlg K n ↦ (m : K) • z) ?_; ring
              · ring
          _ = ((m : K) - 1) • (tj * (tj - 1) ^ m) := by rw [← pow_succ, hexp, ← sub_smul]
      · simp only [hij, ↓reduceIte, mul_zero, zero_smul, sub_zero, ← smul_assoc]
        refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) i 0) ?_
        have hexp : m - 1 + 1 = m := by omega
        calc (tj - 1) * ((m : K) • ((tj - 1) ^ (m - 1) * tj))
            = (m : K) • (tj * ((tj - 1) ^ (m - 1) * (tj - 1))) := by
              rw [mul_smul_comm]; refine congrArg (fun z : LAlg K n ↦ (m : K) • z) ?_; ring
          _ = (m : K) • (tj * (tj - 1) ^ m) := by rw [← pow_succ, hexp]
    have hmul_from_one : ∀ (d : ℕ) (j i : Fin n),
        (∀ w : M, ⁅(⟨(1 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^
            (K₀ + 4 + d)) • wittBasisDeriv (K := K) i 0,
            hmem_gen 1 j i (K₀ + 4 + d) (by omega)⟩ : L), w⁆ = 0) →
        ∀ v : M, ⁅(⟨(AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4 + d)) •
            wittBasisDeriv (K := K) i 0,
            hmem_gen _ j i (K₀ + 4 + d) (by omega)⟩ : L), v⁆ = 0 := fun d j i hann v ↦ by
      have hz := lie_lie
        (⟨(AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) •
            wittBasisDeriv (K := K) j 0,
          by simpa only [one_mul, pow_one] using hmem_gen 1 j j 1 le_rfl⟩ : L)
        (⟨(1 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4 + d)) •
            wittBasisDeriv (K := K) i 0, hmem_gen 1 j i (K₀ + 4 + d) (by omega)⟩ : L) v
      rw [hann v, hann _, lie_zero, sub_zero, hbr_step (K₀ + 4 + d) (by omega) j i, smul_lie] at hz
      have hne0 : (if i = j then ((K₀ + 4 + d : ℕ) : K) - 1 else ((K₀ + 4 + d : ℕ) : K)) ≠ 0 := by
        split_ifs
        · have : ((K₀ + 4 + d : ℕ) : K) - 1 = ((K₀ + 3 + d : ℕ) : K) := by push_cast; ring
          rw [this]; exact_mod_cast (by omega : K₀ + 3 + d ≠ 0)
        · exact_mod_cast (by omega : K₀ + 4 + d ≠ 0)
      exact smul_right_injective M hne0 (hz.trans (smul_zero _).symm)
    have hk_pow : ∀ (d : ℕ) (j i : Fin n) (v : M),
        ⁅(⟨(1 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4 + d)) •
            wittBasisDeriv (K := K) i 0,
          hmem_gen 1 j i (K₀ + 4 + d) (by omega)⟩ : L), v⁆ = 0 ∧
        ⁅(⟨(AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4 + d)) •
            wittBasisDeriv (K := K) i 0,
          hmem_gen _ j i (K₀ + 4 + d) (by omega)⟩ : L), v⁆ = 0 := by
      intro d j i v
      induction d generalizing v with
      | zero => exact ⟨hk_all j i v, hmul_from_one 0 j i (hk_all j i) v⟩
      | succ d ih =>
        set tj : LAlg K n := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
        have hstep : (⟨(1 * (tj - 1) ^ (K₀ + 4 + (d + 1))) • wittBasisDeriv (K := K) i 0,
              hmem_gen 1 j i (K₀ + 4 + (d + 1)) (by omega)⟩ : L) =
            ⟨(tj * (tj - 1) ^ (K₀ + 4 + d)) • wittBasisDeriv (K := K) i 0,
              hmem_gen tj j i (K₀ + 4 + d) (by omega)⟩ -
            ⟨(1 * (tj - 1) ^ (K₀ + 4 + d)) • wittBasisDeriv (K := K) i 0,
              hmem_gen 1 j i (K₀ + 4 + d) (by omega)⟩ := by
          apply Subtype.ext
          change (1 * (tj - 1) ^ (K₀ + 4 + (d + 1))) • wittBasisDeriv (K := K) i 0 =
            (tj * (tj - 1) ^ (K₀ + 4 + d)) • wittBasisDeriv i 0 -
            (1 * (tj - 1) ^ (K₀ + 4 + d)) • wittBasisDeriv i 0
          rw [← sub_smul, show K₀ + 4 + (d + 1) = (K₀ + 4 + d) + 1 by omega, pow_succ]
          refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) i 0) ?_; ring
        have hann1 : ∀ w : M,
            ⁅(⟨(1 * (tj - 1) ^ (K₀ + 4 + (d + 1))) • wittBasisDeriv (K := K) i 0,
              hmem_gen 1 j i (K₀ + 4 + (d + 1)) (by omega)⟩ : L), w⁆ = 0 := fun w ↦ by
          rw [hstep, sub_lie, (ih w).2, (ih w).1, sub_zero]
        exact ⟨hann1 v, hmul_from_one (d + 1) j i hann1 v⟩
    have hk_monom_offDiag : ∀ {j i : Fin n}, i ≠ j → ∀ (d : ℕ) (r : Fin n → ℤ) (v : M),
        ⁅(⟨(AddMonoidAlgebra.single r (1 : K) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 4 + d)) •
            wittBasisDeriv (K := K) i 0,
          hmem_gen _ j i (K₀ + 4 + d) (by omega)⟩ : L), v⁆ = 0 := by
      intro j i hij d r v
      set N := K₀ + 4 + d
      set tj : LAlg K n := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1
      have hnonzero : ∀ (s : Fin n → ℤ), s i ≠ 0 → ∀ (w : M),
          ⁅(⟨(AddMonoidAlgebra.single s (1 : K) * (tj - 1) ^ N) • wittBasisDeriv (K := K) i 0,
            hmem_gen _ j i N (by omega)⟩ : L), w⁆ = 0 := by
        intro s hs w
        let xs : L := ⟨(AddMonoidAlgebra.single s (1 : K) - 1) • wittBasisDeriv (K := K) i 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (le_rfl : 1 ≤ 1)
            (by rw [pow_one]; exact AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne s) i⟩
        let yN : L := ⟨(1 * (tj - 1) ^ N) • wittBasisDeriv (K := K) i 0,
          hmem_gen 1 j i N (by omega)⟩
        have hbr : ⁅xs, yN⁆ =
            (-(s i : K)) • (⟨(AddMonoidAlgebra.single s (1 : K) * (tj - 1) ^ N) •
              wittBasisDeriv (K := K) i 0, hmem_gen _ j i N (by omega)⟩ : L) := by
          apply Subtype.ext
          change ⁅(AddMonoidAlgebra.single s (1 : K) - 1) • wittBasisDeriv (K := K) i 0,
              (1 * (tj - 1) ^ N) • wittBasisDeriv i 0⁆ =
            (-(s i : K)) • ((AddMonoidAlgebra.single s (1 : K) * (tj - 1) ^ N) •
              wittBasisDeriv (K := K) i 0)
          rw [lie_smul_wittBasisDeriv_zero, one_mul, wittBasisDeriv_pow_sub_one,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            mul_zero, zero_smul, zero_sub, map_sub, map_one_eq_zero, sub_zero,
            wittBasisDeriv_apply_single, zero_add, neg_smul, ← smul_assoc]
          refine congrArg (fun z : LAlg K n ↦ -(z • wittBasisDeriv (K := K) i 0)) ?_
          rw [mul_comm ((tj - 1) ^ N), smul_mul_assoc]
        have hz := lie_lie xs yN w
        rw [(hk_pow d j i w).1, (hk_pow d j i ⁅xs, w⁆).1, lie_zero, sub_zero, hbr, smul_lie] at hz
        exact smul_right_injective M (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hs))
          (hz.trans (smul_zero _).symm)
      by_cases hri : r i = 0
      · let r' : Fin n → ℤ := r + Pi.single i 1
        have hr'i : r' i ≠ 0 := by simp [r', hri]
        let z' : L := ⟨(AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N) •
            wittBasisDeriv (K := K) i 0, hmem_gen _ j i N (by omega)⟩
        let wi : L := ⟨(AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) •
            wittBasisDeriv (K := K) i 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (le_rfl : 1 ≤ 1)
            (by rw [pow_one]; exact AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) i⟩
        have hbr : ⁅wi, z'⁆ =
            (2 : K) • (⟨(AddMonoidAlgebra.single r (1 : K) * (tj - 1) ^ N) •
              wittBasisDeriv (K := K) i 0, hmem_gen _ j i N (by omega)⟩ : L) - z' := by
          apply Subtype.ext
          rw [AddSubgroupClass.coe_sub, SetLike.val_smul]
          change ⁅(AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) •
              wittBasisDeriv (K := K) i 0,
              (AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N) • wittBasisDeriv i 0⁆ =
            (2 : K) • ((AddMonoidAlgebra.single r (1 : K) * (tj - 1) ^ N) •
              wittBasisDeriv (K := K) i 0) -
              (AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N) • wittBasisDeriv (K := K) i 0
          rw [lie_smul_wittBasisDeriv_zero, leibniz, smul_eq_mul, smul_eq_mul,
            wittBasisDeriv_pow_sub_one, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            mul_zero, zero_add, wittBasisDeriv_apply_single,
            zero_add, map_sub, map_one_eq_zero, sub_zero, wittBasisDeriv_apply_single, zero_add,
            Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_one]
          have hr'i_cast : (r' i : K) = 1 := by simp [r', hri]
          have hmul_inv : AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
              AddMonoidAlgebra.single r' 1 = AddMonoidAlgebra.single r 1 := by
            simp [r', AddMonoidAlgebra.single_mul_single]
          have hcoeff :
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) *
                  (AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N) -
                AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N *
                  -AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) =
              (2 : K) • (AddMonoidAlgebra.single r (1 : K) * (tj - 1) ^ N) -
                AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N := by
            rw [mul_neg, sub_neg_eq_add, sub_mul, one_mul,
              mul_comm (AddMonoidAlgebra.single r' (1 : K) * (tj - 1) ^ N),
              sub_add_eq_add_sub, ← mul_assoc, hmul_inv, two_smul K]
          rw [hr'i_cast, ← sub_smul]
          simp only [one_smul, neg_one_smul, mul_comm ((tj - 1) ^ N)]
          rw [hcoeff, sub_smul, smul_assoc]
        have hz := lie_lie wi z' v
        have hz'v : ⁅z', v⁆ = 0 := hnonzero r' hr'i v
        have hz'w : ⁅z', ⁅wi, v⁆⁆ = 0 := hnonzero r' hr'i ⁅wi, v⁆
        rw [hz'v, hz'w, lie_zero, sub_zero, hbr, sub_lie, smul_lie, hz'v, sub_zero] at hz
        exact smul_right_injective M (two_ne_zero : (2 : K) ≠ 0) (hz.trans (smul_zero _).symm)
      · exact hnonzero r hri v
    have hk_monom : ∀ (j i : Fin n) (r : Fin n → ℤ) (v : M),
        ⁅(⟨(AddMonoidAlgebra.single r (1 : K) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) i 0, hmem_gen _ j i (K₀ + 5) (by omega)⟩ : L), v⁆ = 0 := by
      intro j i r v
      by_cases hij : i = j
      · subst hij
        obtain ⟨l, hlj⟩ : ∃ l : Fin n, l ≠ i := by
          by_contra! h
          have hcard : Fintype.card (Fin n) ≤ 1 :=
            Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
          rw [Fintype.card_fin] at hcard; omega
        set ti : LAlg K n := AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1
        set tl : LAlg K n := AddMonoidAlgebra.single (Pi.single l 1 : Fin n → ℤ) 1
        let r' : Fin n → ℤ := r - Pi.single l 1
        let xl : L := ⟨(tl - 1) • wittBasisDeriv (K := K) i 0,
          by simpa only [one_mul, pow_one] using hmem_gen 1 l i 1 le_rfl⟩
        let yl : L := ⟨(AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) l 0, hmem_gen _ i l (K₀ + 5) (by omega)⟩
        let t1 : L := ⟨(AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) l 0, hmem_gen _ i l (K₀ + 5) (by omega)⟩
        let t2 : L := ⟨(AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) l 0, hmem_gen _ i l (K₀ + 5) (by omega)⟩
        let t3 : L := ⟨(AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 4)) •
            wittBasisDeriv (K := K) l 0, hmem_gen _ i l (K₀ + 4) (by omega)⟩
        let t4 : L := ⟨(AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 4)) •
            wittBasisDeriv (K := K) l 0, hmem_gen _ i l (K₀ + 4) (by omega)⟩
        let t5 : L := ⟨(AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) i 0, hmem_gen _ i i (K₀ + 5) (by omega)⟩
        have hbr : ⁅xl, yl⁆ =
            ((r' i : K) + ((K₀ + 5 : ℕ) : K)) • (t1 - t2) +
              ((K₀ + 5 : ℕ) : K) • (t3 - t4) - t5 := by
          apply Subtype.ext
          change ⁅(tl - 1) • wittBasisDeriv (K := K) i 0,
              (AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 5)) •
                wittBasisDeriv l 0⁆ =
            (((r' i : K) + ((K₀ + 5 : ℕ) : K)) •
                ((AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 5)) • wittBasisDeriv l 0 -
                  (AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 5)) •
                    wittBasisDeriv l 0) +
              ((K₀ + 5 : ℕ) : K) •
                ((AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 4)) • wittBasisDeriv l 0 -
                  (AddMonoidAlgebra.single r' (1 : K) * (ti - 1) ^ (K₀ + 4)) •
                    wittBasisDeriv l 0)) -
              (AddMonoidAlgebra.single r (1 : K) * (ti - 1) ^ (K₀ + 5)) • wittBasisDeriv i 0
          have htl_deriv : wittBasisDeriv (K := K) l 0 (tl - 1) = tl := by
            have h := wittBasisDeriv_pow_sub_one (K := K) l l 1
            dsimp only [tl]
            simpa only [pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul,
              ↓reduceIte] using h
          rw [lie_smul_wittBasisDeriv_zero, leibniz, smul_eq_mul, smul_eq_mul,
            wittBasisDeriv_pow_sub_one, show K₀ + 5 - 1 = K₀ + 4 by omega,
            wittBasisDeriv_apply_single, zero_add, htl_deriv]
          simp only [↓reduceIte, ← sub_smul, ← smul_assoc, ← add_smul]
          have htl_mul : tl * AddMonoidAlgebra.single r' (1 : K) = AddMonoidAlgebra.single r 1 := by
            simp [tl, r', AddMonoidAlgebra.single_mul_single]
          have hti_eq : ti = (ti - 1) + 1 := by ring
          congr 1
          · refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) l 0) ?_
            have hti_factor : ((ti - 1) ^ (K₀ + 4) * ti) =
                (ti - 1) ^ (K₀ + 5) + (ti - 1) ^ (K₀ + 4) := by
              calc (ti - 1) ^ (K₀ + 4) * ti
                  = (ti - 1) ^ (K₀ + 4) * ((ti - 1) + 1) :=
                    congrArg (fun z ↦ (ti - 1) ^ (K₀ + 4) * z) hti_eq
                _ = (ti - 1) ^ (K₀ + 5) + (ti - 1) ^ (K₀ + 4) := by
                    rw [mul_add, mul_one, ← pow_succ, show (K₀ + 4) + 1 = K₀ + 5 by omega]
            have hab : (tl - 1) * AddMonoidAlgebra.single r' (1 : K) =
                AddMonoidAlgebra.single r 1 - AddMonoidAlgebra.single r' 1 := by
              rw [sub_mul, one_mul, htl_mul]
            have htl_factor : ∀ z : LAlg K n,
                (tl - 1) * (AddMonoidAlgebra.single r' (1 : K) * z) =
                  AddMonoidAlgebra.single r 1 * z - AddMonoidAlgebra.single r' 1 * z := fun z ↦ by
              rw [← mul_assoc, hab, sub_mul]
            have hti_comm : (ti - 1) ^ (K₀ + 5) * AddMonoidAlgebra.single r' (1 : K) =
                AddMonoidAlgebra.single r' 1 * (ti - 1) ^ (K₀ + 5) := mul_comm _ _
            have hr'i : (r' i : K) = (r i : K) := by simp [r', hlj.symm]
            rw [hti_factor]
            simp only [mul_add, mul_smul_comm, hti_comm, htl_factor, hr'i, smul_add, add_smul,
              smul_sub]
            abel
          · refine congrArg (fun z : LAlg K n ↦ z • wittBasisDeriv (K := K) i 0) ?_
            rw [mul_comm _ tl, ← mul_assoc, htl_mul]
        have hz := lie_lie xl yl v
        rw [hk_monom_offDiag hlj 1 r' v, hk_monom_offDiag hlj 1 r' ⁅xl, v⁆, lie_zero, sub_zero,
          hbr, sub_lie, add_lie, smul_lie, smul_lie, sub_lie, sub_lie,
          hk_monom_offDiag hlj 1 r v, hk_monom_offDiag hlj 1 r' v,
          hk_monom_offDiag hlj 0 r v, hk_monom_offDiag hlj 0 r' v] at hz
        simp only [sub_self, smul_zero, add_zero, zero_sub, neg_eq_zero] at hz
        exact hz
      · exact hk_monom_offDiag hij 1 r v
    have hk_mul : ∀ (g : LAlg K n) (j i : Fin n) (v : M),
        ⁅(⟨(g * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
            wittBasisDeriv (K := K) i 0, hmem_gen g j i (K₀ + 5) (by omega)⟩ : L), v⁆ = 0 := by
      intro g j i v
      induction g using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [show (⟨(0 * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^
            (K₀ + 5)) • wittBasisDeriv (K := K) i 0,
            hmem_gen 0 j i (K₀ + 5) (by omega)⟩ : L) = 0 from Subtype.ext (by simp), zero_lie]
      | add g₁ g₂ hg₁ hg₂ =>
        have hadd : (⟨((g₁ + g₂) *
              (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0,
              hmem_gen (g₁ + g₂) j i (K₀ + 5) (by omega)⟩ : L) =
            ⟨(g₁ * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0, hmem_gen g₁ j i (K₀ + 5) (by omega)⟩ +
            ⟨(g₂ * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0, hmem_gen g₂ j i (K₀ + 5) (by omega)⟩ :=
          Subtype.ext (by
            change ((g₁ + g₂) * _) • _ = ((g₁ * _) • _) + ((g₂ * _) • _); rw [add_mul, add_smul])
        rw [hadd, add_lie, hg₁, hg₂, add_zero]
      | single r c =>
        have hsc : (⟨(AddMonoidAlgebra.single r c *
              (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0,
              hmem_gen (AddMonoidAlgebra.single r c) j i (K₀ + 5) (by omega)⟩ : L) =
            c • (⟨(AddMonoidAlgebra.single r (1 : K) *
              (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0,
              hmem_gen (AddMonoidAlgebra.single r 1) j i (K₀ + 5) (by omega)⟩ : L) := by
          apply Subtype.ext
          change (AddMonoidAlgebra.single r c * _) • _ = c • ((AddMonoidAlgebra.single r 1 * _) • _)
          rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc, smul_assoc]
        rw [hsc, smul_lie, hk_monom, smul_zero]
    refine ⟨n * (K₀ + 5), fun x hx v ↦ ?_⟩
    rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff] at hx
    have hx_sum : x = ∑ i : Fin n,
        (⟨(AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
          x.1 (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
          wittBasisDeriv (K := K) i 0,
          smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
            (by simpa only [pow_one] using
              Ideal.pow_le_self (by omega : n * (K₀ + 5) + 1 ≠ 0) (hx i)) i⟩ : L) := by
      apply Subtype.ext; change x.1 = L.incl (∑ i : Fin n, _)
      rw [map_sum]; exact eq_sum_smul_wittBasisDeriv_zero x.1
    rw [hx_sum, sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hprod_mem : ∀ (m : ℕ) (idx : Fin m → Fin n),
        (∏ a : Fin m, (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1)) ∈
        AddMonoidAlgebra.augIdealAtOne K n ^ m := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro idx; rw [Fin.prod_univ_succ, pow_succ']
        exact Ideal.mul_mem_mul (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) (ih _)
    let genSet : Set (LAlg K n) := {h : LAlg K n | ∃ (g : LAlg K n)
      (idx : Fin (n * (K₀ + 5) + 1) → Fin n),
      g * ∏ a : Fin (n * (K₀ + 5) + 1),
        (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1) = h}
    have hspan_le : Submodule.span K genSet ≤
        (AddMonoidAlgebra.augIdealAtOne K n ^ (n * (K₀ + 5) + 1)).restrictScalars K :=
      Submodule.span_le.mpr fun _ ⟨g, idx, h⟩ ↦ h ▸ Ideal.mul_mem_left _ g (hprod_mem _ idx)
    have hmem_L : ∀ a ∈ Submodule.span K genSet, a • wittBasisDeriv (K := K) i 0 ∈ L :=
      fun _ ha ↦ smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
        (by simpa only [pow_one] using
          Ideal.pow_le_self (by omega : n * (K₀ + 5) + 1 ≠ 0) (hspan_le ha)) i
    have hmain : ∀ f₀ ∈ Submodule.span K genSet,
        ∀ (hf₀ : f₀ • wittBasisDeriv (K := K) i 0 ∈ L),
        ⁅(⟨f₀ • wittBasisDeriv (K := K) i 0, hf₀⟩ : L), v⁆ = 0 := by
      intro f₀ hspan
      induction hspan using Submodule.span_induction with
      | mem _ h =>
        intro hf₀; rcases h with ⟨g, idx, rfl⟩
        obtain ⟨j, hj_card⟩ : ∃ j : Fin n,
            K₀ + 5 ≤ Fintype.card {a : Fin (n * (K₀ + 5) + 1) // idx a = j} := by
          by_contra! hlt
          have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv idx)
          rw [Fintype.card_sigma, Fintype.card_fin] at hsum
          have hle : (∑ j : Fin n, Fintype.card {a : Fin (n * (K₀ + 5) + 1) // idx a = j}) ≤
              ∑ _j : Fin n, (K₀ + 4) := Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hlt j)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; nlinarith
        let F := Finset.univ.filter (fun a : Fin (n * (K₀ + 5) + 1) ↦ idx a = j)
        have hF_le : K₀ + 5 ≤ F.card := by rwa [Fintype.card_subtype] at hj_card
        have hprod_split : (∏ a : Fin (n * (K₀ + 5) + 1),
              (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1)) =
            (∏ a ∈ Finset.univ \ F,
              (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1)) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ F.card := by
          rw [← Finset.prod_sdiff (Finset.subset_univ F)]; congr 1
          rw [← Finset.prod_const
            (b := AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1)]
          exact Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
        have hpow_split :
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ F.card =
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^
              (F.card - (K₀ + 5)) *
            (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5) := by
          rw [← pow_add, Nat.sub_add_cancel hF_le]
        let g' : LAlg K n := g *
          (∏ a ∈ Finset.univ \ F,
            (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1)) *
          (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (F.card - (K₀ + 5))
        have heq_elem : (⟨(g * ∏ a : Fin (n * (K₀ + 5) + 1),
              (AddMonoidAlgebra.single (Pi.single (idx a) 1 : Fin n → ℤ) (1 : K) - 1)) •
              wittBasisDeriv (K := K) i 0, hf₀⟩ : L) =
            ⟨(g' * (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) (1 : K) - 1) ^ (K₀ + 5)) •
              wittBasisDeriv (K := K) i 0, hmem_gen g' j i (K₀ + 5) (by omega)⟩ := by
          apply Subtype.ext; change (g * _) • _ = (g' * _) • _
          rw [hprod_split, hpow_split]; dsimp only [g']; simp only [mul_assoc]
        rw [heq_elem]; exact hk_mul g' j i v
      | zero =>
        intro hf₀; rw [show (⟨(0 : LAlg K n) • wittBasisDeriv (K := K) i 0, hf₀⟩ : L) = 0 from
          Subtype.ext (by simp), zero_lie]
      | add a b ha hb ih_a ih_b =>
        intro hf₀; rw [show (⟨(a + b) • wittBasisDeriv (K := K) i 0, hf₀⟩ : L) =
          ⟨a • wittBasisDeriv i 0, hmem_L a ha⟩ + ⟨b • wittBasisDeriv i 0, hmem_L b hb⟩ from
          Subtype.ext (add_smul a b _), add_lie, ih_a _, ih_b _, add_zero]
      | smul c a ha ih_a =>
        intro hf₀; rw [show (⟨(c • a) • wittBasisDeriv (K := K) i 0, hf₀⟩ : L) =
          c • (⟨a • wittBasisDeriv i 0, hmem_L a ha⟩ : L) from
          Subtype.ext (smul_assoc c a _), smul_lie, ih_a _, smul_zero]
    exact hmain _ (mem_pow_augIdealAtOne_span_generators (hx i)) _

/-- Over an algebraically closed field `K` of characteristic zero, $\mathfrak{m}^2 \mathcal{W}_n$
annihilates every finite-dimensional irreducible $\mathfrak{m}\mathcal{W}_n$-module `M`. -/
theorem forall_mem_augIdealDerivIdeal_two_lie_eq_zero_general
    {K : Type*} {n : ℕ} {M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) M]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) M]
    {x : augIdealDerivSubalgebra K n 1 le_rfl}
    (hx : x ∈ augIdealDerivIdeal K n 2 (by omega)) (v : M) : ⁅x, v⁆ = 0 := by
  let L := augIdealDerivSubalgebra K n 1 le_rfl
  let I := augIdealDerivIdeal K n 2 (by omega)
  obtain ⟨k₀, hk₀⟩ :=
    exists_forall_mem_augIdealDerivIdeal_lie_eq_zero_general (K := K) (n := n) (M := M)
  have hder : ∀ m : ℕ, LieAlgebra.derivedSeriesOfIdeal K L m I ≤
      augIdealDerivIdeal K n (m + 2) (by omega) := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]
      refine ((LieSubmodule.lie_le_iff _ _ _).mpr fun a ha b hb ↦
        LieSubmodule.lie_mem_lie (ih ha) (ih hb)).trans ?_
      refine (lie_augIdealDerivIdeal_le K n (m + 2) (m + 2) (by omega) (by omega)).trans
        fun y hy ↦ ?_
      rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff] at hy ⊢
      exact fun i ↦ Ideal.pow_le_pow_right (by omega : m + 1 + 2 ≤ m + 2 + (m + 2) - 1) (hy i)
  have hker : LieAlgebra.derivedSeriesOfIdeal K L k₀ I ≤ LieModule.ker K L M := by
    intro y hy; rw [LieModule.mem_ker]; intro w
    have hy2 := hder k₀ hy
    rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff] at hy2
    exact hk₀ y (mem_augIdealDerivIdeal_iff.mpr (mem_augIdealDerivSubalgebra_iff.mpr fun i ↦
      Ideal.pow_le_pow_right (by omega : k₀ + 1 ≤ k₀ + 2) (hy2 i))) w
  exact _root_.LieModule.lie_eq_zero_of_mem_le_derivedSeries_of_derivedSeriesOfIdeal_le_ker
    (augIdealDerivIdeal_two_le_derivedSeries K n) hker hx v
end MultivariateFiniteJet
end Derivation
