module

public import PaperLib.Algebra.Lie.Witt.Classification

import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Classification of Irreducible Weight Modules over $A \rtimes \mathrm{Der}_K(A)$

Over an algebraically closed field $K$ of characteristic zero, every irreducible
associative-compatible weight module $V$ over $A \rtimes \mathcal{W}_n$
($A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$, $\mathcal{W}_n = \mathrm{Der}_K(A)$) with
finite-dimensional Cartan weight spaces is isomorphic to Larsson's tensor field module
$F^\alpha(L(\mu))$ for some $\alpha \in K^n$ and a unique dominant integral weight
$\mu \in K^n$ of $\mathfrak{gl}_n(K)$.

## Main declarations

* `Derivation.exists_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField`:
  classification for a fixed base shift $\alpha \in K^n$ whose $\mathbb{Z}^n$-shifted
  weight spaces decompose $V$ internally.
* `exists_wittCartanWeight_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField`
  (in `Derivation`): classification for any associative-compatible weight module $V$ with at least
  one nonzero weight space and finite-dimensional weight spaces.
* `Derivation.larssonFiberLieModuleEquiv`,
  `Derivation.eq_of_isGlDominantIntegral_lieModuleEquiv_larssonTensorField`:
  recovery of the $\mathfrak{gl}_n(K)$-module $M$ (and dominant integral highest weight $\mu$)
  from $F^\alpha(M)$ via the augmentation quotient $F^\alpha(M) / \mathfrak{m} F^\alpha(M)$.
* `Derivation.existsUnique_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField`,
  `Derivation.existsUnique_isGlDominantIntegral_exists_lieModuleEquiv_larssonTensorField`:
  existence and uniqueness of the dominant integral weight $\mu \in K^n$ in Eswara Rao's
  classification.

## References

* S. Eswara Rao, *Irreducible representations of the Lie-algebra of the diffeomorphisms of a
  $d$-dimensional torus*, J. Algebra **182** (1996), 401–421, Theorem 2.9.
* S. Eswara Rao, *Partial classification of modules for Lie-algebra of diffeomorphisms of
  $d$-dimensional torus*, J. Math. Phys. **45** (2004), 3322–3333.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Derivation

section WeightClassification

variable {K : Type*} {n : ℕ} {V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
  [IsAssociativeWittSemiDirectModule K n V]

private noncomputable def liftMatrixToAugDeriv (M : Matrix (Fin n) (Fin n) K) :
    augIdealDerivSubalgebra K n 1 le_rfl :=
  ((augIdealDerivQuotEquivMatrix K n).symm M).out

omit [CharZero K] [IsAlgClosed K] in
private theorem mk_liftMatrixToAugDeriv (M : Matrix (Fin n) (Fin n) K) :
    LieSubmodule.Quotient.mk (liftMatrixToAugDeriv M) =
      (augIdealDerivQuotEquivMatrix K n).symm M :=
  Quotient.out_eq _

private theorem liftMatrixToAugDeriv_lie_eq_of_mk_eq
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [FiniteDimensional K Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    {M : Matrix (Fin n) (Fin n) K} {x : augIdealDerivSubalgebra K n 1 le_rfl}
    (hx : LieSubmodule.Quotient.mk x = (augIdealDerivQuotEquivMatrix K n).symm M)
    (q : Q) :
    ⁅liftMatrixToAugDeriv M, q⁆ = ⁅x, q⁆ := by
  have hmem : liftMatrixToAugDeriv M - x ∈ augIdealDerivIdeal K n 2 (by omega) :=
    (Submodule.Quotient.eq _).mp ((mk_liftMatrixToAugDeriv M).trans hx.symm)
  have hzero := forall_mem_augIdealDerivIdeal_two_lie_eq_zero_general (K := K) (n := n) hmem q
  rwa [sub_lie, sub_eq_zero] at hzero

@[instance_reducible]
private noncomputable def augQuotGlLieRingModule
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [FiniteDimensional K Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q] :
    LieRingModule (Matrix (Fin n) (Fin n) K) Q where
  bracket M q := ⁅liftMatrixToAugDeriv (K := K) (n := n) M, q⁆
  add_lie M₁ M₂ q := by
    have hmk : LieSubmodule.Quotient.mk
        (liftMatrixToAugDeriv (K := K) (n := n) M₁ + liftMatrixToAugDeriv M₂) =
        (augIdealDerivQuotEquivMatrix K n).symm (M₁ + M₂) := by
      change LieSubmodule.Quotient.mk (liftMatrixToAugDeriv (K := K) (n := n) M₁) +
        LieSubmodule.Quotient.mk (liftMatrixToAugDeriv M₂) = _
      rw [mk_liftMatrixToAugDeriv, mk_liftMatrixToAugDeriv, _root_.map_add]
    rw [liftMatrixToAugDeriv_lie_eq_of_mk_eq hmk q, add_lie]
  lie_add M q₁ q₂ := lie_add _ q₁ q₂
  leibniz_lie M₁ M₂ q := by
    have hmk : LieSubmodule.Quotient.mk
        ⁅liftMatrixToAugDeriv (K := K) (n := n) M₁, liftMatrixToAugDeriv M₂⁆ =
        (augIdealDerivQuotEquivMatrix K n).symm ⁅M₁, M₂⁆ := by
      rw [LieSubmodule.Quotient.mk_bracket, mk_liftMatrixToAugDeriv, mk_liftMatrixToAugDeriv,
        LieEquiv.map_lie]
    rw [liftMatrixToAugDeriv_lie_eq_of_mk_eq hmk q, leibniz_lie]

private theorem augQuotGlLieModule
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [FiniteDimensional K Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q] :
    let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
    LieModule K (Matrix (Fin n) (Fin n) K) Q := by
  let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
  exact
    { smul_lie := fun c M q ↦ by
        have hmk : LieSubmodule.Quotient.mk (c • liftMatrixToAugDeriv (K := K) (n := n) M) =
            (augIdealDerivQuotEquivMatrix K n).symm (c • M) := by
          have hc : (LieSubmodule.Quotient.mk (c • liftMatrixToAugDeriv (K := K) (n := n) M) :
              augIdealDerivSubalgebra K n 1 le_rfl ⧸ augIdealDerivIdeal K n 2 (by omega)) =
              c • LieSubmodule.Quotient.mk (liftMatrixToAugDeriv (K := K) (n := n) M) := rfl
          rw [hc, mk_liftMatrixToAugDeriv]
          exact ((augIdealDerivQuotEquivMatrix K n).symm.toLinearEquiv.map_smul c M).symm
        change ⁅liftMatrixToAugDeriv (K := K) (n := n) (c • M), q⁆ =
          c • ⁅liftMatrixToAugDeriv M, q⁆
        rw [liftMatrixToAugDeriv_lie_eq_of_mk_eq hmk q, smul_lie]
      lie_smul := fun c M q ↦ lie_smul c (liftMatrixToAugDeriv (K := K) (n := n) M) q }

private theorem augIdealDerivToMatrix_lie_augQuot
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [FiniteDimensional K Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    (x : augIdealDerivSubalgebra K n 1 le_rfl) (q : Q) :
    let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
    ⁅augIdealDerivToMatrix K n x, q⁆ = ⁅x, q⁆ := by
  let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
  have hmk : LieSubmodule.Quotient.mk x =
      (augIdealDerivQuotEquivMatrix K n).symm (augIdealDerivToMatrix K n x) := by
    rw [← augIdealDerivQuotEquivMatrix_apply_mk, LieEquiv.symm_apply_apply]
  exact liftMatrixToAugDeriv_lie_eq_of_mk_eq hmk q

private theorem isIrreducible_augQuot_gl
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K n 1 le_rfl) Q]
    [FiniteDimensional K Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q] :
    let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
    let _ := augQuotGlLieModule (K := K) (n := n) (Q := Q)
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) Q := by
  let _ := augQuotGlLieRingModule (K := K) (n := n) (Q := Q)
  let _ := augQuotGlLieModule (K := K) (n := n) (Q := Q)
  have := LieModule.nontrivial_of_isIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) Q
  refine
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N' : LieSubmodule K (augIdealDerivSubalgebra K n 1 le_rfl) Q :=
    { toSubmodule := N.toSubmodule
      lie_mem := fun {x q} hq ↦ by
        change ⁅x, q⁆ ∈ N
        rw [← augIdealDerivToMatrix_lie_augQuot x q]
        exact N.lie_mem hq }
  rcases IsSimpleOrder.eq_bot_or_eq_top N' with hbot | htop
  · left; ext q; exact SetLike.ext_iff.mp hbot q
  · right; ext q; exact SetLike.ext_iff.mp htop q

omit [CharZero K] [IsAlgClosed K] in
private theorem wittSemiDirectBasisDeriv_ad_weight
    (i : Fin n) (r : Fin n → ℤ) (x : wittSemiDirectCartan K n) :
    ⁅(x : wittSemiDirect K n), wittSemiDirectBasisDeriv (K := K) i r⁆ =
      (wittCartanWeight K n (fun j ↦ (r j : K)) x - wittCartanWeight K n 0 x) •
        wittSemiDirectBasisDeriv (K := K) i r := by
  obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp x.2
  have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ x.2⟩ := Subtype.ext hcw.symm
  have hz : ⁅wittMonomial (K := K) (0 : Fin n → ℤ),
      wittSemiDirectBasisDeriv (K := K) i r⁆ = 0 := by
    rw [← lie_skew, lie_wittSemiDirectBasisDeriv_wittMonomial, Pi.zero_apply, Int.cast_zero,
      zero_smul, neg_zero]
  have hbi : wittSemiDirectBasisDeriv (K := K) i r = wittSemiDirectDeriv (Pi.single i 1) r := by
    rw [wittSemiDirectBasisDeriv_def, wittSemiDirectDeriv_def, wittBasisDeriv_def]
  rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
    add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add, hbi,
    lie_wittSemiDirectDeriv, zero_add]
  have hdot0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin n → ℤ) j : K)) = 0 := by simp
  rw [hdot0, zero_smul, sub_zero, wittSemiDirectDeriv_smul_left]

omit [CharZero K] [IsAlgClosed K] [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V] in
private theorem wittSemiDirectDeriv_lie_mem_weightSpace'
    {α : Fin n → K} {v : V}
    (hv : v ∈ LieModule.weightSpace V (wittCartanWeight K n α))
    (u : Fin n → K) (r : Fin n → ℤ) :
    ⁅wittSemiDirectDeriv u r, v⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
  have hdef : wittSemiDirectDeriv u r =
      ∑ i : Fin n, u i • wittSemiDirectBasisDeriv (K := K) i r := by
    rw [wittSemiDirectDeriv_def, wittDeriv_eq_sum u r]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [wittInr_zero]
    | cons i s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, wittInr_add, wittInr_smul,
        wittSemiDirectBasisDeriv_def, ih]
  have hbasis : ∀ i : Fin n,
      ⁅wittSemiDirectBasisDeriv (K := K) i r, v⁆ ∈
        LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) := fun i ↦ by
    have hshift :
        (⇑(wittCartanWeight K n (fun j ↦ (r j : K)) - wittCartanWeight K n 0) +
          ⇑(wittCartanWeight K n α)) =
        ⇑(wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
      ext x
      obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp x.2
      have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ x.2⟩ :=
        Subtype.ext hcw.symm
      simp only [hx, Pi.add_apply, LinearMap.sub_apply, wittCartanWeight_apply_mk, dotProduct_zero,
        add_zero, dotProduct_add]
      ring
    rw [← hshift]
    exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace
      (wittSemiDirectBasisDeriv_ad_weight i r) hv
  rw [hdef, sum_lie]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [smul_lie]
  exact Submodule.smul_mem _ _ (hbasis i)

/-- **Classification of irreducible weight modules over $A \rtimes \mathcal{W}_n$** (for a fixed
base shift $\alpha \in K^n$): if $K$ is an algebraically closed field of characteristic zero and
$V$ is an irreducible associative-compatible $(A \rtimes \mathcal{W}_n)$-module decomposing into
finite-dimensional $\mathbb{Z}^n$-shifted weight spaces $V_{\lambda_{\alpha+m}}$, then there
exists a dominant integral weight $\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that
$V \simeq F^\alpha(L(\mu))$ as $(A \rtimes \mathcal{W}_n)$-modules. -/
theorem exists_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))))
    (hfin : FiniteDimensional K (LieModule.weightSpace V (wittCartanWeight K n α))) :
    ∃ mu : Fin n → K, TauCeti.IsGlDominantIntegral mu ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n mu) α) := by
  let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V)
  have _ := instLieModuleAugQuotient (K := K) (n := n) (V := V)
  have : FiniteDimensional K (AugQuotient K n V) :=
    (augQuotEquivWeightSpace α hdir).finiteDimensional
  have : LieModule.IsIrreducible K (augIdealDerivSubalgebra K n 1 le_rfl) (AugQuotient K n V) :=
    isIrreducible_augQuotient α hdir
  let _ : LieRingModule (Matrix (Fin n) (Fin n) K) (AugQuotient K n V) :=
    augQuotGlLieRingModule (K := K) (n := n) (Q := AugQuotient K n V)
  let _ : LieModule K (Matrix (Fin n) (Fin n) K) (AugQuotient K n V) :=
    augQuotGlLieModule (K := K) (n := n) (Q := AugQuotient K n V)
  have : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (AugQuotient K n V) :=
    isIrreducible_augQuot_gl (K := K) (n := n) (Q := AugQuotient K n V)
  obtain ⟨mu, ⟨hmu, ⟨e₀⟩⟩, _⟩ :=
    TauCeti.existsUnique_isGlDominantIntegral_and_nonempty_lieModuleEquiv_glIrreducible
      (K := K) (N := n) (M := AugQuotient K n V)
  let e : TauCeti.glIrreducible n mu ≃ₗ⁅K, Matrix (Fin n) (Fin n) K⁆ AugQuotient K n V := e₀.symm
  let baseEquiv : TauCeti.glIrreducible n mu ≃ₗ[K]
      LieModule.weightSpace V (wittCartanWeight K n α) :=
    e.toLinearEquiv.trans (augQuotEquivWeightSpace α hdir).symm
  let ψ₀ : TauCeti.glIrreducible n mu →ₗ[K] V :=
    (LieModule.weightSpace V (wittCartanWeight K n α)).subtype ∘ₗ baseEquiv.toLinearMap
  let bilin : TauCeti.glIrreducible n mu →ₗ[K] AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] V :=
    LinearMap.mk₂ K (fun w f ↦ f • ψ₀ w)
      (fun w₁ w₂ f ↦ by simp only [map_add, smul_add])
      (fun c w f ↦ by rw [LinearMap.map_smul, smul_comm])
      (fun w f₁ f₂ ↦ add_smul f₁ f₂ (ψ₀ w))
      (fun c w f ↦ smul_assoc c f (ψ₀ w))
  let Φ_lin : LarssonTensorField K n (TauCeti.glIrreducible n mu) α →ₗ[K] V :=
    { toFun := fun t ↦ TensorProduct.lift bilin t.toTensor
      map_add' := fun t₁ t₂ ↦ map_add (TensorProduct.lift bilin) t₁.toTensor t₂.toTensor
      map_smul' := fun c t ↦ LinearMap.map_smul (TensorProduct.lift bilin) c t.toTensor }
  have hΦ_tmul : ∀ (w : TauCeti.glIrreducible n mu) (m : Fin n → ℤ),
      Φ_lin (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)) =
        ⁅wittMonomial (K := K) m, ψ₀ w⁆ := fun w m ↦ by
    change TensorProduct.lift bilin
      (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)).toTensor = _
    rw [LarssonTensorField.toTensor_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      lie_wittMonomial_eq_smul]
  have hΦ_monom : ∀ (r : Fin n → ℤ) (w : TauCeti.glIrreducible n mu) (m : Fin n → ℤ),
      Φ_lin ⁅wittMonomial (K := K) r, LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)⁆ =
        ⁅wittMonomial (K := K) r,
          Φ_lin (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1))⁆ := fun r w m ↦ by
    rw [LarssonTensorField.wittMonomial_lie_tmul, hΦ_tmul, hΦ_tmul,
      wittMonomial_lie_wittMonomial_lie, add_comm m r]
  have hΦ_deriv_zero : ∀ (u : Fin n → K) (r : Fin n → ℤ) (w : TauCeti.glIrreducible n mu),
      ⁅wittSemiDirectDeriv u r, ψ₀ w⁆ =
        (u ⬝ᵥ α) • ⁅wittMonomial (K := K) r, ψ₀ w⁆ +
          ∑ i : Fin n, ∑ j : Fin n,
            (u i * (r j : K)) • ⁅wittMonomial (K := K) r, ψ₀ ⁅Matrix.single j i (1 : K), w⁆⁆ :=
    fun u r w ↦ by
      set v₀ : LieModule.weightSpace V (wittCartanWeight K n α) := baseEquiv w
      have hv₀_val : (v₀ : V) = ψ₀ w := rfl
      have hq₀ : (Submodule.Quotient.mk (v₀ : V) : AugQuotient K n V) = e w := by
        rw [← augQuotEquivWeightSpace_apply α hdir v₀]
        exact (augQuotEquivWeightSpace α hdir).apply_symm_apply (e w)
      let x : augIdealDerivSubalgebra K n 1 le_rfl :=
        ⟨wittDeriv u r - wittDeriv u 0, wittDeriv_sub_mem_augIdealDerivSubalgebra u r⟩
      have hsplit_D : wittSemiDirectDeriv u r = wittSemiDirectDeriv u 0 + wittInr x.1 := by
        rw [wittSemiDirectDeriv_def, wittSemiDirectDeriv_def, ← wittInr_add, add_sub_cancel]
      have hD0 : ⁅wittSemiDirectDeriv u 0, (v₀ : V)⁆ = (u ⬝ᵥ α) • (v₀ : V) := by
        have hmem_H : (0 : K) • wittMonomial 0 + wittSemiDirectDeriv u 0 ∈
            wittSemiDirectCartan K n :=
          mem_wittSemiDirectCartan_iff.mpr ⟨0, u, rfl⟩
        have hwt := (LieModule.mem_weightSpace (wittCartanWeight K n α) (v₀ : V)).mp v₀.2
          ⟨(0 : K) • wittMonomial 0 + wittSemiDirectDeriv u 0, hmem_H⟩
        rw [wittCartanWeight_apply_mk] at hwt
        change ⁅(0 : K) • wittMonomial 0 + wittSemiDirectDeriv u 0, (v₀ : V)⁆ =
          (0 + u ⬝ᵥ α) • (v₀ : V) at hwt
        simpa using hwt
      have hq_act : (Submodule.Quotient.mk ⁅wittSemiDirectDeriv u r, (v₀ : V)⁆ :
          AugQuotient K n V) =
          (u ⬝ᵥ α) • e w + ∑ i : Fin n, ∑ j : Fin n,
            (u i * (r j : K)) • e ⁅Matrix.single j i (1 : K), w⁆ := by
        rw [hsplit_D, add_lie, Submodule.Quotient.mk_add, hD0, Submodule.Quotient.mk_smul, hq₀]
        congr 1
        rw [← lie_mk_augQuotient x (v₀ : V), hq₀, ← augIdealDerivToMatrix_lie_augQuot x (e w),
          augIdealDerivToMatrix_apply_wittDeriv_sub, sum_lie]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_lie]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_lie]
        change (u i * (r j : K)) • ⁅Matrix.single j i (1 : K), e.toLieModuleHom w⁆ =
          (u i * (r j : K)) • e.toLieModuleHom ⁅Matrix.single j i (1 : K), w⁆
        rw [e.map_lie]
      set w_r : LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) :=
        ⟨⁅wittSemiDirectDeriv u r, (v₀ : V)⁆, wittSemiDirectDeriv_lie_mem_weightSpace' v₀.2 u r⟩
      set u_r : LieModule.weightSpace V (wittCartanWeight K n α) :=
        (wittWeightSpaceEquiv (V := V) α r).symm w_r
      have hu_r_shift : ⁅wittMonomial (K := K) r, (u_r : V)⁆ = (w_r : V) := by
        erw [wittWeightSpaceEquiv_symm_apply]
        rw [wittMonomial_lie_wittMonomial_lie, add_neg_cancel, wittMonomial_zero_lie]
      have hq_ur : augQuotEquivWeightSpace α hdir u_r =
          (Submodule.Quotient.mk (w_r : V) : AugQuotient K n V) := by
        rw [augQuotEquivWeightSpace_apply]
        symm
        rw [Submodule.Quotient.eq, ← hu_r_shift, lie_wittMonomial_eq_smul,
          show AddMonoidAlgebra.single r (1 : K) • (u_r : V) - (u_r : V) =
            (AddMonoidAlgebra.single r (1 : K) - 1) • (u_r : V) by rw [sub_smul, one_smul]]
        exact single_sub_one_smul_mem_augActionSubmodule r (u_r : V)
      have hu_r_eq : u_r = (augQuotEquivWeightSpace α hdir).symm
          ((u ⬝ᵥ α) • e w + ∑ i : Fin n, ∑ j : Fin n,
            (u i * (r j : K)) • e ⁅Matrix.single j i (1 : K), w⁆) := by
        rw [← hq_act, ← hq_ur, LinearEquiv.symm_apply_apply]
      have hu_r_val : (u_r : V) = (u ⬝ᵥ α) • ψ₀ w + ∑ i : Fin n, ∑ j : Fin n,
          (u i * (r j : K)) • ψ₀ ⁅Matrix.single j i (1 : K), w⁆ := by
        have hval := congrArg (LieModule.weightSpace V (wittCartanWeight K n α)).subtype hu_r_eq
        simp only [Submodule.coe_subtype, _root_.map_add, _root_.map_sum, _root_.map_smul] at hval
        exact hval
      calc ⁅wittSemiDirectDeriv u r, ψ₀ w⁆
          = (w_r : V) := hv₀_val ▸ rfl
        _ = ⁅wittMonomial (K := K) r, (u_r : V)⁆ := hu_r_shift.symm
        _ = ⁅wittMonomial (K := K) r, (u ⬝ᵥ α) • ψ₀ w + ∑ i : Fin n, ∑ j : Fin n,
              (u i * (r j : K)) • ψ₀ ⁅Matrix.single j i (1 : K), w⁆⁆ := by rw [hu_r_val]
        _ = (u ⬝ᵥ α) • ⁅wittMonomial (K := K) r, ψ₀ w⁆ + ∑ i : Fin n, ∑ j : Fin n,
              (u i * (r j : K)) • ⁅wittMonomial (K := K) r, ψ₀ ⁅Matrix.single j i (1 : K), w⁆⁆ := by
            simp only [lie_add, lie_sum, lie_smul]
  have hΦ_deriv : ∀ (u : Fin n → K) (r : Fin n → ℤ)
      (w : TauCeti.glIrreducible n mu) (m : Fin n → ℤ),
      Φ_lin ⁅wittSemiDirectDeriv u r, LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)⁆ =
        ⁅wittSemiDirectDeriv u r,
          Φ_lin (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1))⁆ := fun u r w m ↦ by
    rw [LarssonTensorField.wittSemiDirectDeriv_lie_tmul, _root_.map_add, _root_.map_smul,
      map_sum, hΦ_tmul, hΦ_tmul]
    simp_rw [map_sum, _root_.map_smul, hΦ_tmul]
    have hleib : ⁅wittSemiDirectDeriv u r, ⁅wittMonomial (K := K) m, ψ₀ w⁆⁆ =
        ⁅⁅wittSemiDirectDeriv u r, wittMonomial (K := K) m⁆, ψ₀ w⁆ +
          ⁅wittMonomial (K := K) m, ⁅wittSemiDirectDeriv u r, ψ₀ w⁆⁆ :=
      leibniz_lie _ _ _
    rw [hleib, lie_wittSemiDirectDeriv_wittMonomial, smul_lie, hΦ_deriv_zero u r w]
    simp only [lie_add, lie_sum, lie_smul, wittMonomial_lie_wittMonomial_lie]
    have hdot : (u ⬝ᵥ fun i ↦ (m i : K) + α i) =
        (u ⬝ᵥ fun i ↦ (m i : K)) + (u ⬝ᵥ α) := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    rw [hdot, add_smul, add_assoc, add_comm r m]
  have hΦ_lie : ∀ (X : wittSemiDirect K n)
      (t : LarssonTensorField K n (TauCeti.glIrreducible n mu) α),
      Φ_lin ⁅X, t⁆ = ⁅X, Φ_lin t⁆ := fun X t ↦ by
    have hX_tmul : ∀ (w : TauCeti.glIrreducible n mu) (m : Fin n → ℤ),
        Φ_lin ⁅X, LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)⁆ =
          ⁅X, Φ_lin (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1))⁆ := fun w m ↦ by
      have hdecompX : X = wittInl X.left + wittInr X.right := by ext <;> simp
      rw [hdecompX, add_lie, add_lie, _root_.map_add]
      congr 1
      · induction X.left using AddMonoidAlgebra.induction_linear with
        | zero => rw [wittInl_zero, zero_lie, _root_.map_zero, zero_lie]
        | add a₁ a₂ ha₁ ha₂ =>
          rw [wittInl_add, add_lie, add_lie, _root_.map_add, ha₁, ha₂]
        | single r c =>
          rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul, smul_lie,
            smul_lie, _root_.map_smul, ← wittMonomial_def, hΦ_monom]
      · rw [eq_sum_smul_wittBasisDeriv_zero X.right]
        have hsum : ∀ F : Finset (Fin n),
            Φ_lin ⁅wittInr (∑ i ∈ F,
                (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0),
              LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1)⁆ =
            ⁅wittInr (∑ i ∈ F,
                (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0),
              Φ_lin (LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1))⁆ := fun F ↦ by
          induction F using Finset.cons_induction with
          | empty => rw [Finset.sum_empty, wittInr_zero, zero_lie, _root_.map_zero, zero_lie]
          | cons i F _ ih =>
            rw [Finset.sum_cons, wittInr_add, add_lie, _root_.map_add, add_lie, ih]
            congr 1
            set g : AddMonoidAlgebra K (Fin n → ℤ) :=
              AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
            induction g using AddMonoidAlgebra.induction_linear with
            | zero => rw [zero_smul, wittInr_zero, zero_lie, _root_.map_zero, zero_lie]
            | add f₁ f₂ hf₁ hf₂ =>
              have hadd : (f₁ + f₂) • wittBasisDeriv (K := K) i 0 =
                  f₁ • wittBasisDeriv i 0 + f₂ • wittBasisDeriv i 0 := add_smul _ _ _
              rw [hadd, wittInr_add, add_lie, _root_.map_add, add_lie, hf₁, hf₂]
            | single r c =>
              have hsingle : (AddMonoidAlgebra.single r c) • wittBasisDeriv (K := K) i 0 =
                  c • wittDeriv (Pi.single i 1) r := by
                rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
                  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
                  single_smul_wittBasisDeriv, add_zero, one_smul, wittBasisDeriv_def]
              rw [hsingle, wittInr_smul, smul_lie, _root_.map_smul, smul_lie,
                ← wittSemiDirectDeriv_def, hΦ_deriv]
        have heq_univ :
            (∑ i : Fin n,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0) =
            ∑ i ∈ Finset.univ,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0 := rfl
        rw [heq_univ]
        exact hsum Finset.univ
    rcases t with ⟨ten⟩
    induction ten using TensorProduct.inductionOn with
    | tmul w f =>
      have hmk : (⟨w ⊗ₜ[K] f⟩ : LarssonTensorField K n (TauCeti.glIrreducible n mu) α) =
          LarssonTensorField.tmul w f := by
        ext; rw [LarssonTensorField.toTensor_tmul]
      rw [hmk]
      induction f using AddMonoidAlgebra.induction_linear with
      | zero =>
        have hz : LarssonTensorField.tmul (α := α) w 0 = 0 := by ext; simp
        rw [hz, lie_zero, _root_.map_zero, lie_zero]
      | add f₁ f₂ hf₁ hf₂ =>
        have ha : LarssonTensorField.tmul (α := α) w (f₁ + f₂) =
            LarssonTensorField.tmul w f₁ + LarssonTensorField.tmul w f₂ := by
          ext; rw [LarssonTensorField.toTensor_tmul, LarssonTensorField.toTensor_add,
            LarssonTensorField.toTensor_tmul, LarssonTensorField.toTensor_tmul,
            TensorProduct.tmul_add]
        rw [ha, lie_add, _root_.map_add, _root_.map_add,
          hf₁ (by ext; rw [LarssonTensorField.toTensor_tmul]),
          hf₂ (by ext; rw [LarssonTensorField.toTensor_tmul]), lie_add]
      | single m c =>
        have hs : LarssonTensorField.tmul (α := α) w (AddMonoidAlgebra.single m c) =
            c • LarssonTensorField.tmul w (AddMonoidAlgebra.single m 1) := by
          ext; rw [LarssonTensorField.toTensor_smul, LarssonTensorField.toTensor_tmul,
            LarssonTensorField.toTensor_tmul, ← TensorProduct.tmul_smul,
            AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hs, lie_smul, _root_.map_smul, _root_.map_smul, lie_smul, hX_tmul]
    | add a b ha hb =>
      change Φ_lin ⁅X, (⟨a⟩ : LarssonTensorField K n (TauCeti.glIrreducible n mu) α) + ⟨b⟩⁆ =
        ⁅X, Φ_lin ((⟨a⟩ : LarssonTensorField K n (TauCeti.glIrreducible n mu) α) + ⟨b⟩)⁆
      rw [lie_add, _root_.map_add, _root_.map_add, lie_add, ha, hb]
  let Φ : LarssonTensorField K n (TauCeti.glIrreducible n mu) α →ₗ⁅K, wittSemiDirect K n⁆ V :=
    { Φ_lin with map_lie' := fun {X t} ↦ hΦ_lie X t }
  have := TauCeti.isIrreducible_glIrreducible (K := K) (N := n) hmu
  have : LieModule.IsIrreducible K (wittSemiDirect K n)
      (LarssonTensorField K n (TauCeti.glIrreducible n mu) α) :=
    LarssonTensorField.isIrreducible_larssonTensorField
  have hΦ_ne : Φ ≠ 0 := by
    intro hzero
    have hgen_ne : TauCeti.glIrreducibleGenerator n mu ≠ 0 := by
      intro hg
      have hspan := TauCeti.lieSpan_glIrreducibleGenerator_eq_top (K := K) (N := n) hmu
      have htop : (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K)
          (TauCeti.glIrreducible n mu)) = ⊥ := by
        rw [← hspan, hg, eq_bot_iff, LieSubmodule.lieSpan_le]
        rintro _ rfl; exact Submodule.zero_mem _
      exact top_ne_bot htop
    have hval : Φ (LarssonTensorField.tmul
        (TauCeti.glIrreducibleGenerator n mu) (AddMonoidAlgebra.single 0 1)) = 0 := by
      rw [hzero]; rfl
    change Φ_lin (LarssonTensorField.tmul _ (AddMonoidAlgebra.single 0 1)) = 0 at hval
    rw [hΦ_tmul, wittMonomial_zero_lie] at hval
    have hψ_inj : Function.Injective ψ₀ :=
      (LieModule.weightSpace V (wittCartanWeight K n α)).subtype_injective.comp baseEquiv.injective
    exact hgen_ne (hψ_inj (hval.trans (_root_.map_zero ψ₀).symm))
  have hker : Φ.ker = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top Φ.ker).resolve_right fun htop ↦
      hΦ_ne (LieModuleHom.ext fun t ↦ LieModuleHom.mem_ker.mp (htop ▸ LieSubmodule.mem_top t))
  have hrange : Φ.range = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top Φ.range).resolve_left fun hbot ↦
      hΦ_ne (LieModuleHom.ext fun t ↦ by
        have hm : Φ t ∈ Φ.range := ⟨t, rfl⟩
        rw [hbot] at hm; exact hm)
  have hbij : Function.Bijective Φ :=
    ⟨(LieModuleHom.ker_eq_bot Φ).mp hker, (LieModuleHom.range_eq_top Φ).mp hrange⟩
  let Φ_equiv : LarssonTensorField K n (TauCeti.glIrreducible n mu) α ≃ₗ⁅K, wittSemiDirect K n⁆ V :=
    { LinearEquiv.ofBijective Φ.toLinearMap hbij with
      map_lie' := fun {X t} ↦ Φ.map_lie X t }
  exact @Exists.intro (Fin n → K)
    (fun mu ↦ TauCeti.IsGlDominantIntegral mu ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n mu) α))
    mu ⟨hmu, ⟨Φ_equiv.symm⟩⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem wittMonomial_ad_weight
    (r : Fin n → ℤ) (x : wittSemiDirectCartan K n) :
    ⁅(x : wittSemiDirect K n), wittMonomial (K := K) r⁆ =
      (wittCartanWeight K n (fun j ↦ (r j : K)) x - wittCartanWeight K n 0 x) •
        wittMonomial (K := K) r := by
  obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp x.2
  have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ x.2⟩ := Subtype.ext hcw.symm
  have hz : ⁅wittMonomial (K := K) (0 : Fin n → ℤ), wittMonomial (K := K) r⁆ = 0 := by
    rw [wittMonomial_def, wittMonomial_def, lie_wittInl]
  rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
    add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add,
    lie_wittSemiDirectDeriv_wittMonomial, zero_add]

omit [CharZero K] [IsAlgClosed K]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V] in
private theorem wittSemiDirect_lie_mem_iSup_weightSpace
    (X : wittSemiDirect K n) (lam : Module.Dual K (wittSemiDirectCartan K n))
    {v : V} (hv : v ∈ LieModule.weightSpace V lam) :
    ⁅X, v⁆ ∈ ⨆ μ : Module.Dual K (wittSemiDirectCartan K n),
      (LieModule.weightSpace V μ).toSubmodule := by
  obtain ⟨S, hS⟩ : ∃ S : Submodule K V, S =
      ⨆ μ : Module.Dual K (wittSemiDirectCartan K n),
        (LieModule.weightSpace V μ).toSubmodule := ⟨_, rfl⟩
  rw [← hS]
  have hmemS : ∀ (μ : Module.Dual K (wittSemiDirectCartan K n)) {u : V},
      u ∈ LieModule.weightSpace V μ → u ∈ S := by
    intro μ u hu
    rw [hS]
    exact Submodule.mem_iSup_of_mem μ hu
  have hsmul_basis : ∀ (i : Fin n) (g : AddMonoidAlgebra K (Fin n → ℤ)),
      ⁅wittInr (g • wittBasisDeriv (K := K) i 0), v⁆ ∈ S := by
    intro i g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, wittInr_zero (K := K) (n := n), zero_lie]; exact S.zero_mem
    | add f₁ f₂ hf₁ hf₂ => rw [add_smul, wittInr_add, add_lie]; exact S.add_mem hf₁ hf₂
    | single r c =>
      have hsc : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, smul_assoc, single_smul_wittBasisDeriv, add_zero, one_smul, wittInr_smul, smul_lie,
        ← wittSemiDirectBasisDeriv_def]
      exact S.smul_mem c (hmemS
        ((wittCartanWeight K n (fun j ↦ (r j : K)) - wittCartanWeight K n 0) + lam)
        (TauCeti.lie_mem_weightSpace_of_mem_weightSpace
          (wittSemiDirectBasisDeriv_ad_weight i r) hv))
  have hdecompX : X = wittInl X.left + wittInr X.right := by ext <;> simp
  rw [hdecompX, add_lie]
  refine S.add_mem ?_ ?_
  · induction X.left using AddMonoidAlgebra.induction_linear with
    | zero => rw [wittInl_zero, zero_lie]; exact S.zero_mem
    | add a₁ a₂ ha₁ ha₂ => rw [wittInl_add, add_lie]; exact S.add_mem ha₁ ha₂
    | single r c =>
      have hsc : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, wittInl_smul, smul_lie, ← wittMonomial_def]
      exact S.smul_mem c (hmemS
        ((wittCartanWeight K n (fun j ↦ (r j : K)) - wittCartanWeight K n 0) + lam)
        (TauCeti.lie_mem_weightSpace_of_mem_weightSpace
          (wittMonomial_ad_weight r) hv))
  · rw [eq_sum_smul_wittBasisDeriv_zero X.right]
    have hsum : ∀ F : Finset (Fin n),
        ⁅wittInr (∑ i ∈ F,
            (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
              X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
              wittBasisDeriv i 0), v⁆ ∈ S := fun F ↦ by
      induction F using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, wittInr_zero (K := K) (n := n), zero_lie]; exact S.zero_mem
      | cons i F _ ih =>
        rw [Finset.sum_cons, wittInr_add, add_lie]
        exact S.add_mem (hsmul_basis i _) ih
    exact hsum Finset.univ

omit [CharZero K] [IsAlgClosed K]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V] in
private theorem iSupIndep_weightSpace_wittSemiDirectCartan :
    iSupIndep (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦
      (LieModule.weightSpace V lam).toSubmodule) := by
  let W : Module.Dual K (wittSemiDirectCartan K n) → Submodule K V := fun lam ↦
    (LieModule.weightSpace V lam).toSubmodule
  have hfin : ∀ (S : Finset (Module.Dual K (wittSemiDirectCartan K n)))
      (lam : Module.Dual K (wittSemiDirectCartan K n)), lam ∉ S →
      ∀ v : V, v ∈ W lam → v ∈ ⨆ μ ∈ S, W μ → v = 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro lam _ v _ hvS
      simpa using hvS
    | cons μ S hμS ih =>
      intro lam hlam v hvlam hvS
      have hμ_ne : μ ≠ lam := fun h ↦ hlam (by simp [h])
      obtain ⟨x, hx⟩ : ∃ x : wittSemiDirectCartan K n, μ x ≠ lam x := by
        by_contra! h
        exact hμ_ne (LinearMap.ext h)
      have hsplit : ⨆ ν ∈ Finset.cons μ S hμS, W ν = W μ ⊔ ⨆ ν ∈ S, W ν := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsplit, Submodule.mem_sup] at hvS
      obtain ⟨w, hw, u, hu, rfl⟩ := hvS
      have hact_w : ⁅x, w⁆ - μ x • w = 0 := by
        have hxw := (LieModule.mem_weightSpace μ w).mp hw x
        rw [hxw, sub_self]
      have hact_u : ⁅x, u⁆ - μ x • u ∈ ⨆ ν ∈ S, W ν := by
        have hinv : ∀ z ∈ ⨆ ν ∈ S, W ν, ⁅x, z⁆ ∈ ⨆ ν ∈ S, W ν := by
          intro z hz
          induction hz using Submodule.iSup_induction' with
          | mem ν z₁ hν =>
            induction hν using Submodule.iSup_induction' with
            | mem hνS z' hz' =>
              have hxz' : ⁅x, z'⁆ = ν x • z' := (LieModule.mem_weightSpace ν z').mp hz' x
              refine Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hνS ?_)
              rw [hxz']
              exact (W ν).smul_mem (ν x) hz'
            | zero => simp
            | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
          | zero => simp
          | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
        exact Submodule.sub_mem _ (hinv u hu) (Submodule.smul_mem _ (μ x) hu)
      have hact_lhs : ⁅x, w + u⁆ - μ x • (w + u) = (lam x - μ x) • (w + u) := by
        have hxl := (LieModule.mem_weightSpace lam (w + u)).mp hvlam x
        rw [hxl, ← sub_smul]
      have hact_rhs : ⁅x, w + u⁆ - μ x • (w + u) = ⁅x, u⁆ - μ x • u := by
        rw [lie_add, smul_add]
        calc (⁅x, w⁆ + ⁅x, u⁆) - (μ x • w + μ x • u)
            = (⁅x, w⁆ - μ x • w) + (⁅x, u⁆ - μ x • u) := by abel
          _ = ⁅x, u⁆ - μ x • u := by rw [hact_w, zero_add]
      have hsmul_mem : (lam x - μ x) • (w + u) ∈ ⨆ ν ∈ S, W ν := by
        rw [← hact_lhs, hact_rhs]
        exact hact_u
      have hzero : (lam x - μ x) • (w + u) = 0 :=
        ih lam (fun h ↦ hlam (Finset.mem_cons_of_mem h)) ((lam x - μ x) • (w + u))
          ((W lam).smul_mem _ hvlam) hsmul_mem
      exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  rw [iSupIndep_def]
  intro lam
  rw [Submodule.disjoint_def]
  intro v hvlam hvrest
  have hrest_eq : (⨆ (μ : Module.Dual K (wittSemiDirectCartan K n)) (_ : μ ≠ lam), W μ) =
      ⨆ (S : {S : Finset (Module.Dual K (wittSemiDirectCartan K n)) // lam ∉ S}),
        ⨆ μ ∈ S.1, W μ := by
    apply le_antisymm
    · refine iSup₂_le fun μ hμ ↦ ?_
      refine le_iSup_of_le ⟨{μ}, by simp [Ne.symm hμ]⟩ ?_
      exact le_iSup₂_of_le μ (by simp) le_rfl
    · refine iSup_le fun S ↦ iSup₂_le fun μ hμS ↦ ?_
      exact le_iSup₂_of_le μ (fun h ↦ S.2 (h ▸ hμS)) le_rfl
  rw [hrest_eq] at hvrest
  have hdir_fin : Directed (· ≤ ·)
      (fun S : {S : Finset (Module.Dual K (wittSemiDirectCartan K n)) // lam ∉ S} ↦
        ⨆ μ ∈ S.1, W μ) := by
    classical
    intro S₁ S₂
    refine ⟨⟨S₁.1 ∪ S₂.1, by simp [S₁.2, S₂.2]⟩, ?_, ?_⟩
    · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_left _ hμ) le_rfl
    · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_right _ hμ) le_rfl
  have : Nonempty {S : Finset (Module.Dual K (wittSemiDirectCartan K n)) // lam ∉ S} :=
    ⟨⟨∅, Finset.notMem_empty lam⟩⟩
  obtain ⟨S, hvS⟩ := (Submodule.mem_iSup_of_directed _ hdir_fin).mp hvrest
  exact hfin S.1 lam S.2 v hvlam hvS

omit [CharZero K] [IsAlgClosed K]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V] in
private theorem wittSemiDirect_weightSpace_isInternal
    [DecidableEq (Module.Dual K (wittSemiDirectCartan K n))]
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K n),
      Nontrivial (LieModule.weightSpace V χ)) :
    DirectSum.IsInternal
      (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦ LieModule.weightSpace V lam) := by
  let W : Module.Dual K (wittSemiDirectCartan K n) → Submodule K V := fun lam ↦
    (LieModule.weightSpace V lam).toSubmodule
  let N : LieSubmodule K (wittSemiDirect K n) V :=
    { toSubmodule := ⨆ lam, W lam
      lie_mem := fun {X v} hv ↦ by
        induction hv using Submodule.iSup_induction' with
        | mem lam w hw => exact wittSemiDirect_lie_mem_iSup_weightSpace X lam hw
        | zero => simp
        | add w₁ w₂ _ _ hw₁ hw₂ => rw [lie_add]; exact Submodule.add_mem _ hw₁ hw₂ }
  obtain ⟨χ, hχ⟩ := hwt
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hw₀N : (w₀ : V) ∈ N := Submodule.mem_iSup_of_mem χ w₀.2
  have hN_top : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun hbot ↦
    Subtype.coe_ne_coe.mpr hw₀ (by rw [hbot] at hw₀N; exact hw₀N)
  have htop : ⨆ lam, W lam = ⊤ := congrArg LieSubmodule.toSubmodule hN_top
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr
    ⟨iSupIndep_weightSpace_wittSemiDirectCartan, htop⟩

/-- **Complete classification of irreducible weight modules over $A \rtimes \mathcal{W}_n$**:
over an algebraically closed field $K$ of characteristic zero, if $V$ is an irreducible
associative-compatible $(A \rtimes \mathcal{W}_n)$-module with at least one nonzero Cartan weight
space and finite-dimensional weight spaces, then there exist $\alpha \in K^n$ and a dominant
integral weight $\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that
$V \simeq F^\alpha(L(\mu))$ as $(A \rtimes \mathcal{W}_n)$-modules. -/
theorem exists_wittCartanWeight_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K n),
      Nontrivial (LieModule.weightSpace V χ))
    (hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      FiniteDimensional K (LieModule.weightSpace V χ)) :
    ∃ (α : Fin n → K) (mu : Fin n → K), TauCeti.IsGlDominantIntegral mu ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n mu) α) := by
  let _ := Classical.decEq (Module.Dual K (wittSemiDirectCartan K n))
  have hdir := wittSemiDirect_weightSpace_isInternal (K := K) (n := n) (V := V) hwt
  obtain ⟨α, hdir_α, _⟩ :=
    exists_wittCartanWeight_isInternal_weightSpace (K := K) (n := n) (V := V) hdir
  obtain ⟨mu, hmu, hequiv⟩ :=
    exists_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField α hdir_α
      (hfin (wittCartanWeight K n α))
  exact ⟨α, mu, hmu, hequiv⟩

end WeightClassification

section Uniqueness

private noncomputable def larssonAugQuotEquiv {K : Type*} {n : ℕ} {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] (α : Fin n → K) :
    M ≃ₗ[K] AugQuotient K n (LarssonTensorField K n M α) := by
  let bilin : M →ₗ[K] AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] M :=
    LinearMap.mk₂ K (fun v f ↦ AddMonoidAlgebra.evalOneAlgHom K n f • v)
      (fun v₁ v₂ f ↦ smul_add _ v₁ v₂)
      (fun c v f ↦ smul_comm _ c v)
      (fun v f₁ f₂ ↦ by rw [_root_.map_add, add_smul])
      (fun c v f ↦ by rw [_root_.map_smul, smul_eq_mul, mul_smul])
  let evalMap : LarssonTensorField K n M α →ₗ[K] M :=
    { toFun := fun t ↦ TensorProduct.lift bilin t.toTensor
      map_add' := fun t₁ t₂ ↦ _root_.map_add (TensorProduct.lift bilin) t₁.toTensor t₂.toTensor
      map_smul' := fun c t ↦ LinearMap.map_smul (TensorProduct.lift bilin) c t.toTensor }
  have heval_tmul : ∀ (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)),
      evalMap (LarssonTensorField.tmul v f) = AddMonoidAlgebra.evalOneAlgHom K n f • v :=
    fun v f ↦ by
      change TensorProduct.lift bilin (LarssonTensorField.tmul v f).toTensor = _
      rw [LarssonTensorField.toTensor_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  have hker : augActionSubmodule K n (LarssonTensorField K n M α) ≤ LinearMap.ker evalMap := by
    rw [augActionSubmodule_le_iff]
    intro r ⟨ten⟩
    change evalMap ((AddMonoidAlgebra.single r (1 : K) - 1) • ⟨ten⟩) = 0
    induction ten using TensorProduct.inductionOn with
    | tmul v f =>
      have hmk : (⟨v ⊗ₜ[K] f⟩ : LarssonTensorField K n M α) = LarssonTensorField.tmul v f := by
        ext; rw [LarssonTensorField.toTensor_tmul]
      rw [hmk, LarssonTensorField.smul_laurent_tmul, heval_tmul, map_mul, map_sub,
        AddMonoidAlgebra.evalOneAlgHom_single, map_one, sub_self, zero_mul, zero_smul]
    | add a b ha hb =>
      have hadd : (⟨a + b⟩ : LarssonTensorField K n M α) = ⟨a⟩ + ⟨b⟩ := rfl
      rw [hadd, smul_add, _root_.map_add, ha, hb, add_zero]
  let invMap : AugQuotient K n (LarssonTensorField K n M α) →ₗ[K] M :=
    Submodule.liftQ (augActionSubmodule K n (LarssonTensorField K n M α)) evalMap hker
  let toMap : M →ₗ[K] AugQuotient K n (LarssonTensorField K n M α) :=
    { toFun := fun v ↦ Submodule.Quotient.mk
        (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single 0 1))
      map_add' := fun v₁ v₂ ↦ by
        have h : LarssonTensorField.tmul (α := α) (v₁ + v₂) (AddMonoidAlgebra.single 0 1) =
            LarssonTensorField.tmul v₁ (AddMonoidAlgebra.single 0 1) +
              LarssonTensorField.tmul v₂ (AddMonoidAlgebra.single 0 1) := by
          ext; simp [TensorProduct.add_tmul]
        rw [h, Submodule.Quotient.mk_add]
      map_smul' := fun c v ↦ by
        have h : LarssonTensorField.tmul (α := α) (c • v) (AddMonoidAlgebra.single 0 1) =
            c • LarssonTensorField.tmul v (AddMonoidAlgebra.single 0 1) := by
          ext; simp [TensorProduct.smul_tmul']
        rw [h, Submodule.Quotient.mk_smul, RingHom.id_apply] }
  refine LinearEquiv.ofLinearMap toMap invMap (LinearMap.ext fun q ↦ ?_) (LinearMap.ext fun v ↦ ?_)
  · induction q using Submodule.Quotient.induction_on with
    | H t =>
      rcases t with ⟨ten⟩
      induction ten using TensorProduct.inductionOn with
      | tmul v f =>
        have hmk : (⟨v ⊗ₜ[K] f⟩ : LarssonTensorField K n M α) = LarssonTensorField.tmul v f := by
          ext; rw [LarssonTensorField.toTensor_tmul]
        rw [hmk]
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          have hz : LarssonTensorField.tmul (α := α) v 0 = 0 := by ext; simp
          rw [hz, Submodule.Quotient.mk_zero, _root_.map_zero, _root_.map_zero]
        | add f₁ f₂ hf₁ hf₂ =>
          have ha : LarssonTensorField.tmul (α := α) v (f₁ + f₂) =
              LarssonTensorField.tmul v f₁ + LarssonTensorField.tmul v f₂ := by
            ext; simp [TensorProduct.tmul_add]
          rw [ha, Submodule.Quotient.mk_add, _root_.map_add, _root_.map_add,
            hf₁ (by ext; rw [LarssonTensorField.toTensor_tmul]),
            hf₂ (by ext; rw [LarssonTensorField.toTensor_tmul])]
        | single m c =>
          have hs : LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m c) =
              c • LarssonTensorField.tmul v (AddMonoidAlgebra.single m 1) := by
            ext; rw [LarssonTensorField.toTensor_smul, LarssonTensorField.toTensor_tmul,
              LarssonTensorField.toTensor_tmul, ← TensorProduct.tmul_smul,
              AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs, Submodule.Quotient.mk_smul, _root_.map_smul, _root_.map_smul]
          congr 1
          change Submodule.Quotient.mk
              (LarssonTensorField.tmul (α := α)
                (evalMap (LarssonTensorField.tmul v (AddMonoidAlgebra.single m 1)))
                (AddMonoidAlgebra.single 0 1)) =
            Submodule.Quotient.mk (LarssonTensorField.tmul v (AddMonoidAlgebra.single m 1))
          rw [heval_tmul, AddMonoidAlgebra.evalOneAlgHom_single, one_smul]
          symm
          rw [Submodule.Quotient.eq]
          have hdiff : LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1) -
              LarssonTensorField.tmul v (AddMonoidAlgebra.single 0 1) =
              (AddMonoidAlgebra.single m (1 : K) - 1) •
                LarssonTensorField.tmul v (AddMonoidAlgebra.single 0 1) := by
            rw [LarssonTensorField.smul_laurent_tmul, sub_mul, one_mul,
              AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
            ext; simp [TensorProduct.tmul_sub]
          rw [hdiff]
          exact single_sub_one_smul_mem_augActionSubmodule m _
      | add a b ha hb =>
        have hadd : (⟨a + b⟩ : LarssonTensorField K n M α) = ⟨a⟩ + ⟨b⟩ := rfl
        rw [hadd, Submodule.Quotient.mk_add, _root_.map_add, _root_.map_add, ha, hb]
  · change evalMap (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single 0 1)) = v
    rw [heval_tmul, AddMonoidAlgebra.evalOneAlgHom_single, one_smul]

private theorem larssonAugQuotEquiv_apply {K : Type*} {n : ℕ} {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] (α : Fin n → K) (v : M) :
    larssonAugQuotEquiv α v =
      Submodule.Quotient.mk (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single 0 1)) :=
  rfl

private theorem mk_larsson_tmul_single_eq {K : Type*} {n : ℕ} {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] (α : Fin n → K) (v : M) (r : Fin n → ℤ) :
    (Submodule.Quotient.mk (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single r 1)) :
        AugQuotient K n (LarssonTensorField K n M α)) =
      Submodule.Quotient.mk (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single 0 1)) := by
  rw [Submodule.Quotient.eq]
  have hdiff : LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single r 1) -
      LarssonTensorField.tmul v (AddMonoidAlgebra.single 0 1) =
      (AddMonoidAlgebra.single r (1 : K) - 1) •
        LarssonTensorField.tmul v (AddMonoidAlgebra.single 0 1) := by
    rw [LarssonTensorField.smul_laurent_tmul, sub_mul, one_mul,
      AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    ext; simp [TensorProduct.tmul_sub]
  rw [hdiff]
  exact single_sub_one_smul_mem_augActionSubmodule r _

private theorem larssonAugQuotEquiv_lie_single {K : Type*} {n : ℕ} {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (α : Fin n → K) (i j : Fin n) (v : M) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := LarssonTensorField K n M α)
    ⁅(⟨wittDeriv (Pi.single i 1) (Pi.single j 1) - wittDeriv (Pi.single i 1) 0,
        wittDeriv_sub_mem_augIdealDerivSubalgebra _ _⟩ :
      augIdealDerivSubalgebra K n 1 le_rfl),
      larssonAugQuotEquiv α v⁆ =
      larssonAugQuotEquiv α ⁅Matrix.single j i (1 : K), v⁆ := by
  have h1 := lie_mk_augQuotient (K := K) (n := n) (V := LarssonTensorField K n M α)
    ⟨wittDeriv (Pi.single i 1) (Pi.single j 1) - wittDeriv (Pi.single i 1) 0,
      wittDeriv_sub_mem_augIdealDerivSubalgebra _ _⟩
    (LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single 0 1))
  dsimp only at h1 ⊢
  rw [larssonAugQuotEquiv_apply, larssonAugQuotEquiv_apply, h1]
  have hsub : wittInr (wittDeriv (K := K) (Pi.single i 1) (Pi.single j 1) -
        wittDeriv (Pi.single i 1) 0) =
      wittSemiDirectDeriv (Pi.single i 1) (Pi.single j 1) -
        wittSemiDirectDeriv (Pi.single i 1) 0 := by
    rw [wittSemiDirectDeriv_def, wittSemiDirectDeriv_def, ← wittInr_sub]
  rw [hsub, sub_lie, LarssonTensorField.wittSemiDirectDeriv_lie_tmul,
    LarssonTensorField.wittSemiDirectDeriv_lie_tmul]
  have hdot : ((Pi.single i (1 : K)) ⬝ᵥ fun k ↦ (((0 : Fin n → ℤ) k : K) + α k)) = α i := by
    simp
  have hsum_ij :
      ∑ i' : Fin n, ∑ j' : Fin n,
        ((Pi.single i (1 : K) : Fin n → K) i' * (((Pi.single j (1 : ℤ) : Fin n → ℤ) j' : ℤ) : K)) •
          LarssonTensorField.tmul (α := α) ⁅Matrix.single j' i' (1 : K), v⁆
            (AddMonoidAlgebra.single (0 + Pi.single j 1) 1) =
      LarssonTensorField.tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆
        (AddMonoidAlgebra.single (0 + Pi.single j 1) 1) := by
    rw [Fintype.sum_eq_single i (fun i' hi' ↦ by simp [Pi.single_eq_of_ne hi']),
      Fintype.sum_eq_single j (fun j' hj' ↦ by simp [Pi.single_eq_of_ne hj'])]
    simp
  have hsum_zero :
      ∑ i' : Fin n, ∑ j' : Fin n,
        ((Pi.single i (1 : K) : Fin n → K) i' * (((0 : Fin n → ℤ) j' : ℤ) : K)) •
          LarssonTensorField.tmul (α := α) ⁅Matrix.single j' i' (1 : K), v⁆
            (AddMonoidAlgebra.single (0 + 0) 1) = 0 := by
    simp
  rw [hdot, hsum_ij, hsum_zero, add_zero, zero_add, Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
    mk_larsson_tmul_single_eq α v (Pi.single j 1),
    mk_larsson_tmul_single_eq α ⁅Matrix.single j i (1 : K), v⁆ (Pi.single j 1)]
  abel

private theorem augActionSubmodule_le_ker_mkQ_comp_equiv
    {K : Type*} {n : ℕ} {V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [LieRingModule (wittSemiDirect K n) V₁] [LieModule K (wittSemiDirect K n) V₁]
    [IsAssociativeWittSemiDirectModule K n V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [LieRingModule (wittSemiDirect K n) V₂] [LieModule K (wittSemiDirect K n) V₂]
    [IsAssociativeWittSemiDirectModule K n V₂]
    (e : V₁ ≃ₗ⁅K,wittSemiDirect K n⁆ V₂) :
    augActionSubmodule K n V₁ ≤
      LinearMap.ker ((augActionSubmodule K n V₂).mkQ.comp e.toLinearMap) := by
  rw [augActionSubmodule_le_iff]
  intro r v
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change e.toLieModuleHom ((AddMonoidAlgebra.single r (1 : K) - 1) • v) ∈
    augActionSubmodule K n V₂
  rw [← IsAssociativeWittSemiDirectModule.wittInl_lie, e.map_lie,
    IsAssociativeWittSemiDirectModule.wittInl_lie]
  exact single_sub_one_smul_mem_augActionSubmodule r (e v)

private noncomputable def augQuotEquivOfLieModuleEquiv
    {K : Type*} {n : ℕ} {V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [LieRingModule (wittSemiDirect K n) V₁] [LieModule K (wittSemiDirect K n) V₁]
    [IsAssociativeWittSemiDirectModule K n V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [LieRingModule (wittSemiDirect K n) V₂] [LieModule K (wittSemiDirect K n) V₂]
    [IsAssociativeWittSemiDirectModule K n V₂]
    (e : V₁ ≃ₗ⁅K,wittSemiDirect K n⁆ V₂) :
    AugQuotient K n V₁ ≃ₗ[K] AugQuotient K n V₂ := by
  let fwd : AugQuotient K n V₁ →ₗ[K] AugQuotient K n V₂ :=
    Submodule.liftQ (augActionSubmodule K n V₁)
      ((augActionSubmodule K n V₂).mkQ.comp e.toLinearMap)
      (augActionSubmodule_le_ker_mkQ_comp_equiv e)
  let bwd : AugQuotient K n V₂ →ₗ[K] AugQuotient K n V₁ :=
    Submodule.liftQ (augActionSubmodule K n V₂)
      ((augActionSubmodule K n V₁).mkQ.comp e.symm.toLinearMap)
      (augActionSubmodule_le_ker_mkQ_comp_equiv e.symm)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun q ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · induction q using Submodule.Quotient.induction_on with
    | H v =>
      change (Submodule.Quotient.mk (e (e.symm v)) : AugQuotient K n V₂) = Submodule.Quotient.mk v
      rw [e.apply_symm_apply]
  · induction q using Submodule.Quotient.induction_on with
    | H v =>
      change (Submodule.Quotient.mk (e.symm (e v)) : AugQuotient K n V₁) = Submodule.Quotient.mk v
      rw [e.symm_apply_apply]

private theorem augQuotEquivOfLieModuleEquiv_lie
    {K : Type*} {n : ℕ} {V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₁]
    [LieRingModule (wittSemiDirect K n) V₁] [LieModule K (wittSemiDirect K n) V₁]
    [IsAssociativeWittSemiDirectModule K n V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V₂]
    [LieRingModule (wittSemiDirect K n) V₂] [LieModule K (wittSemiDirect K n) V₂]
    [IsAssociativeWittSemiDirectModule K n V₂]
    (e : V₁ ≃ₗ⁅K,wittSemiDirect K n⁆ V₂)
    (x : augIdealDerivSubalgebra K n 1 le_rfl) (q : AugQuotient K n V₁) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V₁)
    let _ := instLieRingModuleAugQuotient (K := K) (n := n) (V := V₂)
    augQuotEquivOfLieModuleEquiv e ⁅x, q⁆ = ⁅x, augQuotEquivOfLieModuleEquiv e q⁆ := by
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    have h1 := lie_mk_augQuotient (K := K) (n := n) (V := V₁) x v
    have h2 := lie_mk_augQuotient (K := K) (n := n) (V := V₂) x (e v)
    dsimp only at h1 h2 ⊢
    rw [h1]
    change (Submodule.Quotient.mk (e.toLieModuleHom ⁅wittInr x.1, v⁆) : AugQuotient K n V₂) = _
    rw [e.map_lie]
    exact h2.symm

/-- Any $(A \rtimes \mathcal{W}_n)$-module isomorphism between Larsson tensor field modules
$F^{\alpha_1}(M_1) \simeq F^{\alpha_2}(M_2)$ induces a $\mathfrak{gl}_n(K)$-module isomorphism
$M_1 \simeq M_2$ via the augmentation quotient $V / \mathfrak{m}V$. -/
noncomputable def larssonFiberLieModuleEquiv
    {K : Type*} {n : ℕ} {M₁ M₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₁]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₂]
    {α₁ α₂ : Fin n → K}
    (e : LarssonTensorField K n M₁ α₁ ≃ₗ⁅K,wittSemiDirect K n⁆
      LarssonTensorField K n M₂ α₂) :
    M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂ :=
  let ψ : M₁ ≃ₗ[K] M₂ :=
    (larssonAugQuotEquiv α₁).trans
      ((augQuotEquivOfLieModuleEquiv e).trans (larssonAugQuotEquiv α₂).symm)
  { ψ with
    map_lie' := fun {A v} ↦ by
      change ψ ⁅A, v⁆ = ⁅A, ψ v⁆
      have hA : A = ∑ i : Fin n, ∑ j : Fin n, A j i • Matrix.single j i (1 : K) := by
        ext j₀ i₀
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
        rw [Fintype.sum_eq_single i₀ (fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]),
          Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [hj])]
        simp
      have hsingle : ∀ (i j : Fin n),
          ψ ⁅Matrix.single j i (1 : K), v⁆ = ⁅Matrix.single j i (1 : K), ψ v⁆ := fun i j ↦ by
        let _ := instLieRingModuleAugQuotient (K := K) (n := n)
          (V := LarssonTensorField K n M₁ α₁)
        let _ := instLieRingModuleAugQuotient (K := K) (n := n)
          (V := LarssonTensorField K n M₂ α₂)
        let x : augIdealDerivSubalgebra K n 1 le_rfl :=
          ⟨wittDeriv (Pi.single i 1) (Pi.single j 1) - wittDeriv (Pi.single i 1) 0,
            wittDeriv_sub_mem_augIdealDerivSubalgebra _ _⟩
        have hstep : augQuotEquivOfLieModuleEquiv e (larssonAugQuotEquiv α₁ v) =
            larssonAugQuotEquiv α₂ (ψ v) :=
          ((larssonAugQuotEquiv α₂).apply_symm_apply _).symm
        change (larssonAugQuotEquiv α₂).symm
          (augQuotEquivOfLieModuleEquiv e
            (larssonAugQuotEquiv α₁ ⁅Matrix.single j i (1 : K), v⁆)) =
          ⁅Matrix.single j i (1 : K), ψ v⁆
        rw [← larssonAugQuotEquiv_lie_single α₁ i j v,
          augQuotEquivOfLieModuleEquiv_lie e x (larssonAugQuotEquiv α₁ v), hstep,
          larssonAugQuotEquiv_lie_single α₂ i j (ψ v), LinearEquiv.symm_apply_apply]
      rw [hA, sum_lie, map_sum, sum_lie]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_lie, map_sum, sum_lie]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_lie, _root_.map_smul, smul_lie, hsingle i j] }

/-- Over a field $K$ of characteristic zero, if $\mu_1, \mu_2 \in K^n$ are dominant integral
weights of $\mathfrak{gl}_n(K)$ and $F^{\alpha_1}(L(\mu_1)) \simeq F^{\alpha_2}(L(\mu_2))$ as
$(A \rtimes \mathcal{W}_n)$-modules, then $\mu_1 = \mu_2$. -/
theorem eq_of_isGlDominantIntegral_lieModuleEquiv_larssonTensorField
    {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {α₁ α₂ μ₁ μ₂ : Fin n → K}
    (hμ₁ : TauCeti.IsGlDominantIntegral μ₁) (hμ₂ : TauCeti.IsGlDominantIntegral μ₂)
    (e : LarssonTensorField K n (TauCeti.glIrreducible n μ₁) α₁ ≃ₗ⁅K,wittSemiDirect K n⁆
      LarssonTensorField K n (TauCeti.glIrreducible n μ₂) α₂) :
    μ₁ = μ₂ := by
  have := TauCeti.isIrreducible_glIrreducible (K := K) (N := n) hμ₁
  have eGl := larssonFiberLieModuleEquiv e
  have hv₁ := TauCeti.isGlHighestWeightVector_glIrreducibleGenerator (K := K) (N := n) hμ₁
  have hv₂ := (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator (K := K) (N := n) hμ₂).congr
    eGl.symm
  exact (hv₁.weight_eq_of_isIrreducible hv₂).symm

/-- **Classification with unique highest weight** (for a fixed base shift $\alpha \in K^n$):
over an algebraically closed field $K$ of characteristic zero, if $V$ is an irreducible
associative-compatible $(A \rtimes \mathcal{W}_n)$-module decomposing into finite-dimensional
$\mathbb{Z}^n$-shifted weight spaces $V_{\lambda_{\alpha+m}}$, then there exists a unique dominant
integral weight $\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that $V \simeq F^\alpha(L(\mu))$ as
$(A \rtimes \mathcal{W}_n)$-modules. -/
theorem existsUnique_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField
    {K : Type*} {n : ℕ} {V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
    [IsAssociativeWittSemiDirectModule K n V]
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))))
    (hfin : FiniteDimensional K (LieModule.weightSpace V (wittCartanWeight K n α))) :
    ∃! mu : Fin n → K, TauCeti.IsGlDominantIntegral mu ∧
      Nonempty (V ≃ₗ⁅K,wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n mu) α) := by
  obtain ⟨mu, hmu, ⟨e⟩⟩ :=
    exists_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField α hdir hfin
  refine ⟨mu, ⟨hmu, ⟨e⟩⟩, fun nu ⟨hnu, ⟨e'⟩⟩ ↦ ?_⟩
  exact (eq_of_isGlDominantIntegral_lieModuleEquiv_larssonTensorField hmu hnu
    (e.symm.trans e')).symm

/-- **Complete classification with unique highest weight**: over an algebraically closed field $K$
of characteristic zero, if $V$ is an irreducible associative-compatible
$(A \rtimes \mathcal{W}_n)$-module with at least one nonzero Cartan weight space and
finite-dimensional weight spaces, then there exists a unique dominant integral weight
$\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that $V \simeq F^\alpha(L(\mu))$ as
$(A \rtimes \mathcal{W}_n)$-modules for some $\alpha \in K^n$. -/
theorem existsUnique_isGlDominantIntegral_exists_lieModuleEquiv_larssonTensorField
    {K : Type*} {n : ℕ} {V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
    [IsAssociativeWittSemiDirectModule K n V]
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K n),
      Nontrivial (LieModule.weightSpace V χ))
    (hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      FiniteDimensional K (LieModule.weightSpace V χ)) :
    ∃! mu : Fin n → K, TauCeti.IsGlDominantIntegral mu ∧
      ∃ α : Fin n → K, Nonempty (V ≃ₗ⁅K,wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n mu) α) := by
  obtain ⟨α, mu, hmu, ⟨e⟩⟩ :=
    exists_wittCartanWeight_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField hwt hfin
  refine ⟨mu, ⟨hmu, α, ⟨e⟩⟩, fun nu ⟨hnu, β, ⟨e'⟩⟩ ↦ ?_⟩
  exact (eq_of_isGlDominantIntegral_lieModuleEquiv_larssonTensorField hmu hnu
    (e.symm.trans e')).symm

end Uniqueness

end Derivation
