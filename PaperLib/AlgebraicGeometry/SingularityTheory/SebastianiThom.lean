/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.MvPowerSeries.Rename

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# Algebraic Sebastiani--Thom Tensor Decompositions

This module proves the algebraic Sebastiani--Thom isomorphism
$M(f) \otimes_k M(g) \simeq_k M(f \boxplus g)$ and Milnor number multiplicativity
$\mu(f \boxplus g) = \mu(f) \cdot \mu(g)$ for disjoint-variable joins $f(x) + g(y)$ in both
multivariate polynomial algebras $k[x_i, y_j]$ (over any commutative ring $k$) and multivariate
formal power series algebras $k\llbracket x_i, y_j \rrbracket$ (over any field $k$ with finite
variable sets and finite Milnor numbers, using the coefficient-slice operator).

## Main declarations

- `MvPolynomial.sebastianiThomJoin`, `MvPolynomial.sebastianiThomAlgEquiv`,
  `MvPolynomial.milnorNumber_sebastianiThomJoin`,
  `MvPolynomial.hasFiniteMilnorNumber_sebastianiThomJoin`: polynomial Sebastiani--Thom join,
  canonical $k$-algebra isomorphism, and Milnor number multiplicativity.
- `MvPowerSeries.sebastianiThomJoin`, `MvPowerSeries.sebastianiThomAlgHom`,
  `MvPowerSeries.sebastianiThomAlgHom_injective`, `MvPowerSeries.sebastianiThomAlgEquiv`,
  `MvPowerSeries.milnorNumber_sebastianiThomJoin`,
  `MvPowerSeries.hasFiniteMilnorNumber_sebastianiThomJoin`: formal power series Sebastiani--Thom
  join, unconditional injectivity via dual coefficient slicing, $k$-algebra isomorphism, and
  Milnor number multiplicativity.
-/

public section

open scoped TensorProduct MvPowerSeries

private lemma length_tensorProduct {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] :
    Module.length k (V ⊗[k] W) = Module.length k V * Module.length k W := by
  let bV := Module.Free.chooseBasis k V
  let bW := Module.Free.chooseBasis k W
  rw [(bV.tensorProduct bW).repr.length_eq, bV.repr.length_eq, bW.repr.length_eq,
    Module.length_finsupp, Module.length_finsupp, Module.length_finsupp, Module.length_eq_one,
    mul_one, mul_one, mul_one, ENat.card_prod]

namespace MvPolynomial

/-- The disjoint-variable Sebastiani--Thom join $(f \boxplus g)(x, y) = f(x) + g(y)$ in
$k[\sigma_1 \sqcup \sigma_2]$. -/
noncomputable def sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) : MvPolynomial (σ₁ ⊕ σ₂) k :=
  rename Sum.inl f + rename Sum.inr g

/-- Definitional unfolding of `MvPolynomial.sebastianiThomJoin`. -/
theorem sebastianiThomJoin_def {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) :
    sebastianiThomJoin f g = rename Sum.inl f + rename Sum.inr g := by rfl

private lemma pderiv_inl_rename_inr {σ₁ σ₂ k : Type*} [CommSemiring k]
    (g : MvPolynomial σ₂ k) (i : σ₁) :
    pderiv (Sum.inl i : σ₁ ⊕ σ₂) (rename Sum.inr g) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Sum.inr g hmem)
  exact Sum.inr_ne_inl hj

private lemma pderiv_inr_rename_inl {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (j : σ₂) :
    pderiv (Sum.inr j : σ₁ ⊕ σ₂) (rename Sum.inl f) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Sum.inl f hmem)
  exact Sum.inl_ne_inr hi

/-- Left-variable partial derivative of a polynomial Sebastiani--Thom join. -/
@[simp] theorem pderiv_inl_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) (i : σ₁) :
    pderiv (Sum.inl i) (sebastianiThomJoin f g) = rename Sum.inl (pderiv i f) := by
  rw [sebastianiThomJoin, map_add, pderiv_rename Sum.inl_injective, pderiv_inl_rename_inr, add_zero]

/-- Right-variable partial derivative of a polynomial Sebastiani--Thom join. -/
@[simp] theorem pderiv_inr_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) (j : σ₂) :
    pderiv (Sum.inr j) (sebastianiThomJoin f g) = rename Sum.inr (pderiv j g) := by
  rw [sebastianiThomJoin, map_add, pderiv_inr_rename_inl, pderiv_rename Sum.inr_injective, zero_add]

/-- **Algebraic Sebastiani--Thom isomorphism (polynomials)**: over any commutative ring $k$,
$[u(x)] \otimes [v(y)] \mapsto [u(x) v(y)]$ defines a canonical $k$-algebra isomorphism
$M_{\mathrm{poly}}(f) \otimes_k M_{\mathrm{poly}}(g) \simeq_k M_{\mathrm{poly}}(f \boxplus g)$. -/
noncomputable def sebastianiThomAlgEquiv {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) :
    MilnorAlgebra f ⊗[k] MilnorAlgebra g ≃ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) := by
  let inlMap : MilnorAlgebra f →ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f
      ((mkMilnor (sebastianiThomJoin f g)).comp (rename Sum.inl)) fun i ↦ by
        change mkMilnor (sebastianiThomJoin f g) (rename Sum.inl (pderiv i f)) = 0
        rw [← pderiv_inl_sebastianiThomJoin f g i]
        exact RingTheory.mkMilnor_derivation _ _ (Sum.inl i)
  let inrMap : MilnorAlgebra g →ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) g
      ((mkMilnor (sebastianiThomJoin f g)).comp (rename Sum.inr)) fun j ↦ by
        change mkMilnor (sebastianiThomJoin f g) (rename Sum.inr (pderiv j g)) = 0
        rw [← pderiv_inr_sebastianiThomJoin f g j]
        exact RingTheory.mkMilnor_derivation _ _ (Sum.inr j)
  let fwd : MilnorAlgebra f ⊗[k] MilnorAlgebra g →ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) :=
    Algebra.TensorProduct.lift inlMap inrMap fun _ _ ↦ Commute.all _ _
  let evalTensor : MvPolynomial (σ₁ ⊕ σ₂) k →ₐ[k] MilnorAlgebra f ⊗[k] MilnorAlgebra g :=
    aeval (Sum.elim (fun i ↦ mkMilnor f (X i) ⊗ₜ[k] (1 : MilnorAlgebra g))
      (fun j ↦ (1 : MilnorAlgebra f) ⊗ₜ[k] mkMilnor g (X j)))
  have heval_inl (u : MvPolynomial σ₁ k) : evalTensor (rename Sum.inl u) = mkMilnor f u ⊗ₜ[k] 1 :=
    AlgHom.congr_fun (by ext i; simp [evalTensor] :
      evalTensor.comp (rename Sum.inl) = Algebra.TensorProduct.includeLeft.comp (mkMilnor f)) u
  have heval_inr (v : MvPolynomial σ₂ k) : evalTensor (rename Sum.inr v) = 1 ⊗ₜ[k] mkMilnor g v :=
    AlgHom.congr_fun (by ext j; simp [evalTensor] :
      evalTensor.comp (rename Sum.inr) = Algebra.TensorProduct.includeRight.comp (mkMilnor g)) v
  let bwd : MilnorAlgebra (sebastianiThomJoin f g) →ₐ[k] MilnorAlgebra f ⊗[k] MilnorAlgebra g :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) (sebastianiThomJoin f g) evalTensor
      fun s ↦ by rcases s with i | j <;> simp [heval_inl, heval_inr]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext x; rcases x with i | j <;> simp [fwd, bwd, evalTensor, inlMap, inrMap]
  · apply Algebra.TensorProduct.ext
    · ext i; simp [fwd, bwd, evalTensor, inlMap]
    · ext j; simp [fwd, bwd, evalTensor, inrMap]

/-- Action of the polynomial Sebastiani--Thom equivalence on pure tensors. -/
@[simp] theorem sebastianiThomAlgEquiv_tmul {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k)
    (u : MvPolynomial σ₁ k) (v : MvPolynomial σ₂ k) :
    sebastianiThomAlgEquiv f g (mkMilnor f u ⊗ₜ[k] mkMilnor g v) =
      mkMilnor (sebastianiThomJoin f g) (rename Sum.inl u * rename Sum.inr v) := by
  simp [sebastianiThomAlgEquiv, ← map_mul]

/-- Action of the inverse polynomial Sebastiani--Thom equivalence on left-variable classes. -/
@[simp] theorem sebastianiThomAlgEquiv_symm_mkMilnor_inl {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) (u : MvPolynomial σ₁ k) :
    (sebastianiThomAlgEquiv f g).symm
      (mkMilnor (sebastianiThomJoin f g) (rename Sum.inl u)) = mkMilnor f u ⊗ₜ[k] 1 :=
  (sebastianiThomAlgEquiv f g).injective (by simpa using (sebastianiThomAlgEquiv_tmul f g u 1).symm)

/-- Action of the inverse polynomial Sebastiani--Thom equivalence on right-variable classes. -/
@[simp] theorem sebastianiThomAlgEquiv_symm_mkMilnor_inr {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) (v : MvPolynomial σ₂ k) :
    (sebastianiThomAlgEquiv f g).symm
      (mkMilnor (sebastianiThomJoin f g) (rename Sum.inr v)) = 1 ⊗ₜ[k] mkMilnor g v :=
  (sebastianiThomAlgEquiv f g).injective (by simpa using (sebastianiThomAlgEquiv_tmul f g 1 v).symm)

/-- **Polynomial Sebastiani--Thom Milnor number multiplicativity**: over a field $k$,
$\mu_{\mathrm{poly}}(f \boxplus g) = \mu_{\mathrm{poly}}(f) \cdot \mu_{\mathrm{poly}}(g)$ in
$\mathbb{N}_\infty$ for all polynomials $f$ and $g$. -/
theorem milnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) :
    milnorNumber (sebastianiThomJoin f g) = milnorNumber f * milnorNumber g := by
  rw [milnorNumber_def, milnorNumber_def, milnorNumber_def,
    ← (sebastianiThomAlgEquiv f g).toLinearEquiv.length_eq, length_tensorProduct]

/-- If $f$ and $g$ have finite polynomial Milnor numbers, then so does $f \boxplus g$. -/
theorem hasFiniteMilnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k]
    {f : MvPolynomial σ₁ k} {g : MvPolynomial σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) :
    HasFiniteMilnorNumber (sebastianiThomJoin f g) := by
  have hmul := milnorNumber_sebastianiThomJoin f g
  rw [hasFiniteMilnorNumber_def] at hf hg ⊢
  rw [hmul]
  exact lt_top_iff_ne_top.mpr (WithTop.mul_ne_top hf.ne hg.ne)

end MvPolynomial

namespace MvPowerSeries

/-- The disjoint-variable Sebastiani--Thom join $(f \boxplus g)(x, y) = f(x) + g(y)$ in
$k\llbracket \sigma_1 \sqcup \sigma_2 \rrbracket$. -/
noncomputable def sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) : MvPowerSeries (σ₁ ⊕ σ₂) k :=
  rename Function.Embedding.inl f + rename Function.Embedding.inr g

/-- Definitional unfolding of `MvPowerSeries.sebastianiThomJoin`. -/
theorem sebastianiThomJoin_def {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) :
    sebastianiThomJoin f g =
      rename Function.Embedding.inl f + rename Function.Embedding.inr g := by rfl

/-- Coercion from polynomials to formal power series preserves Sebastiani--Thom joins. -/
@[simp, norm_cast] theorem coe_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) :
    ((MvPolynomial.sebastianiThomJoin f g : MvPolynomial (σ₁ ⊕ σ₂) k) :
      MvPowerSeries (σ₁ ⊕ σ₂) k) = sebastianiThomJoin (↑f) (↑g) := by
  rw [MvPolynomial.sebastianiThomJoin_def, sebastianiThomJoin_def, MvPolynomial.coe_add]
  exact congrArg₂ (· + ·)
    (rename_coe (R := k) (f := Function.Embedding.inl) f).symm
    (rename_coe (R := k) (f := Function.Embedding.inr) g).symm

private lemma pderiv_rename_emb {σ τ k : Type*} [CommSemiring k] (e : σ ↪ τ) (i : σ)
    (f : MvPowerSeries σ k) :
    pderiv (e i) (rename e f) = rename e (pderiv i f) := by
  classical
  ext d
  by_cases hd : ∃ a : σ →₀ ℕ, Finsupp.embDomain e a = d
  · obtain ⟨a, rfl⟩ := hd
    have hadd : Finsupp.embDomain e a + Finsupp.single (e i) 1 =
        Finsupp.embDomain e (a + Finsupp.single i 1) := by
      rw [Finsupp.embDomain_add, Finsupp.embDomain_single]
    rw [coeff_pderiv, hadd, coeff_embDomain_rename, coeff_embDomain_rename, coeff_pderiv,
      Finsupp.embDomain_apply_self]
  · have hnot1 : ¬ ∃ a : σ →₀ ℕ, Finsupp.mapDomain e a = d := by
      rintro ⟨a, ha⟩; exact hd ⟨a, by rwa [Finsupp.embDomain_eq_mapDomain]⟩
    have hnot2 : ¬ ∃ a : σ →₀ ℕ, Finsupp.mapDomain e a = d + Finsupp.single (e i) 1 := by
      rintro ⟨a, ha⟩
      refine hnot1 ⟨a - Finsupp.single i 1, ?_⟩
      rw [← Finsupp.embDomain_eq_mapDomain] at ha ⊢
      ext t; by_cases ht : t ∈ Set.range e
      · obtain ⟨s, rfl⟩ := ht
        have has := DFunLike.congr_fun ha (e s)
        rw [Finsupp.embDomain_apply_self, Finsupp.add_apply] at has
        rw [Finsupp.embDomain_apply_self, Finsupp.tsub_apply]
        by_cases hsi : s = i
        · subst hsi; simp only [Finsupp.single_eq_same] at has ⊢; omega
        · have hne2 : e s ≠ e i := e.injective.ne hsi
          rw [Finsupp.single_eq_of_ne hne2, add_zero] at has
          rw [Finsupp.single_eq_of_ne hsi, tsub_zero, has]
      · have h0 := DFunLike.congr_fun ha t
        rw [Finsupp.embDomain_of_notMem_range e a t ht, Finsupp.add_apply] at h0
        rw [Finsupp.embDomain_of_notMem_range e _ t ht]
        exact (Nat.eq_zero_of_add_eq_zero_right h0.symm).symm
    rw [coeff_pderiv, coeff_rename_eq_zero _ _ hnot2, zero_mul, coeff_rename_eq_zero _ _ hnot1]

private lemma pderiv_rename_of_notMem_range {σ τ k : Type*} [CommSemiring k] (e : σ ↪ τ)
    {j : τ} (hj : j ∉ Set.range e) (f : MvPowerSeries σ k) :
    pderiv j (rename e f) = 0 := by
  classical
  ext d
  rw [coeff_pderiv, map_zero, coeff_rename_eq_zero_of_apply_ne_zero e f hj (by simp), zero_mul]

/-- Left-variable partial derivative of a formal power series Sebastiani--Thom join. -/
@[simp] theorem pderiv_inl_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) (i : σ₁) :
    pderiv (Sum.inl i) (sebastianiThomJoin f g) = rename Function.Embedding.inl (pderiv i f) := by
  rw [sebastianiThomJoin, map_add]
  have h1 := pderiv_rename_emb (Function.Embedding.inl (α := σ₁) (β := σ₂)) i f
  have h2 : pderiv (Sum.inl i) (rename Function.Embedding.inr g) = 0 :=
    pderiv_rename_of_notMem_range _ (by rintro ⟨j, hj⟩; exact Sum.inr_ne_inl hj) g
  simpa [h2] using h1

/-- Right-variable partial derivative of a formal power series Sebastiani--Thom join. -/
@[simp] theorem pderiv_inr_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) (j : σ₂) :
    pderiv (Sum.inr j) (sebastianiThomJoin f g) = rename Function.Embedding.inr (pderiv j g) := by
  rw [sebastianiThomJoin, map_add]
  have h1 : pderiv (Sum.inr j) (rename Function.Embedding.inl f) = 0 :=
    pderiv_rename_of_notMem_range _ (by rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi) f
  have h2 := pderiv_rename_emb (Function.Embedding.inr (α := σ₁) (β := σ₂)) j g
  simpa [h1] using h2

/-- The canonical $k$-algebra homomorphism $M(f) \otimes_k M(g) \to M(f \boxplus g)$ sending
$[u(x)] \otimes [v(y)] \mapsto [u(x) v(y)]$. -/
noncomputable def sebastianiThomAlgHom {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) :
    MilnorAlgebra f ⊗[k] MilnorAlgebra g →ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) :=
  Algebra.TensorProduct.lift
    (RingTheory.liftMilnor (MvPowerSeries.pderiv (R := k)) f
      ((mkMilnor (sebastianiThomJoin f g)).comp (rename Function.Embedding.inl)) fun i ↦ by
        change mkMilnor (sebastianiThomJoin f g) (rename Function.Embedding.inl (pderiv i f)) = 0
        rw [← pderiv_inl_sebastianiThomJoin f g i]
        exact RingTheory.mkMilnor_derivation _ _ (Sum.inl i))
    (RingTheory.liftMilnor (MvPowerSeries.pderiv (R := k)) g
      ((mkMilnor (sebastianiThomJoin f g)).comp (rename Function.Embedding.inr)) fun j ↦ by
        change mkMilnor (sebastianiThomJoin f g) (rename Function.Embedding.inr (pderiv j g)) = 0
        rw [← pderiv_inr_sebastianiThomJoin f g j]
        exact RingTheory.mkMilnor_derivation _ _ (Sum.inr j))
    fun _ _ ↦ Commute.all _ _

/-- Action of the formal power series Sebastiani--Thom homomorphism on pure tensors. -/
@[simp] theorem sebastianiThomAlgHom_tmul {σ₁ σ₂ k : Type*} [CommRing k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k)
    (u : MvPowerSeries σ₁ k) (v : MvPowerSeries σ₂ k) :
    sebastianiThomAlgHom f g (mkMilnor f u ⊗ₜ[k] mkMilnor g v) =
      mkMilnor (sebastianiThomJoin f g)
        (rename Function.Embedding.inl u * rename Function.Embedding.inr v) := by
  simp [sebastianiThomAlgHom, ← map_mul]

section SliceLemmas
variable {σ₁ σ₂ k : Type*} [CommRing k]

private lemma coeff_sumAlgEquiv_rename_inl (u : MvPowerSeries σ₁ k) (a : σ₁ →₀ ℕ) :
    coeff a (sumAlgEquiv k σ₁ σ₂ (rename Function.Embedding.inl u)) = C (coeff a u) := by
  classical
  let e : σ₁ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inl
  ext b; rw [coeff_coeff_sumAlgEquiv, coeff_C]
  split_ifs with hb
  · subst hb
    have hemb : a.sumElim (0 : σ₂ →₀ ℕ) = Finsupp.embDomain e a := by
      ext s; rcases s with i | j
      · exact (Finsupp.embDomain_apply_self e a i).symm
      · have hnr : Sum.inr j ∉ Set.range e := fun ⟨i, hi⟩ ↦ Sum.inl_ne_inr hi
        simpa using (Finsupp.embDomain_of_notMem_range e a (Sum.inr j) hnr).symm
    rw [hemb]; exact coeff_embDomain_rename e u a
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hb
    exact coeff_rename_eq_zero_of_apply_ne_zero e u (ν := a.sumElim b) (j := Sum.inr j)
      (fun ⟨i, hi⟩ ↦ Sum.inl_ne_inr hi) (by simpa using hj)

private lemma sumAlgEquiv_rename_inr (v : MvPowerSeries σ₂ k) :
    sumAlgEquiv k σ₁ σ₂ (rename Function.Embedding.inr v) = C v := by
  classical
  let e : σ₂ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inr
  ext a b; rw [coeff_coeff_sumAlgEquiv, coeff_C]
  split_ifs with ha
  · subst ha
    have hemb : (0 : σ₁ →₀ ℕ).sumElim b = Finsupp.embDomain e b := by
      ext s; rcases s with i | j
      · have hnr : Sum.inl i ∉ Set.range e := fun ⟨j, hj⟩ ↦ Sum.inr_ne_inl hj
        simpa using (Finsupp.embDomain_of_notMem_range e b (Sum.inl i) hnr).symm
      · exact (Finsupp.embDomain_apply_self e b j).symm
    rw [hemb]; exact coeff_embDomain_rename e v b
  · rw [map_zero]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
    exact coeff_rename_eq_zero_of_apply_ne_zero e v (ν := a.sumElim b) (j := Sum.inl i)
      (fun ⟨j, hj⟩ ↦ Sum.inr_ne_inl hj) (by simpa using hi)

private noncomputable def coeffSlice (g : MvPowerSeries σ₂ k) (ℓ : MilnorAlgebra g →ₗ[k] k) :
    MvPowerSeries (σ₁ ⊕ σ₂) k →ₗ[k] MvPowerSeries σ₁ k where
  toFun w a := ℓ (mkMilnor g (coeff a (sumAlgEquiv k σ₁ σ₂ w)))
  map_add' _ _ := by ext a; change ℓ _ = ℓ _ + ℓ _; simp [map_add]
  map_smul' r w := by
    ext a
    change ℓ (mkMilnor g (coeff a ((sumAlgEquiv k σ₁ σ₂).toAlgHom (r • w)))) = r * ℓ _
    rw [AlgHom.map_smul_of_tower, LinearMap.map_smul_of_tower, AlgHom.map_smul_of_tower,
      LinearMap.map_smul, smul_eq_mul]; rfl

private lemma coeffSlice_mul_rename_inl (g : MvPowerSeries σ₂ k) (ℓ : MilnorAlgebra g →ₗ[k] k)
    (w : MvPowerSeries (σ₁ ⊕ σ₂) k) (u : MvPowerSeries σ₁ k) :
    coeffSlice g ℓ (w * rename Function.Embedding.inl u) = coeffSlice g ℓ w * u := by
  classical
  ext a; rw [coeff_mul]
  change ℓ (mkMilnor g (coeff a (sumAlgEquiv k σ₁ σ₂ (w * rename Function.Embedding.inl u)))) = _
  rw [map_mul (sumAlgEquiv k σ₁ σ₂), coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_sumAlgEquiv_rename_inl, mul_comm _ (C (coeff x.2 u)), ← smul_eq_C_mul,
    AlgHom.map_smul_of_tower, LinearMap.map_smul, smul_eq_mul, mul_comm]; rfl

private lemma coeffSlice_mul_rename_inr_pderiv (g : MvPowerSeries σ₂ k)
    (ℓ : MilnorAlgebra g →ₗ[k] k) (w : MvPowerSeries (σ₁ ⊕ σ₂) k) (j : σ₂) :
    coeffSlice (σ₁ := σ₁) g ℓ (w * rename Function.Embedding.inr (pderiv j g)) = 0 := by
  ext a; rw [map_zero]
  change ℓ (mkMilnor g
    (coeff a (sumAlgEquiv k σ₁ σ₂ (w * rename Function.Embedding.inr (pderiv j g))))) = 0
  rw [map_mul (sumAlgEquiv k σ₁ σ₂), sumAlgEquiv_rename_inr, mul_comm _ (C _), coeff_C_mul,
    map_mul, RingTheory.mkMilnor_derivation (MvPowerSeries.pderiv (R := k)) g j, zero_mul, map_zero]

private lemma coeffSlice_rename_mul_rename (g : MvPowerSeries σ₂ k)
    (ℓ : MilnorAlgebra g →ₗ[k] k) (u : MvPowerSeries σ₁ k) (v : MvPowerSeries σ₂ k) :
    coeffSlice (σ₁ := σ₁) g ℓ (rename Function.Embedding.inl u * rename Function.Embedding.inr v) =
      ℓ (mkMilnor g v) • u := by
  rw [mul_comm, coeffSlice_mul_rename_inl]
  have hc : coeffSlice (σ₁ := σ₁) g ℓ (rename Function.Embedding.inr v) = C (ℓ (mkMilnor g v)) := by
    classical
    ext a; rw [coeff_C]
    change ℓ (mkMilnor g (coeff a (sumAlgEquiv k σ₁ σ₂ (rename Function.Embedding.inr v)))) = _
    rw [sumAlgEquiv_rename_inr, coeff_C]; split_ifs <;> simp
  rw [hc, smul_eq_C_mul]

private lemma coeffSlice_mem_jacobianIdeal (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k)
    (ℓ : MilnorAlgebra g →ₗ[k] k) {z : MvPowerSeries (σ₁ ⊕ σ₂) k}
    (hz : z ∈ jacobianIdeal (sebastianiThomJoin f g)) :
    coeffSlice g ℓ z ∈ jacobianIdeal f := by
  let K : Ideal (MvPowerSeries (σ₁ ⊕ σ₂) k) :=
    { carrier := {x | ∀ w, coeffSlice g ℓ (w * x) ∈ jacobianIdeal f}
      zero_mem' := fun w ↦ by simp
      add_mem' := fun {x y} hx hy w ↦ by rw [mul_add, map_add]; exact add_mem (hx w) (hy w)
      smul_mem' := fun c {x} hx w ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hx (w * c) }
  have hle : jacobianIdeal (sebastianiThomJoin f g) ≤ K := by
    rw [RingTheory.jacobianIdeal_le_iff]
    rintro (i | j) w
    · rw [pderiv_inl_sebastianiThomJoin, coeffSlice_mul_rename_inl]
      exact Ideal.mul_mem_left _ _
        (RingTheory.derivation_mem_jacobianIdeal (MvPowerSeries.pderiv (R := k)) f i)
    · rw [pderiv_inr_sebastianiThomJoin, coeffSlice_mul_rename_inr_pderiv]
      exact (jacobianIdeal f).zero_mem
  simpa using hle hz 1

private noncomputable def descCoeffSlice (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k)
    (ℓ : MilnorAlgebra g →ₗ[k] k) :
    MilnorAlgebra (sebastianiThomJoin f g) →ₗ[k] MilnorAlgebra f :=
  RingTheory.liftMilnorLinear (MvPowerSeries.pderiv (R := k)) (sebastianiThomJoin f g)
    ((mkMilnor f).toLinearMap.comp (coeffSlice g ℓ)) fun z hz ↦ by
      simp [RingTheory.mkMilnor_eq_zero_iff.mpr (coeffSlice_mem_jacobianIdeal f g ℓ hz)]

private lemma descCoeffSlice_sebastianiThomAlgHom_tmul (f : MvPowerSeries σ₁ k)
    (g : MvPowerSeries σ₂ k) (ℓ : MilnorAlgebra g →ₗ[k] k)
    (ξ : MilnorAlgebra f) (η : MilnorAlgebra g) :
    descCoeffSlice f g ℓ (sebastianiThomAlgHom f g (ξ ⊗ₜ[k] η)) = ℓ η • ξ := by
  obtain ⟨u, rfl⟩ := RingTheory.mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) f ξ
  obtain ⟨v, rfl⟩ := RingTheory.mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) g η
  change descCoeffSlice f g ℓ (sebastianiThomAlgHom f g (mkMilnor f u ⊗ₜ[k] mkMilnor g v)) = _
  rw [sebastianiThomAlgHom_tmul]
  dsimp only [descCoeffSlice]
  change RingTheory.liftMilnorLinear (MvPowerSeries.pderiv (R := k)) (sebastianiThomJoin f g) _ _
    (RingTheory.mkMilnor (MvPowerSeries.pderiv (R := k)) (sebastianiThomJoin f g) _) = _
  rw [RingTheory.liftMilnorLinear_mkMilnor, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coeffSlice_rename_mul_rename, AlgHom.map_smul_of_tower]
end SliceLemmas

/-- Over a field $k$, the canonical map $M(f) \otimes_k M(g) \to M(f \boxplus g)$ is injective
without any finiteness hypothesis. -/
theorem sebastianiThomAlgHom_injective {σ₁ σ₂ k : Type*} [Field k]
    (f : MvPowerSeries σ₁ k) (g : MvPowerSeries σ₂ k) :
    Function.Injective (sebastianiThomAlgHom f g) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  change sebastianiThomAlgHom f g z = 0 at hz
  let b := Module.Free.chooseBasis k (MilnorAlgebra g)
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  rw [map_zero]; ext q
  have hlin : (descCoeffSlice f g (b.coord q)).comp (sebastianiThomAlgHom f g).toLinearMap =
      (TensorProduct.rid k (MilnorAlgebra f)).toLinearMap.comp
        ((b.coord q).lTensor (MilnorAlgebra f)) :=
    TensorProduct.ext' fun ξ η ↦ by simp [descCoeffSlice_sebastianiThomAlgHom_tmul]
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, Finsupp.zero_apply]
  simpa [hz] using (LinearMap.congr_fun hlin z).symm

/-- **Algebraic Sebastiani--Thom isomorphism (formal power series)**: over a field $k$ and finite
variable sets $\sigma_1, \sigma_2$, if $\mu(f) < \infty$ and $\mu(g) < \infty$, then
$[u(x)] \otimes [v(y)] \mapsto [u(x) v(y)]$ is a $k$-algebra isomorphism
$M(f) \otimes_k M(g) \simeq_k M(f \boxplus g)$. -/
noncomputable def sebastianiThomAlgEquiv {σ₁ σ₂ k : Type*} [Field k] [Finite σ₁] [Finite σ₂]
    {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) :
    MilnorAlgebra f ⊗[k] MilnorAlgebra g ≃ₐ[k] MilnorAlgebra (sebastianiThomJoin f g) := by
  classical
  let := Fintype.ofFinite σ₁
  let := Fintype.ofFinite σ₂
  refine AlgEquiv.ofBijective (sebastianiThomAlgHom f g) ⟨sebastianiThomAlgHom_injective f g, ?_⟩
  obtain ⟨N₁, _, hN₁⟩ :=
    (RingTheory.milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le
      (MvPowerSeries.pderiv (R := k)) f).mp ((hasFiniteMilnorNumber_def f).mp hf)
  obtain ⟨N₂, _, hN₂⟩ :=
    (RingTheory.milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le
      (MvPowerSeries.pderiv (R := k)) g).mp ((hasFiniteMilnorNumber_def g).mp hg)
  let N := max N₁ N₂
  have hspan_le : Ideal.span (Set.range fun s : σ₁ ⊕ σ₂ ↦
      (X s : MvPowerSeries (σ₁ ⊕ σ₂) k) ^ N) ≤ jacobianIdeal (sebastianiThomJoin f g) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    rintro (i | j)
    · have hXi : (X i : MvPowerSeries σ₁ k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ₁ k) := by
        simp [PaperLib.SingularityTheory.maximalIdeal_eq_ker_constantCoeff]
      have hmem : mkMilnor f (X i ^ N) = 0 := RingTheory.mkMilnor_eq_zero_iff.mpr
        (hN₁ (Ideal.pow_le_pow_right (le_max_left N₁ N₂) (Ideal.pow_mem_pow hXi N)))
      have h1 := sebastianiThomAlgHom_tmul f g (X i ^ N) 1
      rw [hmem, TensorProduct.zero_tmul, map_zero, map_one, mul_one, map_pow, rename_X] at h1
      exact RingTheory.mkMilnor_eq_zero_iff.mp h1.symm
    · have hXj : (X j : MvPowerSeries σ₂ k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ₂ k) := by
        simp [PaperLib.SingularityTheory.maximalIdeal_eq_ker_constantCoeff]
      have hmem : mkMilnor g (X j ^ N) = 0 := RingTheory.mkMilnor_eq_zero_iff.mpr
        (hN₂ (Ideal.pow_le_pow_right (le_max_right N₁ N₂) (Ideal.pow_mem_pow hXj N)))
      have h1 := sebastianiThomAlgHom_tmul f g 1 (X j ^ N)
      rw [hmem, TensorProduct.tmul_zero, map_zero, map_one, one_mul, map_pow, rename_X] at h1
      exact RingTheory.mkMilnor_eq_zero_iff.mp h1.symm
  intro ξ
  obtain ⟨w, rfl⟩ :=
    RingTheory.mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) (sebastianiThomJoin f g) ξ
  have hbox := hspan_le (sub_sum_box_mem_span_X_pow (fun _ : σ₁ ⊕ σ₂ ↦ N) w)
  refine ⟨∑ m : ∀ _ : σ₁ ⊕ σ₂, Fin N,
    coeff (Finsupp.equivFunOnFinite.symm fun s ↦ (m s : ℕ)) w •
      (mkMilnor f (∏ i : σ₁, X i ^ (m (Sum.inl i) : ℕ)) ⊗ₜ[k]
        mkMilnor g (∏ j : σ₂, X j ^ (m (Sum.inr j) : ℕ))), ?_⟩
  rw [eq_comm, ← sub_eq_zero, map_sum]
  have hrhs : (∑ m : ∀ _ : σ₁ ⊕ σ₂, Fin N, sebastianiThomAlgHom f g
      (coeff (Finsupp.equivFunOnFinite.symm fun s ↦ (m s : ℕ)) w •
        (mkMilnor f (∏ i : σ₁, X i ^ (m (Sum.inl i) : ℕ)) ⊗ₜ[k]
          mkMilnor g (∏ j : σ₂, X j ^ (m (Sum.inr j) : ℕ))))) =
      mkMilnor (sebastianiThomJoin f g)
        (∑ m : ∀ _ : σ₁ ⊕ σ₂, Fin N,
          coeff (Finsupp.equivFunOnFinite.symm fun s ↦ (m s : ℕ)) w •
            ∏ s : σ₁ ⊕ σ₂, X s ^ (m s : ℕ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, sebastianiThomAlgHom_tmul]
    congr 1; rw [Fintype.prod_sum_type, map_prod, map_prod]; simp
  rw [hrhs]; change mkMilnor (sebastianiThomJoin f g) w - _ = 0
  rw [← map_sub, RingTheory.mkMilnor_eq_zero_iff]; exact hbox

/-- Action of the formal power series Sebastiani--Thom equivalence on pure tensors. -/
@[simp] theorem sebastianiThomAlgEquiv_tmul {σ₁ σ₂ k : Type*} [Field k] [Finite σ₁] [Finite σ₂]
    {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g)
    (u : MvPowerSeries σ₁ k) (v : MvPowerSeries σ₂ k) :
    sebastianiThomAlgEquiv hf hg (mkMilnor f u ⊗ₜ[k] mkMilnor g v) =
      mkMilnor (sebastianiThomJoin f g)
        (rename Function.Embedding.inl u * rename Function.Embedding.inr v) :=
  sebastianiThomAlgHom_tmul f g u v

/-- Action of the inverse power-series Sebastiani--Thom equivalence on left-variable classes. -/
@[simp] theorem sebastianiThomAlgEquiv_symm_mkMilnor_inl {σ₁ σ₂ k : Type*} [Field k]
    [Finite σ₁] [Finite σ₂] {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) (u : MvPowerSeries σ₁ k) :
    (sebastianiThomAlgEquiv hf hg).symm
      (mkMilnor (sebastianiThomJoin f g) (rename Function.Embedding.inl u)) =
      mkMilnor f u ⊗ₜ[k] 1 :=
  (sebastianiThomAlgEquiv hf hg).injective (by
    simpa using (sebastianiThomAlgEquiv_tmul hf hg u 1).symm)

/-- Action of the inverse power-series Sebastiani--Thom equivalence on right-variable classes. -/
@[simp] theorem sebastianiThomAlgEquiv_symm_mkMilnor_inr {σ₁ σ₂ k : Type*} [Field k]
    [Finite σ₁] [Finite σ₂] {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) (v : MvPowerSeries σ₂ k) :
    (sebastianiThomAlgEquiv hf hg).symm
      (mkMilnor (sebastianiThomJoin f g) (rename Function.Embedding.inr v)) =
      1 ⊗ₜ[k] mkMilnor g v :=
  (sebastianiThomAlgEquiv hf hg).injective (by
    simpa using (sebastianiThomAlgEquiv_tmul hf hg 1 v).symm)

/-- **Formal power series Sebastiani--Thom Milnor number multiplicativity**: over a field $k$ and
finite variable sets $\sigma_1, \sigma_2$, $\mu(f \boxplus g) = \mu(f) \cdot \mu(g)$ whenever
$\mu(f) < \infty$ and $\mu(g) < \infty$. -/
theorem milnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k] [Finite σ₁] [Finite σ₂]
    {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) :
    milnorNumber (sebastianiThomJoin f g) = milnorNumber f * milnorNumber g := by
  rw [milnorNumber_def, milnorNumber_def, milnorNumber_def,
    ← (sebastianiThomAlgEquiv hf hg).toLinearEquiv.length_eq, length_tensorProduct]

/-- Over a field $k$ and finite variable sets $\sigma_1, \sigma_2$, if $f$ and $g$ have finite
formal power series Milnor numbers, then so does $f \boxplus g$. -/
theorem hasFiniteMilnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k]
    [Finite σ₁] [Finite σ₂] {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : HasFiniteMilnorNumber f) (hg : HasFiniteMilnorNumber g) :
    HasFiniteMilnorNumber (sebastianiThomJoin f g) := by
  have hmul := milnorNumber_sebastianiThomJoin hf hg
  rw [hasFiniteMilnorNumber_def] at hf hg ⊢
  rw [hmul]
  exact lt_top_iff_ne_top.mpr (WithTop.mul_ne_top hf.ne hg.ne)

/-- Concrete nontrivial witness over $\mathbb{Q}$: joining $f(x) = x^3$ ($\mu = 2$) and
$g(y) = y^4$ ($\mu = 3$) produces a nontrivial Sebastiani--Thom Milnor algebra of Milnor number
$2 \cdot 3 = 6$ in both $\mathbb{Q}[x \sqcup y]$ and
$\mathbb{Q}\llbracket x \sqcup y \rrbracket$. -/
theorem exists_sebastianiThom_nontrivial_witness :
    ∃ (f : MvPolynomial (Fin 1) ℚ) (g : MvPolynomial (Fin 1) ℚ),
      Nontrivial (MvPolynomial.MilnorAlgebra (MvPolynomial.sebastianiThomJoin f g)) ∧
      MvPolynomial.milnorNumber (MvPolynomial.sebastianiThomJoin f g) = 6 ∧
      milnorNumber (sebastianiThomJoin
        (f : MvPowerSeries (Fin 1) ℚ) (g : MvPowerSeries (Fin 1) ℚ)) = 6 := by
  let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.brieskornPham ![3]
  let g : MvPolynomial (Fin 1) ℚ := MvPolynomial.brieskornPham ![4]
  have hf3 : ∀ i : Fin 1, ((![3] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hg4 : ∀ i : Fin 1, ((![4] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hμf_poly : MvPolynomial.milnorNumber f = 2 := by
    rw [MvPolynomial.milnorNumber_brieskornPham ![3] hf3, Fin.prod_univ_one]; norm_num
  have hμg_poly : MvPolynomial.milnorNumber g = 3 := by
    rw [MvPolynomial.milnorNumber_brieskornPham ![4] hg4, Fin.prod_univ_one]; norm_num
  have hjoin_poly : MvPolynomial.milnorNumber (MvPolynomial.sebastianiThomJoin f g) = 6 := by
    rw [MvPolynomial.milnorNumber_sebastianiThomJoin f g, hμf_poly, hμg_poly]
    norm_num
  have hμf_ps : milnorNumber (f : MvPowerSeries (Fin 1) ℚ) = 2 := by
    rw [coe_brieskornPham, milnorNumber_brieskornPham ![3] hf3, Fin.prod_univ_one]; norm_num
  have hμg_ps : milnorNumber (g : MvPowerSeries (Fin 1) ℚ) = 3 := by
    rw [coe_brieskornPham, milnorNumber_brieskornPham ![4] hg4, Fin.prod_univ_one]; norm_num
  have hf_fin_ps : HasFiniteMilnorNumber (f : MvPowerSeries (Fin 1) ℚ) := by
    rw [hasFiniteMilnorNumber_def, hμf_ps]; exact ENat.natCast_lt_top 2
  have hg_fin_ps : HasFiniteMilnorNumber (g : MvPowerSeries (Fin 1) ℚ) := by
    rw [hasFiniteMilnorNumber_def, hμg_ps]; exact ENat.natCast_lt_top 3
  refine ⟨f, g, ?_, hjoin_poly, ?_⟩
  · refine (Module.length_pos_iff (R := ℚ)).mp ?_
    rw [← MvPolynomial.milnorNumber_def, hjoin_poly]; norm_num
  · rw [milnorNumber_sebastianiThomJoin hf_fin_ps hg_fin_ps, hμf_ps, hμg_ps]; norm_num

end MvPowerSeries
