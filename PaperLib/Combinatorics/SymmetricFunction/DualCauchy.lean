module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Specht.ConjugateTable

import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# The Dual Cauchy Identity and Dual-Basis Kernel Expansions

For two finite alphabets `σ` and `τ`, a commutative semiring `R`, a commutative `R`-algebra `S`, and
evaluation families `u : σ → S` and `v : τ → S`, the ordinary Cauchy identity expands the complete
homogeneous kernel $h_n((u_i v_j)_{(i, j) \in \sigma \times \tau})$ as $\sum_{\lambda \vdash n}
s_\lambda(u) s_\lambda(v)$. This module establishes the dual Cauchy identity and the corresponding
dual-basis reproducing kernel expansions across all classical symmetric-function families:

1. **Product-alphabet elementary expansions and the dual Young rule**:
   - `TauCeti.mk_aeval_esymm_eq_prod_one_add_X` and
     `TauCeti.mk_aeval_esymm_prod_eq_prod_one_add_X` evaluate the elementary generating series
     $\sum_{n \ge 0} e_n(u_i v_j) t^n = \prod_{i \in \sigma} \prod_{j \in \tau} (1 + u_i v_j t)$ in
     `PowerSeries S`, and `TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag` extracts its degree-$n$
     coefficient $\sum_{\alpha} \prod_{i \in \sigma} u_i^{\alpha_i} e_{\alpha_i}(v)$.
   - Iterating the dual Pieri rule `TauCeti.esymm_mul_diagramSchurPoly` via diagram transposition of
     vertical and horizontal strips proves the product expansions
     `TauCeti.prod_esymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly`,
     `TauCeti.prod_esymm_eq_sum_diagramKostkaNumber_smul_schurPoly`, and
     `TauCeti.prod_esymm_eq_sum_coeff_schurPoly_smul_schurPoly`, together with the dual Young rule
     $e_\nu = \sum_{\lambda \vdash n} K_{\lambda', \nu} s_\lambda$
     (`TauCeti.esymmPart_eq_sum_kostkaNumber_smul_schurPoly`) and its monomial coefficient formulas
     `TauCeti.coeff_esymmPart` and `TauCeti.coeff_esymmPart_partWeight`.
2. **The dual Cauchy identity and rectangular vanishing**:
   - `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate` proves
     $\sum_{\lambda \vdash n} s_\lambda(u) s_{\lambda'}(v) = e_n(u_i v_j)$ in degree $n$ (with
     two-alphabet polynomial specialization
     `TauCeti.sum_rename_inl_schurPoly_mul_rename_inr_schurPoly_conjugate`), and
     `TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate` gives the formal power series
     product $\prod_{i \in \sigma} \prod_{j \in \tau} (1 + u_i v_j t)$.
   - `TauCeti.aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_lt`,
     `TauCeti.le_mul_of_parts_card_le_of_conjugate_parts_card_le`, and
     `TauCeti.aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_mul_lt` establish rectangular
     vanishing when $\ell(\lambda) > |\sigma|$, $\ell(\lambda') > |\tau|$, or
     $|\lambda| > |\sigma| \cdot |\tau|$, yielding the finite product identity
     $\prod_{i \in \sigma} \prod_{j \in \tau} (1 + u_i v_j) = \sum_{n=0}^{|\sigma| \cdot |\tau|}
     \sum_{\lambda \vdash n} s_\lambda(u) s_{\lambda'}(v)$ in $S$
     (`TauCeti.prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`).
3. **Dual-basis Cauchy reproducing kernels**:
   - Over every commutative semiring $R$, `TauCeti.sum_aeval_hsymmPart_mul_aeval_msymm` and
     `TauCeti.sum_aeval_esymmPart_mul_aeval_msymm` prove $\sum_{\lambda \vdash n} h_\lambda(u)
     m_\lambda(v) = h_n(u_i v_j)$ and $\sum_{\lambda \vdash n} e_\lambda(u) m_\lambda(v) =
     e_n(u_i v_j)$.
   - Over every commutative $\mathbb{Q}$-algebra $R$, combining Frobenius's formula, row
     orthogonality of symmetric group characters, and the sign-transpose character identity
     `TauCeti.spechtCharValue_conjugate` proves
     $\sum_{\lambda \vdash n} z_\lambda^{-1} p_\lambda(u) p_\lambda(v) = h_n(u_i v_j)$
     (`TauCeti.sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart`) and
     $\sum_{\lambda \vdash n} (-1)^{n - \ell(\lambda)} z_\lambda^{-1} p_\lambda(u) p_\lambda(v) =
     e_n(u_i v_j)$ (`TauCeti.sum_neg_one_pow_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart`).
4. **Concrete two-variable evaluations and non-vacuity witnesses**: explicit evaluations and
   contrast witnesses on $\sigma = \tau = \mathrm{Fin}\,2$ separating active nonzero kernel values
   at degree $n = 2$ from rectangular vanishing at degree $n = 5 > 2 \cdot 2$.

## Main declarations

- `TauCeti.mk_aeval_esymm_eq_prod_one_add_X`, `TauCeti.mk_aeval_esymm_prod_eq_prod_one_add_X`,
  `TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag`: product-alphabet generating series and
  degree-$n$ expansion of elementary symmetric polynomials.
- `TauCeti.prod_esymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly`,
  `TauCeti.prod_esymm_eq_sum_diagramKostkaNumber_smul_schurPoly`,
  `TauCeti.prod_esymm_eq_sum_coeff_schurPoly_smul_schurPoly`,
  `TauCeti.esymmPart_eq_sum_kostkaNumber_smul_schurPoly`,
  `TauCeti.coeff_esymmPart`, `TauCeti.coeff_esymmPart_partWeight`: Schur expansion of products of
  elementary symmetric polynomials, the dual Young rule, and monomial coefficient formulas.
- `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`,
  `TauCeti.sum_rename_inl_schurPoly_mul_rename_inr_schurPoly_conjugate`,
  `TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`,
  `TauCeti.aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_lt`,
  `TauCeti.le_mul_of_parts_card_le_of_conjugate_parts_card_le`,
  `TauCeti.aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_mul_lt`,
  `TauCeti.prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`: the dual Cauchy
  identity in degree $n$, in formal power series, and as a finite rectangular sum in $S$.
- `TauCeti.sum_aeval_hsymmPart_mul_aeval_msymm`,
  `TauCeti.sum_aeval_esymmPart_mul_aeval_msymm`,
  `TauCeti.sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart`,
  `TauCeti.sum_neg_one_pow_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart`: dual-basis Cauchy
  and dual Cauchy reproducing kernels for $(h_\lambda, m_\lambda)$, $(e_\lambda, m_\lambda)$, and
  weighted power sums $(p_\lambda, p_\lambda)$.
- `TauCeti.aeval_one_dual_cauchy_fin_two_deg_two`,
  `TauCeti.exists_dual_cauchy_active_and_vanishing_fin_two`: concrete evaluations and non-vacuity
  witnesses on $\sigma = \tau = \mathrm{Fin}\,2$.
-/

public section

namespace TauCeti

open MvPolynomial Finset
open YoungDiagram (ofPartition card_ofPartition)

/-! ### Product alphabet expansion of elementary symmetric polynomials -/

section ProductAlphabet

/-- **Generating series of elementary symmetric polynomials, evaluated**: for a family `ψ : σ → S`
in a commutative `R`-algebra `S`,
`∑_{n ≥ 0} e_n(ψ) t^n = ∏_{i ∈ σ} (1 + ψ_i t)` in `PowerSeries S`. -/
theorem mk_aeval_esymm_eq_prod_one_add_X {σ R S : Type*} [Fintype σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n ↦ aeval ψ (esymm σ R n)) =
      ∏ i, (1 + PowerSeries.C (ψ i) * PowerSeries.X) := by
  have h := congrArg (PowerSeries.map (aeval ψ).toRingHom) (mk_esymm_eq_prod_one_add_X (σ := σ) R)
  ext d
  have hd := congrArg (PowerSeries.coeff d) h
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_prod, map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    aeval_X] using hd

variable {σ τ R S : Type*} [Fintype σ] [Fintype τ]
  [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- **Product-alphabet generating series of elementary symmetric polynomials**: for families
`u : σ → S` and `v : τ → S` in a commutative `R`-algebra `S`,
`∑_{n ≥ 0} e_n(u_i v_j) t^n = ∏_{i ∈ σ} ∏_{j ∈ τ} (1 + u_i v_j t)` in `PowerSeries S`. -/
theorem mk_aeval_esymm_prod_eq_prod_one_add_X (u : σ → S) (v : τ → S) :
    PowerSeries.mk (fun n ↦ aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n)) =
      ∏ i, ∏ j, (1 + PowerSeries.C (u i * v j) * PowerSeries.X) := by
  rw [mk_aeval_esymm_eq_prod_one_add_X, Fintype.prod_prod_type]

/-- **Product-alphabet expansion of `e_n`**: for families `u : σ → S` and `v : τ → S` in a
commutative `R`-algebra `S` and every `n : ℕ`,
`e_n(u_i v_j) = ∑_{α ∈ finsuppAntidiag univ n} ∏_{i ∈ σ} u_i^{α_i} e_{α_i}(v)`. -/
theorem aeval_esymm_prod_eq_sum_finsuppAntidiag [DecidableEq σ] (u : σ → S) (v : τ → S) (n : ℕ) :
    aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n) =
      ∑ α ∈ finsuppAntidiag univ n,
        ∏ i, u i ^ α i * aeval v (esymm τ R (α i)) := by
  have hscale (i : σ) (m : ℕ) : u i ^ m * aeval v (esymm τ R m) =
      aeval (fun j ↦ u i * v j) (esymm τ R m) := by
    simpa only [aeval_def] using
      ((isHomogeneous_esymm m).eval₂_const_mul (algebraMap R S) v (u i)).symm
  have h : PowerSeries.mk (fun m ↦ aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R m)) =
      ∏ i, PowerSeries.mk fun m ↦ u i ^ m * aeval v (esymm τ R m) := by
    simp only [hscale, mk_aeval_esymm_eq_prod_one_add_X, Fintype.prod_prod_type]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using
    congrArg (PowerSeries.coeff n) h

end ProductAlphabet

/-! ### Products of elementary symmetric polynomials and the dual Young rule -/

section DualYoung

variable {R : Type*} [CommSemiring R]

/-- The weight-refined branching rule on conjugate partitions via vertical strips: bounded
semistandard tableaux of shape `μ'` and weight `c` decompose by erasing the largest letter `k`
along partitions `ν` for which `μ / ν` is a vertical strip of size `c k`. -/
private theorem card_weight_conjugate_eq_sum_partition {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (μ : (n + c (Fin.last k)).Partition) [DecidablePred fun ν : n.Partition ↦
      (ofPartition μ).IsVerticalStrip (ofPartition ν)] :
    Nat.card {T : BoundedSSYT (k + 1) (ofPartition μ.conjugate) //
      ⇑(BoundedSSYT.weight T) = c} =
      ∑ ν : n.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        Nat.card {T : BoundedSSYT k (ofPartition ν.conjugate) //
          ⇑(BoundedSSYT.weight T) = fun i ↦ c i.castSucc} := by
  classical
  rw [BoundedSSYT.card_weight_eq_sum_interlacingShapes]
  symm
  refine sum_bij_ne_zero (fun ν _ _ ↦ ofPartition ν.conjugate) (fun ν hν hne ↦ ?_)
    (fun ν₁ _ _ ν₂ _ _ h ↦ ?_) (fun ξ hξ hne ↦ ?_) fun _ _ _ ↦ rfl
  · refine mem_filter.mpr ⟨YoungDiagram.mem_interlacingShapes.mpr ⟨?_,
      not_lt.mp fun hlt ↦ hne ?_⟩, ?_⟩
    · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate]
      exact YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (mem_filter.mp hν).2
    · have := BoundedSSYT.isEmpty_of_lt_colLen hlt
      exact Nat.card_of_isEmpty
    · rw [card_ofPartition, card_ofPartition]
  · have hc := YoungDiagram.ofPartition_injective h
    have := congrArg Nat.Partition.conjugate hc
    rwa [Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate] at this
  · obtain ⟨hξ, hcard⟩ := mem_filter.mp hξ
    have hn : ξ.card = n := by rw [card_ofPartition] at hcard; omega
    let ν := (ξ.toPartition hn).conjugate
    have hνconj : ν.conjugate = ξ.toPartition hn := Nat.Partition.conjugate_conjugate _
    refine ⟨ν, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩
    · rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
        ← YoungDiagram.ofPartition_conjugate, ← YoungDiagram.ofPartition_conjugate,
        hνconj, YoungDiagram.ofPartition_toPartition]
      exact (YoungDiagram.mem_interlacingShapes.mp hξ).1
    · rwa [hνconj, YoungDiagram.ofPartition_toPartition]
    · rw [hνconj]
      exact YoungDiagram.ofPartition_toPartition hn

/-- Iterating the dual Pieri rule `TauCeti.esymm_mul_diagramSchurPoly` expands a product of
elementary symmetric polynomials in Schur polynomials with conjugate bounded-tableau counts. -/
private theorem prod_esymm_eq_sum_card_smul (N : ℕ) :
    ∀ (k : ℕ) (c : Fin k → ℕ) (n : ℕ), ∑ i, c i = n →
      ∏ i, esymm (Fin N) R (c i) = ∑ μ : n.Partition,
        (Nat.card {T : BoundedSSYT k (ofPartition μ.conjugate) //
          ⇑(BoundedSSYT.weight T) = c} : R) •
          diagramSchurPoly N R (ofPartition μ)
  | 0, c, n, hc => by
    classical
    rw [Fin.sum_univ_zero] at hc
    subst hc
    have hbot : ofPartition (default : Nat.Partition 0) = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hbotc : ofPartition (default : Nat.Partition 0).conjugate = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hcard : Nat.card {T : BoundedSSYT 0
        (ofPartition (default : Nat.Partition 0).conjugate) //
        ⇑(BoundedSSYT.weight T) = c} = 1 := by
      rw [hbotc, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun T T' ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨default, Subsingleton.elim _ _⟩⟩⟩
    rw [Fin.prod_univ_zero, Fintype.sum_unique, hcard, hbot, diagramSchurPoly_bot, Nat.cast_one,
      one_smul]
  | k + 1, c, n, hc => by
    classical
    rw [Fin.sum_univ_castSucc] at hc
    subst hc
    have pieri (ν : (∑ i : Fin k, c i.castSucc).Partition) :
        esymm (Fin N) R (c (Fin.last k)) * diagramSchurPoly N R (ofPartition ν) =
          ∑ μ : (∑ i : Fin k, c i.castSucc + c (Fin.last k)).Partition with
            (ofPartition μ).IsVerticalStrip (ofPartition ν),
            diagramSchurPoly N R (ofPartition μ) := by
      have h := esymm_mul_diagramSchurPoly (R := R) (N := N) (ofPartition ν) (c (Fin.last k))
      rw [card_ofPartition] at h
      convert h
    rw [Fin.prod_univ_castSucc, prod_esymm_eq_sum_card_smul N k _ _ rfl, mul_comm, mul_sum]
    simp_rw [mul_smul_comm, pieri, Finset.smul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [card_weight_conjugate_eq_sum_partition, Nat.cast_sum, sum_smul, sum_filter]

/-- **Product of elementary symmetric polynomials in the Schur basis (`Fin N` alphabet)**:
for `d : Fin k →₀ ℕ` of total degree `n`,
`e_{d_0} ⋯ e_{d_{k-1}} = ∑_{λ ⊢ n} K_{λ', d} s_λ` in `MvPolynomial (Fin N) R`. -/
theorem prod_esymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly {N k n : ℕ} (d : Fin k →₀ ℕ)
    (hd : d.degree = n) :
    ∏ i, esymm (Fin N) R (d i) = ∑ lam : n.Partition,
      (diagramKostkaNumber (ofPartition lam.conjugate) (Finsupp.mapDomain Fin.val d) : R) •
        diagramSchurPoly N R (ofPartition lam) := by
  rw [prod_esymm_eq_sum_card_smul N k d n ((Finsupp.degree_eq_sum d).symm.trans hd)]
  refine sum_congr rfl fun lam _ ↦ ?_
  rw [← BoundedSSYT.card_weight_eq,
    Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ DFunLike.coe_fn_eq)]

/-- **Product of elementary symmetric polynomials in the Schur basis (finite alphabet)**:
for `d : Fin k →₀ ℕ` of total degree `n`,
`∏_{i < k} e_{d_i}(y) = ∑_{λ ⊢ n} K_{λ', d} s_λ(y)` in `MvPolynomial τ R`. -/
theorem prod_esymm_eq_sum_diagramKostkaNumber_smul_schurPoly {τ : Type*} [Fintype τ]
    {k n : ℕ} (d : Fin k →₀ ℕ) (hd : d.degree = n) :
    ∏ i, esymm τ R (d i) = ∑ lam : n.Partition,
      (diagramKostkaNumber (ofPartition lam.conjugate) (Finsupp.mapDomain Fin.val d) : R) •
        schurPoly τ R lam := by
  have h := prod_esymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly (R := R)
    (N := Fintype.card τ) d hd
  apply_fun rename (Fintype.equivFin τ).symm at h
  rw [map_prod, map_sum] at h
  simp only [rename_esymm, map_smul, ← schurPoly_eq_rename] at h
  exact h

/-- **Product of elementary symmetric polynomials indexed by a second finite alphabet**:
for an exponent vector `α : σ →₀ ℕ` of total degree `n`,
`∏_{i ∈ σ} e_{α_i}(y) = ∑_{λ ⊢ n} [x^α](s_{λ'}(x)) • s_λ(y)` in `MvPolynomial τ R`. -/
theorem prod_esymm_eq_sum_coeff_schurPoly_smul_schurPoly {σ : Type*} [Fintype σ]
    (τ : Type*) [Fintype τ] {n : ℕ} {α : σ →₀ ℕ} (hα : α.degree = n) :
    ∏ i, esymm τ R (α i) =
      ∑ lam : n.Partition, (schurPoly σ R lam.conjugate).coeff α • schurPoly τ R lam := by
  let e := Fintype.equivFin σ
  have hdeg : (Finsupp.equivMapDomain e α).degree = n := by
    rw [Finsupp.degree_eq_sum, ← hα, Finsupp.degree_eq_sum]
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
  rw [Fintype.prod_equiv e _ (fun i ↦ esymm τ R (Finsupp.equivMapDomain e α i)) fun i ↦ by simp,
    prod_esymm_eq_sum_diagramKostkaNumber_smul_schurPoly _ hdeg]
  refine sum_congr rfl fun lam _ ↦ ?_
  rw [coeff_schurPoly, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
    Function.comp_def]

/-- **Dual Young's rule**: for a finite alphabet `τ` and a partition `ν` of `n`,
`e_ν = ∑_{λ ⊢ n} K_{λ', ν} s_λ` in `MvPolynomial τ R`. -/
theorem esymmPart_eq_sum_kostkaNumber_smul_schurPoly (τ : Type*) [Fintype τ]
    {n : ℕ} (ν : n.Partition) :
    esymmPart τ R ν =
      ∑ lam : n.Partition, (kostkaNumber lam.conjugate ν : R) • schurPoly τ R lam := by
  set l := (ofPartition ν).rowLens with hl
  have hl_apply (i : Fin l.length) : rowLenWeight l.length (ofPartition ν) i = l[i.1] := by
    rw [rowLenWeight_apply, ← YoungDiagram.getD_rowLens]
    exact List.getD_eq_getElem l 0 i.2
  have hdeg : (rowLenWeight l.length (ofPartition ν)).degree = n := by
    rw [Finsupp.degree_eq_sum]
    simp only [hl_apply]
    refine (Fin.sum_univ_fun_getElem l id).trans ?_
    rw [List.map_id, hl, YoungDiagram.sum_rowLens_eq_card, card_ofPartition]
  have hprod : esymmPart τ R ν = ∏ i, esymm τ R (rowLenWeight l.length (ofPartition ν) i) := by
    simp only [hl_apply]
    rw [Fin.prod_univ_fun_getElem, esymmPart, hl, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
  rw [hprod, prod_esymm_eq_sum_diagramKostkaNumber_smul_schurPoly _ hdeg,
    mapDomain_rowLenWeight (by rw [hl, YoungDiagram.length_rowLens])]
  simp only [kostkaNumber_def]

/-- **Coefficients of `e_ν` as sums of conjugate Kostka products**: the coefficient of `e_ν` at an
exponent `d : τ →₀ ℕ` is `∑_{λ ⊢ n} K_{λ', ν} K_{λ, d}`, dual to `TauCeti.coeff_hsymmPart`. -/
theorem coeff_esymmPart {τ : Type*} [Fintype τ] {n : ℕ} (ν : n.Partition) (d : τ →₀ ℕ) :
    (esymmPart τ R ν).coeff d =
      ∑ lam : n.Partition, (kostkaNumber lam.conjugate ν * diagramKostkaNumber (ofPartition lam)
        (Finsupp.mapDomain (fun x ↦ (Fintype.equivFin τ x : ℕ)) d) : R) := by
  rw [esymmPart_eq_sum_kostkaNumber_smul_schurPoly, coeff_sum]
  exact sum_congr rfl fun lam _ ↦ by rw [coeff_smul, coeff_schurPoly, smul_eq_mul]

/-- **Coefficients of `e_ν` at partitions**: when `(ofPartition ξ).colLen 0 ≤ |τ|`, the coefficient
of `x^ξ` in `e_ν` is `∑_{λ ⊢ n} K_{λ', ν} K_{λ, ξ}` (counting `0-1` matrices with row sums `ν` and
column sums `ξ` via the dual RSK correspondence). -/
theorem coeff_esymmPart_partWeight {τ : Type*} [Fintype τ] {n : ℕ}
    (ν ξ : n.Partition) (h : (ofPartition ξ).colLen 0 ≤ Fintype.card τ) :
    (esymmPart τ R ν).coeff (partWeight τ ξ) =
      ∑ lam : n.Partition, (kostkaNumber lam.conjugate ν * kostkaNumber lam ξ : R) := by
  rw [coeff_esymmPart]
  exact sum_congr rfl fun lam _ ↦ by
    rw [← coeff_schurPoly (R := R) lam, coeff_schurPoly_partWeight lam ξ h]

end DualYoung

/-! ### The dual Cauchy identity -/

/-- **Rectangular size bound for partitions**: if a partition `λ` of `n` has at most `a` parts and
its conjugate `λ'` has at most `b` parts, then `n ≤ a * b`. -/
theorem le_mul_of_parts_card_le_of_conjugate_parts_card_le {n a b : ℕ} (lam : n.Partition)
    (ha : lam.parts.card ≤ a) (hb : lam.conjugate.parts.card ≤ b) :
    n ≤ a * b := by
  have hcol0 : (ofPartition lam).colLen 0 ≤ a := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have hrow0 : (ofPartition lam).rowLen 0 ≤ b := by
    have h := YoungDiagram.colLen_zero_ofPartition lam.conjugate
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose] at h
    omega
  rw [← card_ofPartition lam, YoungDiagram.card_eq_sum_range_rowLen _ hcol0]
  calc ∑ i ∈ range a, (ofPartition lam).rowLen i
      ≤ ∑ i ∈ range a, b := sum_le_sum fun i _ ↦
        ((ofPartition lam).rowLen_anti 0 i i.zero_le).trans hrow0
    _ = a * b := by simp

section DualCauchy

variable {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommSemiring R]

section Algebra

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- **The dual Cauchy identity in degree `n`**: for families `u : σ → S` and `v : τ → S` in a
commutative `R`-algebra `S` and every `n : ℕ`,
`∑_{λ ⊢ n} s_λ(u) s_{λ'}(v) = e_n(u_i v_j)`. -/
theorem sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (u : σ → S) (v : τ → S) (n : ℕ) :
    ∑ lam : n.Partition, aeval u (schurPoly σ R lam) * aeval v (schurPoly τ R lam.conjugate) =
      aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n) := by
  classical
  rw [aeval_esymm_prod_eq_sum_finsuppAntidiag]
  have h (α : σ →₀ ℕ) (hα : α ∈ finsuppAntidiag univ n) :
      ∏ i, u i ^ α i * aeval v (esymm τ R (α i)) = ∑ mu : n.Partition,
        algebraMap R S ((schurPoly σ R mu.conjugate).coeff α) * (∏ i, u i ^ α i) *
          aeval v (schurPoly τ R mu) := by
    rw [prod_mul_distrib, ← map_prod, prod_esymm_eq_sum_coeff_schurPoly_smul_schurPoly τ
      (by rw [Finsupp.degree_eq_sum, (mem_finsuppAntidiag.mp hα).1]),
      map_sum, mul_sum]
    refine sum_congr rfl fun mu _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp only [sum_congr rfl h]
  rw [sum_comm]
  symm
  have hinv : Function.Involutive (Nat.Partition.conjugate (n := n)) :=
    Nat.Partition.conjugate_conjugate
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun mu ↦ ?_
  rw [Function.Involutive.coe_toPerm, Nat.Partition.conjugate_conjugate,
    (isHomogeneous_schurPoly mu.conjugate).aeval_eq_sum_finsuppAntidiag, sum_mul]

end Algebra

/-- **Polynomial specialization of the dual Cauchy identity in degree `n`**: in the two-alphabet
polynomial ring `MvPolynomial (σ ⊕ τ) R`, evaluating `s_λ` on `X ∘ Sum.inl` and `s_{λ'}` on
`X ∘ Sum.inr` gives `e_n((X (Sum.inl i)) * (X (Sum.inr j)))`. -/
theorem sum_rename_inl_schurPoly_mul_rename_inr_schurPoly_conjugate (n : ℕ) :
    ∑ lam : n.Partition,
        rename Sum.inl (schurPoly σ R lam) * rename Sum.inr (schurPoly τ R lam.conjugate) =
      aeval (fun p : σ × τ ↦ (X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ) R) * X (Sum.inr p.2))
        (esymm (σ × τ) R n) := by
  simpa only [rename_eq_aeval, Function.comp_def] using
    sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate
      (R := R) (S := MvPolynomial (σ ⊕ τ) R) (X ∘ Sum.inl) (X ∘ Sum.inr) n

section PowerSeriesAndFiniteProduct

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- **The dual Cauchy identity as a formal power series identity**: in `PowerSeries S`,
`∑_{n ≥ 0} (∑_{λ ⊢ n} s_λ(u) s_{λ'}(v)) t^n = ∏_{i ∈ σ} ∏_{j ∈ τ} (1 + u_i v_j t)`. -/
theorem mk_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (u : σ → S) (v : τ → S) :
    PowerSeries.mk (fun n ↦ ∑ lam : n.Partition,
        aeval u (schurPoly σ R lam) * aeval v (schurPoly τ R lam.conjugate)) =
      ∏ i, ∏ j, (1 + PowerSeries.C (u i * v j) * PowerSeries.X) := by
  simp only [sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate,
    mk_aeval_esymm_prod_eq_prod_one_add_X]

/-- **Rectangular row/column vanishing for conjugate Schur pairs**: whenever `|σ| < ℓ(λ)` or
`|τ| < ℓ(λ')`, the product `s_λ(u) s_{λ'}(v)` vanishes in `S`. -/
theorem aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_lt {n : ℕ} (lam : n.Partition)
    (u : σ → S) (v : τ → S)
    (h : Fintype.card σ < lam.parts.card ∨ Fintype.card τ < lam.conjugate.parts.card) :
    aeval u (schurPoly σ R lam) * aeval v (schurPoly τ R lam.conjugate) = 0 := by
  rcases h with hσ | hτ
  · rw [schurPoly_eq_zero_of_card_lt lam hσ, map_zero, zero_mul]
  · rw [schurPoly_eq_zero_of_card_lt lam.conjugate hτ, map_zero, mul_zero]

/-- **Rectangular degree vanishing for conjugate Schur pairs**: if `|σ| * |τ| < n`, then for every
partition `λ` of `n`, `s_λ(u) s_{λ'}(v)` vanishes in `S`. -/
theorem aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_mul_lt {n : ℕ}
    (hn : Fintype.card σ * Fintype.card τ < n) (lam : n.Partition) (u : σ → S) (v : τ → S) :
    aeval u (schurPoly σ R lam) * aeval v (schurPoly τ R lam.conjugate) = 0 := by
  refine aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_lt lam u v ?_
  by_contra! hle
  exact hn.not_ge (le_mul_of_parts_card_le_of_conjugate_parts_card_le lam hle.1 hle.2)

/-- **Finite product form of the dual Cauchy identity in `S`**:
`∏_{i ∈ σ} ∏_{j ∈ τ} (1 + u_i v_j) = ∑_{n = 0}^{|σ| · |τ|} ∑_{λ ⊢ n} s_λ(u) s_{λ'}(v)`. -/
theorem prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate
    (u : σ → S) (v : τ → S) :
    ∏ i, ∏ j, (1 + u i * v j) =
      ∑ n ∈ range (Fintype.card σ * Fintype.card τ + 1),
        ∑ lam : n.Partition,
          aeval u (schurPoly σ R lam) * aeval v (schurPoly τ R lam.conjugate) := by
  classical
  simp only [sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate]
  rw [← Fintype.prod_prod_type fun p : σ × τ ↦ 1 + u p.1 * v p.2,
    prod_one_add (f := fun p : σ × τ ↦ u p.1 * v p.2), ← Fintype.card_prod]
  symm
  calc ∑ n ∈ range (Fintype.card (σ × τ) + 1),
          aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n)
      = ∑ n ∈ range (Fintype.card (σ × τ) + 1),
          ∑ t ∈ (powerset (univ : Finset (σ × τ))).filter (fun t ↦ #t = n),
            ∏ p ∈ t, u p.1 * v p.2 := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [esymm, map_sum, powersetCard_eq_filter]
        refine sum_congr rfl fun t _ ↦ ?_
        simp [map_prod]
    _ = ∑ t ∈ powerset (univ : Finset (σ × τ)), ∏ p ∈ t, u p.1 * v p.2 := by
        exact sum_fiberwise_of_maps_to
          (fun t _ ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_univ t))) _

end PowerSeriesAndFiniteProduct

end DualCauchy

/-! ### Dual-basis Cauchy reproducing kernels -/

section DualBasisKernels

section SemiringKernels

variable {σ τ R S : Type*} [Fintype σ] [Fintype τ]
  [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- **Complete-homogeneous / monomial Cauchy reproducing kernel**: for families `u : σ → S` and
`v : τ → S` in a commutative `R`-algebra `S` and every `n : ℕ`,
`∑_{λ ⊢ n} h_λ(u) m_λ(v) = h_n(u_i v_j)`. -/
theorem sum_aeval_hsymmPart_mul_aeval_msymm [DecidableEq σ] [DecidableEq τ]
    (u : σ → S) (v : τ → S) (n : ℕ) :
    ∑ lam : n.Partition, aeval u (hsymmPart σ R lam) * aeval v (msymm τ R lam) =
      aeval (fun p : σ × τ ↦ u p.1 * v p.2) (hsymm (σ × τ) R n) := by
  rw [← sum_aeval_schurPoly_mul_aeval_schurPoly u v n]
  have h1 (lam : n.Partition) :
      aeval u (hsymmPart σ R lam) * aeval v (msymm τ R lam) =
        ∑ mu : n.Partition,
          algebraMap R S (kostkaNumber mu lam) * aeval u (schurPoly σ R mu) *
            aeval v (msymm τ R lam) := by
    rw [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ, map_sum, sum_mul]
    refine sum_congr rfl fun mu _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
  have h2 (mu : n.Partition) :
      aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R mu) =
        ∑ lam : n.Partition,
          algebraMap R S (kostkaNumber mu lam) * aeval u (schurPoly σ R mu) *
            aeval v (msymm τ R lam) := by
    rw [schurPoly_eq_sum_kostkaNumber_smul_msymm (σ := τ) R mu, map_sum, mul_sum]
    refine sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp_rw [h1, h2]
  exact sum_comm

/-- **Elementary / monomial dual Cauchy reproducing kernel**: for families `u : σ → S` and
`v : τ → S` in a commutative `R`-algebra `S` and every `n : ℕ`,
`∑_{λ ⊢ n} e_λ(u) m_λ(v) = e_n(u_i v_j)`. -/
theorem sum_aeval_esymmPart_mul_aeval_msymm [DecidableEq τ]
    (u : σ → S) (v : τ → S) (n : ℕ) :
    ∑ lam : n.Partition, aeval u (esymmPart σ R lam) * aeval v (msymm τ R lam) =
      aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n) := by
  rw [← sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate u v n]
  have h1 (lam : n.Partition) :
      aeval u (esymmPart σ R lam) * aeval v (msymm τ R lam) =
        ∑ mu : n.Partition,
          algebraMap R S (kostkaNumber mu.conjugate lam) * aeval u (schurPoly σ R mu) *
            aeval v (msymm τ R lam) := by
    rw [esymmPart_eq_sum_kostkaNumber_smul_schurPoly σ, map_sum, sum_mul]
    refine sum_congr rfl fun mu _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
  have h2 (mu : n.Partition) :
      aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R mu.conjugate) =
        ∑ lam : n.Partition,
          algebraMap R S (kostkaNumber mu.conjugate lam) * aeval u (schurPoly σ R mu) *
            aeval v (msymm τ R lam) := by
    rw [schurPoly_eq_sum_kostkaNumber_smul_msymm (σ := τ) R mu.conjugate, map_sum, mul_sum]
    refine sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp_rw [h1, h2]
  exact sum_comm

end SemiringKernels

section PowerSumKernels

/-- Row orthogonality of `S_n` characters weighted by `z_λ⁻¹` inside any `ℚ`-algebra `R`. -/
private theorem sum_zPart_inv_mul_spechtCharValue {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (mu nu : n.Partition) :
    ∑ lam : n.Partition,
        algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
          ((spechtCharValue mu lam : R) * (spechtCharValue nu lam : R)) =
      if mu = nu then 1 else 0 := by
  have hrat := congrArg (algebraMap ℚ R) (sum_symmetricCharacterTable_mul_div_zPart mu nu)
  rw [map_sum] at hrat
  refine (sum_congr rfl fun lam _ ↦ ?_).trans (hrat.trans ?_)
  · simp only [symmetricCharacterTable_apply, div_eq_inv_mul, map_mul, map_intCast]
  · split_ifs <;> simp

variable {σ τ R S : Type*} [Fintype σ] [Fintype τ]
  [CommRing R] [Algebra ℚ R] [CommSemiring S] [Algebra R S]

/-- **Power-sum Cauchy reproducing kernel**: over a commutative `ℚ`-algebra `R`, for families
`u : σ → S` and `v : τ → S` in a commutative `R`-algebra `S` and every `n : ℕ`,
`∑_{λ ⊢ n} z_λ⁻¹ • (p_λ(u) * p_λ(v)) = h_n(u_i v_j)`. -/
theorem sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart [DecidableEq σ] [DecidableEq τ]
    (u : σ → S) (v : τ → S) (n : ℕ) :
    ∑ lam : n.Partition,
        algebraMap ℚ R (zPart lam : ℚ)⁻¹ •
          (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
      aeval (fun p : σ × τ ↦ u p.1 * v p.2) (hsymm (σ × τ) R n) := by
  classical
  rw [← sum_aeval_schurPoly_mul_aeval_schurPoly u v n]
  have hterm (lam : n.Partition) :
      algebraMap ℚ R (zPart lam : ℚ)⁻¹ •
          (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
        ∑ mu : n.Partition, ∑ nu : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) := by
    rw [psumPart_eq_sum_spechtCharValue_smul_schurPoly R lam,
      psumPart_eq_sum_spechtCharValue_smul_schurPoly R lam,
      map_sum, map_sum, sum_mul, Algebra.smul_def, mul_sum]
    refine sum_congr rfl fun mu _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun nu _ ↦ ?_
    simp only [← Int.cast_smul_eq_zsmul R, Algebra.smul_def, map_mul, AlgHom.commutes]
    ring
  have h1 :
      ∑ lam : n.Partition,
          algebraMap ℚ R (zPart lam : ℚ)⁻¹ •
            (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
        ∑ lam : n.Partition, ∑ mu : n.Partition, ∑ nu : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) :=
    sum_congr rfl fun lam _ ↦ hterm lam
  rw [h1, sum_comm]
  refine sum_congr rfl fun mu _ ↦ ?_
  rw [sum_comm]
  have hnu (nu : n.Partition) :
      ∑ lam : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) =
        if mu = nu then aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu) else 0 := by
    rw [← sum_mul, ← map_sum, sum_zPart_inv_mul_spechtCharValue]
    split_ifs <;> simp
  rw [sum_congr rfl fun nu _ ↦ hnu nu]
  simp

/-- **Signed power-sum dual Cauchy reproducing kernel**: over a commutative `ℚ`-algebra `R`, for
families `u : σ → S` and `v : τ → S` in a commutative `R`-algebra `S` and every `n : ℕ`,
`∑_{λ ⊢ n} ((-1)^{n - ℓ(λ)} * z_λ⁻¹) • (p_λ(u) * p_λ(v)) = e_n(u_i v_j)`. -/
theorem sum_neg_one_pow_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart
    (u : σ → S) (v : τ → S) (n : ℕ) :
    ∑ lam : n.Partition,
        ((-1 : R) ^ (n - lam.parts.card) * algebraMap ℚ R (zPart lam : ℚ)⁻¹) •
          (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
      aeval (fun p : σ × τ ↦ u p.1 * v p.2) (esymm (σ × τ) R n) := by
  classical
  rw [← sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate u v n]
  have hterm (lam : n.Partition) :
      ((-1 : R) ^ (n - lam.parts.card) * algebraMap ℚ R (zPart lam : ℚ)⁻¹) •
          (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
        ∑ mu : n.Partition, ∑ nu : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu.conjugate lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) := by
    rw [psumPart_eq_sum_spechtCharValue_smul_schurPoly R lam,
      psumPart_eq_sum_spechtCharValue_smul_schurPoly R lam,
      map_sum, map_sum, sum_mul, Algebra.smul_def, mul_sum]
    refine sum_congr rfl fun mu _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun nu _ ↦ ?_
    have hconj : (spechtCharValue nu.conjugate lam : R) =
        (-1 : R) ^ (n - lam.parts.card) * (spechtCharValue nu lam : R) := by
      have hle : lam.parts.card ≤ n := lam.card_parts_le
      have hpow : (-1 : R) ^ (n + lam.parts.card) = (-1 : R) ^ (n - lam.parts.card) := by
        rw [show n + lam.parts.card = n - lam.parts.card + 2 * lam.parts.card by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      simp [hpow]
    simp only [← Int.cast_smul_eq_zsmul R, Algebra.smul_def, map_mul, AlgHom.commutes, hconj]
    ring
  have h1 :
      ∑ lam : n.Partition,
          ((-1 : R) ^ (n - lam.parts.card) * algebraMap ℚ R (zPart lam : ℚ)⁻¹) •
            (aeval u (psumPart σ R lam) * aeval v (psumPart τ R lam)) =
        ∑ lam : n.Partition, ∑ mu : n.Partition, ∑ nu : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu.conjugate lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) :=
    sum_congr rfl fun lam _ ↦ hterm lam
  rw [h1, sum_comm]
  refine sum_congr rfl fun mu _ ↦ ?_
  rw [sum_comm]
  have hnu (nu : n.Partition) :
      ∑ lam : n.Partition,
          algebraMap R S (algebraMap ℚ R (zPart lam : ℚ)⁻¹ *
            ((spechtCharValue mu lam : R) * (spechtCharValue nu.conjugate lam : R))) *
            (aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)) =
        if nu = mu.conjugate then
          aeval u (schurPoly σ R mu) * aeval v (schurPoly τ R nu)
        else 0 := by
    rw [← sum_mul, ← map_sum, sum_zPart_inv_mul_spechtCharValue]
    have heq : (mu = nu.conjugate) ↔ (nu = mu.conjugate) :=
      ⟨fun h ↦ by rw [h, Nat.Partition.conjugate_conjugate],
        fun h ↦ by rw [h, Nat.Partition.conjugate_conjugate]⟩
    simp only [heq]
    split_ifs <;> simp
  rw [sum_congr rfl fun nu _ ↦ hnu nu]
  simp

end PowerSumKernels

end DualBasisKernels

/-! ### Concrete evaluations and non-vacuity witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- All-ones evaluation of `e_2` on `Fin 2 × Fin 2` equals `6` (`Nat.choose 4 2 = 6`). -/
private theorem aeval_one_esymm_prod_fin_two_deg_two {R S : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] :
    aeval (fun _ : Fin 2 × Fin 2 ↦ (1 : S)) (esymm (Fin 2 × Fin 2) R 2) = 6 := by
  rw [esymm, map_sum]
  have hcard : #(powersetCard 2 (univ : Finset (Fin 2 × Fin 2))) = 6 := by
    rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
    decide
  have hprod : ∀ t ∈ powersetCard 2 (univ : Finset (Fin 2 × Fin 2)),
      aeval (fun _ : Fin 2 × Fin 2 ↦ (1 : S))
        (∏ p ∈ t, (X p : MvPolynomial (Fin 2 × Fin 2) R)) = 1 := fun t _ ↦ by
    rw [map_prod]
    simp
  rw [sum_congr rfl hprod, sum_const, hcard]
  norm_num

/-- **Explicit degree-`2` dual Cauchy evaluation on `Fin 2 × Fin 2`**: at `u = 1` and `v = 1`,
`∑_{λ ⊢ 2} s_λ(1, 1) s_{λ'}(1, 1) = 6` in every commutative `R`-algebra `S`. -/
@[simp]
theorem aeval_one_dual_cauchy_fin_two_deg_two {R S : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] :
    ∑ lam : Nat.Partition 2,
        aeval (fun _ : Fin 2 ↦ (1 : S)) (schurPoly (Fin 2) R lam) *
          aeval (fun _ : Fin 2 ↦ (1 : S)) (schurPoly (Fin 2) R lam.conjugate) = 6 := by
  rw [sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate]
  simpa only [one_mul] using aeval_one_esymm_prod_fin_two_deg_two (R := R) (S := S)

/-- **Active non-vacuity and rectangular-vanishing witness on `σ = τ = Fin 2` over `ℚ`**:
at degree `n = 2 ≤ 2 * 2`, the dual Cauchy sum, the `(e_λ, m_λ)` kernel, and the signed power-sum
kernel at `u = v = (1, 1)` all evaluate to `6 ≠ 0`, the `(h_λ, m_λ)` and unsigned power-sum
kernels evaluate to `10 ≠ 0`, the full finite product `∏_{i, j < 2} (1 + 1 · 1)` evaluates to
`16`, whereas at degree `n = 5 > 2 * 2` every conjugate Schur pair `s_λ(u) s_{λ'}(v)` vanishes
identically. -/
theorem exists_dual_cauchy_active_and_vanishing_fin_two :
    (let u : Fin 2 → ℚ := fun _ ↦ 1
     let v : Fin 2 → ℚ := fun _ ↦ 1
     (∑ lam : Nat.Partition 2,
        aeval u (schurPoly (Fin 2) ℚ lam) * aeval v (schurPoly (Fin 2) ℚ lam.conjugate) = 6) ∧
     (∑ lam : Nat.Partition 2,
        aeval u (esymmPart (Fin 2) ℚ lam) * aeval v (msymm (Fin 2) ℚ lam) = 6) ∧
     (∑ lam : Nat.Partition 2,
        ((-1 : ℚ) ^ (2 - lam.parts.card) * algebraMap ℚ ℚ (zPart lam : ℚ)⁻¹) •
          (aeval u (psumPart (Fin 2) ℚ lam) * aeval v (psumPart (Fin 2) ℚ lam)) = 6) ∧
     (∑ lam : Nat.Partition 2,
        algebraMap ℚ ℚ (zPart lam : ℚ)⁻¹ •
          (aeval u (psumPart (Fin 2) ℚ lam) * aeval v (psumPart (Fin 2) ℚ lam)) = 10) ∧
     (∑ n ∈ range (Fintype.card (Fin 2) * Fintype.card (Fin 2) + 1),
        ∑ lam : n.Partition,
          aeval u (schurPoly (Fin 2) ℚ lam) * aeval v (schurPoly (Fin 2) ℚ lam.conjugate) = 16)) ∧
    (∀ (u v : Fin 2 → ℚ) (lam : Nat.Partition 5),
      aeval u (schurPoly (Fin 2) ℚ lam) * aeval v (schurPoly (Fin 2) ℚ lam.conjugate) = 0) := by
  refine ⟨?_, fun u v lam ↦ aeval_schurPoly_mul_aeval_schurPoly_conjugate_eq_zero_of_mul_lt
    (by decide : Fintype.card (Fin 2) * Fintype.card (Fin 2) < 5) lam u v⟩
  dsimp only
  have he2 : aeval (fun p : Fin 2 × Fin 2 ↦ (1 : ℚ) * 1) (esymm (Fin 2 × Fin 2) ℚ 2) = 6 := by
    simpa only [one_mul] using aeval_one_esymm_prod_fin_two_deg_two (R := ℚ) (S := ℚ)
  have hh2 : aeval (fun p : Fin 2 × Fin 2 ↦ (1 : ℚ) * 1) (hsymm (Fin 2 × Fin 2) ℚ 2) = 10 := by
    rw [hsymm_eq_sum_piAntidiag, map_sum]
    have hcard : #(piAntidiag (univ : Finset (Fin 2 × Fin 2)) 2) = 10 := by decide
    have hprod : ∀ γ ∈ piAntidiag (univ : Finset (Fin 2 × Fin 2)) 2,
        aeval (fun p : Fin 2 × Fin 2 ↦ (1 : ℚ) * 1)
          (∏ p, (X p : MvPolynomial (Fin 2 × Fin 2) ℚ) ^ γ p) = 1 := fun γ _ ↦ by
      rw [map_prod]
      simp
    rw [sum_congr rfl hprod, sum_const, hcard]
    norm_num
  refine ⟨aeval_one_dual_cauchy_fin_two_deg_two, ?_, ?_, ?_, ?_⟩
  · rw [sum_aeval_esymmPart_mul_aeval_msymm, he2]
  · rw [sum_neg_one_pow_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart, he2]
  · rw [sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart, hh2]
  · rw [← prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate]
    norm_num [Fin.prod_univ_two]

end FinTwoWitnesses

end TauCeti
