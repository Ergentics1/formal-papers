module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Pinching

/-!
# Quantum Graph Homomorphisms, Quantum Distance-`k` Colorings, and Pinching Characterizations

This module develops quantum graph homomorphisms, Mančinska–Roberson monotonicity for the Lovász
$\vartheta$-number, quantum colorings, quantum distance-$k$ colorings, and their matrix-pinching
characterizations on top of `PaperLib.Combinatorics.AssociationScheme.LovaszTheta`,
`PaperLib.Combinatorics.SimpleGraph.DistancePower`, and
`PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Pinching`:

1. **Quantum homomorphisms and Mančinska–Roberson monotonicity (`SimpleGraph.IsQuantumHom`)**:
   projective-measurement graph homomorphisms, classical embeddings, isomorphism/subgraph
   functoriality, and `SimpleGraph.IsQuantumHom.lovaszTheta_compl_le` (`ϑ(Gᶜ) ≤ ϑ(Hᶜ)`).
2. **Quantum colorings and distance-`k` quantum colorings**:
   `SimpleGraph.IsQuantumColoring`, `SimpleGraph.IsQuantumColorable`,
   `SimpleGraph.quantumChromaticNumber` ($\chi_q(G)$), `SimpleGraph.IsQuantumDistColoring`,
   `SimpleGraph.IsQuantumDistColorable`, and `SimpleGraph.quantumDistChromaticNumber`
   ($\chi_q^{(k)}(G) = \chi_q(G^{(k)})$), with Lovász lower bounds, classical upper bounds,
   monotonicity, isomorphism invariance, and exact values on $\bot$, $\top$, and `cycleGraph 4`.
3. **Pinching characterizations & witnesses**:
   `SimpleGraph.blockDiagProj`, forward pinching vanishing for `M ⊗ₖ 1`, diagonal invariance,
   power and polynomial pinching theorems (`(A_G^ℓ - diag) ⊗ₖ 1` for `ℓ ≤ k` and
   `(p(A_G) - diag) ⊗ₖ 1` for `deg p ≤ k`), the `k = 1` adjacency corollary, converse pinching
   reconstruction `SimpleGraph.exists_isQuantumDistColoring_of_pinching` and
   `SimpleGraph.exists_isQuantumDistColoring_of_pinching_adjMatrix_pow`, and non-vacuity /
   sharpness witnesses (including `K_2` at `k = 2, ℓ = 2` showing necessity of diagonal
   subtraction).

## Main declarations

- **Quantum homomorphisms**: `SimpleGraph.IsQuantumHom`, `SimpleGraph.isQuantumHom_def`,
  `SimpleGraph.isQuantumHom_iff`, `SimpleGraph.isQuantumHom_iff_adj`,
  `SimpleGraph.IsQuantumHom.of_hom`, `SimpleGraph.IsQuantumHom.congr`,
  `SimpleGraph.IsQuantumHom.mono_left`, `SimpleGraph.IsQuantumHom.mono_right`,
  `SimpleGraph.IsQuantumHom.lovaszTheta_compl_le`.
- **Quantum colorings & distance-`k` quantum colorings**: `SimpleGraph.IsQuantumColoring`,
  `SimpleGraph.isQuantumColoring_def`, `SimpleGraph.isQuantumColoring_iff`,
  `SimpleGraph.isQuantumColoring_iff_isQuantumHom_top`, `SimpleGraph.IsQuantumColoring.of_coloring`,
  `SimpleGraph.IsQuantumColoring.congr`, `SimpleGraph.IsQuantumColoring.mono`,
  `SimpleGraph.IsQuantumColoring.anti`, `SimpleGraph.IsQuantumColoring.comap`,
  `SimpleGraph.IsQuantumColorable`, `SimpleGraph.isQuantumColorable_def`,
  `SimpleGraph.isQuantumColorable_iff_exists_isQuantumHom_top`,
  `SimpleGraph.Colorable.isQuantumColorable`, `SimpleGraph.isQuantumColorable_of_isEmpty`,
  `SimpleGraph.isQuantumColorable_zero_iff`, `SimpleGraph.isQuantumColorable_one_iff`,
  `SimpleGraph.IsQuantumColorable.mono`, `SimpleGraph.IsQuantumColorable.of_hom`,
  `SimpleGraph.IsQuantumColorable.congr`, `SimpleGraph.IsQuantumColorable.lovaszTheta_compl_le`,
  `SimpleGraph.quantumChromaticNumber`, `SimpleGraph.quantumChromaticNumber_def`,
  `SimpleGraph.isQuantumColorable_quantumChromaticNumber`,
  `SimpleGraph.quantumChromaticNumber_le_of_isQuantumColorable`,
  `SimpleGraph.quantumChromaticNumber_le_iff`,
  `SimpleGraph.quantumChromaticNumber_le_chromaticNumber_toNat`,
  `SimpleGraph.cast_quantumChromaticNumber_le_chromaticNumber`,
  `SimpleGraph.lovaszTheta_compl_le_quantumChromaticNumber`,
  `SimpleGraph.quantumChromaticNumber_mono_of_hom`, `SimpleGraph.quantumChromaticNumber_congr`,
  `SimpleGraph.quantumChromaticNumber_of_isEmpty`, `SimpleGraph.quantumChromaticNumber_bot`,
  `SimpleGraph.quantumChromaticNumber_top`, `SimpleGraph.quantumChromaticNumber_cycleGraph_four`,
  `SimpleGraph.IsQuantumDistColoring`, `SimpleGraph.isQuantumDistColoring_def`,
  `SimpleGraph.isQuantumDistColoring_iff`, `SimpleGraph.isQuantumDistColoring_one_iff`,
  `SimpleGraph.isQuantumDistColoring_zero_iff`, `SimpleGraph.IsQuantumDistColoring.anti`,
  `SimpleGraph.IsQuantumDistColoring.anti_graph`, `SimpleGraph.IsQuantumDistColoring.of_coloring`,
  `SimpleGraph.IsQuantumDistColorable`, `SimpleGraph.isQuantumDistColorable_def`,
  `SimpleGraph.isQuantumDistColorable_one_iff`, `SimpleGraph.quantumDistChromaticNumber`,
  `SimpleGraph.quantumDistChromaticNumber_def`, `SimpleGraph.quantumDistChromaticNumber_one`,
  `SimpleGraph.quantumDistChromaticNumber_zero`,
  `SimpleGraph.quantumDistChromaticNumber_le_distChromaticNumber`,
  `SimpleGraph.cast_quantumDistChromaticNumber_le_chromaticNumber`,
  `SimpleGraph.lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber`,
  `SimpleGraph.quantumDistChromaticNumber_congr`, `SimpleGraph.quantumDistChromaticNumber_mono`,
  `SimpleGraph.quantumDistChromaticNumber_mono_graph`.
- **Pinching characterizations & witnesses**: `SimpleGraph.blockDiagProj`,
  `SimpleGraph.blockDiagProj_def`, `SimpleGraph.blockDiagProj_apply`,
  `SimpleGraph.blockDiagProj_eq_sum_single_kronecker`,
  `SimpleGraph.IsQuantumDistColoring.isStarProjection_blockDiagProj`,
  `SimpleGraph.IsQuantumDistColoring.sum_blockDiagProj_eq_one`,
  `SimpleGraph.IsQuantumDistColoring.pinching_kronecker_one_eq_zero`,
  `SimpleGraph.IsQuantumDistColoring.pinching_diagonal_kronecker_one`,
  `SimpleGraph.IsQuantumDistColoring.pinching_adjMatrix_pow_sub_diag_eq_zero`,
  `SimpleGraph.IsQuantumDistColoring.pinching_aeval_adjMatrix_sub_diag_eq_zero`,
  `SimpleGraph.IsQuantumColoring.pinching_adjMatrix_kronecker_one`,
  `SimpleGraph.exists_isQuantumDistColoring_of_pinching`,
  `SimpleGraph.exists_isQuantumDistColoring_of_pinching_adjMatrix_pow`,
  `SimpleGraph.exists_quantumDistColoring_two_top_fin_two_pinching_adjMatrix_sq_ne_zero`,
  `SimpleGraph.not_isQuantumColorable_one_top_fin_two`,
  `SimpleGraph.quantumDistChromaticNumber_cycleGraph_four_two`.
-/

@[expose] public section

open scoped Finset Kronecker Matrix Matrix.Norms.Frobenius Polynomial

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### 1. Quantum Graph Homomorphisms and Mančinska–Roberson Monotonicity -/

section QuantumHom

variable {V W V' W' : Type*}

/-- A **`d`-dimensional quantum homomorphism** (`G →_q H`) from `G` to `H` (`[Fintype W]`):
a vertex-indexed family of complete orthogonal projection-valued measurements `P v : W → M_d(ℂ)`
(`d > 0`) such that projections at equal vertices with distinct outputs, or at `G`-adjacent vertices
with non-`H`-adjacent outputs, are orthogonal (`P v₁ w₁ * P v₂ w₂ = 0`). -/
def IsQuantumHom (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] (d : ℕ)
    (P : V → W → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ (∀ v w, IsStarProjection (P v w)) ∧ (∀ v, ∑ w : W, P v w = 1) ∧
    ∀ v₁ v₂ w₁ w₂, (v₁ = v₂ ∧ w₁ ≠ w₂) ∨ (G.Adj v₁ v₂ ∧ ¬ H.Adj w₁ w₂) →
      P v₁ w₁ * P v₂ w₂ = 0

/-- Definitional unfolding of `SimpleGraph.IsQuantumHom`. -/
theorem isQuantumHom_def (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] (d : ℕ)
    (P : V → W → Matrix (Fin d) (Fin d) ℂ) :
    G.IsQuantumHom H d P =
      (0 < d ∧ (∀ v w, IsStarProjection (P v w)) ∧ (∀ v, ∑ w : W, P v w = 1) ∧
        ∀ v₁ v₂ w₁ w₂, (v₁ = v₂ ∧ w₁ ≠ w₂) ∨ (G.Adj v₁ v₂ ∧ ¬ H.Adj w₁ w₂) →
          P v₁ w₁ * P v₂ w₂ = 0) :=
  rfl

/-- Characterization of `SimpleGraph.IsQuantumHom`. -/
theorem isQuantumHom_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumHom H d P ↔
      0 < d ∧ (∀ v w, IsStarProjection (P v w)) ∧ (∀ v, ∑ w : W, P v w = 1) ∧
        ∀ v₁ v₂ w₁ w₂, (v₁ = v₂ ∧ w₁ ≠ w₂) ∨ (G.Adj v₁ v₂ ∧ ¬ H.Adj w₁ w₂) →
          P v₁ w₁ * P v₂ w₂ = 0 :=
  Iff.rfl

/-- Simplified characterization of `SimpleGraph.IsQuantumHom`: orthogonality on `(v₁ = v₂, w₁ ≠ w₂)`
follows automatically from completeness `∑ w, P v w = 1` of orthogonal projections. -/
theorem isQuantumHom_iff_adj {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumHom H d P ↔
      0 < d ∧ (∀ v w, IsStarProjection (P v w)) ∧ (∀ v, ∑ w : W, P v w = 1) ∧
        ∀ v₁ v₂ w₁ w₂, G.Adj v₁ v₂ → ¬ H.Adj w₁ w₂ → P v₁ w₁ * P v₂ w₂ = 0 := by
  rw [isQuantumHom_iff]
  refine ⟨fun ⟨hd, hproj, hsum, horth⟩ ↦ ⟨hd, hproj, hsum, fun v₁ v₂ w₁ w₂ hadj hna ↦
    horth v₁ v₂ w₁ w₂ (Or.inr ⟨hadj, hna⟩)⟩, fun ⟨hd, hproj, hsum, horth⟩ ↦
    ⟨hd, hproj, hsum, fun v₁ v₂ w₁ w₂ hdisj ↦ ?_⟩⟩
  rcases hdisj with ⟨rfl, hw⟩ | ⟨hadj, hna⟩
  · exact Matrix.mul_eq_zero_of_sum_isStarProjection_eq_one (fun w ↦ hproj v₁ w) (hsum v₁) hw
  · exact horth v₁ v₂ w₁ w₂ hadj hna

/-- Every classical graph homomorphism `f : G →g H` induces a `1`-dimensional quantum
homomorphism. -/
theorem IsQuantumHom.of_hom [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) :
    G.IsQuantumHom H 1 (fun v w ↦ if f v = w then 1 else 0) := by
  refine isQuantumHom_iff_adj.mpr
    ⟨Nat.one_pos, fun v w ↦ ?_, fun v ↦ ?_, fun v₁ v₂ w₁ w₂ hadj hna ↦ ?_⟩
  · by_cases h : f v = w
    · simp only [h, ↓reduceIte]; exact IsStarProjection.one _
    · simp only [h, ↓reduceIte]; exact IsStarProjection.zero _
  · simp [Finset.sum_ite_eq]
  · by_cases h1 : f v₁ = w₁ <;> by_cases h2 : f v₂ = w₂
    · exact False.elim (hna (h1 ▸ h2 ▸ f.map_rel hadj))
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

/-- Graph isomorphisms on domain and codomain transport quantum homomorphisms. -/
theorem IsQuantumHom.congr [Fintype W] [Fintype W'] {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumHom H d P) (eV : G ≃g G')
    (eW : H ≃g H') :
    G'.IsQuantumHom H' d (fun v' w' ↦ P (eV.symm v') (eW.symm w')) := by
  rw [isQuantumHom_iff_adj] at hP ⊢
  refine ⟨hP.1, fun v' w' ↦ hP.2.1 (eV.symm v') (eW.symm w'), fun v' ↦ ?_,
    fun v₁ v₂ w₁ w₂ hadj hna ↦ ?_⟩
  · exact (Fintype.sum_equiv eW.symm.toEquiv _ _ fun _ ↦ rfl).trans (hP.2.2.1 (eV.symm v'))
  · exact hP.2.2.2 (eV.symm v₁) (eV.symm v₂) (eW.symm w₁) (eW.symm w₂)
      (eV.symm.map_rel_iff.mpr hadj) (fun h ↦ hna (eW.symm.map_rel_iff.mp h))

/-- Passing to a subgraph on the left preserves quantum homomorphisms. -/
theorem IsQuantumHom.mono_left [Fintype W] {G' G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} (hG : G' ≤ G) (hP : G.IsQuantumHom H d P) :
    G'.IsQuantumHom H d P := by
  rw [isQuantumHom_iff_adj] at hP ⊢
  exact ⟨hP.1, hP.2.1, hP.2.2.1, fun v₁ v₂ w₁ w₂ hadj hna ↦ hP.2.2.2 v₁ v₂ w₁ w₂ (hG hadj) hna⟩

/-- Passing to a supergraph on the right preserves quantum homomorphisms. -/
theorem IsQuantumHom.mono_right [Fintype W] {G : SimpleGraph V} {H H' : SimpleGraph W} {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} (hH : H ≤ H') (hP : G.IsQuantumHom H d P) :
    G.IsQuantumHom H' d P := by
  rw [isQuantumHom_iff_adj] at hP ⊢
  exact ⟨hP.1, hP.2.1, hP.2.2.1,
    fun v₁ v₂ w₁ w₂ hadj hna ↦ hP.2.2.2 v₁ v₂ w₁ w₂ hadj fun h ↦ hna (hH h)⟩

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [IsEmpty V] : lovaszTheta G = 0 := by
  have hempty : G.lovaszThetaSet = ∅ := by
    ext B
    simp only [mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, htr, _⟩
    simp [Matrix.trace] at htr
  simp [lovaszTheta_def, hempty]

private lemma nonempty_of_isQuantumHom [Nonempty V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} {P : V → W → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumHom H d P) : Nonempty W := by
  rw [isQuantumHom_iff] at hP
  rcases hP with ⟨hd, _, hsum, _⟩
  by_contra hW
  rw [not_nonempty_iff] at hW
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := hsum v
  rw [Finset.sum_eq_zero (fun w _ ↦ (hW.false w).elim)] at hv
  have h00 := congrFun (congrFun hv ⟨0, hd⟩) ⟨0, hd⟩
  simp at h00

private lemma trace_sum_matrix_weighted_eq [Fintype V] [Fintype W] {d : ℕ}
    {P : V → W → Matrix (Fin d) (Fin d) ℂ} (hproj : ∀ v w, IsStarProjection (P v w))
    (u : V → ℝ) (x : W → ℝ) :
    let S : Matrix (Fin d) (Fin d) ℂ := ∑ v : V, ∑ w : W, ((x w * u v : ℝ) : ℂ) • P v w
    Complex.re (Sᴴ * S).trace =
      Complex.re (∑ w₁ : W, ∑ w₂ : W, ∑ v₁ : V, ∑ v₂ : V,
        ((x w₁ * x w₂ * (u v₁ * u v₂) : ℝ) : ℂ) * (P v₁ w₁ * P v₂ w₂).trace) := by
  intro S
  have hS_herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [(hproj v w).isHermitian.eq]
  rw [hS_herm]
  congr 1
  simp only [S, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  calc (∑ v₁ : V, ∑ w₁ : W, ∑ v₂ : V, ∑ w₂ : W,
        (((x w₁ * u v₁ : ℝ) : ℂ) * ((x w₂ * u v₂ : ℝ) : ℂ)) * (P v₂ w₂ * P v₁ w₁).trace)
      = ∑ v₁ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ v₂ : V,
          (((x w₁ * u v₁ : ℝ) : ℂ) * ((x w₂ * u v₂ : ℝ) : ℂ)) * (P v₁ w₁ * P v₂ w₂).trace :=
        Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun w₁ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun w₂ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦
            by rw [Matrix.trace_mul_comm])
    _ = ∑ v₁ : V, ∑ w₂ : W, ∑ w₁ : W, ∑ v₂ : V,
          (((x w₁ * u v₁ : ℝ) : ℂ) * ((x w₂ * u v₂ : ℝ) : ℂ)) * (P v₁ w₁ * P v₂ w₂).trace :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w₂ : W, ∑ v₁ : V, ∑ w₁ : W, ∑ v₂ : V,
          (((x w₁ * u v₁ : ℝ) : ℂ) * ((x w₂ * u v₂ : ℝ) : ℂ)) * (P v₁ w₁ * P v₂ w₂).trace :=
        Finset.sum_comm
    _ = ∑ w₂ : W, ∑ w₁ : W, ∑ v₁ : V, ∑ v₂ : V,
          (((x w₁ * u v₁ : ℝ) : ℂ) * ((x w₂ * u v₂ : ℝ) : ℂ)) * (P v₁ w₁ * P v₂ w₂).trace :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w₁ : W, ∑ w₂ : W, ∑ v₁ : V, ∑ v₂ : V,
          ((x w₁ * x w₂ * (u v₁ * u v₂) : ℝ) : ℂ) * (P v₁ w₁ * P v₂ w₂).trace := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦
          Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        push_cast; ring

/-- **Mančinska–Roberson monotonicity**: if there is a quantum homomorphism `G →_q H` between
finite simple graphs, then `lovaszTheta Gᶜ ≤ lovaszTheta Hᶜ`. -/
theorem IsQuantumHom.lovaszTheta_compl_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} {P : V → W → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumHom H d P) :
    lovaszTheta Gᶜ ≤ lovaszTheta Hᶜ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Gᶜ.lovaszTheta_eq_zero_of_isEmpty]
    rcases isEmpty_or_nonempty W with hW | hW
    · rw [Hᶜ.lovaszTheta_eq_zero_of_isEmpty]
    · exact zero_le_one.trans Hᶜ.one_le_lovaszTheta
  · have hW : Nonempty W := nonempty_of_isQuantumHom hP
    rw [isQuantumHom_iff] at hP
    rcases hP with ⟨hd, hproj, hsum, horth⟩
    obtain ⟨B, hB_mem, hB_eq⟩ := Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
    obtain ⟨hB_psd, hB_tr, hB_adj⟩ := (mem_lovaszThetaSet_iff).mp hB_mem
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    let M : Matrix W W ℝ := Matrix.of fun w₁ w₂ ↦
      (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) * (P v₁ w₁ * P v₂ w₂).trace)
    have hM_herm : M.IsHermitian := by
      ext w₁ w₂
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      have hBsym : B v₂ v₁ = B v₁ v₂ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB_psd.isHermitian.eq v₁) v₂
      rw [hBsym, Matrix.trace_mul_comm]
    have hM_psd : M.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
      let U : Matrix V V ℝ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
      let lam : V → ℝ := hB_psd.isHermitian.eigenvalues
      have hB_spec : B = U * Matrix.diagonal lam * Uᴴ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hB_psd.isHermitian.spectral_theorem
      have hB_entry : ∀ v₁ v₂ : V, B v₁ v₂ = ∑ i : V, U v₁ i * lam i * U v₂ i := by
        intro v₁ v₂
        conv_lhs => rw [hB_spec]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
        have hdiag : ∀ k : V,
            (∑ j : V, U v₁ j * Matrix.diagonal lam j k) * U v₂ k = U v₁ k * lam k * U v₂ k := by
          intro k
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Matrix.diagonal_apply_ne _ hjk]
          · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
        exact Finset.sum_congr rfl fun k _ ↦ hdiag k
      let S : V → Matrix (Fin d) (Fin d) ℂ := fun i ↦
        ∑ v : V, ∑ w : W, ((x w * U v i : ℝ) : ℂ) • P v w
      have hS_nonneg : ∀ i : V, 0 ≤ Complex.re ((S i)ᴴ * S i).trace := fun i ↦ by
        change 0 ≤ RCLike.re ((S i)ᴴ * S i).trace
        rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
        exact sq_nonneg _
      have hLHS : star x ⬝ᵥ (M *ᵥ x) = (d : ℝ)⁻¹ * Complex.re (∑ w₁ : W, ∑ w₂ : W,
          ∑ v₁ : V, ∑ v₂ : V, ((x w₁ * x w₂ * B v₁ v₂ : ℝ) : ℂ) *
            (P v₁ w₁ * P v₂ w₂).trace) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum,
          Complex.re_sum, Complex.re_ofReal_mul]
        refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
        ring
      have hquad : star x ⬝ᵥ (M *ᵥ x) =
          (d : ℝ)⁻¹ * ∑ i : V, lam i * Complex.re ((S i)ᴴ * S i).trace := by
        rw [hLHS]
        congr 1
        have hSS : ∀ i : V, Complex.re ((S i)ᴴ * S i).trace =
            Complex.re (∑ w₁ : W, ∑ w₂ : W, ∑ v₁ : V, ∑ v₂ : V,
              ((x w₁ * x w₂ * (U v₁ i * U v₂ i) : ℝ) : ℂ) * (P v₁ w₁ * P v₂ w₂).trace) :=
          fun i ↦ trace_sum_matrix_weighted_eq hproj (fun v ↦ U v i) x
        simp_rw [hSS, ← Complex.re_ofReal_mul, ← Complex.re_sum, Finset.mul_sum]
        congr 1
        have hsplit : (∑ w₁ : W, ∑ w₂ : W, ∑ v₁ : V, ∑ v₂ : V,
            ((x w₁ * x w₂ * B v₁ v₂ : ℝ) : ℂ) * (P v₁ w₁ * P v₂ w₂).trace) =
            ∑ w₁ : W, ∑ w₂ : W, ∑ v₁ : V, ∑ v₂ : V, ∑ i : V,
              ((lam i : ℂ) * (((x w₁ * x w₂ * (U v₁ i * U v₂ i) : ℝ) : ℂ) *
                (P v₁ w₁ * P v₂ w₂).trace)) := by
          refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦
            Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
          rw [hB_entry v₁ v₂]
          push_cast
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsplit]
        have h4 : ∀ f : W → W → V → V → V → ℂ,
            (∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, ∑ i, f w₁ w₂ v₁ v₂ i) =
              ∑ i, ∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂ i := fun f ↦ by
          calc (∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, ∑ i, f w₁ w₂ v₁ v₂ i)
              = ∑ w₁, ∑ w₂, ∑ v₁, ∑ i, ∑ v₂, f w₁ w₂ v₁ v₂ i :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ w₁, ∑ w₂, ∑ i, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂ i :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ w₁, ∑ i, ∑ w₂, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂ i :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i, ∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂ i := Finset.sum_comm
        exact h4 _
      rw [hquad]
      exact mul_nonneg (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB_psd.eigenvalues_nonneg i) (hS_nonneg i))
    have hsum_P_mul : ∀ v₁ v₂ : V,
        (B v₁ v₂ : ℂ) * (∑ w : W, P v₁ w * P v₂ w).trace =
          if v₁ = v₂ then (B v₁ v₁ : ℂ) * (d : ℂ) else 0 := by
      intro v₁ v₂
      by_cases hv : v₁ = v₂
      · subst hv
        have hidem : ∀ w : W, P v₁ w * P v₁ w = P v₁ w := fun w ↦ (hproj v₁ w).isIdempotentElem.eq
        simp only [hidem, hsum v₁, Matrix.trace_one, Fintype.card_fin, ↓reduceIte]
      · simp only [hv, ↓reduceIte]
        by_cases hadj : G.Adj v₁ v₂
        · have hzero : ∑ w : W, P v₁ w * P v₂ w = 0 :=
            Finset.sum_eq_zero fun w _ ↦ horth v₁ v₂ w w (Or.inr ⟨hadj, H.loopless.irrefl w⟩)
          simp [hzero]
        · have hcompl : Gᶜ.Adj v₁ v₂ := ⟨hv, hadj⟩
          simp [hB_adj v₁ v₂ hcompl]
    have hM_tr : M.trace = 1 := by
      have htr_eq : M.trace = (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, ∑ v₂ : V,
          (B v₁ v₂ : ℂ) * (∑ w : W, P v₁ w * P v₂ w).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply, ← Finset.mul_sum,
          ← Complex.re_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
        simp only [Matrix.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [htr_eq]
      have hdiag_sum : (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) * (∑ w : W, P v₁ w * P v₂ w).trace) =
          ∑ v₁ : V, (B v₁ v₁ : ℂ) * (d : ℂ) := by
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        calc (∑ v₂ : V, (B v₁ v₂ : ℂ) * (∑ w : W, P v₁ w * P v₂ w).trace)
            = ∑ v₂ : V, (if v₁ = v₂ then (B v₁ v₁ : ℂ) * (d : ℂ) else 0) :=
              Finset.sum_congr rfl fun v₂ _ ↦ hsum_P_mul v₁ v₂
          _ = (B v₁ v₁ : ℂ) * (d : ℂ) := by simp
      rw [hdiag_sum]
      calc (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, (B v₁ v₁ : ℂ) * (d : ℂ))
          = (d : ℝ)⁻¹ * (B.trace * (d : ℝ)) := by
            congr 1
            simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
              Complex.ofReal_re, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
        _ = 1 := by rw [hB_tr, one_mul, inv_mul_cancel₀ hd_ne]
    have hM_adj : ∀ w₁ w₂ : W, Hᶜ.Adj w₁ w₂ → M w₁ w₂ = 0 := by
      intro w₁ w₂ ⟨hwne, hna⟩
      have hterm : ∀ v₁ v₂ : V, (B v₁ v₂ : ℂ) * (P v₁ w₁ * P v₂ w₂).trace = 0 := by
        intro v₁ v₂
        by_cases hv : v₁ = v₂
        · rw [horth v₁ v₂ w₁ w₂ (Or.inl ⟨hv, hwne⟩), Matrix.trace_zero, mul_zero]
        · by_cases hadj : G.Adj v₁ v₂
          · rw [horth v₁ v₂ w₁ w₂ (Or.inr ⟨hadj, hna⟩), Matrix.trace_zero, mul_zero]
          · simp [hB_adj v₁ v₂ ⟨hv, hadj⟩]
      have hsum0 : (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) * (P v₁ w₁ * P v₂ w₂).trace) = 0 :=
        Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ hterm v₁ v₂
      simp only [M, Matrix.of_apply, hsum0, Complex.zero_re, mul_zero]
    have hM_mem : M ∈ Hᶜ.lovaszThetaSet := (mem_lovaszThetaSet_iff).mpr ⟨hM_psd, hM_tr, hM_adj⟩
    have hM_sum : (∑ w₁ : W, ∑ w₂ : W, M w₁ w₂) = lovaszTheta Gᶜ := by
      have hsum_eq : (∑ w₁ : W, ∑ w₂ : W, M w₁ w₂) =
          (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) *
            ((∑ w₁ : W, P v₁ w₁) * (∑ w₂ : W, P v₂ w₂)).trace) := by
        simp only [M, Matrix.of_apply, ← Finset.mul_sum, ← Complex.re_sum]
        congr 2
        have hswap12 : ∀ f : W → W → V → V → ℂ,
            (∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂) =
              ∑ v₁, ∑ v₂, ∑ w₁, ∑ w₂, f w₁ w₂ v₁ v₂ := fun f ↦ by
          calc (∑ w₁, ∑ w₂, ∑ v₁, ∑ v₂, f w₁ w₂ v₁ v₂)
              = ∑ w₁, ∑ v₁, ∑ w₂, ∑ v₂, f w₁ w₂ v₁ v₂ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ v₁, ∑ w₁, ∑ w₂, ∑ v₂, f w₁ w₂ v₁ v₂ := Finset.sum_comm
            _ = ∑ v₁, ∑ w₁, ∑ v₂, ∑ w₂, f w₁ w₂ v₁ v₂ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ v₁, ∑ v₂, ∑ w₁, ∑ w₂, f w₁ w₂ v₁ v₂ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap12 (fun w₁ w₂ v₁ v₂ ↦ (B v₁ v₂ : ℂ) * (P v₁ w₁ * P v₂ w₂).trace)]
        refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      rw [hsum_eq]
      calc (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) *
              ((∑ w₁ : W, P v₁ w₁) * (∑ w₂ : W, P v₂ w₂)).trace)
          = (d : ℝ)⁻¹ * Complex.re (∑ v₁ : V, ∑ v₂ : V, (B v₁ v₂ : ℂ) * (d : ℂ)) := by
            simp_rw [hsum, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
        _ = (d : ℝ)⁻¹ * ((∑ v₁ : V, ∑ v₂ : V, B v₁ v₂) * (d : ℝ)) := by
            congr 1
            simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
              Complex.ofReal_re, ← Finset.sum_mul]
        _ = lovaszTheta Gᶜ := by
            rw [hB_eq, mul_comm (lovaszTheta Gᶜ), ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    exact hM_sum ▸ sum_le_lovaszTheta hM_mem

end QuantumHom

/-! ### 2. Quantum Colorings and Distance-`k` Quantum Colorings -/

section QuantumColoring

variable {V W : Type*}

/-- A **`(d, c)`-quantum coloring** of a simple graph `G`: a `d`-dimensional projective
measurement `P v : Fin c → M_d(ℂ)` (`d > 0`) at each vertex such that adjacent vertices have
orthogonal projections for every color (`G.Adj v w → P v h * P w h = 0`). -/
def IsQuantumColoring (G : SimpleGraph V) (d c : ℕ)
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) ∧
    ∀ v w h, G.Adj v w → P v h * P w h = 0

/-- Definitional unfolding of `SimpleGraph.IsQuantumColoring`. -/
theorem isQuantumColoring_def (G : SimpleGraph V) (d c : ℕ)
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) :
    G.IsQuantumColoring d c P =
      (0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) ∧
        ∀ v w h, G.Adj v w → P v h * P w h = 0) :=
  rfl

/-- Characterization of `SimpleGraph.IsQuantumColoring`. -/
theorem isQuantumColoring_iff {G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumColoring d c P ↔
      0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) ∧
        ∀ v w h, G.Adj v w → P v h * P w h = 0 :=
  Iff.rfl

/-- Quantum `c`-colorings of `G` are precisely quantum homomorphisms from `G` into the complete
graph `⊤ : SimpleGraph (Fin c)`. -/
theorem isQuantumColoring_iff_isQuantumHom_top {G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumColoring d c P ↔ G.IsQuantumHom (⊤ : SimpleGraph (Fin c)) d P := by
  rw [isQuantumColoring_iff, isQuantumHom_iff_adj]
  refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  refine ⟨fun horth v₁ v₂ w₁ w₂ hadj hna ↦ ?_, fun horth v w h hadj ↦ horth v w h h hadj (by simp)⟩
  simp only [top_adj, not_not] at hna
  subst hna
  exact horth v₁ v₂ w₁ hadj

/-- Every classical `c`-coloring induces a `1`-dimensional quantum `c`-coloring. -/
theorem IsQuantumColoring.of_coloring {G : SimpleGraph V} {c : ℕ} (C : G.Coloring (Fin c)) :
    G.IsQuantumColoring 1 c (fun v h ↦ if C v = h then 1 else 0) :=
  isQuantumColoring_iff_isQuantumHom_top.mpr (IsQuantumHom.of_hom C)

/-- Graph isomorphisms preserve quantum colorings. -/
theorem IsQuantumColoring.congr {G : SimpleGraph V} {H : SimpleGraph W} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumColoring d c P) (e : G ≃g H) :
    H.IsQuantumColoring d c (fun w h ↦ P (e.symm w) h) :=
  isQuantumColoring_iff_isQuantumHom_top.mpr
    ((isQuantumColoring_iff_isQuantumHom_top.mp hP).congr e
      (Iso.refl : (⊤ : SimpleGraph (Fin c)) ≃g (⊤ : SimpleGraph (Fin c))))

/-- Enlarging the color palette `c ≤ c'` preserves quantum colorings (by padding unused colors
with `0`). -/
theorem IsQuantumColoring.mono {G : SimpleGraph V} {d c c' : ℕ} (hc : c ≤ c')
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumColoring d c P) :
    G.IsQuantumColoring d c' (fun v h ↦ if hh : h.1 < c then P v ⟨h.1, hh⟩ else 0) := by
  rw [isQuantumColoring_iff] at hP ⊢
  rcases hP with ⟨hd, hproj, hsum, horth⟩
  refine ⟨hd, fun v h ↦ ?_, fun v ↦ ?_, fun v w h hadj ↦ ?_⟩
  · by_cases hh : h.1 < c
    · simp only [hh, ↓reduceDIte]; exact hproj v ⟨h.1, hh⟩
    · simp only [hh, ↓reduceDIte]; exact IsStarProjection.zero _
  · calc ∑ h : Fin c', (if hh : h.1 < c then P v ⟨h.1, hh⟩ else 0)
        = ∑ h ∈ Finset.univ.filter (fun h : Fin c' ↦ h.1 < c),
            if hh : h.1 < c then P v ⟨h.1, hh⟩ else 0 := (Finset.sum_filter_of_ne fun h _ hne ↦ by
              by_contra hh; simp [hh] at hne).symm
      _ = ∑ h : Fin c, P v h :=
          (Finset.sum_bij (fun (h : Fin c) _ ↦ Fin.castLE hc h)
            (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
            (fun _ _ _ _ heq ↦ Fin.castLE_injective hc heq)
            (fun h hh ↦ ⟨⟨h.1, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun h _ ↦ by simp [h.2])).symm
      _ = 1 := hsum v
  · by_cases hh : h.1 < c
    · simp only [hh, ↓reduceDIte]; exact horth v w ⟨h.1, hh⟩ hadj
    · simp only [hh, ↓reduceDIte, Matrix.zero_mul]

/-- Passing to a subgraph preserves quantum colorings. -/
theorem IsQuantumColoring.anti {G' G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hG : G' ≤ G)
    (hP : G.IsQuantumColoring d c P) : G'.IsQuantumColoring d c P :=
  isQuantumColoring_iff_isQuantumHom_top.mpr
    ((isQuantumColoring_iff_isQuantumHom_top.mp hP).mono_left hG)

/-- Pulling back a quantum coloring along a graph homomorphism yields a quantum coloring. -/
theorem IsQuantumColoring.comap {G : SimpleGraph V} {H : SimpleGraph W} {d c : ℕ}
    {P : W → Fin c → Matrix (Fin d) (Fin d) ℂ} (f : G →g H)
    (hP : H.IsQuantumColoring d c P) : G.IsQuantumColoring d c (fun v h ↦ P (f v) h) := by
  rw [isQuantumColoring_iff] at hP ⊢
  exact ⟨hP.1, fun v h ↦ hP.2.1 (f v) h, fun v ↦ hP.2.2.1 (f v),
    fun v w h hadj ↦ hP.2.2.2 (f v) (f w) h (f.map_rel hadj)⟩

/-- A simple graph `G` is **quantum `c`-colorable** if it admits a `(d, c)`-quantum coloring for
some `d > 0`. -/
def IsQuantumColorable (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ d P, G.IsQuantumColoring d c P

/-- Definitional unfolding of `SimpleGraph.IsQuantumColorable`. -/
theorem isQuantumColorable_def (G : SimpleGraph V) (c : ℕ) :
    G.IsQuantumColorable c = (∃ d P, G.IsQuantumColoring d c P) :=
  rfl

/-- Quantum `c`-colorability is equivalent to admitting a quantum homomorphism into
`⊤ : SimpleGraph (Fin c)`. -/
theorem isQuantumColorable_iff_exists_isQuantumHom_top (G : SimpleGraph V) (c : ℕ) :
    G.IsQuantumColorable c ↔ ∃ d P, G.IsQuantumHom (⊤ : SimpleGraph (Fin c)) d P := by
  simp only [isQuantumColorable_def, isQuantumColoring_iff_isQuantumHom_top]

/-- Every classically `c`-colorable graph is quantum `c`-colorable. -/
theorem Colorable.isQuantumColorable {G : SimpleGraph V} {c : ℕ} (h : G.Colorable c) :
    G.IsQuantumColorable c :=
  let ⟨C⟩ := h
  ⟨1, _, IsQuantumColoring.of_coloring C⟩

/-- Every graph on an empty vertex type is quantum `c`-colorable for every `c : ℕ`. -/
theorem isQuantumColorable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (c : ℕ) :
    G.IsQuantumColorable c :=
  (Colorable.of_isEmpty c).isQuantumColorable

/-- A graph is quantum `0`-colorable if and only if its vertex type is empty. -/
@[simp]
theorem isQuantumColorable_zero_iff (G : SimpleGraph V) : G.IsQuantumColorable 0 ↔ IsEmpty V := by
  refine ⟨?_, fun _ ↦ G.isQuantumColorable_of_isEmpty 0⟩
  rintro ⟨d, P, hP⟩
  rw [isQuantumColoring_iff] at hP
  refine ⟨fun v ↦ ?_⟩
  have hv := hP.2.2.1 v
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hv
  have h00 := congrFun (congrFun hv ⟨0, hP.1⟩) ⟨0, hP.1⟩
  simp at h00

/-- A graph is quantum `1`-colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isQuantumColorable_one_iff (G : SimpleGraph V) : G.IsQuantumColorable 1 ↔ G = ⊥ := by
  refine ⟨?_, fun h ↦ h ▸ (by simp : (⊥ : SimpleGraph V).Colorable 1).isQuantumColorable⟩
  rintro ⟨d, P, hP⟩
  rw [isQuantumColoring_iff] at hP
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hu : P u 0 = 1 := by simpa using hP.2.2.1 u
  have hv : P v 0 = 1 := by simpa using hP.2.2.1 v
  have hmul := hP.2.2.2 u v 0 hadj
  rw [hu, hv, Matrix.one_mul] at hmul
  have h00 := congrFun (congrFun hmul ⟨0, hP.1⟩) ⟨0, hP.1⟩
  simp at h00

/-- Enlarging the color count preserves quantum colorability. -/
theorem IsQuantumColorable.mono {G : SimpleGraph V} {c c' : ℕ} (hc : c ≤ c')
    (h : G.IsQuantumColorable c) : G.IsQuantumColorable c' :=
  let ⟨d, _, hP⟩ := h
  ⟨d, _, hP.mono hc⟩

/-- Pulling back along a graph homomorphism preserves quantum colorability. -/
theorem IsQuantumColorable.of_hom {G : SimpleGraph V} {H : SimpleGraph W} {c : ℕ}
    (f : G →g H) (h : H.IsQuantumColorable c) : G.IsQuantumColorable c :=
  let ⟨d, _, hP⟩ := h
  ⟨d, _, hP.comap f⟩

/-- Graph isomorphisms preserve quantum colorability. -/
theorem IsQuantumColorable.congr {G : SimpleGraph V} {H : SimpleGraph W} {c : ℕ}
    (e : G ≃g H) : G.IsQuantumColorable c ↔ H.IsQuantumColorable c :=
  ⟨fun h ↦ h.of_hom e.symm.toHom, fun h ↦ h.of_hom e.toHom⟩

/-- Quantum colorability implies the Lovász sandwich lower bound `lovaszTheta Gᶜ ≤ c`. -/
theorem IsQuantumColorable.lovaszTheta_compl_le [Fintype V] {G : SimpleGraph V} {c : ℕ}
    (h : G.IsQuantumColorable c) : lovaszTheta Gᶜ ≤ (c : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Gᶜ.lovaszTheta_eq_zero_of_isEmpty]
    exact Nat.cast_nonneg c
  · have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
      subst hc0
      exact not_isEmpty_of_nonempty V ((isQuantumColorable_zero_iff G).mp h)
    have hfin_ne : Nonempty (Fin c) := ⟨⟨0, hc_pos⟩⟩
    obtain ⟨d, P, hP⟩ := (isQuantumColorable_iff_exists_isQuantumHom_top G c).mp h
    have hle := hP.lovaszTheta_compl_le
    rw [compl_top, lovaszTheta_bot, Fintype.card_fin] at hle
    exact hle

/-- The **quantum chromatic number** $\chi_q(G)$ of a finite simple graph `G`: the smallest `c : ℕ`
for which `G` is quantum `c`-colorable. -/
noncomputable def quantumChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | G.IsQuantumColorable c}

/-- Definitional unfolding of `SimpleGraph.quantumChromaticNumber`. -/
theorem quantumChromaticNumber_def (G : SimpleGraph V) :
    G.quantumChromaticNumber = sInf {c : ℕ | G.IsQuantumColorable c} :=
  rfl

private lemma quantumChromaticNumber_set_nonempty [Finite V] (G : SimpleGraph V) :
    {c : ℕ | G.IsQuantumColorable c}.Nonempty := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, G.colorable_of_fintype.isQuantumColorable⟩

/-- Every finite simple graph `G` is quantum `G.quantumChromaticNumber`-colorable. -/
theorem isQuantumColorable_quantumChromaticNumber (G : SimpleGraph V) [Finite V] :
    G.IsQuantumColorable G.quantumChromaticNumber :=
  Nat.sInf_mem (quantumChromaticNumber_set_nonempty G)

/-- If `G` is quantum `c`-colorable, then `G.quantumChromaticNumber ≤ c`. -/
theorem quantumChromaticNumber_le_of_isQuantumColorable {G : SimpleGraph V} {c : ℕ}
    (h : G.IsQuantumColorable c) : G.quantumChromaticNumber ≤ c :=
  Nat.sInf_le h

/-- Upper-bound characterization: `G.quantumChromaticNumber ≤ c ↔ G.IsQuantumColorable c`. -/
theorem quantumChromaticNumber_le_iff [Finite V] {G : SimpleGraph V} {c : ℕ} :
    G.quantumChromaticNumber ≤ c ↔ G.IsQuantumColorable c :=
  ⟨fun h ↦ (G.isQuantumColorable_quantumChromaticNumber).mono h,
    quantumChromaticNumber_le_of_isQuantumColorable⟩

/-- The quantum chromatic number is bounded above by the integer chromatic number
`G.chromaticNumber.toNat`. -/
theorem quantumChromaticNumber_le_chromaticNumber_toNat [Finite V] (G : SimpleGraph V) :
    G.quantumChromaticNumber ≤ G.chromaticNumber.toNat :=
  quantumChromaticNumber_le_of_isQuantumColorable
    G.colorable_chromaticNumber_of_fintype.isQuantumColorable

/-- In `ℕ∞`, the quantum chromatic number is bounded above by the chromatic number:
`(G.quantumChromaticNumber : ℕ∞) ≤ G.chromaticNumber`. -/
theorem cast_quantumChromaticNumber_le_chromaticNumber [Finite V] (G : SimpleGraph V) :
    (G.quantumChromaticNumber : ℕ∞) ≤ G.chromaticNumber := by
  cases nonempty_fintype V
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  rw [← ENat.natCast_toNat_eq_self.mpr hne, Nat.cast_le]
  exact G.quantumChromaticNumber_le_chromaticNumber_toNat

/-- **Lovász lower bound on the quantum chromatic number**: `lovaszTheta Gᶜ ≤ χ_q(G)`. -/
theorem lovaszTheta_compl_le_quantumChromaticNumber [Fintype V] (G : SimpleGraph V) :
    lovaszTheta Gᶜ ≤ (G.quantumChromaticNumber : ℝ) :=
  G.isQuantumColorable_quantumChromaticNumber.lovaszTheta_compl_le

/-- Pulling back along a graph homomorphism gives monotonicity of `quantumChromaticNumber`. -/
theorem quantumChromaticNumber_mono_of_hom [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) :
    G.quantumChromaticNumber ≤ H.quantumChromaticNumber :=
  quantumChromaticNumber_le_of_isQuantumColorable
    (H.isQuantumColorable_quantumChromaticNumber.of_hom f)

/-- Isomorphic finite simple graphs have equal quantum chromatic numbers. -/
theorem quantumChromaticNumber_congr [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.quantumChromaticNumber = H.quantumChromaticNumber :=
  le_antisymm (quantumChromaticNumber_mono_of_hom e.toHom)
    (quantumChromaticNumber_mono_of_hom e.symm.toHom)

/-- Any graph on an empty vertex type has quantum chromatic number `0`. -/
@[simp]
theorem quantumChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.quantumChromaticNumber = 0 :=
  Nat.eq_zero_of_le_zero (quantumChromaticNumber_le_of_isQuantumColorable
    (G.isQuantumColorable_of_isEmpty 0))

/-- On any nonempty finite vertex set, the edgeless graph `⊥` has quantum chromatic number `1`. -/
@[simp]
theorem quantumChromaticNumber_bot [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).quantumChromaticNumber = 1 := by
  refine le_antisymm ?_ ?_
  · exact quantumChromaticNumber_le_of_isQuantumColorable
      (by simp : (⊥ : SimpleGraph V).IsQuantumColorable 1)
  · by_contra h0
    have hle : (⊥ : SimpleGraph V).quantumChromaticNumber ≤ 0 := by omega
    rw [quantumChromaticNumber_le_iff, isQuantumColorable_zero_iff] at hle
    exact not_isEmpty_of_nonempty V hle

/-- On any finite vertex set `V`, the complete graph `⊤` has quantum chromatic number
`Fintype.card V`. -/
@[simp]
theorem quantumChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).quantumChromaticNumber = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine le_antisymm ?_ ?_
    · have hle := (⊤ : SimpleGraph V).quantumChromaticNumber_le_chromaticNumber_toNat
      simpa using hle
    · have hlov := (⊤ : SimpleGraph V).lovaszTheta_compl_le_quantumChromaticNumber
      rw [compl_top, lovaszTheta_bot] at hlov
      exact_mod_cast hlov

/-- Concrete evaluation on the `4`-cycle: `(cycleGraph 4).quantumChromaticNumber = 2`. -/
theorem quantumChromaticNumber_cycleGraph_four :
    (cycleGraph 4).quantumChromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · refine quantumChromaticNumber_le_of_isQuantumColorable (Colorable.isQuantumColorable ?_)
    refine ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    rw [cycleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp at huv <;> try contradiction
    all_goals decide
  · by_contra hlt
    have hle1 : (cycleGraph 4).quantumChromaticNumber ≤ 1 := by omega
    rw [quantumChromaticNumber_le_iff, isQuantumColorable_one_iff] at hle1
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [hle1] at hadj
    exact hadj

/-- A **`(k, d, c)`-quantum distance-`k` coloring** of `G`: a `(d, c)`-quantum coloring of the
$k$-th distance power `G.graphPower k`. -/
def IsQuantumDistColoring (G : SimpleGraph V) (k d c : ℕ)
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (G.graphPower k).IsQuantumColoring d c P

/-- Definitional unfolding of `SimpleGraph.IsQuantumDistColoring`. -/
theorem isQuantumDistColoring_def (G : SimpleGraph V) (k d c : ℕ)
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) :
    G.IsQuantumDistColoring k d c P = (G.graphPower k).IsQuantumColoring d c P :=
  rfl

/-- Extended-distance characterization of `SimpleGraph.IsQuantumDistColoring`: projections at
distinct vertices with `G.edist v w ≤ k` are orthogonal for every color. -/
theorem isQuantumDistColoring_iff {G : SimpleGraph V} {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumDistColoring k d c P ↔
      0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) ∧
        ∀ v w h, v ≠ w → G.edist v w ≤ k → P v h * P w h = 0 := by
  rw [isQuantumDistColoring_def, isQuantumColoring_iff]
  simp only [graphPower_adj, and_imp]

/-- Distance-`1` quantum colorings coincide with ordinary quantum colorings. -/
@[simp]
theorem isQuantumDistColoring_one_iff {G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumDistColoring 1 d c P ↔ G.IsQuantumColoring d c P := by
  rw [isQuantumDistColoring_def, graphPower_one]

/-- Distance-`0` quantum colorings require no orthogonality between distinct vertices. -/
@[simp]
theorem isQuantumDistColoring_zero_iff {G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumDistColoring 0 d c P ↔
      0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) := by
  rw [isQuantumDistColoring_def, graphPower_zero, isQuantumColoring_iff]
  simp

/-- Antitonicity in the distance threshold: if `k₁ ≤ k₂`, every quantum distance-`k₂` coloring is
a quantum distance-`k₁` coloring. -/
theorem IsQuantumDistColoring.anti {G : SimpleGraph V} {k₁ k₂ d c : ℕ} (hk : k₁ ≤ k₂)
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k₂ d c P) :
    G.IsQuantumDistColoring k₁ d c P :=
  (isQuantumDistColoring_def _ _ _ _ _ ▸ hP).anti (graphPower_mono le_rfl hk)

/-- Antitonicity in the graph: if `G ≤ H`, every quantum distance-`k` coloring of `H` is a quantum
distance-`k` coloring of `G`. -/
theorem IsQuantumDistColoring.anti_graph {G H : SimpleGraph V} {k d c : ℕ} (hGH : G ≤ H)
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : H.IsQuantumDistColoring k d c P) :
    G.IsQuantumDistColoring k d c P :=
  (isQuantumDistColoring_def _ _ _ _ _ ▸ hP).anti (graphPower_mono hGH le_rfl)

/-- Every classical distance-`k` coloring `(G.graphPower k).Coloring (Fin c)` induces a
`1`-dimensional quantum distance-`k` coloring. -/
theorem IsQuantumDistColoring.of_coloring {G : SimpleGraph V} {k c : ℕ}
    (C : (G.graphPower k).Coloring (Fin c)) :
    G.IsQuantumDistColoring k 1 c (fun v h ↦ if C v = h then 1 else 0) :=
  IsQuantumColoring.of_coloring C

/-- A simple graph `G` is **quantum distance-`k` `c`-colorable** if its $k$-th distance power
`G.graphPower k` is quantum `c`-colorable. -/
def IsQuantumDistColorable (G : SimpleGraph V) (k c : ℕ) : Prop :=
  (G.graphPower k).IsQuantumColorable c

/-- Definitional unfolding of `SimpleGraph.IsQuantumDistColorable`. -/
theorem isQuantumDistColorable_def (G : SimpleGraph V) (k c : ℕ) :
    G.IsQuantumDistColorable k c = (G.graphPower k).IsQuantumColorable c :=
  rfl

/-- Distance-`1` quantum colorability coincides with ordinary quantum colorability. -/
@[simp]
theorem isQuantumDistColorable_one_iff (G : SimpleGraph V) (c : ℕ) :
    G.IsQuantumDistColorable 1 c ↔ G.IsQuantumColorable c := by
  rw [isQuantumDistColorable_def, graphPower_one]

/-- The **quantum distance-`k` chromatic number** $\chi_q^{(k)}(G)$ of a finite simple graph `G`,
defined as `(G.graphPower k).quantumChromaticNumber`. -/
noncomputable def quantumDistChromaticNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.graphPower k).quantumChromaticNumber

/-- Definitional unfolding of `SimpleGraph.quantumDistChromaticNumber`. -/
theorem quantumDistChromaticNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.quantumDistChromaticNumber k = (G.graphPower k).quantumChromaticNumber :=
  rfl

/-- At `k = 1`, `G.quantumDistChromaticNumber 1` equals `G.quantumChromaticNumber`. -/
@[simp]
theorem quantumDistChromaticNumber_one (G : SimpleGraph V) :
    G.quantumDistChromaticNumber 1 = G.quantumChromaticNumber := by
  rw [quantumDistChromaticNumber_def, graphPower_one]

/-- On any nonempty finite vertex set, `G.quantumDistChromaticNumber 0 = 1`. -/
@[simp]
theorem quantumDistChromaticNumber_zero (G : SimpleGraph V) [Finite V] [Nonempty V] :
    G.quantumDistChromaticNumber 0 = 1 := by
  rw [quantumDistChromaticNumber_def, graphPower_zero, quantumChromaticNumber_bot]

/-- The quantum distance-`k` chromatic number is at most the classical distance-`k` chromatic
number `(G.graphPower k).chromaticNumber.toNat`. -/
theorem quantumDistChromaticNumber_le_distChromaticNumber (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.quantumDistChromaticNumber k ≤ (G.graphPower k).chromaticNumber.toNat :=
  (G.graphPower k).quantumChromaticNumber_le_chromaticNumber_toNat

/-- In `ℕ∞`, `(G.quantumDistChromaticNumber k : ℕ∞) ≤ (G.graphPower k).chromaticNumber`. -/
theorem cast_quantumDistChromaticNumber_le_chromaticNumber (G : SimpleGraph V) [Finite V]
    (k : ℕ) : (G.quantumDistChromaticNumber k : ℕ∞) ≤ (G.graphPower k).chromaticNumber :=
  (G.graphPower k).cast_quantumChromaticNumber_le_chromaticNumber

/-- **Lovász lower bound for quantum distance-`k` coloring**:
`lovaszTheta (G.graphPower k)ᶜ ≤ G.quantumDistChromaticNumber k`. -/
theorem lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : lovaszTheta (G.graphPower k)ᶜ ≤ (G.quantumDistChromaticNumber k : ℝ) :=
  (G.graphPower k).lovaszTheta_compl_le_quantumChromaticNumber

/-- Isomorphic finite simple graphs have equal quantum distance-`k` chromatic numbers. -/
theorem quantumDistChromaticNumber_congr [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.quantumDistChromaticNumber k = H.quantumDistChromaticNumber k :=
  quantumChromaticNumber_congr (e.graphPower k)

/-- Monotonicity of `quantumDistChromaticNumber` in `k`: `k₁ ≤ k₂` implies
`G.quantumDistChromaticNumber k₁ ≤ G.quantumDistChromaticNumber k₂`. -/
theorem quantumDistChromaticNumber_mono (G : SimpleGraph V) [Finite V] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    G.quantumDistChromaticNumber k₁ ≤ G.quantumDistChromaticNumber k₂ :=
  quantumChromaticNumber_mono_of_hom (Hom.ofLE (graphPower_mono le_rfl hk))

/-- Monotonicity of `quantumDistChromaticNumber` in the graph: `G ≤ H` implies
`G.quantumDistChromaticNumber k ≤ H.quantumDistChromaticNumber k`. -/
theorem quantumDistChromaticNumber_mono_graph [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (k : ℕ) : G.quantumDistChromaticNumber k ≤ H.quantumDistChromaticNumber k :=
  quantumChromaticNumber_mono_of_hom (Hom.ofLE (graphPower_mono hGH le_rfl))

end QuantumColoring

/-! ### 3. Pinching Characterizations of `IsQuantumDistColoring` -/

section PinchingCharacterization

variable {V : Type*}

/-- Block-diagonal projection matrix on `V × Fin d` associated to a vertex-indexed family of
matrices `P : V → Fin c → Matrix (Fin d) (Fin d) ℂ` at color `s : Fin c`. -/
def blockDiagProj [DecidableEq V] {d c : ℕ} (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ)
    (s : Fin c) : Matrix (V × Fin d) (V × Fin d) ℂ :=
  Matrix.of fun (v, a) (w, b) ↦ if v = w then P v s a b else 0

/-- Definitional unfolding of `SimpleGraph.blockDiagProj`. -/
theorem blockDiagProj_def [DecidableEq V] {d c : ℕ}
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) (s : Fin c) :
    blockDiagProj P s = Matrix.of fun (v, a) (w, b) ↦ if v = w then P v s a b else 0 :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.blockDiagProj`. -/
@[simp, grind =]
theorem blockDiagProj_apply [DecidableEq V] {d c : ℕ}
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) (s : Fin c) (x y : V × Fin d) :
    blockDiagProj P s x y = if x.1 = y.1 then P x.1 s x.2 y.2 else 0 :=
  rfl

/-- Expansion of `SimpleGraph.blockDiagProj P s` as a sum of Kronecker rank-one block projections
`Matrix.single v v 1 ⊗ₖ P v s`. -/
theorem blockDiagProj_eq_sum_single_kronecker [Fintype V] [DecidableEq V] {d c : ℕ}
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) (s : Fin c) :
    blockDiagProj P s = ∑ v : V, Matrix.single v v (1 : ℂ) ⊗ₖ P v s := by
  ext ⟨u, a⟩ ⟨w, b⟩
  simp only [blockDiagProj_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
  by_cases huw : u = w
  · subst huw; simp
  · simp only [huw, ↓reduceIte, ite_mul, zero_mul]
    exact (Finset.sum_eq_zero fun x _ ↦ by by_cases hxu : x = u <;> simp [hxu, huw]).symm

private lemma isStarProjection_blockDiagProj_of_forall [Fintype V] [DecidableEq V] {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hproj : ∀ v s, IsStarProjection (P v s))
    (s : Fin c) : IsStarProjection (blockDiagProj P s) := by
  refine ⟨?_, ?_⟩
  · change blockDiagProj P s * blockDiagProj P s = blockDiagProj P s
    ext ⟨u, a⟩ ⟨v, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProj_apply]
    by_cases huv : u = v
    · subst huv
      have hsum : (∑ x : V, ∑ e : Fin d,
          (if u = x then P u s a e else 0) * (if x = u then P x s e b else 0)) =
          (P u s * P u s) a b := by
        rw [Finset.sum_eq_single u]
        · simp [Matrix.mul_apply]
        · intro x _ hxu; simp [hxu.symm]
        · exact fun hu ↦ False.elim (hu (Finset.mem_univ u))
      rw [hsum, (hproj u s).isIdempotentElem.eq]
      simp
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hux : u = x
      · subst hux; simp [huv]
      · simp [hux]
  · change (blockDiagProj P s)ᴴ = blockDiagProj P s
    ext ⟨u, a⟩ ⟨v, b⟩
    simp only [Matrix.conjTranspose_apply, blockDiagProj_apply]
    by_cases huv : u = v
    · subst huv; simpa using congrFun (congrFun (hproj u s).isHermitian.eq a) b
    · simp [huv, Ne.symm huv]

private lemma sum_blockDiagProj_eq_one_of_forall [DecidableEq V] {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hsum : ∀ v, ∑ s : Fin c, P v s = 1) :
    ∑ s : Fin c, blockDiagProj P s = 1 := by
  ext ⟨u, a⟩ ⟨v, b⟩
  simp only [Matrix.sum_apply, blockDiagProj_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases huv : u = v
  · subst huv
    simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun (congrFun (hsum u) a) b
  · simp [huv]

/-- Each `blockDiagProj P s` of a quantum distance-`k` coloring is an orthogonal projection. -/
theorem IsQuantumDistColoring.isStarProjection_blockDiagProj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) (s : Fin c) :
    IsStarProjection (blockDiagProj P s) :=
  isStarProjection_blockDiagProj_of_forall (isQuantumDistColoring_iff.mp hP).2.1 s

/-- The block-diagonal projections `blockDiagProj P s` of a quantum distance-`k` coloring sum to
the identity matrix on `V × Fin d`. -/
theorem IsQuantumDistColoring.sum_blockDiagProj_eq_one [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) :
    ∑ s : Fin c, blockDiagProj P s = 1 :=
  sum_blockDiagProj_eq_one_of_forall (isQuantumDistColoring_iff.mp hP).2.2.1

private lemma pinching_blockDiagProj_kronecker_one_apply [Fintype V] [DecidableEq V] {d c : ℕ}
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) (M : Matrix V V ℂ)
    (u v : V) (a b : Fin d) :
    Matrix.pinching (blockDiagProj P) (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) (u, a) (v, b) =
      M u v * (∑ s : Fin c, P u s * P v s) a b := by
  rw [Matrix.pinching_def, Matrix.sum_apply]
  have hsingle : ∀ s : Fin c,
      (blockDiagProj P s * (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * blockDiagProj P s)
        (u, a) (v, b) = M u v * (P u s * P v s) a b := by
    intro s
    rw [Matrix.mul_apply]
    have hleft : ∀ (w : V) (e : Fin d),
        (blockDiagProj P s * (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) (u, a) (w, e) =
          P u s a e * M u w := by
      intro w e
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProj_apply,
        Matrix.kronecker_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hxu; simp [hxu.symm]
      · exact fun hu ↦ False.elim (hu (Finset.mem_univ u))
    simp only [Fintype.sum_prod_type, hleft, blockDiagProj_apply]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    · intro w _ hwv; simp [hwv]
    · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
  simp_rw [hsingle, ← Finset.mul_sum, Matrix.sum_apply]

/-- **Forward pinching vanishing for arbitrary short-range kernels**: if `P` is a quantum
distance-`k` coloring of `G` and `M : Matrix V V ℂ` vanishes on the diagonal and at all pairs with
`k < G.edist u v`, then `Matrix.pinching (blockDiagProj P) (M ⊗ₖ 1) = 0`. -/
theorem IsQuantumDistColoring.pinching_kronecker_one_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) {M : Matrix V V ℂ}
    (hM : ∀ u v, u = v ∨ (k : ℕ∞) < G.edist u v → M u v = 0) :
    Matrix.pinching (blockDiagProj P) (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  ext ⟨u, a⟩ ⟨v, b⟩
  rw [pinching_blockDiagProj_kronecker_one_apply, Matrix.zero_apply]
  by_cases huv : u = v
  · rw [hM u v (Or.inl huv), zero_mul]
  · by_cases hed : (k : ℕ∞) < G.edist u v
    · rw [hM u v (Or.inr hed), zero_mul]
    · have horth := (isQuantumDistColoring_iff.mp hP).2.2.2 u v
      have hle : G.edist u v ≤ k := not_lt.mp hed
      have hsum0 : ∑ s : Fin c, P u s * P v s = 0 :=
        Finset.sum_eq_zero fun s _ ↦ horth s huv hle
      rw [hsum0, Matrix.zero_apply, mul_zero]

/-- **Diagonal invariance under block-diagonal pinching**: for any `f : V → ℂ`,
`Matrix.pinching (blockDiagProj P) (Matrix.diagonal f ⊗ₖ 1) = Matrix.diagonal f ⊗ₖ 1`. -/
theorem IsQuantumDistColoring.pinching_diagonal_kronecker_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) (f : V → ℂ) :
    Matrix.pinching (blockDiagProj P)
      (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rcases isQuantumDistColoring_iff.mp hP with ⟨_, hproj, hsum, _⟩
  ext ⟨u, a⟩ ⟨v, b⟩
  rw [pinching_blockDiagProj_kronecker_one_apply, Matrix.kronecker_apply]
  by_cases huv : u = v
  · subst huv
    have hidem : ∀ s : Fin c, P u s * P u s = P u s := fun s ↦ (hproj u s).isIdempotentElem.eq
    simp only [hidem, hsum u, Matrix.one_apply, Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ huv]

/-- **Forward pinching theorem for adjacency powers**: for `ℓ ≤ k`, any quantum distance-`k`
coloring `P` satisfies `pinching (blockDiagProj P) ((A_G^ℓ - diag(A_G^ℓ)) ⊗ₖ 1) = 0`. -/
theorem IsQuantumDistColoring.pinching_adjMatrix_pow_sub_diag_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    Matrix.pinching (blockDiagProj P)
      ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  refine hP.pinching_kronecker_one_eq_zero fun u v huv ↦ ?_
  rcases huv with rfl | hlt
  · simp
  · have hlt' : (ℓ : ℕ∞) < G.edist u v := lt_of_le_of_lt (Nat.cast_le.mpr hℓ) hlt
    have huv_ne : u ≠ v := by
      rintro rfl
      simp at hlt'
    simp [Matrix.sub_apply, G.adjMatrix_pow_apply_eq_zero_of_lt_edist hlt',
      Matrix.diagonal_apply_ne _ huv_ne]

private lemma aeval_adjMatrix_complex_apply_eq_zero_of_lt_edist {R : Type*} [CommSemiring R]
    [Algebra R ℂ] [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : R[X]} {k : ℕ} {u v : V} (hp : p.natDegree ≤ k) (h : (k : ℕ∞) < G.edist u v) :
    (Polynomial.aeval (G.adjMatrix ℂ) p) u v = 0 := by
  have happly : (Polynomial.aeval (G.adjMatrix ℂ) p) u v =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        algebraMap R ℂ (p.coeff i) * (G.adjMatrix ℂ ^ i) u v := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (Matrix.scalar V (algebraMap R ℂ (p.coeff i)) * G.adjMatrix ℂ ^ i) u v = _
    rw [Matrix.scalar_apply, Matrix.diagonal_mul]
  rw [happly]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
  have hlt : (i : ℕ∞) < G.edist u v := lt_of_le_of_lt (Nat.cast_le.mpr hik) h
  rw [G.adjMatrix_pow_apply_eq_zero_of_lt_edist hlt, mul_zero]

/-- **Forward pinching theorem for adjacency polynomials**: for any polynomial `p` of degree at most
`k` (over any commutative semiring `R` with `[Algebra R ℂ]`), any quantum distance-`k` coloring `P`
satisfies `pinching (blockDiagProj P) ((p(A_G) - diag(p(A_G))) ⊗ₖ 1) = 0`. -/
theorem IsQuantumDistColoring.pinching_aeval_adjMatrix_sub_diag_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {R : Type*} [CommSemiring R] [Algebra R ℂ] {p : R[X]} (hp : p.natDegree ≤ k) :
    Matrix.pinching (blockDiagProj P)
      ((Polynomial.aeval (G.adjMatrix ℂ) p -
        Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  refine hP.pinching_kronecker_one_eq_zero fun u v huv ↦ ?_
  rcases huv with rfl | hlt
  · simp
  · have huv_ne : u ≠ v := by
      rintro rfl
      simp at hlt
    simp [Matrix.sub_apply, aeval_adjMatrix_complex_apply_eq_zero_of_lt_edist hp hlt,
      Matrix.diagonal_apply_ne _ huv_ne]

/-- **Distance-`1` forward pinching corollary**: for an ordinary quantum coloring `P`,
`Matrix.pinching (blockDiagProj P) (G.adjMatrix ℂ ⊗ₖ 1) = 0`. -/
theorem IsQuantumColoring.pinching_adjMatrix_kronecker_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumColoring d c P) :
    Matrix.pinching (blockDiagProj P)
      (G.adjMatrix ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  have hdist : G.IsQuantumDistColoring 1 d c P := isQuantumDistColoring_one_iff.mpr hP
  have hpow := hdist.pinching_adjMatrix_pow_sub_diag_eq_zero (ℓ := 1) le_rfl
  have hdiag : Matrix.diagonal (G.adjMatrix ℂ ^ 1).diag = 0 := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  simpa [pow_one, hdiag] using hpow

/-- **Converse pinching theorem**: if a complete family `Q : Fin c → M_{V × Fin d}(ℂ)` of
orthogonal projections fixes all `Matrix.diagonal f ⊗ₖ 1` under pinching and pinches `M ⊗ₖ 1` to
`0` for a matrix `M` with `M u v ≠ 0` whenever `u ≠ v` and `G.edist u v ≤ k`, then `G` admits a
`(k, d, c)`-quantum distance-`k` coloring. -/
theorem exists_isQuantumDistColoring_of_pinching [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} (hd : 0 < d)
    {Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ}
    (hQ : ∀ s, IsStarProjection (Q s)) (hsum : ∑ s : Fin c, Q s = 1)
    (hdiag : ∀ f : V → ℂ,
      Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
        Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    {M : Matrix V V ℂ} (hM : ∀ u v, u ≠ v → G.edist u v ≤ k → M u v ≠ 0)
    (hpinch : Matrix.pinching Q (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0) :
    ∃ P : V → Fin c → Matrix (Fin d) (Fin d) ℂ, G.IsQuantumDistColoring k d c P := by
  have hcomm : ∀ s : Fin c, ∀ v : V,
      Commute (Q s) (Matrix.diagonal (fun u ↦ if u = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    fun s v ↦ Matrix.commute_of_pinching_eq_self hQ hsum (hdiag _) s
  have hQ_off : ∀ s : Fin c, ∀ u v : V, u ≠ v → ∀ a b : Fin d, Q s (u, a) (v, b) = 0 := by
    intro s u v huv a b
    have hmul := congrFun (congrFun (hcomm s v).eq (u, a)) (v, b)
    have hL : (Q s * (Matrix.diagonal (fun x ↦ if x = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ))) (u, a) (v, b) = Q s (u, a) (v, b) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [hxv]
      · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
    have hR : ((Matrix.diagonal (fun x ↦ if x = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) * Q s) (u, a) (v, b) = 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hux : u = x
      · subst hux; simp [huv]
      · simp [hux]
    exact hL.symm.trans (hmul.trans hR)
  let P : V → Fin c → Matrix (Fin d) (Fin d) ℂ := fun v s ↦ Matrix.of fun a b ↦ Q s (v, a) (v, b)
  have hQ_eq : ∀ s : Fin c, blockDiagProj P s = Q s := fun s ↦ by
    ext ⟨u, a⟩ ⟨v, b⟩
    simp only [blockDiagProj_apply, P, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, hQ_off s u v huv a b]
  have hP_proj : ∀ v s, IsStarProjection (P v s) := fun v s ↦ by
    refine ⟨?_, ?_⟩
    · change P v s * P v s = P v s
      ext a b
      have hsq := congrFun (congrFun (hQ s).isIdempotentElem.eq (v, a)) (v, b)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type] at hsq
      have hblock : (∑ x : V, ∑ e : Fin d, Q s (v, a) (x, e) * Q s (x, e) (v, b)) =
          (P v s * P v s) a b := by
        rw [Finset.sum_eq_single v]
        · simp [P, Matrix.mul_apply]
        · intro x _ hxv; simp [hQ_off s v x hxv.symm]
        · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
      rw [hblock] at hsq
      exact hsq
    · change (P v s)ᴴ = P v s
      ext a b
      simpa [P, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hQ s).isHermitian.eq (v, a)) (v, b)
  have hP_sum : ∀ v : V, ∑ s : Fin c, P v s = 1 := fun v ↦ by
    ext a b
    have h1 := congrFun (congrFun hsum (v, a)) (v, b)
    simpa [P, Matrix.sum_apply, Matrix.one_apply] using h1
  have hP_orth : ∀ u v s, u ≠ v → G.edist u v ≤ k → P u s * P v s = 0 := by
    intro u v s huv hed
    have hpinch' : Matrix.pinching (blockDiagProj P)
        (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
      have hfun : blockDiagProj P = Q := funext hQ_eq
      rwa [hfun]
    have hsum_zero : ∑ t : Fin c, P u t * P v t = 0 := by
      ext a b
      have he := congrFun (congrFun hpinch' (u, a)) (v, b)
      rw [pinching_blockDiagProj_kronecker_one_apply, Matrix.zero_apply, mul_eq_zero] at he
      exact he.resolve_left (hM u v huv hed)
    have htr_zero : ∑ t : Fin c, RCLike.re ((P u t)ᴴ * P v t).trace = 0 := by
      have htr := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ ↦ RCLike.re A.trace) hsum_zero
      simpa only [Matrix.trace_sum, map_sum, Matrix.trace_zero, map_zero,
        fun t ↦ (hP_proj u t).isHermitian.eq] using htr
    have hs_re : RCLike.re ((P u s)ᴴ * P v s).trace = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        Matrix.re_trace_conjTranspose_mul_nonneg_of_isStarProjection
          (hP_proj u t) (hP_proj v t)).mp htr_zero s (Finset.mem_univ s)
    have hsq : ((P u s * P v s)ᴴ * (P u s * P v s)).trace = ((P u s)ᴴ * P v s).trace := by
      have h1 : (P u s)ᴴ = P u s := (hP_proj u s).isHermitian.eq
      have h2 : (P v s)ᴴ = P v s := (hP_proj v s).isHermitian.eq
      have h3 : P u s * P u s = P u s := (hP_proj u s).isIdempotentElem.eq
      have h4 : P v s * P v s = P v s := (hP_proj v s).isIdempotentElem.eq
      calc ((P u s * P v s)ᴴ * (P u s * P v s)).trace
          = (P v s * (P u s * P u s) * P v s).trace := by
            simp only [Matrix.conjTranspose_mul, h1, h2, Matrix.mul_assoc]
        _ = ((P v s * P u s) * P v s).trace := by rw [h3]
        _ = (P v s * (P v s * P u s)).trace := Matrix.trace_mul_comm _ _
        _ = ((P v s * P v s) * P u s).trace := by rw [Matrix.mul_assoc]
        _ = (P v s * P u s).trace := by rw [h4]
        _ = (P u s * P v s).trace := Matrix.trace_mul_comm _ _
        _ = ((P u s)ᴴ * P v s).trace := by rw [h1]
    rw [← hsq, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      sq_eq_zero_iff, norm_eq_zero] at hs_re
    exact hs_re
  exact ⟨P, isQuantumDistColoring_iff.mpr ⟨hd, hP_proj, hP_sum, hP_orth⟩⟩

/-- **Converse pinching theorem for adjacency powers**: if `Q` fixes all `Matrix.diagonal f ⊗ₖ 1`
under pinching and pinches `(A_G^ℓ - diag(A_G^ℓ)) ⊗ₖ 1` to `0` for all `1 ≤ ℓ ≤ k`, then `G`
admits a `(k, d, c)`-quantum distance-`k` coloring. -/
theorem exists_isQuantumDistColoring_of_pinching_adjMatrix_pow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hd : 0 < d)
    {Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ}
    (hQ : ∀ s, IsStarProjection (Q s)) (hsum : ∑ s : Fin c, Q s = 1)
    (hdiag : ∀ f : V → ℂ,
      Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
        Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    (hpinch : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k →
      Matrix.pinching Q
        ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℂ)) = 0) :
    ∃ P : V → Fin c → Matrix (Fin d) (Fin d) ℂ, G.IsQuantumDistColoring k d c P := by
  let M : Matrix V V ℂ :=
    ∑ ℓ ∈ Finset.Icc 1 k, (G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag)
  have hM_pinch : Matrix.pinching Q (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
    have hM_kron : M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
        ∑ ℓ ∈ Finset.Icc 1 k,
          ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      dsimp [M]
      induction Finset.Icc 1 k using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.add_kronecker, ih, Finset.sum_insert ha]
    rw [hM_kron, Matrix.pinching_sum]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    exact hpinch ℓ hℓ.1 hℓ.2
  refine exists_isQuantumDistColoring_of_pinching hd hQ hsum hdiag (M := M) (fun u v huv hed ↦ ?_)
    hM_pinch
  have hreach : G.Reachable u v :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
  have hdist_pos : 1 ≤ G.dist u v := hreach.pos_dist_of_ne huv
  have hdist_le : G.dist u v ≤ k := by
    rw [← ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr hreach)] at hed
    exact Nat.cast_le.mp hed
  have hdist_mem : G.dist u v ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hdist_pos, hdist_le⟩
  have hM_val : M u v =
      ((∑ ℓ ∈ Finset.Icc 1 k, (G.finsetWalkLength ℓ u v).card : ℕ) : ℂ) := by
    simp only [M, Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv, sub_zero,
      G.adjMatrix_pow_apply_eq_card_walk (α := ℂ), card_set_walk_length_eq, Nat.cast_sum]
  rw [hM_val, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have hw_mem : w ∈ G.finsetWalkLength (G.dist u v) u v := mem_finsetWalkLength_iff.mpr hw
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨w, hw_mem⟩)
    (Finset.single_le_sum (f := fun ℓ ↦ (G.finsetWalkLength ℓ u v).card)
      (fun _ _ ↦ Nat.zero_le _) hdist_mem)

end PinchingCharacterization

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Sharpness of diagonal subtraction for `k ≥ 2`**: on `K_2 = ⊤ : SimpleGraph (Fin 2)` at
`k = 2, ℓ = 2`, there exists a `(2, 1, 2)`-quantum distance-`2` coloring whose block-diagonal
pinching of `(A^2) ⊗ₖ 1` is nonzero (since `(A^2)_00 = 1`). -/
theorem exists_quantumDistColoring_two_top_fin_two_pinching_adjMatrix_sq_ne_zero :
    ∃ (d c : ℕ) (P : Fin 2 → Fin c → Matrix (Fin d) (Fin d) ℂ),
      (⊤ : SimpleGraph (Fin 2)).IsQuantumDistColoring 2 d c P ∧
        Matrix.pinching (blockDiagProj P)
          (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ ^ 2) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℂ)) ≠ 0 := by
  let C : ((⊤ : SimpleGraph (Fin 2)).graphPower 2).Coloring (Fin 2) :=
    Coloring.mk id fun {u v} huv ↦ (graphPower_adj.mp huv).1
  let P : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun v h ↦ if C v = h then 1 else 0
  have hP : (⊤ : SimpleGraph (Fin 2)).IsQuantumDistColoring 2 1 2 P :=
    IsQuantumDistColoring.of_coloring C
  refine ⟨1, 2, P, hP, ?_⟩
  have hsq : (⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsq, Matrix.one_kronecker_one,
    Matrix.pinching_one (fun s ↦ (hP.isStarProjection_blockDiagProj s).isIdempotentElem)
      hP.sum_blockDiagProj_eq_one]
  intro h0
  have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
  simp at h00

/-- Negative witness: `K_2 = ⊤ : SimpleGraph (Fin 2)` is not quantum `1`-colorable. -/
theorem not_isQuantumColorable_one_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsQuantumColorable 1 := by
  rw [isQuantumColorable_one_iff]
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- Concrete distance-`2` quantum chromatic number on the `4`-cycle:
`(cycleGraph 4).quantumDistChromaticNumber 2 = 4`. -/
theorem quantumDistChromaticNumber_cycleGraph_four_two :
    (cycleGraph 4).quantumDistChromaticNumber 2 = 4 := by
  have htop : (cycleGraph 4).graphPower 2 = ⊤ := by
    ext u v
    simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
    intro huv
    have h01 : (cycleGraph 4).edist 0 1 = 1 := edist_eq_one_iff_adj.mpr (by decide)
    have h12 : (cycleGraph 4).edist 1 2 = 1 := edist_eq_one_iff_adj.mpr (by decide)
    have h23 : (cycleGraph 4).edist 2 3 = 1 := edist_eq_one_iff_adj.mpr (by decide)
    have h30 : (cycleGraph 4).edist 3 0 = 1 := edist_eq_one_iff_adj.mpr (by decide)
    have h10 : (cycleGraph 4).edist 1 0 = 1 := edist_comm.trans h01
    have h21 : (cycleGraph 4).edist 2 1 = 1 := edist_comm.trans h12
    have h32 : (cycleGraph 4).edist 3 2 = 1 := edist_comm.trans h23
    have h03 : (cycleGraph 4).edist 0 3 = 1 := edist_comm.trans h30
    have h02 : (cycleGraph 4).edist 0 2 ≤ 2 :=
      ((cycleGraph 4).edist_triangle (v := 1)).trans (by rw [h01, h12]; norm_num)
    have h13 : (cycleGraph 4).edist 1 3 ≤ 2 :=
      ((cycleGraph 4).edist_triangle (v := 2)).trans (by rw [h12, h23]; norm_num)
    have h20 : (cycleGraph 4).edist 2 0 ≤ 2 := edist_comm.trans_le h02
    have h31 : (cycleGraph 4).edist 3 1 ≤ 2 := edist_comm.trans_le h13
    fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · simp [h01]
    · exact h02
    · simp [h03]
    · simp [h10]
    · exact False.elim (huv rfl)
    · simp [h12]
    · exact h13
    · exact h20
    · simp [h21]
    · exact False.elim (huv rfl)
    · simp [h23]
    · simp [h30]
    · exact h31
    · simp [h32]
    · exact False.elim (huv rfl)
  rw [quantumDistChromaticNumber_def, htop, quantumChromaticNumber_top, Fintype.card_fin]

end Witnesses

end SimpleGraph
