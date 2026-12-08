module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.CertifiableDecomposition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Coordinate-Footprint Local Lemma and Single Wasteful Coloring Step Reduction

Combines the first-moment bounds from `NibbleExpectation`, the two-sided Gaussian concentration
bounds from `CertifiableDecomposition`, and the symmetric Lovász Local Lemma (`ReedLocalFinish` and
`LovaszLocalLemma`) to prove the deterministic single-step wasteful coloring state-transition
theorem on `TauCeti.UniformHypergraph`:

1. **Vertex-ball expansion and coordinate footprints**:
   `vertBall`, `coordVerts`, and `coordFootprint`, proving ball symmetry `mem_vertBall_symm_iff`,
   the overlap criterion `not_disjoint_vertBall_of_not_disjoint_coordFootprint`, and coordinate
   locality of `survivingList` and `puncturedSurvivingDegree`.
2. **Deviation scale and `n`-independent Local Lemma degree bound**:
   `nibbleStepDev`, proving `4 ≤ nibbleStepDev k ℓ Δ`, exact Gaussian tail simplification
   `1 / (Δ : ℝ) ^ 20`, and maximum dependency-digraph out-degree `≤ 24 * k ^ 5 * Δ ^ 6 * ℓ`
   independent of `#V`.
3. **Deterministic single-step list-coloring reduction**:
   `exists_wastefulColoring_step`, producing an uncolored linear subhypergraph `H'` of maximum
   degree `≤ Δ` and trimmed lists `L'` of exact size `ℓ'` and color-vertex degree `≤ D'` whose
   colorability implies `L`-list edge colorability of `H`.

## Main declarations

- `TauCeti.UniformHypergraph.vertBall`, `TauCeti.UniformHypergraph.coordVerts`,
  `TauCeti.UniformHypergraph.coordFootprint`,
  `TauCeti.UniformHypergraph.mem_coordFootprint_iff`,
  `TauCeti.UniformHypergraph.mem_vertBall_symm_iff`,
  `TauCeti.UniformHypergraph.not_disjoint_vertBall_of_not_disjoint_coordFootprint`.
- `TauCeti.UniformHypergraph.nibbleStepDev`,
  `TauCeti.UniformHypergraph.four_le_nibbleStepDev`,
  `TauCeti.UniformHypergraph.exists_wastefulColoring_step`,
  `TauCeti.UniformHypergraph.card_vertBall_fanoHypergraph_singleton`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UniformHypergraph

/-! ### 1. Vertex-Ball Expansion and Coordinate Footprints -/

section FootprintsAndLocality

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Unit hyperedge-neighborhood vertex ball `U ∪ edgeVerts (H.setIncEdges U)` around `U`. -/
def vertBall (H : UniformHypergraph k V) (U : Finset V) : Finset V :=
  U ∪ edgeVerts (H.setIncEdges U)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.vertBall`. -/
lemma vertBall_def (H : UniformHypergraph k V) (U : Finset V) :
    vertBall H U = U ∪ edgeVerts (H.setIncEdges U) :=
  rfl

/-- `U` is contained in `vertBall H U`. -/
theorem subset_vertBall (H : UniformHypergraph k V) (U : Finset V) :
    U ⊆ vertBall H U :=
  subset_union_left

/-- Any hyperedge `g ∈ H.edges` meeting `U` is contained in `vertBall H U`. -/
theorem subset_vertBall_of_not_disjoint {H : UniformHypergraph k V} {U g : Finset V}
    (hg : g ∈ H.edges) (hnd : ¬ Disjoint U g) :
    g ⊆ vertBall H U := fun _ hzg ↦
  mem_union_right _ (mem_edgeVerts_iff.mpr ⟨g, mem_setIncEdges_iff.mpr ⟨hg, hnd⟩, hzg⟩)

/-- Symmetry of `vertBall`: `x ∈ vertBall H U` if and only if `U` meets `vertBall H {x}`. -/
theorem mem_vertBall_symm_iff {H : UniformHypergraph k V} {U : Finset V} {x : V} :
    x ∈ vertBall H U ↔ ¬ Disjoint U (vertBall H {x}) := by
  rw [vertBall_def, mem_union, not_disjoint_iff]
  constructor
  · rintro (hxU | hxE)
    · exact ⟨x, hxU, subset_vertBall H {x} (mem_singleton_self x)⟩
    · rcases mem_edgeVerts_iff.mp hxE with ⟨g, hgI, hxg⟩
      rcases mem_setIncEdges_iff.mp hgI with ⟨hgH, hndU⟩
      obtain ⟨u, huU, hug⟩ := not_disjoint_iff.mp hndU
      refine ⟨u, huU, subset_vertBall_of_not_disjoint hgH ?_ hug⟩
      exact not_disjoint_iff.mpr ⟨x, mem_singleton_self x, hxg⟩
  · rintro ⟨u, huU, huB⟩
    rcases mem_union.mp huB with hu_eq | huE
    · rw [mem_singleton.mp hu_eq] at huU
      exact Or.inl huU
    · rcases mem_edgeVerts_iff.mp huE with ⟨g, hgI, hug⟩
      rcases mem_setIncEdges_iff.mp hgI with ⟨hgH, hnd_x⟩
      obtain ⟨x', hx'_eq, hx'g⟩ := not_disjoint_iff.mp hnd_x
      rw [mem_singleton.mp hx'_eq] at hx'g
      exact Or.inr (mem_edgeVerts_iff.mpr ⟨g,
        mem_setIncEdges_iff.mpr ⟨hgH, not_disjoint_iff.mpr ⟨u, huU, hug⟩⟩, hx'g⟩)

/-- Cardinality bound `#(vertBall H U) ≤ #U * (2 * k * Δ)` when `1 ≤ k`, `1 ≤ Δ`, and
`H.maxDegree ≤ Δ`. -/
theorem card_vertBall_le [Fintype V] [Nonempty V] {H : UniformHypergraph k V} {Δ : ℕ}
    (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hdeg : H.maxDegree ≤ Δ) (U : Finset V) :
    #(vertBall H U) ≤ #U * (2 * k * Δ) := by
  have hkΔ : 1 ≤ k * Δ := Nat.mul_pos hk hΔ
  calc #(vertBall H U)
      ≤ #U + #(edgeVerts (H.setIncEdges U)) := card_union_le _ _
    _ ≤ #U + #(H.setIncEdges U) * k :=
        Nat.add_le_add_left (card_edgeVerts_le (H.setIncEdges_subset_edges U)) #U
    _ ≤ #U + (#U * H.maxDegree) * k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right k (H.card_setIncEdges_le U)) #U
    _ ≤ #U + (#U * Δ) * k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.mul_le_mul_left #U hdeg)) #U
    _ = #U * (1 + k * Δ) := by ring
    _ ≤ #U * (2 * k * Δ) := by
        rw [show 2 * k * Δ = k * Δ + k * Δ by ring]
        exact Nat.mul_le_mul_left #U (by omega)

/-- Vertex support of a single coordinate `c : NibbleCoord H L`. -/
def coordVerts {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} :
    NibbleCoord H L → Finset V
  | Sum.inl h => h.1
  | Sum.inr (Sum.inl p) => p.1.1
  | Sum.inr (Sum.inr p) => {p.1}

/-- Finite coordinate footprint `{c | ¬ Disjoint (coordVerts c) W}` associated to `W : Finset V`. -/
def coordFootprint [Fintype V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (W : Finset V) : Finset (NibbleCoord H L) :=
  Finset.univ.filter fun c ↦ ¬ Disjoint (coordVerts c) W

/-- Overlapping coordinate footprints force `vertBall H W₁` to meet `W₂`. -/
theorem not_disjoint_vertBall_of_not_disjoint_coordFootprint [Fintype V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {W₁ W₂ : Finset V}
    (hnd : ¬ Disjoint (coordFootprint H L W₁) (coordFootprint H L W₂)) :
    ¬ Disjoint (vertBall H W₁) W₂ := by
  obtain ⟨c, hc₁, hc₂⟩ := not_disjoint_iff.mp hnd
  have h₁ : ¬ Disjoint (coordVerts c) W₁ := (mem_filter.mp hc₁).2
  have h₂ : ¬ Disjoint (coordVerts c) W₂ := (mem_filter.mp hc₂).2
  rcases c with ⟨h, hh⟩ | ⟨⟨⟨g, hg⟩, _⟩ | ⟨u, _⟩⟩
  · have hsub : h ⊆ vertBall H W₁ :=
      subset_vertBall_of_not_disjoint hh (fun hd ↦ h₁ hd.symm)
    obtain ⟨z, hzh, hzW₂⟩ := not_disjoint_iff.mp h₂
    exact not_disjoint_iff.mpr ⟨z, hsub hzh, hzW₂⟩
  · have hsub : g ⊆ vertBall H W₁ :=
      subset_vertBall_of_not_disjoint hg (fun hd ↦ h₁ hd.symm)
    obtain ⟨z, hzg, hzW₂⟩ := not_disjoint_iff.mp h₂
    exact not_disjoint_iff.mpr ⟨z, hsub hzg, hzW₂⟩
  · obtain ⟨z₁, hz₁_eq, hz₁W₁⟩ := not_disjoint_iff.mp h₁
    obtain ⟨z₂, hz₂_eq, hz₂W₂⟩ := not_disjoint_iff.mp h₂
    rw [mem_singleton.mp hz₁_eq] at hz₁W₁
    rw [mem_singleton.mp hz₂_eq] at hz₂W₂
    exact not_disjoint_iff.mpr ⟨u, subset_vertBall H W₁ hz₁W₁, hz₂W₂⟩

private lemma edgeRetains_congr_of_subset [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {W : Finset V} {ω₁ ω₂ : NibbleConfig H L}
    (hk : 1 ≤ k) (hEq : ∀ c ∈ coordFootprint H L W, ω₁ c = ω₂ c)
    {g : Finset V} (hg : g ∈ H.edges) (hgW : g ⊆ W) (δ : ℕ) :
    edgeRetains H L ω₁ g δ ↔ edgeRetains H L ω₂ g δ := by
  obtain ⟨u₀, hu₀g⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 1)
    (hk.trans_eq (H.edge_card g hg).symm))
  have hnd_gW : ¬ Disjoint g W := not_disjoint_iff.mpr ⟨u₀, hu₀g, hgW hu₀g⟩
  have htent_g : tentativeChoice ω₁ g = tentativeChoice ω₂ g := by
    have hc : (Sum.inl ⟨g, hg⟩ : NibbleCoord H L) ∈ coordFootprint H L W :=
      mem_filter.mpr ⟨mem_univ _, hnd_gW⟩
    simp only [tentativeChoice_of_mem _ hg, hEq _ hc]
  have hret_g : retCoin ω₁ g δ = retCoin ω₂ g δ := by
    by_cases hδP : δ ∈ nibblePalette H L
    · have hc : (Sum.inr (Sum.inl (⟨g, hg⟩, ⟨δ, hδP⟩)) : NibbleCoord H L) ∈
          coordFootprint H L W := mem_filter.mpr ⟨mem_univ _, hnd_gW⟩
      simp only [retCoin_of_mem _ hg hδP, hEq _ hc]
    · have hn : ¬ (g ∈ H.edges ∧ δ ∈ nibblePalette H L) := fun h ↦ hδP h.2
      rw [retCoin_def, retCoin_def, dite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        dite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  have hnbr_eq : ∀ h ∈ H.colorConflictNeighbors L g δ,
      tentativeChoice ω₁ h = tentativeChoice ω₂ h := by
    intro h hh_nbr
    rcases mem_colorConflictNeighbors_iff.mp hh_nbr with ⟨hhH, _, hnd_gh, _⟩
    obtain ⟨z, hzg, hzh⟩ := not_disjoint_iff.mp hnd_gh
    have hc : (Sum.inl ⟨h, hhH⟩ : NibbleCoord H L) ∈ coordFootprint H L W :=
      mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨z, hzh, hgW hzg⟩⟩
    simp only [tentativeChoice_of_mem _ hhH, hEq _ hc]
  simp only [edgeRetains_def, htent_g, hret_g]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun h hh ↦ by rw [hnbr_eq h hh]

private lemma vertexForbid_congr_of_mem [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {U W : Finset V} {ω₁ ω₂ : NibbleConfig H L}
    (hk : 1 ≤ k) (hUW : vertBall H U ⊆ W) (hEq : ∀ c ∈ coordFootprint H L W, ω₁ c = ω₂ c)
    {u : V} (huU : u ∈ U) (γ : ℕ) :
    vertexForbid H L ω₁ u γ ↔ vertexForbid H L ω₂ u γ := by
  have huW : u ∈ W := hUW (subset_vertBall H U huU)
  have hph : phantomCoin ω₁ u γ = phantomCoin ω₂ u γ := by
    by_cases hγP : γ ∈ nibblePalette H L
    · have hc : (Sum.inr (Sum.inr (u, ⟨γ, hγP⟩)) : NibbleCoord H L) ∈ coordFootprint H L W :=
        mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨u, mem_singleton_self u, huW⟩⟩
      simp only [phantomCoin_of_mem _ u hγP, hEq _ hc]
    · simp only [phantomCoin_def, dite_eq_right_iff.mpr fun h ↦ (hγP h).elim]
  simp only [vertexForbid_def, vertexRetains_def, hph]
  refine or_congr (exists_congr fun g ↦ and_congr_right fun hg_inc ↦ ?_) Iff.rfl
  rcases mem_colorIncEdges_iff.mp hg_inc with ⟨hgH, hug, _⟩
  have hgW : g ⊆ W :=
    (subset_vertBall_of_not_disjoint hgH (not_disjoint_iff.mpr ⟨u, huU, hug⟩)).trans hUW
  exact edgeRetains_congr_of_subset hk hEq hgH hgW γ

private lemma survivingList_eq_of_coordFootprint [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {e : Finset V} {ω₁ ω₂ : NibbleConfig H L}
    (hk : 1 ≤ k) (hEq : ∀ c ∈ coordFootprint H L (vertBall H e), ω₁ c = ω₂ c) :
    survivingList H L ω₁ e = survivingList H L ω₂ e := by
  ext γ
  simp only [mem_survivingList_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun u hu ↦
    not_congr (vertexForbid_congr_of_mem hk Subset.rfl hEq hu γ)

private lemma puncturedSurvivingDegree_eq_of_coordFootprint [Fintype V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {v : V} {γ : ℕ}
    {ω₁ ω₂ : NibbleConfig H L} (hk : 1 ≤ k)
    (hEq : ∀ c ∈ coordFootprint H L (vertBall H (edgeVerts (H.incEdges v))), ω₁ c = ω₂ c) :
    puncturedSurvivingDegree H L ω₁ v γ = puncturedSurvivingDegree H L ω₂ v γ := by
  let U_v := edgeVerts (H.incEdges v)
  rw [puncturedSurvivingDegree_def, puncturedSurvivingDegree_def]
  congr 1
  ext f
  rw [@Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _)]
  refine and_congr_right fun hf_inc ↦ ?_
  rcases mem_colorIncEdges_iff.mp hf_inc with ⟨hfH, hvf, _⟩
  have hf_subU : f ⊆ U_v := fun z hzf ↦
    mem_edgeVerts_iff.mpr ⟨f, mem_incEdges_iff.mpr ⟨hfH, hvf⟩, hzf⟩
  have hf_subW : f ⊆ vertBall H U_v := hf_subU.trans (subset_vertBall H U_v)
  have hcol_iff : edgeOfficiallyColored H L ω₁ f ↔ edgeOfficiallyColored H L ω₂ f := by
    simp only [edgeOfficiallyColored_def]
    exact exists_congr fun δ ↦ and_congr_right fun _ ↦
      edgeRetains_congr_of_subset hk hEq hfH hf_subW δ
  refine and_congr (not_congr hcol_iff) (forall₂_congr fun w hw ↦ not_congr ?_)
  exact vertexForbid_congr_of_mem hk Subset.rfl hEq (hf_subU (mem_erase.mp hw).2) γ

end FootprintsAndLocality

/-! ### 2. Deviation Scale and Local-Lemma Single-Step Reduction -/

section SingleStepReduction

/-- Single-step Gaussian concentration deviation scale
`sqrt (80 * nibbleConcConst k * ℓ * log Δ)`. -/
noncomputable def nibbleStepDev (k ℓ Δ : ℕ) : ℝ :=
  Real.sqrt (80 * nibbleConcConst k * (ℓ : ℝ) * Real.log (Δ : ℝ))

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleStepDev`. -/
lemma nibbleStepDev_def (k ℓ Δ : ℕ) :
    nibbleStepDev k ℓ Δ = Real.sqrt (80 * nibbleConcConst k * (ℓ : ℝ) * Real.log (Δ : ℝ)) :=
  rfl

/-- `nibbleStepDev k ℓ Δ` is always nonnegative. -/
theorem nibbleStepDev_nonneg (k ℓ Δ : ℕ) : 0 ≤ nibbleStepDev k ℓ Δ :=
  Real.sqrt_nonneg _

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : -(1 / 2 : ℝ) + 1 ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hm
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log hexp_pos h2

/-- Whenever `1 ≤ ℓ` and `2 ≤ Δ`, `4 ≤ nibbleStepDev k ℓ Δ`. -/
theorem four_le_nibbleStepDev (k : ℕ) {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ) (hΔ2 : 2 ≤ Δ) :
    4 ≤ nibbleStepDev k ℓ Δ := by
  rw [nibbleStepDev_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hlog : (1 / 2 : ℝ) ≤ Real.log (Δ : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hΔ2))
  have hc_ge : 2304 ≤ nibbleConcConst k := by
    rw [nibbleConcConst_def]
    have h9 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    have hk5 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 5 :=
      one_le_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [show (0 : ℝ) ≤ k by positivity])
    have hprod : (1 : ℝ) ≤ (9 ^ k : ℝ) * ((k + 1 : ℝ) ^ 5) :=
      one_le_mul_of_one_le_of_one_le h9 hk5
    linarith
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hmul1 : (2304 : ℝ) ≤ nibbleConcConst k * (ℓ : ℝ) := by nlinarith
  nlinarith

private lemma exp_neg_sq_nibbleStepDev (k : ℕ) {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ) (hΔ2 : 2 ≤ Δ) :
    Real.exp (-((nibbleStepDev k ℓ Δ) ^ 2) / (4 * nibbleConcConst k * (ℓ : ℝ))) =
      1 / ((Δ : ℝ) ^ 20) := by
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hrad_nn : 0 ≤ 80 * nibbleConcConst k * (ℓ : ℝ) * Real.log (Δ : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (nibbleConcConst_pos k).le)
      (Nat.cast_nonneg ℓ)) (Real.log_nonneg hΔ1)
  rw [nibbleStepDev_def, Real.sq_sqrt hrad_nn]
  have hc_ne : nibbleConcConst k ≠ 0 := (nibbleConcConst_pos k).ne'
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
  have hdiv : -(80 * nibbleConcConst k * (ℓ : ℝ) * Real.log (Δ : ℝ)) /
      (4 * nibbleConcConst k * (ℓ : ℝ)) = -(((20 : ℕ) : ℝ) * Real.log (Δ : ℝ)) := by
    field_simp [hc_ne, hℓ_ne]
    ring
  rw [hdiv, ← Real.log_pow (Δ : ℝ) 20, Real.exp_neg, Real.exp_log (pow_pos hΔ_pos 20), one_div]

private lemma nonempty_iInter_compl_of_real_pos {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ι → Set Ω} {J : Finset ι} (hpos : 0 < P.real (⋂ i ∈ J, (A i)ᶜ)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i := by
  have hne : (⋂ i ∈ J, (A i)ᶜ).Nonempty := by
    by_contra hemp
    have hz : P.real (⋂ i ∈ J, (A i)ᶜ) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty]
    linarith
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, fun i hi ↦ Set.mem_iInter₂.mp hω i hi⟩

private abbrev StepIdx (V : Type*) : Type _ :=
  Finset V ⊕ (V × ℕ)

private def stepEventVerts {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V) :
    StepIdx V → Finset V
  | Sum.inl e => vertBall H e
  | Sum.inr p => vertBall H (edgeVerts (H.incEdges p.1))

private def stepActiveSet {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) : Finset (StepIdx V) :=
  (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    ((Finset.univ : Finset V).biUnion fun v ↦
      ((H.incEdges v).biUnion L).map
        ⟨fun γ ↦ Sum.inr (v, γ), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩)

private lemma mem_stepActiveSet_inl_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {e : Finset V} :
    Sum.inl e ∈ stepActiveSet H L ↔ e ∈ H.edges := by
  simp [stepActiveSet]

private lemma mem_stepActiveSet_inr_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {v : V} {γ : ℕ} :
    Sum.inr (v, γ) ∈ stepActiveSet H L ↔ γ ∈ (H.incEdges v).biUnion L := by
  simp only [stepActiveSet, mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
    and_false, exists_false, false_or, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨_, _, hγ', hEq⟩ ↦
    (Prod.mk.inj (Sum.inr.inj hEq)).1 ▸ (Prod.mk.inj (Sum.inr.inj hEq)).2 ▸ hγ',
    fun hγ ↦ ⟨v, γ, hγ, rfl⟩⟩

private lemma card_stepEventVerts_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {Δ : ℕ}
    (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hdeg : H.maxDegree ≤ Δ) {i : StepIdx V}
    (hi : i ∈ stepActiveSet H L) :
    #(stepEventVerts H i) ≤ 2 * k ^ 2 * Δ ^ 2 := by
  rcases i with e | ⟨v, γ⟩
  · have he : e ∈ H.edges := mem_stepActiveSet_inl_iff.mp hi
    calc #(vertBall H e)
        ≤ #e * (2 * k * Δ) := card_vertBall_le hk hΔ hdeg e
      _ = 2 * k ^ 2 * Δ := by
          rw [H.edge_card e he]
          ring
      _ ≤ 2 * k ^ 2 * Δ ^ 2 := by
          have hΔ_sq : Δ ≤ Δ ^ 2 := le_self_pow₀ hΔ (by decide)
          exact Nat.mul_le_mul_left (2 * k ^ 2) hΔ_sq
  · have hU_le : #(edgeVerts (H.incEdges v)) ≤ Δ * k := by
      calc #(edgeVerts (H.incEdges v))
          ≤ #(H.incEdges v) * k := card_edgeVerts_le fun _ hf ↦ (mem_incEdges_iff.mp hf).1
        _ ≤ Δ * k := by
            rw [← degree_def]
            exact Nat.mul_le_mul_right k ((H.degree_le_maxDegree v).trans hdeg)
    calc #(vertBall H (edgeVerts (H.incEdges v)))
        ≤ #(edgeVerts (H.incEdges v)) * (2 * k * Δ) := card_vertBall_le hk hΔ hdeg _
      _ ≤ (Δ * k) * (2 * k * Δ) := Nat.mul_le_mul_right _ hU_le
      _ = 2 * k ^ 2 * Δ ^ 2 := by ring

private lemma card_stepActiveSet_touch_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ℓ Δ : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hΔ : 1 ≤ Δ) (hdeg : H.maxDegree ≤ Δ)
    (hL : ∀ e ∈ H.edges, #(L e) = ℓ) (x : V) :
    #((stepActiveSet H L).filter fun j ↦ x ∈ stepEventVerts H j) ≤ 6 * k ^ 2 * Δ ^ 3 * ℓ := by
  let touchEdge : Finset (StepIdx V) :=
    (H.setIncEdges (vertBall H {x})).map ⟨Sum.inl, Sum.inl_injective⟩
  let touchDeg : Finset (StepIdx V) :=
    (vertBall H (vertBall H {x})).biUnion fun v ↦
      ((H.incEdges v).biUnion L).map
        ⟨fun γ ↦ Sum.inr (v, γ), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hsub : ((stepActiveSet H L).filter fun j ↦ x ∈ stepEventVerts H j) ⊆
      touchEdge ∪ touchDeg := by
    intro j hj
    rcases mem_filter.mp hj with ⟨hjJ, hxj⟩
    rcases j with e | ⟨v, γ⟩
    · have heH : e ∈ H.edges := mem_stepActiveSet_inl_iff.mp hjJ
      have hnd : ¬ Disjoint (vertBall H {x}) e :=
        fun hd ↦ (mem_vertBall_symm_iff.mp hxj) hd.symm
      exact mem_union_left _ (mem_map.mpr ⟨e, mem_setIncEdges_iff.mpr ⟨heH, hnd⟩, rfl⟩)
    · have hγ_mem : γ ∈ (H.incEdges v).biUnion L := mem_stepActiveSet_inr_iff.mp hjJ
      obtain ⟨y, hyU, hyB⟩ := not_disjoint_iff.mp (mem_vertBall_symm_iff.mp hxj)
      obtain ⟨f, hf_inc, hyf⟩ := mem_edgeVerts_iff.mp hyU
      rcases mem_incEdges_iff.mp hf_inc with ⟨hfH, hvf⟩
      have hv_ball : v ∈ vertBall H (vertBall H {x}) :=
        subset_vertBall_of_not_disjoint hfH (not_disjoint_iff.mpr ⟨y, hyB, hyf⟩) hvf
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv_ball, mem_map.mpr ⟨γ, hγ_mem, rfl⟩⟩)
  have hBx_le : #(vertBall H {x}) ≤ 2 * k * Δ := by
    simpa only [card_singleton, one_mul] using card_vertBall_le hk hΔ hdeg {x}
  have hE_le : #touchEdge ≤ 2 * k * Δ ^ 2 := by
    dsimp only [touchEdge]
    rw [card_map]
    calc #(H.setIncEdges (vertBall H {x}))
        ≤ #(vertBall H {x}) * H.maxDegree := H.card_setIncEdges_le _
      _ ≤ (2 * k * Δ) * Δ := Nat.mul_le_mul hBx_le hdeg
      _ = 2 * k * Δ ^ 2 := by ring
  have hD_le : #touchDeg ≤ 4 * k ^ 2 * Δ ^ 3 * ℓ := by
    have hBB_le : #(vertBall H (vertBall H {x})) ≤ 4 * k ^ 2 * Δ ^ 2 := by
      calc #(vertBall H (vertBall H {x}))
          ≤ #(vertBall H {x}) * (2 * k * Δ) := card_vertBall_le hk hΔ hdeg _
        _ ≤ (2 * k * Δ) * (2 * k * Δ) := Nat.mul_le_mul_right _ hBx_le
        _ = 4 * k ^ 2 * Δ ^ 2 := by ring
    have hL_v : ∀ v : V, #((H.incEdges v).biUnion L) ≤ Δ * ℓ := fun v ↦ by
      calc #((H.incEdges v).biUnion L)
          ≤ ∑ f ∈ H.incEdges v, #(L f) := card_biUnion_le
        _ = ∑ _f ∈ H.incEdges v, ℓ :=
            sum_congr rfl fun f hf ↦ hL f (mem_incEdges_iff.mp hf).1
        _ = #(H.incEdges v) * ℓ := by rw [sum_const, smul_eq_mul]
        _ ≤ Δ * ℓ := by
            rw [← degree_def]
            exact Nat.mul_le_mul_right ℓ ((H.degree_le_maxDegree v).trans hdeg)
    calc #touchDeg
        ≤ ∑ v ∈ vertBall H (vertBall H {x}),
            #(((H.incEdges v).biUnion L).map
              ⟨fun γ ↦ Sum.inr (v, γ), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) :=
          card_biUnion_le
      _ ≤ ∑ _v ∈ vertBall H (vertBall H {x}), (Δ * ℓ) := by
          refine sum_le_sum fun v _ ↦ ?_
          rw [card_map]
          exact hL_v v
      _ = #(vertBall H (vertBall H {x})) * (Δ * ℓ) := by rw [sum_const, smul_eq_mul]
      _ ≤ (4 * k ^ 2 * Δ ^ 2) * (Δ * ℓ) := Nat.mul_le_mul_right _ hBB_le
      _ = 4 * k ^ 2 * Δ ^ 3 * ℓ := by ring
  have hdom : 2 * k * Δ ^ 2 ≤ 2 * k ^ 2 * Δ ^ 3 * ℓ := by
    calc 2 * k * Δ ^ 2
        = (2 * k * Δ ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 * k ^ 2 * Δ ^ 3) * ℓ := by
          refine Nat.mul_le_mul ?_ hℓ
          calc 2 * k * Δ ^ 2 = 2 * (k * 1) * (Δ ^ 2 * 1) := by ring
            _ ≤ 2 * (k * k) * (Δ ^ 2 * Δ) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hk))
                  (Nat.mul_le_mul_left (Δ ^ 2) hΔ)
            _ = 2 * k ^ 2 * Δ ^ 3 := by ring
      _ = 2 * k ^ 2 * Δ ^ 3 * ℓ := by ring
  calc #((stepActiveSet H L).filter fun j ↦ x ∈ stepEventVerts H j)
      ≤ #(touchEdge ∪ touchDeg) := card_le_card hsub
    _ ≤ #touchEdge + #touchDeg := card_union_le _ _
    _ ≤ 2 * k * Δ ^ 2 + 4 * k ^ 2 * Δ ^ 3 * ℓ := add_le_add hE_le hD_le
    _ ≤ 6 * k ^ 2 * Δ ^ 3 * ℓ := (Nat.add_le_add_right hdom _).trans_eq (by ring)

/-- **Deterministic Single Wasteful Coloring Step Theorem**: if `H` is a linear `k`-uniform
hypergraph (`1 ≤ k`) of maximum degree `≤ Δ` (`2 ≤ Δ`) with uniform list size `ℓ` (`4*(k+1)^4 ≤ ℓ`),
color-vertex degrees `≤ D ≤ ℓ`, step intensity `0 ≤ θ ≤ 1 / 2`, and `96 * 3^k * exp 16 * k^5 * ℓ ≤
Δ ^ 14`, then for any `ℓ', D' : ℕ` within the concentrated expectation bounds, there exist a linear
subhypergraph `H'` (`H'.maxDegree ≤ Δ`) and trimmed lists `L'` (`#(L' e) = ℓ'` on `H'.edges`,
`H'.colorDegree L' v γ ≤ D'`) such that `L'`-list colorability of `H'` implies `L`-list colorability
of `H`. -/
theorem exists_wastefulColoring_step {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D Δ ℓ' D' : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hΔ2 : 2 ≤ Δ) (hdeg : H.maxDegree ≤ Δ)
    (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ) (hL : ∀ e ∈ H.edges, #(L e) = ℓ)
    (hD : ∀ v : V, ∀ γ : ℕ, H.colorDegree L v γ ≤ D) (hDℓ : D ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    (hLLL : 96 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5) * (ℓ : ℝ) ≤ (Δ : ℝ) ^ 14)
    (hℓ' : (ℓ' : ℝ) ≤ (ℓ : ℝ) * (1 - nibbleForbidProb k ℓ D θ) ^ k -
      nibbleExpError k - nibbleStepDev k ℓ Δ)
    (hD' : (D : ℝ) * (1 - nibbleColoredProb k ℓ D θ) *
      (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
        nibbleExpError k + nibbleStepDev k ℓ Δ ≤ (D' : ℝ)) :
    ∃ (H' : UniformHypergraph k V) (L' : Finset V → Finset ℕ),
      H'.IsLinear ∧ H'.maxDegree ≤ Δ ∧
      (∀ e ∈ H'.edges, #(L' e) = ℓ') ∧
      (∀ v : V, ∀ γ : ℕ, H'.colorDegree L' v γ ≤ D') ∧
      ((∃ c' : Finset V → ℕ, H'.IsListEdgeColoring L' c') →
        ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c) := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  have hΔ1 : 1 ≤ Δ := by omega
  let P := nibbleMeasure H L ℓ D θ
  let s : ℝ := nibbleStepDev k ℓ Δ
  have hs4 : 4 ≤ s := four_le_nibbleStepDev k hℓ hΔ2
  let J : Finset (StepIdx V) := stepActiveSet H L
  let S_supp : StepIdx V → Finset (NibbleCoord H L) :=
    fun i ↦ coordFootprint H L (stepEventVerts H i)
  let A : StepIdx V → Set (NibbleConfig H L) := fun i ↦
    match i with
    | Sum.inl e =>
        {ω | s ≤ |(#(survivingList H L ω e) : ℝ) -
          ∫ y, (#(survivingList H L y e) : ℝ) ∂P|}
    | Sum.inr p =>
        {ω | s ≤ |(puncturedSurvivingDegree H L ω p.1 p.2 : ℝ) -
          ∫ y, (puncturedSurvivingDegree H L y p.1 p.2 : ℝ) ∂P|}
  let D_dep : Digraph (StepIdx V) := ⟨fun i j ↦ ¬ Disjoint (S_supp i) (S_supp j)⟩
  have hdep : IsEventDependencyDigraph D_dep A P := by
    dsimp only [P]
    rw [nibbleMeasure_def]
    refine isEventDependencyDigraph_pi_of_finset_support
      (nibbleCoordMeasure H L ℓ D θ) S_supp ?_ fun _ _ _ hnd ↦ hnd
    intro i ω₁ ω₂ hEq
    rcases i with e | ⟨v, γ⟩
    · simp only [A, Set.mem_ofPred_eq, survivingList_eq_of_coordFootprint hk hEq]
    · simp only [A, Set.mem_ofPred_eq, puncturedSurvivingDegree_eq_of_coordFootprint hk hEq]
  let p_bad : ℝ := (3 ^ k : ℝ) * Real.exp 16 * (1 / ((Δ : ℝ) ^ 20))
  have hp_bound : ∀ i ∈ J, P.real (A i) ≤ p_bad := by
    intro i hi
    rcases i with e | ⟨v, γ⟩
    · have he : e ∈ H.edges := mem_stepActiveSet_inl_iff.mp hi
      have hb := measureReal_abs_card_survivingList_sub_integral_ge
        (D := D) (θ := θ) hk hℓ he (hL e he) hs4
      simpa only [P, A, s, exp_neg_sq_nibbleStepDev k hℓ hΔ2, p_bad] using hb
    · have hb := measureReal_abs_puncturedSurvivingDegree_sub_integral_ge
        (θ := θ) hlin hk hℓ hD hDℓ v γ (s := s) (by linarith)
      have hden_le : -(s ^ 2) / (nibbleConcConst k * (ℓ : ℝ)) ≤
          -(s ^ 2) / (4 * nibbleConcConst k * (ℓ : ℝ)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        have hpos : 0 < nibbleConcConst k * (ℓ : ℝ) :=
          mul_pos (nibbleConcConst_pos k) (Nat.cast_pos.mpr hℓ)
        exact div_le_div_of_nonneg_left (sq_nonneg s) hpos (by linarith)
      have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hden_le) (by positivity))
      simpa only [P, A, s, exp_neg_sq_nibbleStepDev k hℓ hΔ2, p_bad] using hb'
  let d_max : ℕ := 24 * k ^ 5 * Δ ^ 6 * ℓ
  have hd_one : 1 ≤ d_max :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)) (Nat.pow_pos hΔ1)) hℓ
  have hdeg_bound : ∀ i ∈ J, #(D_dep.outNeighborFinsetIn J i) ≤ d_max := by
    intro i hi
    let B_i : Finset V := vertBall H (stepEventVerts H i)
    have hBi_le : #B_i ≤ 4 * k ^ 3 * Δ ^ 3 := by
      calc #B_i ≤ #(stepEventVerts H i) * (2 * k * Δ) := card_vertBall_le hk hΔ1 hdeg _
        _ ≤ (2 * k ^ 2 * Δ ^ 2) * (2 * k * Δ) :=
            Nat.mul_le_mul_right _ (card_stepEventVerts_le hk hΔ1 hdeg hi)
        _ = 4 * k ^ 3 * Δ ^ 3 := by ring
    have hsub : D_dep.outNeighborFinsetIn J i ⊆
        B_i.biUnion (fun x ↦ J.filter fun j ↦ x ∈ stepEventVerts H j) := by
      intro j hj
      rcases Digraph.mem_outNeighborFinsetIn.mp hj with ⟨hjJ, _, hadj⟩
      obtain ⟨x, hxB, hxj⟩ := not_disjoint_iff.mp
        (not_disjoint_vertBall_of_not_disjoint_coordFootprint hadj)
      exact mem_biUnion.mpr ⟨x, hxB, mem_filter.mpr ⟨hjJ, hxj⟩⟩
    calc #(D_dep.outNeighborFinsetIn J i)
        ≤ #(B_i.biUnion fun x ↦ J.filter fun j ↦ x ∈ stepEventVerts H j) := card_le_card hsub
      _ ≤ ∑ x ∈ B_i, #(J.filter fun j ↦ x ∈ stepEventVerts H j) := card_biUnion_le
      _ ≤ ∑ _x ∈ B_i, (6 * k ^ 2 * Δ ^ 3 * ℓ) :=
          sum_le_sum fun x _ ↦ card_stepActiveSet_touch_le hk hℓ hΔ1 hdeg hL x
      _ = #B_i * (6 * k ^ 2 * Δ ^ 3 * ℓ) := by rw [sum_const, smul_eq_mul]
      _ ≤ (4 * k ^ 3 * Δ ^ 3) * (6 * k ^ 2 * Δ ^ 3 * ℓ) := Nat.mul_le_mul_right _ hBi_le
      _ = d_max := by
          dsimp only [d_max]
          ring
  have hlll_crit : 4 * p_bad * (d_max : ℝ) ≤ 1 := by
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
    dsimp only [p_bad, d_max]
    push_cast
    rw [show 4 * ((3 ^ k : ℝ) * Real.exp 16 * (1 / (Δ : ℝ) ^ 20)) *
        (24 * (k : ℝ) ^ 5 * (Δ : ℝ) ^ 6 * (ℓ : ℝ)) =
      (96 * (3 ^ k : ℝ) * Real.exp 16 * (k : ℝ) ^ 5 * (ℓ : ℝ) * (Δ : ℝ) ^ 6) /
        ((Δ : ℝ) ^ 20) by ring]
    rw [div_le_one (pow_pos hΔ_pos 20)]
    calc 96 * (3 ^ k : ℝ) * Real.exp 16 * (k : ℝ) ^ 5 * (ℓ : ℝ) * (Δ : ℝ) ^ 6
        ≤ (Δ : ℝ) ^ 14 * (Δ : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hLLL (pow_nonneg hΔ_pos.le 6)
      _ = (Δ : ℝ) ^ 20 := by ring
  obtain ⟨ω₀, hω₀⟩ := nonempty_iInter_compl_of_real_pos
    (symmetric_lovasz_local_lemma_four_mul_pos hdep hd_one hp_bound hdeg_bound hlll_crit)
  let H' : UniformHypergraph k V := uncoloredHypergraph H L ω₀
  have hH'_sub : H'.edges ⊆ H.edges := uncoloredHypergraph_edges_subset H L ω₀
  have hH'_lin : H'.IsLinear := hlin.subset hH'_sub
  have hH'_deg : H'.maxDegree ≤ Δ := by
    refine (H'.maxDegree_le_of_forall_degree_le fun v ↦ ?_).trans hdeg
    refine (show H'.degree v ≤ H.degree v from ?_).trans (H.degree_le_maxDegree v)
    rw [degree_def, degree_def]
    refine card_le_card fun f hf ↦ ?_
    rcases mem_incEdges_iff.mp hf with ⟨hf', hvf⟩
    exact mem_incEdges_iff.mpr ⟨hH'_sub hf', hvf⟩
  have hsurv_ge : ∀ e ∈ H'.edges, ℓ' ≤ #(survivingList H L ω₀ e) := by
    intro e he'
    have he : e ∈ H.edges := hH'_sub he'
    have hnot : ω₀ ∉ A (Sum.inl e) := hω₀ (Sum.inl e) (mem_stepActiveSet_inl_iff.mpr he)
    dsimp only [A, Set.mem_ofPred_eq] at hnot
    have hlt_abs : |(#(survivingList H L ω₀ e) : ℝ) -
        ∫ y, (#(survivingList H L y e) : ℝ) ∂P| < s := not_le.mp hnot
    have hexp_ge := integral_card_survivingList_ge hlin hk hℓ_big hL hD hDℓ hθ0 hθ_half he
    have hltR : (ℓ' : ℝ) < (#(survivingList H L ω₀ e) : ℝ) := by
      linarith [(abs_lt.mp hlt_abs).1]
    exact_mod_cast hltR.le
  have hex_trim : ∀ e : Finset V,
      ∃ t : Finset ℕ, e ∈ H'.edges → t ⊆ survivingList H L ω₀ e ∧ #t = ℓ' := fun e ↦
    if he' : e ∈ H'.edges then
      let ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (hsurv_ge e he')
      ⟨t, fun _ ↦ ⟨ht, hcard⟩⟩
    else ⟨∅, fun he'' ↦ (he' he'').elim⟩
  choose L' hL' using hex_trim
  have hD'_bound : ∀ v : V, ∀ γ : ℕ, H'.colorDegree L' v γ ≤ D' := by
    intro v γ
    have hmono : H'.colorDegree L' v γ ≤ puncturedSurvivingDegree H L ω₀ v γ :=
      (colorDegree_mono_list (fun e he' ↦ (hL' e he').1) v γ).trans
        (colorDegree_uncolored_survivingList_le H L ω₀ v γ)
    suffices hpunc_le : puncturedSurvivingDegree H L ω₀ v γ ≤ D' from hmono.trans hpunc_le
    by_cases hγ_act : γ ∈ (H.incEdges v).biUnion L
    · have hnot : ω₀ ∉ A (Sum.inr (v, γ)) :=
        hω₀ (Sum.inr (v, γ)) (mem_stepActiveSet_inr_iff.mpr hγ_act)
      dsimp only [A, Set.mem_ofPred_eq] at hnot
      have hlt_abs : |(puncturedSurvivingDegree H L ω₀ v γ : ℝ) -
          ∫ y, (puncturedSurvivingDegree H L y v γ : ℝ) ∂P| < s := not_le.mp hnot
      have hexp_le := integral_puncturedSurvivingDegree_le hlin hk hℓ_big hL hD hDℓ hθ0 hθ_half v γ
      have hleR : (puncturedSurvivingDegree H L ω₀ v γ : ℝ) ≤ (D' : ℝ) := by
        linarith [(abs_lt.mp hlt_abs).2]
      exact_mod_cast hleR
    · have hemp : H.colorIncEdges L v γ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro f hf
        rcases mem_colorIncEdges_iff.mp hf with ⟨hfH, hvf, hγf⟩
        exact hγ_act (mem_biUnion.mpr ⟨f, mem_incEdges_iff.mpr ⟨hfH, hvf⟩, hγf⟩)
      have hz : puncturedSurvivingDegree H L ω₀ v γ = 0 := by
        rw [puncturedSurvivingDegree_def, hemp]
        simp
      rw [hz]
      exact Nat.zero_le D'
  refine ⟨H', L', hH'_lin, hH'_deg, fun e he' ↦ (hL' e he').2, hD'_bound, ?_⟩
  rintro ⟨c', hc'⟩
  exact exists_isListEdgeColoring_of_uncolored (hc'.mono_list fun e he' ↦ (hL' e he').1)

/-- Concrete ground check on `fanoHypergraph`: the vertex `1`-ball around `{0}` covers all `7`
vertices of the Fano plane (`#(vertBall fanoHypergraph {0}) = 7`). -/
theorem card_vertBall_fanoHypergraph_singleton :
    #(vertBall fanoHypergraph ({0} : Finset (Fin 7))) = 7 := by
  refine le_antisymm ((card_le_univ _).trans_eq (Fintype.card_fin 7)) ?_
  let S := (fanoHypergraph.incEdges 0).biUnion fun f ↦ f.erase 0
  have hcardS : #S = 6 := by
    rw [card_biUnion (isLinear_fanoHypergraph.pairwiseDisjoint_erase_incEdges 0)]
    have heach : ∀ f ∈ fanoHypergraph.incEdges 0, #(f.erase 0) = 2 := fun f hf ↦ by
      rcases mem_incEdges_iff.mp hf with ⟨hfH, h0f⟩
      rw [card_erase_of_mem h0f, fanoHypergraph.edge_card f hfH]
    rw [sum_congr rfl heach, sum_const, ← degree_def, degree_fanoHypergraph 0, smul_eq_mul]
  have hsub : insert (0 : Fin 7) S ⊆ vertBall fanoHypergraph {0} := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxS
    · exact subset_vertBall _ _ (mem_singleton_self 0)
    · obtain ⟨f, hf_inc, hxf⟩ := mem_biUnion.mp hxS
      rcases mem_incEdges_iff.mp hf_inc with ⟨hfH, h0f⟩
      exact subset_vertBall_of_not_disjoint hfH
        (not_disjoint_iff.mpr ⟨0, mem_singleton_self 0, h0f⟩) (erase_subset 0 f hxf)
  have h0_not : (0 : Fin 7) ∉ S := fun h0S ↦ by
    obtain ⟨f, _, h0e⟩ := mem_biUnion.mp h0S
    exact notMem_erase 0 f h0e
  calc 7 = #(insert (0 : Fin 7) S) := by rw [card_insert_of_notMem h0_not, hcardS]
    _ ≤ #(vertBall fanoHypergraph {0}) := card_le_card hsub

end SingleStepReduction

/-- Membership characterization of `TauCeti.UniformHypergraph.coordFootprint`. -/
@[scoped simp]
theorem mem_coordFootprint_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {W : Finset V} {c : NibbleCoord H L} :
    c ∈ coordFootprint H L W ↔ ¬ Disjoint (coordVerts c) W := by
  simp [coordFootprint]

end TauCeti.UniformHypergraph
