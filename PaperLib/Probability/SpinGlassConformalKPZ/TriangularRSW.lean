module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexDomains
public import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Russo–Seymour–Welsh Theory on the Triangular Lattice

This module establishes the probabilistic and geometric foundation for critical site percolation
RSW crossing lower bounds on the triangular lattice at $p_c = 1/2$:
1. Finite-support Bernoulli($1/2$) probability bridge (`DependsOnlyOn`, `walkEvent`, `critProb`,
   measurability, disjoint-support factorization, spin-flip and automorphism invariance, FKG).
2. Rhombus self-duality (`critProb_hexRhombus_eq_half`) and square-rectangle base bound
   `critProb_hexRect_square_ge_half` ($P_H(m, m) \ge 1/2$ for $m \ge 1$).
3. RSW reflection geometry, lowest-crossing locality (`dependsOnlyOn_lowestCrossingWalk_fiber`),
   rectangle folding (`foldRect`, `exists_folded_walk`), and exploration disjointness
   (`disjoint_rswComp_exploredFaces`).
4. Symmetric upper-component domain `rswComp` (`isHexJordanDomain_rswComp`,
   `disjoint_rswComp_rectBottom`, `rswComp_bdry_symm`).

The Russo–Seymour–Welsh width-doubling inequality (`critProb_hexRect_double_ge`) and uniform
`8 : 1` aspect-ratio crossing bound (`critProb_hexRect_eight_ge`) are proved from this
infrastructure in `PaperLib.Probability.SpinGlassConformalKPZ.TriangularDoubling`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Finset

/-! ### Section 1: Critical Bernoulli(1/2) Finite-Support Bridge -/

section CriticalBridge

/-- Critical site percolation probability measure $\mathbb{P}_{1/2}$ on $(\mathbb{Z}^2 \to
\mathrm{Bool})$. -/
noncomputable abbrev critMeasure : Measure ((ℤ × ℤ) → Bool) :=
  bernoulliHomMeasure (ℤ × ℤ) criticalTriangularSiteProb

/-- Real-valued critical site percolation probability of an event $E \subseteq (\mathbb{Z}^2 \to
\mathrm{Bool})$. -/
noncomputable def critProb (E : Set ((ℤ × ℤ) → Bool)) : ℝ :=
  critMeasure.real E

/-- An event $E \subseteq (\mathbb{Z}^2 \to \mathrm{Bool})$ depends only on coordinates in a
finite set $S \subseteq \mathbb{Z}^2$. -/
def DependsOnlyOn (S : Finset (ℤ × ℤ)) (E : Set ((ℤ × ℤ) → Bool)) : Prop :=
  ∀ σ σ', (∀ u ∈ S, σ u = σ' u) → (σ ∈ E ↔ σ' ∈ E)

/-- Event that a monochromatic primal walk of color `c` exists in `D` from `S` to `T`. -/
def walkEvent (D S T : Finset (ℤ × ℤ)) (c : Bool) : Set ((ℤ × ℤ) → Bool) :=
  {σ | HasPrimalWalk D σ c S T}

@[simp] theorem mem_walkEvent_iff {D S T : Finset (ℤ × ℤ)} {c : Bool} {σ : (ℤ × ℤ) → Bool} :
    σ ∈ walkEvent D S T c ↔ HasPrimalWalk D σ c S T := Iff.rfl

theorem dependsOnlyOn_mono {S T : Finset (ℤ × ℤ)} {E : Set ((ℤ × ℤ) → Bool)}
    (hST : S ⊆ T) (hE : DependsOnlyOn S E) : DependsOnlyOn T E :=
  fun σ σ' h ↦ hE σ σ' fun u hu ↦ h u (hST hu)

theorem dependsOnlyOn_compl {S : Finset (ℤ × ℤ)} {E : Set ((ℤ × ℤ) → Bool)}
    (hE : DependsOnlyOn S E) : DependsOnlyOn S Eᶜ :=
  fun σ σ' h ↦ not_congr (hE σ σ' h)

theorem dependsOnlyOn_inter {S T : Finset (ℤ × ℤ)} {E F : Set ((ℤ × ℤ) → Bool)}
    (hE : DependsOnlyOn S E) (hF : DependsOnlyOn T F) : DependsOnlyOn (S ∪ T) (E ∩ F) :=
  fun σ σ' h ↦ and_congr
    (hE σ σ' fun u hu ↦ h u (Finset.mem_union_left T hu))
    (hF σ σ' fun u hu ↦ h u (Finset.mem_union_right S hu))

theorem dependsOnlyOn_union {S T : Finset (ℤ × ℤ)} {E F : Set ((ℤ × ℤ) → Bool)}
    (hE : DependsOnlyOn S E) (hF : DependsOnlyOn T F) : DependsOnlyOn (S ∪ T) (E ∪ F) :=
  fun σ σ' h ↦ or_congr
    (hE σ σ' fun u hu ↦ h u (Finset.mem_union_left T hu))
    (hF σ σ' fun u hu ↦ h u (Finset.mem_union_right S hu))

theorem dependsOnlyOn_walkEvent (D S T : Finset (ℤ × ℤ)) (c : Bool) :
    DependsOnlyOn D (walkEvent D S T c) := by
  intro σ σ' heq
  constructor <;>
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨u, hu, v, hv, w, fun p hp ↦ ?_⟩
    obtain ⟨hpD, hpσ⟩ := hw p hp
    exact ⟨hpD, by first | (rw [← heq p hpD]; exact hpσ) | (rw [heq p hpD]; exact hpσ)⟩

/-- Any event depending only on a finite set `S` is measurable (as a pullback along
`domRestrict`). -/
theorem measurableSet_of_dependsOnlyOn {S : Finset (ℤ × ℤ)} {E : Set ((ℤ × ℤ) → Bool)}
    (hE : DependsOnlyOn S E) : MeasurableSet E := by
  let res : ((ℤ × ℤ) → Bool) → (↥(S : Set (ℤ × ℤ)) → Bool) := (S : Set (ℤ × ℤ)).domRestrict
  let ext : (↥(S : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) := fun f u ↦
    if hu : u ∈ S then f ⟨u, hu⟩ else false
  have hpre : E = res ⁻¹' (ext ⁻¹' E) := by
    ext σ
    refine hE σ (ext (res σ)) fun u hu ↦ ?_
    simp [ext, res, hu]
  rw [hpre]
  have hmeas_res : Measurable res :=
    Measurable.of_eval fun u : ↥(S : Set (ℤ × ℤ)) ↦ measurable_pi_apply (u : ℤ × ℤ)
  have hm_top : MeasurableSet (ext ⁻¹' E) := by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  exact hm_top.preimage hmeas_res

theorem measurableSet_walkEvent (D S T : Finset (ℤ × ℤ)) (c : Bool) :
    MeasurableSet (walkEvent D S T c) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_walkEvent D S T c)

/-- Monotonicity of `critProb`. -/
theorem critProb_mono {E F : Set ((ℤ × ℤ) → Bool)} (hEF : E ⊆ F) :
    critProb E ≤ critProb F :=
  measureReal_mono hEF

/-- `critProb` of a complement. -/
theorem critProb_compl {E : Set ((ℤ × ℤ) → Bool)} (hE : MeasurableSet E) :
    critProb Eᶜ = 1 - critProb E := by
  simp only [critProb, probReal_compl_eq_one_sub hE]

/-- `critProb` of a union satisfies subadditivity. -/
theorem critProb_union_le (E F : Set ((ℤ × ℤ) → Bool)) :
    critProb (E ∪ F) ≤ critProb E + critProb F :=
  measureReal_union_le E F

/-- `critProb` of `Set.univ` is `1`. -/
@[simp] theorem critProb_univ : critProb Set.univ = 1 := by
  simp [critProb]

/-- `critProb` is always nonnegative. -/
theorem critProb_nonneg (E : Set ((ℤ × ℤ) → Bool)) : 0 ≤ critProb E :=
  measureReal_nonneg

/-- `critProb` is always at most `1`. -/
theorem critProb_le_one (E : Set ((ℤ × ℤ) → Bool)) : critProb E ≤ 1 :=
  critProb_univ ▸ critProb_mono (Set.subset_univ E)

/-- Finite-disjoint-union additivity of `critProb`. -/
theorem critProb_biUnion_finset {α : Type*} (I : Finset α) (f : α → Set ((ℤ × ℤ) → Bool))
    (hdisj : Set.PairwiseDisjoint (I : Set α) f) (hmeas : ∀ i ∈ I, MeasurableSet (f i)) :
    critProb (⋃ i ∈ I, f i) = ∑ i ∈ I, critProb (f i) :=
  measureReal_biUnion_finset hdisj hmeas

/-- Events depending on disjoint finite sets are independent under `critProb`. -/
theorem critProb_inter_eq_mul_of_disjoint {S T : Finset (ℤ × ℤ)}
    {E F : Set ((ℤ × ℤ) → Bool)} (hST : Disjoint S T)
    (hE : DependsOnlyOn S E) (hF : DependsOnlyOn T F) :
    critProb (E ∩ F) = critProb E * critProb F := by
  let resS : ((ℤ × ℤ) → Bool) → (↥(S : Set (ℤ × ℤ)) → Bool) := (S : Set (ℤ × ℤ)).domRestrict
  let resT : ((ℤ × ℤ) → Bool) → (↥(T : Set (ℤ × ℤ)) → Bool) := (T : Set (ℤ × ℤ)).domRestrict
  let extS : (↥(S : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) := fun f u ↦
    if hu : u ∈ S then f ⟨u, hu⟩ else false
  let extT : (↥(T : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) := fun f u ↦
    if hu : u ∈ T then f ⟨u, hu⟩ else false
  let E' : Set (↥(S : Set (ℤ × ℤ)) → Bool) := extS ⁻¹' E
  let F' : Set (↥(T : Set (ℤ × ℤ)) → Bool) := extT ⁻¹' F
  have hEpre : E = resS ⁻¹' E' := by
    ext σ; exact hE σ (extS (resS σ)) fun u hu ↦ by simp [extS, resS, hu]
  have hFpre : F = resT ⁻¹' F' := by
    ext σ; exact hF σ (extT (resT σ)) fun u hu ↦ by simp [extT, resT, hu]
  have hmS : Measurable resS :=
    Measurable.of_eval fun u : ↥(S : Set (ℤ × ℤ)) ↦ measurable_pi_apply (u : ℤ × ℤ)
  have hmT : Measurable resT :=
    Measurable.of_eval fun u : ↥(T : Set (ℤ × ℤ)) ↦ measurable_pi_apply (u : ℤ × ℤ)
  have hmE' : MeasurableSet E' := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hmF' : MeasurableSet F' := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hST_set : Disjoint (S : Set (ℤ × ℤ)) (T : Set (ℤ × ℤ)) := Finset.disjoint_coe.mpr hST
  have hmap := map_pair_domRestrict_bernoulliProdMeasure
    (fun _ : ℤ × ℤ ↦ criticalTriangularSiteProb) hST_set
  have hpair : E ∩ F = (fun σ ↦ (resS σ, resT σ)) ⁻¹' (E' ×ˢ F') := by
    ext σ; simp [hEpre, hFpre]
  have h1 : critProb (E ∩ F) =
      (bernoulliProdMeasure (fun _ : (S : Set (ℤ × ℤ)) ↦ criticalTriangularSiteProb)).real E' *
      (bernoulliProdMeasure (fun _ : (T : Set (ℤ × ℤ)) ↦ criticalTriangularSiteProb)).real F' := by
    simp only [critProb, critMeasure, bernoulliHomMeasure_def, hpair]
    rw [← map_measureReal_apply (hmS.prodMk hmT) (hmE'.prod hmF'), hmap,
      measureReal_prod_prod]
  have h2 : critProb E =
      (bernoulliProdMeasure (fun _ : (S : Set (ℤ × ℤ)) ↦ criticalTriangularSiteProb)).real E' := by
    simp only [critProb, critMeasure, bernoulliHomMeasure_def, hEpre]
    rw [← map_measureReal_apply hmS hmE', map_domRestrict_bernoulliProdMeasure]
  have h3 : critProb F =
      (bernoulliProdMeasure (fun _ : (T : Set (ℤ × ℤ)) ↦ criticalTriangularSiteProb)).real F' := by
    simp only [critProb, critMeasure, bernoulliHomMeasure_def, hFpre]
    rw [← map_measureReal_apply hmT hmF', map_domRestrict_bernoulliProdMeasure]
  rw [h1, h2, h3]

/-- Spin-flip invariance of `critMeasure` at $p_c = 1/2$. -/
theorem map_flipConfig_critMeasure : critMeasure.map flipConfig = critMeasure := by
  have hsymm : unitInterval.symm criticalTriangularSiteProb = criticalTriangularSiteProb := by
    apply Subtype.ext
    simp [unitInterval.symm, criticalTriangularSiteProb_coe]
    norm_num
  rw [critMeasure, map_flipConfig_bernoulliHomMeasure, hsymm]

/-- Spin-flip invariance of `critProb`. -/
theorem critProb_preimage_flipConfig {E : Set ((ℤ × ℤ) → Bool)} (hE : MeasurableSet E) :
    critProb (flipConfig ⁻¹' E) = critProb E := by
  have hm : Measurable (flipConfig : ((ℤ × ℤ) → Bool) → ((ℤ × ℤ) → Bool)) :=
    Measurable.of_eval fun i ↦ (measurable_of_countable Bool.not).comp (measurable_pi_apply i)
  simp only [critProb]
  rw [← map_measureReal_apply hm hE, map_flipConfig_critMeasure]

/-- Color-flip invariance for `walkEvent`: `true` and `false` walks have identical critical
probability. -/
theorem critProb_walkEvent_false (D S T : Finset (ℤ × ℤ)) :
    critProb (walkEvent D S T false) = critProb (walkEvent D S T true) := by
  have heq : walkEvent D S T false = flipConfig ⁻¹' walkEvent D S T true := by
    ext σ
    simp only [Set.mem_preimage, mem_walkEvent_iff]
    constructor
    · rintro ⟨u, hu, v, hv, w, hw⟩
      exact ⟨u, hu, v, hv, w, fun p hp ↦ ⟨(hw p hp).1, by
        change !(σ p) = true; rw [(hw p hp).2]; rfl⟩⟩
    · rintro ⟨u, hu, v, hv, w, hw⟩
      exact ⟨u, hu, v, hv, w, fun p hp ↦ ⟨(hw p hp).1, by
        have h : !(σ p) = true := (hw p hp).2
        cases hσ : σ p <;> simp_all⟩⟩
  rw [heq, critProb_preimage_flipConfig (measurableSet_walkEvent D S T true)]

/-- Coordinate pullback along any injection `g : ℤ × ℤ → ℤ × ℤ` preserves `critProb`. -/
theorem critProb_precomp_eq {g : ℤ × ℤ → ℤ × ℤ} (hg : Function.Injective g)
    {E : Set ((ℤ × ℤ) → Bool)} (hE : MeasurableSet E) :
    critProb {σ | (σ ∘ g) ∈ E} = critProb E := by
  have hm : Measurable (fun σ : (ℤ × ℤ) → Bool ↦ σ ∘ g) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (g p)
  have hpre : {σ : (ℤ × ℤ) → Bool | (σ ∘ g) ∈ E} = (fun σ ↦ σ ∘ g) ⁻¹' E := rfl
  simp only [critProb, hpre]
  rw [← map_measureReal_apply hm hE]
  have hmap : critMeasure.map (fun σ ↦ σ ∘ g) = critMeasure :=
    SimpleGraph.map_precomp_bernoulliHomMeasure hg criticalTriangularSiteProb
  rw [hmap]

/-- Any `true` walk event is an upper set (increasing event). -/
theorem isUpperSet_walkEvent_true (D S T : Finset (ℤ × ℤ)) :
    IsUpperSet (walkEvent D S T true) := by
  rintro σ₁ σ₂ hle ⟨u, hu, v, hv, w, hw⟩
  refine ⟨u, hu, v, hv, w, fun p hp ↦ ?_⟩
  obtain ⟨hpD, hp1⟩ := hw p hp
  have hle_p := hle p
  rw [hp1] at hle_p
  exact ⟨hpD, Bool.eq_true_of_true_le hle_p⟩

/-- Binary Harris–FKG inequality for `critProb`. -/
theorem critProb_mul_le_inter_of_isUpperSet {E F : Set ((ℤ × ℤ) → Bool)}
    (hE : IsUpperSet E) (hF : IsUpperSet F)
    (hmE : MeasurableSet E) (hmF : MeasurableSet F) :
    critProb E * critProb F ≤ critProb (E ∩ F) := by
  simp only [critProb, critMeasure, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet
    (fun _ ↦ criticalTriangularSiteProb) hE hF hmE hmF

/-- `HasPrimalWalk` transports along any graph automorphism `e` of `triangularLatticeGraph`. -/
theorem hasPrimalWalk_map_iso (e : SimpleGraph.triangularLatticeGraph ≃g
    SimpleGraph.triangularLatticeGraph)
    {D S T : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {c : Bool}
    (h : HasPrimalWalk D σ c S T) :
    HasPrimalWalk (D.image e) (σ ∘ e.symm) c (S.image e) (T.image e) := by
  obtain ⟨u, hu, v, hv, w, hw⟩ := h
  have hcoe : ∀ p, e.toHom p = e p := fun _ ↦ rfl
  refine ⟨e.toHom u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
    e.toHom v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    w.map e.toHom, fun p hp ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨hqD, hqσ⟩ := hw q hq
  exact ⟨Finset.mem_image.mpr ⟨q, hqD, rfl⟩, by simp [hcoe, hqσ]⟩

end CriticalBridge

/-! ### Section 2: Rhombus Self-Duality and Square-Rectangle Crossing Bound -/

section RhombusAndSquare

/-- Critical horizontal crossing probability of `hexRhombus n` equals `1/2` for every `n : ℕ`. -/
theorem critProb_hexRhombus_eq_half (n : ℕ) :
    critProb (walkEvent (hexRhombus n) (rhombusLeft n) (rhombusRight n) true) = 1 / 2 := by
  set E_BT := walkEvent (hexRhombus n) (rhombusBottom n) (rhombusTop n) true
  set E_LR := walkEvent (hexRhombus n) (rhombusLeft n) (rhombusRight n) true
  set E_RL_F := walkEvent (hexRhombus n) (rhombusRight n) (rhombusLeft n) false
  have hcompl : E_BT = E_RL_Fᶜ := by
    ext σ; exact hexRhombus_duality n σ
  have hswap : E_BT = {σ | (σ ∘ Prod.swap) ∈ E_LR} := by
    ext σ; exact hasPrimalWalk_hexRhombus_swap n σ true
  have hRL_eq : E_RL_F = walkEvent (hexRhombus n) (rhombusLeft n) (rhombusRight n) false := by
    ext σ
    simp only [E_RL_F, mem_walkEvent_iff]
    constructor <;>
    · rintro ⟨u, hu, v, hv, w, hw⟩
      exact ⟨v, hv, u, hu, w.reverse, fun p hp ↦ hw p (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩
  have h1 : critProb E_BT = critProb E_LR := by
    rw [hswap]
    exact critProb_precomp_eq Prod.swap_injective (measurableSet_walkEvent _ _ _ _)
  have h2 : critProb E_BT = 1 - critProb E_RL_F := by
    rw [hcompl, critProb_compl (measurableSet_walkEvent _ _ _ _)]
  have h3 : critProb E_RL_F = critProb E_LR := by
    rw [hRL_eq, critProb_walkEvent_false]
  linarith

/-- Square-aspect horizontal crossing bound: `P_H(m, m) ≥ 1/2` for every `m ≥ 1`. -/
theorem critProb_hexRect_square_ge_half {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / 2 ≤ critProb (walkEvent (hexRect m m) (rectLeft m m) (rectRight m m) true) := by
  rw [← critProb_hexRhombus_eq_half (2 * m)]
  exact critProb_mono fun σ hσ ↦ hasPrimalWalk_hexRect_of_hexRhombus hm hσ

end RhombusAndSquare

/-! ### Section 3: RSW Reflection Geometry and Primal Component Domain -/

section RSWGeometry

/-- Integer-valued `2 * Re(hexEmbed v)` coordinate of a dual vertex `v`. -/
def hexVertX : HexVertex → ℤ
  | (p, true) => 2 * p.1 - p.2 + 1
  | (p, false) => 2 * p.1 - p.2

@[simp] theorem hexVertX_true (p : ℤ × ℤ) : hexVertX (p, true) = 2 * p.1 - p.2 + 1 := rfl

@[simp] theorem hexVertX_false (p : ℤ × ℤ) : hexVertX (p, false) = 2 * p.1 - p.2 := rfl

/-- Reflection of a dual vertex across the vertical line `2 * a - b = s`. -/
def hexVertRefl (s : ℤ) : HexVertex → HexVertex
  | ((a, b), true) => ((s + b - a - 1, b), true)
  | ((a, b), false) => ((s + b - a, b), false)

@[simp] theorem hexVertRefl_involutive (s : ℤ) (v : HexVertex) :
    hexVertRefl s (hexVertRefl s v) = v := by
  rcases v with ⟨⟨a, b⟩, flag⟩
  cases flag <;> simp only [hexVertRefl, Prod.mk.injEq, and_true] <;> omega

theorem hexVertX_hexVertRefl (s : ℤ) (v : HexVertex) :
    hexVertX (hexVertRefl s v) = 2 * s - hexVertX v := by
  rcases v with ⟨⟨a, b⟩, flag⟩
  cases flag <;> simp only [hexVertRefl, hexVertX] <;> omega

theorem hexVertRefl_eq_self_iff (s : ℤ) (v : HexVertex) :
    hexVertRefl s v = v ↔ hexVertX v = s := by
  rcases v with ⟨⟨a, b⟩, flag⟩
  cases flag <;> simp only [hexVertRefl, hexVertX, Prod.mk.injEq, and_true] <;> omega

/-- Unreversed reflection of a directed dual edge across `2 * a - b = s`. -/
def hexDirRefl (s : ℤ) : HexDirEdge → HexDirEdge
  | ((p, true), j) =>
    (hexVertRefl s (p, true), if j = 0 then 1 else if j = 1 then 0 else 2)
  | ((p, false), j) =>
    (hexVertRefl s (p, false), if j = 0 then 2 else if j = 1 then 1 else 0)

/-- Orientation-preserving reflection of a directed dual edge across `2 * a - b = s` (reflects
geometry and reverses edge direction so `hexLeft` and `hexRight` commute with reflection). -/
def hexEdgeRefl (s : ℤ) (e : HexDirEdge) : HexDirEdge :=
  hexRev (hexDirRefl s e)

theorem hexEdgeRefl_involutive (s : ℤ) (e : HexDirEdge) :
    hexEdgeRefl s (hexEdgeRefl s e) = e := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def] <;> omega

theorem hexLeft_hexEdgeRefl (s : ℤ) (e : HexDirEdge) :
    hexLeft (hexEdgeRefl s e) = triangularVertReflAt s (hexLeft e) := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def, hexLeft_def,
      triangularVertReflAt_def] <;> omega

theorem hexRight_hexEdgeRefl (s : ℤ) (e : HexDirEdge) :
    hexRight (hexEdgeRefl s e) = triangularVertReflAt s (hexRight e) := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def, hexRight_def,
      triangularVertReflAt_def] <;> omega

theorem hexEdgeRefl_fst (s : ℤ) (e : HexDirEdge) :
    (hexEdgeRefl s e).1 = hexVertRefl s (hexTarget e) := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def, hexTarget_def] <;> omega

theorem hexTarget_hexEdgeRefl (s : ℤ) (e : HexDirEdge) :
    hexTarget (hexEdgeRefl s e) = hexVertRefl s e.1 := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def, hexTarget_def, sub_eq_add_neg]

theorem hexEdgeRefl_ne_self (s : ℤ) (e : HexDirEdge) :
    hexEdgeRefl s e ≠ e := by
  intro heq
  have hL := congrArg hexLeft heq
  have hR := congrArg hexRight heq
  rw [hexLeft_hexEdgeRefl] at hL
  rw [hexRight_hexEdgeRefl] at hR
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    simp [hexLeft_def, hexRight_def, triangularVertReflAt_def] at hL hR <;> omega

theorem abs_hexVertX_target_sub (e : HexDirEdge) :
    |hexVertX (hexTarget e) - hexVertX e.1| ≤ 1 := by
  rw [abs_le]
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;> simp [hexTarget_def, hexVertX] <;> omega

theorem hexVertX_add_target (e : HexDirEdge) :
    hexVertX e.1 + hexVertX (hexTarget e) =
      (2 * (hexLeft e).1 - (hexLeft e).2) + (2 * (hexRight e).1 - (hexRight e).2) := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;> simp [hexTarget_def, hexLeft_def, hexRight_def, hexVertX] <;> omega

theorem hexEdgeRefl_mem_bdryEdges {K : Finset (ℤ × ℤ)} {s : ℤ}
    (hK : ∀ p, triangularVertReflAt s p ∈ K ↔ p ∈ K) {e : HexDirEdge} (he : e ∈ bdryEdges K) :
    hexEdgeRefl s e ∈ bdryEdges K := by
  rw [mem_bdryEdges_iff] at he ⊢
  rw [hexLeft_hexEdgeRefl, hexRight_hexEdgeRefl, hK, hK]
  exact he

/-- Boundary step commutes with orientation-preserving reflection in reverse:
`bdryNext K (hexEdgeRefl s (bdryNext K e)) = hexEdgeRefl s e`. -/
theorem bdryNext_hexEdgeRefl_bdryNext {K : Finset (ℤ × ℤ)} {s : ℤ}
    (hK : ∀ p, triangularVertReflAt s p ∈ K ↔ p ∈ K) {e : HexDirEdge} (he : e ∈ bdryEdges K) :
    bdryNext K (hexEdgeRefl s (bdryNext K e)) = hexEdgeRefl s e := by
  have h1 : bdryNext K (hexEdgeRefl s (bdryNext K e)) ∈ bdryEdges K :=
    bdryNext_mem (hexEdgeRefl_mem_bdryEdges hK (bdryNext_mem he))
  have h2 : hexEdgeRefl s e ∈ bdryEdges K := hexEdgeRefl_mem_bdryEdges hK he
  refine bdryEdges_source_inj h1 h2 ?_
  rw [bdryNext_source, hexTarget_hexEdgeRefl, bdryNext_source, hexEdgeRefl_fst]

/-- At every boundary step `bdryNext K e`, either the left face or the right face is preserved. -/
theorem bdryNext_left_or_right (K : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexLeft (bdryNext K e) = hexLeft e ∨ hexRight (bdryNext K e) = hexRight e := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    (rw [bdryNext_def]; split_ifs <;>
      simp [hexLeft_def, hexRight_def, hexTarget_def])

/-- Shifting the starting edge along a boundary orbit preserves `bdryOrbitLen`. -/
theorem bdryOrbitLen_shift {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (s : ℕ) :
    bdryOrbitLen D ((bdryNext D)^[s] e₀) = bdryOrbitLen D e₀ := by
  set N := bdryOrbitLen D e₀
  have hspec := bdryOrbitLen_spec he₀
  have h0 : (bdryNext D)^[s] e₀ ∈ bdryEdges D := bdryNext_iterate_mem he₀ s
  refine bdryOrbitLen_eq_of_cycle (γ := fun k ↦ (bdryNext D)^[k] ((bdryNext D)^[s] e₀))
    hspec.1 h0 (fun k _ ↦ by rw [← Function.iterate_succ_apply' (bdryNext D)]) ?_ ?_
  · simp only [Function.iterate_zero_apply]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hspec.2.1]
  · intro k hk0 hkN heq
    simp only [Function.iterate_zero_apply] at heq
    rw [← Function.iterate_add_apply] at heq
    rw [← bdryNext_iterate_mod he₀ (k + s), ← bdryNext_iterate_mod he₀ s] at heq
    have hmod := bdryOrbit_injOn he₀ (Nat.mod_lt _ hspec.1) (Nat.mod_lt _ hspec.1) heq
    have hsN : s % N < N := Nat.mod_lt s hspec.1
    have hmod' : (k + s % N) % N = s % N := by rwa [Nat.add_mod_mod]
    rcases lt_or_ge (k + s % N) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod'; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod'; omega

theorem bdryArc_shift_add {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    {s a b : ℕ} :
    bdryArc D ((bdryNext D)^[s] e₀) a b = bdryArc D e₀ (a + s) (b + s) := by
  ext e
  simp only [mem_bdryArc_iff]
  constructor
  · rintro ⟨k, hak, hkb, rfl⟩
    refine ⟨k + s, by omega, by omega, ?_⟩
    rw [Function.iterate_add_apply]
  · rintro ⟨j, haj, hjb, rfl⟩
    refine ⟨j - s, by omega, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

theorem bdryArc_shift_wrap {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) {s a b : ℕ} (hs : s ≤ bdryOrbitLen D e₀) :
    bdryArc D ((bdryNext D)^[s] e₀) (bdryOrbitLen D e₀ - s + a) (bdryOrbitLen D e₀ - s + b) =
      bdryArc D e₀ a b := by
  set N := bdryOrbitLen D e₀
  have hret := (bdryOrbitLen_spec he₀).2.1
  ext e
  simp only [mem_bdryArc_iff]
  constructor
  · rintro ⟨k, hak, hkb, rfl⟩
    refine ⟨k - (N - s), by omega, by omega, ?_⟩
    rw [← Function.iterate_add_apply]
    have hsum : k + s = (k - (N - s)) + N := by omega
    rw [hsum, Function.iterate_add_apply, hret]
  · rintro ⟨j, haj, hjb, rfl⟩
    refine ⟨N - s + j, by omega, by omega, ?_⟩
    rw [← Function.iterate_add_apply]
    have hsum : N - s + j + s = j + N := by omega
    rw [hsum, Function.iterate_add_apply, hret]

/-- Left-side starting boundary edge for Left-to-Right exploration of `hexRect w m`. -/
def rectLeftStart (w m : ℕ) : HexDirEdge :=
  (bdryNext (hexRect w m))^[4 * w + 4 * m + 5] (hexEdge5 (0, 0))

theorem rectLeftStart_mem (w m : ℕ) : rectLeftStart w m ∈ bdryEdges (hexRect w m) :=
  bdryNext_iterate_mem (rectCycle_zero_mem w m) _

theorem bdryOrbitLen_rectLeftStart {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    bdryOrbitLen (hexRect w m) (rectLeftStart w m) = 4 * w + 8 * m + 6 := by
  rw [rectLeftStart, bdryOrbitLen_shift (rectCycle_zero_mem w m), bdryOrbitLen_hexRect hw m]

theorem isFourArcCorners_hexRect_LR {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    IsFourArcCorners (hexRect w m) (rectLeftStart w m)
      (4 * m + 1) (2 * w + 4 * m + 3) (2 * w + 8 * m + 4) := by
  have he₀ := rectCycle_zero_mem w m
  have hN := bdryOrbitLen_hexRect hw m
  have hc := isFourArcCorners_hexRect hw m
  have hret := (bdryOrbitLen_spec he₀).2.1
  rw [hN] at hret
  have hshift : ∀ k, (bdryNext (hexRect w m))^[k] (rectLeftStart w m) =
      (bdryNext (hexRect w m))^[k + (4 * w + 4 * m + 5)] (hexEdge5 (0, 0)) := fun k ↦ by
    rw [rectLeftStart, ← Function.iterate_add_apply]
  have hmod : ∀ k, (bdryNext (hexRect w m))^[k + (4 * w + 8 * m + 6)] (hexEdge5 (0, 0)) =
      (bdryNext (hexRect w m))^[k] (hexEdge5 (0, 0)) := fun k ↦ by
    rw [Function.iterate_add_apply, hret]
  refine
    { k2_pos := by omega
      k2_lt_k3 := by omega
      k3_lt_k4 := by omega
      k4_lt_N := by rw [bdryOrbitLen_rectLeftStart hw m]; omega
      corner0 := by
        rw [bdryOrbitLen_rectLeftStart hw m, hshift]
        have h1 : 4 * w + 8 * m + 6 - 1 + (4 * w + 4 * m + 5) =
            (4 * w + 4 * m + 5 - 1) + (4 * w + 8 * m + 6) := by omega
        rw [h1, hmod, rectLeftStart]
        exact hc.corner4
      corner2 := by
        rw [hshift, hshift]
        have h1 : 4 * m + 1 - 1 + (4 * w + 4 * m + 5) = 4 * w + 8 * m + 6 - 1 := by omega
        have h2 : 4 * m + 1 + (4 * w + 4 * m + 5) = 0 + (4 * w + 8 * m + 6) := by omega
        rw [h1, h2, hmod, Function.iterate_zero_apply, ← hN]
        exact hc.corner0
      corner3 := by
        rw [hshift, hshift]
        have h1 : 2 * w + 4 * m + 3 - 1 + (4 * w + 4 * m + 5) =
            (2 * w + 2 - 1) + (4 * w + 8 * m + 6) := by omega
        have h2 : 2 * w + 4 * m + 3 + (4 * w + 4 * m + 5) =
            (2 * w + 2) + (4 * w + 8 * m + 6) := by omega
        rw [h1, h2, hmod, hmod]
        exact hc.corner2
      corner4 := by
        rw [hshift, hshift]
        have h1 : 2 * w + 8 * m + 4 - 1 + (4 * w + 4 * m + 5) =
            (2 * w + 4 * m + 3 - 1) + (4 * w + 8 * m + 6) := by omega
        have h2 : 2 * w + 8 * m + 4 + (4 * w + 4 * m + 5) =
            (2 * w + 4 * m + 3) + (4 * w + 8 * m + 6) := by omega
        rw [h1, h2, hmod, hmod]
        exact hc.corner3 }

theorem edgeFaces_hexRect_LR {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    edgeFaces (bdryArc (hexRect w m) (rectLeftStart w m) 0 (4 * m + 1)) = rectLeft w m ∧
    edgeFaces (bdryArc (hexRect w m) (rectLeftStart w m) (4 * m + 1) (2 * w + 4 * m + 3)) =
      rectBottom w m ∧
    edgeFaces (bdryArc (hexRect w m) (rectLeftStart w m) (2 * w + 4 * m + 3) (2 * w + 8 * m + 4)) =
      rectRight w m ∧
    edgeFaces (bdryArc (hexRect w m) (rectLeftStart w m) (2 * w + 8 * m + 4)
      (bdryOrbitLen (hexRect w m) (rectLeftStart w m))) = rectTop w m := by
  have he₀ := rectCycle_zero_mem w m
  have hN := bdryOrbitLen_hexRect hw m
  have hwrap := fun a b ↦ bdryArc_shift_wrap he₀ (s := 4 * w + 4 * m + 5) (a := a) (b := b)
    (by rw [hN]; omega)
  simp only [hN] at hwrap
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rectLeftStart, bdryArc_shift_add]
    have h1 : 0 + (4 * w + 4 * m + 5) = 4 * w + 4 * m + 5 := by omega
    have h2 : 4 * m + 1 + (4 * w + 4 * m + 5) = bdryOrbitLen (hexRect w m) (hexEdge5 (0, 0)) := by
      rw [hN]; omega
    rw [h1, h2]; exact edgeFaces_rectLeft hw m
  · have h := hwrap 0 (2 * w + 2)
    have h1 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + 0 = 4 * m + 1 := by omega
    have h2 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + (2 * w + 2) = 2 * w + 4 * m + 3 := by omega
    rw [h1, h2] at h; rw [rectLeftStart, h]; exact edgeFaces_rectBottom hw m
  · have h := hwrap (2 * w + 2) (2 * w + 4 * m + 3)
    have h1 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + (2 * w + 2) = 2 * w + 4 * m + 3 := by omega
    have h2 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + (2 * w + 4 * m + 3) =
        2 * w + 8 * m + 4 := by omega
    rw [h1, h2] at h; rw [rectLeftStart, h]; exact edgeFaces_rectRight hw m
  · rw [bdryOrbitLen_rectLeftStart hw m]
    have h := hwrap (2 * w + 4 * m + 3) (4 * w + 4 * m + 5)
    have h1 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + (2 * w + 4 * m + 3) =
        2 * w + 8 * m + 4 := by omega
    have h2 : 4 * w + 8 * m + 6 - (4 * w + 4 * m + 5) + (4 * w + 4 * m + 5) =
        4 * w + 8 * m + 6 := by omega
    rw [h1, h2] at h; rw [rectLeftStart, h]; exact edgeFaces_rectTop hw m

/-- **Locality of `lowestCrossingWalk`**: agreeing on `exploredFaces` forces the same lowest
crossing walk. -/
theorem lowestCrossingWalk_eq_of_eqOn_exploredFaces {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ} {σ σ' : (ℤ × ℤ) → Bool}
    (heq : ∀ u ∈ exploredFaces D (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ), σ' u = σ u) :
    lowestCrossingWalk D e₀ k₂ k₃ k₄ σ' = lowestCrossingWalk D e₀ k₂ k₃ k₄ σ := by
  have hstart_mem : startEdge D e₀ k₂ σ ∈ lowestCrossingWalk D e₀ k₂ k₃ k₄ σ := by
    have h0 := exploreWalkAux_getElem_zero (D := D) (β := bdryBeta D e₀ k₂) (σ := σ)
      (stop := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)) (inDomEdges D).card (startEdge D e₀ k₂ σ)
    have hmem := List.getElem_mem
      (l := exploreWalkAux D (bdryBeta D e₀ k₂) σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
        (inDomEdges D).card (startEdge D e₀ k₂ σ))
      (n := 0) (List.length_pos_iff.mpr (exploreWalkAux_ne_nil _ _ _ _ _ _))
    rwa [h0] at hmem
  set ek := (bdryNext D)^[k₂ - 1] e₀
  have hek_L : hexLeft ek ∈ D := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).1
  have hp₀_exp : hexLeft ek ∈ exploredFaces D (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ) := by
    refine mem_exploredFaces_iff.mpr ⟨⟨startEdge D e₀ k₂ σ, hstart_mem, ?_⟩, hek_L⟩
    change hexLeft (if σ (hexLeft ek) = true then ek else hexRev ek) = hexLeft ek ∨
      hexRight (if σ (hexLeft ek) = true then ek else hexRev ek) = hexLeft ek
    split_ifs
    · left; rfl
    · right; rw [hexRight_hexRev]
  have hstart_eq : startEdge D e₀ k₂ σ' = startEdge D e₀ k₂ σ := by
    change (if σ' (hexLeft ek) = true then ek else hexRev ek) =
      (if σ (hexLeft ek) = true then ek else hexRev ek)
    rw [heq _ hp₀_exp]
  change exploreWalkAux D (bdryBeta D e₀ k₂) σ' (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
      (inDomEdges D).card (startEdge D e₀ k₂ σ') =
    exploreWalkAux D (bdryBeta D e₀ k₂) σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
      (inDomEdges D).card (startEdge D e₀ k₂ σ)
  rw [hstart_eq]
  exact exploreWalkAux_eq_of_eqOn_exploredFaces heq

/-- The fiber `{σ | lowestCrossingWalk D e₀ k₂ k₃ k₄ σ = W₀}` depends only on
`exploredFaces D W₀`. -/
theorem dependsOnlyOn_lowestCrossingWalk_fiber {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k₂ k₃ k₄ : ℕ) (W₀ : List HexDirEdge) :
    DependsOnlyOn (exploredFaces D W₀) {σ | lowestCrossingWalk D e₀ k₂ k₃ k₄ σ = W₀} := by
  intro σ σ' heq
  constructor
  · intro hW
    simp only [Set.mem_ofPred_eq] at hW ⊢
    rw [← hW] at heq ⊢
    exact lowestCrossingWalk_eq_of_eqOn_exploredFaces he₀ fun u hu ↦ (heq u hu).symm
  · intro hW
    simp only [Set.mem_ofPred_eq] at hW ⊢
    rw [← hW] at heq ⊢
    exact lowestCrossingWalk_eq_of_eqOn_exploredFaces he₀ fun u hu ↦ heq u hu

/-- Folding map from `hexRect (2 * w) m` onto its left half `hexRect w m`. -/
def foldRect (w : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if 2 * p.1 - p.2 ≤ 2 * w then p else triangularVertReflAt (2 * w) p

theorem foldRect_of_mem {w m : ℕ} {p : ℤ × ℤ} (hp : p ∈ hexRect w m) :
    foldRect w p = p := by
  simp only [mem_hexRect_iff] at hp
  simp only [foldRect, hp.2.2.2, ↓reduceIte]

theorem foldRect_mem_hexRect {w m : ℕ} {p : ℤ × ℤ} (hp : p ∈ hexRect (2 * w) m) :
    foldRect w p ∈ hexRect w m := by
  simp only [mem_hexRect_iff] at hp
  dsimp only [foldRect]
  split_ifs with h
  · simp only [mem_hexRect_iff]; omega
  · simp only [mem_hexRect_iff, triangularVertReflAt_def]; omega

theorem foldRect_notMem_of_notMem_symm {w : ℕ} {γ : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∉ γ ∪ γ.image (triangularVertReflAt (2 * w))) :
    foldRect w p ∉ γ := by
  dsimp only [foldRect]
  split_ifs
  · exact fun h ↦ hp (Finset.mem_union_left _ h)
  · intro h
    refine hp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, ?_⟩))
    exact triangularVertReflAt_involutive (2 * w) p

theorem foldRect_eq_or_adj {w : ℕ} {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    foldRect w p = foldRect w q ∨
      SimpleGraph.triangularLatticeGraph.Adj (foldRect w p) (foldRect w q) := by
  have hstep := abs_two_fst_sub_snd_le_two hadj
  have hstep' := abs_le.mp hstep
  dsimp only [foldRect]
  split_ifs with hp hq
  · exact Or.inr hadj
  · by_cases hp_eq : 2 * p.1 - p.2 = 2 * w
    · right
      have hfix : triangularVertReflAt (2 * w) p = p := by
        simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
      rw [← hfix]
      exact (triangularVertReflAtIso (2 * w)).map_rel_iff.mpr hadj
    · left
      have hdiff : (2 * q.1 - q.2) - (2 * p.1 - p.2) = 2 := by omega
      have hdist := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one p q).mp hadj
      rw [Complex.dist_eq] at hdist
      have hsq : ‖triangularEmbed q - triangularEmbed p‖ ^ 2 = 1 := by
        rw [norm_sub_rev, hdist]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      have hre : (triangularEmbed q - triangularEmbed p).re = 1 := by
        simp only [Complex.sub_re, triangularEmbed_def]
        have : (q.1 : ℝ) - (p.1 : ℝ) - ((q.2 : ℝ) - (p.2 : ℝ)) / 2 =
            (((2 * q.1 - q.2) - (2 * p.1 - p.2) : ℤ) : ℝ) / 2 := by push_cast; ring
        rw [hdiff] at this; linarith
      have him : (triangularEmbed q - triangularEmbed p).im = 0 := by
        rw [hre] at hsq; nlinarith
      simp only [Complex.sub_im, triangularEmbed_def] at him
      have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      have hq2_real : (q.2 : ℝ) = (p.2 : ℝ) := by nlinarith
      have hq2 : q.2 = p.2 := by exact_mod_cast hq2_real
      simp only [triangularVertReflAt_def]
      exact Prod.ext (by omega) (by omega)
  · by_cases hq_eq : 2 * q.1 - q.2 = 2 * w
    · right
      have hfix : triangularVertReflAt (2 * w) q = q := by
        simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
      rw [← hfix]
      exact (triangularVertReflAtIso (2 * w)).map_rel_iff.mpr hadj
    · left
      have hdiff : (2 * p.1 - p.2) - (2 * q.1 - q.2) = 2 := by omega
      have hdist := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one p q).mp hadj
      rw [Complex.dist_eq] at hdist
      have hsq : ‖triangularEmbed p - triangularEmbed q‖ ^ 2 = 1 := by
        rw [hdist]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      have hre : (triangularEmbed p - triangularEmbed q).re = 1 := by
        simp only [Complex.sub_re, triangularEmbed_def]
        have : (p.1 : ℝ) - (q.1 : ℝ) - ((p.2 : ℝ) - (q.2 : ℝ)) / 2 =
            (((2 * p.1 - p.2) - (2 * q.1 - q.2) : ℤ) : ℝ) / 2 := by push_cast; ring
        rw [hdiff] at this; linarith
      have him : (triangularEmbed p - triangularEmbed q).im = 0 := by
        rw [hre] at hsq; nlinarith
      simp only [Complex.sub_im, triangularEmbed_def] at him
      have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      have hp2_real : (p.2 : ℝ) = (q.2 : ℝ) := by nlinarith
      have hp2 : p.2 = q.2 := by exact_mod_cast hp2_real
      simp only [triangularVertReflAt_def]
      exact Prod.ext (by omega) (by omega)
  · right
    exact (triangularVertReflAtIso (2 * w)).map_rel_iff.mpr hadj

/-- Folding a walk in `hexRect (2 * w) m \ (γ ∪ ρ(γ))` produces a walk in `hexRect w m \ γ`. -/
theorem exists_folded_walk {w m : ℕ} {γ : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (w0 : SimpleGraph.triangularLatticeGraph.Walk u v)
    (hw0 : ∀ p ∈ w0.support, p ∈ hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w)))) :
    ∃ w1 : SimpleGraph.triangularLatticeGraph.Walk (foldRect w u) (foldRect w v),
      ∀ p ∈ w1.support, p ∈ hexRect w m \ γ := by
  induction w0 with
  | nil =>
    rename_i a
    have ha := hw0 a (by simp)
    rw [Finset.mem_sdiff] at ha
    refine ⟨.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    rw [hp]
    exact Finset.mem_sdiff.mpr ⟨foldRect_mem_hexRect ha.1, foldRect_notMem_of_notMem_symm ha.2⟩
  | @cons a b c hadj rest ih =>
    have ha := Finset.mem_sdiff.mp (hw0 a (by simp))
    obtain ⟨w1, hw1⟩ := ih (fun p hp ↦ hw0 p (List.mem_cons_of_mem a hp))
    rcases foldRect_eq_or_adj (w := w) hadj with heq | hadj'
    · refine ⟨w1.copy heq.symm rfl, fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hp; exact hw1 p hp
    · refine ⟨.cons hadj' w1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Finset.mem_sdiff.mpr ⟨foldRect_mem_hexRect ha.1, foldRect_notMem_of_notMem_symm ha.2⟩
      · exact hw1 p hp'

/-- **RSW Disjointness**: for any Left-to-Right `lowestCrossingWalk` realization `W₀` on `R₁`
hitting `rectRight w m` with `w_top ∉ γ`, the symmetric upper component `K` in `R₂ \ (γ ∪ ρ(γ))`
is completely disjoint from `exploredFaces R₁ W₀`. -/
theorem disjoint_rswComp_exploredFaces {w : ℕ} (hw : 1 ≤ w) (m : ℕ) {σ : (ℤ × ℤ) → Bool}
    (hhit : (lowestCrossingWalk (hexRect w m) (rectLeftStart w m)
        (4 * m + 1) (2 * w + 4 * m + 3) (2 * w + 8 * m + 4) σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈
      bdryArc (hexRect w m) (rectLeftStart w m) (2 * w + 4 * m + 3) (2 * w + 8 * m + 4)) :
    let W := lowestCrossingWalk (hexRect w m) (rectLeftStart w m)
      (4 * m + 1) (2 * w + 4 * m + 3) (2 * w + 8 * m + 4) σ
    let γ := leftFaces (hexRect w m) W
    Disjoint (primalComp (hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w))))
        ((w : ℤ) + m, 2 * (m : ℤ)))
      (exploredFaces (hexRect w m) W) := by
  intro W γ
  have hdisj_U := disjoint_upperComp_exploredFaces (isHexJordanDomain_hexRect hw m)
    (rectLeftStart_mem w m) (isFourArcCorners_hexRect_LR hw m) hhit
  rw [(edgeFaces_hexRect_LR hw m).2.2.2] at hdisj_U
  rw [Finset.disjoint_left]
  intro p hpK hpE
  have hpR1 : p ∈ hexRect w m := by
    rw [mem_exploredFaces_iff] at hpE; exact hpE.2
  obtain ⟨_, w0, hw0⟩ := mem_primalComp_iff.mp hpK
  obtain ⟨w1, hw1⟩ := exists_folded_walk w0.reverse fun q hq ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hw0 q hq
  have hp_fold : foldRect w p = p := foldRect_of_mem hpR1
  have htop_R1 : ((w : ℤ) + m, 2 * (m : ℤ)) ∈ rectTop w m := by simp
  have htop_fold : foldRect w ((w : ℤ) + m, 2 * (m : ℤ)) = ((w : ℤ) + m, 2 * (m : ℤ)) :=
    foldRect_of_mem (m := m) (by simp only [mem_hexRect_iff]; omega)
  have hpU : p ∈ upperComp (hexRect w m) (rectTop w m) γ := by
    refine mem_upperComp_iff.mpr ⟨?_, ((w : ℤ) + m, 2 * (m : ℤ)), htop_R1,
      w1.copy hp_fold htop_fold, fun q hq ↦ ?_⟩
    · rw [← hp_fold]; exact hw1 _ (SimpleGraph.Walk.start_mem_support w1)
    · rw [SimpleGraph.Walk.support_copy] at hq; exact hw1 q hq
  exact Finset.disjoint_left.mp hdisj_U hpU hpE

end RSWGeometry

/-! ### Section 4: Symmetric Upper Component `rswComp` and Boundary Symmetry -/

section RSWComponent

/-- Left half of the top side of `hexRect (2 * w) m`. -/
def rectTopLeft (w m : ℕ) : Finset (ℤ × ℤ) :=
  (rectTop (2 * w) m).filter fun p ↦ 2 * p.1 - p.2 ≤ 2 * w

/-- Right half of the top side of `hexRect (2 * w) m`. -/
def rectTopRight (w m : ℕ) : Finset (ℤ × ℤ) :=
  (rectTop (2 * w) m).filter fun p ↦ 2 * w ≤ 2 * p.1 - p.2

@[simp] theorem mem_rectTopLeft_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectTopLeft w m ↔ p.2 = 2 * m ∧ (m : ℤ) ≤ p.1 ∧ p.1 ≤ w + m := by
  simp only [rectTopLeft, Finset.mem_filter, mem_rectTop_iff]; omega

@[simp] theorem mem_rectTopRight_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectTopRight w m ↔ p.2 = 2 * m ∧ (w : ℤ) + m ≤ p.1 ∧ p.1 ≤ 2 * w + m := by
  simp only [rectTopRight, Finset.mem_filter, mem_rectTop_iff]; omega

theorem vertReflAt_mem_rectTopLeft_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt (2 * w) p ∈ rectTopLeft w m ↔ p ∈ rectTopRight w m := by
  simp only [mem_rectTopLeft_iff, mem_rectTopRight_iff, triangularVertReflAt_def]; omega

theorem vertReflAt_mem_rectTopRight_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt (2 * w) p ∈ rectTopRight w m ↔ p ∈ rectTopLeft w m := by
  simp only [mem_rectTopLeft_iff, mem_rectTopRight_iff, triangularVertReflAt_def]; omega

theorem rectLeft_double_eq (w m : ℕ) :
    rectLeft (2 * w) m = rectLeft w m := by
  ext p; simp only [mem_rectLeft_iff]; omega

/-- Any adjacent pair `(p, q)` with `p ∈ K`, `q ∉ K` is separated by a boundary edge of `K`. -/
theorem exists_bdryEdge_of_adj {K : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ K) (hq : q ∉ K)
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    ∃ e ∈ bdryEdges K, hexLeft e = p ∧ hexRight e = q := by
  rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def] at hadj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨hexEdge1 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge1 p, ?_⟩
    · simp only [hexLeft_hexEdge1, hexRight_hexEdge1]; exact ⟨hp, by simpa using hq⟩
    · simp [hexRight_hexEdge1]
  · refine ⟨hexEdge4 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge4 p, ?_⟩
    · simp only [hexLeft_hexEdge4, hexRight_hexEdge4]
      exact ⟨hp, by simpa [sub_eq_add_neg] using hq⟩
    · simp [hexRight_hexEdge4, sub_eq_add_neg]
  · refine ⟨hexEdge3 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge3 p, ?_⟩
    · simp only [hexLeft_hexEdge3, hexRight_hexEdge3]; exact ⟨hp, by simpa using hq⟩
    · simp [hexRight_hexEdge3]
  · refine ⟨hexEdge0 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge0 p, ?_⟩
    · simp only [hexLeft_hexEdge0, hexRight_hexEdge0]
      exact ⟨hp, by simpa [sub_eq_add_neg] using hq⟩
    · simp [hexRight_hexEdge0, sub_eq_add_neg]
  · refine ⟨hexEdge2 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge2 p, ?_⟩
    · simp only [hexLeft_hexEdge2, hexRight_hexEdge2]; exact ⟨hp, by simpa using hq⟩
    · simp [hexRight_hexEdge2]
  · refine ⟨hexEdge5 p, mem_bdryEdges_iff.mpr ?_, hexLeft_hexEdge5 p, ?_⟩
    · simp only [hexLeft_hexEdge5, hexRight_hexEdge5]
      exact ⟨hp, by simpa [sub_eq_add_neg] using hq⟩
    · simp [hexRight_hexEdge5, sub_eq_add_neg]

theorem abs_snd_sub_le_one_of_adj {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    |q.2 - p.2| ≤ 1 := by
  rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def] at hadj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
  rw [abs_le]
  rcases hadj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `bdryNext D` is injective on `bdryEdges D` for every hexagonal Jordan domain `D`. -/
theorem bdryNext_injOn {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D) {e₁ e₂ : HexDirEdge}
    (h1 : e₁ ∈ bdryEdges D) (h2 : e₂ ∈ bdryEdges D)
    (heq : bdryNext D e₁ = bdryNext D e₂) : e₁ = e₂ := by
  set N := bdryOrbitLen D e₁
  have hN3 := bdryOrbitLen_ge_three h1
  obtain ⟨j, hjN, rfl⟩ := (bdryEdges_single_cycle hD h1).1 e₂ h2
  have h1eq : (bdryNext D)^[1] e₁ = (bdryNext D)^[j + 1] e₁ := by
    rw [Function.iterate_one, Function.iterate_succ_apply', heq]
  rw [← bdryNext_iterate_mod h1 1, ← bdryNext_iterate_mod h1 (j + 1)] at h1eq
  have hmod := bdryOrbit_injOn h1 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1eq
  rw [Nat.mod_eq_of_lt (by omega)] at hmod
  rcases lt_or_ge (j + 1) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have hj0 : j = 0 := by omega
    simp [hj0]
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega

theorem vertReflAt_double_mem_hexRect_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt (2 * w) p ∈ hexRect (2 * w) m ↔ p ∈ hexRect (2 * w) m := by
  simp only [mem_hexRect_iff, triangularVertReflAt_def]; omega

theorem vertReflAt_double_mem_rectRight_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt (2 * w) p ∈ rectRight (2 * w) m ↔ p ∈ rectLeft (2 * w) m := by
  simp only [mem_rectRight_iff, mem_rectLeft_iff, triangularVertReflAt_def]; omega

theorem top_notMem_symm {w m : ℕ} {γ : Finset (ℤ × ℤ)}
    (htop : ((w : ℤ) + m, 2 * (m : ℤ)) ∉ γ) :
    ((w : ℤ) + m, 2 * (m : ℤ)) ∉ γ ∪ γ.image (triangularVertReflAt (2 * w)) := by
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · exact htop h1
  · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp h2
    have hfix : r = ((w : ℤ) + m, 2 * (m : ℤ)) := by
      rw [← triangularVertReflAt_involutive (2 * w) r, hreq]
      simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
    exact htop (hfix ▸ hr)

/-- Symmetric upper component `K` in `hexRect (2 * w) m \ (γ ∪ ρ(γ))` containing
`w_top = (w + m, 2 * m)`. -/
noncomputable def rswComp (w m : ℕ) (γ : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  primalComp (hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w))))
    ((w : ℤ) + m, 2 * (m : ℤ))

theorem triangularVertReflAtIso_toHom_apply (s : ℤ) (p : ℤ × ℤ) :
    (triangularVertReflAtIso s).toHom p = triangularVertReflAt s p := rfl

theorem vertReflAt_mem_rswComp_iff (w m : ℕ) (γ : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    triangularVertReflAt (2 * w) p ∈ rswComp w m γ ↔ p ∈ rswComp w m γ := by
  have hS_symm : ∀ q, triangularVertReflAt (2 * w) q ∈
      hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w))) ↔
      q ∈ hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w))) := by
    intro q
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      vertReflAt_double_mem_hexRect_iff]
    refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
    · rintro (h | ⟨r, hr, hreq⟩)
      · exact Or.inr ⟨_, h, triangularVertReflAt_involutive (2 * w) q⟩
      · have : r = q := by
          rw [← triangularVertReflAt_involutive (2 * w) r, hreq, triangularVertReflAt_involutive]
        exact Or.inl (this ▸ hr)
    · rintro (h | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨q, h, rfl⟩
      · rw [triangularVertReflAt_involutive]; exact Or.inl hr
  have htop_fix : (triangularVertReflAtIso (2 * w)).toHom ((w : ℤ) + m, 2 * (m : ℤ)) =
      ((w : ℤ) + m, 2 * (m : ℤ)) := by
    rw [triangularVertReflAtIso_toHom_apply]
    simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
  have hdir : ∀ q, q ∈ rswComp w m γ → triangularVertReflAt (2 * w) q ∈ rswComp w m γ := by
    intro q hq
    obtain ⟨hqS, w0, hw0⟩ := mem_primalComp_iff.mp hq
    refine mem_primalComp_iff.mpr ⟨(hS_symm q).mpr hqS,
      (w0.map (triangularVertReflAtIso (2 * w)).toHom).copy htop_fix
        (triangularVertReflAtIso_toHom_apply (2 * w) q), fun r hr ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_map (triangularVertReflAtIso (2 * w)).toHom w0, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact (hS_symm x).mpr (hw0 x hx)
  refine ⟨fun h ↦ ?_, hdir p⟩
  have h' := hdir _ h
  rwa [triangularVertReflAt_involutive] at h'

theorem isHexJordanDomain_rswComp {w m : ℕ} (hw : 1 ≤ w)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ hexRect w m)
    (hγ_reach : ∀ p ∈ γ, ∃ u ∈ rectLeft w m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u p, ∀ q ∈ w0.support, q ∈ γ)
    (htop : ((w : ℤ) + m, 2 * (m : ℤ)) ∉ γ) :
    IsHexJordanDomain (rswComp w m γ) := by
  set S := γ ∪ γ.image (triangularVertReflAt (2 * w))
  have hS_sub : S ⊆ hexRect (2 * w) m := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · have := hγ_sub h; simp only [mem_hexRect_iff] at this ⊢; omega
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      rw [vertReflAt_double_mem_hexRect_iff]
      have := hγ_sub hr; simp only [mem_hexRect_iff] at this ⊢; omega
  have hS_reach : ∀ p ∈ S, ∃ v ∉ hexRect (2 * w) m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk p v,
        ∀ x ∈ w0.support, x ∈ S ∨ x ∉ hexRect (2 * w) m := by
    have hγ_out : ∀ p ∈ γ, ∃ v ∉ hexRect (2 * w) m,
        ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk p v,
          ∀ x ∈ w0.support, x ∈ S ∨ x ∉ hexRect (2 * w) m := by
      intro p hp
      obtain ⟨u, hu, wu, hwu⟩ := hγ_reach p hp
      have hv_out : (u.1 - 1, u.2) ∉ hexRect (2 * w) m := by
        simp only [mem_rectLeft_iff] at hu
        simp only [mem_hexRect_iff]; omega
      refine ⟨(u.1 - 1, u.2), hv_out, wu.reverse.append (.cons (triAdj_left u) .nil), fun x hx ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · left; exact Finset.mem_union_left _ (hwu x (by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact h1))
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at h2
        right; rwa [h2]
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hγ_out p h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v, hv, wr, hwr⟩ := hγ_out r hr
      refine ⟨triangularVertReflAt (2 * w) v,
        by rwa [vertReflAt_double_mem_hexRect_iff],
        (wr.map (triangularVertReflAtIso (2 * w)).toHom).copy
          (triangularVertReflAtIso_apply (2 * w) r)
          (triangularVertReflAtIso_apply (2 * w) v), fun x hx ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map (triangularVertReflAtIso (2 * w)).toHom wr, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rcases hwr y hy with hyS | hyR
      · left
        rcases Finset.mem_union.mp hyS with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, h1, rfl⟩)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
          exact Finset.mem_union_left _ (by
            change triangularVertReflAt (2 * w) (triangularVertReflAt (2 * w) z) ∈ γ
            rwa [triangularVertReflAt_involutive])
      · right
        change triangularVertReflAt (2 * w) y ∉ hexRect (2 * w) m
        rwa [vertReflAt_double_mem_hexRect_iff]
  have htop_mem : ((w : ℤ) + m, 2 * (m : ℤ)) ∈ hexRect (2 * w) m \ S :=
    Finset.mem_sdiff.mpr ⟨by simp only [mem_hexRect_iff]; omega, top_notMem_symm htop⟩
  exact isHexJordanDomain_primalComp (isHexJordanDomain_hexRect (by omega) m)
    hS_sub hS_reach htop_mem

theorem disjoint_rswComp_rectBottom {w m : ℕ} (hw : 1 ≤ w)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ hexRect w m)
    (hγ_cross : ∃ u ∈ rectLeft w m, ∃ v ∈ rectRight w m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ q ∈ w0.support, q ∈ γ) :
    Disjoint (rswComp w m γ) (rectBottom (2 * w) m) := by
  set R₂ := hexRect (2 * w) m
  set S := γ ∪ γ.image (triangularVertReflAt (2 * w))
  rw [Finset.disjoint_left]
  intro p hpK hpB
  obtain ⟨_, wK, hwK⟩ := mem_primalComp_iff.mp hpK
  obtain ⟨u, huL, v, hvR, wT, hwT⟩ := hγ_cross
  have hv_bridge : v = triangularVertReflAt (2 * w) v ∨
      SimpleGraph.triangularLatticeGraph.Adj v (triangularVertReflAt (2 * w) v) := by
    simp only [mem_rectRight_iff] at hvR
    rcases (show 2 * v.1 - v.2 = 2 * w ∨ 2 * v.1 - v.2 = 2 * w - 1 by omega) with h1 | h2
    · left; simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
    · right
      have : triangularVertReflAt (2 * w) v = (v.1 + 1, v.2) := by
        simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl
      rw [this]; exact triAdj_right v
  have hS_cross : ∃ wS : SimpleGraph.triangularLatticeGraph.Walk u
      (triangularVertReflAt (2 * w) u), ∀ q ∈ wS.support, q ∈ S := by
    let wR : SimpleGraph.triangularLatticeGraph.Walk
        (triangularVertReflAt (2 * w) v) (triangularVertReflAt (2 * w) u) :=
      ((wT.map (triangularVertReflAtIso (2 * w)).toHom).reverse).copy
        (triangularVertReflAtIso_apply (2 * w) v)
        (triangularVertReflAtIso_apply (2 * w) u)
    have hwR : ∀ q ∈ wR.support, q ∈ S := by
      intro q hq
      dsimp only [wR] at hq
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_map (triangularVertReflAtIso (2 * w)).toHom wT, List.mem_map] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hwT x hx, rfl⟩)
    rcases hv_bridge with heq | hadj
    · refine ⟨wT.append (wR.copy heq.symm rfl), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact Finset.mem_union_left _ (hwT q h1)
      · have hqR : q ∈ (wR.copy heq.symm rfl).support := List.mem_of_mem_tail h2
        rw [SimpleGraph.Walk.support_copy] at hqR; exact hwR q hqR
    · refine ⟨wT.append (.cons hadj wR), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact Finset.mem_union_left _ (hwT q h1)
      · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2; exact hwR q h2
  obtain ⟨wS, hwS⟩ := hS_cross
  have hS_sub : S ⊆ R₂ := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · have := hγ_sub h; simp only [R₂, mem_hexRect_iff] at this ⊢; omega
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      rw [show R₂ = hexRect (2 * w) m from rfl, vertReflAt_double_mem_hexRect_iff]
      have := hγ_sub hr; simp only [mem_hexRect_iff] at this ⊢; omega
  have hR₂_dom := isHexJordanDomain_hexRect (w := 2 * w) (by omega) m
  have he₀_R₂ := rectCycle_zero_mem (2 * w) m
  have hN₂ := bdryOrbitLen_hexRect (w := 2 * w) (by omega) m
  have huL₂ : u ∈ rectLeft (2 * w) m := by rwa [rectLeft_double_eq]
  have huR₂ : triangularVertReflAt (2 * w) u ∈ rectRight (2 * w) m :=
    (vertReflAt_double_mem_rectRight_iff w m u).mpr huL₂
  have htop_T : ((w : ℤ) + m, 2 * (m : ℤ)) ∈ rectTop (2 * w) m := by simp; omega
  rw [← edgeFaces_rectBottom (by omega) m, mem_edgeFaces] at hpB
  obtain ⟨eB, heB, hpB_eq⟩ := hpB
  rw [mem_bdryArc_iff] at heB
  obtain ⟨a₁, ha₁_lo, ha₁_hi, rfl⟩ := heB
  rw [← edgeFaces_rectTop (by omega) m, mem_edgeFaces] at htop_T
  obtain ⟨eT, heT, htop_eq⟩ := htop_T
  rw [mem_bdryArc_iff] at heT
  obtain ⟨a₂, ha₂_lo, ha₂_hi, rfl⟩ := heT
  rw [← edgeFaces_rectRight (by omega) m, mem_edgeFaces] at huR₂
  obtain ⟨eR, heR, huR_eq⟩ := huR₂
  rw [mem_bdryArc_iff] at heR
  obtain ⟨b₁, hb₁_lo, hb₁_hi, rfl⟩ := heR
  rw [← edgeFaces_rectLeft (by omega) m, mem_edgeFaces] at huL₂
  obtain ⟨eL, heL, huL_eq⟩ := huL₂
  rw [mem_bdryArc_iff] at heL
  obtain ⟨b₂, hb₂_lo, hb₂_hi, rfl⟩ := heL
  obtain ⟨q, hq1, hq2⟩ := primal_crossings_intersect hR₂_dom he₀_R₂
    (k₁ := 0) (k₂ := 2 * (2 * w) + 2) (k₃ := 2 * (2 * w) + 4 * m + 3)
    (k₄ := 4 * (2 * w) + 4 * m + 5) (by omega) (by omega) (by omega) (by rw [hN₂]; omega)
    ⟨ha₁_lo, ha₁_hi⟩ ⟨ha₂_lo, ha₂_hi⟩ ⟨hb₁_lo, hb₁_hi⟩ ⟨hb₂_lo, by rw [hN₂] at hb₂_hi ⊢; omega⟩
    (wK.reverse.copy hpB_eq.symm htop_eq.symm)
    (fun r hr ↦ by
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr
      exact (Finset.mem_sdiff.mp (hwK r hr)).1)
    (wS.reverse.copy huR_eq.symm huL_eq.symm)
    (fun r hr ↦ by
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr
      exact hS_sub (hwS r hr))
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq1 hq2
  exact (Finset.mem_sdiff.mp (hwK q hq1)).2 (hwS q hq2)

/-- Helper: boundary symmetry and strict left-half invariant on `K = rswComp w m γ`. -/
theorem rswComp_bdry_symm {w m : ℕ} (hw : 1 ≤ w)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ hexRect w m)
    (hγ_reach : ∀ p ∈ γ, ∃ u ∈ rectLeft w m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u p, ∀ q ∈ w0.support, q ∈ γ)
    (htop : ((w : ℤ) + m, 2 * (m : ℤ)) ∉ γ) :
    let K := rswComp w m γ
    let e₀ := hexEdge3 ((w : ℤ) + m, 2 * (m : ℤ))
    let N := bdryOrbitLen K e₀
    e₀ ∈ bdryEdges K ∧
    (bdryNext K)^[N - 1] e₀ = hexEdge2 ((w : ℤ) + m, 2 * (m : ℤ)) ∧
    hexLeft ((bdryNext K)^[N - 1] e₀) = hexLeft e₀ ∧
    (∀ k < N, hexEdgeRefl (2 * w) ((bdryNext K)^[k] e₀) = (bdryNext K)^[N - 1 - k] e₀) ∧
    (2 ∣ N ∧ 4 ≤ N) ∧
    (∀ k < N / 2,
      2 * (hexLeft ((bdryNext K)^[k] e₀)).1 - (hexLeft ((bdryNext K)^[k] e₀)).2 ≤ 2 * w ∧
      2 * (hexRight ((bdryNext K)^[k] e₀)).1 - (hexRight ((bdryNext K)^[k] e₀)).2 ≤ 2 * w) := by
  intro K e₀ N
  have hK_dom := isHexJordanDomain_rswComp hw hγ_sub hγ_reach htop
  have hK_symm := vertReflAt_mem_rswComp_iff w m γ
  let w_top : ℤ × ℤ := ((w : ℤ) + m, 2 * (m : ℤ))
  have hw_top_sdiff : w_top ∈ hexRect (2 * w) m \ (γ ∪ γ.image (triangularVertReflAt (2 * w))) :=
    Finset.mem_sdiff.mpr ⟨by simp only [w_top, mem_hexRect_iff]; omega, top_notMem_symm htop⟩
  have hw_top_K : w_top ∈ K := mem_primalComp_iff.mpr ⟨hw_top_sdiff, .nil, fun p hp ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp; rwa [hp]⟩
  have hK_sub : K ⊆ hexRect (2 * w) m :=
    fun p hp ↦ (Finset.mem_sdiff.mp (mem_primalComp_iff.mp hp).1).1
  have he₀ : e₀ ∈ bdryEdges K := by
    rw [mem_bdryEdges_iff, hexLeft_hexEdge3, hexRight_hexEdge3]
    refine ⟨hw_top_K, fun h ↦ ?_⟩
    have := hK_sub h; simp only [mem_hexRect_iff] at this; omega
  have he2 : hexEdge2 w_top ∈ bdryEdges K := by
    rw [mem_bdryEdges_iff, hexLeft_hexEdge2, hexRight_hexEdge2]
    refine ⟨hw_top_K, fun h ↦ ?_⟩
    have := hK_sub h; simp only [w_top, mem_hexRect_iff] at this; omega
  have hN3 := bdryOrbitLen_ge_three he₀
  have hret := (bdryOrbitLen_spec he₀).2.1
  have hnext2 : bdryNext K (hexEdge2 w_top) = e₀ := by
    rw [bdryNext_hexEdge2]
    have hnot : (w_top.1, w_top.2 + 1) ∉ K := fun h ↦ by
      have := hK_sub h; simp only [w_top, mem_hexRect_iff] at this; omega
    simp [hnot, e₀, w_top]
  have heN1 : (bdryNext K)^[N - 1] e₀ = hexEdge2 w_top := by
    refine bdryNext_injOn hK_dom (bdryNext_iterate_mem he₀ (N - 1)) he2 ?_
    rw [← Function.iterate_succ_apply' (bdryNext K), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega), hret, hnext2]
  have hcor0 : hexLeft ((bdryNext K)^[N - 1] e₀) = hexLeft e₀ := by
    rw [heN1, hexLeft_hexEdge2, hexLeft_hexEdge3]
  have hrefl0 : hexEdgeRefl (2 * w) e₀ = hexEdge2 w_top := by
    change hexEdgeRefl (2 * w) (((w_top.1, w_top.2), false), 2) = (((w_top.1, w_top.2), true), 1)
    simp [w_top, hexEdgeRefl, hexDirRefl, hexVertRefl, hexRev_def]
    omega
  have hrefl : ∀ k < N, hexEdgeRefl (2 * w) ((bdryNext K)^[k] e₀) =
      (bdryNext K)^[N - 1 - k] e₀ := by
    intro k hk
    induction k with
    | zero => simp only [Function.iterate_zero_apply, Nat.sub_zero]; rw [hrefl0, heN1]
    | succ j ih =>
      refine bdryNext_injOn hK_dom
        (hexEdgeRefl_mem_bdryEdges hK_symm (bdryNext_iterate_mem he₀ (j + 1)))
        (bdryNext_iterate_mem he₀ (N - 1 - (j + 1))) ?_
      rw [Function.iterate_succ_apply' (bdryNext K) j,
        bdryNext_hexEdgeRefl_bdryNext hK_symm (bdryNext_iterate_mem he₀ j), ih (by omega),
        ← Function.iterate_succ_apply' (bdryNext K), Nat.succ_eq_add_one,
        show N - 1 - (j + 1) + 1 = N - 1 - j by omega]
  have hN_even : 2 ∣ N ∧ 4 ≤ N := by
    have hmod : N % 2 = 0 := by
      by_contra hodd
      have hmid : N - 1 - N / 2 = N / 2 := by omega
      have hfix := hrefl (N / 2) (by omega)
      rw [hmid] at hfix
      exact hexEdgeRefl_ne_self (2 * w) _ hfix
    omega
  set h := N / 2
  have hN2h : N = 2 * h := by omega
  have hv_refl_iff : ∀ v : HexVertex, hexVertRefl (2 * w) v = v ↔ hexVertX v = 2 * w := by
    rintro ⟨⟨a, b⟩, flag⟩
    cases flag <;>
      simp only [hexVertRefl, hexVertX, Prod.mk.injEq, and_true] <;> omega
  have hv_refl : ∀ k, 0 < k → k < N →
      hexVertRefl (2 * w) ((bdryNext K)^[k] e₀).1 = ((bdryNext K)^[N - k] e₀).1 := by
    intro k hk0 hkN
    have hstep : (bdryNext K)^[k] e₀ = bdryNext K ((bdryNext K)^[k - 1] e₀) := by
      rw [← Function.iterate_succ_apply' (bdryNext K), Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega)]
    rw [hstep, bdryNext_source, ← hexEdgeRefl_fst, hrefl (k - 1) (by omega)]
    have hidx : N - 1 - (k - 1) = N - k := by omega
    rw [hidx]
  have hv_lt : ∀ k, 1 ≤ k → k < h → hexVertX ((bdryNext K)^[k] e₀).1 < 2 * w := by
    intro k hk1 hkh
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have h1 : ((bdryNext K)^[1] e₀).1 = hexTarget e₀ := by
          rw [Function.iterate_one, bdryNext_source]
        rw [h1]
        change hexVertX (hexTarget (((w_top.1, w_top.2), false), 2)) < 2 * w
        simp [w_top, hexTarget_def, hexNeighbor_false_two, hexVertX]; omega
      · have hprev := ih hjpos (by omega)
        have hne : hexVertX ((bdryNext K)^[j + 1] e₀).1 ≠ 2 * w := by
          intro heq
          have hfix := (hv_refl_iff _).mpr heq
          rw [hv_refl (j + 1) (by omega) (by omega)] at hfix
          have hedg := bdryEdges_source_inj
            (bdryNext_iterate_mem he₀ (N - (j + 1))) (bdryNext_iterate_mem he₀ (j + 1)) hfix
          have hidx := bdryOrbit_injOn he₀ (show N - (j + 1) < N by omega)
            (show j + 1 < N by omega) hedg
          omega
        have hstep := abs_le.mp (abs_hexVertX_target_sub ((bdryNext K)^[j] e₀))
        rw [← bdryNext_source K, ← Function.iterate_succ_apply' (bdryNext K),
          Nat.succ_eq_add_one] at hstep
        omega
  have hv_mid : hexVertX ((bdryNext K)^[h] e₀).1 = 2 * w := by
    refine (hv_refl_iff _).mp ?_
    rw [hv_refl h (by omega) (by omega)]
    have : N - h = h := by omega
    rw [this]
  have hfaces_le : ∀ k < h,
      2 * (hexLeft ((bdryNext K)^[k] e₀)).1 - (hexLeft ((bdryNext K)^[k] e₀)).2 ≤ 2 * w ∧
      2 * (hexRight ((bdryNext K)^[k] e₀)).1 - (hexRight ((bdryNext K)^[k] e₀)).2 ≤ 2 * w := by
    intro k hkh
    have hsum := hexVertX_add_target ((bdryNext K)^[k] e₀)
    rw [← bdryNext_source K, ← Function.iterate_succ_apply' (bdryNext K),
      Nat.succ_eq_add_one] at hsum
    have hdiff := abs_le.mp
      (abs_two_fst_sub_snd_le_two (hexLeft_adj_hexRight ((bdryNext K)^[k] e₀)))
    have h1 : hexVertX ((bdryNext K)^[k] e₀).1 ≤ 2 * w := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · change hexVertX ((w_top.1, w_top.2), false) ≤ 2 * w
        simp only [w_top, hexVertX]; omega
      · exact le_of_lt (hv_lt k hkpos hkh)
    have h2 : hexVertX ((bdryNext K)^[k + 1] e₀).1 ≤ 2 * w := by
      rcases (show k + 1 < h ∨ k + 1 = h by omega) with hlt | heq
      · exact le_of_lt (hv_lt (k + 1) (by omega) hlt)
      · rw [heq, hv_mid]
    have hstrict : hexVertX ((bdryNext K)^[k] e₀).1 +
        hexVertX ((bdryNext K)^[k + 1] e₀).1 < 4 * w := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h1lt := hv_lt 1 le_rfl (by omega)
        simp only [Nat.zero_add]
        omega
      · have hklt := hv_lt k hkpos hkh
        omega
    omega
  exact ⟨he₀, heN1, hcor0, hrefl, hN_even, hfaces_le⟩

end RSWComponent

end ProbabilityTheory
