module

public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Analysis.C0DirectSum.Theory
public import PaperLib.Analysis.Normed.BanachLattice.DisjointSequence
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Pointwise Order, Lattice Structure, Order-Continuous Norms, and Krengel's Operator

This module develops the coordinatewise order, vector lattice, solid norm, order-closed topology,
and order-continuous norm structure on $c_0$-direct sums `C0DirectSum 𝕜 X`, together with
order-continuity instances for products `E × F`, finite `PiLp` spaces, and the model spaces
`NormedSpace.c0SumLp ℝ p`, `NormedSpace.c0SumL1 ℝ`, and `NormedSpace.c0SumL2 ℝ`, culminating in
Krengel's Walsh–Hadamard block-isometry counterexample:

1. **Order, lattice, and solid-norm structure on `C0DirectSum 𝕜 X`**:
   - Pointwise `PartialOrder`, `IsOrderedAddMonoid`, `PosSMulMono`, `SMulPosMono`, and
     `OrderClosedTopology`.
   - Pointwise `Lattice`, `DistribLattice`, `HasSolidNorm`, `HasAMNorm`, and
     `HasOrderContinuousNorm` when the fibers carry compatible lattice and solid-norm structures.
2. **Order-continuity instances**:
   - `Prod.hasSolidNorm`, `Prod.instHasOrderContinuousNorm`, and `PiLp.instHasOrderContinuousNorm`
     (`1 ≤ p`, finite index type), yielding `NormedSpace.hasOrderContinuousNorm_c0SumLp`,
     `NormedSpace.hasOrderContinuousNorm_c0SumL1`, and `NormedSpace.hasOrderContinuousNorm_c0SumL2`
     (using `Real.instHasOrderContinuousNorm` from
     `PaperLib.Analysis.Normed.BanachLattice.DisjointSequence`).
3. **Walsh–Hadamard / Krengel isometric involution**:
   - Orthogonal involutive Hadamard matrices `C0DirectSum.hadamardMatrix n` of size `2^n × 2^n`
     with all entries of magnitude `2^(-n/2)` and nonnegative row sums.
   - Isometric involution `C0DirectSum.krengelOperator` on
     `C0DirectSum.KrengelSpace := C0DirectSum ℝ (fun n : ℕ ↦ PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ))`
     of operator norm `1` that fails `LinearMap.IsOrderBounded` on `[0, krengelWitness]`.

## Main declarations

- `C0DirectSum.instPartialOrder`, `C0DirectSum.le_def`, `C0DirectSum.lt_def`,
  `C0DirectSum.instIsOrderedAddMonoid`, `C0DirectSum.instPosSMulMono`,
  `C0DirectSum.instSMulPosMono`, `C0DirectSum.instOrderClosedTopology`
- `C0DirectSum.instMax`, `C0DirectSum.instMin`, `C0DirectSum.instSemilatticeSup`,
  `C0DirectSum.instSemilatticeInf`, `C0DirectSum.instLattice`, `C0DirectSum.instDistribLattice`,
  `C0DirectSum.coe_sup`, `C0DirectSum.sup_apply`, `C0DirectSum.coe_inf`, `C0DirectSum.inf_apply`,
  `C0DirectSum.abs_apply`, `C0DirectSum.posPart_apply`, `C0DirectSum.negPart_apply`,
  `C0DirectSum.instHasSolidNorm`, `C0DirectSum.instHasAMNorm`,
  `C0DirectSum.instHasOrderContinuousNorm`
- `Prod.hasSolidNorm`, `Prod.instHasOrderContinuousNorm`, `PiLp.instHasOrderContinuousNorm`,
  `NormedSpace.hasOrderContinuousNorm_c0SumLp`, `NormedSpace.hasOrderContinuousNorm_c0SumL1`,
  `NormedSpace.hasOrderContinuousNorm_c0SumL2`
- `C0DirectSum.KrengelSpace`, `C0DirectSum.hadamardMatrix`, `C0DirectSum.hadamardMatrix_mul_self`,
  `C0DirectSum.krengelBlockOp`, `C0DirectSum.krengelOperator`, `C0DirectSum.krengelWitness`,
  `C0DirectSum.not_bddAbove_krengelOperator_image_Icc`,
  `C0DirectSum.not_isOrderBounded_krengelOperator`
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal NNReal

private lemma isDirectedOrder_of_directedOn {α : Type*} [PartialOrder α] {S : Set α}
    (hdir : DirectedOn (· ≤ ·) S) : IsDirectedOrder S where
  directed a b := by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hcS⟩, hac, hbc⟩

private lemma finset_exists_le_of_directedOn {α : Type*} [PartialOrder α] {S : Set α}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) {ι : Type*} (s : Finset ι) (f : ι → S) :
    ∃ a₀ : S, ∀ i ∈ s, f i ≤ a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨⟨x₀, hx₀⟩, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a₀, ha₀⟩ := ih
    obtain ⟨c, hcS, hic, h0c⟩ := hdir (f i).1 (f i).2 a₀.1 a₀.2
    refine ⟨⟨c, hcS⟩, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hjs
    · exact hic
    · exact (ha₀ j hjs).trans h0c

/-! ### Section 1: Order, Lattice, Solid Norm, and Order Continuity on `C0DirectSum` -/

namespace C0DirectSum

section Order

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Coercion from `C0DirectSum 𝕜 X` to `∀ i, X i` is injective. -/
theorem coe_injective : Function.Injective (fun x : C0DirectSum 𝕜 X ↦ (x : ∀ i, X i)) :=
  fun _ _ h ↦ C0DirectSum.ext h

section PartialOrder

variable [∀ i, PartialOrder (X i)]

/-- Coordinatewise partial order on `C0DirectSum 𝕜 X`. -/
instance instPartialOrder : PartialOrder (C0DirectSum 𝕜 X) :=
  PartialOrder.lift (fun x : C0DirectSum 𝕜 X ↦ (x : ∀ i, X i)) coe_injective

/-- Coordinatewise characterization of `≤` on `C0DirectSum 𝕜 X`. -/
theorem le_def {x y : C0DirectSum 𝕜 X} : x ≤ y ↔ ∀ i, x i ≤ y i :=
  Iff.rfl

/-- Coordinatewise characterization of `<` on `C0DirectSum 𝕜 X`. -/
theorem lt_def {x y : C0DirectSum 𝕜 X} : x < y ↔ (∀ i, x i ≤ y i) ∧ ∃ i, x i < y i :=
  Pi.lt_def

/-- Coordinatewise characterization of `0 ≤ x` on `C0DirectSum 𝕜 X`. -/
theorem nonneg_iff {x : C0DirectSum 𝕜 X} : 0 ≤ x ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Coordinatewise translation-invariant ordered additive monoid structure on `C0DirectSum 𝕜 X`.
-/
instance instIsOrderedAddMonoid [∀ i, IsOrderedAddMonoid (X i)] :
    IsOrderedAddMonoid (C0DirectSum 𝕜 X) where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c i)

/-- Coordinatewise nonnegative scalar monotonicity on `C0DirectSum 𝕜 X`. -/
instance instPosSMulMono [Preorder 𝕜] [∀ i, PosSMulMono 𝕜 (X i)] :
    PosSMulMono 𝕜 (C0DirectSum 𝕜 X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h i := smul_le_smul_of_nonneg_left (h i) hc

/-- Coordinatewise monotonicity in the scalar on `C0DirectSum 𝕜 X`. -/
instance instSMulPosMono [Preorder 𝕜] [∀ i, SMulPosMono 𝕜 (X i)] :
    SMulPosMono 𝕜 (C0DirectSum 𝕜 X) where
  smul_le_smul_of_nonneg_right _ hx _ _ h i := smul_le_smul_of_nonneg_right h (hx i)

/-- If every fiber has an order-closed topology, then `C0DirectSum 𝕜 X` has an order-closed
topology. -/
instance instOrderClosedTopology [∀ i, OrderClosedTopology (X i)] :
    OrderClosedTopology (C0DirectSum 𝕜 X) := by
  refine ⟨?_⟩
  have heq : {p : C0DirectSum 𝕜 X × C0DirectSum 𝕜 X | p.1 ≤ p.2} =
      ⋂ i : ι, {p : C0DirectSum 𝕜 X × C0DirectSum 𝕜 X | p.1 i ≤ p.2 i} := by
    ext ⟨x, y⟩
    simp [le_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le ((proj 𝕜 X i).continuous.comp continuous_fst)
      ((proj 𝕜 X i).continuous.comp continuous_snd)

/-- Coordinatewise `single i v` is nonnegative if and only if `v` is nonnegative. -/
@[simp, grind =]
theorem single_nonneg_iff (i : ι) (v : X i) :
    0 ≤ single (𝕜 := 𝕜) i v ↔ 0 ≤ v := by
  classical
  refine ⟨fun h ↦ by simpa using h i, fun hv j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simp [hv]
  · simp [hj]

end PartialOrder

section Lattice

variable [∀ i, Lattice (X i)] [∀ i, IsOrderedAddMonoid (X i)] [∀ i, HasSolidNorm (X i)]

/-- Coordinatewise binary supremum on `C0DirectSum 𝕜 X`. -/
instance instMax : Max (C0DirectSum 𝕜 X) where
  max x y := mk (fun i ↦ x i ⊔ y i) <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_sup_le_add (x i) (y i))
      (by simpa using x.tendsto_norm_cofinite.add y.tendsto_norm_cofinite)

/-- Coercion of `x ⊔ y` in `C0DirectSum 𝕜 X` to a function equals `⇑x ⊔ ⇑y`. -/
@[simp, grind =]
theorem coe_sup (x y : C0DirectSum 𝕜 X) : (⇑(x ⊔ y) : ∀ i, X i) = ⇑x ⊔ ⇑y :=
  rfl

/-- Coordinatewise evaluation of `x ⊔ y` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem sup_apply (x y : C0DirectSum 𝕜 X) (i : ι) : (x ⊔ y) i = x i ⊔ y i :=
  rfl

/-- Coordinatewise `SemilatticeSup` structure on `C0DirectSum 𝕜 X`. -/
instance instSemilatticeSup : SemilatticeSup (C0DirectSum 𝕜 X) where
  sup := max
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hac hbc i := sup_le (hac i) (hbc i)

/-- Coordinatewise binary infimum on `C0DirectSum 𝕜 X`. -/
instance instMin : Min (C0DirectSum 𝕜 X) where
  min x y := mk (fun i ↦ x i ⊓ y i) <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_inf_le_add (x i) (y i))
      (by simpa using x.tendsto_norm_cofinite.add y.tendsto_norm_cofinite)

/-- Coercion of `x ⊓ y` in `C0DirectSum 𝕜 X` to a function equals `⇑x ⊓ ⇑y`. -/
@[simp, grind =]
theorem coe_inf (x y : C0DirectSum 𝕜 X) : (⇑(x ⊓ y) : ∀ i, X i) = ⇑x ⊓ ⇑y :=
  rfl

/-- Coordinatewise evaluation of `x ⊓ y` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem inf_apply (x y : C0DirectSum 𝕜 X) (i : ι) : (x ⊓ y) i = x i ⊓ y i :=
  rfl

/-- Coordinatewise `SemilatticeInf` structure on `C0DirectSum 𝕜 X`. -/
instance instSemilatticeInf : SemilatticeInf (C0DirectSum 𝕜 X) where
  inf := min
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hab hac i := le_inf (hab i) (hac i)

/-- Coordinatewise `Lattice` structure on `C0DirectSum 𝕜 X`. -/
instance instLattice : Lattice (C0DirectSum 𝕜 X) where

/-- Coordinatewise evaluation of `|x|` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem abs_apply (x : C0DirectSum 𝕜 X) (i : ι) : |x| i = |x i| :=
  rfl

/-- Coordinatewise evaluation of `x⁺` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem posPart_apply (x : C0DirectSum 𝕜 X) (i : ι) : x⁺ i = (x i)⁺ :=
  rfl

/-- Coordinatewise evaluation of `x⁻` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem negPart_apply (x : C0DirectSum 𝕜 X) (i : ι) : x⁻ i = (x i)⁻ :=
  rfl

/-- The supremum norm on `C0DirectSum 𝕜 X` is solid whenever every fiber norm is solid. -/
instance instHasSolidNorm : HasSolidNorm (C0DirectSum 𝕜 X) where
  solid _ y h := (norm_le_iff (norm_nonneg y)).2 fun i ↦
    (HasSolidNorm.solid (by simpa only [abs_apply] using h i)).trans (norm_apply_le_norm y i)

/-- When every fiber carries an abstract `M`-norm, `C0DirectSum 𝕜 X` carries an abstract `M`-norm.
-/
instance instHasAMNorm [∀ i, HasAMNorm (X i)] : HasAMNorm (C0DirectSum 𝕜 X) where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ ?_
    · refine (norm_le_iff (le_max_of_le_left (norm_nonneg x))).2 fun i ↦ ?_
      rw [sup_apply, HasAMNorm.norm_sup_eq_max (hx i) (hy i)]
      exact max_le_max (norm_apply_le_norm x i) (norm_apply_le_norm y i)
    · exact max_le
        ((norm_le_iff (norm_nonneg _)).2 fun i ↦
          (le_max_left ‖x i‖ ‖y i‖).trans
            ((HasAMNorm.norm_sup_eq_max (hx i) (hy i)).symm.trans_le
              (norm_apply_le_norm (x ⊔ y) i)))
        ((norm_le_iff (norm_nonneg _)).2 fun i ↦
          (le_max_right ‖x i‖ ‖y i‖).trans
            ((HasAMNorm.norm_sup_eq_max (hx i) (hy i)).symm.trans_le
              (norm_apply_le_norm (x ⊔ y) i)))

private lemma exists_coord_tendsto_of_directed [∀ i, HasOrderContinuousNorm (X i)]
    {S : Set (C0DirectSum 𝕜 X)} (hne : S.Nonempty) (hnonneg : ∀ x ∈ S, 0 ≤ x)
    (hdir : DirectedOn (· ≤ ·) S) {b : C0DirectSum 𝕜 X} (hb : ∀ ⦃x⦄, x ∈ S → x ≤ b) :
    ∃ (u : ∀ i, X i), Tendsto (fun i ↦ ‖u i‖) cofinite (𝓝 0) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ b i) ∧
      (∀ (i : ι) ⦃x : C0DirectSum 𝕜 X⦄, x ∈ S → x i ≤ u i) ∧
      (∀ i, Tendsto (Subtype.val : ((fun x : C0DirectSum 𝕜 X ↦ x i) '' S) → X i)
        atTop (𝓝 (u i))) := by
  let S_i (i : ι) : Set (X i) := (fun x : C0DirectSum 𝕜 X ↦ x i) '' S
  have hne_i (i : ι) : (S_i i).Nonempty := hne.image _
  have hnonneg_i (i : ι) : ∀ v ∈ S_i i, 0 ≤ v := by
    rintro _ ⟨x, hxS, rfl⟩
    exact hnonneg x hxS i
  have hdir_i (i : ι) : DirectedOn (· ≤ ·) (S_i i) := by
    rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
    obtain ⟨z, hzS, hxz, hyz⟩ := hdir x hxS y hyS
    exact ⟨z i, ⟨z, hzS, rfl⟩, hxz i, hyz i⟩
  have hbdd_i (i : ι) : BddAbove (S_i i) := ⟨b i, by
    rintro _ ⟨x, hxS, rfl⟩
    exact hb hxS i⟩
  have hu_ex (i : ι) :=
    HasOrderContinuousNorm.exists_tendsto (E := X i)
      (hne_i i) (hnonneg_i i) (hdir_i i) (hbdd_i i)
  obtain ⟨u, hu_lim⟩ := Classical.axiomOfChoice hu_ex
  have hSi_ne (i : ι) : Nonempty (S_i i) := (hne_i i).to_subtype
  have hSi_dir (i : ι) : IsDirectedOrder (S_i i) := isDirectedOrder_of_directedOn (hdir_i i)
  have hu_nonneg (i : ι) : 0 ≤ u i :=
    ge_of_tendsto' (hu_lim i) fun v ↦ hnonneg_i i v.1 v.2
  have hu_le_b (i : ι) : u i ≤ b i :=
    le_of_tendsto' (hu_lim i) fun v ↦ by
      obtain ⟨x, hxS, hxv⟩ := v.2
      exact hxv ▸ hb hxS i
  have h_le_u (i : ι) ⦃x : C0DirectSum 𝕜 X⦄ (hxS : x ∈ S) : x i ≤ u i := by
    have hmem : x i ∈ S_i i := ⟨x, hxS, rfl⟩
    exact ge_of_tendsto (hu_lim i) (eventually_ge_atTop (⟨x i, hmem⟩ : S_i i))
  have hu_c0 : Tendsto (fun i ↦ ‖u i‖) cofinite (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ norm_le_norm_of_nonneg_of_le (hu_nonneg i) (hu_le_b i))
      b.tendsto_norm_cofinite
  exact ⟨u, hu_c0, fun i ↦ ⟨hu_nonneg i, hu_le_b i⟩, h_le_u, hu_lim⟩

private lemma tendsto_mk_of_coord_tendsto
    {S : Set (C0DirectSum 𝕜 X)} (hne : S.Nonempty) (hnonneg : ∀ x ∈ S, 0 ≤ x)
    (hdir : DirectedOn (· ≤ ·) S) {b : C0DirectSum 𝕜 X}
    {u : ∀ i, X i} (hu_c0 : Tendsto (fun i ↦ ‖u i‖) cofinite (𝓝 0))
    (hu_le_b : ∀ i, u i ≤ b i)
    (h_le_u : ∀ (i : ι) ⦃x : C0DirectSum 𝕜 X⦄, x ∈ S → x i ≤ u i)
    (hu_lim : ∀ i, Tendsto (Subtype.val : ((fun x : C0DirectSum 𝕜 X ↦ x i) '' S) → X i)
      atTop (𝓝 (u i))) :
    Tendsto (Subtype.val : S → C0DirectSum 𝕜 X) atTop (𝓝 (mk u hu_c0)) := by
  have hS_ne : Nonempty S := hne.to_subtype
  have hS_dir : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hb_ev : ∀ᶠ i in cofinite, ‖b i‖ < ε / 2 := by
    simpa using (NormedAddGroup.tendsto_nhds_zero.1 b.tendsto_norm_cofinite) (ε / 2) hε2
  have hfin : {i : ι | ¬ ‖b i‖ < ε / 2}.Finite := by
    simpa [eventually_cofinite] using hb_ev
  have ha_ex (i : ι) : ∃ a : S, ∀ x : S, a ≤ x → dist (x.1 i) (u i) < ε / 2 := by
    have hSi_ne : Nonempty ((fun x : C0DirectSum 𝕜 X ↦ x i) '' S) := (hne.image _).to_subtype
    have hSi_dir : IsDirectedOrder ((fun x : C0DirectSum 𝕜 X ↦ x i) '' S) := by
      refine isDirectedOrder_of_directedOn ?_
      rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
      obtain ⟨z, hzS, hxz, hyz⟩ := hdir x hxS y hyS
      exact ⟨z i, ⟨z, hzS, rfl⟩, hxz i, hyz i⟩
    have hlim_i := Metric.tendsto_nhds.1 (hu_lim i) (ε / 2) hε2
    rw [eventually_atTop] at hlim_i
    obtain ⟨⟨y₀, a, haS, rfl⟩, hv₀⟩ := hlim_i
    exact ⟨⟨a, haS⟩, fun x hax ↦ hv₀ ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩ (hax i)⟩
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice ha_ex
  obtain ⟨a₀, ha₀⟩ := finset_exists_le_of_directedOn hne hdir hfin.toFinset a
  rw [eventually_atTop]
  refine ⟨a₀, fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff hε2.le).2 fun i ↦ ?_).trans_lt (half_lt_self hε)
  rw [sub_apply, mk_apply]
  by_cases hi : i ∈ hfin.toFinset
  · have hd : dist (x.1 i) (u i) < ε / 2 := ha i x ((ha₀ i hi).trans hx)
    rw [dist_eq_norm] at hd
    exact hd.le
  · have hbi : ‖b i‖ < ε / 2 := by
      simpa [hfin.mem_toFinset] using hi
    have h0_sub : 0 ≤ u i - x.1 i := sub_nonneg.2 (h_le_u i x.2)
    have hsub_le_b : u i - x.1 i ≤ b i := by
      calc u i - x.1 i ≤ u i - 0 := sub_le_sub_left (hnonneg x.1 x.2 i) (u i)
        _ = u i := sub_zero (u i)
        _ ≤ b i := hu_le_b i
    calc ‖x.1 i - u i‖ = ‖u i - x.1 i‖ := norm_sub_rev (x.1 i) (u i)
      _ ≤ ‖b i‖ := norm_le_norm_of_nonneg_of_le h0_sub hsub_le_b
      _ ≤ ε / 2 := hbi.le

/-- If every fiber has order-continuous norm (alongside a solid lattice norm), then
`C0DirectSum 𝕜 X` has order-continuous norm. -/
instance instHasOrderContinuousNorm [∀ i, HasOrderContinuousNorm (X i)] :
    HasOrderContinuousNorm (C0DirectSum 𝕜 X) where
  exists_tendsto _ hne hnonneg hdir hbdd := by
    obtain ⟨b, hb⟩ := hbdd
    obtain ⟨u, hu_c0, hu_b, h_le_u, hu_lim⟩ :=
      exists_coord_tendsto_of_directed hne hnonneg hdir hb
    exact ⟨mk u hu_c0,
      tendsto_mk_of_coord_tendsto hne hnonneg hdir hu_c0 (fun i ↦ (hu_b i).2) h_le_u hu_lim⟩

end Lattice

section DistribLattice

variable [∀ i, DistribLattice (X i)] [∀ i, IsOrderedAddMonoid (X i)] [∀ i, HasSolidNorm (X i)]

/-- Coordinatewise `DistribLattice` structure on `C0DirectSum 𝕜 X`. -/
instance instDistribLattice : DistribLattice (C0DirectSum 𝕜 X) where
  le_sup_inf _ _ _ _ := le_sup_inf

end DistribLattice

end Order

end C0DirectSum

/-! ### Section 2: Order-Continuous Norm Instances for `E × F`, `PiLp`, and `c0SumLp` -/

namespace Prod

/-- Product of normed lattices with solid norms carries a solid sup-norm. -/
theorem hasSolidNorm {E F : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] : HasSolidNorm (E × F) where
  solid _ _ h := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (HasSolidNorm.solid h.1) (HasSolidNorm.solid h.2)

/-- Product of seminormed partially ordered groups with order-continuous norms has order-continuous
norm. -/
instance instHasOrderContinuousNorm {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [HasOrderContinuousNorm E]
    [SeminormedAddCommGroup F] [PartialOrder F] [HasOrderContinuousNorm F] :
    HasOrderContinuousNorm (E × F) where
  exists_tendsto S hne hnonneg hdir hbdd := by
    have hS_ne : Nonempty S := hne.to_subtype
    have hS_dir : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    obtain ⟨b, hb⟩ := hbdd
    let S₁ : Set E := Prod.fst '' S
    let S₂ : Set F := Prod.snd '' S
    have hne₁ : S₁.Nonempty := hne.image _
    have hne₂ : S₂.Nonempty := hne.image _
    have hnonneg₁ : ∀ x ∈ S₁, 0 ≤ x := by rintro _ ⟨p, hp, rfl⟩; exact (hnonneg p hp).1
    have hnonneg₂ : ∀ y ∈ S₂, 0 ≤ y := by rintro _ ⟨p, hp, rfl⟩; exact (hnonneg p hp).2
    have hdir₁ : DirectedOn (· ≤ ·) S₁ := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
      exact ⟨r.1, ⟨r, hr, rfl⟩, hpr.1, hqr.1⟩
    have hdir₂ : DirectedOn (· ≤ ·) S₂ := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
      exact ⟨r.2, ⟨r, hr, rfl⟩, hpr.2, hqr.2⟩
    have hbdd₁ : BddAbove S₁ := ⟨b.1, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).1⟩
    have hbdd₂ : BddAbove S₂ := ⟨b.2, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).2⟩
    obtain ⟨u₁, hu₁⟩ := HasOrderContinuousNorm.exists_tendsto hne₁ hnonneg₁ hdir₁ hbdd₁
    obtain ⟨u₂, hu₂⟩ := HasOrderContinuousNorm.exists_tendsto hne₂ hnonneg₂ hdir₂ hbdd₂
    have hS₁_ne : Nonempty S₁ := hne₁.to_subtype
    have hS₂_ne : Nonempty S₂ := hne₂.to_subtype
    have hS₁_dir : IsDirectedOrder S₁ := isDirectedOrder_of_directedOn hdir₁
    have hS₂_dir : IsDirectedOrder S₂ := isDirectedOrder_of_directedOn hdir₂
    let φ₁ : S → S₁ := fun p ↦ ⟨p.1.1, p.1, p.2, rfl⟩
    let φ₂ : S → S₂ := fun p ↦ ⟨p.1.2, p.1, p.2, rfl⟩
    have hφ₁ : Tendsto φ₁ atTop atTop := tendsto_atTop.2 fun ⟨_, p, hp, rfl⟩ ↦
      eventually_atTop.2 ⟨⟨p, hp⟩, fun _ hq ↦ hq.1⟩
    have hφ₂ : Tendsto φ₂ atTop atTop := tendsto_atTop.2 fun ⟨_, p, hp, rfl⟩ ↦
      eventually_atTop.2 ⟨⟨p, hp⟩, fun _ hq ↦ hq.2⟩
    exact ⟨(u₁, u₂), (hu₁.comp hφ₁).prodMk_nhds (hu₂.comp hφ₂)⟩

end Prod

namespace PiLp

/-- Every finite `L^p` product (`1 ≤ p`) of lattices with order-continuous norms has
order-continuous norm. -/
instance instHasOrderContinuousNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, Lattice (E i)]
    [∀ i, HasOrderContinuousNorm (E i)] : HasOrderContinuousNorm (PiLp p E) where
  exists_tendsto S hne hnonneg hdir hbdd := by
    have hS_ne : Nonempty S := hne.to_subtype
    have hS_dir : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    obtain ⟨b, hb⟩ := hbdd
    let S_i (i : ι) : Set (E i) := (fun x : PiLp p E ↦ x i) '' S
    have hne_i (i : ι) : (S_i i).Nonempty := hne.image _
    have hnonneg_i (i : ι) : ∀ v ∈ S_i i, 0 ≤ v := by
      rintro _ ⟨x, hxS, rfl⟩
      exact (WithLp.ofLp_le_ofLp.2 (hnonneg x hxS)) i
    have hdir_i (i : ι) : DirectedOn (· ≤ ·) (S_i i) := by
      rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
      obtain ⟨z, hzS, hxz, hyz⟩ := hdir x hxS y hyS
      exact ⟨z i, ⟨z, hzS, rfl⟩, (WithLp.ofLp_le_ofLp.2 hxz) i, (WithLp.ofLp_le_ofLp.2 hyz) i⟩
    have hbdd_i (i : ι) : BddAbove (S_i i) := ⟨b i, by
      rintro _ ⟨x, hxS, rfl⟩
      exact (WithLp.ofLp_le_ofLp.2 (hb hxS)) i⟩
    have hu_ex (i : ι) :=
      HasOrderContinuousNorm.exists_tendsto (E := E i)
        (hne_i i) (hnonneg_i i) (hdir_i i) (hbdd_i i)
    choose u hu_lim using hu_ex
    have hSi_ne (i : ι) : Nonempty (S_i i) := (hne_i i).to_subtype
    have hSi_dir (i : ι) : IsDirectedOrder (S_i i) := isDirectedOrder_of_directedOn (hdir_i i)
    let φ (i : ι) : S → S_i i := fun x ↦ ⟨x.1 i, x.1, x.2, rfl⟩
    have hφ (i : ι) : Tendsto (φ i) atTop atTop := tendsto_atTop.2 fun ⟨_, y, hy, rfl⟩ ↦
      eventually_atTop.2 ⟨⟨y, hy⟩, fun x hxy ↦ (WithLp.ofLp_le_ofLp.2 (show y ≤ x.1 from hxy)) i⟩
    have hpi : Tendsto (fun x : S ↦ fun i : ι ↦ x.1 i) atTop (𝓝 u) :=
      tendsto_pi_nhds.2 fun i ↦ (hu_lim i).comp (hφ i)
    exact ⟨WithLp.toLp p u, (PiLp.continuous_toLp p E).continuousAt.tendsto.comp hpi⟩

end PiLp

namespace NormedSpace

/-- For every `1 ≤ p ≤ ∞`, the model space `c0SumLp ℝ p` has order-continuous norm. -/
theorem hasOrderContinuousNorm_c0SumLp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    HasOrderContinuousNorm (c0SumLp ℝ p) :=
  inferInstance

/-- The model space `c0SumL1 ℝ` has order-continuous norm. -/
theorem hasOrderContinuousNorm_c0SumL1 : HasOrderContinuousNorm (c0SumL1 ℝ) :=
  inferInstance

/-- The model space `c0SumL2 ℝ` has order-continuous norm. -/
theorem hasOrderContinuousNorm_c0SumL2 : HasOrderContinuousNorm (c0SumL2 ℝ) :=
  inferInstance

end NormedSpace

/-! ### Section 3: Walsh–Hadamard / Krengel Operator and Nilpotent Semigroup Witness -/

namespace C0DirectSum

/-- The Krengel $c_0$-direct-sum Hilbert-block Banach lattice
`(\bigoplus_{n=0}^{\infty} \ell_2^{2^n}(\mathbb{R}))_{c_0}`. -/
abbrev KrengelSpace : Type :=
  C0DirectSum ℝ (fun n : ℕ ↦ PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ))

/-- `KrengelSpace` has order-continuous norm. -/
theorem hasOrderContinuousNorm_krengelSpace : HasOrderContinuousNorm KrengelSpace :=
  inferInstance

/-- The product Banach lattice `KrengelSpace × KrengelSpace` has order-continuous norm. -/
theorem hasOrderContinuousNorm_krengelProd :
    HasOrderContinuousNorm (KrengelSpace × KrengelSpace) :=
  inferInstance

/-- Canonical bijection between `Fin (2 ^ n)` and `Fin n → Bool`. -/
def finPowTwoEquivBoolFun (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm

/-- Normalized real Walsh–Hadamard orthogonal matrix of order `2 ^ n`. -/
def hadamardMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun i j ↦ (2 : ℝ) ^ (-(n : ℝ) / 2) *
    ∏ k : Fin n, if finPowTwoEquivBoolFun n i k && finPowTwoEquivBoolFun n j k then -1 else 1

/-- Definitional unfolding of `C0DirectSum.hadamardMatrix`. -/
lemma hadamardMatrix_def (n : ℕ) :
    hadamardMatrix n = Matrix.of fun i j ↦ (2 : ℝ) ^ (-(n : ℝ) / 2) *
      ∏ k : Fin n, if finPowTwoEquivBoolFun n i k && finPowTwoEquivBoolFun n j k then -1 else 1 :=
  rfl

/-- Entrywise formula for `C0DirectSum.hadamardMatrix n`. -/
@[simp, grind =]
theorem hadamardMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    hadamardMatrix n i j = (2 : ℝ) ^ (-(n : ℝ) / 2) *
      ∏ k : Fin n,
        if finPowTwoEquivBoolFun n i k && finPowTwoEquivBoolFun n j k then -1 else 1 :=
  rfl

/-- `hadamardMatrix n` is symmetric. -/
theorem hadamardMatrix_symm (n : ℕ) (i j : Fin (2 ^ n)) :
    hadamardMatrix n i j = hadamardMatrix n j i := by
  simp [Bool.and_comm]

/-- Every entry of `hadamardMatrix n` has absolute value `2 ^ (-(n : ℝ) / 2)`. -/
theorem abs_hadamardMatrix (n : ℕ) (i j : Fin (2 ^ n)) :
    |hadamardMatrix n i j| = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [hadamardMatrix_apply, abs_mul, abs_of_pos (by positivity), Finset.abs_prod]
  have hprod : ∏ k : Fin n,
      |if finPowTwoEquivBoolFun n i k && finPowTwoEquivBoolFun n j k then (-1 : ℝ) else 1| = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      cases finPowTwoEquivBoolFun n i k && finPowTwoEquivBoolFun n j k <;> norm_num
  rw [hprod, mul_one]

/-- `hadamardMatrix n` is an orthogonal involution: `(hadamardMatrix n) * (hadamardMatrix n) = 1`.
-/
theorem hadamardMatrix_mul_self (n : ℕ) : hadamardMatrix n * hadamardMatrix n = 1 := by
  ext i m
  rw [Matrix.mul_apply, Matrix.one_apply]
  let a := finPowTwoEquivBoolFun n i
  let c := finPowTwoEquivBoolFun n m
  have hsum : ∑ j : Fin (2 ^ n), hadamardMatrix n i j * hadamardMatrix n j m =
      (2 : ℝ) ^ (-(n : ℝ)) * ∑ b : Fin n → Bool, ∏ k : Fin n,
        (if a k && b k then (-1 : ℝ) else 1) * (if b k && c k then -1 else 1) := by
    rw [← (finPowTwoEquivBoolFun n).symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [hadamardMatrix_apply, Equiv.apply_symm_apply]
    have hpow : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    calc ((2 : ℝ) ^ (-(n : ℝ) / 2) * ∏ k : Fin n, if a k && b k then (-1 : ℝ) else 1) *
          ((2 : ℝ) ^ (-(n : ℝ) / 2) * ∏ k : Fin n, if b k && c k then (-1 : ℝ) else 1)
        = ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
            ((∏ k : Fin n, if a k && b k then (-1 : ℝ) else 1) *
              (∏ k : Fin n, if b k && c k then (-1 : ℝ) else 1)) := by ring
      _ = (2 : ℝ) ^ (-(n : ℝ)) *
            ∏ k : Fin n, (if a k && b k then (-1 : ℝ) else 1) * (if b k && c k then -1 else 1) := by
          rw [hpow, Finset.prod_mul_distrib]
  rw [hsum]
  have hprod_sum : ∑ b : Fin n → Bool, ∏ k : Fin n,
      (if a k && b k then (-1 : ℝ) else 1) * (if b k && c k then -1 else 1) =
      ∏ k : Fin n, ∑ β : Bool,
        (if a k && β then (-1 : ℝ) else 1) * (if β && c k then -1 else 1) :=
    (Fintype.prod_sum fun k β ↦
      (if a k && β then (-1 : ℝ) else 1) * (if β && c k then -1 else 1)).symm
  rw [hprod_sum]
  have hfactor (k : Fin n) : ∑ β : Bool,
      (if a k && β then (-1 : ℝ) else 1) * (if β && c k then -1 else 1) =
      if a k = c k then 2 else 0 := by
    cases h1 : a k <;> cases h2 : c k <;> simp; norm_num
  simp_rw [hfactor]
  by_cases him : i = m
  · subst him
    simp only [a, c, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      neg_add_cancel, Real.rpow_zero]
  · have hne : a ≠ c := fun h ↦ him ((finPowTwoEquivBoolFun n).injective h)
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hne
    have hprod0 : (∏ k : Fin n, if a k = c k then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
    simp [him, hprod0]

/-- Every row sum of `hadamardMatrix n` is nonnegative. -/
theorem sum_hadamardMatrix_nonneg (n : ℕ) (i : Fin (2 ^ n)) :
    0 ≤ ∑ j : Fin (2 ^ n), hadamardMatrix n i j := by
  let j₀ : Fin (2 ^ n) := (finPowTwoEquivBoolFun n).symm (fun _ ↦ false)
  have hj₀ (j : Fin (2 ^ n)) : hadamardMatrix n j j₀ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    simp [j₀, hadamardMatrix_apply]
  have hmul : ∑ j : Fin (2 ^ n), hadamardMatrix n i j * hadamardMatrix n j j₀ =
      if i = j₀ then 1 else 0 := by
    have h := congrFun (congrFun (hadamardMatrix_mul_self n) i) j₀
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hj₀, ← Finset.sum_mul] at hmul
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
  by_cases hi : i = j₀
  · subst hi
    simp only [ite_true] at hmul
    nlinarith
  · simp only [hi, ite_false] at hmul
    exact (mul_eq_zero.1 hmul).resolve_right hpow_pos.ne' |>.ge

/-- The orthogonal involutive Walsh–Hadamard operator on `PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ)`. -/
def krengelBlockOp (n : ℕ) :
    PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ) →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ) where
  toFun x := WithLp.toLp 2 fun i ↦ ∑ j : Fin (2 ^ n), hadamardMatrix n i j * x j
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    have hmul := hadamardMatrix_mul_self n
    have hent (j k : Fin (2 ^ n)) :
        ∑ i : Fin (2 ^ n), hadamardMatrix n i j * hadamardMatrix n i k =
          if j = k then 1 else 0 := by
      have h := congrFun (congrFun hmul j) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
      rw [hadamardMatrix_symm n i j]
    calc ∑ i : Fin (2 ^ n), ‖∑ j : Fin (2 ^ n), hadamardMatrix n i j * x j‖ ^ 2
        = ∑ i : Fin (2 ^ n), (∑ j : Fin (2 ^ n), hadamardMatrix n i j * x j) *
            (∑ k : Fin (2 ^ n), hadamardMatrix n i k * x k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
      _ = ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), ∑ k : Fin (2 ^ n),
            (hadamardMatrix n i j * hadamardMatrix n i k) * (x j * x k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin (2 ^ n), ∑ k : Fin (2 ^ n),
            (∑ i : Fin (2 ^ n), hadamardMatrix n i j * hadamardMatrix n i k) * (x j * x k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin (2 ^ n), ‖x j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [hent, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_eq_single j]
          · simp [Real.norm_eq_abs, sq]
          · intro k _ hkj
            simp [hkj.symm]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim

/-- Coordinate evaluation of `C0DirectSum.krengelBlockOp n x`. -/
@[simp, grind =]
theorem krengelBlockOp_apply (n : ℕ) (x : PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ)) (i : Fin (2 ^ n)) :
    krengelBlockOp n x i = ∑ j : Fin (2 ^ n), hadamardMatrix n i j * x j :=
  rfl

/-- `krengelBlockOp n` is an involution. -/
theorem krengelBlockOp_involutive (n : ℕ) (x : PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ)) :
    krengelBlockOp n (krengelBlockOp n x) = x := by
  ext i
  simp only [krengelBlockOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul (k : Fin (2 ^ n)) :
      ∑ j : Fin (2 ^ n), hadamardMatrix n i j * (hadamardMatrix n j k * x k) =
        (if i = k then 1 else 0) * x k := by
    have h := congrFun (congrFun (hadamardMatrix_mul_self n) i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    calc ∑ j : Fin (2 ^ n), hadamardMatrix n i j * (hadamardMatrix n j k * x k)
        = (∑ j : Fin (2 ^ n), hadamardMatrix n i j * hadamardMatrix n j k) * x k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (if i = k then 1 else 0) * x k := by rw [h]
  simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The block-diagonal Krengel linear isometry on `KrengelSpace`. -/
def krengelOperatorLI : KrengelSpace →ₗᵢ[ℝ] KrengelSpace where
  toFun x := mk (fun n ↦ krengelBlockOp n (x n)) <| by
    simpa only [mk_apply, LinearIsometry.norm_map] using x.tendsto_norm_cofinite
  map_add' x y := by ext n i; simp
  map_smul' r x := by ext n i; simp
  norm_map' x := by
    simp only [norm_def]
    congr 1 with n
    exact (krengelBlockOp n).norm_map (x n)

/-- Coordinate block evaluation of `C0DirectSum.krengelOperatorLI x`. -/
@[simp, grind =]
theorem krengelOperatorLI_apply (x : KrengelSpace) (n : ℕ) :
    krengelOperatorLI x n = krengelBlockOp n (x n) :=
  rfl

/-- The block-diagonal Krengel bounded linear operator `KrengelSpace →L[ℝ] KrengelSpace` of
operator norm `1`. -/
def krengelOperator : KrengelSpace →L[ℝ] KrengelSpace :=
  krengelOperatorLI.toContinuousLinearMap

/-- Definitional unfolding of `C0DirectSum.krengelOperator`. -/
lemma krengelOperator_def : krengelOperator = krengelOperatorLI.toContinuousLinearMap :=
  rfl

/-- Coordinate block evaluation of `C0DirectSum.krengelOperator x`. -/
@[simp, grind =]
theorem krengelOperator_apply (x : KrengelSpace) (n : ℕ) :
    krengelOperator x n = krengelBlockOp n (x n) :=
  rfl

/-- `krengelOperator` preserves norms (`‖krengelOperator x‖ = ‖x‖`). -/
@[simp]
theorem norm_krengelOperator_apply (x : KrengelSpace) : ‖krengelOperator x‖ = ‖x‖ :=
  krengelOperatorLI.norm_map x

/-- `krengelOperator` has operator norm `1`. -/
@[simp]
theorem norm_krengelOperator : ‖krengelOperator‖ = 1 :=
  krengelOperatorLI.norm_toContinuousLinearMap

/-- `krengelOperator` is an involution: `krengelOperator.comp krengelOperator = id`. -/
theorem krengelOperator_comp_self :
    krengelOperator.comp krengelOperator = ContinuousLinearMap.id ℝ KrengelSpace := by
  ext x n i
  simp [krengelBlockOp_involutive]

/-- The positive element `krengelWitness : KrengelSpace` whose `n`-th block is
`(n + 1)⁻¹ • 2^(-n/2) • (1, ..., 1)` of norm `(n + 1)⁻¹`. -/
def krengelWitness : KrengelSpace :=
  mk (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)) •
      WithLp.toLp 2 (fun _ : Fin (2 ^ n) ↦ (1 : ℝ))) <| by
    have hnorm (n : ℕ) :
        ‖((n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)) •
          WithLp.toLp 2 (fun _ : Fin (2 ^ n) ↦ (1 : ℝ))‖ = (n + 1 : ℝ)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_eq_of_L2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, norm_one,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
      simp
    simp_rw [hnorm]
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp

/-- Coordinate evaluation of `C0DirectSum.krengelWitness`. -/
@[simp, grind =]
theorem krengelWitness_apply (n : ℕ) (i : Fin (2 ^ n)) :
    krengelWitness n i = (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  change (((n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)) •
    WithLp.toLp 2 (fun _ : Fin (2 ^ n) ↦ (1 : ℝ))) i = _
  simp

/-- `krengelWitness` is nonnegative. -/
theorem krengelWitness_nonneg : 0 ≤ krengelWitness := fun n i ↦ by
  change (0 : ℝ) ≤ krengelWitness n i
  rw [krengelWitness_apply]
  positivity

private lemma exists_mem_Icc_krengelBlockOp_ge (n : ℕ) (i : Fin (2 ^ n)) :
    ∃ y : PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ),
      0 ≤ y ∧ y ≤ krengelWitness n ∧ (2 * ((n : ℝ) + 1))⁻¹ ≤ krengelBlockOp n y i := by
  let sgn : Fin (2 ^ n) → ℝ := fun j ↦ if 0 ≤ hadamardMatrix n i j then 1 else -1
  have hsgn_le (j : Fin (2 ^ n)) : sgn j ≤ 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hneg_le_sgn (j : Fin (2 ^ n)) : -1 ≤ sgn j := by
    dsimp only [sgn]; split_ifs <;> norm_num
  let z : PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ) :=
    WithLp.toLp 2 fun j ↦ sgn j * krengelWitness n j
  let y : PiLp 2 (fun _ : Fin (2 ^ n) ↦ ℝ) := (2 : ℝ)⁻¹ • (krengelWitness n + z)
  have hz_le : z ≤ krengelWitness n := fun j ↦ by
    change sgn j * krengelWitness n j ≤ krengelWitness n j
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hsgn_le j) (krengelWitness_nonneg n j)
  have hneg_le_z : -krengelWitness n ≤ z := fun j ↦ by
    change -krengelWitness n j ≤ sgn j * krengelWitness n j
    simpa [neg_one_mul] using mul_le_mul_of_nonneg_right (hneg_le_sgn j) (krengelWitness_nonneg n j)
  have hy_nonneg : 0 ≤ y := by
    have hadd : 0 ≤ krengelWitness n + z := by
      have h := add_le_add_right hneg_le_z (krengelWitness n)
      rwa [add_neg_cancel] at h
    exact smul_nonneg (by positivity) hadd
  have hy_le : y ≤ krengelWitness n := by
    have hadd : krengelWitness n + z ≤ (2 : ℝ) • krengelWitness n := by
      rw [two_smul]
      exact add_le_add_right hz_le (krengelWitness n)
    simpa [y] using smul_le_smul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have hrow_nonneg : 0 ≤ krengelBlockOp n (krengelWitness n) i := by
    rw [krengelBlockOp_apply]
    simp_rw [krengelWitness_apply, ← Finset.sum_mul]
    exact mul_nonneg (sum_hadamardMatrix_nonneg n i) (by positivity)
  have hz_eval : krengelBlockOp n z i = ((n : ℝ) + 1)⁻¹ := by
    rw [krengelBlockOp_apply]
    have hterm (j : Fin (2 ^ n)) :
        hadamardMatrix n i j * z j = (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ)) := by
      change hadamardMatrix n i j * (sgn j * krengelWitness n j) = _
      rw [krengelWitness_apply]
      have habs : hadamardMatrix n i j * sgn j = |hadamardMatrix n i j| := by
        have hif : ∀ a : ℝ, a * (if 0 ≤ a then (1 : ℝ) else -1) = |a| := fun a ↦ by
          split_ifs with h
          · rw [mul_one, abs_of_nonneg h]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
        exact hif (hadamardMatrix n i j)
      rw [← mul_assoc, habs, abs_hadamardMatrix]
      calc (2 : ℝ) ^ (-(n : ℝ) / 2) * ((n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2))
          = (n + 1 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by ring
        _ = (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℝ)) := by
          congr 1
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_left_comm, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      add_neg_cancel, Real.rpow_zero, mul_one]
  have hy_eq : krengelBlockOp n y =
      (2 : ℝ)⁻¹ • (krengelBlockOp n (krengelWitness n) + krengelBlockOp n z) := by
    dsimp [y]
    rw [map_smul, map_add]
  have hy_eval : (2 * ((n : ℝ) + 1))⁻¹ ≤ krengelBlockOp n y i := by
    rw [hy_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hz_eval]
    have : (2 * ((n : ℝ) + 1))⁻¹ = (2 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      rw [mul_inv]
    linarith
  exact ⟨y, hy_nonneg, hy_le, hy_eval⟩

private lemma not_bddAbove_of_forall_norm_ge (w : KrengelSpace) {c : ℝ} (hc : 0 < c)
    (hw : ∀ (n : ℕ) (i : Fin (2 ^ n)), c / ((n : ℝ) + 1) ≤ w n i) : False := by
  have hnorm (n : ℕ) : c * (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) ≤ ‖w n‖ := by
    have hsq : ∑ i : Fin (2 ^ n), (c / ((n : ℝ) + 1)) ^ 2 ≤ ‖w n‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (by positivity) (hw n i) 2
    have hsum : (2 : ℝ) ^ n * (c / ((n : ℝ) + 1)) ^ 2 ≤ ‖w n‖ ^ 2 := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsq
    have hpow : (c * (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1)) ^ 2 =
        (2 : ℝ) ^ n * (c / ((n : ℝ) + 1)) ^ 2 := by
      have hr : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_two,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      calc (c * (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1)) ^ 2
          = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 * (c / ((n : ℝ) + 1)) ^ 2 := by ring
        _ = (2 : ℝ) ^ n * (c / ((n : ℝ) + 1)) ^ 2 := by rw [hr]
    rw [← hpow] at hsum
    exact le_of_sq_le_sq hsum (norm_nonneg (w n))
  have hw_lt : ∀ᶠ n : ℕ in atTop, ‖w n‖ < 1 := by
    have h1 := (NormedAddGroup.tendsto_nhds_zero.1 w.tendsto_norm_cofinite) 1 zero_lt_one
    rw [Nat.cofinite_eq_atTop] at h1
    simpa using h1
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1 : ℝ) < 2)
  have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun n : ℕ ↦ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (n + 1)))
        atTop (𝓝 0) := by
      simpa using hshift.const_mul 2
    refine hmul0.congr fun n ↦ ?_
    push_cast
    ring
  have hdiv_lt : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n < c ^ 2 :=
    h2.eventually (gt_mem_nhds (sq_pos_of_pos hc))
  obtain ⟨n, hwn, hdn⟩ := (hw_lt.and hdiv_lt).exists
  have hsq1 : ((n : ℝ) + 1) ^ 2 ≤ (c * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
    have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : ((n : ℝ) + 1) ^ 2 < c ^ 2 * 2 ^ n := (div_lt_iff₀ hpow_pos).1 hdn
    have hr : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_two,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [mul_pow, hr]
    exact hlt.le
  have hle : 1 ≤ c * (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) :=
    (one_le_div (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 (le_of_sq_le_sq hsq1 (by positivity))
  linarith [hle.trans (hnorm n)]

/-- `krengelOperator '' Set.Icc 0 krengelWitness` is not bounded above in `KrengelSpace`. -/
theorem not_bddAbove_krengelOperator_image_Icc :
    ¬ BddAbove (krengelOperator '' Set.Icc 0 krengelWitness) := by
  rintro ⟨w, hw⟩
  refine not_bddAbove_of_forall_norm_ge w (c := 2⁻¹) (by norm_num) fun n i ↦ ?_
  obtain ⟨y, hy0, hy_le, hy_eval⟩ := exists_mem_Icc_krengelBlockOp_ge n i
  let x : KrengelSpace := single (𝕜 := ℝ) n y
  have hx0 : 0 ≤ x :=
    (single_nonneg_iff (𝕜 := ℝ) (X := fun m : ℕ ↦ PiLp 2 (fun _ : Fin (2 ^ m) ↦ ℝ)) n y).2 hy0
  have hx_mem : x ∈ Set.Icc 0 krengelWitness := by
    refine ⟨hx0, fun m j ↦ ?_⟩
    by_cases hm : m = n
    · subst hm
      simpa [x] using hy_le j
    · simp only [x, single_eq_of_ne hm]
      exact krengelWitness_nonneg m j
  have hxw := hw ⟨x, hx_mem, rfl⟩
  have hle : krengelOperator x n i ≤ w n i := (hxw n) i
  have hsame : krengelOperator x n i = krengelBlockOp n y i := by
    simp [x]
  rw [hsame] at hle
  have hdiv : (2 : ℝ)⁻¹ / ((n : ℝ) + 1) = (2 * ((n : ℝ) + 1))⁻¹ := by
    rw [mul_inv, div_eq_mul_inv]
  rw [hdiv]
  exact hy_eval.trans hle

/-- The linear isometry `krengelOperator` is not order-bounded
(`¬ PaperLib.LinearMap.IsOrderBounded krengelOperator.toLinearMap`). -/
theorem not_isOrderBounded_krengelOperator :
    ¬ PaperLib.LinearMap.IsOrderBounded krengelOperator.toLinearMap :=
  fun h ↦ not_bddAbove_krengelOperator_image_Icc
    (h.bddAbove_image_Icc (a := 0) (b := krengelWitness) krengelWitness_nonneg)

end C0DirectSum

end
