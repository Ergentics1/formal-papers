module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Archimedean Normed Lattices, `C_b` Scalar Monotonicity, and Banach Lattice Theory of `ℓ^p`

This module establishes the Archimedean property for real normed Riesz spaces, supplies ordered
module scalar-monotonicity instances on bounded continuous functions `α →ᵇ β`, and develops the
coordinatewise Banach-lattice, abstract `M`/`L`-norm, Dedekind-completeness, and
monotone-completeness theory of sequence spaces `lp E p`:

1. **Real normed lattices are Archimedean**:
   - `HasSolidNorm.instIsArchimedeanLatticeGroup`: every real normed lattice-ordered group with a
     solid norm satisfies `IsArchimedeanLatticeGroup`.
2. **Ordered module instances on `BoundedContinuousFunction` (`α →ᵇ β`)**:
   - `BoundedContinuousFunction.instPosSMulMono`, `BoundedContinuousFunction.instSMulPosMono`:
     pointwise real scalar monotonicity on `α →ᵇ β`.
3. **Coordinatewise order, lattice, solid-norm, and `AM`/`AL` instances on `lp E p`**:
   - `Memℓp.abs`, `Memℓp.abs_iff`, `Memℓp.posPart`, `Memℓp.negPart`, `Memℓp.sup`, `Memℓp.inf`:
     closure of `Memℓp` under coordinatewise lattice operations.
   - `lp.instPartialOrder`, `lp.le_def`, `lp.nonneg_def`, `lp.nonneg_iff`, `lp.single_nonneg_iff`,
     `lp.instIsOrderedAddMonoid`, `lp.instPosSMulMono`, `lp.instSMulPosMono`: coordinatewise
     ordered real vector space structure on `lp E p`.
   - `lp.instSup`, `lp.instInf`, `lp.instLattice`, `lp.coeFn_sup`, `lp.sup_apply`, `lp.coeFn_inf`,
     `lp.inf_apply`, `lp.coeFn_abs`, `lp.abs_apply`, `lp.coeFn_posPart`, `lp.posPart_apply`,
     `lp.coeFn_negPart`, `lp.negPart_apply`, `lp.single_sup`, `lp.single_inf`, `lp.single_abs`,
     `lp.single_posPart`, `lp.single_negPart`: coordinatewise lattice calculus on `lp E p`.
   - `lp.instHasSolidNorm`, `lp.instHasAMNormInfty`, `lp.instHasALNormOne`: solid norm on `lp E p`
     (`1 ≤ p`), abstract `M`-norm on `lp E ∞`, and abstract `L`-norm on `lp E 1`.
4. **Dedekind completeness and monotone completeness of `lp (fun _ : ι ↦ ℝ) ∞`**:
   - `lp.memℓp_infty_csSup`, `lp.memℓp_infty_csInf`, `lp.lpInftySupSet`, `lp.lpInftySupSet_def`,
     `lp.lpInftyInfSet`, `lp.lpInftyInfSet_def`, `lp.instConditionallyCompleteLatticeInfty`,
     `lp.csSup_apply`, `lp.csInf_apply`: coordinatewise `ConditionallyCompleteLattice` structure on
     `lp (fun _ : ι ↦ ℝ) ∞`.
   - `lp.bddAbove_of_isBounded`, `lp.bddBelow_of_isBounded`, `lp.instIsMonotonicallyCompleteInfty`:
     norm-bounded subsets of `lp (fun _ : ι ↦ ℝ) ∞` are order-bounded, so `lp (fun _ : ι ↦ ℝ) ∞` is
     monotonically complete.
   - `lp.hasAMNorm_nat_infty`, `lp.not_hasALNorm_nat_infty`, `lp.hasALNorm_nat_one`,
     `lp.not_hasAMNorm_nat_one`, `lp.isMonotonicallyComplete_nat_infty`,
     `lp.not_hasOrderContinuousNorm_nat_infty`, `lp.not_isKBSpace_nat_infty`,
     `lp.isArchimedeanLatticeGroup_nat_infty`: concrete non-vacuity and separation benchmarks on
     infinite-dimensional sequence spaces over `ℕ`.

## Main declarations

- `HasSolidNorm.instIsArchimedeanLatticeGroup`
- `BoundedContinuousFunction.instPosSMulMono`, `BoundedContinuousFunction.instSMulPosMono`
- `Memℓp.abs`, `Memℓp.abs_iff`, `Memℓp.posPart`, `Memℓp.negPart`, `Memℓp.sup`, `Memℓp.inf`
- `lp.instPartialOrder`, `lp.le_def`, `lp.nonneg_def`, `lp.nonneg_iff`, `lp.single_nonneg_iff`,
  `lp.instIsOrderedAddMonoid`, `lp.instPosSMulMono`, `lp.instSMulPosMono`
- `lp.instSup`, `lp.instInf`, `lp.instLattice`, `lp.coeFn_sup`, `lp.sup_apply`, `lp.coeFn_inf`,
  `lp.inf_apply`, `lp.coeFn_abs`, `lp.abs_apply`, `lp.coeFn_posPart`, `lp.posPart_apply`,
  `lp.coeFn_negPart`, `lp.negPart_apply`, `lp.single_sup`, `lp.single_inf`, `lp.single_abs`,
  `lp.single_posPart`, `lp.single_negPart`
- `lp.instHasSolidNorm`, `lp.instHasAMNormInfty`, `lp.instHasALNormOne`
- `lp.memℓp_infty_csSup`, `lp.memℓp_infty_csInf`, `lp.lpInftySupSet`, `lp.lpInftySupSet_def`,
  `lp.lpInftyInfSet`, `lp.lpInftyInfSet_def`, `lp.instConditionallyCompleteLatticeInfty`,
  `lp.csSup_apply`, `lp.csInf_apply`, `lp.bddAbove_of_isBounded`, `lp.bddBelow_of_isBounded`,
  `lp.instIsMonotonicallyCompleteInfty`
- `lp.hasAMNorm_nat_infty`, `lp.not_hasALNorm_nat_infty`, `lp.hasALNorm_nat_one`,
  `lp.not_hasAMNorm_nat_one`, `lp.isMonotonicallyComplete_nat_infty`,
  `lp.not_hasOrderContinuousNorm_nat_infty`, `lp.not_isKBSpace_nat_infty`,
  `lp.isArchimedeanLatticeGroup_nat_infty`
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped ENNReal BoundedContinuousFunction

/-! ### 1. Real Normed Lattices Are Archimedean -/

namespace HasSolidNorm

/-- Every real normed lattice-ordered group with a solid norm is an Archimedean `ℓ`-group: if
`0 ≤ x`, `0 ≤ y`, and `n • x ≤ y` for every `n : ℕ`, then `(n : ℝ) * ‖x‖ ≤ ‖y‖` for all `n : ℕ`,
forcing `x = 0`. -/
instance (priority := 100) instIsArchimedeanLatticeGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    IsArchimedeanLatticeGroup E where
  eq_zero_of_forall_nsmul_le x y hx _ h := by
    by_contra hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ / ‖x‖)
    have hle : ‖n • x‖ ≤ ‖y‖ := norm_le_norm_of_nonneg_of_le (nsmul_nonneg hx n) (h n)
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hle
    have hgt : ‖y‖ < (n : ℝ) * ‖x‖ := (div_lt_iff₀ hpos).mp hn
    linarith

end HasSolidNorm

/-! ### 2. Ordered Module Instances on `BoundedContinuousFunction` -/

namespace BoundedContinuousFunction

/-- Pointwise nonnegative scalar monotonicity (`PosSMulMono`) on `α →ᵇ β`. -/
instance instPosSMulMono {α R β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace R] [Zero R] [Preorder R]
    [NormedAddCommGroup β] [Lattice β]
    [SMul R β] [IsBoundedSMul R β] [PosSMulMono R β] :
    PosSMulMono R (α →ᵇ β) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hc

/-- Pointwise scalar monotonicity on nonnegative functions (`SMulPosMono`) on `α →ᵇ β`. -/
instance instSMulPosMono {α R β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace R] [Zero R] [Preorder R]
    [NormedAddCommGroup β] [Lattice β]
    [SMul R β] [IsBoundedSMul R β] [SMulPosMono R β] :
    SMulPosMono R (α →ᵇ β) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd x := smul_le_smul_of_nonneg_right hcd (hf x)

end BoundedContinuousFunction

/-! ### 3. `Memℓp` Closure Under Lattice Operations -/

namespace Memℓp

section LatticeClosure

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, Lattice (E i)] [∀ i, IsOrderedAddMonoid (E i)] [∀ i, HasSolidNorm (E i)]
  {p : ℝ≥0∞}

/-- If `f` lies in `ℓ^p`, then its coordinatewise modulus `|f|` lies in `ℓ^p`. -/
theorem abs {f : ∀ i, E i} (hf : Memℓp f p) : Memℓp |f| p :=
  hf.mono' fun i ↦ (norm_abs_eq_norm (f i)).le

/-- `|f|` lies in `ℓ^p` if and only if `f` lies in `ℓ^p`. -/
@[simp, grind =]
theorem abs_iff {f : ∀ i, E i} : Memℓp |f| p ↔ Memℓp f p :=
  ⟨fun h ↦ h.mono' fun i ↦ (norm_abs_eq_norm (f i)).symm.le, Memℓp.abs⟩

/-- If `f` and `g` lie in `ℓ^p`, then their coordinatewise supremum `f ⊔ g` lies in `ℓ^p`. -/
theorem sup {f g : ∀ i, E i} (hf : Memℓp f p) (hg : Memℓp g p) : Memℓp (f ⊔ g) p :=
  (hf.norm.add hg.norm).mono fun i ↦ norm_sup_le_add (f i) (g i)

/-- If `f` and `g` lie in `ℓ^p`, then their coordinatewise infimum `f ⊓ g` lies in `ℓ^p`. -/
theorem inf {f g : ∀ i, E i} (hf : Memℓp f p) (hg : Memℓp g p) : Memℓp (f ⊓ g) p :=
  (hf.norm.add hg.norm).mono fun i ↦ norm_inf_le_add (f i) (g i)

/-- If `f` lies in `ℓ^p`, then its coordinatewise positive part `f⁺` lies in `ℓ^p`. -/
theorem posPart {f : ∀ i, E i} (hf : Memℓp f p) : Memℓp f⁺ p :=
  hf.sup zero_memℓp

/-- If `f` lies in `ℓ^p`, then its coordinatewise negative part `f⁻` lies in `ℓ^p`. -/
theorem negPart {f : ∀ i, E i} (hf : Memℓp f p) : Memℓp f⁻ p :=
  hf.neg.sup zero_memℓp

end LatticeClosure

end Memℓp

/-! ### 4. Coordinatewise Order, Lattice, Solid-Norm, and `AM`/`AL` Instances on `lp E p` -/

namespace lp

section PartialOrder

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, PartialOrder (E i)] {p : ℝ≥0∞}

/-- Coordinatewise partial order on `lp E p` when each fiber `E i` is partially ordered. -/
instance instPartialOrder : PartialOrder (lp E p) :=
  PartialOrder.lift (fun f : lp E p ↦ (f : ∀ i, E i)) Subtype.coe_injective

/-- Order comparison in `lp E p` holds if and only if it holds coordinatewise. -/
@[simp, grind =]
theorem le_def {f g : lp E p} : f ≤ g ↔ ∀ i, f i ≤ g i := Iff.rfl

/-- An element of `lp E p` is nonnegative if and only if each coordinate is nonnegative. -/
@[grind =]
theorem nonneg_def {f : lp E p} : 0 ≤ f ↔ ∀ i, 0 ≤ f i := Iff.rfl

/-- Coordinatewise nonnegativity equivalence in `lp E p`. -/
@[grind =]
theorem nonneg_iff {f : lp E p} : 0 ≤ f ↔ ∀ i, 0 ≤ f i := Iff.rfl

/-- A single-coordinate vector `lp.single p i a` is nonnegative if and only if `0 ≤ a`. -/
@[grind =]
theorem single_nonneg_iff [DecidableEq α] {i : α} {a : E i} :
    0 ≤ lp.single p i a ↔ 0 ≤ a := by
  rw [nonneg_iff]
  refine ⟨fun h ↦ by simpa only [lp.single_apply_self] using h i, fun ha j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa only [lp.single_apply_self] using ha
  · rw [lp.single_apply_ne p i a hji]

end PartialOrder

section OrderedModule

/-- Coordinatewise translation-invariant ordered additive monoid structure on `lp E p`. -/
instance instIsOrderedAddMonoid {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, PartialOrder (E i)] [∀ i, IsOrderedAddMonoid (E i)]
    {p : ℝ≥0∞} : IsOrderedAddMonoid (lp E p) :=
  Function.Injective.isOrderedAddMonoid (fun f : lp E p ↦ (f : ∀ i, E i)) (fun _ _ ↦ rfl) .rfl

/-- Coordinatewise nonnegative real scalar monotonicity (`PosSMulMono`) on `lp E p`. -/
instance instPosSMulMono {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, PartialOrder (E i)] [∀ i, PosSMulMono ℝ (E i)] {p : ℝ≥0∞} :
    PosSMulMono ℝ (lp E p) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg i := smul_le_smul_of_nonneg_left (hfg i) hc

/-- Coordinatewise real scalar monotonicity on nonnegative vectors (`SMulPosMono`) on `lp E p`. -/
instance instSMulPosMono {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, PartialOrder (E i)] [∀ i, SMulPosMono ℝ (E i)] {p : ℝ≥0∞} :
    SMulPosMono ℝ (lp E p) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd i := smul_le_smul_of_nonneg_right hcd (hf i)

end OrderedModule

section LatticeAndSolidNorm

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, Lattice (E i)] [∀ i, IsOrderedAddMonoid (E i)] [∀ i, HasSolidNorm (E i)] {p : ℝ≥0∞}

/-- Coordinatewise binary supremum on `lp E p`. -/
instance instSup : Max (lp E p) where
  max f g := ⟨Max.max (α := ∀ i, E i) f g, (lp.memℓp f).sup (lp.memℓp g)⟩

/-- Coordinatewise binary infimum on `lp E p`. -/
instance instInf : Min (lp E p) where
  min f g := ⟨Min.min (α := ∀ i, E i) f g, (lp.memℓp f).inf (lp.memℓp g)⟩

@[simp, norm_cast, grind =]
theorem coeFn_sup (f g : lp E p) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

/-- Coordinate evaluation of a join in `lp E p`. -/
@[simp, grind =]
theorem sup_apply (f g : lp E p) (i : α) : (f ⊔ g) i = f i ⊔ g i := rfl

@[simp, norm_cast, grind =]
theorem coeFn_inf (f g : lp E p) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

/-- Coordinate evaluation of a meet in `lp E p`. -/
@[simp, grind =]
theorem inf_apply (f g : lp E p) (i : α) : (f ⊓ g) i = f i ⊓ g i := rfl

/-- Coordinatewise lattice structure on `lp E p` when each fiber `E i` is a normed lattice-ordered
group with a solid norm. Its underlying `PartialOrder` is definitionally `lp.instPartialOrder`. -/
instance instLattice : Lattice (lp E p) :=
  Subtype.coe_injective.lattice (fun f : lp E p ↦ (f : ∀ i, E i)) .rfl .rfl coeFn_sup coeFn_inf

@[simp, norm_cast, grind =]
theorem coeFn_abs (f : lp E p) : ⇑|f| = |⇑f| := rfl

/-- Coordinate evaluation of the modulus `|f|` in `lp E p`. -/
@[simp, grind =]
theorem abs_apply (f : lp E p) (i : α) : |f| i = |f i| := rfl

@[simp, norm_cast, grind =]
theorem coeFn_posPart (f : lp E p) : ⇑f⁺ = (⇑f)⁺ := rfl

/-- Coordinate evaluation of the positive part `f⁺` in `lp E p`. -/
@[simp, grind =]
theorem posPart_apply (f : lp E p) (i : α) : f⁺ i = (f i)⁺ := rfl

@[simp, norm_cast, grind =]
theorem coeFn_negPart (f : lp E p) : ⇑f⁻ = (⇑f)⁻ := rfl

/-- Coordinate evaluation of the negative part `f⁻` in `lp E p`. -/
@[simp, grind =]
theorem negPart_apply (f : lp E p) (i : α) : f⁻ i = (f i)⁻ := rfl

/-- `lp.single p i` commutes with binary suprema at the same coordinate `i`. -/
@[simp, grind =]
theorem single_sup [DecidableEq α] (i : α) (a b : E i) :
    lp.single p i (a ⊔ b) = lp.single p i a ⊔ lp.single p i b := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

/-- `lp.single p i` commutes with binary infima at the same coordinate `i`. -/
@[simp, grind =]
theorem single_inf [DecidableEq α] (i : α) (a b : E i) :
    lp.single p i (a ⊓ b) = lp.single p i a ⊓ lp.single p i b := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

/-- `lp.single p i` commutes with lattice modulus `|·|`. -/
@[simp, grind =]
theorem single_abs [DecidableEq α] (i : α) (a : E i) :
    |lp.single p i a| = lp.single p i |a| := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

/-- `lp.single p i` commutes with positive part `(·)⁺`. -/
@[simp, grind =]
theorem single_posPart [DecidableEq α] (i : α) (a : E i) :
    (lp.single p i a)⁺ = lp.single p i a⁺ := by
  rw [posPart_def, ← lp.single_zero p i, ← single_sup, ← posPart_def]

/-- `lp.single p i` commutes with negative part `(·)⁻`. -/
@[simp, grind =]
theorem single_negPart [DecidableEq α] (i : α) (a : E i) :
    (lp.single p i a)⁻ = lp.single p i a⁻ := by
  rw [negPart_def, ← lp.single_neg, ← lp.single_zero p i, ← single_sup, ← negPart_def]

/-- For `1 ≤ p`, `lp E p` carries a solid norm whenever every fiber `E i` is a normed
lattice-ordered group with a solid norm. -/
instance instHasSolidNorm [Fact (1 ≤ p)] : HasSolidNorm (lp E p) where
  solid _ _ h := lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ HasSolidNorm.solid (h i)

/-- `lp E ∞` carries an abstract `M`-norm whenever every fiber `E i` is a normed lattice-ordered
group with a solid norm and an abstract `M`-norm. -/
instance instHasAMNormInfty [∀ i, HasAMNorm (E i)] : HasAMNorm (lp E ∞) where
  norm_sup_eq_max x y hx hy := le_antisymm
    (lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg x)) fun i ↦ by
      rw [sup_apply, HasAMNorm.norm_sup_eq_max (hx i) (hy i)]
      exact max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero y i))
    (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))

end LatticeAndSolidNorm

section ALNormOne

/-- `lp E 1` carries an abstract `L`-norm whenever every fiber `E i` is a normed partially ordered
group with an abstract `L`-norm. -/
instance instHasALNormOne {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, PartialOrder (E i)] [∀ i, HasALNorm (E i)] :
    HasALNorm (lp E 1) where
  norm_add_eq_add x y hx hy := by
    have hpos : 0 < (1 : ℝ≥0∞).toReal := by simp
    have hx_sum : HasSum (fun i ↦ ‖x i‖) ‖x‖ := by simpa using lp.hasSum_norm hpos x
    have hy_sum : HasSum (fun i ↦ ‖y i‖) ‖y‖ := by simpa using lp.hasSum_norm hpos y
    have hxy_sum : HasSum (fun i ↦ ‖(x + y) i‖) ‖x + y‖ := by
      simpa using lp.hasSum_norm hpos (x + y)
    refine hxy_sum.unique ?_
    simpa only [coeFn_add, Pi.add_apply,
      fun i ↦ (HasALNorm.norm_add_eq_add (hx i) (hy i)).symm] using hx_sum.add hy_sum

end ALNormOne

/-! ### 5. Dedekind Completeness and Monotone Completeness of `lp (fun _ : ι ↦ ℝ) ∞` -/

section DedekindAndMonotoneCompleteInfty

/-- For a nonempty bounded-above subset `s ⊆ lp (fun _ : ι ↦ ℝ) ∞`, the coordinatewise real
supremum `i ↦ sSup ((· i) '' s)` belongs to `ℓ^∞(ι, ℝ)`. -/
theorem memℓp_infty_csSup {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hs : s.Nonempty) (hbdd : BddAbove s) :
    Memℓp (fun i : ι ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s)) ∞ := by
  obtain ⟨f₀, hf₀⟩ := hs
  obtain ⟨b, hb⟩ := hbdd
  refine memℓp_infty ⟨‖f₀‖ + ‖b‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hne_i : ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s).Nonempty := ⟨f₀ i, f₀, hf₀, rfl⟩
  have hbdd_i : BddAbove ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) :=
    ⟨b i, by rintro _ ⟨f, hf, rfl⟩; exact hb hf i⟩
  have hlo : -(‖f₀‖ + ‖b‖) ≤ sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := by
    have hf₀_le : f₀ i ≤ sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) :=
      le_csSup hbdd_i ⟨f₀, hf₀, rfl⟩
    have hf₀_norm : -‖f₀‖ ≤ f₀ i :=
      (neg_le_neg (lp.norm_apply_le_norm ENNReal.top_ne_zero f₀ i)).trans
        (by rw [Real.norm_eq_abs]; exact neg_abs_le (f₀ i))
    linarith [norm_nonneg b]
  have hhi : sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) ≤ ‖f₀‖ + ‖b‖ := by
    have hle_b : sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) ≤ b i :=
      csSup_le hne_i (by rintro _ ⟨f, hf, rfl⟩; exact hb hf i)
    have hb_norm : b i ≤ ‖b‖ :=
      (Real.le_norm_self (b i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero b i)
    linarith [norm_nonneg f₀]
  exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hlo, hhi⟩)

/-- For a nonempty bounded-below subset `s ⊆ lp (fun _ : ι ↦ ℝ) ∞`, the coordinatewise real
infimum `i ↦ sInf ((· i) '' s)` belongs to `ℓ^∞(ι, ℝ)`. -/
theorem memℓp_infty_csInf {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hs : s.Nonempty) (hbdd : BddBelow s) :
    Memℓp (fun i : ι ↦ sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s)) ∞ := by
  obtain ⟨f₀, hf₀⟩ := hs
  obtain ⟨a, ha⟩ := hbdd
  refine memℓp_infty ⟨‖f₀‖ + ‖a‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hne_i : ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s).Nonempty := ⟨f₀ i, f₀, hf₀, rfl⟩
  have hbdd_i : BddBelow ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) :=
    ⟨a i, by rintro _ ⟨f, hf, rfl⟩; exact ha hf i⟩
  have hlo : -(‖f₀‖ + ‖a‖) ≤ sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := by
    have ha_le : a i ≤ sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) :=
      le_csInf hne_i (by rintro _ ⟨f, hf, rfl⟩; exact ha hf i)
    have ha_norm : -‖a‖ ≤ a i :=
      (neg_le_neg (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)).trans
        (by rw [Real.norm_eq_abs]; exact neg_abs_le (a i))
    linarith [norm_nonneg f₀]
  have hhi : sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) ≤ ‖f₀‖ + ‖a‖ := by
    have hle_f₀ : sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) ≤ f₀ i :=
      csInf_le hbdd_i ⟨f₀, hf₀, rfl⟩
    have hf₀_norm : f₀ i ≤ ‖f₀‖ :=
      (Real.le_norm_self (f₀ i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f₀ i)
    linarith [norm_nonneg a]
  exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hlo, hhi⟩)

/-- Coordinatewise conditional supremum operator on `lp (fun _ : ι ↦ ℝ) ∞`, returning the
coordinatewise `sSup` when `s` is nonempty and bounded above and `0` otherwise. -/
@[instance_reducible]
noncomputable def lpInftySupSet {ι : Type*} (s : Set (lp (fun _ : ι ↦ ℝ) ∞)) :
    lp (fun _ : ι ↦ ℝ) ∞ :=
  @dite _ (s.Nonempty ∧ BddAbove s) (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s), memℓp_infty_csSup h.1 h.2⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `lp.lpInftySupSet`. -/
theorem lpInftySupSet_def {ι : Type*} (s : Set (lp (fun _ : ι ↦ ℝ) ∞)) :
    lpInftySupSet s =
      @dite (lp (fun _ : ι ↦ ℝ) ∞) (s.Nonempty ∧ BddAbove s) (Classical.propDecidable _)
        (fun h ↦
          ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s), memℓp_infty_csSup h.1 h.2⟩)
        (fun _ ↦ 0) := rfl

/-- Coordinatewise conditional infimum operator on `lp (fun _ : ι ↦ ℝ) ∞`, returning the
coordinatewise `sInf` when `s` is nonempty and bounded below and `0` otherwise. -/
@[instance_reducible]
noncomputable def lpInftyInfSet {ι : Type*} (s : Set (lp (fun _ : ι ↦ ℝ) ∞)) :
    lp (fun _ : ι ↦ ℝ) ∞ :=
  @dite _ (s.Nonempty ∧ BddBelow s) (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s), memℓp_infty_csInf h.1 h.2⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `lp.lpInftyInfSet`. -/
theorem lpInftyInfSet_def {ι : Type*} (s : Set (lp (fun _ : ι ↦ ℝ) ∞)) :
    lpInftyInfSet s =
      @dite (lp (fun _ : ι ↦ ℝ) ∞) (s.Nonempty ∧ BddBelow s) (Classical.propDecidable _)
        (fun h ↦
          ⟨fun i ↦ sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s), memℓp_infty_csInf h.1 h.2⟩)
        (fun _ ↦ 0) := rfl

/-- Dedekind completeness (`ConditionallyCompleteLattice`) of `lp (fun _ : ι ↦ ℝ) ∞` under the
coordinatewise order, extending `lp.instLattice` with coordinatewise `sSup` and `sInf`. -/
noncomputable instance instConditionallyCompleteLatticeInfty {ι : Type*} :
    ConditionallyCompleteLattice (lp (fun _ : ι ↦ ℝ) ∞) where
  __ := lp.instLattice
  sSup := lpInftySupSet
  sInf := lpInftyInfSet
  isLUB_csSup s hs hbdd := by
    obtain ⟨b, hb⟩ := hbdd
    have hbdd_i : ∀ i : ι, BddAbove ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := fun i ↦
      ⟨b i, by rintro _ ⟨f, hf, rfl⟩; exact hb hf i⟩
    refine ⟨fun f hf i ↦ ?_, fun g hg i ↦ ?_⟩
    · change f i ≤ lpInftySupSet s i
      rw [lpInftySupSet, dite_eq_left ⟨hs, b, hb⟩]
      exact le_csSup (hbdd_i i) ⟨f, hf, rfl⟩
    · change lpInftySupSet s i ≤ g i
      rw [lpInftySupSet, dite_eq_left ⟨hs, b, hb⟩]
      exact csSup_le (hs.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hg hf i)
  isGLB_csInf s hs hbdd := by
    obtain ⟨a, ha⟩ := hbdd
    have hbdd_i : ∀ i : ι, BddBelow ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := fun i ↦
      ⟨a i, by rintro _ ⟨f, hf, rfl⟩; exact ha hf i⟩
    refine ⟨fun f hf i ↦ ?_, fun g hg i ↦ ?_⟩
    · change lpInftyInfSet s i ≤ f i
      rw [lpInftyInfSet, dite_eq_left ⟨hs, a, ha⟩]
      exact csInf_le (hbdd_i i) ⟨f, hf, rfl⟩
    · change g i ≤ lpInftyInfSet s i
      rw [lpInftyInfSet, dite_eq_left ⟨hs, a, ha⟩]
      exact le_csInf (hs.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hg hf i)

/-- For a nonempty bounded-above subset `s ⊆ lp (fun _ : ι ↦ ℝ) ∞`, `(sSup s) i` is the real
supremum of the `i`-th coordinates of elements of `s`. -/
@[simp, grind =]
theorem csSup_apply {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hs : s.Nonempty) (hbdd : BddAbove s) (i : ι) :
    (sSup s) i = sSup ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := by
  change lpInftySupSet s i = _
  rw [lpInftySupSet, dite_eq_left ⟨hs, hbdd⟩]

/-- For a nonempty bounded-below subset `s ⊆ lp (fun _ : ι ↦ ℝ) ∞`, `(sInf s) i` is the real
infimum of the `i`-th coordinates of elements of `s`. -/
@[simp, grind =]
theorem csInf_apply {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hs : s.Nonempty) (hbdd : BddBelow s) (i : ι) :
    (sInf s) i = sInf ((fun f : lp (fun _ : ι ↦ ℝ) ∞ ↦ f i) '' s) := by
  change lpInftyInfSet s i = _
  rw [lpInftyInfSet, dite_eq_left ⟨hs, hbdd⟩]

/-- Every norm-bounded subset of `lp (fun _ : ι ↦ ℝ) ∞` is bounded above in the coordinatewise
order (by a nonnegative constant family). -/
theorem bddAbove_of_isBounded {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hbdd : Bornology.IsBounded s) : BddAbove s := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨⟨fun _ ↦ max C 0, memℓp_infty ⟨max C 0, ?_⟩⟩, fun f hf i ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact (Real.norm_eq_abs _).trans_le (abs_of_nonneg (le_max_right C 0)).le
  · exact ((Real.le_norm_self (f i)).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero f i).trans (hC f hf))).trans (le_max_left C 0)

/-- Every norm-bounded subset of `lp (fun _ : ι ↦ ℝ) ∞` is bounded below in the coordinatewise
order (by a nonpositive constant family). -/
theorem bddBelow_of_isBounded {ι : Type*} {s : Set (lp (fun _ : ι ↦ ℝ) ∞)}
    (hbdd : Bornology.IsBounded s) : BddBelow s := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨⟨fun _ ↦ -max C 0, memℓp_infty ⟨max C 0, ?_⟩⟩, fun f hf i ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact (Real.norm_eq_abs _).trans_le
      ((abs_neg (max C 0)).trans (abs_of_nonneg (le_max_right C 0))).le
  · have hle : |f i| ≤ max C 0 := by
      rw [← Real.norm_eq_abs]
      exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero f i).trans (hC f hf)).trans
        (le_max_left C 0)
    exact (neg_le_neg hle).trans (neg_abs_le (f i))

/-- `lp (fun _ : ι ↦ ℝ) ∞` is monotonically complete (`IsMonotonicallyComplete`): every nonempty
norm-bounded subset `S` admits `sSup S` as its least upper bound. -/
instance instIsMonotonicallyCompleteInfty {ι : Type*} :
    IsMonotonicallyComplete (lp (fun _ : ι ↦ ℝ) ∞) where
  exists_isLUB S hne _ _ hbdd :=
    ⟨sSup S, ConditionallyCompleteLattice.isLUB_csSup S hne (bddAbove_of_isBounded hbdd)⟩

end DedekindAndMonotoneCompleteInfty

/-! ### 6. Concrete Non-Vacuity and Separation Benchmarks on `ℕ` -/

section ConcreteBenchmarks

/-- Concrete `AM`-norm witness on `ℓ^∞(ℕ, ℝ)`. -/
theorem hasAMNorm_nat_infty : HasAMNorm (lp (fun _ : ℕ ↦ ℝ) ∞) := inferInstance

/-- `ℓ^∞(ℕ, ℝ)` does not carry an `AL`-norm (`‖e_0 + e_1‖_∞ = 1 ≠ 1 + 1`). -/
theorem not_hasALNorm_nat_infty : ¬ HasALNorm (lp (fun _ : ℕ ↦ ℝ) ∞) := fun h ↦ by
  let e0 : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ 0 1
  let e1 : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ 1 1
  have he0 : 0 ≤ e0 := (single_nonneg_iff (E := fun _ : ℕ ↦ ℝ)).mpr zero_le_one
  have he1 : 0 ≤ e1 := (single_nonneg_iff (E := fun _ : ℕ ↦ ℝ)).mpr zero_le_one
  have hadd := @norm_add_eq_add_of_nonneg _ _ _ h e0 e1 he0 he1
  have hn0 : ‖e0‖ = 1 := by simp [e0]
  have hn1 : ‖e1‖ = 1 := by simp [e1]
  have hn01 : ‖e0 + e1‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [e0, e1]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [e0, e1]
      · simp [e0, e1, hk0, hk1]
  linarith

/-- Concrete `AL`-norm witness on `ℓ¹(ℕ, ℝ)`. -/
theorem hasALNorm_nat_one : HasALNorm (lp (fun _ : ℕ ↦ ℝ) 1) := inferInstance

/-- `ℓ¹(ℕ, ℝ)` does not carry an `AM`-norm (`‖e_0 ⊔ e_1‖_1 = 2 ≠ max 1 1`). -/
theorem not_hasAMNorm_nat_one : ¬ HasAMNorm (lp (fun _ : ℕ ↦ ℝ) 1) := fun h ↦ by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  let e1 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 1
  have he0 : 0 ≤ e0 := (single_nonneg_iff (E := fun _ : ℕ ↦ ℝ)).mpr zero_le_one
  have he1 : 0 ≤ e1 := (single_nonneg_iff (E := fun _ : ℕ ↦ ℝ)).mpr zero_le_one
  have hsup := @norm_sup_eq_max_of_nonneg _ _ _ h e0 e1 he0 he1
  have heq : e0 ⊔ e1 = e0 + e1 := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [e0, e1]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [e0, e1]
      · simp [e0, e1, hk0, hk1]
  have hn0 : ‖e0‖ = 1 := by simp [e0]
  have hn1 : ‖e1‖ = 1 := by simp [e1]
  have hadd : ‖e0 + e1‖ = ‖e0‖ + ‖e1‖ := norm_add_eq_add_of_nonneg he0 he1
  rw [heq, hadd, hn0, hn1, max_self] at hsup
  norm_num at hsup

/-- Concrete monotone-completeness witness on `ℓ^∞(ℕ, ℝ)`. -/
theorem isMonotonicallyComplete_nat_infty :
    IsMonotonicallyComplete (lp (fun _ : ℕ ↦ ℝ) ∞) := inferInstance

/-- `ℓ^∞(ℕ, ℝ)` does not have order-continuous norm: the finite-prefix indicators
`f_n = ∑ k ∈ Finset.range n, e_k` increase beneath `1`, yet `‖f_{n+1} - f_n‖_∞ = 1`. -/
theorem not_hasOrderContinuousNorm_nat_infty :
    ¬ HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) ∞) := fun hOC ↦ by
  let f : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun n ↦
    ∑ k ∈ Finset.range n, lp.single ∞ k (1 : ℝ)
  have hf_apply : ∀ n j : ℕ, f n j = if j < n then 1 else 0 := fun n j ↦ by
    change ⇑(∑ k ∈ Finset.range n, lp.single ∞ k (1 : ℝ)) j = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp [lp.single_apply, Pi.single_apply]
  have hf_mono : Monotone f := fun m n hmn j ↦ by
    change f m j ≤ f n j
    rw [hf_apply, hf_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  have hf_bdd : BddAbove (range f) := by
    refine ⟨(1 : lp (fun _ : ℕ ↦ ℝ) ∞), ?_⟩
    rintro _ ⟨n, rfl⟩ j
    change f n j ≤ (1 : lp (fun _ : ℕ ↦ ℝ) ∞) j
    rw [hf_apply]
    split_ifs <;> simp
  obtain ⟨u, hu⟩ :=
    @tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm _ _ _ _ hOC f hf_mono hf_bdd
  have hdiff : Tendsto (fun n ↦ ‖f (n + 1) - f n‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hu.comp (tendsto_add_atTop_nat 1)).sub hu).norm
  have hstep : ∀ n : ℕ, f (n + 1) - f n = lp.single ∞ n (1 : ℝ) := fun n ↦ by
    simp [f, Finset.sum_range_succ]
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖f (n + 1) - f n‖ := fun n ↦ by
    rw [hstep n]
    simp
  linarith [ge_of_tendsto' hdiff hge1]

/-- `ℓ^∞(ℕ, ℝ)` is not a KB-space (despite being monotonically complete). -/
theorem not_isKBSpace_nat_infty : ¬ IsKBSpace (lp (fun _ : ℕ ↦ ℝ) ∞) := fun hKB ↦
  not_hasOrderContinuousNorm_nat_infty (@IsKBSpace.hasOrderContinuousNorm _ _ _ _ _ hKB)

/-- Concrete Archimedean `ℓ`-group witness on `ℓ^∞(ℕ, ℝ)`. -/
theorem isArchimedeanLatticeGroup_nat_infty :
    IsArchimedeanLatticeGroup (lp (fun _ : ℕ ↦ ℝ) ∞) := inferInstance

end ConcreteBenchmarks

end lp

end
