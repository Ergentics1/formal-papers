module

public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Symbolic Enumeration, Generating Series, Borel–Laplace Duality, and Hadamard Products

This module develops the algebraic and analytic foundations of univariate generating series in
analytic combinatorics:

1. **Size-graded classes (`Combinatorics`)**: level fibers `sizeFiber`, local finiteness
   `IsLocallyFiniteSize`, counting sequences `countingSeq`, and ordinary generating series `ogf`.
2. **Symbolic dictionary (`Combinatorics`)**: bijection invariance, disjoint unions (`Sum.elim`),
   and Cartesian products (`prodSize`).
3. **Sequences (`Combinatorics`)**: word size `listSize`, positivity criterion for local
   finiteness, and two-sided inverse `(1 - ogf R w) * ogf R (listSize w) = 1`.
4. **Exponential series & Borel–Laplace (`PowerSeries`)**: `egf`, shift differentiation, binomial
   convolution, and `borelLaplaceLinearEquiv`.
5. **Hadamard product (`PowerSeries`)**: `hadamardMul`, open-disc closure `OnOpenDisc.hadamardMul`,
   and Cauchy–Hadamard radius supermultiplicativity `mul_radius_le_radius_hadamardMul`.

## Main declarations

- `Combinatorics.sizeFiber`, `Combinatorics.IsLocallyFiniteSize`, `Combinatorics.countingSeq`,
  `Combinatorics.ogf`, `Combinatorics.prodSize`, `Combinatorics.listSize`,
  `Combinatorics.ogf_sumElim`, `Combinatorics.ogf_prodSize`,
  `Combinatorics.one_sub_ogf_mul_ogf_listSize`, `Combinatorics.ogf_listSize_mul_one_sub_ogf`.
- `PowerSeries.egf`, `PowerSeries.derivative_egf`, `PowerSeries.egf_mul`,
  `PowerSeries.borelTransform`, `PowerSeries.laplaceTransform`,
  `PowerSeries.borelLaplaceLinearEquiv`, `PowerSeries.hadamardMul`,
  `PowerSeries.OnOpenDisc.hadamardMul`, `PowerSeries.mul_radius_le_radius_hadamardMul`.
-/

public section

namespace Combinatorics

/-! ### Size Functions, Level Fibers, Local Finiteness, and Ordinary Generating Series -/

section SizeFibers

variable {α : Type*}

/-- The homogeneous component (level fiber) `{x : α | w x = n}` of elements of size `n` with
respect to a size function `w : α → ℕ`. -/
def sizeFiber (w : α → ℕ) (n : ℕ) : Set α := {x | w x = n}

/-- Definitional unfolding of `Combinatorics.sizeFiber`. -/
theorem sizeFiber_def (w : α → ℕ) (n : ℕ) : sizeFiber w n = {x | w x = n} := by rfl

/-- Membership characterization of `Combinatorics.sizeFiber`. -/
@[simp, grind =] theorem mem_sizeFiber_iff {w : α → ℕ} {n : ℕ} {x : α} :
    x ∈ sizeFiber w n ↔ w x = n := by rfl

/-- Every level fiber of a size function on an empty carrier is empty. -/
@[simp] theorem sizeFiber_empty [IsEmpty α] (w : α → ℕ) (n : ℕ) : sizeFiber w n = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- The `n`-th level fiber of `id : ℕ → ℕ` is the singleton `{n}`. -/
@[simp] theorem sizeFiber_id (n : ℕ) : sizeFiber (id : ℕ → ℕ) n = {n} := by ext; simp

/-- A level fiber `sizeFiber w n` is empty if and only if no element has size `n`. -/
theorem sizeFiber_eq_empty_iff {w : α → ℕ} {n : ℕ} :
    sizeFiber w n = ∅ ↔ ∀ x : α, w x ≠ n := by simp [Set.eq_empty_iff_forall_notMem]

/-- A size function `w : α → ℕ` is *locally finite* (defining an admissible combinatorial class)
when every homogeneous fiber `sizeFiber w n` is a finite set. -/
class IsLocallyFiniteSize (w : α → ℕ) : Prop where
  /-- Every homogeneous component `sizeFiber w n` is finite. -/
  finite_sizeFiber : ∀ n : ℕ, (sizeFiber w n).Finite

/-- Convenience accessor for finiteness of the `n`-th fiber of a locally finite size function. -/
theorem IsLocallyFiniteSize.finite {w : α → ℕ} [hw : IsLocallyFiniteSize w] (n : ℕ) :
    (sizeFiber w n).Finite :=
  hw.finite_sizeFiber n

/-- A size function is locally finite if and only if every homogeneous fiber `sizeFiber w n` is
finite. -/
@[simp, grind =] theorem isLocallyFiniteSize_iff {w : α → ℕ} :
    IsLocallyFiniteSize w ↔ ∀ n : ℕ, (sizeFiber w n).Finite :=
  ⟨fun h ↦ h.finite_sizeFiber, fun h ↦ ⟨h⟩⟩

/-- Any size function on a finite type has finite fibers. -/
instance IsLocallyFiniteSize.of_finite [Finite α] (w : α → ℕ) : IsLocallyFiniteSize w :=
  ⟨fun n ↦ Set.toFinite (sizeFiber w n)⟩

/-- Any injective size function into `ℕ` is locally finite, since each fiber is a subsingleton. -/
theorem IsLocallyFiniteSize.of_injective {w : α → ℕ} (hw : Function.Injective w) :
    IsLocallyFiniteSize w :=
  ⟨fun _ ↦ Set.Subsingleton.finite fun _ hx _ hy ↦ hw (hx.trans hy.symm)⟩

/-- The identity size function `id : ℕ → ℕ` is locally finite. -/
instance instIsLocallyFiniteSizeId : IsLocallyFiniteSize (id : ℕ → ℕ) :=
  .of_injective Function.injective_id

/-- Positive non-vacuity witness on `ℕ`: `id : ℕ → ℕ` is locally finite. -/
theorem exists_isLocallyFiniteSize_nat : ∃ w : ℕ → ℕ, IsLocallyFiniteSize w := ⟨id, inferInstance⟩

/-- On an infinite carrier `α`, no constant size function `fun _ ↦ c` is locally finite because its
`c`-th fiber is `Set.univ`. -/
theorem not_isLocallyFiniteSize_const [Infinite α] (c : ℕ) :
    ¬ IsLocallyFiniteSize (fun _ : α ↦ c) := by
  intro h
  have hfin := h.finite_sizeFiber c
  have huniv : sizeFiber (fun _ : α ↦ c) c = Set.univ := by ext; simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- The constant-zero size function on `ℕ` is not locally finite. -/
theorem not_isLocallyFiniteSize_const_zero : ¬ IsLocallyFiniteSize (fun _ : ℕ ↦ 0) :=
  not_isLocallyFiniteSize_const 0

/-- Negative non-vacuity witness on `ℕ`: `fun _ ↦ 0` is not locally finite. -/
theorem exists_not_isLocallyFiniteSize_nat : ∃ w : ℕ → ℕ, ¬ IsLocallyFiniteSize w :=
  ⟨fun _ ↦ 0, not_isLocallyFiniteSize_const_zero⟩

/-- The counting sequence `n ↦ (sizeFiber w n).ncard` of a size-graded carrier `(α, w)`. For
locally finite classes (`[IsLocallyFiniteSize w]`), every fiber is finite so `(sizeFiber w n).ncard`
is its exact finite cardinality (whereas `Set.ncard` defaults to `0` on infinite sets). -/
noncomputable def countingSeq (w : α → ℕ) (n : ℕ) : ℕ := (sizeFiber w n).ncard

/-- Definitional unfolding of `Combinatorics.countingSeq`. -/
theorem countingSeq_def (w : α → ℕ) (n : ℕ) : countingSeq w n = (sizeFiber w n).ncard := by rfl

/-- The counting sequence of any size function on an empty carrier is identically `0`. -/
@[simp] theorem countingSeq_empty [IsEmpty α] (w : α → ℕ) (n : ℕ) : countingSeq w n = 0 := by
  simp [countingSeq_def]

/-- The counting sequence of `id : ℕ → ℕ` is identically `1`. -/
@[simp] theorem countingSeq_id (n : ℕ) : countingSeq (id : ℕ → ℕ) n = 1 := by simp [countingSeq_def]

/-- If no element has size `n`, then `countingSeq w n = 0`. -/
theorem countingSeq_eq_zero_of_forall_ne {w : α → ℕ} {n : ℕ} (h : ∀ x : α, w x ≠ n) :
    countingSeq w n = 0 := by
  rw [countingSeq_def, sizeFiber_eq_empty_iff.mpr h, Set.ncard_empty]

/-- If `w` is strictly positive everywhere, then `countingSeq w 0 = 0`. -/
theorem countingSeq_zero_eq_zero_of_pos {w : α → ℕ} (hw : ∀ x : α, 0 < w x) :
    countingSeq w 0 = 0 := countingSeq_eq_zero_of_forall_ne fun x ↦ (hw x).ne'

/-- For a locally finite size function `w`, `0 < countingSeq w n` holds if and only if some element
of `α` has size `n`. -/
theorem countingSeq_pos_iff {w : α → ℕ} [IsLocallyFiniteSize w] {n : ℕ} :
    0 < countingSeq w n ↔ ∃ x : α, w x = n := by
  rw [countingSeq_def, Set.ncard_pos (IsLocallyFiniteSize.finite n)]; rfl

end SizeFibers

section OGF

variable {α : Type*}

/-- The ordinary generating series `∑_{n ≥ 0} (countingSeq w n : R) X^n` of `(α, w)` with
coefficients in a semiring `R`. When `[IsLocallyFiniteSize w]` holds, the `n`-th coefficient is the
canonical image in `R` of the finite fiber cardinality `|sizeFiber w n|`. -/
noncomputable def ogf (R : Type*) [Semiring R] (w : α → ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (countingSeq w n : R)

/-- Definitional unfolding of `Combinatorics.ogf`. -/
theorem ogf_def (R : Type*) [Semiring R] (w : α → ℕ) :
    ogf R w = PowerSeries.mk fun n ↦ (countingSeq w n : R) := by rfl

/-- The `n`-th coefficient of `Combinatorics.ogf R w` is `(countingSeq w n : R)`. -/
@[simp, grind =] theorem coeff_ogf (R : Type*) [Semiring R] (w : α → ℕ) (n : ℕ) :
    PowerSeries.coeff n (ogf R w) = (countingSeq w n : R) := by rw [ogf_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `Combinatorics.ogf R w` is `(countingSeq w 0 : R)`. -/
@[simp, grind =] theorem constantCoeff_ogf (R : Type*) [Semiring R] (w : α → ℕ) :
    PowerSeries.constantCoeff (ogf R w) = (countingSeq w 0 : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ogf]

/-- The ordinary generating series of any size function on an empty carrier is `0`. -/
@[simp] theorem ogf_empty (R : Type*) [Semiring R] [IsEmpty α] (w : α → ℕ) : ogf R w = 0 := by
  ext; simp

/-- Ring homomorphisms commute with forming ordinary generating series. -/
@[simp] theorem map_ogf {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (w : α → ℕ) :
    PowerSeries.map φ (ogf R w) = ogf S w := by ext; simp

end OGF

/-! ### Symbolic Dictionary: Bijections, Disjoint Unions, and Cartesian Products -/

section Bijection

variable {α β : Type*} {w₁ : α → ℕ} {w₂ : β → ℕ}

/-- A size-preserving equivalence `e : α ≃ β` (`∀ x, w₂ (e x) = w₁ x`) restricts for every `n : ℕ`
to an equivalence `sizeFiber w₁ n ≃ sizeFiber w₂ n`. -/
def sizeFiberEquiv (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) (n : ℕ) :
    sizeFiber w₁ n ≃ sizeFiber w₂ n := e.subtypeEquiv fun x ↦ by simp [he]

/-- Underlying evaluation formula for `Combinatorics.sizeFiberEquiv`. -/
@[simp] theorem coe_sizeFiberEquiv_apply (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) (n : ℕ)
    (x : sizeFiber w₁ n) : ((sizeFiberEquiv e he n x : sizeFiber w₂ n) : β) = e x := by rfl

/-- Underlying evaluation formula for the inverse of `Combinatorics.sizeFiberEquiv`. -/
@[simp] theorem coe_sizeFiberEquiv_symm_apply (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) (n : ℕ)
    (y : sizeFiber w₂ n) : ((sizeFiberEquiv e he n).symm y : α) = e.symm y := by rfl

/-- Local finiteness transfers forward along a size-preserving equivalence. -/
theorem IsLocallyFiniteSize.of_equiv [IsLocallyFiniteSize w₁] (e : α ≃ β)
    (he : ∀ x, w₂ (e x) = w₁ x) : IsLocallyFiniteSize w₂ := by
  refine ⟨fun n ↦ ?_⟩
  have : Finite (sizeFiber w₁ n) := IsLocallyFiniteSize.finite n
  exact Set.finite_coe_iff.mp (Finite.of_equiv (sizeFiber w₁ n) (sizeFiberEquiv e he n))

/-- Local finiteness is invariant under size-preserving equivalences. -/
theorem isLocallyFiniteSize_iff_of_equiv (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) :
    IsLocallyFiniteSize w₁ ↔ IsLocallyFiniteSize w₂ := by
  refine ⟨fun h ↦ @IsLocallyFiniteSize.of_equiv _ _ _ _ h e he, fun h ↦ ?_⟩
  exact @IsLocallyFiniteSize.of_equiv _ _ _ _ h e.symm fun y ↦ by simpa using (he (e.symm y)).symm

/-- Size-preserving equivalences preserve `countingSeq` at every size `n`. -/
theorem countingSeq_congr_equiv (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) (n : ℕ) :
    countingSeq w₁ n = countingSeq w₂ n := by
  have himg : e '' sizeFiber w₁ n = sizeFiber w₂ n := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩; rw [mem_sizeFiber_iff] at hx ⊢; rw [he, hx]
    · rw [mem_sizeFiber_iff] at hy ⊢; rw [← he, e.apply_symm_apply, hy]
  rw [countingSeq_def, countingSeq_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Size-preserving equivalences preserve ordinary generating series over every semiring `R`. -/
theorem ogf_congr_equiv {R : Type*} [Semiring R] (e : α ≃ β) (he : ∀ x, w₂ (e x) = w₁ x) :
    ogf R w₁ = ogf R w₂ := by ext n; simp [countingSeq_congr_equiv e he n]

end Bijection

section DisjointUnion

variable {α β : Type*}

/-- Each level fiber of `Sum.elim w₁ w₂ : α ⊕ β → ℕ` decomposes into the union of the `Sum.inl`
and `Sum.inr` images of the fibers of `w₁` and `w₂`. -/
theorem sizeFiber_sumElim (w₁ : α → ℕ) (w₂ : β → ℕ) (n : ℕ) :
    sizeFiber (Sum.elim w₁ w₂) n = Sum.inl '' sizeFiber w₁ n ∪ Sum.inr '' sizeFiber w₂ n := by
  ext z; cases z <;> simp

/-- If `w₁` and `w₂` are locally finite, then `Sum.elim w₁ w₂ : α ⊕ β → ℕ` is locally finite. -/
instance instIsLocallyFiniteSizeSumElim {w₁ : α → ℕ} {w₂ : β → ℕ}
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] : IsLocallyFiniteSize (Sum.elim w₁ w₂) :=
  ⟨fun n ↦ by
    rw [sizeFiber_sumElim]
    exact ((IsLocallyFiniteSize.finite n).image Sum.inl).union
      ((IsLocallyFiniteSize.finite n).image Sum.inr)⟩

/-- `Sum.elim w₁ w₂` is locally finite if and only if both `w₁` and `w₂` are locally finite. -/
theorem isLocallyFiniteSize_sumElim_iff {w₁ : α → ℕ} {w₂ : β → ℕ} :
    IsLocallyFiniteSize (Sum.elim w₁ w₂) ↔ IsLocallyFiniteSize w₁ ∧ IsLocallyFiniteSize w₂ := by
  refine ⟨fun h ↦ ⟨⟨fun n ↦ ?_⟩, ⟨fun n ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact (h.finite_sizeFiber n).preimage Sum.inl_injective.injOn
  · exact (h.finite_sizeFiber n).preimage Sum.inr_injective.injOn

/-- Counting sequence of a disjoint union `Sum.elim w₁ w₂` of locally finite classes is the
pointwise sum of the counting sequences. -/
theorem countingSeq_sumElim (w₁ : α → ℕ) (w₂ : β → ℕ)
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] (n : ℕ) :
    countingSeq (Sum.elim w₁ w₂) n = countingSeq w₁ n + countingSeq w₂ n := by
  rw [countingSeq_def, sizeFiber_sumElim]
  have hdisj : Disjoint (Sum.inl '' sizeFiber w₁ n) (Sum.inr '' sizeFiber w₂ n) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, hxy⟩; cases hxy
  rw [Set.ncard_union_eq hdisj ((IsLocallyFiniteSize.finite n).image Sum.inl)
      ((IsLocallyFiniteSize.finite n).image Sum.inr),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, ← countingSeq_def, ← countingSeq_def]

/-- The ordinary generating series of a disjoint union `Sum.elim w₁ w₂` of locally finite classes
over any semiring `R` is the sum `ogf R w₁ + ogf R w₂`. -/
theorem ogf_sumElim {R : Type*} [Semiring R] (w₁ : α → ℕ) (w₂ : β → ℕ)
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] :
    ogf R (Sum.elim w₁ w₂) = ogf R w₁ + ogf R w₂ := by ext n; simp [countingSeq_sumElim]

end DisjointUnion

section CartesianProduct

variable {α β : Type*}

/-- Additive product size `(x, y) ↦ w₁ x + w₂ y` on a Cartesian product `α × β`. -/
def prodSize (w₁ : α → ℕ) (w₂ : β → ℕ) (p : α × β) : ℕ := w₁ p.1 + w₂ p.2

/-- Evaluation formula for `Combinatorics.prodSize`. -/
@[simp, grind =] theorem prodSize_apply (w₁ : α → ℕ) (w₂ : β → ℕ) (p : α × β) :
    prodSize w₁ w₂ p = w₁ p.1 + w₂ p.2 := by rfl

/-- The `n`-th fiber of `prodSize w₁ w₂` decomposes along `Finset.antidiagonal n` into products of
level fibers `sizeFiber w₁ ij.1 ×ˢ sizeFiber w₂ ij.2`. -/
theorem sizeFiber_prodSize (w₁ : α → ℕ) (w₂ : β → ℕ) (n : ℕ) :
    sizeFiber (prodSize w₁ w₂) n =
      ⋃ ij ∈ Finset.antidiagonal n, sizeFiber w₁ ij.1 ×ˢ sizeFiber w₂ ij.2 := by
  ext ⟨x, y⟩
  simp only [mem_sizeFiber_iff, prodSize_apply, Set.mem_iUnion, Finset.mem_antidiagonal,
    Set.mem_prod]
  exact ⟨fun h ↦ ⟨(w₁ x, w₂ y), h, rfl, rfl⟩, fun ⟨⟨i, j⟩, hij, hx, hy⟩ ↦ by omega⟩

/-- If `w₁` and `w₂` are locally finite, then `prodSize w₁ w₂` is locally finite. -/
instance instIsLocallyFiniteSizeProdSize {w₁ : α → ℕ} {w₂ : β → ℕ}
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] : IsLocallyFiniteSize (prodSize w₁ w₂) :=
  ⟨fun n ↦ by
    rw [sizeFiber_prodSize]
    exact (Finset.antidiagonal n).finite_toSet.biUnion fun ij _ ↦
      (IsLocallyFiniteSize.finite ij.1).prod (IsLocallyFiniteSize.finite ij.2)⟩

/-- Counting sequence of `prodSize w₁ w₂` for locally finite classes is the Cauchy convolution
`∑ ij ∈ Finset.antidiagonal n, countingSeq w₁ ij.1 * countingSeq w₂ ij.2`. -/
theorem countingSeq_prodSize (w₁ : α → ℕ) (w₂ : β → ℕ)
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] (n : ℕ) :
    countingSeq (prodSize w₁ w₂) n =
      ∑ ij ∈ Finset.antidiagonal n, countingSeq w₁ ij.1 * countingSeq w₂ ij.2 := by
  classical
  let piece : ℕ × ℕ → Finset (α × β) := fun ij ↦
    (IsLocallyFiniteSize.finite (w := w₁) ij.1).toFinset ×ˢ
      (IsLocallyFiniteSize.finite (w := w₂) ij.2).toFinset
  have hcoe : (((Finset.antidiagonal n).biUnion piece : Finset (α × β)) : Set (α × β)) =
      sizeFiber (prodSize w₁ w₂) n := by
    ext ⟨x, y⟩
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_antidiagonal, Set.mem_iUnion,
      piece, Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, mem_sizeFiber_iff,
      prodSize_apply]
    exact ⟨fun ⟨⟨i, j⟩, hij, hx, hy⟩ ↦ by omega, fun h ↦ ⟨(w₁ x, w₂ y), h, rfl, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.antidiagonal n : Set (ℕ × ℕ)) piece := by
    intro ij _ kl _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [piece, Finset.mem_product, Set.Finite.mem_toFinset, mem_sizeFiber_iff] at hp₁ hp₂
    exact hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))
  rw [countingSeq_def, ← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.card_product,
    ← Set.ncard_eq_toFinset_card _ (IsLocallyFiniteSize.finite (w := w₁) ij.1),
    ← Set.ncard_eq_toFinset_card _ (IsLocallyFiniteSize.finite (w := w₂) ij.2),
    ← countingSeq_def, ← countingSeq_def]

/-- The ordinary generating series of `prodSize w₁ w₂` for locally finite classes over any semiring
`R` is the Cauchy product `ogf R w₁ * ogf R w₂`. -/
theorem ogf_prodSize {R : Type*} [Semiring R] (w₁ : α → ℕ) (w₂ : β → ℕ)
    [IsLocallyFiniteSize w₁] [IsLocallyFiniteSize w₂] :
    ogf R (prodSize w₁ w₂) = ogf R w₁ * ogf R w₂ := by
  ext n
  rw [coeff_ogf, PowerSeries.coeff_mul, countingSeq_prodSize, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [Nat.cast_mul, coeff_ogf, coeff_ogf]

end CartesianProduct

/-! ### Sequence Construction and Formal Quasi-Inverse -/

section Sequence

variable {α : Type*}

/-- Total word size `l ↦ (l.map w).sum` on finite lists `List α` induced by `w : α → ℕ`. -/
def listSize (w : α → ℕ) (l : List α) : ℕ := (l.map w).sum

/-- Definitional unfolding of `Combinatorics.listSize`. -/
theorem listSize_def (w : α → ℕ) (l : List α) : listSize w l = (l.map w).sum := by rfl

/-- The word size of the empty list `[]` is `0`. -/
@[simp, grind =] theorem listSize_nil (w : α → ℕ) : listSize w [] = 0 := by rfl

/-- The word size of `x :: l` is `w x + listSize w l`. -/
@[simp, grind =] theorem listSize_cons (w : α → ℕ) (x : α) (l : List α) :
    listSize w (x :: l) = w x + listSize w l := by simp [listSize]

/-- Word size is additive under list concatenation `l₁ ++ l₂`. -/
@[simp, grind =] theorem listSize_append (w : α → ℕ) (l₁ l₂ : List α) :
    listSize w (l₁ ++ l₂) = listSize w l₁ + listSize w l₂ := by simp [listSize]

/-- The word size of `List.replicate k x` is `k * w x`. -/
@[simp, grind =] theorem listSize_replicate (w : α → ℕ) (k : ℕ) (x : α) :
    listSize w (List.replicate k x) = k * w x := by simp [listSize]

/-- If `listSize w` is locally finite, then every element `x : α` has strictly positive size
`0 < w x` (otherwise `k ↦ List.replicate k x` embeds `ℕ` into the `0`-th fiber). -/
theorem pos_of_isLocallyFiniteSize_listSize {w : α → ℕ} (h : IsLocallyFiniteSize (listSize w))
    (x : α) : 0 < w x := by
  by_contra hx
  have hx0 : w x = 0 := Nat.eq_zero_of_not_pos hx
  have hinj : Function.Injective (fun k : ℕ ↦ List.replicate k x) :=
    Function.LeftInverse.injective (g := List.length) fun k ↦ List.length_replicate
  have hsub : Set.range (fun k : ℕ ↦ List.replicate k x) ⊆ sizeFiber (listSize w) 0 := by
    rintro _ ⟨k, rfl⟩; simp [hx0]
  exact Set.infinite_range_of_injective hinj ((h.finite_sizeFiber 0).subset hsub)

/-- When `w` is strictly positive everywhere, the `0`-th fiber of `listSize w` is `{[]}`. -/
theorem sizeFiber_listSize_zero {w : α → ℕ} (hw : ∀ x : α, 0 < w x) :
    sizeFiber (listSize w) 0 = {[]} := by
  ext (_ | ⟨x, tl⟩); · simp
  simp only [mem_sizeFiber_iff, listSize_cons, Set.mem_singleton_iff, reduceCtorEq, iff_false]
  have hx := hw x; omega

/-- When `w` is locally finite and strictly positive everywhere, `listSize w` is locally finite. -/
theorem isLocallyFiniteSize_listSize {w : α → ℕ} [IsLocallyFiniteSize w]
    (hw : ∀ x : α, 0 < w x) : IsLocallyFiniteSize (listSize w) := by
  refine ⟨fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | n
    · rw [sizeFiber_listSize_zero hw]; exact Set.finite_singleton []
    · let S : Finset (ℕ × ℕ) := (Finset.antidiagonal (n + 1)).filter fun ij ↦ 1 ≤ ij.1
      have hsub : sizeFiber (listSize w) (n + 1) ⊆
          ⋃ ij ∈ (S : Set (ℕ × ℕ)), (fun p : α × List α ↦ p.1 :: p.2) ''
            (sizeFiber w ij.1 ×ˢ sizeFiber (listSize w) ij.2) := by
        intro l hl
        rcases l with _ | ⟨x, tl⟩
        · simp at hl
        · simp only [mem_sizeFiber_iff, listSize_cons] at hl
          refine Set.mem_biUnion (x := (w x, listSize w tl)) ?_ ⟨(x, tl), ⟨rfl, rfl⟩, rfl⟩
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨hl, hw x⟩
      refine (S.finite_toSet.biUnion fun ij hij ↦ ?_).subset hsub
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hij
      exact ((IsLocallyFiniteSize.finite ij.1).prod (ih ij.2 (by omega))).image _

/-- For a locally finite class `(α, w)`, `listSize w` is locally finite if and only if `0 < w x`
for every `x : α`. -/
theorem isLocallyFiniteSize_listSize_iff {w : α → ℕ} [IsLocallyFiniteSize w] :
    IsLocallyFiniteSize (listSize w) ↔ ∀ x : α, 0 < w x :=
  ⟨pos_of_isLocallyFiniteSize_listSize, isLocallyFiniteSize_listSize⟩

/-- When `w` is strictly positive everywhere, `countingSeq (listSize w) 0 = 1`. -/
theorem countingSeq_listSize_zero {w : α → ℕ} (hw : ∀ x : α, 0 < w x) :
    countingSeq (listSize w) 0 = 1 := by
  rw [countingSeq_def, sizeFiber_listSize_zero hw, Set.ncard_singleton]

/-- Under local finiteness and strict positivity of `w`, `countingSeq (listSize w) (n + 1)`
satisfies the Cauchy recurrence against `countingSeq w`. -/
theorem countingSeq_listSize_succ {w : α → ℕ} [IsLocallyFiniteSize w]
    (hw : ∀ x : α, 0 < w x) (n : ℕ) :
    countingSeq (listSize w) (n + 1) =
      ∑ ij ∈ Finset.antidiagonal (n + 1), countingSeq w ij.1 * countingSeq (listSize w) ij.2 := by
  have : IsLocallyFiniteSize (listSize w) := isLocallyFiniteSize_listSize hw
  have himg : (fun p : α × List α ↦ p.1 :: p.2) '' sizeFiber (prodSize w (listSize w)) (n + 1) =
      sizeFiber (listSize w) (n + 1) := by
    ext l
    refine ⟨?_, fun hl ↦ ?_⟩
    · rintro ⟨⟨x, tl⟩, hp, rfl⟩; simpa using hp
    · rcases l with _ | ⟨x, tl⟩
      · simp at hl
      · exact ⟨(x, tl), by simpa using hl, rfl⟩
  have hinj : Function.Injective (fun p : α × List α ↦ p.1 :: p.2) := by
    rintro ⟨x₁, l₁⟩ ⟨x₂, l₂⟩ h; cases h; rfl
  rw [countingSeq_def, ← himg, Set.ncard_image_of_injective _ hinj, ← countingSeq_def,
    countingSeq_prodSize]

/-- Left formal quasi-inverse identity for sequences: over any ring `R`, if `w` is locally finite
and strictly positive everywhere, then `(1 - ogf R w) * ogf R (listSize w) = 1`. -/
theorem one_sub_ogf_mul_ogf_listSize {R : Type*} [Ring R] {w : α → ℕ} [IsLocallyFiniteSize w]
    (hw : ∀ x : α, 0 < w x) : (1 - ogf R w) * ogf R (listSize w) = 1 := by
  rw [sub_mul, one_mul]
  ext m
  rcases m with _ | n
  · simp [countingSeq_listSize_zero hw, countingSeq_zero_eq_zero_of_pos hw]
  · rw [map_sub, coeff_ogf, PowerSeries.coeff_mul, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have hsum : (∑ ij ∈ Finset.antidiagonal (n + 1),
        PowerSeries.coeff ij.1 (ogf R w) * PowerSeries.coeff ij.2 (ogf R (listSize w))) =
        (countingSeq (listSize w) (n + 1) : R) := by
      simp only [coeff_ogf, ← Nat.cast_mul, ← Nat.cast_sum, countingSeq_listSize_succ hw n]
    rw [hsum, sub_self]

/-- Right formal quasi-inverse identity for sequences: over any ring `R`, if `w` is locally finite
and strictly positive everywhere, then `ogf R (listSize w) * (1 - ogf R w) = 1`. -/
theorem ogf_listSize_mul_one_sub_ogf {R : Type*} [Ring R] {w : α → ℕ} [IsLocallyFiniteSize w]
    (hw : ∀ x : α, 0 < w x) : ogf R (listSize w) * (1 - ogf R w) = 1 := by
  rw [mul_sub, mul_one]
  ext m
  rcases m with _ | n
  · simp [countingSeq_listSize_zero hw, countingSeq_zero_eq_zero_of_pos hw]
  · rw [map_sub, coeff_ogf, PowerSeries.coeff_mul, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have hswap : (∑ ij ∈ Finset.antidiagonal (n + 1),
        countingSeq (listSize w) ij.1 * countingSeq w ij.2) =
        ∑ ij ∈ Finset.antidiagonal (n + 1), countingSeq w ij.1 * countingSeq (listSize w) ij.2 := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun ij _ ↦ Nat.mul_comm _ _
    have hsum : (∑ ij ∈ Finset.antidiagonal (n + 1),
        PowerSeries.coeff ij.1 (ogf R (listSize w)) * PowerSeries.coeff ij.2 (ogf R w)) =
        (countingSeq (listSize w) (n + 1) : R) := by
      simp only [coeff_ogf, ← Nat.cast_mul, ← Nat.cast_sum, hswap, countingSeq_listSize_succ hw n]
    rw [hsum, sub_self]

/-- Active non-vacuity witness on `ℕ`: `Nat.succ : ℕ → ℕ` is locally finite and strictly positive,
so `listSize Nat.succ` is locally finite (enumerating integer compositions). -/
theorem exists_isLocallyFiniteSize_listSize_nat :
    ∃ w : ℕ → ℕ, IsLocallyFiniteSize w ∧ (∀ x : ℕ, 0 < w x) ∧ IsLocallyFiniteSize (listSize w) := by
  have hw : IsLocallyFiniteSize Nat.succ := IsLocallyFiniteSize.of_injective Nat.succ_injective
  exact ⟨Nat.succ, hw, Nat.succ_pos, isLocallyFiniteSize_listSize Nat.succ_pos⟩

end Sequence

end Combinatorics

namespace PowerSeries

/-! ### Exponential Generating Series and Formal Borel–Laplace Duality -/

section Laplace

variable {R : Type*} [CommSemiring R]

/-- The formal Laplace transform `g ↦ ∑_{n ≥ 0} n! [X^n] g · X^n` as an `R`-linear endomorphism of
`PowerSeries R`. -/
noncomputable def laplaceTransform : PowerSeries R →ₗ[R] PowerSeries R where
  toFun g := PowerSeries.mk fun n ↦ (n.factorial : R) * coeff n g
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

/-- Definitional unfolding of `PowerSeries.laplaceTransform`. -/
theorem laplaceTransform_def (g : PowerSeries R) :
    laplaceTransform g = PowerSeries.mk fun n ↦ (n.factorial : R) * coeff n g := by rfl

/-- The `n`-th coefficient of `PowerSeries.laplaceTransform g` is `n! * coeff n g`. -/
@[simp, grind =] theorem coeff_laplaceTransform (n : ℕ) (g : PowerSeries R) :
    coeff n (laplaceTransform g) = (n.factorial : R) * coeff n g := by
  rw [laplaceTransform_def, coeff_mk]

/-- The constant coefficient of `PowerSeries.laplaceTransform g` equals `constantCoeff g`. -/
@[simp, grind =] theorem constantCoeff_laplaceTransform (g : PowerSeries R) :
    constantCoeff (laplaceTransform g) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_laplaceTransform]; simp

end Laplace

section EGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential generating series `∑_{n ≥ 0} (1 / n!) a_n X^n` of a sequence `a : ℕ → R` over a
commutative `ℚ`-algebra `R`. -/
noncomputable def egf (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * a n

/-- Definitional unfolding of `PowerSeries.egf`. -/
theorem egf_def (a : ℕ → R) :
    egf a = PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * a n := by rfl

/-- The `n`-th coefficient of `PowerSeries.egf a` is `(1 / n!) * a n`. -/
@[simp, grind =] theorem coeff_egf (n : ℕ) (a : ℕ → R) :
    coeff n (egf a) = algebraMap ℚ R (1 / n.factorial) * a n := by rw [egf_def, coeff_mk]

/-- The constant term of `egf a` is `a 0`. -/
@[simp, grind =] theorem constantCoeff_egf (a : ℕ → R) : constantCoeff (egf a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]; simp

/-- The exponential generating series of the zero sequence is `0`. -/
@[simp] theorem egf_zero : egf (0 : ℕ → R) = 0 := by ext; simp

/-- `egf` preserves pointwise sequence addition. -/
theorem egf_add (a b : ℕ → R) : egf (a + b) = egf a + egf b := by ext; simp [mul_add]

/-- `egf` commutes with scalar multiplication. -/
theorem egf_smul (c : R) (a : ℕ → R) : egf (c • a) = c • egf a := by ext; simp [mul_left_comm]

/-- The exponential generating series of the constant sequence `1` is `PowerSeries.exp R`. -/
@[simp] theorem egf_const_one : egf (fun _ ↦ (1 : R)) = exp R := by ext; simp

/-- Formal differentiation shifts the sequence of an exponential generating series:
`d⁄dX (egf a) = egf (fun n ↦ a (n + 1))`. -/
theorem derivative_egf (a : ℕ → R) : d⁄dX (egf a) = egf (fun n ↦ a (n + 1)) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf]
  have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1) := by rw [map_add, map_natCast, map_one]
  have hfac : algebraMap ℚ R (1 / ↑(n + 1).factorial) * (n + 1 : R) =
      algebraMap ℚ R (1 / ↑n.factorial) := by
    rw [hcast, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    congr 1
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  linear_combination a (n + 1) * hfac

/-- Multiplying two exponential generating series implements binomial convolution of their
underlying sequences. -/
theorem egf_mul (a b : ℕ → R) :
    egf a * egf b =
      egf (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : R) * a ij.1 * b ij.2) := by
  ext n
  rw [coeff_mul, coeff_egf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [coeff_egf, coeff_egf]
  have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hbinom_nat : (n.choose ij.1 * ij.1.factorial * ij.2.factorial : ℕ) = n.factorial := by
    simpa [show n - ij.1 = ij.2 by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : ij.1 ≤ n)
  have hbinom_rat : (1 / (ij.1.factorial : ℚ)) * (1 / (ij.2.factorial : ℚ)) =
      (1 / (n.factorial : ℚ)) * (n.choose ij.1 : ℚ) := by
    have hi : (ij.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : (ij.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_mul_div_comm, one_mul, one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero hi hj) hn,
      one_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, hbinom_nat]
  have hbinom_R :
      algebraMap ℚ R (1 / ij.1.factorial) * algebraMap ℚ R (1 / ij.2.factorial) =
        algebraMap ℚ R (1 / n.factorial) * (n.choose ij.1 : R) := by
    rw [← map_mul, hbinom_rat, map_mul, map_natCast]
  linear_combination (a ij.1 * b ij.2) * hbinom_R

end EGF

section Borel

variable {R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- The formal Borel transform `f ↦ ∑_{n ≥ 0} (1 / n!) [X^n] f · X^n` as an `R`-linear endomorphism
of `PowerSeries R` over a commutative `ℚ`-algebra `R`. -/
noncomputable def borelTransform : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * coeff n f
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

/-- Definitional unfolding of `PowerSeries.borelTransform`. -/
theorem borelTransform_def (f : PowerSeries R) :
    borelTransform f = PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * coeff n f := by
  rfl

/-- The `n`-th coefficient of `PowerSeries.borelTransform f` is `(1 / n!) * coeff n f`. -/
@[simp, grind =] theorem coeff_borelTransform (n : ℕ) (f : PowerSeries R) :
    coeff n (borelTransform f) = algebraMap ℚ R (1 / n.factorial) * coeff n f := by
  rw [borelTransform_def, coeff_mk]

/-- The constant coefficient of `PowerSeries.borelTransform f` equals `constantCoeff f`. -/
@[simp, grind =] theorem constantCoeff_borelTransform (f : PowerSeries R) :
    constantCoeff (borelTransform f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_borelTransform]; simp

private lemma factorial_mul_inv_factorial (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / n.factorial) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_one_div_cancel hnf, map_one]

/-- `laplaceTransform` is a left inverse to `borelTransform`. -/
@[simp, grind =] theorem laplaceTransform_borelTransform (f : PowerSeries R) :
    laplaceTransform (borelTransform f) = f := by
  ext n
  rw [coeff_laplaceTransform, coeff_borelTransform, ← mul_assoc, factorial_mul_inv_factorial,
    one_mul]

/-- `borelTransform` is a left inverse to `laplaceTransform`. -/
@[simp, grind =] theorem borelTransform_laplaceTransform (g : PowerSeries R) :
    borelTransform (laplaceTransform g) = g := by
  ext n
  rw [coeff_borelTransform, coeff_laplaceTransform, ← mul_assoc,
    mul_comm (algebraMap ℚ R _) (n.factorial : R), factorial_mul_inv_factorial, one_mul]

/-- The formal Borel–Laplace `R`-linear automorphism of `PowerSeries R`, with forward map
`borelTransform` and inverse `laplaceTransform`. -/
noncomputable def borelLaplaceLinearEquiv : PowerSeries R ≃ₗ[R] PowerSeries R :=
  LinearEquiv.ofLinearMap borelTransform laplaceTransform
    (LinearMap.ext borelTransform_laplaceTransform)
    (LinearMap.ext laplaceTransform_borelTransform)

/-- Evaluation of `PowerSeries.borelLaplaceLinearEquiv` equals `PowerSeries.borelTransform`. -/
@[simp, grind =] theorem borelLaplaceLinearEquiv_apply (f : PowerSeries R) :
    borelLaplaceLinearEquiv f = borelTransform f := by rfl

/-- Evaluation of the inverse of `PowerSeries.borelLaplaceLinearEquiv` equals
`PowerSeries.laplaceTransform`. -/
@[simp, grind =] theorem borelLaplaceLinearEquiv_symm_apply (g : PowerSeries R) :
    borelLaplaceLinearEquiv.symm g = laplaceTransform g := by rfl

end Borel

section EGFBorel

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Applying `borelTransform` to `PowerSeries.mk a` produces `egf a`. -/
@[simp, grind =] theorem borelTransform_mk_eq_egf (a : ℕ → R) :
    borelTransform (PowerSeries.mk a) = egf a := by ext; simp

/-- `laplaceTransform` inverts `egf`, recovering `PowerSeries.mk a`. -/
@[simp, grind =] theorem laplaceTransform_egf (a : ℕ → R) :
    laplaceTransform (egf a) = PowerSeries.mk a := by
  ext n
  rw [coeff_laplaceTransform, coeff_egf, coeff_mk, ← mul_assoc, factorial_mul_inv_factorial,
    one_mul]

end EGFBorel

/-! ### Hadamard Product and Cauchy–Hadamard Radius Supermultiplicativity -/

section HadamardSemiring

variable {R : Type*} [Semiring R]

/-- The Hadamard (coefficientwise) product `∑_{n ≥ 0} (coeff n f * coeff n g) X^n` of two formal
power series. -/
noncomputable def hadamardMul (f g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ coeff n f * coeff n g

/-- Definitional unfolding of `PowerSeries.hadamardMul`. -/
theorem hadamardMul_def (f g : PowerSeries R) :
    hadamardMul f g = PowerSeries.mk fun n ↦ coeff n f * coeff n g := by rfl

/-- The `n`-th coefficient of `hadamardMul f g` is `coeff n f * coeff n g`. -/
@[simp, grind =] theorem coeff_hadamardMul (n : ℕ) (f g : PowerSeries R) :
    coeff n (hadamardMul f g) = coeff n f * coeff n g := by rw [hadamardMul_def, coeff_mk]

/-- The constant coefficient of `PowerSeries.hadamardMul f g` is
`constantCoeff f * constantCoeff g`. -/
@[simp, grind =] theorem constantCoeff_hadamardMul (f g : PowerSeries R) :
    constantCoeff (hadamardMul f g) = constantCoeff f * constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hadamardMul, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply]

/-- Right annihilation by `0` for `PowerSeries.hadamardMul`. -/
@[simp] theorem hadamardMul_zero (f : PowerSeries R) : hadamardMul f 0 = 0 := by ext; simp

/-- Left annihilation by `0` for `PowerSeries.hadamardMul`. -/
@[simp] theorem zero_hadamardMul (f : PowerSeries R) : hadamardMul 0 f = 0 := by ext; simp

/-- Associativity of `hadamardMul`. -/
theorem hadamardMul_assoc (f g h : PowerSeries R) :
    hadamardMul (hadamardMul f g) h = hadamardMul f (hadamardMul g h) := by ext; simp [mul_assoc]

/-- Left distributivity of `hadamardMul` over series addition. -/
theorem hadamardMul_add (f g h : PowerSeries R) :
    hadamardMul f (g + h) = hadamardMul f g + hadamardMul f h := by ext; simp [mul_add]

/-- Right distributivity of `hadamardMul` over series addition. -/
theorem add_hadamardMul (f g h : PowerSeries R) :
    hadamardMul (f + g) h = hadamardMul f h + hadamardMul g h := by ext; simp [add_mul]

/-- Left scalar linearity of `hadamardMul`. -/
theorem smul_hadamardMul (c : R) (f g : PowerSeries R) :
    hadamardMul (c • f) g = c • hadamardMul f g := by ext; simp [mul_assoc]

/-- `PowerSeries.mk 1 = ∑_{n ≥ 0} X^n` is a right identity for `hadamardMul`. -/
@[simp] theorem hadamardMul_geom_one (f : PowerSeries R) :
    hadamardMul f (PowerSeries.mk 1) = f := by ext; simp

/-- `PowerSeries.mk 1 = ∑_{n ≥ 0} X^n` is a left identity for `hadamardMul`. -/
@[simp] theorem geom_one_hadamardMul (f : PowerSeries R) :
    hadamardMul (PowerSeries.mk 1) f = f := by ext; simp

end HadamardSemiring

section HadamardCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Commutativity of `hadamardMul` over a commutative semiring. -/
theorem hadamardMul_comm (f g : PowerSeries R) : hadamardMul f g = hadamardMul g f := by
  ext; simp [mul_comm]

/-- Right scalar linearity of `hadamardMul` over a commutative semiring. -/
theorem hadamardMul_smul (c : R) (f g : PowerSeries R) :
    hadamardMul f (c • g) = c • hadamardMul f g := by ext; simp [mul_left_comm]

end HadamardCommSemiring

section HadamardBorel

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over a commutative `ℚ`-algebra `R`, `borelTransform f` is the Hadamard product of `f` with the
formal exponential series `exp R`. -/
theorem borelTransform_eq_hadamardMul_exp (f : PowerSeries R) :
    borelTransform f = hadamardMul f (exp R) := by ext; simp [mul_comm]

end HadamardBorel

section HadamardAnalytic

open Filter
open scoped NNReal ENNReal Topology

variable {R : Type*} [NormedRing R] {f g : PowerSeries R}

/-- If `f` is restricted at radius `r₁` and `g` is restricted at radius `r₂`, then `hadamardMul f g`
is restricted at radius `r₁ * r₂`. -/
theorem IsRestricted.hadamardMul {r₁ r₂ : ℝ} (hf : f.IsRestricted r₁) (hg : g.IsRestricted r₂) :
    (hadamardMul f g).IsRestricted (r₁ * r₂) := by
  rw [← isRestricted_abs_iff, isRestricted_iff'] at hf hg ⊢
  have hprod : Tendsto (fun n ↦ (‖coeff n f‖ * |r₁| ^ n) * (‖coeff n g‖ * |r₂| ^ n))
      atTop (𝓝 0) := by simpa using hf.mul hg
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hprod
  rw [coeff_hadamardMul, abs_mul, mul_pow]
  calc
    ‖coeff n f * coeff n g‖ * (|r₁| ^ n * |r₂| ^ n)
        ≤ (‖coeff n f‖ * ‖coeff n g‖) * (|r₁| ^ n * |r₂| ^ n) :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
    _ = (‖coeff n f‖ * |r₁| ^ n) * (‖coeff n g‖ * |r₂| ^ n) := by ring

/-- The Hadamard product of two entire power series is entire. -/
theorem IsEntire.hadamardMul (hf : f.IsEntire) (hg : g.IsEntire) : (hadamardMul f g).IsEntire :=
  isEntire_iff.mpr fun r ↦ by simpa using (hf.isRestricted r).hadamardMul (hg.isRestricted 1)

/-- If `f` lies on the open disc of radius `R₁ ≥ 0` and `g` lies on the open disc of radius
`R₂ ≥ 0`, then `hadamardMul f g` lies on the open disc of radius `R₁ * R₂`. -/
theorem OnOpenDisc.hadamardMul {R₁ R₂ : ℝ} (hf : f.OnOpenDisc R₁) (hg : g.OnOpenDisc R₂)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) : (hadamardMul f g).OnOpenDisc (R₁ * R₂) := by
  rcases hR₁.eq_or_lt with rfl | hR₁_pos
  · rw [zero_mul]; exact onOpenDisc_of_nonpos le_rfl _
  rcases hR₂.eq_or_lt with rfl | hR₂_pos
  · rw [mul_zero]; exact onOpenDisc_of_nonpos le_rfl _
  refine onOpenDisc_iff.mpr fun r hr hrR ↦ ?_
  have hdiv : r / R₂ < R₁ := (div_lt_iff₀ hR₂_pos).mpr hrR
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_between hdiv
  have hr₁_pos : 0 < r₁ := (div_pos hr hR₂_pos).trans hr₁_lo
  set r₂ := r / r₁
  have hr₂_pos : 0 < r₂ := div_pos hr hr₁_pos
  have hr₂_hi : r₂ < R₂ := (div_lt_iff₀ hr₁_pos).mpr <| by
    linarith [(div_lt_iff₀ hR₂_pos).mp hr₁_lo]
  rw [← mul_div_cancel₀ r hr₁_pos.ne']
  exact (onOpenDisc_iff.mp hf r₁ hr₁_pos hr₁_hi).hadamardMul
    (onOpenDisc_iff.mp hg r₂ hr₂_pos hr₂_hi)

/-- Cauchy–Hadamard radius supermultiplicativity: unconditionally in `ℝ≥0∞`,
`f.radius * g.radius ≤ (hadamardMul f g).radius` (with `0 * ∞ = ∞ * 0 = 0`). -/
theorem mul_radius_le_radius_hadamardMul (f g : PowerSeries R) :
    f.radius * g.radius ≤ (hadamardMul f g).radius := by
  rw [radius_def f, radius_def g, ENNReal.iSup_mul]
  refine iSup_le fun r₁ ↦ ?_
  rw [ENNReal.iSup_mul]; refine iSup_le fun hf₁ ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun r₂ ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hf₂ ↦ ?_
  have hrest : (hadamardMul f g).IsRestricted ((r₁ * r₂ : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_mul] using hf₁.hadamardMul hf₂
  simpa [eNorm_eq_nnNorm, ENNReal.coe_mul] using le_radius_of_isRestricted hrest

end HadamardAnalytic

end PowerSeries
