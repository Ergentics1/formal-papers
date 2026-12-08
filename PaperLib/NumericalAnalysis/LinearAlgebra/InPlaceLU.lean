module

public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# In-Place Permutations and Transpose-LU Matrix-Vector Multiplication

Reusable numerical linear algebra infrastructure for in-place permutation application, unit
lower-triangular and transpose-LU factorizations, unconditional field existence of transpose-LU
decompositions, and packed two-pass in-place matrix-vector multiplication:

1. **In-place permutation preparation and application**: `Matrix.swapVec`, forward swap schedule
   `Matrix.applyPermutation`, and cycle-following target computation `Matrix.preparePermutation`
   (`Matrix.preparePermStep`), with monotonicity `i ≤ preparePermutation σ i`, functional exactness
   `applyPermutation (preparePermutation σ) v = v ∘ σ`, and the `Equiv.Perm.permMatrix` bridge.
2. **Unit lower-triangular matrices and transpose-LU factorization**: `Matrix.IsUnitLowerTriangular`
   (reusing `Matrix.IsLowerTriangular`), `Matrix.IsTransposeLU` ($B^\top = P_\sigma L U$), the
   transposed product $B = U^\top L^\top P_\sigma^\top$, determinant formula, finite-order unit and
   nonzero pivots ($B^k = I$, $k > 0$), and unconditional existence `Matrix.exists_isTransposeLU`
   over any field.
3. **Packed storage and two-pass in-place matvec**: `Matrix.packTransposeLU`, forward unit-upper
   sweep `Matrix.applyUpperUnitInPlace` ($L^\top v$), backward lower sweep
   `Matrix.applyLowerInPlace` ($U^\top v$), combined `Matrix.applyMatrixInPlace`, and end-to-end
   exactness `Matrix.IsTransposeLU.applyMatrixInPlace_eq_mulVec`.
4. **Concrete `[Nontrivial]` witnesses on `Fin 2` over `ℤ`**: positive finite-order and pivoted
   witnesses, and negative witnesses for unit lower triangularity, non-upper-triangular $U$, and
   mandatory pivoting on the swap matrix.

## Main declarations

* `Matrix.swapVec`, `Matrix.swapVec_def`, `Matrix.swapVec_apply`, `Matrix.swapVec_eq_update`,
  `Matrix.swapVec_self`, `Matrix.swapVec_swapVec`, `Matrix.swapVec_comm`,
  `Matrix.applyPermutation`, `Matrix.applyPermutation_def`, `Matrix.applyPermutation_id`,
  `Matrix.preparePermStep`, `Matrix.preparePermutation`, `Matrix.preparePermutation_def`,
  `Matrix.preparePermutation_ge`, `Matrix.applyPermutation_preparePermutation_eq_comp`,
  `Matrix.applyPermutation_preparePermutation_eq_mulVec`.
* `Matrix.IsUnitLowerTriangular`, `Matrix.isUnitLowerTriangular_def`,
  `Matrix.isUnitLowerTriangular_one`, `Matrix.IsUnitLowerTriangular.mul`,
  `Matrix.det_of_isUnitLowerTriangular`, `Matrix.IsTransposeLU`, `Matrix.isTransposeLU_def`,
  `Matrix.IsTransposeLU.eq_mul_transpose`, `Matrix.IsTransposeLU.det_eq`,
  `Matrix.isUnit_det_of_pow_eq_one`, `Matrix.IsTransposeLU.isUnit_diag_of_pow_eq_one`,
  `Matrix.IsTransposeLU.diag_ne_zero_of_pow_eq_one`, `Matrix.exists_isTransposeLU`.
* `Matrix.packTransposeLU`, `Matrix.packTransposeLU_def`, `Matrix.packTransposeLU_apply`,
  `Matrix.applyUpperUnitInPlace`, `Matrix.applyUpperUnitInPlace_apply`,
  `Matrix.applyUpperUnitInPlace_packTransposeLU`, `Matrix.applyLowerInPlace`,
  `Matrix.applyLowerInPlace_apply`, `Matrix.applyLowerInPlace_packTransposeLU`,
  `Matrix.applyMatrixInPlace`, `Matrix.applyMatrixInPlace_def`,
  `Matrix.IsTransposeLU.applyMatrixInPlace_eq_mulVec`.
* `Matrix.exists_isTransposeLU_orderThree_fin_two`, `Matrix.exists_isTransposeLU_swap_fin_two`,
  `Matrix.not_isUnitLowerTriangular_upper_fin_two`,
  `Matrix.not_isTransposeLU_of_not_isUpperTriangular_fin_two`,
  `Matrix.not_exists_isTransposeLU_one_swapMatrix_fin_two`.
-/

@[expose] public section

namespace Matrix

private lemma fin_foldl_induction {β : Type*} :
    ∀ {n : ℕ} (motive : ℕ → β → Prop) (f : β → Fin n → β) (init : β),
      motive 0 init → (∀ acc (i : Fin n), motive i.val acc → motive (i.val + 1) (f acc i)) →
      motive n (Fin.foldl n f init)
  | 0, _, _, _, h0, _ => by simpa using h0
  | n + 1, motive, f, init, h0, hstep => by
      rw [Fin.foldl_succ_last]
      exact hstep _ (Fin.last n)
        (fin_foldl_induction motive (fun acc i ↦ f acc i.castSucc) init h0
          (fun acc i hi ↦ hstep acc i.castSucc hi))

private lemma fin_foldr_induction {β : Type*} :
    ∀ {n : ℕ} (motive : ℕ → β → Prop) (f : Fin n → β → β) (init : β),
      motive n init → (∀ (i : Fin n) acc, motive (i.val + 1) acc → motive i.val (f i acc)) →
      motive 0 (Fin.foldr n f init)
  | 0, _, _, _, hn, _ => by simpa using hn
  | n + 1, motive, f, init, hn, hstep => by
      rw [Fin.foldr_succ]
      exact hstep 0 _
        (fin_foldr_induction (fun k acc ↦ motive (k + 1) acc) (fun i acc ↦ f i.succ acc) init hn
          (fun i acc hi ↦ hstep i.succ acc hi))

/-! ### Section 1: In-Place Permutation Preparation and Application -/

section Permutation

variable {n : ℕ} {α : Type*}

/-- Swap entries `i` and `j` of a finite vector `v : Fin n → α`. -/
def swapVec (v : Fin n → α) (i j : Fin n) : Fin n → α :=
  v ∘ Equiv.swap i j

theorem swapVec_def (v : Fin n → α) (i j : Fin n) :
    swapVec v i j = v ∘ Equiv.swap i j := rfl

@[simp, grind =]
theorem swapVec_apply (v : Fin n → α) (i j k : Fin n) :
    swapVec v i j k = v (Equiv.swap i j k) := rfl

/-- Swapping entries `i` and `j` coincides with two sequential `Function.update` assignments. -/
theorem swapVec_eq_update (v : Fin n → α) (i j : Fin n) :
    swapVec v i j = Function.update (Function.update v i (v j)) j (v i) := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [swapVec_apply]
  · by_cases hki : k = i
    · subst hki; simp [swapVec_apply, hkj]
    · simp [swapVec_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

@[simp]
theorem swapVec_self (v : Fin n → α) (i : Fin n) : swapVec v i i = v := by
  ext k; simp [swapVec_apply]

@[simp]
theorem swapVec_swapVec (v : Fin n → α) (i j : Fin n) :
    swapVec (swapVec v i j) i j = v := by
  ext k; simp [swapVec_apply]

theorem swapVec_comm (v : Fin n → α) (i j : Fin n) :
    swapVec v i j = swapVec v j i := by
  ext k; simp [swapVec_apply, Equiv.swap_comm]

/-- Sequentially apply in-place swaps `(i, p i)` for `i = 0, ..., n - 1` to `v : Fin n → α`. -/
def applyPermutation (p : Fin n → Fin n) (v : Fin n → α) : Fin n → α :=
  Fin.foldl n (fun acc i ↦ swapVec acc i (p i)) v

theorem applyPermutation_def (p : Fin n → Fin n) (v : Fin n → α) :
    applyPermutation p v = Fin.foldl n (fun acc i ↦ swapVec acc i (p i)) v := rfl

/-- Applying the identity swap schedule leaves every vector unchanged. -/
@[simp]
theorem applyPermutation_id (v : Fin n → α) : applyPermutation id v = v := by
  unfold applyPermutation
  exact fin_foldl_induction (fun _ acc ↦ acc = v) _ v rfl fun acc i hacc ↦ by simp [hacc]

/-- Follow the forward cycle of `σ` starting from `j` for up to `fuel` steps until an index `≥ i`
is reached. -/
def preparePermStep (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ → Fin n → Fin n
  | 0, j => j
  | fuel + 1, j => if i ≤ j then j else preparePermStep σ i fuel (σ j)

@[simp]
theorem preparePermStep_zero (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    preparePermStep σ i 0 j = j := rfl

theorem preparePermStep_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) (fuel : ℕ) (j : Fin n) :
    preparePermStep σ i (fuel + 1) j =
      if i ≤ j then j else preparePermStep σ i fuel (σ j) := rfl

theorem preparePermStep_of_le (σ : Equiv.Perm (Fin n)) (i : Fin n) (fuel : ℕ) {j : Fin n}
    (hij : i ≤ j) : preparePermStep σ i fuel j = j := by
  cases fuel with | zero => rfl | succ fuel => simp [preparePermStep_succ, hij]

/-- Compute the in-place forward swap-target schedule `p : Fin n → Fin n` (with `i ≤ p i`) for a
permutation `σ : Equiv.Perm (Fin n)` by following cycles `j ↦ σ j` until `i ≤ j`. -/
def preparePermutation (σ : Equiv.Perm (Fin n)) : Fin n → Fin n :=
  fun i ↦ preparePermStep σ i n (σ i)

theorem preparePermutation_def (σ : Equiv.Perm (Fin n)) :
    preparePermutation σ = fun i ↦ preparePermStep σ i n (σ i) := rfl

@[simp, grind =]
theorem preparePermutation_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    preparePermutation σ i = preparePermStep σ i n (σ i) := rfl

private lemma preparePermStep_eq_iterate (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ {m fuel : ℕ} {x : Fin n}, m ≤ fuel →
      (∀ t < m, σ^[t] x < i) → i ≤ σ^[m] x →
      preparePermStep σ i fuel x = σ^[m] x
  | 0, fuel, x, _, _, hge => by simpa using preparePermStep_of_le σ i fuel hge
  | m + 1, 0, _, hm, _, _ => (Nat.not_succ_le_zero m hm).elim
  | m + 1, fuel + 1, x, hm, hlt, hge => by
      have hx : ¬ i ≤ x := not_le.mpr (hlt 0 (Nat.zero_lt_succ m))
      simp only [preparePermStep_succ, hx, ↓reduceIte]
      have hlt' : ∀ t < m, σ^[t] (σ x) < i := fun t ht ↦ by
        rw [← Function.iterate_succ_apply]; exact hlt (t + 1) (Nat.succ_lt_succ ht)
      have hge' : i ≤ σ^[m] (σ x) := by rw [← Function.iterate_succ_apply]; exact hge
      rw [preparePermStep_eq_iterate σ i (Nat.le_of_succ_le_succ hm) hlt' hge',
        ← Function.iterate_succ_apply]

private lemma iterate_mod_of_iterate_eq (σ : Equiv.Perm (Fin n)) {d : ℕ} {x : Fin n}
    (hd : σ^[d] x = x) (r : ℕ) : σ^[r] x = σ^[r % d] x := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hmul : ∀ q : ℕ, σ^[d * q] x = x := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hd]
    calc σ^[r] x = σ^[r % d + d * (r / d)] x := by rw [Nat.mod_add_div]
      _ = σ^[r % d] (σ^[d * (r / d)] x) := Function.iterate_add_apply _ _ _ _
      _ = σ^[r % d] x := by rw [hmul]

private lemma le_of_iterate_lt_of_le (σ : Equiv.Perm (Fin n)) {k m : ℕ} {x : Fin n}
    (hlt : ∀ t < m, (σ^[t] x).val < k) (hge : k ≤ (σ^[m] x).val) : m ≤ n := by
  have key : ∀ a b : Fin m, a.val < b.val → σ^[a.val] x ≠ σ^[b.val] x := by
    intro a b hab heq
    let d : ℕ := b.val - a.val
    have hd_eq : σ^[d] x = x := by
      apply (σ.injective.iterate a.val)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le]
      exact heq.symm
    have hmod_lt : m % d < m :=
      lt_of_lt_of_le (Nat.mod_lt m (Nat.sub_pos_of_lt hab)) (le_trans (Nat.sub_le _ _) b.isLt.le)
    have hcontra : (σ^[m] x).val < k := by
      rw [iterate_mod_of_iterate_eq σ hd_eq m]; exact hlt (m % d) hmod_lt
    exact (not_le_of_gt hcontra) hge
  have hinj : Function.Injective (fun t : Fin m ↦ σ^[t.val] x) := by
    intro t₁ t₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · exact key t₁ t₂ h heq
    · exact key t₂ t₁ h heq.symm
  simpa using Fintype.card_le_of_injective _ hinj

/-- Product of transpositions `Equiv.swap 0 (p 0) * ... * Equiv.swap (k - 1) (p (k - 1))`. -/
private def permPrefix (p : Fin n → Fin n) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, hk => permPrefix p k (Nat.le_of_succ_le hk) * Equiv.swap ⟨k, hk⟩ (p ⟨k, hk⟩)

private lemma permPrefix_preparePermutation_inv (σ : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ i : Fin n, i.val < k → permPrefix (preparePermutation σ) k hk i = σ i) ∧
      (∀ y : Fin n, k ≤ y.val →
        ∃ m : ℕ, (∀ t < m, (σ^[t] (permPrefix (preparePermutation σ) k hk y)).val < k) ∧
          σ^[m] (permPrefix (preparePermutation σ) k hk y) = y) ∧
      (∀ i : Fin n, i.val < k → i ≤ preparePermutation σ i)
  | 0, _ =>
      ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
       fun _ _ ↦ ⟨0, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, rfl⟩,
       fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | k + 1, hk => by
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hI1, hI2, hI3⟩ := permPrefix_preparePermutation_inv σ k hk_le
      let τ : Equiv.Perm (Fin n) := permPrefix (preparePermutation σ) k hk_le
      let i₀ : Fin n := ⟨k, hk⟩
      let y₀ : Fin n := τ.symm (σ i₀)
      have hy₀_ge : k ≤ y₀.val := by
        by_contra hlt
        have hσeq : σ i₀ = σ y₀ := by
          rw [← hI1 y₀ (not_le.mp hlt)]; exact (τ.apply_symm_apply (σ i₀)).symm
        exact hlt ((σ.injective hσeq) ▸ le_rfl)
      obtain ⟨m₂, hm₂_lt, hm₂_eq⟩ := hI2 y₀ hy₀_ge
      have hτy₀ : τ y₀ = σ i₀ := τ.apply_symm_apply (σ i₀)
      rw [hτy₀] at hm₂_lt hm₂_eq
      have hm₂_le : m₂ ≤ n := le_of_iterate_lt_of_le σ hm₂_lt (hm₂_eq.symm ▸ hy₀_ge)
      have hp_eq : preparePermutation σ i₀ = y₀ := by
        rw [preparePermutation_apply, ← hm₂_eq]
        exact preparePermStep_eq_iterate σ i₀ hm₂_le hm₂_lt (hm₂_eq.symm ▸ hy₀_ge)
      have hstep : permPrefix (preparePermutation σ) (k + 1) hk = τ * Equiv.swap i₀ y₀ := by
        simp only [permPrefix, τ, i₀, hp_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [hstep, Equiv.Perm.mul_apply]
        by_cases hik : i.val < k
        · have hne1 : i ≠ i₀ := fun h ↦ by simp [h, i₀] at hik
          have hne2 : i ≠ y₀ := fun h ↦ not_lt_of_ge hy₀_ge (h ▸ hik)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact hI1 i hik
        · have hieq : i = i₀ := Fin.ext (by change i.val = k; omega)
          subst hieq; rw [Equiv.swap_apply_left, hτy₀]
      · intro y hy
        rw [hstep, Equiv.Perm.mul_apply]
        have hy_ne_i₀ : y ≠ i₀ := fun h ↦ by simp [h, i₀] at hy
        by_cases hyy₀ : y = y₀
        · subst hyy₀
          rw [Equiv.swap_apply_right]
          obtain ⟨m₁, hm₁_lt, hm₁_eq⟩ := hI2 i₀ le_rfl
          refine ⟨m₁ + 1 + m₂, ?_, ?_⟩
          · intro t ht
            by_cases ht1 : t < m₁
            · exact Nat.lt_succ_of_lt (hm₁_lt t ht1)
            · by_cases ht2 : t = m₁
              · subst ht2; rw [hm₁_eq]; exact Nat.lt_succ_self k
              · have hs : t - (m₁ + 1) < m₂ := by omega
                have ht_eq : t = (t - (m₁ + 1)) + (m₁ + 1) := by omega
                rw [ht_eq, Function.iterate_add_apply, Function.iterate_succ_apply', hm₁_eq]
                exact Nat.lt_succ_of_lt (hm₂_lt _ hs)
          · rw [add_comm (m₁ + 1) m₂, Function.iterate_add_apply, Function.iterate_succ_apply',
              hm₁_eq, hm₂_eq]
        · rw [Equiv.swap_apply_of_ne_of_ne hy_ne_i₀ hyy₀]
          obtain ⟨m, hm_lt, hm_eq⟩ := hI2 y (Nat.le_of_succ_le hy)
          exact ⟨m, fun t ht ↦ Nat.lt_succ_of_lt (hm_lt t ht), hm_eq⟩
      · intro i hi
        by_cases hik : i.val < k
        · exact hI3 i hik
        · have hieq : i = i₀ := Fin.ext (by change i.val = k; omega)
          subst hieq; rw [hp_eq]; exact hy₀_ge

/-- Every swap target produced by `preparePermutation σ` satisfies `i ≤ preparePermutation σ i`. -/
theorem preparePermutation_ge (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ≤ preparePermutation σ i :=
  (permPrefix_preparePermutation_inv σ n le_rfl).2.2 i i.isLt

/-- End-to-end correctness of in-place permutation preparation and sequential swap application:
`applyPermutation (preparePermutation σ) v = v ∘ σ`. -/
theorem applyPermutation_preparePermutation_eq_comp (σ : Equiv.Perm (Fin n)) (v : Fin n → α) :
    applyPermutation (preparePermutation σ) v = v ∘ σ := by
  have hfold :
      applyPermutation (preparePermutation σ) v =
        v ∘ permPrefix (preparePermutation σ) n le_rfl := by
    unfold applyPermutation
    refine fin_foldl_induction
      (fun k acc ↦ ∀ hk : k ≤ n, acc = v ∘ permPrefix (preparePermutation σ) k hk)
      _ v (fun _ ↦ rfl) (fun acc i ih hk ↦ ?_) le_rfl
    rw [ih (Nat.le_of_succ_le hk), swapVec_def]; rfl
  rw [hfold]
  have hprefix : permPrefix (preparePermutation σ) n le_rfl = σ :=
    Equiv.ext fun i ↦ (permPrefix_preparePermutation_inv σ n le_rfl).1 i i.isLt
  rw [hprefix]

private lemma permMatrix_mulVec_semiring {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [Semiring R] (σ : Equiv.Perm m) (v : m → R) :
    σ.permMatrix R *ᵥ v = v ∘ σ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Function.comp_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix-vector bridge: in-place permutation application with `preparePermutation σ` equals
multiplication by Mathlib's permutation matrix `σ.permMatrix R`. -/
theorem applyPermutation_preparePermutation_eq_mulVec {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (v : Fin n → R) :
    applyPermutation (preparePermutation σ) v = σ.permMatrix R *ᵥ v := by
  rw [applyPermutation_preparePermutation_eq_comp, permMatrix_mulVec_semiring]

end Permutation

/-! ### Section 2: Unit Lower-Triangular Matrices and Transpose-LU Factorization -/

section UnitLower

variable {m : Type*} {R : Type*}

/-- A square matrix is unit lower triangular if it is lower triangular (`Matrix.IsLowerTriangular`)
and every diagonal entry equals `1`. -/
def IsUnitLowerTriangular [LT m] [Zero R] [One R] (L : Matrix m m R) : Prop :=
  L.IsLowerTriangular ∧ ∀ i, L i i = 1

theorem isUnitLowerTriangular_def [LT m] [Zero R] [One R] (L : Matrix m m R) :
    L.IsUnitLowerTriangular ↔ L.IsLowerTriangular ∧ ∀ i, L i i = 1 :=
  Iff.rfl

theorem IsUnitLowerTriangular.isLowerTriangular [LT m] [Zero R] [One R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) : L.IsLowerTriangular := hL.1

theorem IsUnitLowerTriangular.apply_diag [LT m] [Zero R] [One R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) (i : m) : L i i = 1 := hL.2 i

theorem IsUnitLowerTriangular.apply_of_lt [LT m] [Zero R] [One R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) {i j : m} (hij : i < j) : L i j = 0 :=
  hL.1 hij

/-- The identity matrix is unit lower triangular. -/
@[simp]
theorem isUnitLowerTriangular_one [Preorder m] [DecidableEq m] [Zero R] [One R] :
    (1 : Matrix m m R).IsUnitLowerTriangular :=
  ⟨blockTriangular_one, fun i ↦ by simp⟩

/-- The product of two unit lower-triangular matrices is unit lower triangular. -/
theorem IsUnitLowerTriangular.mul [Fintype m] [LinearOrder m] [NonAssocSemiring R]
    {L₁ L₂ : Matrix m m R} (hL₁ : L₁.IsUnitLowerTriangular) (hL₂ : L₂.IsUnitLowerTriangular) :
    (L₁ * L₂).IsUnitLowerTriangular := by
  refine ⟨hL₁.1.mul hL₂.1, fun i ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hL₁.2 i, hL₂.2 i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hL₂.1 hlt, mul_zero]
    · rw [hL₁.1 hgt, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every unit lower-triangular matrix over a commutative ring has determinant `1`. -/
theorem det_of_isUnitLowerTriangular [Fintype m] [LinearOrder m] [CommRing R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L hL.1]
  exact Finset.prod_eq_one fun i _ ↦ hL.2 i

end UnitLower

section TransposeLU

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*}

/-- A transpose-LU factorization of `B` consists of a permutation `σ`, a unit lower-triangular
matrix `L`, and an upper-triangular matrix `U` such that `Bᵀ = σ.permMatrix R * L * U`. -/
def IsTransposeLU [LT m] [Semiring R] (B : Matrix m m R) (σ : Equiv.Perm m)
    (L U : Matrix m m R) : Prop :=
  L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ Bᵀ = σ.permMatrix R * L * U

theorem isTransposeLU_def [LT m] [Semiring R] (B : Matrix m m R) (σ : Equiv.Perm m)
    (L U : Matrix m m R) :
    B.IsTransposeLU σ L U ↔
      L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ Bᵀ = σ.permMatrix R * L * U :=
  Iff.rfl

theorem IsTransposeLU.isUnitLowerTriangular [LT m] [Semiring R] {B L U : Matrix m m R}
    {σ : Equiv.Perm m} (h : B.IsTransposeLU σ L U) : L.IsUnitLowerTriangular := h.1

theorem IsTransposeLU.isUpperTriangular [LT m] [Semiring R] {B L U : Matrix m m R}
    {σ : Equiv.Perm m} (h : B.IsTransposeLU σ L U) : U.IsUpperTriangular := h.2.1

theorem IsTransposeLU.transpose_eq [LT m] [Semiring R] {B L U : Matrix m m R}
    {σ : Equiv.Perm m} (h : B.IsTransposeLU σ L U) : Bᵀ = σ.permMatrix R * L * U := h.2.2

/-- Transposing a transpose-LU factorization `Bᵀ = P_σ L U` yields `B = Uᵀ Lᵀ P_σᵀ`. -/
theorem IsTransposeLU.eq_mul_transpose [LT m] [CommSemiring R] {B L U : Matrix m m R}
    {σ : Equiv.Perm m} (h : B.IsTransposeLU σ L U) :
    B = Uᵀ * Lᵀ * (σ.permMatrix R)ᵀ := by
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h.2.2

/-- Any finite-order matrix (`B ^ k = 1` with `0 < k`) over a commutative ring has unit
determinant. -/
theorem isUnit_det_of_pow_eq_one [CommRing R] {B : Matrix m m R} {k : ℕ}
    (hk : 0 < k) (hpow : B ^ k = 1) : IsUnit B.det := by
  have hdet : B.det ^ k = 1 := by rw [← Matrix.det_pow, hpow, Matrix.det_one]
  exact (isUnit_pow_iff hk.ne').mp (hdet ▸ isUnit_one)

end TransposeLU

section TransposeLUDet

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

/-- Determinant formula for a transpose-LU factorization:
`B.det = (Equiv.Perm.sign σ : R) * ∏ i, U i i`. -/
theorem IsTransposeLU.det_eq {B L U : Matrix m m R} {σ : Equiv.Perm m}
    (h : B.IsTransposeLU σ L U) :
    B.det = (Equiv.Perm.sign σ : R) * ∏ i, U i i := by
  calc B.det = Bᵀ.det := (Matrix.det_transpose B).symm
    _ = (σ.permMatrix R * L * U).det := by rw [h.2.2]
    _ = (σ.permMatrix R).det * L.det * U.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (Equiv.Perm.sign σ : R) * 1 * ∏ i, U i i := by
          rw [Matrix.det_permutation, det_of_isUnitLowerTriangular h.1,
            Matrix.det_of_isUpperTriangular h.2.1]
    _ = (Equiv.Perm.sign σ : R) * ∏ i, U i i := by rw [mul_one]

/-- Every diagonal pivot of the upper-triangular factor `U` in a transpose-LU factorization of a
finite-order matrix (`B ^ k = 1`, `0 < k`) is a unit. -/
theorem IsTransposeLU.isUnit_diag_of_pow_eq_one {B L U : Matrix m m R} {σ : Equiv.Perm m}
    (h : B.IsTransposeLU σ L U) {k : ℕ} (hk : 0 < k) (hpow : B ^ k = 1) (i : m) :
    IsUnit (U i i) := by
  have hdet : IsUnit B.det := isUnit_det_of_pow_eq_one hk hpow
  rw [h.det_eq] at hdet
  exact (IsUnit.prod_iff.mp (IsUnit.mul_iff.mp hdet).2) i (Finset.mem_univ i)

/-- Every diagonal pivot of `U` in a transpose-LU factorization of a finite-order matrix over a
nontrivial commutative ring (in particular any integral domain) is nonzero. -/
theorem IsTransposeLU.diag_ne_zero_of_pow_eq_one [Nontrivial R] {B L U : Matrix m m R}
    {σ : Equiv.Perm m} (h : B.IsTransposeLU σ L U) {k : ℕ} (hk : 0 < k) (hpow : B ^ k = 1)
    (i : m) : U i i ≠ 0 :=
  (h.isUnit_diag_of_pow_eq_one hk hpow i).ne_zero

end TransposeLUDet

/-! #### Unconditional Existence of Transpose-LU Factorization over Any Field -/

section FieldExistence

private def liftPermZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp
  right_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp

private lemma permMatrix_mul_apply_semiring {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [Semiring R] (σ : Equiv.Perm m) (M : Matrix m m R) (i j : m) :
    (σ.permMatrix R * M) i j = M (σ i) j := by
  change (σ.permMatrix R *ᵥ (fun k ↦ M k j)) i = M (σ i) j
  rw [permMatrix_mulVec_semiring]; rfl

private def borderL {n : ℕ} {R : Type*} [Zero R] [One R]
    (c : Fin n → R) (L' : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (c i') (fun j' ↦ L' i' j') j) i

private def borderU {n : ℕ} {R : Type*} [Zero R]
    (r : Fin (n + 1) → R) (U' : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (r j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U' i' j') j) i

private lemma isUnitLowerTriangular_borderL {n : ℕ} {R : Type*} [Zero R] [One R]
    (c : Fin n → R) {L' : Matrix (Fin n) (Fin n) R} (hL' : L'.IsUnitLowerTriangular) :
    (borderL c L').IsUnitLowerTriangular := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' => simp [borderL]
    | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j' => simpa [borderL] using hL'.1 (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => simp [borderL]
    | succ i' => simpa [borderL] using hL'.2 i'

private lemma isUpperTriangular_borderU {n : ℕ} {R : Type*} [Zero R]
    (r : Fin (n + 1) → R) {U' : Matrix (Fin n) (Fin n) R} (hU' : U'.IsUpperTriangular) :
    (borderU r U').IsUpperTriangular := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i' =>
      cases j using Fin.cases with
      | zero => simp [borderU]
      | succ j' => simpa [borderU] using hU' (Fin.succ_lt_succ_iff.mp hij)

private lemma exists_perm_mul_unitLower_mul_upper {n : ℕ} {K : Type*} [Field K] :
    ∀ A : Matrix (Fin n) (Fin n) K,
      ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) K),
        L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ A = σ.permMatrix K * L * U := by
  induction n with
  | zero =>
      intro A
      refine ⟨1, 1, 1, isUnitLowerTriangular_one, blockTriangular_one, ?_⟩
      ext i; exact i.elim0
  | succ n ih =>
      intro A
      by_cases hcol : ∀ r : Fin (n + 1), A r 0 = 0
      · obtain ⟨σ', L', U', hL', hU', hA'⟩ := ih (A.submatrix Fin.succ Fin.succ)
        refine ⟨liftPermZero σ', borderL (fun _ ↦ 0) L', borderU (A 0) U',
          isUnitLowerTriangular_borderL _ hL', isUpperTriangular_borderU _ hU', ?_⟩
        ext i j
        rw [Matrix.mul_assoc, permMatrix_mul_apply_semiring]
        cases i using Fin.cases with
        | zero =>
            change A 0 j = (borderL (fun _ ↦ 0) L' * borderU (A 0) U') 0 j
            rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [borderL, borderU]
        | succ i' =>
            change A i'.succ j = (borderL (fun _ ↦ 0) L' * borderU (A 0) U') (σ' i').succ j
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            cases j using Fin.cases with
            | zero => simp [borderL, borderU, hcol]
            | succ j' =>
                have h := congrFun (congrFun hA' i') j'
                rw [Matrix.mul_assoc, permMatrix_mul_apply_semiring] at h
                simpa [borderL, borderU, Matrix.mul_apply, Matrix.submatrix_apply] using h
      · push Not at hcol
        obtain ⟨r, hr⟩ := hcol
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 r
        let A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := τ.permMatrix K * A
        have hA₁_00 : A₁ 0 0 ≠ 0 := by simpa [A₁, τ, permMatrix_mul_apply_semiring] using hr
        let ℓ : Fin n → K := fun i' ↦ A₁ i'.succ 0 * (A₁ 0 0)⁻¹
        let S : Matrix (Fin n) (Fin n) K :=
          Matrix.of fun i' j' ↦ A₁ i'.succ j'.succ - ℓ i' * A₁ 0 j'.succ
        obtain ⟨σ', L', U', hL', hU', hS⟩ := ih S
        let L := borderL (fun i' ↦ ℓ (σ'.symm i')) L'
        let U := borderU (A₁ 0) U'
        have hA₁_eq : A₁ = (liftPermZero σ').permMatrix K * (L * U) := by
          ext i j
          rw [permMatrix_mul_apply_semiring]
          cases i using Fin.cases with
          | zero =>
              change A₁ 0 j = (L * U) 0 j
              rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [L, U, borderL, borderU]
          | succ i' =>
              change A₁ i'.succ j = (L * U) (σ' i').succ j
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              cases j using Fin.cases with
              | zero =>
                  simp only [L, U, borderL, borderU, Matrix.of_apply, Fin.cases_succ,
                    Fin.cases_zero, Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero,
                    add_zero, ℓ]
                  exact (inv_mul_cancel_right₀ hA₁_00 (A₁ i'.succ 0)).symm
              | succ j' =>
                  have h := congrFun (congrFun hS i') j'
                  rw [Matrix.mul_assoc, permMatrix_mul_apply_semiring] at h
                  simp only [L, U, borderL, borderU, Matrix.of_apply, Fin.cases_succ,
                    Fin.cases_zero, Equiv.symm_apply_apply]
                  have hsum : (∑ k : Fin n, L' (σ' i') k * U' k j') = S i' j' := by
                    simpa [Matrix.mul_apply] using h.symm
                  rw [hsum]; simp [S]
        refine ⟨liftPermZero σ' * τ, L, U, isUnitLowerTriangular_borderL _ hL',
          isUpperTriangular_borderU _ hU', ?_⟩
        have hττ : τ.permMatrix K * τ.permMatrix K = 1 := by
          rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
        calc A = 1 * A := (Matrix.one_mul A).symm
          _ = τ.permMatrix K * (τ.permMatrix K * A) := by rw [← Matrix.mul_assoc, hττ]
          _ = τ.permMatrix K * ((liftPermZero σ').permMatrix K * (L * U)) := by rw [← hA₁_eq]
          _ = (τ.permMatrix K * (liftPermZero σ').permMatrix K) * (L * U) := by
                rw [Matrix.mul_assoc]
          _ = (liftPermZero σ' * τ).permMatrix K * L * U := by
                rw [← Matrix.permMatrix_mul, Matrix.mul_assoc]

/-- Unconditional existence of a transpose-LU factorization over any field `K`: every square matrix
`B : Matrix (Fin n) (Fin n) K` admits a permutation `σ`, a unit lower-triangular matrix `L`, and an
upper-triangular matrix `U` satisfying `Bᵀ = σ.permMatrix K * L * U`. -/
theorem exists_isTransposeLU {n : ℕ} {K : Type*} [Field K] (B : Matrix (Fin n) (Fin n) K) :
    ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) K), B.IsTransposeLU σ L U :=
  exists_perm_mul_unitLower_mul_upper Bᵀ

end FieldExistence

/-! ### Section 3: Packed Transpose-LU Storage and Two-Pass In-Place Matvec -/

section Pack

variable {m : Type*} [LinearOrder m] {R : Type*}

/-- Pack a unit lower-triangular factor `L` and an upper-triangular factor `U` into a single square
matrix: entries on and above the diagonal (`i ≤ j`) hold `U i j`, and entries strictly below the
diagonal (`j < i`) hold `L i j`. -/
def packTransposeLU (L U : Matrix m m R) : Matrix m m R :=
  Matrix.of fun i j ↦ if i ≤ j then U i j else L i j

theorem packTransposeLU_def (L U : Matrix m m R) :
    packTransposeLU L U = Matrix.of fun i j ↦ if i ≤ j then U i j else L i j := rfl

@[simp, grind =]
theorem packTransposeLU_apply (L U : Matrix m m R) (i j : m) :
    packTransposeLU L U i j = if i ≤ j then U i j else L i j := rfl

theorem packTransposeLU_apply_of_le (L U : Matrix m m R) {i j : m} (hij : i ≤ j) :
    packTransposeLU L U i j = U i j := by simp [packTransposeLU_apply, hij]

theorem packTransposeLU_apply_of_lt (L U : Matrix m m R) {i j : m} (hji : j < i) :
    packTransposeLU L U i j = L i j := by simp [packTransposeLU_apply, not_le.mpr hji]

end Pack

section PackedInPlace

variable {n : ℕ} {R : Type*} [Semiring R]

/-- Forward in-place sweep (`i = 0, ..., n - 1`) updating `v i ← v i + ∑_{j > i} M j i * v j`.
When `M = packTransposeLU L U` with `L` unit lower triangular, this computes `Lᵀ *ᵥ v`. -/
def applyUpperUnitInPlace (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Fin n → R :=
  Fin.foldl n
    (fun w i ↦ Function.update w i (w i + ∑ j ∈ Finset.univ.filter (i < ·), M j i * w j)) v

/-- Explicit coordinate formula for the forward unit-upper in-place sweep. -/
theorem applyUpperUnitInPlace_apply (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) :
    applyUpperUnitInPlace M v i = v i + ∑ j ∈ Finset.univ.filter (i < ·), M j i * v j := by
  have hinv :
      ∀ r : Fin n, applyUpperUnitInPlace M v r =
        if r.val < n then v r + ∑ j ∈ Finset.univ.filter (r < ·), M j r * v j else v r := by
    unfold applyUpperUnitInPlace
    refine fin_foldl_induction
      (fun k w ↦ ∀ r : Fin n,
        w r = if r.val < k then v r + ∑ j ∈ Finset.univ.filter (r < ·), M j r * v j else v r)
      _ v (fun r ↦ by simp) (fun w k ih r ↦ ?_)
    by_cases hrk : r = k
    · subst hrk
      rw [Function.update_self, ih r]
      simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrj : ¬ j.val < r.val := not_lt.mpr (Finset.mem_filter.mp hj).2.le
      simp only [ih j, hrj, ↓reduceIte]
    · rw [Function.update_of_ne hrk, ih r]
      have hne : r.val ≠ k.val := fun h ↦ hrk (Fin.ext h)
      by_cases hlt : r.val < k.val
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
      · have hnot' : ¬ r.val < k.val + 1 := by omega
        simp only [hlt, hnot', ↓reduceIte]
  simpa [i.isLt] using hinv i

/-- On packed transpose-LU storage `packTransposeLU L U` with `L` unit lower triangular, the
forward unit-upper in-place sweep equals `Lᵀ *ᵥ v`. -/
theorem applyUpperUnitInPlace_packTransposeLU {L U : Matrix (Fin n) (Fin n) R}
    (hL : L.IsUnitLowerTriangular) (v : Fin n → R) :
    applyUpperUnitInPlace (packTransposeLU L U) v = Lᵀ *ᵥ v := by
  ext i
  rw [applyUpperUnitInPlace_apply, Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ j : Fin n, Lᵀ i j * v j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ i < j), Lᵀ i j * v j) +
        (∑ j ∈ Finset.univ.filter (i < ·), Lᵀ i j * v j) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·) (fun j ↦ Lᵀ i j * v j)).symm
  rw [hsplit]
  congr 1
  · symm
    rw [Finset.sum_eq_single i]
    · simp [Matrix.transpose_apply, hL.2 i]
    · intro j hj hji
      simp [Matrix.transpose_apply,
        hL.apply_of_lt (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hji)]
    · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩)).elim
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.transpose_apply, packTransposeLU_apply_of_lt L U (Finset.mem_filter.mp hj).2]

/-- Backward in-place sweep (`i = n - 1, ..., 0`) updating `v i ← ∑_{j ≤ i} M j i * v j`.
When `M = packTransposeLU L U` with `U` upper triangular, this computes `Uᵀ *ᵥ v`. -/
def applyLowerInPlace (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Fin n → R :=
  Fin.foldr n
    (fun i w ↦ Function.update w i (∑ j ∈ Finset.univ.filter (· ≤ i), M j i * w j)) v

/-- Explicit coordinate formula for the backward lower-triangular in-place sweep. -/
theorem applyLowerInPlace_apply (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) :
    applyLowerInPlace M v i = ∑ j ∈ Finset.univ.filter (· ≤ i), M j i * v j := by
  have hinv :
      ∀ r : Fin n, applyLowerInPlace M v r =
        if 0 ≤ r.val then ∑ j ∈ Finset.univ.filter (· ≤ r), M j r * v j else v r := by
    unfold applyLowerInPlace
    refine fin_foldr_induction (n := n)
      (fun k w ↦ ∀ r : Fin n,
        w r = if k ≤ r.val then ∑ j ∈ Finset.univ.filter (· ≤ r), M j r * v j else v r)
      _ v (fun r ↦ by simp [not_le.mpr r.isLt]) (fun k w ih r ↦ ?_)
    by_cases hrk : r = k
    · subst hrk
      rw [Function.update_self]
      simp only [le_refl, ↓reduceIte]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot : ¬ r.val + 1 ≤ j.val := by
        have hle : j.val ≤ r.val := (Finset.mem_filter.mp hj).2; omega
      simp only [ih j, hnot, ↓reduceIte]
    · rw [Function.update_of_ne hrk, ih r]
      have hne : r.val ≠ k.val := fun h ↦ hrk (Fin.ext h)
      by_cases hle : k.val + 1 ≤ r.val
      · simp only [hle, Nat.le_of_succ_le hle, ↓reduceIte]
      · have hnot' : ¬ k.val ≤ r.val := by omega
        simp only [hle, hnot', ↓reduceIte]
  simpa using hinv i

/-- On packed transpose-LU storage `packTransposeLU L U` with `U` upper triangular, the backward
lower-triangular in-place sweep equals `Uᵀ *ᵥ v`. -/
theorem applyLowerInPlace_packTransposeLU {L U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperTriangular) (v : Fin n → R) :
    applyLowerInPlace (packTransposeLU L U) v = Uᵀ *ᵥ v := by
  ext i
  rw [applyLowerInPlace_apply, Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ j : Fin n, Uᵀ i j * v j) =
        (∑ j ∈ Finset.univ.filter (· ≤ i), Uᵀ i j * v j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j ≤ i), Uᵀ i j * v j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i) (fun j ↦ Uᵀ i j * v j)).symm
  rw [hsplit]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j ≤ i), Uᵀ i j * v j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [Matrix.transpose_apply, hU (not_le.mp (Finset.mem_filter.mp hj).2)]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Matrix.transpose_apply, packTransposeLU_apply_of_le L U (Finset.mem_filter.mp hj).2]

/-- Combined in-place matrix-vector multiplication: apply the swap schedule `p`, then the forward
unit-upper sweep, then the backward lower sweep on the packed matrix `M`. -/
def applyMatrixInPlace (M : Matrix (Fin n) (Fin n) R) (p : Fin n → Fin n) (v : Fin n → R) :
    Fin n → R :=
  applyLowerInPlace M (applyUpperUnitInPlace M (applyPermutation p v))

theorem applyMatrixInPlace_def (M : Matrix (Fin n) (Fin n) R) (p : Fin n → Fin n) (v : Fin n → R) :
    applyMatrixInPlace M p v =
      applyLowerInPlace M (applyUpperUnitInPlace M (applyPermutation p v)) := rfl

end PackedInPlace

/-- End-to-end exactness of in-place transpose-LU matrix-vector multiplication: if
`B.IsTransposeLU σ L U` (so `B = Uᵀ * Lᵀ * (σ.permMatrix R)ᵀ`), then applying `applyMatrixInPlace`
with `packTransposeLU L U` and `preparePermutation σ⁻¹` computes `B *ᵥ v` exactly. -/
theorem IsTransposeLU.applyMatrixInPlace_eq_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    {B L U : Matrix (Fin n) (Fin n) R} {σ : Equiv.Perm (Fin n)}
    (h : B.IsTransposeLU σ L U) (v : Fin n → R) :
    applyMatrixInPlace (packTransposeLU L U) (preparePermutation σ⁻¹) v = B *ᵥ v := by
  rw [applyMatrixInPlace_def,
    applyPermutation_preparePermutation_eq_mulVec (R := R),
    applyUpperUnitInPlace_packTransposeLU h.isUnitLowerTriangular,
    applyLowerInPlace_packTransposeLU h.isUpperTriangular,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_permMatrix,
    ← h.eq_mul_transpose]

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Concrete `Fin 2` order-3 witness over `ℤ`: `B = [[-1, -1], [1, 0]]` satisfies `B ^ 3 = 1`,
admits an explicit `IsTransposeLU` factorization with identity permutation and unit pivots, and
exact in-place matrix-vector multiplication. -/
theorem exists_isTransposeLU_orderThree_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then -1 else if j = 0 then 1 else 0
    B ^ 3 = 1 ∧
      ∃ (L U : Matrix (Fin 2) (Fin 2) ℤ),
        B.IsTransposeLU 1 L U ∧ (∀ i, IsUnit (U i i)) ∧
        ∀ v : Fin 2 → ℤ,
          applyMatrixInPlace (packTransposeLU L U) (preparePermutation (1 : Equiv.Perm (Fin 2))⁻¹)
            v = B *ᵥ v := by
  intro B
  let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  let U : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else if j = 0 then 0 else -1
  have hpow : B ^ 3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  have hL : L.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [L]⟩
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij' ⊢
  have hU : U.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢
  have hfac : Bᵀ = (1 : Equiv.Perm (Fin 2)).permMatrix ℤ * L * U := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, L, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hLU : B.IsTransposeLU 1 L U := ⟨hL, hU, hfac⟩
  exact ⟨hpow, L, U, hLU, hLU.isUnit_diag_of_pow_eq_one (by decide : 0 < 3) hpow,
    hLU.applyMatrixInPlace_eq_mulVec⟩

/-- Concrete `Fin 2` pivoted witness over `ℤ`: `B = [[0, 1], [1, 1]]` admits a transpose-LU
factorization with `σ = Equiv.swap 0 1`, `L = 1`, and `U = [[1, 1], [0, 1]]`, with exact in-place
matrix-vector multiplication. -/
theorem exists_isTransposeLU_swap_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      B.IsTransposeLU σ 1 U ∧
      ∀ v : Fin 2 → ℤ,
        applyMatrixInPlace (packTransposeLU 1 U) (preparePermutation σ⁻¹) v = B *ᵥ v := by
  intro B σ
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
  have hU : U.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢
  have hfac : Bᵀ = σ.permMatrix ℤ * 1 * U := by
    ext i j; rw [Matrix.mul_one, permMatrix_mul_apply_semiring]
    fin_cases i <;> fin_cases j <;> simp [B, U, σ]
  have hLU : B.IsTransposeLU σ 1 U := ⟨isUnitLowerTriangular_one, hU, hfac⟩
  exact ⟨U, hLU, hLU.applyMatrixInPlace_eq_mulVec⟩

/-- Negative witness on `Fin 2` over `ℤ`: an upper-triangular matrix with a nonzero `(0, 1)` entry
is not unit lower triangular. -/
theorem not_isUnitLowerTriangular_upper_fin_two :
    ¬ (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (0 : ℤ) else 1).IsUnitLowerTriangular := by
  intro h; have hzero := h.apply_of_lt (by decide : (0 : Fin 2) < 1); simp at hzero

/-- Negative witness on `Fin 2` over `ℤ`: a non-upper-triangular factor `U` with `U 1 0 = 1`
violates `IsTransposeLU` for every `B`, `σ`, and `L`. -/
theorem not_isTransposeLU_of_not_isUpperTriangular_fin_two
    (B L : Matrix (Fin 2) (Fin 2) ℤ) (σ : Equiv.Perm (Fin 2)) :
    ¬ B.IsTransposeLU σ L
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (0 : ℤ) else 1) := by
  intro h; have hzero := h.isUpperTriangular (by decide : (0 : Fin 2) < 1); simp at hzero

/-- Negative pivoting witness on `Fin 2` over `ℤ`: the swap matrix `S = [[0, 1], [1, 0]]` requires
a nontrivial permutation and admits no transpose-LU factorization with `σ = 1`. -/
theorem not_exists_isTransposeLU_one_swapMatrix_fin_two :
    let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
    ¬ ∃ L U : Matrix (Fin 2) (Fin 2) ℤ, S.IsTransposeLU 1 L U := by
  intro S ⟨L, U, hLU⟩
  have h01 : (0 : Fin 2) < 1 := by decide
  have hL00 : L 0 0 = 1 := hLU.1.2 0
  have hL01 : L 0 1 = 0 := hLU.1.1 h01
  have hU10 : U 1 0 = 0 := hLU.2.1 h01
  have h00 := congrFun (congrFun hLU.2.2 0) 0
  have h10 := congrFun (congrFun hLU.2.2 1) 0
  simp only [Matrix.permMatrix_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    S, Matrix.of_apply, ↓reduceIte, hL00, hL01, hU10, one_mul, add_zero, mul_zero] at h00 h10
  have hU00 : U 0 0 = 0 := h00.symm
  rw [hU00, mul_zero] at h10
  norm_num at h10

end Witnesses

end Matrix
