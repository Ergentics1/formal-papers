module

public import PaperLib.Algebra.KTheory.Determinant.Basic

/-!
# Algebraic `K₁`: Block-Diagonal Maps, Permutations, and Determinant Splitting

Building on `PaperLib.Algebra.KTheory.Determinant.Basic`, this module establishes structural
identities and explicit calculations on `TauCeti.AlgebraicK1` and
`PaperLib.Algebra.KTheory.ReducedK1`:

* block-diagonal multiplication (`TauCeti.blockDiagGL`, `TauCeti.AlgebraicK1.mk_blockDiagGL`),
  permutation matrix classes (`TauCeti.permMatrixGL`, `TauCeti.AlgebraicK1.mk_permMatrixGL`,
  `TauCeti.ReducedK1.mk_permMatrixGL_eq_one`), and triviality of inner ring automorphisms
  (`TauCeti.AlgebraicK1.map_eq_id_of_conj`, `TauCeti.ReducedK1.map_eq_id_of_conj`);
* over any commutative ring `C`, injectivity of `TauCeti.AlgebraicK1.ofUnits C`, surjectivity of
  `PaperLib.Algebra.KTheory.AlgebraicK1.det C`, and the canonical determinant splitting isomorphism
  `TauCeti.AlgebraicK1.detProdSpecialK1Equiv : K₁(C) ≃* Cˣ × SK₁(C)`;
* explicit calculations over `ℤ` and fields (`TauCeti.mem_elementarySubgroup_int_of_det_eq_one`,
  `TauCeti.mem_elementarySubgroup_of_field_of_det_eq_one`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.detEquivInt`, `TauCeti.AlgebraicK1.detEquivOfField`,
  `TauCeti.instSubsingletonReducedK1Int`, `TauCeti.instNontrivialReducedK1Rat`).

## Main declarations

* `TauCeti.blockDiagGL`, `TauCeti.AlgebraicK1.mk_blockDiagGL`: block-diagonal sum multiplies
  classes in `K₁`.
* `TauCeti.permMatrixGL`, `TauCeti.AlgebraicK1.mk_permMatrixGL`,
  `TauCeti.ReducedK1.mk_permMatrixGL_eq_one`: classes of permutation matrices in `K₁` and
  `K̃₁`.
* `TauCeti.AlgebraicK1.map_eq_id_of_conj`, `TauCeti.ReducedK1.map_eq_id_of_conj`: inner
  automorphisms act trivially on `K₁` and `K̃₁`.
* `TauCeti.AlgebraicK1.detProdSpecialK1Equiv`, `PaperLib.Algebra.KTheory.AlgebraicK1.detEquivInt`,
  `TauCeti.AlgebraicK1.detEquivOfField`: determinant splitting and isomorphisms over `ℤ` and
  fields.
-/

public section

noncomputable section

open Matrix
open PaperLib.Algebra.KTheory (ReducedK1 SpecialK1 glOfUnits mem_specialK1_iff)

namespace TauCeti

/-! ## Block-diagonal matrices, permutation matrices, and inner automorphisms -/

section BlockPermInner

private lemma units_map_neg_one {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    Units.map f.toMonoidHom (-1 : Rˣ) = (-1 : Sˣ) := by
  ext
  simp

/-- The block-diagonal matrix `diag(A, B) ∈ GL (Fin (m + n)) R` formed from `A ∈ GL (Fin m) R`
and `B ∈ GL (Fin n) R`. -/
def blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    GL (Fin (m + n)) R :=
  finSumFinEquiv.reindexGL R (fromBlocksGL (A, B))

/-- `blockDiagGL A B` reindexes `fromBlocksGL (A, B)` along `finSumFinEquiv`. -/
theorem blockDiagGL_def {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    blockDiagGL A B = finSumFinEquiv.reindexGL R (fromBlocksGL (A, B)) := by
  rfl

/-- The matrix underlying `blockDiagGL A B` is `fromBlocks A 0 0 B` reindexed along
`finSumFinEquiv`. -/
@[simp]
theorem coe_blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    (blockDiagGL A B : Matrix (Fin (m + n)) (Fin (m + n)) R) =
      (fromBlocks (A : Matrix (Fin m) (Fin m) R) 0 0 (B : Matrix (Fin n) (Fin n) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [blockDiagGL_def, Equiv.coe_reindexGL, coe_fromBlocksGL]

private lemma mk_reindexGL {R : Type*} [Ring R] {k n : ℕ} (e : Fin k ≃ Fin n)
    (g : GL (Fin k) R) :
    AlgebraicK1.mk R n (e.reindexGL R g) = AlgebraicK1.mk R k g := by
  have hkn : k = n := by simpa using Fintype.card_congr e
  subst hkn
  rw [← permutationGL_mul_mul_inv e g, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel,
    one_mul]

private lemma reindexGL_sumComm_fromBlocksGL_one_right {m n : ℕ} {R : Type*} [Ring R]
    (B : GL (Fin n) R) :
    (Equiv.sumComm (Fin n) (Fin m)).reindexGL R (fromBlocksGL (B, (1 : GL (Fin m) R))) =
      fromBlocksGL ((1 : GL (Fin m) R), B) := by
  ext (i | i) (j | j) <;> simp [Equiv.coe_reindexGL, coe_fromBlocksGL]

/-- In `AlgebraicK1 R`, the class of a block-diagonal matrix `diag(A, B)` equals the product of
the classes `[A]` and `[B]`. -/
@[simp]
theorem AlgebraicK1.mk_blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R)
    (B : GL (Fin n) R) :
    AlgebraicK1.mk R (m + n) (blockDiagGL A B) = AlgebraicK1.mk R m A * AlgebraicK1.mk R n B := by
  have hsplit : (A, B) = (A, (1 : GL (Fin n) R)) * ((1 : GL (Fin m) R), B) := by
    ext <;> simp
  rw [blockDiagGL_def, hsplit, map_mul, map_mul, map_mul,
    ← stabilizeGL_eq_reindexGL_fromBlocksGL m n A, AlgebraicK1.mk_stabilizeGL]
  congr 1
  rw [← reindexGL_sumComm_fromBlocksGL_one_right B]
  let e : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have he :
      finSumFinEquiv.reindexGL R
          ((Equiv.sumComm (Fin n) (Fin m)).reindexGL R (fromBlocksGL (B, (1 : GL (Fin m) R)))) =
        e.reindexGL R (stabilizeGL R (Nat.le_add_right n m) B) := by
    rw [stabilizeGL_eq_reindexGL_fromBlocksGL]
    simp only [e, ← Equiv.reindexGL_trans_reindexGL, MulEquiv.trans_apply,
      Equiv.reindexGL_symm_apply_reindexGL]
  rw [he, mk_reindexGL, AlgebraicK1.mk_stabilizeGL]

/-- Elementary matrices map to `1` in `AlgebraicK1 R`. -/
theorem AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup {R : Type*} [Ring R] {n : ℕ}
    {u : GL (Fin n) R} (hu : u ∈ elementarySubgroup (Fin n) R) :
    AlgebraicK1.mk R n u = 1 :=
  AlgebraicK1.mk_eq_one_iff.mpr ⟨n, le_rfl, by rwa [stabilizeGL_refl, MonoidHom.id_apply]⟩

/-- Every elementary transvection maps to `1` in `AlgebraicK1 R`. -/
@[simp, grind =]
theorem AlgebraicK1.mk_transvectionUnit {R : Type*} [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (r : R) :
    AlgebraicK1.mk R n (transvectionUnit hij r) = 1 :=
  AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup (transvectionUnit_mem_elementarySubgroup hij r)

/-- The permutation-matrix group homomorphism `Equiv.Perm (Fin n) →* GL (Fin n) R` sending `σ` to
the matrix with `(i, j)`-entry `δ_{i, σ j}`, satisfying `P_{σ * τ} = P_σ * P_τ`. -/
def permMatrixGL (R : Type*) [Ring R] (n : ℕ) : Equiv.Perm (Fin n) →* GL (Fin n) R :=
  permutationGL (k := R) (ι := Fin n)

/-- `permMatrixGL R n` is `TauCeti.permutationGL` on `Fin n`. -/
theorem permMatrixGL_def (R : Type*) [Ring R] (n : ℕ) :
    permMatrixGL R n = permutationGL (k := R) (ι := Fin n) := by
  rfl

/-- The `(i, j)`-entry of `permMatrixGL R n σ` is `1` when `i = σ j` and `0` otherwise. -/
@[simp, grind =]
theorem permMatrixGL_apply (R : Type*) [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permMatrixGL R n σ : Matrix (Fin n) (Fin n) R) i j = if i = σ j then 1 else 0 := by
  rw [permMatrixGL_def]
  have h := coe_mul_permutationGL_apply (k := R) (1 : GL (Fin n) R) σ i j
  rw [one_mul] at h
  exact h.trans Matrix.one_apply

private lemma mul_left_one_add_single_apply {R : Type*} [Ring R] {n : ℕ} (p q : Fin n) (c : R)
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    ((1 + single p q c) * M) a b = M a b + if a = p then c * M q b else 0 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply]
  by_cases hap : a = p
  · subst hap
    rw [ite_eq_left rfl, Finset.sum_eq_single q]
    · simp
    · intro k _ hkq
      rw [single_apply_of_col_ne _ _ hkq.symm, zero_mul]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · rw [ite_eq_right hap]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [single_apply_of_row_ne (Ne.symm hap), zero_mul]

private lemma permMatrixGL_swap_decomp {R : Type*} [Ring R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    transvectionUnit hij (-1 : R) * transvectionUnit hij.symm (1 : R) *
        transvectionUnit hij (-1 : R) * diagGL (Pi.mulSingle j (-1 : Rˣ)) =
      permMatrixGL R n (Equiv.swap i j) := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, diagGL_coe, permMatrixGL_apply]
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp_rw [mul_left_one_add_single_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals
    subst_vars
    simp_all [Matrix.diagonal_apply, Pi.mulSingle_apply, Equiv.swap_apply_def, eq_comm]

private lemma mk_diagGL_mulSingle_neg_one {R : Type*} [Ring R] {n : ℕ} (j : Fin n) :
    AlgebraicK1.mk R n (diagGL (Pi.mulSingle j (-1 : Rˣ))) = AlgebraicK1.ofUnits R (-1) := by
  have hn : 1 ≤ n := j.pos
  let j₀ : Fin n := ⟨0, j.pos⟩
  have hconj :
      permutationGL (k := R) (Equiv.swap j₀ j) * diagGL (Pi.mulSingle j₀ (-1 : Rˣ)) *
          (permutationGL (k := R) (Equiv.swap j₀ j))⁻¹ =
        diagGL (Pi.mulSingle j (-1 : Rˣ)) := by
    rw [permutationGL_mul_diagGL_mul_inv]
    congr 1
    funext k
    by_cases hkj : k = j <;> by_cases hkj₀ : k = j₀
    all_goals
      subst_vars
      simp_all [Pi.mulSingle_apply, Equiv.swap_apply_def, eq_comm]
  have hstab :
      diagGL (Pi.mulSingle j₀ (-1 : Rˣ)) = stabilizeGL R hn (glOfUnits R (-1)) := by
    ext a b
    rw [diagGL_apply, coe_stabilizeGL_apply]
    by_cases ha : (a : ℕ) < 1 <;> by_cases hb : (b : ℕ) < 1
    · have ha0 : a = j₀ := Fin.ext (Nat.lt_one_iff.mp ha)
      have hb0 : b = j₀ := Fin.ext (Nat.lt_one_iff.mp hb)
      subst ha0 hb0
      simp [ha]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hb, hab]
    · have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      simp [ha, hb, hab]
    · simp only [ha, hb, and_self, ↓reduceDIte, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have haj₀ : a ≠ j₀ := fun h ↦ ha (by simp [h, j₀])
        simp [Pi.mulSingle_eq_of_ne haj₀]
      · simp [hab]
  rw [← hconj, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, hstab,
    AlgebraicK1.mk_stabilizeGL, PaperLib.Algebra.KTheory.AlgebraicK1.ofUnits_def,
    MonoidHom.comp_apply]

/-- The class of a permutation matrix `P_σ ∈ GL (Fin n) R` in `AlgebraicK1 R` equals the `1 × 1`
stabilization of the sign `sgn(σ) ∈ {±1}`. -/
theorem AlgebraicK1.mk_permMatrixGL (R : Type*) [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    AlgebraicK1.mk R n (permMatrixGL R n σ) =
      AlgebraicK1.ofUnits R (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ i j hij ih =>
    rw [map_mul, map_mul, ih, map_mul, map_mul, map_mul]
    congr 1
    rw [← permMatrixGL_swap_decomp hij, map_mul, map_mul, map_mul,
      AlgebraicK1.mk_transvectionUnit, AlgebraicK1.mk_transvectionUnit,
      one_mul, one_mul, one_mul, mk_diagGL_mulSingle_neg_one,
      Equiv.Perm.sign_swap hij, units_map_neg_one]

/-- Every permutation matrix represents the trivial class in `ReducedK1 R`. -/
@[simp]
theorem ReducedK1.mk_permMatrixGL_eq_one (R : Type*) [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    PaperLib.Algebra.KTheory.ReducedK1.mk R (AlgebraicK1.mk R n (permMatrixGL R n σ)) = 1 := by
  rw [AlgebraicK1.mk_permMatrixGL]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · rw [h, units_map_neg_one, PaperLib.Algebra.KTheory.ReducedK1.mk_ofUnits_neg_one]

/-- Every inner automorphism `r ↦ u * r * u⁻¹` of `R` induces the identity on
`AlgebraicK1 R`. -/
theorem AlgebraicK1.map_eq_id_of_conj {R : Type*} [Ring R] (f : R →+* R) (u : Rˣ)
    (hf : ∀ r, f r = (u : R) * r * ↑u⁻¹) :
    AlgebraicK1.map f = MonoidHom.id (AlgebraicK1 R) := by
  refine AlgebraicK1.hom_ext fun n ↦ MonoidHom.ext fun A ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, AlgebraicK1.map_mk]
  have hconj :
      Units.map (f.mapMatrix (m := Fin n)).toMonoidHom A =
        Matrix.GeneralLinearGroup.scalar (Fin n) u * A *
          (Matrix.GeneralLinearGroup.scalar (Fin n) u)⁻¹ := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [Units.val_mul, Units.val_mul, ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin n)) u,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.scalar_apply, hf]
  rw [hconj, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

/-- Every inner automorphism `r ↦ u * r * u⁻¹` of `R` induces the identity on `ReducedK1 R`. -/
theorem ReducedK1.map_eq_id_of_conj {R : Type*} [Ring R] (f : R →+* R) (u : Rˣ)
    (hf : ∀ r, f r = (u : R) * r * ↑u⁻¹) :
    PaperLib.Algebra.KTheory.ReducedK1.map f = MonoidHom.id (ReducedK1 R) := by
  refine PaperLib.Algebra.KTheory.ReducedK1.hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp [AlgebraicK1.map_eq_id_of_conj f u hf]

end BlockPermInner

/-! ## Determinant splitting and calculations over `ℤ` and fields -/

section DetSplittingAndEuclidean

/-- Over a commutative ring `C`, the `1 × 1` unit stabilization `AlgebraicK1.ofUnits C` is
injective, split by `PaperLib.Algebra.KTheory.AlgebraicK1.det C`. -/
theorem AlgebraicK1.ofUnits_injective (C : Type*) [CommRing C] :
    Function.Injective (AlgebraicK1.ofUnits C) :=
  Function.LeftInverse.injective (PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits C)

/-- Twisting any class `x ∈ K₁(C)` by the inverse of `j₁(det_C x)` produces an element of
`SpecialK1 C`. -/
theorem AlgebraicK1.mul_inv_ofUnits_det_mem_specialK1 {C : Type*} [CommRing C]
    (x : AlgebraicK1 C) :
    x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹ ∈
      SpecialK1 C := by
  rw [mem_specialK1_iff, map_mul, map_inv, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
    mul_inv_cancel]

/-- The canonical determinant splitting `K₁(C) ≃* Cˣ × SK₁(C)` over a commutative ring `C`,
sending `x` to `(det_C x, x · j₁(det_C x)⁻¹)` with inverse `(u, s) ↦ j₁(u) · s`. -/
def AlgebraicK1.detProdSpecialK1Equiv (C : Type*) [CommRing C] :
    AlgebraicK1 C ≃* Cˣ × SpecialK1 C where
  toFun x :=
    (PaperLib.Algebra.KTheory.AlgebraicK1.det C x,
      ⟨x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹,
        AlgebraicK1.mul_inv_ofUnits_det_mem_specialK1 x⟩)
  invFun p := AlgebraicK1.ofUnits C p.1 * p.2.1
  left_inv x := by
    dsimp only
    rw [mul_comm (AlgebraicK1.ofUnits C _), inv_mul_cancel_right]
  right_inv p := by
    rcases p with ⟨u, s, hs⟩
    have hdet :
        PaperLib.Algebra.KTheory.AlgebraicK1.det C (AlgebraicK1.ofUnits C u * s) = u := by
      rw [map_mul, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, mem_specialK1_iff.mp hs,
        mul_one]
    refine Prod.ext hdet (Subtype.ext ?_)
    dsimp only
    rw [hdet, mul_right_comm, mul_inv_cancel, one_mul]
  map_mul' x y := by
    refine Prod.ext (map_mul (PaperLib.Algebra.KTheory.AlgebraicK1.det C) x y) (Subtype.ext ?_)
    dsimp only [ Prod.snd_mul, Subgroup.coe_mul ]
    rw [map_mul, map_mul, _root_.mul_inv_rev,
      mul_comm (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C y))⁻¹,
      mul_mul_mul_comm]

/-- Forward formula for `AlgebraicK1.detProdSpecialK1Equiv C`. -/
@[simp]
theorem AlgebraicK1.detProdSpecialK1Equiv_apply (C : Type*) [CommRing C] (x : AlgebraicK1 C) :
    AlgebraicK1.detProdSpecialK1Equiv C x =
      (PaperLib.Algebra.KTheory.AlgebraicK1.det C x,
        ⟨x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹,
          AlgebraicK1.mul_inv_ofUnits_det_mem_specialK1 x⟩) := by
  rfl

/-- Inverse formula for `AlgebraicK1.detProdSpecialK1Equiv C`. -/
@[simp]
theorem AlgebraicK1.detProdSpecialK1Equiv_symm_apply (C : Type*) [CommRing C]
    (p : Cˣ × SpecialK1 C) :
    (AlgebraicK1.detProdSpecialK1Equiv C).symm p = AlgebraicK1.ofUnits C p.1 * p.2.1 := by
  rfl

private lemma mem_elementarySubgroup_of_closure_transvection_eq_top {C : Type*} [CommRing C]
    {n : ℕ}
    (htop :
      Subgroup.closure
          (Set.range
            (Matrix.TransvectionStruct.toSpecialLinearGroup :
              Matrix.TransvectionStruct (Fin n) C → Matrix.SpecialLinearGroup (Fin n) C)) =
        ⊤)
    {A : GL (Fin n) C} (hA : Matrix.GeneralLinearGroup.det A = 1) :
    A ∈ elementarySubgroup (Fin n) C := by
  have hle :
      (Subgroup.closure
          (Set.range
            (Matrix.TransvectionStruct.toSpecialLinearGroup :
              Matrix.TransvectionStruct (Fin n) C → Matrix.SpecialLinearGroup (Fin n) C))).map
        Matrix.SpecialLinearGroup.toGL ≤
        elementarySubgroup (Fin n) C := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap,
      Matrix.TransvectionStruct.toSpecialLinearGroup_mk, toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup hij c
  let s : Matrix.SpecialLinearGroup (Fin n) C :=
    ⟨(A : Matrix (Fin n) (Fin n) C), by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, hA, Units.val_one]⟩
  have hs : s ∈ (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) C)) := Subgroup.mem_top s
  rw [← htop] at hs
  exact hle ⟨s, hs, Units.ext rfl⟩

/-- Every matrix `A ∈ GL (Fin n) ℤ` of determinant `1` belongs to the elementary subgroup
`elementarySubgroup (Fin n) ℤ`. -/
theorem mem_elementarySubgroup_int_of_det_eq_one {n : ℕ} {A : GL (Fin n) ℤ}
    (hA : Matrix.GeneralLinearGroup.det A = 1) :
    A ∈ elementarySubgroup (Fin n) ℤ :=
  mem_elementarySubgroup_of_closure_transvection_eq_top
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top hA

/-- Over any field `F`, every matrix `A ∈ GL (Fin n) F` of determinant `1` belongs to the
elementary subgroup `elementarySubgroup (Fin n) F`. -/
theorem mem_elementarySubgroup_of_field_of_det_eq_one {F : Type*} [Field F] {n : ℕ}
    {A : GL (Fin n) F} (hA : Matrix.GeneralLinearGroup.det A = 1) :
    A ∈ elementarySubgroup (Fin n) F :=
  mem_elementarySubgroup_of_closure_transvection_eq_top
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field hA

private lemma subsingleton_specialK1_of_det_eq_one_mem_elementary {C : Type*} [CommRing C]
    (hC : ∀ (n : ℕ) (A : GL (Fin n) C),
      Matrix.GeneralLinearGroup.det A = 1 → A ∈ elementarySubgroup (Fin n) C) :
    Subsingleton (SpecialK1 C) := by
  refine subsingleton_of_forall_eq 1 fun ⟨x, hx⟩ ↦ Subtype.ext ?_
  obtain ⟨n, A, rfl⟩ := AlgebraicK1.exists_mk x
  have hdet : Matrix.GeneralLinearGroup.det A = 1 := by
    simpa only [mem_specialK1_iff, PaperLib.Algebra.KTheory.AlgebraicK1.det_mk] using hx
  exact AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup (hC n A hdet)

/-- The special `K₁`-group of `ℤ` is trivial: `SK₁(ℤ) = 1`. -/
instance instSubsingletonSpecialK1Int : Subsingleton (SpecialK1 ℤ) :=
  subsingleton_specialK1_of_det_eq_one_mem_elementary fun _ _ ↦
    mem_elementarySubgroup_int_of_det_eq_one

/-- Over any field `F`, the special `K₁`-group vanishes: `SK₁(F) = 1`. -/
instance instSubsingletonSpecialK1OfField (F : Type*) [Field F] : Subsingleton (SpecialK1 F) :=
  subsingleton_specialK1_of_det_eq_one_mem_elementary fun _ _ ↦
    mem_elementarySubgroup_of_field_of_det_eq_one

private def detEquivOfSubsingletonSpecialK1 (C : Type*) [CommRing C] [Subsingleton (SpecialK1 C)] :
    AlgebraicK1 C ≃* Cˣ where
  toFun := PaperLib.Algebra.KTheory.AlgebraicK1.det C
  invFun := AlgebraicK1.ofUnits C
  left_inv x := by
    have h1 :
        (⟨x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹,
            AlgebraicK1.mul_inv_ofUnits_det_mem_specialK1 x⟩ : SpecialK1 C) = 1 :=
      Subsingleton.elim _ 1
    exact (mul_inv_eq_one.mp (congrArg Subtype.val h1)).symm
  right_inv := PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits C
  map_mul' := map_mul (PaperLib.Algebra.KTheory.AlgebraicK1.det C)

/-- Over any field `F`, the stabilized determinant induces a group isomorphism `K₁(F) ≃* Fˣ`,
with inverse `AlgebraicK1.ofUnits F`. -/
def AlgebraicK1.detEquivOfField (F : Type*) [Field F] : AlgebraicK1 F ≃* Fˣ :=
  detEquivOfSubsingletonSpecialK1 F

/-- `AlgebraicK1.detEquivOfField F` evaluates as `PaperLib.Algebra.KTheory.AlgebraicK1.det F`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfField_apply (F : Type*) [Field F] (x : AlgebraicK1 F) :
    AlgebraicK1.detEquivOfField F x = PaperLib.Algebra.KTheory.AlgebraicK1.det F x := by
  rfl

/-- The inverse of `AlgebraicK1.detEquivOfField F` is `AlgebraicK1.ofUnits F`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfField_symm_apply (F : Type*) [Field F] (u : Fˣ) :
    (AlgebraicK1.detEquivOfField F).symm u = AlgebraicK1.ofUnits F u := by
  rfl

end DetSplittingAndEuclidean

end TauCeti

namespace PaperLib.Algebra.KTheory

/-- Over a commutative ring `C`, the stabilized determinant
`PaperLib.Algebra.KTheory.AlgebraicK1.det C` is surjective. -/
theorem AlgebraicK1.det_surjective (C : Type*) [CommRing C] :
    Function.Surjective (AlgebraicK1.det C) :=
  Function.RightInverse.surjective (AlgebraicK1.det_ofUnits C)

/-- The stabilized determinant induces a group isomorphism `K₁(ℤ) ≃* ℤˣ`, with inverse
`TauCeti.AlgebraicK1.ofUnits ℤ`. -/
def AlgebraicK1.detEquivInt : TauCeti.AlgebraicK1 ℤ ≃* ℤˣ :=
  TauCeti.detEquivOfSubsingletonSpecialK1 ℤ

/-- `AlgebraicK1.detEquivInt` evaluates as `PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivInt_apply (x : TauCeti.AlgebraicK1 ℤ) :
    AlgebraicK1.detEquivInt x = AlgebraicK1.det ℤ x := by
  rfl

/-- The inverse of `AlgebraicK1.detEquivInt` is `TauCeti.AlgebraicK1.ofUnits ℤ`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivInt_symm_apply (u : ℤˣ) :
    AlgebraicK1.detEquivInt.symm u = TauCeti.AlgebraicK1.ofUnits ℤ u := by
  rfl

end PaperLib.Algebra.KTheory

namespace TauCeti

section ReducedK1Calculations

/-- The reduced `K₁`-group of `ℤ` vanishes: `K̃₁(ℤ) = 1`. -/
instance instSubsingletonReducedK1Int : Subsingleton (ReducedK1 ℤ) := by
  refine subsingleton_of_forall_eq 1 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := PaperLib.Algebra.KTheory.ReducedK1.mk_surjective ℤ y
  have hx : x = AlgebraicK1.ofUnits ℤ (PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ x) := by
    simpa using (PaperLib.Algebra.KTheory.AlgebraicK1.detEquivInt.symm_apply_apply x).symm
  rw [hx]
  rcases Int.units_eq_one_or (PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ x) with h | h <;>
    simp [h]

/-- The reduced `K₁`-group of `ℚ` is nontrivial, witnessed by the class of `2 ∈ ℚˣ`. -/
instance instNontrivialReducedK1Rat : Nontrivial (ReducedK1 ℚ) := by
  refine ⟨⟨1,
    PaperLib.Algebra.KTheory.ReducedK1.mk ℚ (AlgebraicK1.ofUnits ℚ (Units.mk0 2 (by norm_num))),
    ?_⟩⟩
  intro h
  obtain ⟨k, hk⟩ :=
    Subgroup.mem_zpowers_iff.mp (PaperLib.Algebra.KTheory.ReducedK1.mk_eq_one_iff.mp h.symm)
  have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det ℚ) hk
  rw [map_zpow, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
    PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits] at hdet
  have hsq : (Units.mk0 (2 : ℚ) (by norm_num)) ^ (2 : ℕ) = 1 := by
    rw [← hdet, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k (2 : ℕ), _root_.zpow_mul,
      zpow_natCast]
    have hneg : (-1 : ℚˣ) ^ (2 : ℕ) = 1 := by ext; norm_num
    rw [hneg, _root_.one_zpow]
  have hval := congrArg Units.val hsq
  norm_num at hval

end ReducedK1Calculations

end TauCeti

end
