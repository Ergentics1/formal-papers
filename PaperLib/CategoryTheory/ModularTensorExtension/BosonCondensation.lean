module

public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory

/-!
# Dyslectic Boson Condensation and Kac--Peterson Modular Compatibility

Develops order-$2$ simple-current bosons, dyslectic loci, orbit-fixed partitions, and condensed core
dimension identities on `ModularFusionRing`, together with Kac--Peterson compatibility predicates
for affine $\mathfrak{sl}_2$, $\mathfrak{so}_{2r+1}$ ($r \ge 2$), $\mathfrak{so}_{2r}$ ($r \ge 4$),
and $\mathfrak{g}_2$, (under standard Lean axioms) condensation and restriction consequences
(level-$4N$
$\mathfrak{sl}_2$ boson condensation, odd-level $\mathrm{PSU}(2)_{2n+1}$ adjoint restriction,
level-$4$ $\mathfrak{so}_{2r}$ boson invariants, $\mathrm{Spin}(8)_1$ Verlinde identification, and
the level-$8$ $\mathfrak{sl}_2$ condensed Fibonacci square), and sharp negative witnesses.

## Main declarations

- Order-$2$ bosons and dyslectic condensation: `ModularFusionRing.IsSimpleCurrent`,
  `ModularFusionRing.IsOrderTwoBoson` (`act`, `sMatrix_boson_eq`, `sMatrix_act_left`),
  `ModularFusionRing.dyslecticLocus`, `ModularFusionRing.IsDyslecticOrbitPartition`,
  `ModularFusionRing.exists_isDyslecticOrbitPartition`, `ModularFusionRing.DyslecticCore`,
  `ModularFusionRing.dyslecticCoreRep`, `ModularFusionRing.dyslecticCoreSwap`,
  `ModularFusionRing.dyslecticCoreMult`, `ModularFusionRing.dyslecticCoreQDim`,
  `ModularFusionRing.dyslecticCoreTwist`, `ModularFusionRing.sum_dyslecticLocus_qdim_sq`,
  `ModularFusionRing.sum_dyslecticCoreQDim_sq`, `ModularFusionRing.IsCondensedCoreRing`
  (`globalDim_eq`, `swapEquiv`, `induction_sMatrix_law`, `induction_fusion_law`,
  `equivOfFixEmpty`).
- Kac--Peterson compatibility and consequences: `IsSl2KacPetersonRing`, `IsSoOddKacPetersonRing`,
  `IsSoEvenKacPetersonRing`, `IsG2KacPetersonRing`, `IsSl2KacPetersonRing.isOrderTwoBoson_fourMul`,
  `IsSl2KacPetersonRing.adjointRestrict`, `IsSoEvenKacPetersonRing.isOrderTwoBoson_level4`,
  `IsSoEvenKacPetersonRing.equivSpin8Level1`, `fibProdRev_isCondensedCoreRing_sl2_eight`,
  `equivFibProdRevOfCondensedSl2Eight`.
- Sharpness witnesses: `not_isOrderTwoBoson_unit`, `not_isOrderTwoBoson_semion`,
  `not_isOrderTwoBoson_spin8Level1_fermion`, `not_isSl2KacPetersonRing_rev_one`.
-/

@[expose] public section

namespace CategoryTheory

/-! ### Simple Currents, Order-$2$ Bosons, and Dyslectic Orbit-Fixed Partitions -/

namespace ModularFusionRing

section OrderTwoBoson
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An element `b : I` of a modular fusion ring `M` is a *simple current* if `d_b = 1` and for
every `x : I` there exists a unique `y : I` with `M.fusion b x z = δ_{z, y}` for all `z : I`. -/
def IsSimpleCurrent (M : ModularFusionRing I) (b : I) : Prop :=
  M.qdim b = 1 ∧ ∀ x : I, ∃! y : I, ∀ z : I, M.fusion b x z = if z = y then 1 else 0

/-- Definitional characterization of `ModularFusionRing.IsSimpleCurrent`. -/
lemma isSimpleCurrent_iff (M : ModularFusionRing I) (b : I) :
    M.IsSimpleCurrent b ↔
      M.qdim b = 1 ∧ ∀ x : I, ∃! y : I, ∀ z : I, M.fusion b x z = if z = y then 1 else 0 :=
  Iff.rfl

/-- An element `b : I` of a modular fusion ring `M` is an *order-$2$ boson* if `b ≠ M.unit`,
`M.qdim b = 1`, `M.fusion b b M.unit = 1`, and `M.twist b = 1`. -/
def IsOrderTwoBoson (M : ModularFusionRing I) (b : I) : Prop :=
  b ≠ M.unit ∧ M.qdim b = 1 ∧ M.fusion b b M.unit = 1 ∧ M.twist b = 1

/-- Definitional characterization of `ModularFusionRing.IsOrderTwoBoson`. -/
lemma isOrderTwoBoson_iff (M : ModularFusionRing I) (b : I) :
    M.IsOrderTwoBoson b ↔
      b ≠ M.unit ∧ M.qdim b = 1 ∧ M.fusion b b M.unit = 1 ∧ M.twist b = 1 :=
  Iff.rfl

namespace IsOrderTwoBoson

variable {M : ModularFusionRing I} {b : I}

/-- An order-$2$ boson in `M` remains an order-$2$ boson in the braiding reversal `M.rev`. -/
theorem rev (hb : M.IsOrderTwoBoson b) : M.rev.IsOrderTwoBoson b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, by simp [hb.2.2.2]⟩

private lemma fusion_self (hb : M.IsOrderTwoBoson b) (k : I) :
    M.fusion b b k = if k = M.unit then 1 else 0 := by
  by_cases hk : k = M.unit
  · subst hk; simp [hb.2.2.1]
  · simp only [hk, ↓reduceIte]
    have hmul := M.qdim_mul b b
    rw [hb.2.1, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ M.unit), hb.2.2.1,
      Nat.cast_one, one_mul, M.qdim_unit] at hmul
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos m).le).mp (by linarith) k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    exact_mod_cast (mul_eq_zero.mp hzero).resolve_right (M.qdim_ne_zero k)

private lemma sum_fusion_mul_self (hb : M.IsOrderTwoBoson b) (x : I) :
    ∑ m : I, M.fusion b x m * M.fusion b m x = 1 := by
  have hassoc := M.fusion_assoc b b x x
  rw [Finset.sum_eq_single M.unit (fun m _ hm ↦ by rw [hb.fusion_self m, ite_eq_right hm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hb.2.2.1, M.fusion_unit_left] at hassoc
  simpa only [↓reduceIte, mul_one, mul_comm (M.fusion b x _)] using hassoc.symm

/-- Every order-$2$ boson is a simple current. -/
theorem isSimpleCurrent (hb : M.IsOrderTwoBoson b) : M.IsSimpleCurrent b := by
  refine ⟨hb.2.1, fun x ↦ ?_⟩
  have hsum := hb.sum_fusion_mul_self x
  obtain ⟨y, _, hyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun m ↦ M.fusion b x m * M.fusion b m x) (by omega)
  have hle : M.fusion b x y * M.fusion b y x ≤ 1 := hsum ▸ Finset.single_le_sum
    (f := fun m ↦ M.fusion b x m * M.fusion b m x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
  obtain ⟨hfxy, hfyx⟩ := mul_eq_one.mp (show M.fusion b x y * M.fusion b y x = 1 by omega)
  have hle_q (u v : I) (huv : M.fusion b u v = 1) : M.qdim v ≤ M.qdim u := by
    have hmu := M.qdim_mul b u; rw [hb.2.1, one_mul] at hmu
    have hle' := Finset.single_le_sum (f := fun m ↦ (M.fusion b u m : ℝ) * M.qdim m)
      (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos m).le) (Finset.mem_univ v)
    rw [huv, Nat.cast_one, one_mul, ← hmu] at hle'; exact hle'
  have hqeq : M.qdim y = M.qdim x := le_antisymm (hle_q x y hfxy) (hle_q y x hfyx)
  have hf_eq : ∀ z : I, M.fusion b x z = if z = y then 1 else 0 := fun z ↦ by
    by_cases hz : z = y
    · subst hz; simp [hfxy]
    · simp only [hz, ↓reduceIte]; have hmx := M.qdim_mul b x
      rw [hb.2.1, one_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ y), hfxy, Nat.cast_one,
        one_mul, hqeq] at hmx
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos m).le).mp (by linarith) z
        (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)
      exact_mod_cast (mul_eq_zero.mp hzero).resolve_right (M.qdim_ne_zero z)
  refine ⟨y, hf_eq, fun y' hy' ↦ by
    have h1 := hy' y'; rw [hf_eq y'] at h1; simp only [↓reduceIte] at h1
    by_contra hne; simp [hne] at h1⟩

/-- The fusion translation action `x ↦ b ⋆ x` induced by an order-$2$ boson `b`. -/
noncomputable def act (hb : M.IsOrderTwoBoson b) (x : I) : I :=
  (hb.isSimpleCurrent.2 x).choose

/-- Fusion with an order-$2$ boson `b` is a Kronecker delta at `hb.act x`. -/
theorem fusion_boson_eq (hb : M.IsOrderTwoBoson b) (x z : I) :
    M.fusion b x z = if z = hb.act x then 1 else 0 :=
  (hb.isSimpleCurrent.2 x).choose_spec.1 z

/-- Any nonzero fusion output of `b ⊗ x` equals `hb.act x`. -/
theorem act_eq_of_fusion_ne_zero (hb : M.IsOrderTwoBoson b) {x y : I}
    (h : M.fusion b x y ≠ 0) : hb.act x = y := by
  rw [hb.fusion_boson_eq x y] at h; by_contra hne; simp [Ne.symm hne] at h

/-- Translating the unit by `b` yields `b`. -/
@[simp] theorem act_unit (hb : M.IsOrderTwoBoson b) : hb.act M.unit = b :=
  hb.act_eq_of_fusion_ne_zero (by rw [M.fusion_comm, M.fusion_unit_left]; simp)

/-- Translating `b` by itself returns the unit. -/
@[simp] theorem act_self (hb : M.IsOrderTwoBoson b) : hb.act b = M.unit :=
  hb.act_eq_of_fusion_ne_zero (by rw [hb.2.2.1]; decide)

/-- Translation by an order-$2$ boson is an involution: `b ⋆ (b ⋆ x) = x`. -/
@[simp] theorem act_act (hb : M.IsOrderTwoBoson b) (x : I) : hb.act (hb.act x) = x := by
  have hsum := hb.sum_fusion_mul_self x
  rw [Finset.sum_eq_single (hb.act x) (fun m _ hm ↦ by
    rw [hb.fusion_boson_eq x m, ite_eq_right hm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
    hb.fusion_boson_eq x (hb.act x), ite_eq_left rfl, one_mul] at hsum
  exact hb.act_eq_of_fusion_ne_zero (by omega)

/-- Translation by an order-$2$ boson is injective. -/
theorem act_injective (hb : M.IsOrderTwoBoson b) : Function.Injective hb.act :=
  Function.LeftInverse.injective hb.act_act

/-- Translation by an order-$2$ boson preserves quantum dimensions. -/
@[simp] theorem qdim_act (hb : M.IsOrderTwoBoson b) (x : I) : M.qdim (hb.act x) = M.qdim x := by
  have hmul := M.qdim_mul b x
  rw [hb.2.1, one_mul, Finset.sum_eq_single (hb.act x) (fun m _ hm ↦ by
    rw [hb.fusion_boson_eq x m, ite_eq_right hm, Nat.cast_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h),
    hb.fusion_boson_eq x (hb.act x), ite_eq_left rfl, Nat.cast_one, one_mul] at hmul
  exact hmul.symm

/-- Ribbon-balancing formula for the $S$-matrix row of an order-$2$ boson:
`S_{b, x} = (θ_{b ⋆ x} / θ_x) d_x`. -/
theorem sMatrix_boson_eq (hb : M.IsOrderTwoBoson b) (x : I) :
    M.sMatrix b x = M.twist (hb.act x) / M.twist x * (M.qdim x : ℂ) := by
  rw [M.balancing b x, hb.2.2.2, inv_one, one_mul, Finset.sum_eq_single (hb.act x) (fun k _ hk ↦ by
    rw [hb.fusion_boson_eq x k, ite_eq_right hk, Nat.cast_zero, zero_mul, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h),
    hb.fusion_boson_eq x (hb.act x), ite_eq_left rfl, Nat.cast_one, one_mul, hb.qdim_act x]; ring

/-- The $S$-matrix entries of an order-$2$ boson satisfy `S_{b, x}² = d_x²`. -/
theorem sMatrix_boson_sq (hb : M.IsOrderTwoBoson b) (x : I) :
    M.sMatrix b x ^ 2 = (M.qdim x : ℂ) ^ 2 := by
  have hchar := M.verlinde_character_law b b x
  rw [Finset.sum_eq_single M.unit (fun m _ hm ↦ by
    rw [hb.fusion_self m, ite_eq_right hm, Nat.cast_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hb.2.2.1, Nat.cast_one, one_mul,
    M.sMatrix_unit_left] at hchar
  simpa only [sq] using hchar

/-- Every $S$-matrix entry of an order-$2$ boson satisfies `S_{b, x} = ± d_x`. -/
theorem sMatrix_boson_eq_or_neg (hb : M.IsOrderTwoBoson b) (x : I) :
    M.sMatrix b x = (M.qdim x : ℂ) ∨ M.sMatrix b x = -(M.qdim x : ℂ) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hb.sMatrix_boson_sq x)

end IsOrderTwoBoson

/-- The *dyslectic locus* `Dys(b) = {x ∈ I | S_{b, x} = d_x}` of an element `b : I` in a modular
fusion ring `M`. -/
noncomputable def dyslecticLocus (M : ModularFusionRing I) (b : I) : Finset I := by
  classical exact Finset.univ.filter fun x ↦ M.sMatrix b x = (M.qdim x : ℂ)

/-- Membership criterion for the dyslectic locus: `x ∈ M.dyslecticLocus b` iff
`M.sMatrix b x = M.qdim x`. -/
@[simp] theorem mem_dyslecticLocus (M : ModularFusionRing I) (b x : I) :
    x ∈ M.dyslecticLocus b ↔ M.sMatrix b x = (M.qdim x : ℂ) := by
  classical simp [dyslecticLocus]

/-- The dyslectic locus of the unit `M.unit` is all of `I`. -/
@[simp] theorem dyslecticLocus_unit (M : ModularFusionRing I) :
    M.dyslecticLocus M.unit = Finset.univ := by
  ext x; simp [M.sMatrix_unit_left]

/-- For an order-$2$ boson `b`, an object `x` is dyslectic if and only if `θ_{b ⋆ x} = θ_x`. -/
theorem mem_dyslecticLocus_iff_twist_act {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) (x : I) :
    x ∈ M.dyslecticLocus b ↔ M.twist (hb.act x) = M.twist x := by
  rw [mem_dyslecticLocus, hb.sMatrix_boson_eq x]
  have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
  have ht : M.twist x ≠ 0 := M.twist_ne_zero x
  exact ⟨fun h ↦ (div_eq_one_iff_eq ht).mp (mul_right_cancel₀ hq (by simpa only [one_mul] using h)),
    fun h ↦ by rw [h, div_self ht, one_mul]⟩

/-- The dyslectic locus of an order-$2$ boson `b` is invariant under `x ↦ b ⋆ x`. -/
theorem act_mem_dyslecticLocus_iff {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) (x : I) :
    hb.act x ∈ M.dyslecticLocus b ↔ x ∈ M.dyslecticLocus b := by
  rw [mem_dyslecticLocus_iff_twist_act hb, mem_dyslecticLocus_iff_twist_act hb, hb.act_act x,
    eq_comm]

/-- The tensor unit lies in the dyslectic locus of every order-$2$ boson. -/
theorem unit_mem_dyslecticLocus {M : ModularFusionRing I} {b : I} (hb : M.IsOrderTwoBoson b) :
    M.unit ∈ M.dyslecticLocus b := by
  rw [mem_dyslecticLocus_iff_twist_act hb, hb.act_unit, hb.2.2.2, M.twist_unit]

/-- Every order-$2$ boson lies in its own dyslectic locus. -/
theorem boson_mem_dyslecticLocus {M : ModularFusionRing I} {b : I} (hb : M.IsOrderTwoBoson b) :
    b ∈ M.dyslecticLocus b := by
  have h := (act_mem_dyslecticLocus_iff hb M.unit).mpr (unit_mem_dyslecticLocus hb)
  rwa [hb.act_unit] at h

/-- Translation by an order-$2$ boson leaves $S$-matrix entries against dyslectic objects
unchanged: `S_{b ⋆ x, y} = S_{x, y}` whenever `y ∈ M.dyslecticLocus b`. -/
theorem IsOrderTwoBoson.sMatrix_act_left {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) (x : I) {y : I} (hy : y ∈ M.dyslecticLocus b) :
    M.sMatrix (hb.act x) y = M.sMatrix x y := by
  have hchar := M.verlinde_character_law b x y
  rw [Finset.sum_eq_single (hb.act x) (fun m _ hm ↦ by
    rw [hb.fusion_boson_eq x m, ite_eq_right hm, Nat.cast_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h),
    hb.fusion_boson_eq x (hb.act x), ite_eq_left rfl, Nat.cast_one, one_mul,
    (mem_dyslecticLocus M b y).mp hy] at hchar
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)) hchar.symm

/-- Symmetric version of `IsOrderTwoBoson.sMatrix_act_left`: `S_{x, b ⋆ y} = S_{x, y}` whenever
`x ∈ M.dyslecticLocus b`. -/
theorem IsOrderTwoBoson.sMatrix_act_right {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) {x : I} (hx : x ∈ M.dyslecticLocus b) (y : I) :
    M.sMatrix x (hb.act y) = M.sMatrix x y := by
  rw [M.sMatrix_symm, hb.sMatrix_act_left y hx, M.sMatrix_symm]

/-- A *dyslectic orbit-fixed partition* `(orb, fix)` of `M.dyslecticLocus b` for an order-$2$
boson `b` splits `Dys(b)` into the fixed-point set `fix`, a chosen free-orbit transversal `orb`,
and its disjoint translate `orb.image hb.act`. -/
structure IsDyslecticOrbitPartition {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) (orb fix : Finset I) : Prop where
  /-- `fix` is the set of `hb.act`-fixed elements in `M.dyslecticLocus b`. -/
  fix_eq : fix = (M.dyslecticLocus b).filter fun x ↦ hb.act x = x
  /-- `orb` is disjoint from its `hb.act`-translate. -/
  disjoint_orb_image : Disjoint orb (orb.image hb.act)
  /-- `orb` is disjoint from the fixed-point set `fix`. -/
  disjoint_orb_fix : Disjoint orb fix
  /-- `orb`, `orb.image hb.act`, and `fix` cover `M.dyslecticLocus b`. -/
  union_eq : orb ∪ orb.image hb.act ∪ fix = M.dyslecticLocus b

namespace IsDyslecticOrbitPartition

variable {M : ModularFusionRing I} {b : I} {hb : M.IsOrderTwoBoson b} {orb fix : Finset I}

/-- The translated orbit transversal `orb.image hb.act` is disjoint from `fix`. -/
theorem disjoint_image_fix (hp : IsDyslecticOrbitPartition hb orb fix) :
    Disjoint (orb.image hb.act) fix :=
  Finset.disjoint_left.mpr fun _ hy hfix ↦ by
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have h := hfix; rw [hp.fix_eq, Finset.mem_filter] at h; have hfix' := h.2
    rw [hb.act_act u] at hfix'; exact Finset.disjoint_left.mp hp.disjoint_orb_fix hu (hfix' ▸ hfix)

/-- Swapping `orb` with its `hb.act`-translate preserves `IsDyslecticOrbitPartition`. -/
theorem swap (hp : IsDyslecticOrbitPartition hb orb fix) :
    IsDyslecticOrbitPartition hb (orb.image hb.act) fix := by
  have himg : (orb.image hb.act).image hb.act = orb := by
    ext x; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa only [hb.act_act] using hu,
      fun hx ↦ ⟨hb.act x, ⟨x, hx, rfl⟩, hb.act_act x⟩⟩
  refine ⟨hp.fix_eq, by rw [himg]; exact hp.disjoint_orb_image.symm, hp.disjoint_image_fix,
    by rw [himg, Finset.union_comm (orb.image hb.act) orb, hp.union_eq]⟩

end IsDyslecticOrbitPartition

/-- Every order-$2$ boson admits a dyslectic orbit-fixed partition `(orb, fix)` with
`M.unit ∈ orb`. -/
theorem exists_isDyslecticOrbitPartition {M : ModularFusionRing I} {b : I}
    (hb : M.IsOrderTwoBoson b) :
    ∃ orb fix : Finset I, M.unit ∈ orb ∧ IsDyslecticOrbitPartition hb orb fix := by
  obtain ⟨e⟩ := Fintype.truncEquivFin I
  let fix : Finset I := (M.dyslecticLocus b).filter fun x ↦ hb.act x = x
  let orb₀ : Finset I := (M.dyslecticLocus b).filter fun x ↦ e x < e (hb.act x)
  have hp₀ : IsDyslecticOrbitPartition hb orb₀ fix := ⟨rfl,
    Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
      rcases Finset.mem_image.mp hy₂ with ⟨u, hu, rfl⟩
      have h1 := (Finset.mem_filter.mp hy₁).2; rw [hb.act_act u] at h1
      exact lt_asymm h1 (Finset.mem_filter.mp hu).2,
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2
      rw [(Finset.mem_filter.mp hx₂).2] at h1; exact lt_irrefl _ h1,
    by ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, orb₀, fix]
       refine ⟨by rintro ((⟨hx, _⟩ | ⟨u, ⟨hu, _⟩, rfl⟩) | ⟨hx, _⟩)
                  · exact hx
                  · exact (act_mem_dyslecticLocus_iff hb u).mpr hu
                  · exact hx, fun hx ↦ ?_⟩
       rcases lt_trichotomy (e x) (e (hb.act x)) with hlt | heq | hgt
       · exact Or.inl (Or.inl ⟨hx, hlt⟩)
       · exact Or.inr ⟨hx, (e.injective heq).symm⟩
       · exact Or.inl (Or.inr ⟨hb.act x, ⟨(act_mem_dyslecticLocus_iff hb x).mpr hx,
           by simpa only [hb.act_act] using hgt⟩, hb.act_act x⟩)⟩
  by_cases hlt : e M.unit < e b
  · exact ⟨orb₀, fix, Finset.mem_filter.mpr ⟨unit_mem_dyslecticLocus hb,
      by simpa only [hb.act_unit] using hlt⟩, hp₀⟩
  · have hgt : e b < e M.unit := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hb.1 (e.injective h))
    exact ⟨orb₀.image hb.act, fix, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
      ⟨boson_mem_dyslecticLocus hb, by simpa only [hb.act_self] using hgt⟩, hb.act_self⟩, hp₀.swap⟩

end OrderTwoBoson

section DyslecticCoreCarrier
variable {I : Type*}

/-- The condensed core carrier `Core(O, F) = O ⊕ (F × Bool)` associated with a dyslectic
orbit-fixed partition `(orb, fix)`. -/
abbrev DyslecticCore (orb fix : Finset I) : Type _ := orb ⊕ (fix × Bool)

/-- Underlying parent label in `I` represented by an element of `DyslecticCore orb fix`. -/
def dyslecticCoreRep (orb fix : Finset I) : DyslecticCore orb fix → I
  | Sum.inl u => u.1
  | Sum.inr p => p.1.1

/-- Canonical `ℤ/2ℤ` de-equivariantization involution on `DyslecticCore orb fix`, fixing merged
free-orbit representatives and swapping fixed-point branches `(f, false) ↔ (f, true)`. -/
def dyslecticCoreSwap (orb fix : Finset I) : DyslecticCore orb fix ≃ DyslecticCore orb fix where
  toFun | Sum.inl u => Sum.inl u | Sum.inr p => Sum.inr (p.1, !p.2)
  invFun | Sum.inl u => Sum.inl u | Sum.inr p => Sum.inr (p.1, !p.2)
  left_inv y := by rcases y with u | ⟨f, _ | _⟩ <;> rfl
  right_inv y := by rcases y with u | ⟨f, _ | _⟩ <;> rfl

/-- Cardinality of the condensed core carrier: `|Core(O, F)| = |O| + 2 |F|`. -/
theorem card_dyslecticCore (orb fix : Finset I) :
    Fintype.card (DyslecticCore orb fix) = orb.card + 2 * fix.card := by
  simp only [DyslecticCore, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool]
  ring

end DyslecticCoreCarrier

section CondensedCore
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Multiplicity of `y : DyslecticCore orb fix` in the free-module induction `F(x) = A ⊗ x`. -/
noncomputable def dyslecticCoreMult {M : ModularFusionRing I} {b : I} (hb : M.IsOrderTwoBoson b)
    (orb fix : Finset I) (x : I) : DyslecticCore orb fix → ℕ
  | Sum.inl u => if x = u.1 ∨ x = hb.act u.1 then 1 else 0
  | Sum.inr p => if x = p.1.1 then 1 else 0

/-- Condensed quantum dimensions `d^core` on `DyslecticCore orb fix`: `d_u` on merged free-orbit
representatives `u ∈ orb` and `d_x / 2` on split fixed-point pairs `(x, ε) ∈ fix × Bool`. -/
noncomputable def dyslecticCoreQDim (M : ModularFusionRing I) (orb fix : Finset I) :
    DyslecticCore orb fix → ℝ
  | Sum.inl u => M.qdim u.1
  | Sum.inr p => M.qdim p.1.1 / 2

/-- Evaluation of `dyslecticCoreQDim` on a merged free-orbit representative `Sum.inl u`. -/
@[simp] lemma dyslecticCoreQDim_inl (M : ModularFusionRing I) (orb fix : Finset I) (u : orb) :
    M.dyslecticCoreQDim orb fix (Sum.inl u) = M.qdim u.1 := rfl

/-- Evaluation of `dyslecticCoreQDim` on a split fixed-point element `Sum.inr p`. -/
@[simp] lemma dyslecticCoreQDim_inr (M : ModularFusionRing I) (orb fix : Finset I)
    (p : fix × Bool) : M.dyslecticCoreQDim orb fix (Sum.inr p) = M.qdim p.1.1 / 2 := rfl

/-- Inherited parent ribbon twists on `DyslecticCore orb fix`. -/
def dyslecticCoreTwist (M : ModularFusionRing I) (orb fix : Finset I) :
    DyslecticCore orb fix → ℂ
  | Sum.inl u => M.twist u.1
  | Sum.inr p => M.twist p.1.1

/-- Evaluation of `dyslecticCoreTwist` on a merged free-orbit representative `Sum.inl u`. -/
@[simp] lemma dyslecticCoreTwist_inl (M : ModularFusionRing I) (orb fix : Finset I) (u : orb) :
    M.dyslecticCoreTwist orb fix (Sum.inl u) = M.twist u.1 := rfl

/-- Evaluation of `dyslecticCoreTwist` on a split fixed-point element `Sum.inr p`. -/
@[simp] lemma dyslecticCoreTwist_inr (M : ModularFusionRing I) (orb fix : Finset I)
    (p : fix × Bool) : M.dyslecticCoreTwist orb fix (Sum.inr p) = M.twist p.1.1 := rfl

/-- The dyslectic locus of an order-$2$ boson carries exactly half the global dimension:
`∑_{x ∈ Dys(b)} d_x² = dim(M) / 2`. -/
theorem sum_dyslecticLocus_qdim_sq {M : ModularFusionRing I} {b : I} (hb : M.IsOrderTwoBoson b) :
    ∑ x ∈ M.dyslecticLocus b, M.qdim x ^ 2 = M.globalDim / 2 := by
  have horth := M.sMatrix_orthog b M.unit; rw [ite_eq_right hb.1] at horth
  have hdiff : ((∑ x ∈ M.dyslecticLocus b, M.qdim x ^ 2 : ℝ) -
      ∑ x ∈ (M.dyslecticLocus b)ᶜ, M.qdim x ^ 2 : ℝ) = 0 := Complex.ofReal_injective (by
    rw [Complex.ofReal_zero, ← horth, ← Finset.sum_add_sum_compl (M.dyslecticLocus b),
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
      (Finset.sum_congr rfl fun x hx ↦ ?_)
    · rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal,
        (mem_dyslecticLocus M b x).mp hx, Complex.ofReal_pow, sq]
    · have hneg : M.sMatrix b x = -(M.qdim x : ℂ) := (hb.sMatrix_boson_eq_or_neg x).resolve_left
        fun h ↦ Finset.mem_compl.mp hx ((mem_dyslecticLocus M b x).mpr h)
      rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal, hneg, Complex.ofReal_pow]
      ring)
  have htot : (∑ x ∈ M.dyslecticLocus b, M.qdim x ^ 2) +
      ∑ x ∈ (M.dyslecticLocus b)ᶜ, M.qdim x ^ 2 = M.globalDim := by
    rw [Finset.sum_add_sum_compl, globalDim_def]
  linarith

/-- The condensed core carries one quarter of the global dimension:
`∑_{Y ∈ Core(O, F)} d^core(Y)² = dim(M) / 4`. -/
theorem sum_dyslecticCoreQDim_sq {M : ModularFusionRing I} {b : I} {hb : M.IsOrderTwoBoson b}
    {orb fix : Finset I} (hp : IsDyslecticOrbitPartition hb orb fix) :
    ∑ y : DyslecticCore orb fix, M.dyslecticCoreQDim orb fix y ^ 2 = M.globalDim / 4 := by
  have hcore : ∑ y : DyslecticCore orb fix, M.dyslecticCoreQDim orb fix y ^ 2 =
      (∑ u ∈ orb, M.qdim u ^ 2) + (1 / 2 : ℝ) * ∑ x ∈ fix, M.qdim x ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [dyslecticCoreQDim_inl, dyslecticCoreQDim_inr, Fintype.sum_bool]
    rw [Finset.univ_eq_attach, Finset.sum_attach orb (fun u ↦ M.qdim u ^ 2), Finset.univ_eq_attach,
      Finset.sum_attach fix (fun x ↦ (M.qdim x / 2) ^ 2 + (M.qdim x / 2) ^ 2), Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hdys : ∑ x ∈ M.dyslecticLocus b, M.qdim x ^ 2 =
      2 * (∑ u ∈ orb, M.qdim u ^ 2) + ∑ x ∈ fix, M.qdim x ^ 2 := by
    rw [← hp.union_eq, Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨hp.disjoint_orb_fix, hp.disjoint_image_fix⟩),
      Finset.sum_union hp.disjoint_orb_image, Finset.sum_image (fun _ _ _ _ h ↦ hb.act_injective h)]
    simp_rw [hb.qdim_act]; ring
  linarith [sum_dyslecticLocus_qdim_sq hb]

/-- Predicate identifying a modular fusion ring `M_cond` with the condensed core of `M` on a
dyslectic orbit-fixed partition `(orb, fix)` via a label bijection `equiv`: it matches the unit,
quantum dimensions, ribbon twists, and the Kirillov--Ostrik / Fuchs--Schellekens--Schweigert
condensed $S$-matrix compatibility equations (which in turn imply full fusion compatibility for
free-module induction on the dyslectic locus). -/
structure IsCondensedCoreRing {I_cond : Type*} [Fintype I_cond] [DecidableEq I_cond]
    (M : ModularFusionRing I) (orb fix : Finset I) (hunit : M.unit ∈ orb)
    (equiv : I_cond ≃ DyslecticCore orb fix) (M_cond : ModularFusionRing I_cond) : Prop where
  /-- The condensed tensor unit corresponds to the parent unit in `orb`. -/
  map_unit : equiv M_cond.unit = Sum.inl ⟨M.unit, hunit⟩
  /-- Condensed quantum dimensions agree with `M.dyslecticCoreQDim orb fix`. -/
  map_qdim (y : I_cond) : M_cond.qdim y = M.dyslecticCoreQDim orb fix (equiv y)
  /-- Condensed ribbon twists agree with the inherited parent twists. -/
  map_twist (y : I_cond) : M_cond.twist y = M.dyslecticCoreTwist orb fix (equiv y)
  /-- Free-orbit $S$-matrix compatibility: `S^cond_{u, v} = S_{u, v}`. -/
  map_sMatrix_orb_orb (u v : orb) :
    M_cond.sMatrix (equiv.symm (Sum.inl u)) (equiv.symm (Sum.inl v)) = M.sMatrix u.1 v.1
  /-- Orbit-fixed $S$-matrix compatibility: `S^cond_{u, (f, ε)} = S_{u, f} / 2`. -/
  map_sMatrix_orb_fix (u : orb) (p : fix × Bool) :
    M_cond.sMatrix (equiv.symm (Sum.inl u)) (equiv.symm (Sum.inr p)) = M.sMatrix u.1 p.1.1 / 2
  /-- Fixed-point resolution $S$-matrix sum law:
  `∑ ε : Bool, S^cond_{(f, ε₁), (g, ε)} = S_{f, g} / 2`. -/
  map_sMatrix_fix_sum (p : fix × Bool) (f : fix) :
    ∑ ε : Bool, M_cond.sMatrix (equiv.symm (Sum.inr p)) (equiv.symm (Sum.inr (f, ε))) =
      M.sMatrix p.1.1 f.1 / 2

namespace IsCondensedCoreRing

/-- A condensed core modular fusion ring has global dimension `dim(M) / 4`. -/
theorem globalDim_eq {I_cond : Type*} [Fintype I_cond] [DecidableEq I_cond]
    {M : ModularFusionRing I} {b : I} {hb : M.IsOrderTwoBoson b}
    {orb fix : Finset I} (hp : IsDyslecticOrbitPartition hb orb fix)
    {hunit : M.unit ∈ orb} {equiv : I_cond ≃ DyslecticCore orb fix}
    {M_cond : ModularFusionRing I_cond}
    (h : IsCondensedCoreRing M orb fix hunit equiv M_cond) :
    M_cond.globalDim = M.globalDim / 4 := by
  rw [globalDim_def, ← sum_dyslecticCoreQDim_sq hp]
  exact Fintype.sum_equiv equiv _ _ fun y ↦ by rw [h.map_qdim y]

section
variable {I_cond : Type*} [Fintype I_cond] [DecidableEq I_cond] {M : ModularFusionRing I}
  {orb fix : Finset I} {hunit : M.unit ∈ orb} {equiv : I_cond ≃ DyslecticCore orb fix}
  {M_cond : ModularFusionRing I_cond}

/-- Symmetric form of `map_sMatrix_orb_fix`: `S^cond_{(f, ε), u} = S_{f, u} / 2`. -/
theorem map_sMatrix_fix_orb (h : IsCondensedCoreRing M orb fix hunit equiv M_cond)
    (p : fix × Bool) (u : orb) :
    M_cond.sMatrix (equiv.symm (Sum.inr p)) (equiv.symm (Sum.inl u)) = M.sMatrix p.1.1 u.1 / 2 := by
  rw [M_cond.sMatrix_symm, h.map_sMatrix_orb_fix u p, M.sMatrix_symm]

/-- The `ℤ/2ℤ` de-equivariantization involution `dyslecticCoreSwap` preserves `M_cond.sMatrix`. -/
theorem map_sMatrix_swap (h : IsCondensedCoreRing M orb fix hunit equiv M_cond) (y₁ y₂ : I_cond) :
    M_cond.sMatrix (equiv.symm (dyslecticCoreSwap orb fix (equiv y₁)))
        (equiv.symm (dyslecticCoreSwap orb fix (equiv y₂))) =
      M_cond.sMatrix y₁ y₂ := by
  conv_rhs => rw [← equiv.symm_apply_apply y₁, ← equiv.symm_apply_apply y₂]
  rcases equiv y₁ with u₁ | ⟨f₁, b₁⟩ <;> rcases equiv y₂ with u₂ | ⟨f₂, b₂⟩
  · rfl
  · simp [dyslecticCoreSwap, h.map_sMatrix_orb_fix]
  · simp [dyslecticCoreSwap, h.map_sMatrix_fix_orb]
  · have h1 := h.map_sMatrix_fix_sum (f₁, b₁) f₂
    have h2 := h.map_sMatrix_fix_sum (f₂, !b₂) f₁
    rw [Fintype.sum_bool] at h1 h2
    rw [M.sMatrix_symm f₂.1 f₁.1, M_cond.sMatrix_symm (equiv.symm (Sum.inr (f₂, !b₂))),
      M_cond.sMatrix_symm (equiv.symm (Sum.inr (f₂, !b₂)))] at h2
    dsimp only [dyslecticCoreSwap, _root_.Equiv.coe_fn_mk]
    cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 ⊢ <;>
      linear_combination h2 - h1

/-- Canonical `ℤ/2ℤ` de-equivariantization automorphism of a condensed core modular fusion ring. -/
def swapEquiv (h : IsCondensedCoreRing M orb fix hunit equiv M_cond) :
    ModularFusionRing.Equiv M_cond M_cond :=
  ModularFusionRing.equivOfSMatrixAndTwist
    (equiv.trans ((dyslecticCoreSwap orb fix).trans equiv.symm))
    (by simp only [_root_.Equiv.trans_apply, h.map_unit]
        change equiv.symm (Sum.inl ⟨M.unit, hunit⟩) = M_cond.unit
        rw [← h.map_unit, _root_.Equiv.symm_apply_apply])
    (fun y₁ y₂ ↦ h.map_sMatrix_swap y₁ y₂)
    (fun y ↦ by
      simp only [_root_.Equiv.trans_apply, h.map_twist, _root_.Equiv.apply_symm_apply]
      rcases equiv y with u | ⟨f, b⟩ <;> rfl)

private lemma mem_dyslecticLocus_of_fusion {b : I} (hb : M.IsOrderTwoBoson b) {x y z : I}
    (hx : x ∈ M.dyslecticLocus b) (hy : y ∈ M.dyslecticLocus b) (hxyz : M.fusion x y z ≠ 0) :
    z ∈ M.dyslecticLocus b := by
  let ε (w : I) : ℝ := if M.sMatrix b w = (M.qdim w : ℂ) then 1 else -1
  have hε (w : I) : M.sMatrix b w = (ε w : ℂ) * (M.qdim w : ℂ) := by
    rcases hb.sMatrix_boson_eq_or_neg w with hw | hw
    · simp [ε, hw]
    · have hne : -(M.qdim w : ℂ) ≠ (M.qdim w : ℂ) := fun h0 ↦
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero w))
          (by linear_combination -h0)
      dsimp only [ε]; simp [hw, hne]
  have hchar := M.verlinde_character_law x y b
  rw [hb.2.1, Complex.ofReal_one, one_mul] at hchar; simp_rw [M.sMatrix_symm _ b, hε] at hchar
  have hreal : M.qdim x * M.qdim y = ∑ m, (M.fusion x y m : ℝ) * (ε m * M.qdim m) := by
    have f {w} (h : w ∈ M.dyslecticLocus b) : ε w = 1 := ite_eq_left ((mem_dyslecticLocus ..).mp h)
    rw [f hx, f hy, Complex.ofReal_one, one_mul, one_mul] at hchar
    exact Complex.ofReal_injective (by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using hchar)
  have hdiff : ∑ m, (M.fusion x y m : ℝ) * (1 - ε m) * M.qdim m = 0 := by
    rw [show (∑ m, (M.fusion x y m : ℝ) * (1 - ε m) * M.qdim m) =
        (∑ m, (M.fusion x y m : ℝ) * M.qdim m) - ∑ m, (M.fusion x y m : ℝ) * (ε m * M.qdim m) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← M.qdim_mul, ← hreal, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by dsimp only [ε]; split_ifs <;> norm_num)))
    (M.qdim_pos m).le).mp hdiff z (Finset.mem_univ z)
  have hεz : ε z = 1 := by
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (M.qdim_ne_zero z))).resolve_left
      (Nat.cast_ne_zero.mpr hxyz)]
  rw [mem_dyslecticLocus, hε z, hεz, Complex.ofReal_one, one_mul]

/-- **Character / $S$-matrix induction law**: for every dyslectic object `x ∈ M.dyslecticLocus b`
and every condensed simple `y : I_cond`, the normalized condensed $S$-matrix character on the
induced module `F(x)` equals the parent normalized $S$-matrix character on `x`. -/
theorem induction_sMatrix_law {b : I} {hb : M.IsOrderTwoBoson b}
    (hp : IsDyslecticOrbitPartition hb orb fix)
    (h : IsCondensedCoreRing M orb fix hunit equiv M_cond)
    {x : I} (hx : x ∈ M.dyslecticLocus b) (y : I_cond) :
    (∑ z : I_cond, (dyslecticCoreMult hb orb fix x (equiv z) : ℂ) * M_cond.sMatrix z y) /
        (M_cond.qdim y : ℂ) =
      M.sMatrix x (dyslecticCoreRep orb fix (equiv y)) /
        (M.qdim (dyslecticCoreRep orb fix (equiv y)) : ℂ) := by
  have hy_mem : dyslecticCoreRep orb fix (equiv y) ∈ M.dyslecticLocus b := by
    rw [← hp.union_eq]; rcases equiv y with u | ⟨f, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ u.2)
    · exact Finset.mem_union_right _ f.2
  have hcase_orb (u : orb) :
      (∑ z : I_cond, (dyslecticCoreMult hb orb fix u.1 (equiv z) : ℂ) * M_cond.sMatrix z y) /
          (M_cond.qdim y : ℂ) =
        M.sMatrix u.1 (dyslecticCoreRep orb fix (equiv y)) /
          (M.qdim (dyslecticCoreRep orb fix (equiv y)) : ℂ) := by
    rw [Finset.sum_eq_single (equiv.symm (Sum.inl u)) (fun z _ hz ↦ by
      have h0 : dyslecticCoreMult hb orb fix u.1 (equiv z) = 0 := by
        cases hze : equiv z with
        | inl v =>
          have h1 : u.1 ≠ v.1 := fun e ↦ hz (by
            rw [← equiv.symm_apply_apply z, hze]; congr 2; exact Subtype.ext e.symm)
          have h2 : u.1 ≠ hb.act v.1 := fun e ↦ Finset.disjoint_left.mp hp.disjoint_orb_image u.2
            (Finset.mem_image.mpr ⟨v.1, v.2, e.symm⟩)
          simp [dyslecticCoreMult, h1, h2]
        | inr p =>
          have h1 : u.1 ≠ p.1.1 :=
            fun e ↦ Finset.disjoint_left.mp hp.disjoint_orb_fix u.2 (e ▸ p.1.2)
          simp [dyslecticCoreMult, h1]
      simp [h0]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [Equiv.apply_symm_apply, dyslecticCoreMult, true_or, ↓reduceIte, Nat.cast_one,
      one_mul, h.map_qdim y]
    rcases hc : equiv y with v | p
    · rw [equiv.injective (by simp [hc] : equiv y = equiv (equiv.symm (Sum.inl v)))]
      simp only [dyslecticCoreQDim_inl, dyslecticCoreRep, h.map_sMatrix_orb_orb]
    · rw [equiv.injective (by simp [hc] : equiv y = equiv (equiv.symm (Sum.inr p)))]
      simp only [dyslecticCoreQDim_inr, dyslecticCoreRep, h.map_sMatrix_orb_fix]
      push_cast; rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [← hp.union_eq, Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx_orb | hx_img) | hx_fix
  · exact hcase_orb ⟨x, hx_orb⟩
  · rcases Finset.mem_image.mp hx_img with ⟨u, hu, rfl⟩
    have hact (w : DyslecticCore orb fix) :
        dyslecticCoreMult hb orb fix (hb.act u) w = dyslecticCoreMult hb orb fix u w := by
      rcases w with v | ⟨⟨f, hf⟩, _⟩ <;> simp only [dyslecticCoreMult]
      · simp [show (hb.act u = v.1 ∨ hb.act u = hb.act v.1) ↔ (u = v.1 ∨ u = hb.act v.1) from
          ⟨fun h ↦ h.elim (fun e ↦ Or.inr (by rw [← e, hb.act_act]))
            (fun e ↦ Or.inl (hb.act_injective e)),
           fun h ↦ h.elim (fun e ↦ Or.inr (congrArg hb.act e))
            (fun e ↦ Or.inl (by rw [e, hb.act_act]))⟩]
      · rw [hp.fix_eq, Finset.mem_filter] at hf
        simp [show hb.act u = f ↔ u = f from
          ⟨fun e ↦ by rw [← hb.act_act u, e, hf.2], fun e ↦ by rw [e, hf.2]⟩]
    simp_rw [hact]; rw [hb.sMatrix_act_left u hy_mem]; exact hcase_orb ⟨u, hu⟩
  · have hsum_fix :
        ∑ z : I_cond, (dyslecticCoreMult hb orb fix x (equiv z) : ℂ) * M_cond.sMatrix z y =
          ∑ ε : Bool, M_cond.sMatrix (equiv.symm (Sum.inr (⟨x, hx_fix⟩, ε))) y := by
      rw [Fintype.sum_equiv equiv _ (fun w ↦ (dyslecticCoreMult hb orb fix x w : ℂ) *
        M_cond.sMatrix (equiv.symm w) y) (fun _ ↦ by simp), Fintype.sum_sum_type,
        Fintype.sum_prod_type, Finset.sum_eq_zero (fun u _ ↦ by
          have h1 : x ≠ u.1 := fun e ↦ Finset.disjoint_left.mp hp.disjoint_orb_fix u.2 (e ▸ hx_fix)
          have h2 : x ≠ hb.act u.1 := fun e ↦ Finset.disjoint_left.mp hp.disjoint_image_fix
            (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩) (e ▸ hx_fix)
          simp [dyslecticCoreMult, h1, h2]), zero_add, Finset.sum_eq_single ⟨x, hx_fix⟩]
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp [dyslecticCoreMult]
      · intro f _ hf; exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [dyslecticCoreMult, show x ≠ f.1 from fun e ↦ hf (Subtype.ext e.symm)]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsum_fix, h.map_qdim y]; rcases hc : equiv y with v | p
    · rw [equiv.injective (by simp [hc] : equiv y = equiv (equiv.symm (Sum.inl v)))]
      simp only [dyslecticCoreQDim_inl, dyslecticCoreRep, Fintype.sum_bool,
        h.map_sMatrix_fix_orb]; ring
    · rw [equiv.injective (by simp [hc] : equiv y = equiv (equiv.symm (Sum.inr p)))]
      have hss : ∑ ε : Bool, M_cond.sMatrix (equiv.symm (Sum.inr (⟨x, hx_fix⟩, ε)))
          (equiv.symm (Sum.inr p)) = M.sMatrix x p.1.1 / 2 := by
        simpa only [M_cond.sMatrix_symm, M.sMatrix_symm] using h.map_sMatrix_fix_sum p ⟨x, hx_fix⟩
      simp only [dyslecticCoreQDim_inr, dyslecticCoreRep, hss]
      push_cast; rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- **Induction fusion compatibility**: free-module induction on the dyslectic locus is a ring
homomorphism into the condensed core fusion ring: `F(x₁) ⊗_cond F(x₂) = F(x₁ ⊗ x₂)`. -/
theorem induction_fusion_law {b : I} {hb : M.IsOrderTwoBoson b}
    (hp : IsDyslecticOrbitPartition hb orb fix)
    (h : IsCondensedCoreRing M orb fix hunit equiv M_cond)
    {x₁ x₂ : I} (hx₁ : x₁ ∈ M.dyslecticLocus b) (hx₂ : x₂ ∈ M.dyslecticLocus b) (z₀ : I_cond) :
    ∑ z₁ : I_cond, ∑ z₂ : I_cond,
        dyslecticCoreMult hb orb fix x₁ (equiv z₁) *
          dyslecticCoreMult hb orb fix x₂ (equiv z₂) * M_cond.fusion z₁ z₂ z₀ =
      ∑ w ∈ M.dyslecticLocus b, M.fusion x₁ x₂ w * dyslecticCoreMult hb orb fix w (equiv z₀) := by
  let m (x : I) (z : I_cond) : ℂ := dyslecticCoreMult hb orb fix x (equiv z)
  let A (z : I_cond) : ℂ := ∑ z₁, ∑ z₂, m x₁ z₁ * m x₂ z₂ * (M_cond.fusion z₁ z₂ z : ℂ)
  let B (z : I_cond) : ℂ := ∑ w ∈ M.dyslecticLocus b, (M.fusion x₁ x₂ w : ℂ) * m w z
  have hS_eq (y : I_cond) : ∑ z, A z * M_cond.sMatrix z y = ∑ z, B z * M_cond.sMatrix z y := by
    have hqy : (M_cond.qdim y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M_cond.qdim_ne_zero y)
    have hqπ : (M.qdim (dyslecticCoreRep orb fix (equiv y)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero _)
    have hLHS : ∑ z, A z * M_cond.sMatrix z y = (M_cond.qdim y : ℂ) *
        (((∑ z₁, m x₁ z₁ * M_cond.sMatrix z₁ y) / (M_cond.qdim y : ℂ)) *
          ((∑ z₂, m x₂ z₂ * M_cond.sMatrix z₂ y) / (M_cond.qdim y : ℂ))) := by
      have h1 : ∑ z, A z * M_cond.sMatrix z y = ∑ z₁, ∑ z₂, m x₁ z₁ * m x₂ z₂ *
          (M_cond.sMatrix z₁ y * M_cond.sMatrix z₂ y / (M_cond.qdim y : ℂ)) := by
        simp only [A, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
        rw [← (eq_div_iff hqy).mpr (by rw [mul_comm, ← M_cond.verlinde_character_law z₁ z₂ y]),
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, div_mul_div_comm, Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..,
        mul_div_assoc', mul_div_mul_left _ _ hqy, Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hRHS : ∑ z, B z * M_cond.sMatrix z y = (M_cond.qdim y : ℂ) *
        ∑ w ∈ M.dyslecticLocus b, (M.fusion x₁ x₂ w : ℂ) *
          ((∑ z, m w z * M_cond.sMatrix z y) / (M_cond.qdim y : ℂ)) := by
      simp only [B, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_assoc, mul_comm (M_cond.qdim y : ℂ), mul_assoc, mul_div_cancel₀ _ hqy,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hLHS, hRHS, h.induction_sMatrix_law hp hx₁ y, h.induction_sMatrix_law hp hx₂ y]; congr 1
    rw [Finset.sum_congr rfl fun _ hw ↦ by rw [h.induction_sMatrix_law hp hw y],
      Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
        simp [show M.fusion x₁ x₂ w = 0 by
          by_contra hne; exact hw (mem_dyslecticLocus_of_fusion hb hx₁ hx₂ hne)],
      div_mul_div_comm, eq_comm,
      show (∑ w : I, (M.fusion x₁ x₂ w : ℂ) * (M.sMatrix w (dyslecticCoreRep orb fix (equiv y)) /
          (M.qdim (dyslecticCoreRep orb fix (equiv y)) : ℂ))) =
        (∑ w : I, (M.fusion x₁ x₂ w : ℂ) * M.sMatrix w (dyslecticCoreRep orb fix (equiv y))) /
          (M.qdim (dyslecticCoreRep orb fix (equiv y)) : ℂ) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hch := M.verlinde_character_law x₁ x₂ (dyslecticCoreRep orb fix (equiv y))
    field_simp [hqπ]; linear_combination hch.symm
  have hproj (f : I_cond → ℂ) :
      ∑ y, (∑ z, f z * M_cond.sMatrix z y) * star (M_cond.sMatrix z₀ y) =
        f z₀ * (M_cond.globalDim : ℂ) := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single z₀ (fun z _ hne ↦ by
        rw [M_cond.sMatrix_orthog z z₀, ite_eq_right hne, mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      M_cond.sMatrix_orthog z₀ z₀, ite_eq_left rfl, globalDim_def]
  have hAB : A z₀ = B z₀ := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr M_cond.globalDim_ne_zero)
    (by rw [← hproj A, ← hproj B]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hS_eq y])
  apply Nat.cast_injective (R := ℂ); simpa [A, B, m, Nat.cast_sum, Nat.cast_mul] using hAB

end

/-- **Fixed-point-free uniqueness**: when `fix = ∅`, any two condensed core modular fusion rings
for `(M, orb, ∅)` are canonically equivalent via `equiv₁.trans equiv₂.symm`. -/
def equivOfFixEmpty {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M : ModularFusionRing I} {orb fix : Finset I} (hfix : fix = ∅)
    {hunit : M.unit ∈ orb} {equiv₁ : I₁ ≃ DyslecticCore orb fix}
    {equiv₂ : I₂ ≃ DyslecticCore orb fix}
    {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (h₁ : IsCondensedCoreRing M orb fix hunit equiv₁ M₁)
    (h₂ : IsCondensedCoreRing M orb fix hunit equiv₂ M₂) :
    ModularFusionRing.Equiv M₁ M₂ :=
  ModularFusionRing.equivOfSMatrixAndTwist (equiv₁.trans equiv₂.symm)
    (by simp only [_root_.Equiv.trans_apply, h₁.map_unit]
        rw [← h₂.map_unit, _root_.Equiv.symm_apply_apply])
    (fun i j ↦ by
      simp only [_root_.Equiv.trans_apply]
      conv_rhs => rw [← equiv₁.symm_apply_apply i, ← equiv₁.symm_apply_apply j]
      rcases equiv₁ i with u | p
      · rcases equiv₁ j with v | q
        · exact (h₂.map_sMatrix_orb_orb u v).trans (h₁.map_sMatrix_orb_orb u v).symm
        · subst hfix; exact (Finset.notMem_empty _ q.1.2).elim
      · subst hfix; exact (Finset.notMem_empty _ p.1.2).elim)
    (fun i ↦ by
      simp only [_root_.Equiv.trans_apply, h₂.map_twist, _root_.Equiv.apply_symm_apply,
        h₁.map_twist])

end IsCondensedCoreRing

end CondensedCore

end ModularFusionRing

/-! ### Kac--Peterson Compatibility Predicates -/

/-- Compatibility predicate asserting that a modular Verlinde fusion ring `M` on `sl2Alcove k` has
vacuum `0` and matches the level-$k$ affine $\mathfrak{sl}_2$ Kac--Peterson ribbon twists and
normalized $S$-matrix. -/
structure IsSl2KacPetersonRing (k : ℕ) (M : ModularFusionRing (sl2Alcove k)) : Prop where
  /-- The tensor unit is the vacuum weight `0`. -/
  unit_eq : M.unit = 0
  /-- Ribbon twists agree with `sl2Twist k`. -/
  twist_eq (j : sl2Alcove k) : M.twist j = sl2Twist k j
  /-- Normalized $S$-matrix agrees with `sl2SMatrix k`. -/
  sMatrix_eq (j l : sl2Alcove k) : M.sMatrix j l = (sl2SMatrix k j l : ℂ)

/-- Compatibility predicate asserting that a modular Verlinde fusion ring `M` matches the level-$k$
affine $\mathfrak{so}_{2r+1}$ ($r \ge 2$) Kac--Peterson twists and normalized $S$-matrix along
`equiv`. -/
structure IsSoOddKacPetersonRing (r k : ℕ) (hr : 2 ≤ r) {I : Type*} [Fintype I] [DecidableEq I]
    (equiv : I ≃ soOddAlcove r k) (M : ModularFusionRing I) : Prop where
  /-- The tensor unit maps to `soOddUnit r k`. -/
  unit_eq : equiv M.unit = soOddUnit r k
  /-- Ribbon twists agree with `soOddTwist r k`. -/
  twist_eq (i : I) : M.twist i = soOddTwist r k (equiv i)
  /-- Normalized $S$-matrix agrees with `soOddSMatrix r k`. -/
  sMatrix_eq (i j : I) : M.sMatrix i j = (soOddSMatrix r k (equiv i) (equiv j) : ℂ)

/-- Compatibility predicate asserting that a modular Verlinde fusion ring `M` matches the level-$k$
affine $\mathfrak{so}_{2r}$ ($r \ge 4$) Kac--Peterson twists and conjugated normalized character
$S$-matrix `star (soEvenSMatrix r k ...)` along `equiv` (reflecting the categorical Hopf-link
convention $s_{\lambda, \nu} = \overline{S^{\mathrm{KP}}_{\lambda, \nu}} / S^{\mathrm{KP}}_{0, 0}$,
which agrees with `soEvenSMatrix` at even rank and flips the sign of the imaginary sine determinant
on non-self-dual spinors at odd rank). -/
structure IsSoEvenKacPetersonRing (r k : ℕ) (hr : 4 ≤ r) {I : Type*} [Fintype I] [DecidableEq I]
    (equiv : I ≃ soEvenAlcove r k) (M : ModularFusionRing I) : Prop where
  /-- The tensor unit maps to `soEvenUnit r k`. -/
  unit_eq : equiv M.unit = soEvenUnit r k
  /-- Ribbon twists agree with `soEvenTwist r k`. -/
  twist_eq (i : I) : M.twist i = soEvenTwist r k (equiv i)
  /-- Categorical Hopf-link $S$-matrix agrees with `star (soEvenSMatrix r k ...)`. -/
  sMatrix_eq (i j : I) : M.sMatrix i j = star (soEvenSMatrix r k (equiv i) (equiv j))

/-- Compatibility predicate asserting that a modular Verlinde fusion ring `M` matches the level-$k$
affine $\mathfrak{g}_2$ Kac--Peterson twists and normalized $S$-matrix along `equiv`. -/
structure IsG2KacPetersonRing (k : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (equiv : I ≃ g2Alcove k) (M : ModularFusionRing I) : Prop where
  /-- The tensor unit maps to `g2Unit k`. -/
  unit_eq : equiv M.unit = g2Unit k
  /-- Ribbon twists agree with `g2Twist k`. -/
  twist_eq (i : I) : M.twist i = g2Twist k (equiv i)
  /-- Normalized $S$-matrix agrees with `g2SMatrix k`. -/
  sMatrix_eq (i j : I) : M.sMatrix i j = g2SMatrix k (equiv i) (equiv j)

/-! ### Consequences (under standard Lean axioms) for Affine $\mathfrak{sl}_2$ Kac--Peterson Rings
-/

/-- Explicit free-orbit transversal `{0, 2, ..., 2N - 2} ⊆ P_+^{4N}(sl_2)` for the level-$4N$
order-$2$ boson. -/
def sl2FourMulOrb (N : ℕ) : Finset (sl2Alcove (4 * N)) :=
  Finset.univ.filter fun l : sl2Alcove (4 * N) ↦ Even l.1 ∧ l.1 < 2 * N

/-- Explicit fixed-point singleton `{2N} ⊆ P_+^{4N}(sl_2)` for the level-$4N$ order-$2$ boson. -/
def sl2FourMulFix (N : ℕ) : Finset (sl2Alcove (4 * N)) := {⟨2 * N, by omega⟩}

/-- Membership characterization for `sl2FourMulOrb N`: even weights strictly below `2 * N`. -/
@[simp] lemma mem_sl2FourMulOrb {N : ℕ} {l : sl2Alcove (4 * N)} :
    l ∈ sl2FourMulOrb N ↔ Even l.1 ∧ l.1 < 2 * N := by
  simp [sl2FourMulOrb]

/-- Membership characterization for the fixed-point singleton `sl2FourMulFix N`. -/
@[simp] lemma mem_sl2FourMulFix {N : ℕ} {l : sl2Alcove (4 * N)} :
    l ∈ sl2FourMulFix N ↔ l = ⟨2 * N, by omega⟩ := by
  simp [sl2FourMulFix]

/-- The vacuum weight `0` lies in `sl2FourMulOrb N` whenever `N ≥ 1`. -/
theorem zero_mem_sl2FourMulOrb {N : ℕ} (hN : 0 < N) : (0 : sl2Alcove (4 * N)) ∈ sl2FourMulOrb N :=
  mem_sl2FourMulOrb.mpr ⟨⟨0, rfl⟩, by simp; omega⟩

/-- The free-orbit transversal `sl2FourMulOrb N` has cardinality `N`. -/
theorem sl2FourMulOrb_card (N : ℕ) : (sl2FourMulOrb N).card = N := by
  conv_rhs => rw [← Finset.card_fin N]
  refine Finset.card_bij (fun l hl ↦ ⟨l.1 / 2, by have := (mem_sl2FourMulOrb.mp hl).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_) fun i _ ↦
      ⟨⟨2 * i.1, by omega⟩, mem_sl2FourMulOrb.mpr ⟨⟨i.1, by dsimp; omega⟩, by dsimp; omega⟩,
        Fin.ext (by simp)⟩
  rcases (mem_sl2FourMulOrb.mp ha).1 with ⟨p, hp⟩
  rcases (mem_sl2FourMulOrb.mp hb).1 with ⟨q, hq⟩
  have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)

/-- The fixed-point set `sl2FourMulFix N` has cardinality `1`. -/
@[simp] theorem sl2FourMulFix_card (N : ℕ) : (sl2FourMulFix N).card = 1 := Finset.card_singleton _

/-- The level-$4N$ condensed core carrier has rank `N + 2`. -/
theorem card_dyslecticCore_sl2FourMul (N : ℕ) :
    Fintype.card (ModularFusionRing.DyslecticCore (sl2FourMulOrb N) (sl2FourMulFix N)) = N + 2 := by
  rw [ModularFusionRing.card_dyslecticCore, sl2FourMulOrb_card, sl2FourMulFix_card]

namespace IsSl2KacPetersonRing

/-- Every quantum dimension of an `IsSl2KacPetersonRing k M` agrees with `sl2QDim k`. -/
theorem qdim_eq {k : ℕ} {M : ModularFusionRing (sl2Alcove k)} (hM : IsSl2KacPetersonRing k M)
    (j : sl2Alcove k) : M.qdim j = sl2QDim k j :=
  Complex.ofReal_injective (by rw [← M.sMatrix_unit_left, hM.unit_eq, hM.sMatrix_eq,
    sl2SMatrix_zero_left])

/-- The global dimension of an `IsSl2KacPetersonRing k M` is `(k + 2) / (2 sin²(π / (k + 2)))`. -/
theorem globalDim_eq {k : ℕ} {M : ModularFusionRing (sl2Alcove k)}
    (hM : IsSl2KacPetersonRing k M) :
    M.globalDim = ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) := by
  rw [ModularFusionRing.globalDim_def]; simp_rw [hM.qdim_eq]; exact sl2_sum_qdim_sq k

/-- Every simple object in an `IsSl2KacPetersonRing k M` is self-dual (`M.dual j = j`). -/
theorem dual_eq_self {k : ℕ} {M : ModularFusionRing (sl2Alcove k)}
    (hM : IsSl2KacPetersonRing k M) (j : sl2Alcove k) : M.dual j = j := by
  have h1 : (M.fusion j j M.unit : ℂ) = 1 := by
    rw [M.verlinde j j M.unit, ← ModularFusionRing.globalDim_def]
    have horth := M.sMatrix_orthog j j
    rw [ite_eq_left rfl, ← ModularFusionRing.globalDim_def] at horth
    rw [show (∑ x, M.sMatrix j x * M.sMatrix j x * star (M.sMatrix M.unit x) / (M.qdim x : ℂ)) =
        (M.globalDim : ℂ) by
      rw [← horth]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)),
        hM.sMatrix_eq j x, Complex.conj_ofReal],
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero)]
  have hnat : M.fusion j j M.unit = 1 := by exact_mod_cast h1
  rw [M.fusion_dual] at hnat; by_contra hne; simp [Ne.symm hne] at hnat

/-- At level `k = 4N` (`N ≥ 1`), `sl2Boson N` is an order-$2$ boson in every
`IsSl2KacPetersonRing (4 * N) M`. -/
theorem isOrderTwoBoson_fourMul {N : ℕ} (hN : 0 < N)
    {M : ModularFusionRing (sl2Alcove (4 * N))} (hM : IsSl2KacPetersonRing (4 * N) M) :
    M.IsOrderTwoBoson (sl2Boson N) := by
  refine ⟨by rw [hM.unit_eq]; exact sl2Boson_ne_zero hN,
    by rw [hM.qdim_eq, sl2QDim_sl2Boson], ?_, by rw [hM.twist_eq, sl2Twist_sl2Boson]⟩
  have h1 : (M.fusion (sl2Boson N) (sl2Boson N) M.unit : ℂ) = 1 := by
    rw [M.verlinde, ← ModularFusionRing.globalDim_def,
      show (∑ x, M.sMatrix (sl2Boson N) x * M.sMatrix (sl2Boson N) x * star (M.sMatrix M.unit x) /
          (M.qdim x : ℂ)) = (M.globalDim : ℂ) by
        rw [ModularFusionRing.globalDim_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)),
          hM.sMatrix_eq, sl2SMatrix_sl2Boson, ← hM.qdim_eq]
        have hsq : ((-1 : ℂ) ^ x.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        push_cast; linear_combination (M.qdim x : ℂ) ^ 2 * hsq,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero)]
  exact_mod_cast h1

/-- At level `k = 4N` (`N ≥ 1`), the boson fusion action is reflection `l ↦ 4N - l`. -/
theorem act_fourMul {N : ℕ} (hN : 0 < N) {M : ModularFusionRing (sl2Alcove (4 * N))}
    (hM : IsSl2KacPetersonRing (4 * N) M) (l : sl2Alcove (4 * N)) :
    (hM.isOrderTwoBoson_fourMul hN).act l = ⟨4 * N - l.1, by omega⟩ := by
  refine (hM.isOrderTwoBoson_fourMul hN).act_eq_of_fusion_ne_zero ?_
  have h1 : (M.fusion (sl2Boson N) l ⟨4 * N - l.1, by omega⟩ : ℂ) = 1 := by
    rw [M.verlinde, ← ModularFusionRing.globalDim_def]
    have horth := M.sMatrix_orthog l l
    rw [ite_eq_left rfl, ← ModularFusionRing.globalDim_def] at horth
    rw [show (∑ x, M.sMatrix (sl2Boson N) x * M.sMatrix l x *
          star (M.sMatrix ⟨4 * N - l.1, by omega⟩ x) / (M.qdim x : ℂ)) = (M.globalDim : ℂ) by
      rw [← horth]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
      rw [hM.sMatrix_eq (sl2Boson N) x, sl2SMatrix_sl2Boson, ← hM.qdim_eq x,
        hM.sMatrix_eq ⟨4 * N - l.1, by omega⟩ x, sl2SMatrix_fourMul_reflect,
        show star (((-1 : ℝ) ^ x.1 * sl2SMatrix (4 * N) l x : ℝ) : ℂ) =
          (-1 : ℂ) ^ x.1 * star (M.sMatrix l x) by
          rw [hM.sMatrix_eq l x, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
          push_cast; rfl]
      have hsq : ((-1 : ℂ) ^ x.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast; field_simp [hq]; linear_combination M.sMatrix l x * star (M.sMatrix l x) * hsq,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero)]
  have hnat : M.fusion (sl2Boson N) l ⟨4 * N - l.1, by omega⟩ = 1 := by exact_mod_cast h1
  omega

/-- At level `k = 4N` (`N ≥ 1`), the dyslectic locus of `sl2Boson N` consists of all even weights.
-/
theorem dyslecticLocus_fourMul {N : ℕ} {M : ModularFusionRing (sl2Alcove (4 * N))}
    (hM : IsSl2KacPetersonRing (4 * N) M) :
    M.dyslecticLocus (sl2Boson N) =
      Finset.univ.filter fun l : sl2Alcove (4 * N) ↦ Even l.1 := by
  ext l; simp only [ModularFusionRing.mem_dyslecticLocus, Finset.mem_filter, Finset.mem_univ,
    true_and, hM.sMatrix_eq, sl2SMatrix_sl2Boson, hM.qdim_eq]
  refine ⟨fun h ↦ ?_, fun heven ↦ by rw [heven.neg_one_pow, one_mul]⟩
  have hpow : (-1 : ℝ) ^ l.1 = 1 := mul_right_cancel₀ (sl2QDim_pos (4 * N) l).ne'
    (by simpa only [one_mul] using Complex.ofReal_injective h)
  by_contra hodd; rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hpow; norm_num at hpow

/-- `(sl2FourMulOrb N, sl2FourMulFix N)` is a dyslectic orbit-fixed partition for the level-$4N$
order-$2$ boson. -/
theorem isDyslecticOrbitPartition_fourMul {N : ℕ} (hN : 0 < N)
    {M : ModularFusionRing (sl2Alcove (4 * N))} (hM : IsSl2KacPetersonRing (4 * N) M) :
    ModularFusionRing.IsDyslecticOrbitPartition (hM.isOrderTwoBoson_fourMul hN)
      (sl2FourMulOrb N) (sl2FourMulFix N) := ⟨
  by ext x; simp only [mem_sl2FourMulFix, Finset.mem_filter, hM.dyslecticLocus_fourMul,
       Finset.mem_univ, true_and, hM.act_fourMul hN]
     exact ⟨by rintro rfl; exact ⟨⟨N, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩,
       fun ⟨_, hf⟩ ↦ Fin.ext (by have := congrArg Fin.val hf; dsimp at this ⊢; omega)⟩,
  Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
    rcases Finset.mem_image.mp hy₂ with ⟨u, hu, rfl⟩; rw [hM.act_fourMul hN] at hy₁
    have h1 := (mem_sl2FourMulOrb.mp hy₁).2; have h2 := (mem_sl2FourMulOrb.mp hu).2
    dsimp at h1; omega,
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rw [mem_sl2FourMulFix.mp hx₂] at hx₁
    have := (mem_sl2FourMulOrb.mp hx₁).2; dsimp at this; omega,
  by ext x; simp only [Finset.mem_union, Finset.mem_image, mem_sl2FourMulOrb, mem_sl2FourMulFix,
       hM.dyslecticLocus_fourMul, Finset.mem_filter, Finset.mem_univ, true_and]
     refine ⟨?_, fun ⟨p, hp⟩ ↦ ?_⟩
     · rintro ((⟨hx, _⟩ | ⟨u, ⟨⟨p, hp⟩, _⟩, rfl⟩) | rfl)
       · exact hx
       · rw [hM.act_fourMul hN]; exact ⟨2 * N - p, by dsimp; omega⟩
       · exact ⟨N, by dsimp; omega⟩
     · rcases lt_trichotomy x.1 (2 * N) with hlt | heq | hgt
       · exact Or.inl (Or.inl ⟨⟨p, hp⟩, hlt⟩)
       · exact Or.inr (Fin.ext heq)
       · exact Or.inl (Or.inr ⟨⟨4 * N - x.1, by omega⟩,
           ⟨⟨2 * N - p, by dsimp; omega⟩, by dsimp; omega⟩,
           by rw [hM.act_fourMul hN]; exact Fin.ext (by dsimp; omega)⟩)⟩

/-- The level-$4N$ condensed core dimension equals `(4N + 2) / (8 sin²(π / (4N + 2)))`. -/
theorem sum_dyslecticCoreQDim_sq_fourMul {N : ℕ} (hN : 0 < N)
    {M : ModularFusionRing (sl2Alcove (4 * N))} (hM : IsSl2KacPetersonRing (4 * N) M) :
    ∑ y : ModularFusionRing.DyslecticCore (sl2FourMulOrb N) (sl2FourMulFix N),
        M.dyslecticCoreQDim (sl2FourMulOrb N) (sl2FourMulFix N) y ^ 2 =
      (((4 * N : ℕ) : ℝ) + 2) / (8 * Real.sin (Real.pi / (((4 * N : ℕ) : ℝ) + 2)) ^ 2) := by
  rw [ModularFusionRing.sum_dyslecticCoreQDim_sq (hM.isDyslecticOrbitPartition_fourMul hN),
    hM.globalDim_eq]; ring

/-- At odd level `2n + 1`, the adjoint even-spin subset `sl2AdjointSet n` is closed under fusion
in every `IsSl2KacPetersonRing (2 * n + 1) M`. -/
theorem adjoint_closed {n : ℕ} {M : ModularFusionRing (sl2Alcove (2 * n + 1))}
    (hM : IsSl2KacPetersonRing (2 * n + 1) M) {a b : sl2Alcove (2 * n + 1)}
    (ha : a ∈ sl2AdjointSet n) (hb : b ∈ sl2AdjointSet n) (c : sl2Alcove (2 * n + 1))
    (hpos : M.fusion a b c ≠ 0) : c ∈ sl2AdjointSet n := by
  by_contra hc
  have hodd : Odd c.1 := Nat.not_even_iff_odd.mp (by simpa only [mem_sl2AdjointSet_iff] using hc)
  let f : sl2Alcove (2 * n + 1) → ℂ := fun x ↦
    M.sMatrix a x * M.sMatrix b x * star (M.sMatrix c x) / (M.qdim x : ℂ)
  have hf_rev (x : sl2Alcove (2 * n + 1)) : f x.rev = -f x := by
    simp only [f, hM.sMatrix_eq, hM.qdim_eq, Complex.star_def, Complex.conj_ofReal]
    rw [sl2SMatrix_symm _ a, sl2SMatrix_reflect, sl2SMatrix_symm _ x,
      sl2SMatrix_symm _ b, sl2SMatrix_reflect, sl2SMatrix_symm _ x,
      sl2SMatrix_symm _ c, sl2SMatrix_reflect, sl2SMatrix_symm _ x,
      sl2QDim_def, sl2SMatrix_symm _ 0, sl2SMatrix_reflect, sl2SMatrix_symm _ x, ← sl2QDim_def,
      (mem_sl2AdjointSet_iff.mp ha).neg_one_pow, (mem_sl2AdjointSet_iff.mp hb).neg_one_pow,
      hodd.neg_one_pow]
    simp only [Fin.val_zero, pow_zero, one_mul, neg_one_mul, Complex.ofReal_neg]; ring
  have hsum_neg : ∑ x : sl2Alcove (2 * n + 1), f x = -(∑ x : sl2Alcove (2 * n + 1), f x) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _
      fun x ↦ by dsimp; rw [hf_rev x, neg_neg]
  have hsum0 : ∑ x : sl2Alcove (2 * n + 1), f x = 0 :=
    (mul_eq_zero.mp (by linear_combination hsum_neg : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
  have hfc : (M.fusion a b c : ℂ) = 0 := by
    rw [M.verlinde a b c]; change ((∑ m, M.qdim m ^ 2 : ℝ) : ℂ)⁻¹ * (∑ x, f x) = 0
    rw [hsum0, mul_zero]
  exact hpos (by exact_mod_cast hfc)

/-- Restriction of an odd-level `IsSl2KacPetersonRing (2 * n + 1) M` to its adjoint even-spin
modular fusion subring `PSU(2)_{2n+1}` on `sl2AdjointSet n`. -/
noncomputable def adjointRestrict {n : ℕ} {M : ModularFusionRing (sl2Alcove (2 * n + 1))}
    (hM : IsSl2KacPetersonRing (2 * n + 1) M) :
    ModularFusionRing (sl2AdjointSet n) :=
  M.restrict (sl2AdjointSet n)
    (by rw [hM.unit_eq, mem_sl2AdjointSet_iff]; exact ⟨0, rfl⟩)
    (fun i hi ↦ by rwa [hM.dual_eq_self i])
    (fun i hi j hj k hne ↦ hM.adjoint_closed hi hj k hne)
    (fun i hi j hj ↦ by
      have horth := congrArg Complex.ofReal (sl2SMatrix_adjoint_orthog n hi hj)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
        Complex.ofReal_zero] at horth
      convert horth using 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hM.sMatrix_eq i l, hM.sMatrix_eq j l, Complex.star_def, Complex.conj_ofReal]
      · split_ifs
        · simp_rw [hM.qdim_eq]; rw [Complex.ofReal_sum]
        · rfl)

/-- The restricted adjoint subring `PSU(2)_{2n+1}` has rank `n + 1`. -/
theorem adjointRestrict_card (n : ℕ) : Fintype.card (sl2AdjointSet n) = n + 1 := by
  rw [Fintype.card_coe, sl2AdjointSet_card]

/-- The restricted adjoint subring `PSU(2)_{2n+1}` has global dimension
`(2n + 3) / (4 sin²(π / (2n + 3)))`. -/
theorem adjointRestrict_globalDim {n : ℕ} {M : ModularFusionRing (sl2Alcove (2 * n + 1))}
    (hM : IsSl2KacPetersonRing (2 * n + 1) M) :
    hM.adjointRestrict.globalDim =
      (2 * (n : ℝ) + 3) / (4 * Real.sin (Real.pi / (2 * (n : ℝ) + 3)) ^ 2) := by
  rw [adjointRestrict, ModularFusionRing.restrict_globalDim]; simp_rw [hM.qdim_eq]
  rw [sl2_adjoint_sum_qdim_sq n,
    show ((2 * n + 1 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) + 3 by push_cast; ring]

end IsSl2KacPetersonRing

/-! ### Consequences (under standard Lean axioms) for Affine $\mathfrak{so}_{2r}$ and
$\mathrm{Spin}(8)_1$ -/

private lemma spin8Level1_unit_eq : ModularFusionRing.spin8Level1.unit = (0, 0) := rfl
private lemma spin8Level1_twist_eq (p : ZMod 2 × ZMod 2) :
    ModularFusionRing.spin8Level1.twist p = if p = (0, 0) then 1 else -1 := rfl
private lemma spin8Level1_sMatrix_eq (p q : ZMod 2 × ZMod 2) :
    ModularFusionRing.spin8Level1.sMatrix p q =
      if p = (0, 0) ∨ q = (0, 0) ∨ p = q then 1 else -1 := rfl

namespace IsSoEvenKacPetersonRing

/-- At level `k = 4` (`r ≥ 4`), the vector weight `soEvenBoson r 4` pulls back to an order-$2$
boson in every `IsSoEvenKacPetersonRing r 4 hr equiv M`. -/
theorem isOrderTwoBoson_level4 {r : ℕ} {hr : 4 ≤ r} {I : Type*} [Fintype I] [DecidableEq I]
    {equiv : I ≃ soEvenAlcove r 4} {M : ModularFusionRing I}
    (hM : IsSoEvenKacPetersonRing r 4 hr equiv M) :
    M.IsOrderTwoBoson (equiv.symm (soEvenBoson r 4)) := by
  set b : I := equiv.symm (soEvenBoson r 4)
  have hbq : M.qdim b = 1 := Complex.ofReal_injective (by
    rw [← M.sMatrix_unit_right, hM.sMatrix_eq, Equiv.apply_symm_apply, hM.unit_eq,
      soEvenSMatrix_level4_boson_even (by omega) _ (fun _ ↦ ⟨0, rfl⟩),
      ← hM.unit_eq, ← hM.sMatrix_eq, M.sMatrix_unit_left, M.qdim_unit])
  have hs_pm (x : I) : M.sMatrix b x = (M.qdim x : ℂ) ∨ M.sMatrix b x = -(M.qdim x : ℂ) := by
    have hpar := (equiv x).2.1
    by_cases h0 : Even ((equiv x).1 ⟨0, by omega⟩)
    · exact Or.inl (by rw [hM.sMatrix_eq, Equiv.apply_symm_apply,
        soEvenSMatrix_level4_boson_even (by omega) _ fun a ↦ by
          rw [Int.even_iff] at h0 ⊢; rw [hpar a ⟨0, by omega⟩, h0],
        ← hM.unit_eq, ← hM.sMatrix_eq, M.sMatrix_unit_left])
    · have h0o : Odd ((equiv x).1 ⟨0, by omega⟩) := Int.not_even_iff_odd.mp h0
      exact Or.inr (by rw [hM.sMatrix_eq, Equiv.apply_symm_apply,
        soEvenSMatrix_level4_boson_odd (by omega) _ fun a ↦ by
          rw [Int.odd_iff] at h0o ⊢; rw [hpar a ⟨0, by omega⟩, h0o],
        star_neg, ← hM.unit_eq, ← hM.sMatrix_eq, M.sMatrix_unit_left])
  refine ⟨fun h ↦ soEvenBoson_ne_unit (r := r) (k := 4) (by omega) (by decide)
      (by have h' := congrArg equiv h; rwa [Equiv.apply_symm_apply, hM.unit_eq] at h'),
    hbq, ?_, by rw [hM.twist_eq, Equiv.apply_symm_apply, soEvenTwist_level4_boson]⟩
  have h1 : (M.fusion b b M.unit : ℂ) = 1 := by
    rw [M.verlinde b b M.unit, ← ModularFusionRing.globalDim_def,
      show (∑ x, M.sMatrix b x * M.sMatrix b x * star (M.sMatrix M.unit x) / (M.qdim x : ℂ)) =
          (M.globalDim : ℂ) by
        rw [ModularFusionRing.globalDim_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)),
          Complex.ofReal_pow, sq]
        rcases hs_pm x with h | h; · rw [h]
        · rw [h]; ring,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero)]
  exact_mod_cast h1

/-- At level `k = 4` (`r ≥ 4`), `equiv.symm (soEvenBoson r 4)` is also an order-$2$ boson in the
braiding reversal `M.rev`. -/
theorem isOrderTwoBoson_level4_rev {r : ℕ} {hr : 4 ≤ r} {I : Type*} [Fintype I] [DecidableEq I]
    {equiv : I ≃ soEvenAlcove r 4} {M : ModularFusionRing I}
    (hM : IsSoEvenKacPetersonRing r 4 hr equiv M) :
    M.rev.IsOrderTwoBoson (equiv.symm (soEvenBoson r 4)) :=
  hM.isOrderTwoBoson_level4.rev

/-- **Verlinde identification of $\mathrm{Spin}(8)_1$**: any `IsSoEvenKacPetersonRing` at
`(r, k) = (4, 1)` is equivalent to `ModularFusionRing.spin8Level1`. -/
def equivSpin8Level1 {I : Type*} [Fintype I] [DecidableEq I] {hr : 4 ≤ 4}
    {equiv : I ≃ soEvenAlcove 4 1} {M : ModularFusionRing I}
    (hM : IsSoEvenKacPetersonRing 4 1 hr equiv M) :
    ModularFusionRing.Equiv M ModularFusionRing.spin8Level1 :=
  ModularFusionRing.equivOfSMatrixAndTwist (equiv.trans soEvenAlcove41Equiv)
    (by simp [Equiv.trans_apply, hM.unit_eq, spin8Level1_unit_eq])
    (fun i j ↦ by
      simp only [Equiv.trans_apply, spin8Level1_sMatrix_eq, hM.sMatrix_eq, soEvenSMatrix_4_1]
      have hi : soEvenAlcove41Equiv (equiv i) = (0, 0) ↔ equiv i = soEvenUnit 4 1 := by
        rw [← soEvenAlcove41Equiv_unit]; exact soEvenAlcove41Equiv.injective.eq_iff
      have hj : soEvenAlcove41Equiv (equiv j) = (0, 0) ↔ equiv j = soEvenUnit 4 1 := by
        rw [← soEvenAlcove41Equiv_unit]; exact soEvenAlcove41Equiv.injective.eq_iff
      simp only [hi, hj, soEvenAlcove41Equiv.injective.eq_iff, apply_ite star, star_one, star_neg])
    (fun i ↦ by
      simp only [Equiv.trans_apply, spin8Level1_twist_eq, hM.twist_eq, soEvenTwist_4_1]
      have hi : soEvenAlcove41Equiv (equiv i) = (0, 0) ↔ equiv i = soEvenUnit 4 1 := by
        rw [← soEvenAlcove41Equiv_unit]; exact soEvenAlcove41Equiv.injective.eq_iff
      simp only [hi])

end IsSoEvenKacPetersonRing

/-- Positive witness: `ModularFusionRing.spin8Level1` satisfies `IsSoEvenKacPetersonRing 4 1`. -/
theorem spin8Level1_isSoEvenKacPetersonRing_4_1 :
    IsSoEvenKacPetersonRing 4 1 (le_refl 4) soEvenAlcove41Equiv.symm
      ModularFusionRing.spin8Level1 where
  unit_eq := soEvenAlcove41Equiv.symm_apply_eq.mpr soEvenAlcove41Equiv_unit.symm
  twist_eq p := by
    rw [spin8Level1_twist_eq, soEvenTwist_4_1]
    simp only [show soEvenAlcove41Equiv.symm p = soEvenUnit 4 1 ↔ p = (0, 0) by
      rw [soEvenAlcove41Equiv.symm_apply_eq, soEvenAlcove41Equiv_unit]]
  sMatrix_eq p q := by
    rw [spin8Level1_sMatrix_eq, soEvenSMatrix_4_1]
    have h0 (x) : soEvenAlcove41Equiv.symm x = soEvenUnit 4 1 ↔ x = (0, 0) := by
      rw [soEvenAlcove41Equiv.symm_apply_eq, soEvenAlcove41Equiv_unit]
    simp only [h0, soEvenAlcove41Equiv.symm.injective.eq_iff, apply_ite star, star_one, star_neg]

/-! ### Level-$8$ $\mathfrak{sl}_2$ Condensed Fibonacci Core Verification -/

private lemma sin_pi_div_ten : Real.sin (Real.pi / 10) = 1 / (2 * Real.goldenRatio) := by
  have hcos : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]; ring
  have hsin : Real.sin (Real.pi / 10) = (Real.goldenRatio - 1) / 2 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) by ring, Real.sin_pi_div_two_sub,
      Real.cos_two_mul, hcos]; linarith [Real.goldenRatio_sq]
  rw [hsin, eq_div_iff (by positivity : (2 * Real.goldenRatio : ℝ) ≠ 0)]
  linarith [Real.goldenRatio_sq]

private lemma sl2QDim_eight_two : sl2QDim 8 2 = Real.goldenRatio ^ 2 := by
  rw [sl2QDim_eq_div_sin, show ((2 : sl2Alcove 8).1 : ℝ) = 2 from rfl,
    show Real.pi * (2 + 1) / ((8 : ℕ) + 2 : ℝ) = Real.pi / 2 - Real.pi / 5 by norm_num; ring,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_five,
    show Real.pi / ((8 : ℕ) + 2 : ℝ) = Real.pi / 10 by norm_num, sin_pi_div_ten,
    show (1 + Real.sqrt 5) / 4 = Real.goldenRatio / 2 by rw [Real.goldenRatio]; ring]
  field_simp [Real.goldenRatio_ne_zero]

private lemma sl2QDim_eight_four_div_two : sl2QDim 8 4 / 2 = Real.goldenRatio := by
  rw [sl2QDim_eq_div_sin, show ((4 : sl2Alcove 8).1 : ℝ) = 4 from rfl,
    show Real.pi * (4 + 1) / ((8 : ℕ) + 2 : ℝ) = Real.pi / 2 by norm_num; ring, Real.sin_pi_div_two,
    show Real.pi / ((8 : ℕ) + 2 : ℝ) = Real.pi / 10 by norm_num, sin_pi_div_ten]
  field_simp [Real.goldenRatio_ne_zero]

private lemma sl2SMatrix_eq_div_sin_eight (i j : sl2Alcove 8) :
    sl2SMatrix 8 i j =
      Real.sin (Real.pi * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / 10) / Real.sin (Real.pi / 10) := by
  rw [sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one, Nat.cast_ofNat,
    show (8 : ℝ) + 2 = 10 by norm_num]
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma sl2SMatrix_eight_two_two : sl2SMatrix 8 2 2 = 1 := by
  rw [sl2SMatrix_eq_div_sin_eight, show ((2 : sl2Alcove 8).1 : ℝ) = 2 from rfl,
    show Real.pi * (2 + 1) * (2 + 1) / 10 = Real.pi - Real.pi / 10 by ring, Real.sin_pi_sub,
    sin_pi_div_ten]; exact div_self (by positivity)

private lemma sl2SMatrix_eight_two_four_div_two : sl2SMatrix 8 2 4 / 2 = -Real.goldenRatio := by
  rw [sl2SMatrix_eq_div_sin_eight, show ((2 : sl2Alcove 8).1 : ℝ) = 2 from rfl,
    show ((4 : sl2Alcove 8).1 : ℝ) = 4 from rfl,
    show Real.pi * (2 + 1) * (4 + 1) / 10 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two, sin_pi_div_ten]; field_simp [Real.goldenRatio_ne_zero]

private lemma sl2SMatrix_eight_four_four_div_two : sl2SMatrix 8 4 4 / 2 = Real.goldenRatio := by
  rw [sl2SMatrix_eq_div_sin_eight, show ((4 : sl2Alcove 8).1 : ℝ) = 4 from rfl,
    show Real.pi * (4 + 1) * (4 + 1) / 10 = Real.pi / 2 + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_pi_div_two, sin_pi_div_ten]; field_simp [Real.goldenRatio_ne_zero]

private lemma fibonacci_unit_eq : ModularFusionRing.fibonacci.unit = false := rfl
private lemma fibonacci_qdim_eq (b : Bool) :
    ModularFusionRing.fibonacci.qdim b = if b then Real.goldenRatio else 1 := rfl
private lemma fibonacci_twist_eq (b : Bool) :
    ModularFusionRing.fibonacci.twist b =
      if b then Complex.exp (4 * Real.pi * Complex.I / 5) else 1 := rfl
private lemma fibonacci_sMatrix_eq (a b : Bool) :
    ModularFusionRing.fibonacci.sMatrix a b = match a, b with
      | false, false => 1 | false, true | true, false => (Real.goldenRatio : ℂ)
      | true, true => -1 := rfl

/-- Explicit equality `sl2FourMulOrb 2 = {0, 2}` at level `8`. -/
theorem sl2FourMulOrb_two_eq : sl2FourMulOrb 2 = ({0, 2} : Finset (sl2Alcove 8)) := by
  ext l; simp only [mem_sl2FourMulOrb, Finset.mem_insert, Finset.mem_singleton]
  fin_cases l <;> decide

/-- Explicit equality `sl2FourMulFix 2 = {4}` at level `8`. -/
theorem sl2FourMulFix_two_eq : sl2FourMulFix 2 = ({4} : Finset (sl2Alcove 8)) := by
  ext l; simp only [mem_sl2FourMulFix, Finset.mem_singleton]; rfl

/-- `({0, 2}, {4})` is a dyslectic orbit-fixed partition for `sl2Boson 2` in any
`IsSl2KacPetersonRing 8 M`. -/
theorem isDyslecticOrbitPartition_sl2_eight {M : ModularFusionRing (sl2Alcove 8)}
    (hM : IsSl2KacPetersonRing 8 M) :
    ModularFusionRing.IsDyslecticOrbitPartition
      (hM.isOrderTwoBoson_fourMul (N := 2) (by decide))
      ({0, 2} : Finset (sl2Alcove 8)) ({4} : Finset (sl2Alcove 8)) := by
  rw [← sl2FourMulOrb_two_eq, ← sl2FourMulFix_two_eq]
  exact hM.isDyslecticOrbitPartition_fourMul (N := 2) (by decide)

/-- Explicit bijection between `Bool × Bool` (the carrier of `(Fib ⊠ Fib)^rev`) and the level-$8$
$\mathfrak{sl}_2$ dyslectic core carrier `DyslecticCore {0, 2} {4}`. -/
def fibProdRevSl2EightEquiv :
    Bool × Bool ≃
      ModularFusionRing.DyslecticCore ({0, 2} : Finset (sl2Alcove 8))
        ({4} : Finset (sl2Alcove 8)) where
  toFun
    | (false, false) => Sum.inl ⟨0, by simp⟩
    | (true, true) => Sum.inl ⟨2, by simp⟩
    | (true, false) => Sum.inr (⟨4, by simp⟩, false)
    | (false, true) => Sum.inr (⟨4, by simp⟩, true)
  invFun
    | Sum.inl ⟨u, _⟩ => if u = 0 then (false, false) else (true, true)
    | Sum.inr (_, false) => (true, false)
    | Sum.inr (_, true) => (false, true)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide
  right_inv y := by
    rcases y with ⟨u, hu⟩ | ⟨⟨x, hx⟩, b⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rfl
      · have hne : (2 : sl2Alcove 8) ≠ 0 := by decide
        simp [hne]
    · simp only [Finset.mem_singleton] at hx
      subst hx
      cases b <;> rfl

/-- `(Fib ⊠ Fib)^rev` satisfies `IsCondensedCoreRing` over every `IsSl2KacPetersonRing 8 M` for
the explicit dyslectic orbit-fixed partition `({0, 2}, {4})`. -/
theorem fibProdRev_isCondensedCoreRing_sl2_eight
    {M : ModularFusionRing (sl2Alcove 8)} (hM : IsSl2KacPetersonRing 8 M) :
    ModularFusionRing.IsCondensedCoreRing M
      ({0, 2} : Finset (sl2Alcove 8)) ({4} : Finset (sl2Alcove 8))
      (by rw [hM.unit_eq]; simp) fibProdRevSl2EightEquiv
      (ModularFusionRing.fibonacci.deligneProd ModularFusionRing.fibonacci).rev := by
  have hstar : star (Complex.exp (4 * Real.pi * Complex.I / 5)) =
      Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hstar2 : star (Complex.exp (4 * Real.pi * Complex.I / 5) *
        Complex.exp (4 * Real.pi * Complex.I / 5)) = Complex.exp (2 * Real.pi * Complex.I / 5) := by
    rw [star_mul', hstar, ← Complex.exp_add,
      show (-(4 : ℂ) * Real.pi * Complex.I / 5) + (-(4 : ℂ) * Real.pi * Complex.I / 5) =
        (2 * Real.pi * Complex.I / 5) - 2 * Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have h20 : (2 : sl2Alcove 8) ≠ 0 := by decide
  have hφsq : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change fibProdRevSl2EightEquiv (ModularFusionRing.fibonacci.unit,
      ModularFusionRing.fibonacci.unit) = _
    rw [fibonacci_unit_eq]; exact congrArg Sum.inl (Subtype.ext hM.unit_eq.symm)
  · rintro ⟨a, b⟩
    simp only [ModularFusionRing.rev_qdim, ModularFusionRing.deligneProd_qdim, fibonacci_qdim_eq]
    cases a <;> cases b <;>
      simp only [fibProdRevSl2EightEquiv, Equiv.coe_fn_mk, ModularFusionRing.dyslecticCoreQDim_inl,
        ModularFusionRing.dyslecticCoreQDim_inr, hM.qdim_eq, Bool.false_eq_true, ↓reduceIte,
        mul_one, one_mul, sl2QDim_zero, sl2QDim_eight_two, sl2QDim_eight_four_div_two, sq]
  · rintro ⟨a, b⟩
    have ht2 : sl2Twist 8 2 = Complex.exp (2 * Real.pi * Complex.I / 5) := sl2Twist_eight_two
    have ht4 : sl2Twist 8 4 = Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) :=
      sl2Twist_eight_four
    simp only [ModularFusionRing.rev_twist, ModularFusionRing.deligneProd_twist, fibonacci_twist_eq]
    cases a <;> cases b <;>
      simp only [fibProdRevSl2EightEquiv, Equiv.coe_fn_mk,
        ModularFusionRing.dyslecticCoreTwist_inl, ModularFusionRing.dyslecticCoreTwist_inr,
        hM.twist_eq, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, star_one,
        sl2Twist_eight_zero, ht2, ht4, hstar, hstar2]
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp only [fibProdRevSl2EightEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, h20,
        ModularFusionRing.rev_sMatrix, ModularFusionRing.deligneProd_sMatrix, fibonacci_sMatrix_eq,
        hM.sMatrix_eq, sl2SMatrix_zero_left, sl2SMatrix_zero_right, sl2QDim_zero,
        sl2QDim_eight_two, sl2SMatrix_eight_two_two, Complex.star_def, map_mul, map_one, map_neg,
        Complex.conj_ofReal, Complex.ofReal_one, sq] <;> push_cast <;> ring
  · rintro ⟨u, hu⟩ ⟨⟨f, hf⟩, ε⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hf; subst hf
    have h04 : (sl2SMatrix 8 0 4 : ℂ) / 2 = (Real.goldenRatio : ℂ) := by
      simpa [sl2SMatrix_zero_left] using congrArg Complex.ofReal sl2QDim_eight_four_div_two
    have h24 : (sl2SMatrix 8 2 4 : ℂ) / 2 = -(Real.goldenRatio : ℂ) := by
      simpa using congrArg Complex.ofReal sl2SMatrix_eight_two_four_div_two
    rcases hu with rfl | rfl <;> cases ε <;>
      simp only [fibProdRevSl2EightEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, h20,
        ModularFusionRing.rev_sMatrix, ModularFusionRing.deligneProd_sMatrix, fibonacci_sMatrix_eq,
        hM.sMatrix_eq, h04, h24, Complex.star_def, map_mul, map_one, map_neg,
        Complex.conj_ofReal] <;> ring
  · rintro ⟨⟨f₁, hf₁⟩, ε₁⟩ ⟨f₂, hf₂⟩
    simp only [Finset.mem_singleton] at hf₁ hf₂; subst hf₁; subst hf₂
    have h44 : (sl2SMatrix 8 4 4 : ℂ) / 2 = (Real.goldenRatio : ℂ) := by
      simpa using congrArg Complex.ofReal sl2SMatrix_eight_four_four_div_two
    cases ε₁ <;>
      simp only [Fintype.sum_bool, fibProdRevSl2EightEquiv, Equiv.coe_fn_symm_mk,
        ModularFusionRing.rev_sMatrix, ModularFusionRing.deligneProd_sMatrix, fibonacci_sMatrix_eq,
        hM.sMatrix_eq, h44, Complex.star_def, map_mul, map_one, map_neg,
        Complex.conj_ofReal] <;> linear_combination hφsq

/-- Any condensed core modular fusion ring over `IsSl2KacPetersonRing 8 M` for `({0, 2}, {4})`
has the same $S$-matrix as `(Fib ⊠ Fib)^rev` under `equiv.trans fibProdRevSl2EightEquiv.symm`. -/
theorem map_sMatrix_fibProdRev_sl2_eight
    {M : ModularFusionRing (sl2Alcove 8)} (hM : IsSl2KacPetersonRing 8 M)
    {I_cond : Type*} [Fintype I_cond] [DecidableEq I_cond]
    {equiv : I_cond ≃ ModularFusionRing.DyslecticCore ({0, 2} : Finset (sl2Alcove 8))
        ({4} : Finset (sl2Alcove 8))}
    {M_cond : ModularFusionRing I_cond}
    (h : ModularFusionRing.IsCondensedCoreRing M ({0, 2} : Finset (sl2Alcove 8))
      ({4} : Finset (sl2Alcove 8)) (by rw [hM.unit_eq]; simp) equiv M_cond) (i j : I_cond) :
    (ModularFusionRing.fibonacci.deligneProd ModularFusionRing.fibonacci).rev.sMatrix
        ((equiv.trans fibProdRevSl2EightEquiv.symm) i)
        ((equiv.trans fibProdRevSl2EightEquiv.symm) j) = M_cond.sMatrix i j := by
  let FibRev := (ModularFusionRing.fibonacci.deligneProd ModularFusionRing.fibonacci).rev
  have hFib := fibProdRev_isCondensedCoreRing_sl2_eight hM
  let e : I_cond ≃ Bool × Bool := equiv.trans fibProdRevSl2EightEquiv.symm
  have he_q (y : I_cond) : FibRev.qdim (e y) = M_cond.qdim y := by
    simp only [FibRev, e, Equiv.trans_apply, hFib.map_qdim, Equiv.apply_symm_apply, h.map_qdim]
  have he_t (y : I_cond) : FibRev.twist (e y) = M_cond.twist y := by
    simp only [FibRev, e, Equiv.trans_apply, hFib.map_twist, Equiv.apply_symm_apply, h.map_twist]
  let y0 := e.symm (false, false); let y2 := e.symm (true, true)
  let yp := e.symm (true, false); let ym := e.symm (false, true)
  have hq (a b : Bool) : M_cond.qdim (e.symm (a, b)) = FibRev.qdim (a, b) := by rw [← he_q]; simp
  have hq0 : M_cond.qdim y0 = 1 := by simp [y0, hq, FibRev, fibonacci_qdim_eq]
  have hq2 : M_cond.qdim y2 = Real.goldenRatio ^ 2 := by
    simp only [y2, hq, FibRev, ModularFusionRing.rev_qdim, ModularFusionRing.deligneProd_qdim,
      fibonacci_qdim_eq, ite_true, sq]
  have hqp : M_cond.qdim yp = Real.goldenRatio := by simp [yp, hq, FibRev, fibonacci_qdim_eq]
  have hqm : M_cond.qdim ym = Real.goldenRatio := by simp [ym, hq, FibRev, fibonacci_qdim_eq]
  have hφ : 1 < Real.goldenRatio ∧ Real.goldenRatio < 2 := by
    have hs1 : (1 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs3 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]; exact ⟨by linarith, by linarith⟩
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hsw : h.swapEquiv.toEquiv yp = ym ∧ h.swapEquiv.toEquiv ym = yp := by
    constructor <;> exact equiv.injective (by simp [ModularFusionRing.IsCondensedCoreRing.swapEquiv,
      ModularFusionRing.equivOfSMatrixAndTwist, yp, ym, e, fibProdRevSl2EightEquiv,
      ModularFusionRing.dyslecticCoreSwap])
  have hf_sym : M_cond.fusion yp ym yp = M_cond.fusion yp ym ym := by
    have h1 := h.swapEquiv.map_fusion yp ym yp
    rw [hsw.1, hsw.2, M_cond.fusion_comm ym yp ym] at h1; exact h1.symm
  have hmul := M_cond.qdim_mul yp ym
  rw [Fintype.sum_equiv e _ (fun p ↦ (M_cond.fusion yp ym (e.symm p) : ℝ) * M_cond.qdim (e.symm p))
    (fun _ ↦ by simp), Fintype.sum_prod_type] at hmul
  simp only [Fintype.sum_bool] at hmul
  change _ = (M_cond.fusion yp ym y2 : ℝ) * M_cond.qdim y2 +
      (M_cond.fusion yp ym yp : ℝ) * M_cond.qdim yp +
      ((M_cond.fusion yp ym ym : ℝ) * M_cond.qdim ym +
        (M_cond.fusion yp ym y0 : ℝ) * M_cond.qdim y0) at hmul
  rw [hqp, hqm, hq0, hq2, hf_sym, ← sq, hφ_sq] at hmul
  have hfm : M_cond.fusion yp ym ym = 0 := by
    by_contra hne
    nlinarith [hφ.1, (Nat.one_le_cast (α := ℝ)).mpr (Nat.pos_of_ne_zero hne),
      Nat.cast_nonneg (α := ℝ) (M_cond.fusion yp ym y0),
      Nat.cast_nonneg (α := ℝ) (M_cond.fusion yp ym y2)]
  have hfc : M_cond.fusion yp ym y2 = 1 := by
    rw [hfm] at hmul; simp only [Nat.cast_zero, zero_mul, zero_add, add_zero, mul_one] at hmul
    rcases hlt2 : M_cond.fusion yp ym y2 with _ | _ | k
    · rw [hlt2] at hmul; simp only [Nat.cast_zero, zero_mul, zero_add] at hmul
      rcases le_or_gt (M_cond.fusion yp ym y0) 2 with hle | hgt
      · have : (M_cond.fusion yp ym y0 : ℝ) ≤ 2 := by exact_mod_cast hle
        linarith [hφ.1]
      · have : (3 : ℝ) ≤ M_cond.fusion yp ym y0 := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hφ.2]
    · rfl
    · rw [hlt2] at hmul; have : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
      nlinarith [hφ.1, Nat.cast_nonneg (α := ℝ) (M_cond.fusion yp ym y0)]
  have hf0 : M_cond.fusion yp ym y0 = 0 := by
    rw [hfm, hfc] at hmul
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_one, zero_add, add_zero] at hmul
    exact_mod_cast (by linarith : (M_cond.fusion yp ym y0 : ℝ) = 0)
  have hS_pm : M_cond.sMatrix yp ym = (Real.goldenRatio : ℂ) ^ 2 := by
    have hbal := M_cond.balancing yp ym
    rw [Finset.sum_eq_single y2 (fun k _ hk ↦ by
      rcases hke : e k with ⟨a, b⟩
      have heq : k = e.symm (a, b) := by rw [← hke, Equiv.symm_apply_apply]
      cases a <;> cases b <;> rw [heq] at hk ⊢
      · simp [show e.symm (false, false) = y0 from rfl, hf0]
      · simp [show e.symm (false, true) = ym from rfl, hfm]
      · simp [show e.symm (true, false) = yp from rfl, hf_sym, hfm]
      · exact (hk rfl).elim) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      hfc, Nat.cast_one, one_mul, hq2,
      show M_cond.twist ym = M_cond.twist yp by
        rw [← he_t ym, ← he_t yp]; simp [ym, yp, FibRev, fibonacci_twist_eq],
      show M_cond.twist y2 = M_cond.twist yp * M_cond.twist yp by
        rw [← he_t y2, ← he_t yp]; simp [y2, yp, FibRev, fibonacci_twist_eq],
      Complex.ofReal_pow] at hbal
    rw [hbal]; field_simp [M_cond.twist_ne_zero yp]
  have hyp : equiv.symm (Sum.inr (⟨4, by simp⟩, false)) = yp := by
    simp [yp, e, fibProdRevSl2EightEquiv]
  have hym : equiv.symm (Sum.inr (⟨4, by simp⟩, true)) = ym := by
    simp [ym, e, fibProdRevSl2EightEquiv]
  have hS_pp : M_cond.sMatrix yp yp = -1 := by
    have hsum := h.map_sMatrix_fix_sum (⟨4, by simp⟩, false) ⟨4, by simp⟩
    rw [Fintype.sum_bool, hM.sMatrix_eq,
      show (sl2SMatrix 8 4 4 : ℂ) / 2 = (Real.goldenRatio : ℂ) by
        simpa using congrArg Complex.ofReal sl2SMatrix_eight_four_four_div_two,
      hyp, hym, hS_pm] at hsum
    have hφsqC : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by exact_mod_cast hφ_sq
    linear_combination hsum - hφsqC
  have hS_mm : M_cond.sMatrix ym ym = -1 := by
    have hsw' := h.swapEquiv.map_sMatrix yp yp; rw [hsw.1, hS_pp] at hsw'; exact hsw'
  change FibRev.sMatrix (e i) (e j) = M_cond.sMatrix i j
  conv_rhs => rw [← equiv.symm_apply_apply i, ← equiv.symm_apply_apply j]
  simp only [e, Equiv.trans_apply]
  rcases equiv i with u | ⟨⟨f₁, hf₁⟩, b₁⟩ <;> rcases equiv j with v | ⟨⟨f₂, hf₂⟩, b₂⟩
  · rw [hFib.map_sMatrix_orb_orb u v, h.map_sMatrix_orb_orb u v]
  · rw [hFib.map_sMatrix_orb_fix u ⟨⟨f₂, hf₂⟩, b₂⟩, h.map_sMatrix_orb_fix u ⟨⟨f₂, hf₂⟩, b₂⟩]
  · rw [hFib.map_sMatrix_fix_orb ⟨⟨f₁, hf₁⟩, b₁⟩ v, h.map_sMatrix_fix_orb ⟨⟨f₁, hf₁⟩, b₁⟩ v]
  · simp only [Finset.mem_singleton] at hf₁ hf₂; subst hf₁; subst hf₂
    have hS_mp : M_cond.sMatrix ym yp = (Real.goldenRatio : ℂ) ^ 2 := by
      rw [M_cond.sMatrix_symm, hS_pm]
    cases b₁ <;> cases b₂ <;>
      simp [hyp, hym, hS_pp, hS_pm, hS_mp, hS_mm, FibRev, fibProdRevSl2EightEquiv,
        fibonacci_sMatrix_eq, sq]

/-- **Level-$8$ condensed core uniqueness**: every modular fusion ring satisfying
`IsCondensedCoreRing` over an `IsSl2KacPetersonRing 8 M` for `({0, 2}, {4})` is equivalent to
`(Fib ⊠ Fib)^rev`. -/
noncomputable def equivFibProdRevOfCondensedSl2Eight
    {M : ModularFusionRing (sl2Alcove 8)} (hM : IsSl2KacPetersonRing 8 M)
    {I_cond : Type*} [Fintype I_cond] [DecidableEq I_cond]
    {equiv : I_cond ≃ ModularFusionRing.DyslecticCore ({0, 2} : Finset (sl2Alcove 8)) {4}}
    {M_cond : ModularFusionRing I_cond}
    (h : ModularFusionRing.IsCondensedCoreRing M ({0, 2} : Finset (sl2Alcove 8))
      ({4} : Finset (sl2Alcove 8)) (by rw [hM.unit_eq]; simp) equiv M_cond) :
    ModularFusionRing.Equiv M_cond
      (ModularFusionRing.fibonacci.deligneProd ModularFusionRing.fibonacci).rev :=
  ModularFusionRing.equivOfSMatrixAndTwist (equiv.trans fibProdRevSl2EightEquiv.symm)
    (by simp only [Equiv.trans_apply, h.map_unit,
          ← (fibProdRev_isCondensedCoreRing_sl2_eight hM).map_unit, Equiv.symm_apply_apply])
    (map_sMatrix_fibProdRev_sl2_eight hM h)
    (fun y ↦ by have hFib := fibProdRev_isCondensedCoreRing_sl2_eight hM
                simp only [Equiv.trans_apply, hFib.map_twist, Equiv.apply_symm_apply, h.map_twist])

/-! ### Sharpness (under standard Lean axioms) and Negative Witnesses -/

private lemma semion_unit_eq : ModularFusionRing.semion.unit = 0 := rfl
private lemma semion_qdim_eq (x : ZMod 2) : ModularFusionRing.semion.qdim x = 1 := rfl
private lemma semion_fusion_eq (a b c : ZMod 2) :
    ModularFusionRing.semion.fusion a b c = if a + b = c then 1 else 0 := rfl
private lemma semion_twist_eq (x : ZMod 2) :
    ModularFusionRing.semion.twist x = if x = 0 then 1 else Complex.I := rfl
private lemma semion_sMatrix_eq (x y : ZMod 2) :
    ModularFusionRing.semion.sMatrix x y = if x = 0 ∨ y = 0 then 1 else -1 := rfl

/-- Sharpness witness (dropping `b ≠ M.unit`): the unit `M.unit` is never an order-$2$ boson. -/
theorem not_isOrderTwoBoson_unit {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) : ¬ M.IsOrderTwoBoson M.unit := fun h ↦ h.1 rfl

/-- Dropping `b ≠ M.unit` breaks the half-dimension theorem: the dyslectic locus of `M.unit` has
squared-dimension sum `dim(M) ≠ dim(M) / 2`. -/
theorem sum_dyslecticLocus_unit_ne_half_globalDim {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) : ∑ x ∈ M.dyslecticLocus M.unit, M.qdim x ^ 2 ≠ M.globalDim / 2 := by
  rw [ModularFusionRing.dyslecticLocus_unit, ← ModularFusionRing.globalDim_def]
  linarith [M.globalDim_pos]

/-- Sharpness witness (dropping `θ_b = 1`): in `ModularFusionRing.semion`, the semion `1 : ZMod 2`
is not an order-$2$ boson. -/
theorem not_isOrderTwoBoson_semion : ¬ ModularFusionRing.semion.IsOrderTwoBoson 1 := fun h ↦ by
  have ht1 := h.2.2.2; rw [semion_twist_eq, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)] at ht1
  exact absurd (congrArg Complex.im ht1) (by norm_num)

/-- The semion `1 : ZMod 2` satisfies all order-$2$ boson axioms except `θ_1 = 1` (having
`θ_1 = i`), and fails to lie in its own dyslectic locus. -/
theorem semion_one_sharp_witness :
    (1 : ZMod 2) ≠ ModularFusionRing.semion.unit ∧ ModularFusionRing.semion.qdim 1 = 1 ∧
      ModularFusionRing.semion.fusion 1 1 ModularFusionRing.semion.unit = 1 ∧
      ModularFusionRing.semion.twist 1 = Complex.I ∧
      (1 : ZMod 2) ∉ ModularFusionRing.semion.dyslecticLocus 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨by rw [semion_unit_eq]; exact h10, semion_qdim_eq 1,
    by rw [semion_unit_eq, semion_fusion_eq]; decide, by rw [semion_twist_eq, ite_eq_right h10],
    by rw [ModularFusionRing.mem_dyslecticLocus, semion_sMatrix_eq, semion_qdim_eq]
       simp only [h10, or_self, ↓reduceIte, Complex.ofReal_one]; norm_num⟩

/-- Sharpness witness (dropping `θ_b = 1` with `θ_b = -1`): the fermion `(1, 0)` in
`ModularFusionRing.spin8Level1` has twist `-1 ≠ 1` and is not an order-$2$ boson. -/
theorem not_isOrderTwoBoson_spin8Level1_fermion :
    ¬ ModularFusionRing.spin8Level1.IsOrderTwoBoson (1, 0) := fun h ↦ by
  have ht1 := h.2.2.2; rw [spin8Level1_twist_eq, ite_eq_right (by decide)] at ht1
  norm_num at ht1

/-- Chirality witness: braiding reversal breaks `IsSl2KacPetersonRing 1` because `θ_1 = i ≠ -i`. -/
theorem not_isSl2KacPetersonRing_rev_one {M : ModularFusionRing (sl2Alcove 1)}
    (hM : IsSl2KacPetersonRing 1 M) : ¬ IsSl2KacPetersonRing 1 M.rev := fun hrev ↦ by
  have htw : sl2Twist 1 1 = Complex.I := by
    rw [sl2Twist_def, show ((1 : sl2Alcove 1).1 : ℂ) = 1 by simp,
      show Real.pi * Complex.I * (1 * (1 + 2)) / (2 * (((1 : ℕ) : ℂ) + 2)) =
        Real.pi / 2 * Complex.I by norm_num; ring, Complex.exp_pi_div_two_mul_I]
  have h1 : M.rev.twist 1 = Complex.I := by rw [hrev.twist_eq 1, htw]
  rw [ModularFusionRing.rev_twist, hM.twist_eq 1, htw, Complex.star_def, Complex.conj_I] at h1
  exact absurd (congrArg Complex.im h1) (by norm_num)

end CategoryTheory
