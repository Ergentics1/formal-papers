module

public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Atomic
public import PaperLib.Analysis.Vilenkin.ProductFourier

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Vilenkin Product Hardy Spaces and Atomic Decompositions

This module develops two-dimensional product Hardy spaces $H_p(G_m \times G_m)$ over Vilenkin
groups `Vilenkin.Group m`: the product-base equivalence
`(Group m × Group m) ≃ᵐ Group (prodBase m)`, radix-splitting and Bessel helpers, the 2D dyadic
maximal function `dyadicMaximal2D`, the extended and real Hardy quasinorms `eHardyNorm2D` and
`hardyNorm2D`, Weisz's $H_1$ maximal identity and $H_1 \hookrightarrow L^1$ embedding, and the 2D
atomic decomposition for $H_p(G_m \times G_m)$ ($0 < p \le 1$) on bounded Vilenkin groups.
Following F. Weisz, *Summability of Multi-Dimensional Fourier Series and Hardy Spaces* (2002),
and F. Schipp, W. R. Wade, P. Simon, and J. Pál, *Walsh Series: An Introduction to Dyadic Harmonic
Analysis* (1990).

## Main declarations

- `Vilenkin.prodBase`, `Vilenkin.prodGroupEquiv`, `Vilenkin.prodGroupEquiv_preimage_cylinder`,
  `Vilenkin.measurePreserving_prodGroupEquiv`, `Vilenkin.measurePreserving_prodGroupEquiv_symm`:
  measure-preserving isomorphism between `(Group m × Group m, haarProd m hm)` and
  `(Group (prodBase m), haarMeasure (prodBase m) (two_le_prodBase hm))`.
- `Vilenkin.vilenkinFun_add_mul_radix_general`, `Vilenkin.dirichletKernel_mul_radix_add_of_lt`,
  `Vilenkin.dirichletKernel_sub_of_mem_zeroCylinder_of_notMem`,
  `Vilenkin.integral_norm_partialSum_sq_le`, `Vilenkin.bessel_radix_zeroCylinder`,
  `Vilenkin.fourierCoeff2D_partialSum2D`: radix splitting and Bessel bounds.
- `Vilenkin.dyadicMaximal2D`, `Vilenkin.eHardyNorm2D`, `Vilenkin.hardyNorm2D`,
  `Vilenkin.MemHardy2D`, `Vilenkin.hardyNorm2D_one_eq_integral_sup_partialSum2D`,
  `Vilenkin.tendsto_integral_norm_partialSum2D_radix_sub`,
  `Vilenkin.integral_norm_le_hardyNorm2D_one`: 2D dyadic maximal function and $H_p$ spaces.
- `Vilenkin.IsPAtom2D`, `Vilenkin.IsPAtom2D.memHardy2D_of_bounded`,
  `Vilenkin.exists_atomicDecomp_of_memHardy2D`, `Vilenkin.exists_atomicDecomp2D_one`:
  two-dimensional $p$-atoms and Weisz's atomic decomposition for $H_p(G_m \times G_m)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Product-base equivalence and radix harmonic analysis helpers -/

/-- Squared coordinate base `prodBase m k = m k * m k` for identifying `Group m × Group m` with
`Group (prodBase m)`. -/
def prodBase (m : ℕ → ℕ) (k : ℕ) : ℕ := m k * m k

/-- Definitional unfolding of `Vilenkin.prodBase`. -/
@[simp]
theorem prodBase_def (m : ℕ → ℕ) (k : ℕ) : prodBase m k = m k * m k := by rfl

/-- If `2 ≤ m k` for all `k`, then `2 ≤ prodBase m k` for all `k`. -/
theorem two_le_prodBase {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) : ∀ k, 2 ≤ prodBase m k := fun k ↦ by
  rw [prodBase_def]; nlinarith [hm k]

/-- Boundedness of `m` implies boundedness of `prodBase m`. -/
theorem isBounded_prodBase {m : ℕ → ℕ} (hbdd : IsBounded m) : IsBounded (prodBase m) := by
  obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  refine (isBounded_iff _).2 ⟨B * B, fun k ↦ ?_⟩
  rw [prodBase_def]; exact Nat.mul_le_mul (hB k) (hB k)

/-- Radix multiplication identity `radix (prodBase m) k = radix m k * radix m k`. -/
theorem radix_prodBase (m : ℕ → ℕ) (k : ℕ) : radix (prodBase m) k = radix m k * radix m k := by
  induction k with
  | zero => simp
  | succ k ih => rw [radix_succ, prodBase_def, ih, radix_succ]; ring

private def coordPairEquiv (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (ZMod (m k) × ZMod (m k)) ≃ ZMod (prodBase m k) where
  toFun ab := ((ab.1.val * m k + ab.2.val : ℕ) : ZMod (prodBase m k))
  invFun c := ((c.val / m k : ℕ), (c.val % m k : ℕ))
  left_inv ab := by
    have hmpos : 0 < m k := lt_of_lt_of_le (by norm_num) (hm k)
    have _ : NeZero (m k) := ⟨hmpos.ne'⟩
    have _ : NeZero (prodBase m k) := ⟨(Nat.mul_pos hmpos hmpos).ne'⟩
    have hlt : ab.1.val * m k + ab.2.val < prodBase m k := by
      rw [prodBase_def]; nlinarith [ZMod.val_lt ab.1, ZMod.val_lt ab.2]
    ext1 <;> dsimp only
    · rw [ZMod.val_natCast_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hmpos,
        Nat.div_eq_of_lt (ZMod.val_lt ab.2), zero_add, ZMod.natCast_zmod_val]
    · rw [ZMod.val_natCast_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt ab.2), ZMod.natCast_zmod_val]
  right_inv c := by
    have hmpos : 0 < m k := lt_of_lt_of_le (by norm_num) (hm k)
    have _ : NeZero (m k) := ⟨hmpos.ne'⟩
    have _ : NeZero (prodBase m k) := ⟨(Nat.mul_pos hmpos hmpos).ne'⟩
    have hlt : c.val < m k * m k := by simpa [prodBase_def] using ZMod.val_lt c
    have hdiv : c.val / m k < m k := (Nat.div_lt_iff_lt_mul hmpos).2 hlt
    have hmod : c.val % m k < m k := Nat.mod_lt c.val hmpos
    dsimp only
    rw [ZMod.val_natCast_of_lt hdiv, ZMod.val_natCast_of_lt hmod,
      mul_comm (c.val / m k) (m k), Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Coordinatewise measurable isomorphism `(Group m × Group m) ≃ᵐ Group (prodBase m)`. -/
noncomputable def prodGroupEquiv (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (Group m × Group m) ≃ᵐ Group (prodBase m) where
  toFun p k := coordPairEquiv m hm k (p.1 k, p.2 k)
  invFun y := (fun k ↦ ((coordPairEquiv m hm k).symm (y k)).1,
    fun k ↦ ((coordPairEquiv m hm k).symm (y k)).2)
  left_inv p := by
    ext k
    · exact congrArg Prod.fst ((coordPairEquiv m hm k).left_inv (p.1 k, p.2 k))
    · exact congrArg Prod.snd ((coordPairEquiv m hm k).left_inv (p.1 k, p.2 k))
  right_inv y := by ext k; exact (coordPairEquiv m hm k).right_inv (y k)
  measurable_toFun := measurable_pi_iff.2 fun k ↦ by
    have _ : NeZero (m k) := ⟨(lt_of_lt_of_le (by norm_num) (hm k)).ne'⟩
    exact (measurable_of_countable
        (fun ab : ZMod (m k) × ZMod (m k) ↦ coordPairEquiv m hm k ab)).comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  measurable_invFun := by
    refine (measurable_pi_iff.2 fun k ↦ ?_).prodMk (measurable_pi_iff.2 fun k ↦ ?_)
    · have _ : NeZero (prodBase m k) :=
        ⟨(lt_of_lt_of_le (by norm_num) (two_le_prodBase hm k)).ne'⟩
      exact (measurable_of_countable
        (fun c : ZMod (prodBase m k) ↦ ((coordPairEquiv m hm k).symm c).1)).comp
        (measurable_pi_apply k)
    · have _ : NeZero (prodBase m k) :=
        ⟨(lt_of_lt_of_le (by norm_num) (two_le_prodBase hm k)).ne'⟩
      exact (measurable_of_countable
        (fun c : ZMod (prodBase m k) ↦ ((coordPairEquiv m hm k).symm c).2)).comp
        (measurable_pi_apply k)

/-- Preimage of a `prodBase` cylinder around `prodGroupEquiv m hm p` equals `squareCylinder`. -/
theorem prodGroupEquiv_preimage_cylinder (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (p : Group m × Group m) :
    prodGroupEquiv m hm ⁻¹' cylinder (prodBase m) n (prodGroupEquiv m hm p) =
      squareCylinder m n p := by
  ext q
  simp only [Set.mem_preimage, mem_cylinder_iff, mem_squareCylinder_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · exact congrArg Prod.fst ((coordPairEquiv m hm k).injective (h k hk))
    · exact congrArg Prod.snd ((coordPairEquiv m hm k).injective (h k hk))
  · rintro ⟨h1, h2⟩ k hk
    change coordPairEquiv m hm k (q.1 k, q.2 k) = coordPairEquiv m hm k (p.1 k, p.2 k)
    rw [h1 k hk, h2 k hk]

private lemma isProbabilityMeasure_coord_gen (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  have _ : NeZero (m k) := ⟨(lt_of_lt_of_le (by norm_num) (hm k)).ne'⟩
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card, ZMod.card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne (m k))) (ENNReal.natCast_ne_top _)

/-- `prodGroupEquiv m hm` preserves measure from `haarProd m hm` to `haarMeasure (prodBase m)`. -/
theorem measurePreserving_prodGroupEquiv (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    MeasurePreserving (prodGroupEquiv m hm) (haarProd m hm)
      (haarMeasure (prodBase m) (two_le_prodBase hm)) := by
  classical
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  have _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(hmpos k).ne'⟩
  have _ : ∀ k, NeZero (prodBase m k) := fun k ↦ ⟨(Nat.mul_pos (hmpos k) (hmpos k)).ne'⟩
  have _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord_gen m hm
  have _ : ∀ k, IsProbabilityMeasure
      ((prodBase m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (prodBase m k))) :=
    isProbabilityMeasure_coord_gen (prodBase m) (two_le_prodBase hm)
  refine ⟨(prodGroupEquiv m hm).measurable, ?_⟩
  rw [haarMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (prodGroupEquiv m hm).measurable
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  let P : (k : s) → Finset (ZMod (m k.1) × ZMod (m k.1)) := fun k ↦
    Finset.univ.filter fun ab ↦ coordPairEquiv m hm k.1 ab ∈ t k.1
  let W : Finset (∀ k : s, ZMod (m k.1) × ZMod (m k.1)) := Fintype.piFinset P
  let f1 (w : ∀ k : s, ZMod (m k.1) × ZMod (m k.1)) (k : ℕ) : Set (ZMod (m k)) :=
    if hk : k ∈ s then {(w ⟨k, hk⟩).1} else Set.univ
  let f2 (w : ∀ k : s, ZMod (m k.1) × ZMod (m k.1)) (k : ℕ) : Set (ZMod (m k)) :=
    if hk : k ∈ s then {(w ⟨k, hk⟩).2} else Set.univ
  let R (w : ∀ k : s, ZMod (m k.1) × ZMod (m k.1)) : Set (Group m × Group m) :=
    ((s : Set ℕ).pi (f1 w)) ×ˢ ((s : Set ℕ).pi (f2 w))
  have hunion : prodGroupEquiv m hm ⁻¹' ((s : Set ℕ).pi t) = ⋃ w ∈ W, R w := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, W,
      Fintype.mem_piFinset, P, Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_prod]
    constructor
    · intro hp
      refine ⟨fun k ↦ (p.1 k.1, p.2 k.1), fun k ↦ hp k.1 k.2, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
      · simp [f1, hk]
      · simp [f2, hk]
    · rintro ⟨w, hw, hp1, hp2⟩ k hk
      have h1 : p.1 k = (w ⟨k, hk⟩).1 := by simpa [f1, hk] using hp1 k hk
      have h2 : p.2 k = (w ⟨k, hk⟩).2 := by simpa [f2, hk] using hp2 k hk
      change coordPairEquiv m hm k (p.1 k, p.2 k) ∈ t k
      rw [h1, h2]
      exact hw ⟨k, hk⟩
  have hmeasR : ∀ w, MeasurableSet (R w) := fun w ↦
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ .of_discrete).prod
      (MeasurableSet.pi s.countable_toSet fun _ _ ↦ .of_discrete)
  have hdisj : (W : Set _).PairwiseDisjoint R := fun w₁ _ w₂ _ hne ↦
    Set.disjoint_left.2 fun p hp₁ hp₂ ↦ hne <| funext fun k ↦ by
      rcases hp₁ with ⟨h11, h12⟩; rcases hp₂ with ⟨h21, h22⟩
      have a1 : p.1 k.1 = (w₁ k).1 := by simpa [f1, k.2] using h11 k.1 k.2
      have a2 : p.1 k.1 = (w₂ k).1 := by simpa [f1, k.2] using h21 k.1 k.2
      have b1 : p.2 k.1 = (w₁ k).2 := by simpa [f2, k.2] using h12 k.1 k.2
      have b2 : p.2 k.1 = (w₂ k).2 := by simpa [f2, k.2] using h22 k.1 k.2
      exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
  have hmeas_one : ∀ w, haarProd m hm (R w) = ∏ k ∈ s, (prodBase m k : ℝ≥0∞)⁻¹ := fun w ↦ by
    rw [haarProd_def, Measure.prod_prod, haarMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
      Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [f1, f2, hk, ↓reduceDIte, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      prodBase_def, Nat.cast_mul]
    exact (ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))).symm
  rw [hunion, measure_biUnion_finset hdisj (fun w _ ↦ hmeasR w)]
  simp_rw [hmeas_one, Finset.sum_const, nsmul_eq_mul]
  have hcard : W.card =
      ∏ k ∈ s, (Finset.univ.filter fun c : ZMod (prodBase m k) ↦ c ∈ t k).card := by
    dsimp only [W]
    rw [Fintype.card_piFinset, Finset.prod_coe_sort s (fun k ↦
      (Finset.univ.filter fun ab : ZMod (m k) × ZMod (m k) ↦
        coordPairEquiv m hm k ab ∈ t k).card)]
    refine Finset.prod_congr rfl fun k _ ↦ Finset.card_nbij'
      (fun ab ↦ coordPairEquiv m hm k ab) (fun c ↦ (coordPairEquiv m hm k).symm c)
      (fun ab hab ↦ by simpa using hab)
      (fun c hc ↦ by simpa [Equiv.apply_symm_apply] using hc)
      (fun ab _ ↦ (coordPairEquiv m hm k).left_inv ab)
      (fun c _ ↦ (coordPairEquiv m hm k).right_inv c)
  rw [hcard, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have hset : ((Finset.univ.filter fun c : ZMod (prodBase m k) ↦ c ∈ t k : Finset _) :
      Set (ZMod (prodBase m k))) = t k := by ext c; simp
  rw [← Measure.count_apply_finset, hset]

/-- Inverse `MeasurableEquiv` `(prodGroupEquiv m hm).symm` preserves measure. -/
theorem measurePreserving_prodGroupEquiv_symm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    MeasurePreserving (prodGroupEquiv m hm).symm
      (haarMeasure (prodBase m) (two_le_prodBase hm)) (haarProd m hm) :=
  (measurePreserving_prodGroupEquiv m hm).symm (prodGroupEquiv m hm)

private lemma digit_add_mul_radix_general {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {u j N : ℕ}
    (hu : u < radix m N) (k : ℕ) :
    digit m (u + j * radix m N) k =
      if k < N then digit m u k else digit m (j * radix m N) k := by
  have hmpos : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  split_ifs with hk
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m hk
    rw [digit_def, ht, radix_succ,
      show u + j * (m k * radix m k * t) = u + (j * t * m k) * radix m k from by ring,
      Nat.add_mul_div_right _ _ (radix_pos hmpos k), Nat.add_mul_mod_self_right, digit_def]
  · obtain ⟨T, hT⟩ := radix_dvd_of_le m (Nat.not_lt.1 hk)
    have hTpos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hT; exact (radix_pos hmpos k).ne' hT
    set Q := j / T
    set R := j % T
    have hj_eq : j = Q * T + R := by
      dsimp only [Q, R]; rw [mul_comm]; exact (Nat.div_add_mod j T).symm
    have hR : R < T := Nat.mod_lt j hTpos
    have huR_lt : u + R * radix m N < radix m k := by
      rw [hT, mul_comm (radix m N) T]
      calc u + R * radix m N < radix m N + R * radix m N := Nat.add_lt_add_right hu _
        _ = (R + 1) * radix m N := by ring
        _ ≤ T * radix m N := Nat.mul_le_mul_right _ hR
    have hR_lt : R * radix m N < radix m k := (Nat.le_add_left _ u).trans_lt huR_lt
    have h1 : u + j * radix m N = u + R * radix m N + Q * radix m k := by rw [hj_eq, hT]; ring
    have h2 : j * radix m N = R * radix m N + Q * radix m k := by rw [hj_eq, hT]; ring
    rw [digit_def, digit_def, h1, h2, Nat.add_mul_div_right _ _ (radix_pos hmpos k),
      Nat.add_mul_div_right _ _ (radix_pos hmpos k), Nat.div_eq_of_lt huR_lt,
      Nat.div_eq_of_lt hR_lt, zero_add]

/-- General radix multiplication splitting `\psi_{u + j M_N} = \psi_u \psi_{j M_N}` for
`u < M_N`. -/
theorem vilenkinFun_add_mul_radix_general {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {u j N : ℕ}
    (hu : u < radix m N) (x : Group m) :
    vilenkinFun m (u + j * radix m N) x =
      vilenkinFun m u x * vilenkinFun m (j * radix m N) x := by
  have hmpos : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  let M := u + j * radix m N + 1
  have hlt1 : u + j * radix m N < radix m M := lt_of_lt_of_le
    ((Nat.lt_succ_self _).trans (Nat.lt_pow_self (by norm_num : 1 < 2))) (two_pow_le_radix hm M)
  have hlt2 : u < radix m M := lt_of_le_of_lt (Nat.le_add_right _ _) hlt1
  have hlt3 : j * radix m N < radix m M := lt_of_le_of_lt (Nat.le_add_left _ _) hlt1
  rw [vilenkinFun_eq_prod_of_lt hm hlt1, vilenkinFun_eq_prod_of_lt hm hlt2,
    vilenkinFun_eq_prod_of_lt hm hlt3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [digit_add_mul_radix_general hm hu k]
  by_cases hk : k < N
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m hk
    have hd0 : digit m (j * radix m N) k = 0 := by
      rw [digit_def, ht, radix_succ,
        show j * (m k * radix m k * t) = (j * t * m k) * radix m k from by ring,
        Nat.mul_div_cancel _ (radix_pos hmpos k), Nat.mul_mod_left]
    simp [hk, hd0]
  · have hd0 : digit m u k = 0 :=
      digit_eq_zero_of_lt (lt_of_lt_of_le hu (radix_le_radix hmpos (Nat.not_lt.1 hk)))
    simp [hk, hd0]

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (q M : ℕ) :
    ∑ k ∈ Finset.range (q * M), f k =
      ∑ j ∈ Finset.range q, ∑ u ∈ Finset.range M, f (u + j * M) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [add_comm]

/-- Radix-block decomposition of the Dirichlet kernel `D_{q M_N + r}` for `r < M_N`. -/
theorem dirichletKernel_mul_radix_add_of_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ) {r N : ℕ}
    (hr : r < radix m N) (x : Group m) :
    dirichletKernel m (q * radix m N + r) x =
      dirichletKernel m (radix m N) x * (∑ j ∈ Finset.range q, vilenkinFun m (j * radix m N) x) +
        vilenkinFun m (q * radix m N) x * dirichletKernel m r x := by
  rw [dirichletKernel_def, Finset.sum_range_add, sum_range_mul_eq]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dirichletKernel_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu ↦
      vilenkinFun_add_mul_radix_general hm (Finset.mem_range.1 hu) x
  · rw [dirichletKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [add_comm (q * radix m N) u,
      vilenkinFun_add_mul_radix_general hm (lt_trans (Finset.mem_range.1 hu) hr) x, mul_comm]

/-- Difference evaluation of `D_{q M_N + r}(x - s)` when `x ∉ zeroCylinder m N` and
`s ∈ zeroCylinder m N` (`r < M_N`). -/
theorem dirichletKernel_sub_of_mem_zeroCylinder_of_notMem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (q : ℕ) {r N : ℕ} (hr : r < radix m N) {x s : Group m}
    (hx : x ∉ zeroCylinder m N) (hs : s ∈ zeroCylinder m N) :
    dirichletKernel m (q * radix m N + r) (x - s) =
      vilenkinFun m (q * radix m N) x * star (vilenkinFun m (q * radix m N) s) *
        dirichletKernel m r x := by
  have hxs : x - s ∉ zeroCylinder m N := fun hmem ↦ hx <| by
    simpa [sub_add_cancel] using add_mem_zeroCylinder hmem hs
  rw [dirichletKernel_mul_radix_add_of_lt hm q hr (x - s),
    dirichletKernel_radix_of_notMem hm hxs, zero_mul, zero_add,
    vilenkinFun_sub hm (q * radix m N) x s]
  congr 1
  rw [dirichletKernel_def, dirichletKernel_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [vilenkinFun_sub hm u x s,
    vilenkinFun_eq_one_of_mem_zeroCylinder hm (lt_trans (Finset.mem_range.1 hu) hr) hs,
    star_one, mul_one]

private lemma norm_sq_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Lp ℂ 2 μ} {f : α → ℂ} (hF : (F : α → ℂ) =ᵐ[μ] f) :
    ‖F‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae ?_; filter_upwards [hF] with a ha; rw [ha, inner_self_eq_norm_sq]

private lemma coeFn_sum_smul {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℂ) (v : ι → Lp ℂ 2 μ) (φ : ι → α → ℂ)
    (hv : ∀ i, (v i : α → ℂ) =ᵐ[μ] φ i) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun a ↦ ∑ i ∈ s, c i * φ i a := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with a ha; simpa using ha
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (c i • v i) (∑ j ∈ s, c j • v j),
      Lp.coeFn_smul (c i) (v i), hv i, ih] with a hadd hsmul hvi hs
    simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hadd hsmul hs ⊢
    rw [hadd, hsmul, hvi, hs]

/-- $L^2$ contraction of 1D partial sums `S_N f`. -/
theorem integral_norm_partialSum_sq_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    {f : Group m → ℂ} (hf : MemLp f 2 (haarMeasure m hm)) :
    ∫ x, ‖partialSum m hm N f x‖ ^ 2 ∂haarMeasure m hm ≤ ∫ x, ‖f x‖ ^ 2 ∂haarMeasure m hm := by
  let s := Finset.range N
  let c : ℕ → ℂ := fun k ↦ fourierCoeff m hm f k
  let F : Lp ℂ 2 (haarMeasure m hm) := ∑ k ∈ s, c k • vilenkinL2 m hm k
  have hF : (F : Group m → ℂ) =ᵐ[haarMeasure m hm] partialSum m hm N f :=
    (coeFn_sum_smul s c (vilenkinL2 m hm) (vilenkinFun m) (coeFn_vilenkinL2 m hm)).trans
      (.of_forall fun x ↦ (partialSum_def m hm N f x).symm)
  have hF_sq : ‖F‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F, (orthonormal_vilenkinL2 m hm).inner_sum c c s,
      RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hinner : ∀ k, ⟪vilenkinL2 m hm k, hf.toLp f⟫_ℂ = c k := fun k ↦ by
    dsimp only [c]; rw [L2.inner_def, fourierCoeff_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_vilenkinL2 m hm k, hf.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hbessel := (orthonormal_vilenkinL2 m hm).sum_inner_products_le (s := s) (x := hf.toLp f)
  simp_rw [hinner] at hbessel
  rw [← norm_sq_Lp_eq_integral hF, hF_sq]
  exact hbessel.trans_eq (norm_sq_Lp_eq_integral hf.coeFn_toLp)

/-- Radix-frequency Bessel inequality for functions supported on `zeroCylinder m N`. -/
theorem bessel_radix_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    {f : Group m → ℂ} (hsupp : ∀ x ∉ zeroCylinder m N, f x = 0)
    (hf : MemLp f 2 (haarMeasure m hm)) (s : Finset ℕ) :
    ∑ q ∈ s,
        ‖∫ x in zeroCylinder m N, f x * star (vilenkinFun m (q * radix m N) x)
          ∂haarMeasure m hm‖ ^ 2 ≤
      (radix m N : ℝ)⁻¹ * ∫ x, ‖f x‖ ^ 2 ∂haarMeasure m hm := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  let μ := haarMeasure m hm
  let Z := zeroCylinder m N
  let φ : ℕ → Group m → ℂ := fun q ↦
    Z.indicator fun x ↦ (Real.sqrt (radix m N) : ℂ) * vilenkinFun m (q * radix m N) x
  have hφ : ∀ q, MemLp (φ q) 2 μ := fun q ↦ MemLp.of_bound
    (((measurable_const.mul (measurable_vilenkinFun m _)).indicator
      (measurableSet_zeroCylinder m N)).aestronglyMeasurable) (Real.sqrt (radix m N))
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Z <;> simp [φ, hx, norm_vilenkinFun, abs_of_nonneg (Real.sqrt_nonneg _)])
  let v : ℕ → Lp ℂ 2 μ := fun q ↦ (hφ q).toLp (φ q)
  have horth : Orthonormal ℂ v := (orthonormal_iff_ite (𝕜 := ℂ)).2 fun q₁ q₂ ↦ by
    have hpt : (fun x ↦ φ q₂ x * star (φ q₁ x)) = Z.indicator fun x ↦ (radix m N : ℂ) *
        (vilenkinFun m (q₂ * radix m N) x * star (vilenkinFun m (q₁ * radix m N) x)) := by
      ext x; by_cases hx : x ∈ Z
      · simp only [φ, Set.indicator_of_mem hx, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (radix m N) : ℂ) * (Real.sqrt (radix m N) : ℂ)) =
            (radix m N : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast]
        calc (Real.sqrt (radix m N) : ℂ) * vilenkinFun m (q₂ * radix m N) x *
              ((starRingEnd ℂ) (vilenkinFun m (q₁ * radix m N) x) * (Real.sqrt (radix m N) : ℂ))
            = ((Real.sqrt (radix m N) : ℂ) * (Real.sqrt (radix m N) : ℂ)) *
                (vilenkinFun m (q₂ * radix m N) x *
                  (starRingEnd ℂ) (vilenkinFun m (q₁ * radix m N) x)) := by ring
          _ = (radix m N : ℂ) *
                (vilenkinFun m (q₂ * radix m N) x *
                  (starRingEnd ℂ) (vilenkinFun m (q₁ * radix m N) x)) := by rw [hsq]
      · simp [φ, hx]
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(v q₁ x : ℂ), (v q₂ x : ℂ)⟫_ℂ) =ᵐ[μ] fun x ↦ φ q₂ x * star (φ q₁ x) := by
      filter_upwards [(hφ q₁).coeFn_toLp, (hφ q₂).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [integral_congr_ae hae, hpt, integral_indicator (measurableSet_zeroCylinder m N),
      integral_const_mul, setIntegral_zeroCylinder_vilenkinFun_mul_conj hm N q₂ q₁]
    by_cases hq : q₁ = q₂
    · subst hq
      have hne : (radix m N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (radix_ne_zero hmpos N)
      simp [mul_inv_cancel₀ hne]
    · simp [hq, Ne.symm hq]
  have hinner : ∀ q, ⟪v q, hf.toLp f⟫_ℂ = (Real.sqrt (radix m N) : ℂ) *
      ∫ x in Z, f x * star (vilenkinFun m (q * radix m N) x) ∂μ := fun q ↦ by
    have hpt : (fun x ↦ f x * star (φ q x)) = Z.indicator fun x ↦ (Real.sqrt (radix m N) : ℂ) *
        (f x * star (vilenkinFun m (q * radix m N) x)) := by
      ext x; by_cases hx : x ∈ Z
      · simp [φ, hx]; ring
      · simp [φ, hsupp x hx, hx]
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(v q x : ℂ), (hf.toLp f x : ℂ)⟫_ℂ) =ᵐ[μ] fun x ↦ f x * star (φ q x) := by
      filter_upwards [(hφ q).coeFn_toLp, hf.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [integral_congr_ae hae, hpt, integral_indicator (measurableSet_zeroCylinder m N),
      integral_const_mul]
  have hbessel := horth.sum_inner_products_le (s := s) (x := hf.toLp f)
  simp_rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum] at hbessel
  rw [norm_sq_Lp_eq_integral hf.coeFn_toLp] at hbessel
  have hM : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.2 (radix_pos hmpos N)
  have hscaled := mul_le_mul_of_nonneg_left hbessel (inv_nonneg.2 hM.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at hscaled

/-- Fourier coefficients of rectangular partial sums `partialSum2D m hm M N f`. -/
theorem fourierCoeff2D_partialSum2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) (i j : ℕ) :
    fourierCoeff2D m hm (partialSum2D m hm M N f) i j =
      if i < M ∧ j < N then fourierCoeff2D m hm f i j else 0 := by
  classical
  rw [fourierCoeff2D_def]
  have hpt : (fun p ↦ partialSum2D m hm M N f p *
        (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2))) =
      fun p ↦ ∑ i' ∈ Finset.range M, ∑ j' ∈ Finset.range N, fourierCoeff2D m hm f i' j' *
        ((vilenkinFun m i' p.1 * vilenkinFun m j' p.2) *
          star (vilenkinFun m i p.1 * vilenkinFun m j p.2)) := by
    ext p; rw [partialSum2D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ by rw [star_mul]; ring
  have hint : ∀ ij ∈ Finset.range M ×ˢ Finset.range N,
      Integrable (fun p : Group m × Group m ↦ fourierCoeff2D m hm f ij.1 ij.2 *
        ((vilenkinFun m ij.1 p.1 * vilenkinFun m ij.2 p.2) *
          star (vilenkinFun m i p.1 * vilenkinFun m j p.2))) (haarProd m hm) := fun ij _ ↦
    Integrable.const_mul (Integrable.of_bound
      ((measurable_vilenkinFun m ij.1 |>.comp measurable_fst |>.mul
        (measurable_vilenkinFun m ij.2 |>.comp measurable_snd)).mul
        ((continuous_star (R := ℂ)).measurable.comp
          ((measurable_vilenkinFun m i |>.comp measurable_fst).mul
            (measurable_vilenkinFun m j |>.comp measurable_snd)))).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ by simp [norm_vilenkinFun])) _
  rw [hpt]
  simp_rw [← Finset.sum_product' (s := Finset.range M) (t := Finset.range N)]
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, integral_vilenkinFun2D_mul_conj m hm]
  rw [Finset.sum_product' (s := Finset.range M) (t := Finset.range N)
    (f := fun i' j' ↦ fourierCoeff2D m hm f i' j' * (if i' = i ∧ j' = j then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h : i < M ∧ j < N
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      Finset.sum_eq_single i (fun i' _ hne ↦ Finset.sum_eq_zero fun j' _ ↦
        ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hne)
        (fun hnot ↦ absurd (Finset.mem_range.2 h.1) hnot),
      Finset.sum_eq_single j (fun j' _ hne ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.2 hne)
        (fun hnot ↦ absurd (Finset.mem_range.2 h.2) hnot),
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, rfl⟩ hn]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j' hj' ↦
      ite_eq_right_iff.mpr fun (h' : i' = i ∧ j' = j) ↦
        absurd ⟨h'.1 ▸ Finset.mem_range.1 hi', h'.2 ▸ Finset.mem_range.1 hj'⟩ h

/-! ### Section 2: 2D Dyadic Maximal Function and Hardy Spaces $H_p(G_m \times G_m)$ -/

/-- The 2D dyadic maximal function on `Group m × Group m` along square cylinders. -/
noncomputable def dyadicMaximal2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ((radix m n : ℝ≥0∞) ^ 2) * ‖∫ q in squareCylinder m n p, f q ∂haarProd m hm‖ₑ

/-- Definitional unfolding of `Vilenkin.dyadicMaximal2D`. -/
theorem dyadicMaximal2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m × Group m → ℂ)
    (p : Group m × Group m) :
    dyadicMaximal2D m hm f p =
      ⨆ n : ℕ, ((radix m n : ℝ≥0∞) ^ 2) * ‖∫ q in squareCylinder m n p, f q ∂haarProd m hm‖ₑ := by
  rfl

/-- Inverse-measure representation of `Vilenkin.dyadicMaximal2D`. -/
theorem dyadicMaximal2D_eq_iSup_inv_measure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    dyadicMaximal2D m hm f p =
      ⨆ n : ℕ, (haarProd m hm (squareCylinder m n p))⁻¹ *
        ‖∫ q in squareCylinder m n p, f q ∂haarProd m hm‖ₑ := by
  rw [dyadicMaximal2D_def]
  refine iSup_congr fun n ↦ ?_
  rw [haarProd_squareCylinder hm n p, ← ENNReal.inv_pow, inv_inv]

/-- Identification of `dyadicMaximal2D` with the maximal radix partial sum `S_{M_k, M_k}`. -/
theorem dyadicMaximal2D_eq_iSup_partialSum2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) (p : Group m × Group m) :
    dyadicMaximal2D m hm f p = ⨆ k : ℕ, ‖partialSum2D m hm (radix m k) (radix m k) f p‖ₑ := by
  rw [dyadicMaximal2D_def]
  refine iSup_congr fun k ↦ ?_
  rw [partialSum2D_radix_eq_setAverage hm k hf p, eNorm_mul, eNorm_pow,
    show ‖(radix m k : ℂ)‖ₑ = (radix m k : ℝ≥0∞) from by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]]

/-- Measurability of `dyadicMaximal2D m hm f` for integrable `f`. -/
@[fun_prop]
theorem measurable_dyadicMaximal2D_of_integrable {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) :
    Measurable (dyadicMaximal2D m hm f) := by
  rw [funext (dyadicMaximal2D_eq_iSup_partialSum2D hm hf)]
  exact Measurable.iSup fun k ↦ (measurable_partialSum2D m hm (radix m k) (radix m k) f).eNorm

/-- Almost-everywhere congruence for `Vilenkin.dyadicMaximal2D`. -/
theorem dyadicMaximal2D_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f g : Group m × Group m → ℂ} (hfg : f =ᵐ[haarProd m hm] g) (p : Group m × Group m) :
    dyadicMaximal2D m hm f p = dyadicMaximal2D m hm g p := by
  rw [dyadicMaximal2D_def, dyadicMaximal2D_def]
  exact iSup_congr fun n ↦ by rw [setIntegral_congr_ae (measurableSet_squareCylinder m n p)
    (hfg.mono fun _ hx _ ↦ hx)]

/-- Scalar homogeneity for `Vilenkin.dyadicMaximal2D`. -/
theorem dyadicMaximal2D_const_smul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (c : ℂ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    dyadicMaximal2D m hm (c • f) p = ‖c‖ₑ * dyadicMaximal2D m hm f p := by
  rw [dyadicMaximal2D_def, dyadicMaximal2D_def, ENNReal.mul_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [show (∫ q in squareCylinder m n p, (c • f) q ∂haarProd m hm) =
      c * ∫ q in squareCylinder m n p, f q ∂haarProd m hm from integral_const_mul _ _,
    eNorm_mul, mul_left_comm]

/-- Subadditivity of `Vilenkin.dyadicMaximal2D` on integrable functions. -/
theorem dyadicMaximal2D_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f g : Group m × Group m → ℂ}
    (hf : Integrable f (haarProd m hm)) (hg : Integrable g (haarProd m hm))
    (p : Group m × Group m) :
    dyadicMaximal2D m hm (f + g) p ≤ dyadicMaximal2D m hm f p + dyadicMaximal2D m hm g p := by
  rw [dyadicMaximal2D_eq_iSup_partialSum2D hm (hf.add hg),
    dyadicMaximal2D_eq_iSup_partialSum2D hm hf, dyadicMaximal2D_eq_iSup_partialSum2D hm hg]
  refine iSup_le fun k ↦ ?_
  rw [partialSum2D_add hm (radix m k) (radix m k) hf hg p]
  exact (eNorm_add_le _ _).trans (add_le_add
    (le_iSup (fun n ↦ ‖partialSum2D m hm (radix m n) (radix m n) f p‖ₑ) k)
    (le_iSup (fun n ↦ ‖partialSum2D m hm (radix m n) (radix m n) g p‖ₑ) k))

/-- Extended 2D Hardy quasinorm `(\int (f^*)^p\,d\mu_2)^{1/p}` in `[0, ∞]`. -/
noncomputable def eHardyNorm2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : Group m × Group m → ℂ) : ℝ≥0∞ :=
  (∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm) ^ (1 / p)

/-- Real-valued 2D Hardy quasinorm `(eHardyNorm2D m hm p f).toReal`. -/
noncomputable def hardyNorm2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : Group m × Group m → ℂ) : ℝ :=
  (eHardyNorm2D m hm p f).toReal

/-- Membership in the 2D Vilenkin product Hardy space `H_p(G_m × G_m)`. -/
def MemHardy2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m × Group m → ℂ) : Prop :=
  0 < p ∧ Integrable f (haarProd m hm) ∧ eHardyNorm2D m hm p f < ⊤

/-- Definitional unfolding of `Vilenkin.eHardyNorm2D`. -/
theorem eHardyNorm2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m × Group m → ℂ) :
    eHardyNorm2D m hm p f =
      (∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm) ^ (1 / p) := by rfl

/-- Definitional unfolding of `Vilenkin.hardyNorm2D`. -/
theorem hardyNorm2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m × Group m → ℂ) :
    hardyNorm2D m hm p f = (eHardyNorm2D m hm p f).toReal := by rfl

/-- Nonnegativity of `Vilenkin.hardyNorm2D`. -/
theorem hardyNorm2D_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m × Group m → ℂ) :
    0 ≤ hardyNorm2D m hm p f :=
  ENNReal.toReal_nonneg

/-- Definitional unfolding of `Vilenkin.MemHardy2D`. -/
theorem memHardy2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m × Group m → ℂ) :
    MemHardy2D m hm p f =
      (0 < p ∧ Integrable f (haarProd m hm) ∧ eHardyNorm2D m hm p f < ⊤) := by rfl

/-- Characterization of `Vilenkin.MemHardy2D`. -/
@[simp, grind =]
theorem memHardy2D_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {f : Group m × Group m → ℂ} :
    MemHardy2D m hm p f ↔ 0 < p ∧ Integrable f (haarProd m hm) ∧ eHardyNorm2D m hm p f < ⊤ := by
  exact Iff.rfl

/-- Characterization of `MemHardy2D` via finiteness of `\int (f^*)^p\,d\mu_2` when `0 < p`. -/
theorem memHardy2D_iff_lintegral_lt_top {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    {f : Group m × Group m → ℂ} :
    MemHardy2D m hm p f ↔
      Integrable f (haarProd m hm) ∧ ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm < ⊤ := by
  rw [memHardy2D_iff, eHardyNorm2D_def, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp)]
  simp [hp]

/-- Every function in `MemHardy2D m hm p` is `haarProd m hm`-integrable. -/
theorem MemHardy2D.integrable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ}
    {f : Group m × Group m → ℂ} (hf : MemHardy2D m hm p f) : Integrable f (haarProd m hm) :=
  hf.2.1

/-- Almost-everywhere congruence for `Vilenkin.eHardyNorm2D`. -/
theorem eHardyNorm2D_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {f g : Group m × Group m → ℂ} (hfg : f =ᵐ[haarProd m hm] g) :
    eHardyNorm2D m hm p f = eHardyNorm2D m hm p g := by
  simp only [eHardyNorm2D_def]
  congr 1; exact lintegral_congr fun q ↦ by rw [dyadicMaximal2D_congr_ae hm hfg q]

/-- Almost-everywhere congruence for `Vilenkin.hardyNorm2D`. -/
theorem hardyNorm2D_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {f g : Group m × Group m → ℂ} (hfg : f =ᵐ[haarProd m hm] g) :
    hardyNorm2D m hm p f = hardyNorm2D m hm p g := by
  rw [hardyNorm2D_def, hardyNorm2D_def, eHardyNorm2D_congr_ae hm p hfg]

/-- Almost-everywhere invariance of `Vilenkin.MemHardy2D`. -/
theorem MemHardy2D.congr_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ}
    {f g : Group m × Group m → ℂ} (hf : MemHardy2D m hm p f) (hfg : f =ᵐ[haarProd m hm] g) :
    MemHardy2D m hm p g :=
  ⟨hf.1, hf.2.1.congr hfg, (eHardyNorm2D_congr_ae hm p hfg).symm ▸ hf.2.2⟩

/-- Scalar homogeneity of `eHardyNorm2D` for `0 < p`. -/
theorem eHardyNorm2D_const_smul {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) (c : ℂ)
    (f : Group m × Group m → ℂ) :
    eHardyNorm2D m hm p (c • f) = ‖c‖ₑ * eHardyNorm2D m hm p f := by
  simp only [eHardyNorm2D_def, dyadicMaximal2D_const_smul]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top).ne,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Scalar homogeneity of `hardyNorm2D` for `0 < p`. -/
theorem hardyNorm2D_const_smul {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) (c : ℂ)
    (f : Group m × Group m → ℂ) :
    hardyNorm2D m hm p (c • f) = ‖c‖ * hardyNorm2D m hm p f := by
  rw [hardyNorm2D_def, hardyNorm2D_def, eHardyNorm2D_const_smul hm hp c f, ENNReal.toReal_mul,
    toReal_eNorm]

/-- Closure of `MemHardy2D m hm p` under complex scalar multiplication. -/
theorem MemHardy2D.const_smul {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ}
    {f : Group m × Group m → ℂ} (hf : MemHardy2D m hm p f) (c : ℂ) :
    MemHardy2D m hm p (c • f) :=
  ⟨hf.1, hf.integrable.smul c, by
    rw [eHardyNorm2D_const_smul hm hf.1 c f]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2.2⟩

/-- Triangle inequality for `eHardyNorm2D m hm 1` on integrable functions. -/
theorem eHardyNorm2D_one_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f g : Group m × Group m → ℂ}
    (hf : Integrable f (haarProd m hm)) (hg : Integrable g (haarProd m hm)) :
    eHardyNorm2D m hm 1 (f + g) ≤ eHardyNorm2D m hm 1 f + eHardyNorm2D m hm 1 g := by
  simp only [eHardyNorm2D_def, div_one, ENNReal.rpow_one]
  exact (lintegral_mono (dyadicMaximal2D_add_le hm hf hg)).trans_eq
    (lintegral_add_left (measurable_dyadicMaximal2D_of_integrable hm hf) _)

/-- Triangle inequality for `hardyNorm2D m hm 1` on `MemHardy2D m hm 1`. -/
theorem hardyNorm2D_one_add_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m × Group m → ℂ}
    (hf : MemHardy2D m hm 1 f) (hg : MemHardy2D m hm 1 g) :
    hardyNorm2D m hm 1 (f + g) ≤ hardyNorm2D m hm 1 f + hardyNorm2D m hm 1 g := by
  rw [hardyNorm2D_def, hardyNorm2D_def, hardyNorm2D_def]
  exact (ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩).ne
    (eHardyNorm2D_one_add_le hm hf.integrable hg.integrable)).trans_eq
    (ENNReal.toReal_add hf.2.2.ne hg.2.2.ne)

/-- Closure of `MemHardy2D m hm 1` under addition. -/
theorem MemHardy2D.add_one {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m × Group m → ℂ}
    (hf : MemHardy2D m hm 1 f) (hg : MemHardy2D m hm 1 g) : MemHardy2D m hm 1 (f + g) :=
  ⟨zero_lt_one, hf.integrable.add hg.integrable,
    (eHardyNorm2D_one_add_le hm hf.integrable hg.integrable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)⟩

/-- Weisz's $H_1$ identity: `eHardyNorm2D m hm 1 f = \int^- \sup_k \|S_{M_k, M_k} f\|\,d\mu_2`. -/
theorem eHardyNorm2D_one_eq_lintegral_sup_partialSum2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) :
    eHardyNorm2D m hm 1 f =
      ∫⁻ q, ⨆ k : ℕ, ‖partialSum2D m hm (radix m k) (radix m k) f q‖ₑ ∂haarProd m hm := by
  simp only [eHardyNorm2D_def, div_one, ENNReal.rpow_one]
  exact lintegral_congr (dyadicMaximal2D_eq_iSup_partialSum2D hm hf)

/-- Almost-everywhere boundedness of `(‖S_{M_k, M_k} f q‖)_{k ∈ ℕ}` for `f ∈ H_p`. -/
theorem ae_bddAbove_partialSum2D_of_memHardy2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {f : Group m × Group m → ℂ} (hf : MemHardy2D m hm p f) :
    ∀ᵐ q ∂haarProd m hm,
      BddAbove (Set.range fun k : ℕ ↦ ‖partialSum2D m hm (radix m k) (radix m k) f q‖) := by
  have hlt : ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm < ⊤ :=
    (memHardy2D_iff_lintegral_lt_top hm hf.1).1 hf |>.2
  have hae : ∀ᵐ q ∂haarProd m hm, dyadicMaximal2D m hm f q ^ p < ⊤ :=
    ae_lt_top ((measurable_dyadicMaximal2D_of_integrable hm hf.integrable).pow_const p) hlt.ne
  refine hae.mono fun q hq ↦ ?_
  have hmax_lt : dyadicMaximal2D m hm f q < ⊤ := by
    by_contra hnot
    have htop : dyadicMaximal2D m hm f q = ⊤ := top_le_iff.1 (not_lt.1 hnot)
    rw [htop, ENNReal.top_rpow_of_pos hf.1] at hq
    exact lt_irrefl ⊤ hq
  refine ⟨(dyadicMaximal2D m hm f q).toReal, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : ‖partialSum2D m hm (radix m k) (radix m k) f q‖ₑ ≤ dyadicMaximal2D m hm f q := by
    rw [dyadicMaximal2D_eq_iSup_partialSum2D hm hf.integrable]
    exact le_iSup (fun n ↦ ‖partialSum2D m hm (radix m n) (radix m n) f q‖ₑ) k
  rw [← ofReal_norm] at hk
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hmax_lt.ne hk

/-- Weisz's real $H_1$ identity:
`hardyNorm2D m hm 1 f = \int \sup_k \|S_{M_k, M_k} f\|\,d\mu_2`. -/
theorem hardyNorm2D_one_eq_integral_sup_partialSum2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : MemHardy2D m hm 1 f) :
    hardyNorm2D m hm 1 f =
      ∫ q, (⨆ k : ℕ, ‖partialSum2D m hm (radix m k) (radix m k) f q‖) ∂haarProd m hm := by
  let μ₂ := haarProd m hm
  let g : Group m × Group m → ℝ :=
    fun q ↦ ⨆ k : ℕ, ‖partialSum2D m hm (radix m k) (radix m k) f q‖
  have hlt : ∫⁻ q, dyadicMaximal2D m hm f q ∂μ₂ < ⊤ := by
    simpa [eHardyNorm2D_def] using hf.2.2
  have hae_lt : ∀ᵐ q ∂μ₂, dyadicMaximal2D m hm f q < ⊤ :=
    ae_lt_top (measurable_dyadicMaximal2D_of_integrable hm hf.integrable) hlt.ne
  have hae_eq : g =ᵐ[μ₂] fun q ↦ (dyadicMaximal2D m hm f q).toReal := by
    filter_upwards [hae_lt, ae_bddAbove_partialSum2D_of_memHardy2D hm hf] with q hq hbdd
    have hsup_eq : ENNReal.ofReal (g q) = dyadicMaximal2D m hm f q := by
      refine le_antisymm ?_ ?_
      · rw [← ENNReal.ofReal_toReal hq.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        refine ciSup_le fun k ↦ ?_
        have hk := le_iSup (fun n ↦ ‖partialSum2D m hm (radix m n) (radix m n) f q‖ₑ) k
        rw [← dyadicMaximal2D_eq_iSup_partialSum2D hm hf.integrable, ← ofReal_norm] at hk
        exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
          (ENNReal.toReal_mono hq.ne hk)
      · rw [dyadicMaximal2D_eq_iSup_partialSum2D hm hf.integrable]
        exact iSup_le fun k ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd k)
    rw [← hsup_eq, ENNReal.toReal_ofReal ((norm_nonneg _).trans (le_ciSup hbdd 0))]
  have htoReal_int : Integrable (fun q ↦ (dyadicMaximal2D m hm f q).toReal) μ₂ := by
    refine ⟨(measurable_dyadicMaximal2D_of_integrable hm hf.integrable)
      |>.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono fun q ↦ ?_).trans_lt hlt
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hg_int : Integrable g μ₂ := htoReal_int.congr hae_eq.symm
  have hg_nn : 0 ≤ᵐ[μ₂] g := hae_eq.mono fun q hq ↦ hq ▸ ENNReal.toReal_nonneg
  have hofReal : ENNReal.ofReal (∫ q, g q ∂μ₂) = eHardyNorm2D m hm 1 f := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, eHardyNorm2D_def, div_one,
      ENNReal.rpow_one]
    refine lintegral_congr_ae (hae_eq.mp (hae_lt.mono fun q hq hgq ↦ ?_))
    simp [hgq, ENNReal.ofReal_toReal hq.ne]
  rw [hardyNorm2D_def, ← hofReal, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]

private lemma partialSum2D_radix_eq_partialSum_prodGroupEquiv {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (n : ℕ) {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm))
    (p : Group m × Group m) :
    partialSum2D m hm (radix m n) (radix m n) f p =
      partialSum (prodBase m) (two_le_prodBase hm) (radix (prodBase m) n)
        (f ∘ (prodGroupEquiv m hm).symm) (prodGroupEquiv m hm p) := by
  let e := prodGroupEquiv m hm
  have hint1 : Integrable (f ∘ e.symm) (haarMeasure (prodBase m) (two_le_prodBase hm)) :=
    ((measurePreserving_prodGroupEquiv_symm m hm).integrable_comp_emb
      e.symm.measurableEmbedding).2 hf
  have hpre : e.symm ⁻¹' squareCylinder m n p = cylinder (prodBase m) n (e p) := by
    ext y; simp [← prodGroupEquiv_preimage_cylinder m hm n p, e]
  have hint_eq := (measurePreserving_prodGroupEquiv_symm m hm).setIntegral_preimage_emb
    e.symm.measurableEmbedding f (squareCylinder m n p)
  rw [hpre] at hint_eq
  rw [partialSum2D_radix_eq_setAverage hm n hf p,
    partialSum_radix_eq_setAverage (two_le_prodBase hm) n hint1 (e p),
    radix_prodBase, Nat.cast_mul, ← sq]
  exact congrArg ((radix m n : ℂ) ^ 2 * ·) hint_eq.symm

private lemma tendsto_integral_norm_partialSum_radix_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : Group m → ℂ} (hg : Integrable g (haarMeasure m hm)) :
    Tendsto (fun n ↦ ∫ x, ‖partialSum m hm (radix m n) g x - g x‖ ∂haarMeasure m hm)
      atTop (𝓝 0) := by
  let ν := haarMeasure m hm
  have hL2 : ∀ {h : Group m → ℂ}, MemLp h 2 ν →
      Tendsto (fun n ↦ ∫ x, ‖partialSum m hm (radix m n) h x - h x‖ ∂ν) atTop (𝓝 0) := by
    intro h hh
    let H := hh.toLp h
    let S : ℕ → Lp ℂ 2 ν := fun N ↦
      ∑ k ∈ Finset.range N, (vilenkinHilbertBasis m hm).repr H k • vilenkinL2 m hm k
    have hS_tend : Tendsto S atTop (𝓝 H) := by
      simpa [S, coe_vilenkinHilbertBasis] using
        ((vilenkinHilbertBasis m hm).hasSum_repr H).tendsto_sum_nat
    have hrad_tend : Tendsto (radix m) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2)))
        (two_pow_le_radix hm n)) tendsto_id
    have hSn_tend : Tendsto (fun n ↦ ‖S (radix m n) - H‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hS_tend.comp hrad_tend))
    have hbound : ∀ n, ∫ x, ‖partialSum m hm (radix m n) h x - h x‖ ∂ν ≤ ‖S (radix m n) - H‖ :=
      fun n ↦ by
      have hae_S : (S (radix m n) : Group m → ℂ) =ᵐ[ν] partialSum m hm (radix m n) h := by
        rw [funext (partialSum_def m hm (radix m n) h)]
        refine (coeFn_sum_smul (Finset.range (radix m n)) _ (vilenkinL2 m hm) (vilenkinFun m)
          (coeFn_vilenkinL2 m hm)).trans (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [vilenkinHilbertBasis_repr_apply, fourierCoeff_congr_ae hm hh.coeFn_toLp]
      have hae_sub : (fun x ↦ partialSum m hm (radix m n) h x - h x) =ᵐ[ν]
          (⇑(S (radix m n) - H)) := by
        filter_upwards [hae_S, hh.coeFn_toLp, Lp.coeFn_sub (S (radix m n)) H] with x hx1 hx2 hx3
        rw [hx3, Pi.sub_apply, hx1, hx2]
      have h1 : eLpNorm (fun x ↦ partialSum m hm (radix m n) h x - h x) 1 ν ≤
          eLpNorm (⇑(S (radix m n) - H)) 2 ν := by
        rw [eLpNorm_congr_ae hae_sub]
        simpa [measure_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
          (f := ⇑(S (radix m n) - H)) (μ := ν) (p := 1) (q := 2) (by norm_num) zero_lt_one
      have hint_sub : Integrable (fun x ↦ partialSum m hm (radix m n) h x - h x) ν :=
        (integrable_partialSum m hm (radix m n) h).sub (hh.integrable one_le_two)
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_norm_eq_lintegral_eNorm hint_sub,
        ← eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable]
      exact (ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne h1).trans_eq (Lp.norm_def _).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSn_tend
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
  let g' : Group m → ℂ := hg.1.mk g
  have hgg' : g =ᵐ[ν] g' := hg.1.ae_eq_mk
  let gR : ℕ → Group m → ℂ := fun R x ↦ if ‖g' x‖ ≤ (R : ℝ) then g' x else 0
  have hgR_sm : ∀ R, StronglyMeasurable (gR R) := fun R ↦ by
    have hm' : Measurable g' := hg.1.stronglyMeasurable_mk.measurable
    exact (Measurable.ite (measurableSet_le hm'.norm measurable_const)
      hm' measurable_const).stronglyMeasurable
  have hgR_L2 : ∀ R, MemLp (gR R) 2 ν := fun R ↦
    MemLp.of_bound (hgR_sm R).aestronglyMeasurable (R : ℝ)
      (ae_of_all _ fun x ↦ by dsimp only [gR]; split_ifs with h <;> simp [h])
  have hgR_tend : Tendsto (fun R ↦ ∫ x, ‖g' x - gR R x‖ ∂ν) atTop (𝓝 0) := by
    have hint_g' : Integrable g' ν := hg.congr hgg'
    have h0 : ∫ x, (0 : ℝ) ∂ν = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g' x‖)
      (fun R ↦ (hint_g'.1.sub (hgR_sm R).aestronglyMeasurable).norm) hint_g'.norm
      (fun R ↦ ae_of_all _ fun x ↦ by
        dsimp only [gR]; split_ifs <;> simp)
      (ae_of_all _ fun x ↦ ?_)
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖g' x‖
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R₀, fun R hR ↦ by
      dsimp only [gR]; rw [ite_eq_left (hR₀.trans (Nat.cast_le.2 hR)), sub_self, norm_zero]⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 hgR_tend) (ε / 3) (by positivity)
  have hR' : ∫ x, ‖g' x - gR R x‖ ∂ν < ε / 3 := by
    have hnn : 0 ≤ ∫ x, ‖g' x - gR R x‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
    have hd := hR R le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have hg_sub_R : ∫ x, ‖g x - gR R x‖ ∂ν < ε / 3 := by
    have hae : (fun x ↦ ‖g x - gR R x‖) =ᵐ[ν] fun x ↦ ‖g' x - gR R x‖ :=
      hgg'.mono fun x hx ↦ by dsimp only; rw [hx]
    rwa [integral_congr_ae hae]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (hL2 (hgR_L2 R))) (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 : ∫ x, ‖partialSum m hm (radix m n) (gR R) x - gR R x‖ ∂ν < ε / 3 := by
    have hnn : 0 ≤ ∫ x, ‖partialSum m hm (radix m n) (gR R) x - gR R x‖ ∂ν :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hd := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have hint_sub1 : Integrable (fun x ↦ g x - gR R x) ν :=
    hg.sub ((hgR_L2 R).integrable one_le_two)
  have hint_sub2 : Integrable (fun x ↦ gR R x - g x) ν :=
    ((hgR_L2 R).integrable one_le_two).sub hg
  have h2 : ∫ x, ‖partialSum m hm (radix m n) (g - gR R) x‖ ∂ν ≤ ∫ x, ‖g x - gR R x‖ ∂ν :=
    integral_norm_partialSum_radix_le hm n hint_sub1
  have htri : ∀ x, ‖partialSum m hm (radix m n) g x - g x‖ ≤
      ‖partialSum m hm (radix m n) (g - gR R) x‖ +
        ‖partialSum m hm (radix m n) (gR R) x - gR R x‖ + ‖gR R x - g x‖ := fun x ↦ by
    rw [partialSum_sub hm (radix m n) hg ((hgR_L2 R).integrable one_le_two) x]
    have hsplit : partialSum m hm (radix m n) g x - g x =
        (partialSum m hm (radix m n) g x - partialSum m hm (radix m n) (gR R) x) +
          (partialSum m hm (radix m n) (gR R) x - gR R x) + (gR R x - g x) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hint_lhs : Integrable (fun x ↦ ‖partialSum m hm (radix m n) g x - g x‖) ν :=
    ((integrable_partialSum m hm (radix m n) g).sub hg).norm
  have hint_t1 : Integrable (fun x ↦ ‖partialSum m hm (radix m n) (g - gR R) x‖) ν :=
    (integrable_partialSum m hm (radix m n) (g - gR R)).norm
  have hint_t2 : Integrable (fun x ↦ ‖partialSum m hm (radix m n) (gR R) x - gR R x‖) ν :=
    ((integrable_partialSum m hm (radix m n) (gR R)).sub
      ((hgR_L2 R).integrable one_le_two)).norm
  have hint_t3 : Integrable (fun x ↦ ‖gR R x - g x‖) ν := hint_sub2.norm
  have hint_12 : Integrable (fun x ↦ ‖partialSum m hm (radix m n) (g - gR R) x‖ +
      ‖partialSum m hm (radix m n) (gR R) x - gR R x‖) ν := hint_t1.add hint_t2
  have hint_123 : Integrable (fun x ↦ ‖partialSum m hm (radix m n) (g - gR R) x‖ +
      ‖partialSum m hm (radix m n) (gR R) x - gR R x‖ + ‖gR R x - g x‖) ν := hint_12.add hint_t3
  have hle : ∫ x, ‖partialSum m hm (radix m n) g x - g x‖ ∂ν ≤
      (∫ x, ‖partialSum m hm (radix m n) (g - gR R) x‖ ∂ν +
        ∫ x, ‖partialSum m hm (radix m n) (gR R) x - gR R x‖ ∂ν) +
        ∫ x, ‖gR R x - g x‖ ∂ν := by
    refine (integral_mono hint_lhs hint_123 htri).trans_eq ?_
    rw [integral_add hint_12 hint_t3, integral_add hint_t1 hint_t2]
  have hsym : ∫ x, ‖gR R x - g x‖ ∂ν = ∫ x, ‖g x - gR R x‖ ∂ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ norm_sub_rev _ _)
  have hnn : 0 ≤ ∫ x, ‖partialSum m hm (radix m n) g x - g x‖ ∂ν :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Radix-scale $L^1$ convergence `∫ ‖S_{M_n, M_n} f - f‖ dμ₂ → 0` for `f ∈ L^1(G_m × G_m)`. -/
theorem tendsto_integral_norm_partialSum2D_radix_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) :
    Tendsto (fun n ↦ ∫ p, ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ ∂haarProd m hm)
      atTop (𝓝 0) := by
  let e := prodGroupEquiv m hm
  have hint1 : Integrable (f ∘ e.symm) (haarMeasure (prodBase m) (two_le_prodBase hm)) :=
    ((measurePreserving_prodGroupEquiv_symm m hm).integrable_comp_emb
      e.symm.measurableEmbedding).2 hf
  have heq : ∀ n, (∫ p, ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ ∂haarProd m hm) =
      ∫ x, ‖partialSum (prodBase m) (two_le_prodBase hm) (radix (prodBase m) n)
        (f ∘ e.symm) x - (f ∘ e.symm) x‖ ∂haarMeasure (prodBase m) (two_le_prodBase hm) := by
    intro n
    rw [← (measurePreserving_prodGroupEquiv m hm).integral_comp' (g := fun x ↦
      ‖partialSum (prodBase m) (two_le_prodBase hm) (radix (prodBase m) n)
        (f ∘ e.symm) x - (f ∘ e.symm) x‖)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [partialSum2D_radix_eq_partialSum_prodGroupEquiv hm n hf p]; simp [e]
  simp_rw [heq]
  exact tendsto_integral_norm_partialSum_radix_sub (two_le_prodBase hm) hint1

/-- Continuous embedding $H_1(G_m \times G_m) \hookrightarrow L^1(G_m \times G_m)$:
`∫ ‖f‖ dμ₂ ≤ hardyNorm2D m hm 1 f`. -/
theorem integral_norm_le_hardyNorm2D_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : MemHardy2D m hm 1 f) :
    ∫ p, ‖f p‖ ∂haarProd m hm ≤ hardyNorm2D m hm 1 f := by
  let μ₂ := haarProd m hm
  have hstep : ∀ n, ∫ p, ‖f p‖ ∂μ₂ ≤
      ∫ p, ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ ∂μ₂ +
        hardyNorm2D m hm 1 f := fun n ↦ by
    have hps_le : ∫ p, ‖partialSum2D m hm (radix m n) (radix m n) f p‖ ∂μ₂ ≤
        hardyNorm2D m hm 1 f := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_norm_eq_lintegral_eNorm (integrable_partialSum2D m hm _ _ f),
        hardyNorm2D_def]
      refine ENNReal.toReal_mono hf.2.2.ne ?_
      rw [eHardyNorm2D_def, div_one, ENNReal.rpow_one]
      refine lintegral_mono fun p ↦ ?_
      rw [dyadicMaximal2D_eq_iSup_partialSum2D hm hf.integrable]
      simpa using le_iSup (fun k ↦ ‖partialSum2D m hm (radix m k) (radix m k) f p‖ₑ) n
    have htri : ∀ p, ‖f p‖ ≤ ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ +
        ‖partialSum2D m hm (radix m n) (radix m n) f p‖ := fun p ↦ by
      have h1 : ‖f p‖ ≤ ‖f p - partialSum2D m hm (radix m n) (radix m n) f p‖ +
          ‖partialSum2D m hm (radix m n) (radix m n) f p‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (f p - partialSum2D m hm (radix m n) (radix m n) f p)
            (partialSum2D m hm (radix m n) (radix m n) f p)
      rwa [norm_sub_rev] at h1
    have hint1 : Integrable (fun p ↦ ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖) μ₂ :=
      ((integrable_partialSum2D m hm _ _ f).sub hf.integrable).norm
    have hint2 : Integrable (fun p ↦ ‖partialSum2D m hm (radix m n) (radix m n) f p‖) μ₂ :=
      (integrable_partialSum2D m hm _ _ f).norm
    have hint12 : Integrable (fun p ↦ ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ +
        ‖partialSum2D m hm (radix m n) (radix m n) f p‖) μ₂ := hint1.add hint2
    exact (integral_mono hf.integrable.norm hint12 htri).trans
      (by rw [integral_add hint1 hint2]; linarith)
  have htend : Tendsto (fun n ↦ ∫ p, ‖partialSum2D m hm (radix m n) (radix m n) f p - f p‖ ∂μ₂ +
      hardyNorm2D m hm 1 f) atTop (𝓝 (0 + hardyNorm2D m hm 1 f)) :=
    (tendsto_integral_norm_partialSum2D_radix_sub hm hf.integrable).add_const _
  simpa using ge_of_tendsto htend (Eventually.of_forall hstep)

/-! ### Section 3: 2D Atomic Decomposition for $H_p(G_m \times G_m)$ ($0 < p \le 1$) -/

/-- A function `a : Group m × Group m → ℂ` is a 2D Vilenkin `p`-atom if `0 < p`, `a` is
`haarProd m hm`-integrable, and either `a ≡ 1` or `a` is supported on a measurable subset `I` of a
square cylinder `squareCylinder m N p₀` with `μ₂(squareCylinder m N p₀) / (m N)^2 ≤ μ₂(I)`,
`\int_I a\,dμ₂ = 0`, and `‖a‖_{L^∞(μ₂)} ≤ μ₂(I)^{-1/p}`. -/
def IsPAtom2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (a : Group m × Group m → ℂ) : Prop :=
  0 < p ∧ Integrable a (haarProd m hm) ∧
    ((∀ q, a q = 1) ∨
      ∃ (N : ℕ) (p₀ : Group m × Group m) (I : Set (Group m × Group m)),
        MeasurableSet I ∧ I ⊆ squareCylinder m N p₀ ∧
          haarProd m hm (squareCylinder m N p₀) / (m N * m N : ℝ≥0∞) ≤ haarProd m hm I ∧
          (∀ q ∉ I, a q = 0) ∧ (∫ q in I, a q ∂haarProd m hm = 0) ∧
          eLpNorm a ∞ (haarProd m hm) ≤ (haarProd m hm I) ^ (-(1 / p)))

/-- Definitional unfolding of `Vilenkin.IsPAtom2D`. -/
theorem isPAtom2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (a : Group m × Group m → ℂ) :
    IsPAtom2D m hm p a = (0 < p ∧ Integrable a (haarProd m hm) ∧
      ((∀ q, a q = 1) ∨
        ∃ (N : ℕ) (p₀ : Group m × Group m) (I : Set (Group m × Group m)),
          MeasurableSet I ∧ I ⊆ squareCylinder m N p₀ ∧
            haarProd m hm (squareCylinder m N p₀) / (m N * m N : ℝ≥0∞) ≤ haarProd m hm I ∧
            (∀ q ∉ I, a q = 0) ∧ (∫ q in I, a q ∂haarProd m hm = 0) ∧
            eLpNorm a ∞ (haarProd m hm) ≤ (haarProd m hm I) ^ (-(1 / p)))) := by rfl

/-- Characterization of `Vilenkin.IsPAtom2D`. -/
@[simp, grind =]
theorem isPAtom2D_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {a : Group m × Group m → ℂ} :
    IsPAtom2D m hm p a ↔ 0 < p ∧ Integrable a (haarProd m hm) ∧
      ((∀ q, a q = 1) ∨
        ∃ (N : ℕ) (p₀ : Group m × Group m) (I : Set (Group m × Group m)),
          MeasurableSet I ∧ I ⊆ squareCylinder m N p₀ ∧
            haarProd m hm (squareCylinder m N p₀) / (m N * m N : ℝ≥0∞) ≤ haarProd m hm I ∧
            (∀ q ∉ I, a q = 0) ∧ (∫ q in I, a q ∂haarProd m hm = 0) ∧
            eLpNorm a ∞ (haarProd m hm) ≤ (haarProd m hm I) ^ (-(1 / p))) := by exact Iff.rfl

/-- Every 2D `p`-atom is `haarProd m hm`-integrable. -/
theorem IsPAtom2D.integrable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ}
    {a : Group m × Group m → ℂ} (ha : IsPAtom2D m hm p a) : Integrable a (haarProd m hm) :=
  ha.2.1

/-- The constant function `1` is a 2D `p`-atom for every `0 < p`. -/
theorem IsPAtom2D.const_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) :
    IsPAtom2D m hm p (fun _ ↦ 1) :=
  ⟨hp, integrable_const (1 : ℂ), Or.inl fun _ ↦ rfl⟩

/-- The zero function is a 2D `p`-atom for every `0 < p`. -/
theorem IsPAtom2D.zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) :
    IsPAtom2D m hm p (0 : Group m × Group m → ℂ) := by
  refine ⟨hp, integrable_zero _ _ _, Or.inr ⟨0, 0, squareCylinder m 0 0,
    measurableSet_squareCylinder m 0 0, Subset.rfl, ?_, fun _ _ ↦ rfl, by simp, by simp⟩⟩
  refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
  exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (lt_of_lt_of_le (by norm_num) (hm 0))
    (lt_of_lt_of_le (by norm_num) (hm 0)))

private lemma haarProd_squareCylinder_div_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    (p₀ : Group m × Group m) :
    0 < haarProd m hm (squareCylinder m N p₀) / (m N * m N : ℝ≥0∞) := by
  rw [haarProd_squareCylinder hm N p₀]
  exact ENNReal.div_pos
    (pow_ne_zero 2 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))

/-- Every 2D `1`-atom satisfies `eLpNorm a 1 (haarProd m hm) ≤ 1`. -/
theorem IsPAtom2D.eLpNorm_one_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m × Group m → ℂ}
    (ha : IsPAtom2D m hm 1 a) : eLpNorm a 1 (haarProd m hm) ≤ 1 := by
  let μ₂ := haarProd m hm
  rcases ha with ⟨_, ha_int, h1 | ⟨N, p₀, I, _, _, hI_lb, ha_supp, _, ha_norm⟩⟩
  · have ha_eq : a = fun _ ↦ 1 := funext h1
    rw [ha_eq, eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp
  · have hI_pos : 0 < μ₂ I := lt_of_lt_of_le (haarProd_squareCylinder_div_pos hm N p₀) hI_lb
    have hI_lt : μ₂ I < ⊤ := (measure_mono (Set.subset_univ I)).trans_lt
      (by rw [measure_univ]; exact ENNReal.one_lt_top)
    have hsub : Function.support a ⊆ I := fun q hq ↦ by_contra fun hnot ↦ hq (ha_supp q hnot)
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ₂.restrict I)
      (f := a) (p := 1) (q := ∞) le_top zero_lt_one
    rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset (p := ∞) ha_int.1 hsub,
      eLpNorm_restrict_eq_of_support_subset (p := 1) ha_int.1 hsub] at hcmp
    simp only [ENNReal.toReal_one, ENNReal.toReal_top, div_self one_ne_zero, div_zero, sub_zero,
      ENNReal.rpow_one] at hcmp
    rw [div_one, ENNReal.rpow_neg_one] at ha_norm
    calc eLpNorm a 1 μ₂ ≤ eLpNorm a ∞ μ₂ * μ₂ I := hcmp
      _ ≤ (μ₂ I)⁻¹ * μ₂ I := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel hI_pos.ne' hI_lt.ne

/-- Every 2D `1`-atom has `L¹` integral norm at most `1`. -/
theorem IsPAtom2D.integral_norm_le_one {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {a : Group m × Group m → ℂ} (ha : IsPAtom2D m hm 1 a) :
    ∫ q, ‖a q‖ ∂haarProd m hm ≤ 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_norm_eq_lintegral_eNorm ha.integrable,
    ← eLpNorm_one_eq_lintegral_eNorm ha.integrable.1]
  exact ha.eLpNorm_one_le

private lemma integral_eq_zero_of_isAtom_data {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {I : Set (Group m × Group m)} (hI : MeasurableSet I) {a : Group m × Group m → ℂ}
    (ha_supp : ∀ q ∉ I, a q = 0) (ha_set : ∫ q in I, a q ∂haarProd m hm = 0) :
    ∫ q, a q ∂haarProd m hm = 0 := by
  have hind : I.indicator a = a :=
    Set.indicator_eq_self.2 fun r hr ↦ by_contra fun hnot ↦ hr (ha_supp r hnot)
  rw [← hind, integral_indicator hI, ha_set]

private lemma partialSum2D_radix_eq_zero_of_isAtom_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {N k : ℕ} (hkN : k ≤ N) {p₀ : Group m × Group m} {I : Set (Group m × Group m)}
    (hI : MeasurableSet I) (hI_sub : I ⊆ squareCylinder m N p₀) {a : Group m × Group m → ℂ}
    (ha_supp : ∀ q ∉ I, a q = 0) (ha_set : ∫ q in I, a q ∂haarProd m hm = 0)
    (q : Group m × Group m) :
    partialSum2D m hm (radix m k) (radix m k) a q = 0 := by
  have hsub : I ⊆ squareCylinder m k p₀ := by
    refine hI_sub.trans ?_
    rw [squareCylinder_def, squareCylinder_def]
    exact Set.prod_mono (cylinder_anti hkN p₀.1) (cylinder_anti hkN p₀.2)
  have hmean := integral_eq_zero_of_isAtom_data hm hI ha_supp ha_set
  exact partialSum2D_def m hm _ _ a q ▸ Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by
      rw [fourierCoeff2D_eq_zero_of_subset_squareCylinder hm
        (fun r hr ↦ ha_supp r fun hrI ↦ hr (hsub hrI)) hmean
        (Finset.mem_range.1 hi) (Finset.mem_range.1 hj), zero_mul]

private lemma norm_partialSum2D_radix_le_of_eLpNorm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {a : Group m × Group m → ℂ} (ha_int : Integrable a (haarProd m hm)) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (ha_norm : eLpNorm a ∞ (haarProd m hm) ≤ B) (k : ℕ)
    (q : Group m × Group m) :
    ‖partialSum2D m hm (radix m k) (radix m k) a q‖ ≤ B.toReal := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  have hB_eq : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hB
  have ha_ae : ∀ᵐ r ∂haarProd m hm, ‖a r‖ ≤ B.toReal :=
    (ae_le_eLpNormEssSup (f := a) (μ := haarProd m hm)).mono fun r hr ↦
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (by rw [ofReal_norm, hB_eq]; exact hr.trans (eLpNormEssSup_le_eLpNorm_top.trans ha_norm))
  rw [partialSum2D_radix_eq_setAverage hm k ha_int q, norm_mul, norm_pow, Complex.norm_natCast]
  calc (radix m k : ℝ) ^ 2 * ‖∫ r in squareCylinder m k q, a r ∂haarProd m hm‖
      ≤ (radix m k : ℝ) ^ 2 * ∫ r in squareCylinder m k q, ‖a r‖ ∂haarProd m hm :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (radix m k : ℝ) ^ 2 * ∫ _r in squareCylinder m k q, B.toReal ∂haarProd m hm :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict ha_int.integrableOn.norm
          integrableOn_const (ae_restrict_of_ae ha_ae)) (by positivity)
    _ = B.toReal := by
        rw [setIntegral_const, smul_eq_mul, haarProd_real_squareCylinder hm k q, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (radix_ne_zero hmpos k))), one_mul]

/-- Every single 2D `p`-atom belongs to `MemHardy2D m hm p`. -/
theorem IsPAtom2D.memHardy2D_of_bounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {a : Group m × Group m → ℂ} (ha : IsPAtom2D m hm p a) : MemHardy2D m hm p a := by
  let μ₂ := haarProd m hm
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  rcases ha with ⟨hp, ha_int, h1 | ⟨N, p₀, I, hI_meas, hI_sub, hI_lb, ha_supp, ha_set, ha_norm⟩⟩
  · have ha_eq : a = fun _ ↦ 1 := funext h1
    have hmax : ∀ q, dyadicMaximal2D m hm a q = 1 := fun q ↦ by
      rw [dyadicMaximal2D_def]
      have hterm : ∀ n, ((radix m n : ℝ≥0∞) ^ 2) * ‖∫ r in squareCylinder m n q, a r ∂μ₂‖ₑ = 1 :=
        fun n ↦ by
          rw [ha_eq, setIntegral_const, Complex.real_smul, mul_one,
            haarProd_real_squareCylinder hm n q, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity),
            ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.2 (radix_pos hmpos n)) 2),
            ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.mul_inv_cancel (pow_ne_zero 2 (Nat.cast_ne_zero.2 (radix_ne_zero hmpos n)))
              (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)).ne]
      exact (iSup_congr hterm).trans iSup_const
    refine (memHardy2D_iff_lintegral_lt_top hm hp).2 ⟨ha_int, ?_⟩
    simp only [hmax, ENNReal.one_rpow, lintegral_one, measure_univ, ENNReal.one_lt_top]
  · have hI_pos : 0 < μ₂ I := lt_of_lt_of_le (haarProd_squareCylinder_div_pos hm N p₀) hI_lb
    have hpow_ne_top : (μ₂ I) ^ (-(1 / p)) ≠ ⊤ := by
      rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
        (ENNReal.inv_ne_top.2 hI_pos.ne')
    have hpt : ∀ q, dyadicMaximal2D m hm a q ^ p ≤
        (squareCylinder m N p₀).indicator (fun _ ↦ (μ₂ I)⁻¹) q := fun q ↦ by
      by_cases hq : q ∈ squareCylinder m N p₀
      · rw [Set.indicator_of_mem hq]
        have hmax_le : dyadicMaximal2D m hm a q ≤ (μ₂ I) ^ (-(1 / p)) := by
          rw [dyadicMaximal2D_eq_iSup_partialSum2D hm ha_int]
          refine iSup_le fun k ↦ ?_
          rw [← ENNReal.ofReal_toReal hpow_ne_top, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (norm_partialSum2D_radix_le_of_eLpNorm hm ha_int hpow_ne_top ha_norm k q)
        calc dyadicMaximal2D m hm a q ^ p ≤ ((μ₂ I) ^ (-(1 / p))) ^ p :=
              ENNReal.rpow_le_rpow hmax_le hp.le
          _ = (μ₂ I)⁻¹ := by
              rw [← ENNReal.rpow_mul, show -(1 / p) * p = -1 by field_simp, ENNReal.rpow_neg_one]
      · rw [Set.indicator_of_notMem hq]
        have hmax0 : dyadicMaximal2D m hm a q = 0 := by
          rw [dyadicMaximal2D_eq_iSup_partialSum2D hm ha_int]
          refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
          have hps0 : partialSum2D m hm (radix m k) (radix m k) a q = 0 := by
            by_cases hkN : k ≤ N
            · exact partialSum2D_radix_eq_zero_of_isAtom_le hm hkN hI_meas hI_sub ha_supp ha_set q
            · have hdisj : Disjoint (squareCylinder m k q) (squareCylinder m N p₀) := by
                refine Set.disjoint_left.2 fun r hr1 hr2 ↦ hq ?_
                have hrN : r ∈ squareCylinder m N q := by
                  rw [squareCylinder_def] at hr1 ⊢
                  exact Set.prod_mono (cylinder_anti (Nat.le_of_not_ge hkN) q.1)
                    (cylinder_anti (Nat.le_of_not_ge hkN) q.2) hr1
                rw [mem_squareCylinder_iff] at hrN hr2 ⊢
                exact ⟨fun j hj ↦ (hrN.1 j hj).symm.trans (hr2.1 j hj),
                  fun j hj ↦ (hrN.2 j hj).symm.trans (hr2.2 j hj)⟩
              rw [partialSum2D_radix_eq_setAverage hm k ha_int q,
                setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
                  ha_supp r fun hrI ↦ Set.disjoint_left.1 hdisj hr (hI_sub hrI), mul_zero]
          change ‖partialSum2D m hm (radix m k) (radix m k) a q‖ₑ ≤ 0
          rw [hps0, eNorm_zero]
        rw [hmax0, ENNReal.zero_rpow_of_pos hp]
    refine (memHardy2D_iff_lintegral_lt_top hm hp).2 ⟨ha_int, ?_⟩
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator (measurableSet_squareCylinder m N p₀), setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hI_pos)
      (measure_lt_top μ₂ (squareCylinder m N p₀))

private lemma isPAtom2D_of_prodGroupEquiv {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {a' : Group (prodBase m) → ℂ} (ha' : IsPAtom (prodBase m) (two_le_prodBase hm) p a') :
    IsPAtom2D m hm p (a' ∘ prodGroupEquiv m hm) := by
  let e := prodGroupEquiv m hm
  rcases ha' with ⟨hp, ha'_int, h1 | ⟨I', hI', ha'_supp, ha'_set, ha'_norm⟩⟩
  · exact ⟨hp, ((measurePreserving_prodGroupEquiv m hm).integrable_comp_emb
      e.measurableEmbedding).2 ha'_int, Or.inl fun q ↦ h1 (e q)⟩
  · obtain ⟨N, x₀, c, d, hcd, rfl⟩ := hI'
    let I := e ⁻¹' interval (prodBase m) N x₀ (Finset.Ico c d)
    let p₀ := e.symm x₀
    have hI_meas : MeasurableSet I := (measurableSet_interval _ _ _ _).preimage e.measurable
    have hI_sub : I ⊆ squareCylinder m N p₀ := by
      rw [← prodGroupEquiv_preimage_cylinder m hm N p₀]
      refine Set.preimage_mono ?_
      simpa [p₀, e] using interval_subset_cylinder (prodBase m) N x₀ (Finset.Ico c d)
    have hI_eq : haarProd m hm I =
        haarMeasure (prodBase m) (two_le_prodBase hm)
          (interval (prodBase m) N x₀ (Finset.Ico c d)) :=
      (measurePreserving_prodGroupEquiv m hm).measure_preimage_emb e.measurableEmbedding _
    have hI_lb : haarProd m hm (squareCylinder m N p₀) / (m N * m N : ℝ≥0∞) ≤
        haarProd m hm I := by
      rw [hI_eq, haarMeasure_interval (two_le_prodBase hm) N x₀ hcd.mem_range,
        haarProd_squareCylinder hm N p₀, radix_succ, radix_prodBase, Nat.cast_mul, Nat.cast_mul,
        prodBase_def, Nat.cast_mul, ← ENNReal.inv_pow, sq (radix m N : ℝ≥0∞),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← ENNReal.mul_inv
          (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))
          (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))]
      exact le_mul_of_one_le_right' (by exact_mod_cast hcd.nonempty_Ico.card_pos)
    have ha_set : ∫ q in I, (a' ∘ e) q ∂haarProd m hm = 0 := by
      change ∫ q in e ⁻¹' _, a' (e q) ∂haarProd m hm = 0
      rw [(measurePreserving_prodGroupEquiv m hm).setIntegral_preimage_emb
        e.measurableEmbedding a' _]
      exact ha'_set
    have ha_norm : eLpNorm (a' ∘ e) ∞ (haarProd m hm) ≤ (haarProd m hm I) ^ (-(1 / p)) := by
      rw [eLpNorm_comp_measurePreserving ha'_int.aestronglyMeasurable
        (measurePreserving_prodGroupEquiv m hm), hI_eq]
      exact ha'_norm
    exact ⟨hp, ((measurePreserving_prodGroupEquiv m hm).integrable_comp_emb
      e.measurableEmbedding).2 ha'_int, Or.inr ⟨N, p₀, I, hI_meas, hI_sub, hI_lb,
        fun q hq ↦ ha'_supp (e q) hq, ha_set, ha_norm⟩⟩

private lemma norm_partialSum2D_radix_le_of_isPAtom2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {a : Group m × Group m → ℂ} (ha : IsPAtom2D m hm p a) (n : ℕ) (q : Group m × Group m) :
    ‖partialSum2D m hm (radix m n) (radix m n) a q‖ ≤
      ((radix m n : ℝ≥0∞) ^ (2 / p)).toReal := by
  let μ₂ := haarProd m hm
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  have hMpos : 0 < radix m n := radix_pos hmpos n
  have hpow_ne_top : (radix m n : ℝ≥0∞) ^ (2 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by norm_num) ha.1.le) (ENNReal.natCast_ne_top _)
  rcases ha with ⟨hp, ha_int, h1 | ⟨N, p₀, I, hI_meas, hI_sub, hI_lb, ha_supp, ha_set, ha_norm⟩⟩
  · have ha_eq : a = fun _ ↦ 1 := funext h1
    have hps1 : partialSum2D m hm (radix m n) (radix m n) a q = 1 := by
      rw [partialSum2D_radix_eq_setAverage hm n ha_int q, ha_eq, setIntegral_const,
        Complex.real_smul, mul_one, haarProd_real_squareCylinder hm n q, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast, mul_inv_cancel₀
          (pow_ne_zero 2 (Nat.cast_ne_zero.2 hMpos.ne'))]
    rw [hps1, norm_one]
    exact ENNReal.toReal_mono hpow_ne_top
      (ENNReal.one_le_rpow (by exact_mod_cast hMpos) (div_pos (by norm_num) hp))
  · by_cases hnN : n ≤ N
    · rw [partialSum2D_radix_eq_zero_of_isAtom_le hm hnN hI_meas hI_sub ha_supp ha_set q,
        norm_zero]
      exact ENNReal.toReal_nonneg
    · have hNk : N + 1 ≤ n := Nat.lt_of_not_ge hnN
      have hI_pos : 0 < μ₂ I := lt_of_lt_of_le (haarProd_squareCylinder_div_pos hm N p₀) hI_lb
      have hpowI_ne_top : (μ₂ I) ^ (-(1 / p)) ≠ ⊤ := by
        rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
          (ENNReal.inv_ne_top.2 hI_pos.ne')
      have hI_ge : ((radix m n : ℝ≥0∞) ^ 2)⁻¹ ≤ μ₂ I := by
        have hrad : (radix m (N + 1) : ℝ≥0∞) ^ 2 ≤ (radix m n : ℝ≥0∞) ^ 2 := by
          gcongr; exact_mod_cast radix_le_radix hmpos hNk
        refine (ENNReal.inv_le_inv.2 hrad).trans (le_trans ?_ hI_lb)
        rw [haarProd_squareCylinder hm N p₀, radix_succ, Nat.cast_mul, mul_pow,
          ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, ← sq (m N : ℝ≥0∞),
          ENNReal.mul_inv (Or.inr (ENNReal.pow_lt_top (ENNReal.natCast_lt_top (radix m N))).ne)
            (Or.inl (ENNReal.pow_lt_top (ENNReal.natCast_lt_top (m N))).ne)]
      have hpow_le : (μ₂ I) ^ (-(1 / p)) ≤ (radix m n : ℝ≥0∞) ^ (2 / p) := by
        rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        calc (μ₂ I)⁻¹ ^ (1 / p) ≤ ((radix m n : ℝ≥0∞) ^ 2) ^ (1 / p) :=
              ENNReal.rpow_le_rpow ((ENNReal.inv_le_inv.2 hI_ge).trans_eq (inv_inv _))
                (one_div_nonneg.2 hp.le)
          _ = (radix m n : ℝ≥0∞) ^ (2 / p) := by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_one_div]
      exact (norm_partialSum2D_radix_le_of_eLpNorm hm ha_int hpowI_ne_top ha_norm n q).trans
        (ENNReal.toReal_mono hpow_ne_top hpow_le)

private lemma partialSum2D_eq_tsum_of_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {f : Group m × Group m → ℂ} {a : ℕ → Group m × Group m → ℂ} (ha : ∀ k, IsPAtom2D m hm p (a k))
    {μ : ℕ → ℂ} (hμ_sum : Summable fun k ↦ ‖μ k‖)
    (hrecon_rad : ∀ n q, partialSum2D m hm (radix m n) (radix m n) f q =
      ∑' k, μ k * partialSum2D m hm (radix m n) (radix m n) (a k) q)
    (M N : ℕ) (q : Group m × Group m) :
    partialSum2D m hm M N f q = ∑' k, μ k * partialSum2D m hm M N (a k) q := by
  let n := max M N
  have hMn : M ≤ radix m n := le_trans (le_max_left M N)
    (le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))) (two_pow_le_radix hm n))
  have hNn : N ≤ radix m n := le_trans (le_max_right M N)
    (le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))) (two_pow_le_radix hm n))
  let Cn : ℝ := ((radix m n : ℝ≥0∞) ^ (2 / p)).toReal
  let g : ℕ → Group m × Group m → ℂ := fun k r ↦
    μ k * partialSum2D m hm (radix m n) (radix m n) (a k) r
  have hg_int : ∀ k, Integrable (g k) (haarProd m hm) := fun k ↦
    (integrable_partialSum2D m hm (radix m n) (radix m n) (a k)).const_mul (μ k)
  have hg_sum : Summable fun k ↦ ∫ r, ‖g k r‖ ∂haarProd m hm :=
    (hμ_sum.mul_right Cn).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun k ↦ (integral_mono (hg_int k).norm (integrable_const _) fun r ↦ by
        dsimp only [g]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_partialSum2D_radix_le_of_isPAtom2D hm (ha k) n r)
          (norm_nonneg _)).trans_eq (by simp [Cn])
  have hfc_eq : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
      fourierCoeff2D m hm f i j = ∑' k, μ k * fourierCoeff2D m hm (a k) i j := fun i hi j hj ↦ by
    have hi_rad : i < radix m n := lt_of_lt_of_le (Finset.mem_range.1 hi) hMn
    have hj_rad : j < radix m n := lt_of_lt_of_le (Finset.mem_range.1 hj) hNn
    have hfc_f : fourierCoeff2D m hm f i j =
        fourierCoeff2D m hm (partialSum2D m hm (radix m n) (radix m n) f) i j := by
      rw [fourierCoeff2D_partialSum2D hm (radix m n) (radix m n) f i j,
        ite_eq_left ⟨hi_rad, hj_rad⟩]
    rw [hfc_f, funext (hrecon_rad n), fourierCoeff2D_tsum hm hg_int hg_sum i j]
    refine tsum_congr fun k ↦ ?_
    rw [show g k = μ k • partialSum2D m hm (radix m n) (radix m n) (a k) from rfl,
      fourierCoeff2D_smul, fourierCoeff2D_partialSum2D hm (radix m n) (radix m n) (a k) i j,
      ite_eq_left ⟨hi_rad, hj_rad⟩]
  have hnorm_fc : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
      ∀ k, ‖fourierCoeff2D m hm (a k) i j‖ ≤ Cn := fun i hi j hj k ↦ by
    have hfc_ak : fourierCoeff2D m hm (a k) i j =
        fourierCoeff2D m hm (partialSum2D m hm (radix m n) (radix m n) (a k)) i j := by
      rw [fourierCoeff2D_partialSum2D hm (radix m n) (radix m n) (a k) i j,
        ite_eq_left ⟨lt_of_lt_of_le (Finset.mem_range.1 hi) hMn,
          lt_of_lt_of_le (Finset.mem_range.1 hj) hNn⟩]
    rw [hfc_ak]
    exact (norm_fourierCoeff2D_le m hm _ i j).trans
      ((integral_mono (integrable_partialSum2D m hm _ _ (a k)).norm (integrable_const Cn)
        (norm_partialSum2D_radix_le_of_isPAtom2D hm (ha k) n)).trans_eq (by simp))
  have hsum_fc : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
      Summable fun k ↦ μ k * fourierCoeff2D m hm (a k) i j := fun i hi j hj ↦
    (hμ_sum.mul_right Cn).of_norm_bounded fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hnorm_fc i hi j hj k) (norm_nonneg _)
  have hsum_ij : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
      Summable fun k ↦ μ k * fourierCoeff2D m hm (a k) i j *
        (vilenkinFun m i q.1 * vilenkinFun m j q.2) := fun i hi j hj ↦
    (hsum_fc i hi j hj).mul_right _
  rw [partialSum2D_def]
  have hstep1 :
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
          fourierCoeff2D m hm f i j * (vilenkinFun m i q.1 * vilenkinFun m j q.2) =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
          ∑' k, μ k * fourierCoeff2D m hm (a k) i j *
            (vilenkinFun m i q.1 * vilenkinFun m j q.2) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hfc_eq i hi j hj, (hsum_fc i hi j hj).tsum_mul_right]
  have hinner_tsum : ∀ i ∈ Finset.range M,
      (∑ j ∈ Finset.range N, ∑' k, μ k * fourierCoeff2D m hm (a k) i j *
        (vilenkinFun m i q.1 * vilenkinFun m j q.2)) =
        ∑' k, ∑ j ∈ Finset.range N, μ k * fourierCoeff2D m hm (a k) i j *
          (vilenkinFun m i q.1 * vilenkinFun m j q.2) := fun i hi ↦
    (Summable.tsum_finsetSum (hsum_ij i hi)).symm
  rw [hstep1, Finset.sum_congr rfl hinner_tsum, ← Summable.tsum_finsetSum (fun i hi ↦
    summable_sum fun j hj ↦ hsum_ij i hi j hj)]
  refine tsum_congr fun k ↦ ?_
  rw [partialSum2D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- Atomic decomposition of `MemHardy2D m hm p` (`0 < p ≤ 1`) on bounded Vilenkin groups, with a
uniform constant `C < ⊤` (depending only on `m` and `p`) and two-sided quasinorm bounds. -/
theorem exists_atomicDecomp_of_memHardy2D {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Group m × Group m → ℂ},
      MemHardy2D m hm p f →
        ∃ (a : ℕ → Group m × Group m → ℂ) (μ : ℕ → ℂ),
          (∀ k, IsPAtom2D m hm p (a k)) ∧
            (∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm ≤ ∑' k, ‖μ k‖ₑ ^ p) ∧
            (∑' k, ‖μ k‖ₑ ^ p ≤ C * ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm) ∧
            (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
            (∀ M N q, partialSum2D m hm M N f q = ∑' k, μ k * partialSum2D m hm M N (a k) q) := by
  let e := prodGroupEquiv m hm
  let hm₂ := two_le_prodBase hm
  obtain ⟨C, hC_lt, hdecomp⟩ :=
    exists_atomicDecomp_of_memMartingaleHardy hm₂ (isBounded_prodBase hbdd) hp hp1
  refine ⟨C, hC_lt, fun {f} hf ↦ ?_⟩
  let f₁ : Group (prodBase m) → ℂ := f ∘ e.symm
  have hf₁_int : Integrable f₁ (haarMeasure (prodBase m) hm₂) :=
    ((measurePreserving_prodGroupEquiv_symm m hm).integrable_comp_emb
      e.symm.measurableEmbedding).2 hf.integrable
  let F : ℕ → Group (prodBase m) → ℂ :=
    fun n ↦ partialSum (prodBase m) hm₂ (radix (prodBase m) n) f₁
  have hmax_eq : ∀ q, dyadicMaximal2D m hm f q = martingaleMaximal F (e q) := fun q ↦ by
    rw [dyadicMaximal2D_eq_iSup_partialSum2D hm hf.integrable q, martingaleMaximal_def]
    exact iSup_congr fun n ↦
      congrArg ENorm.eNorm (partialSum2D_radix_eq_partialSum_prodGroupEquiv hm n hf.integrable q)
  have hlint_eq : ∫⁻ x, martingaleMaximal F x ^ p ∂haarMeasure (prodBase m) hm₂ =
      ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm := by
    rw [← (measurePreserving_prodGroupEquiv m hm).lintegral_comp_emb e.measurableEmbedding
      (fun x ↦ martingaleMaximal F x ^ p)]
    exact lintegral_congr fun q ↦ by rw [hmax_eq q]
  have hF_mem : MemMartingaleHardy (prodBase m) hm₂ p F := by
    refine ⟨hp, ?_, ?_⟩
    · refine (isMartingale_partialSum_radix hm₂ hf₁_int).congr
        (fun n ↦ (stronglyMeasurable_cylinderFiltration_iff_dependsOn (prodBase m) n _).2
          (dependsOn_partialSum hm₂ le_rfl f₁))
        (fun n ↦ EventuallyEq.of_eq rfl)
    · rw [hlint_eq]
      exact (memHardy2D_iff_lintegral_lt_top hm hp).1 hf |>.2
  obtain ⟨a', μ, ha', hlower', hbound', htsum_lt', hrecon'⟩ := hdecomp hF_mem
  let a : ℕ → Group m × Group m → ℂ := fun k ↦ a' k ∘ e
  have ha_atom : ∀ k, IsPAtom2D m hm p (a k) := fun k ↦ isPAtom2D_of_prodGroupEquiv hm (ha' k)
  have hlower : ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm ≤ ∑' k, ‖μ k‖ₑ ^ p :=
    hlint_eq ▸ hlower'
  have hbound : ∑' k, ‖μ k‖ₑ ^ p ≤ C * ∫⁻ q, dyadicMaximal2D m hm f q ^ p ∂haarProd m hm :=
    hlint_eq ▸ hbound'
  have hrecon_rad : ∀ n q,
      partialSum2D m hm (radix m n) (radix m n) f q =
        ∑' k, μ k * partialSum2D m hm (radix m n) (radix m n) (a k) q := by
    intro n q
    rw [partialSum2D_radix_eq_partialSum_prodGroupEquiv hm n hf.integrable q]
    change F n (e q) = _
    rw [← hrecon' n (e q)]
    refine tsum_congr fun k ↦ congrArg (μ k * ·) ?_
    have ha_eq : a' k = a k ∘ e.symm := funext fun x ↦ by simp [a, e]
    rw [ha_eq]
    exact (partialSum2D_radix_eq_partialSum_prodGroupEquiv hm n (ha_atom k).integrable q).symm
  have hμ_sum : Summable fun k ↦ ‖μ k‖ := by
    have hlt1 : ∀ᶠ k in cofinite, ‖μ k‖ₑ ^ p < 1 :=
      (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top htsum_lt'.ne).eventually
        (gt_mem_nhds zero_lt_one)
    have hle : ∀ᶠ k in cofinite, ‖μ k‖ₑ ≤ ‖μ k‖ₑ ^ p := hlt1.mono fun k hk ↦ by
      have hk1 : ‖μ k‖ₑ ≤ 1 := by_contra fun hnot ↦
        (not_lt.2 hk.le) (ENNReal.one_lt_rpow (not_le.1 hnot) hp)
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hk1 hp1
    have hs_fin : {k | ¬ ‖μ k‖ₑ ≤ ‖μ k‖ₑ ^ p}.Finite := eventually_cofinite.1 hle
    have htsum_ne_top : ∑' k, ‖μ k‖ₑ ≠ ⊤ := by
      rw [← sum_add_tsum_compl hs_fin.toFinset (fun k ↦ ‖μ k‖ₑ)]
      exact ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top).ne,
        ne_top_of_le_ne_top htsum_lt'.ne ((tsum_le_tsum fun k ↦ not_not.1 fun hnot ↦
          k.2 (hs_fin.mem_toFinset.2 hnot)).trans
            (tsum_comp_le_tsum_of_injective Subtype.coe_injective _))⟩
    change Summable fun k ↦ (‖μ k‖₊ : ℝ)
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1
      (by simpa only [eNorm_eq_nnNorm] using htsum_ne_top))
  exact ⟨a, μ, ha_atom, hlower, hbound, htsum_lt',
    partialSum2D_eq_tsum_of_radix hm ha_atom hμ_sum hrecon_rad⟩

/-- Atomic decomposition of `MemHardy2D m hm 1` on bounded Vilenkin groups with a uniform constant
`0 < C` (depending only on `m`) and two-sided `L¹` / `H₁` norm bounds. -/
theorem exists_atomicDecomp2D_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Group m × Group m → ℂ},
      MemHardy2D m hm 1 f →
        ∃ (a : ℕ → Group m × Group m → ℂ) (μ : ℕ → ℂ),
          (∀ k, IsPAtom2D m hm 1 (a k)) ∧ Summable (fun k ↦ ‖μ k‖) ∧
            (hardyNorm2D m hm 1 f ≤ ∑' k, ‖μ k‖) ∧
            (∑' k, ‖μ k‖ ≤ C * hardyNorm2D m hm 1 f) ∧
            (∀ M N q, partialSum2D m hm M N f q = ∑' k, μ k * partialSum2D m hm M N (a k) q) := by
  obtain ⟨C_en, hC_lt, hdecomp⟩ :=
    exists_atomicDecomp_of_memHardy2D hm hbdd zero_lt_one le_rfl
  let C : ℝ := max C_en.toReal 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_le : C_en ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hC_lt.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨C, hC_pos, fun {f} hf ↦ ?_⟩
  obtain ⟨a, μ, ha, hlower, hbound, htsum_lt, hrecon⟩ := hdecomp hf
  simp only [ENNReal.rpow_one] at hlower hbound htsum_lt
  have hμ_sum : Summable fun k ↦ ‖μ k‖ := by
    have hnn : Summable fun k ↦ ‖μ k‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using htsum_lt.ne)
    simpa only [coe_nnNorm] using NNReal.summable_coe.2 hnn
  have hofReal_tsum : ENNReal.ofReal (∑' k, ‖μ k‖) = ∑' k, ‖μ k‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hμ_sum]
    simp_rw [ofReal_norm]
  have hreal_lower : hardyNorm2D m hm 1 f ≤ ∑' k, ‖μ k‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ norm_nonneg _),
      hofReal_tsum, hardyNorm2D_def, ENNReal.ofReal_toReal hf.2.2.ne, eHardyNorm2D_def,
      div_one, ENNReal.rpow_one]
    simpa only [ENNReal.rpow_one] using hlower
  have hreal_bound : ∑' k, ‖μ k‖ ≤ C * hardyNorm2D m hm 1 f := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (hardyNorm2D_nonneg m hm 1 f)),
      hofReal_tsum, ENNReal.ofReal_mul hC_pos.le, hardyNorm2D_def,
      ENNReal.ofReal_toReal hf.2.2.ne, eHardyNorm2D_def, div_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]
    exact hbound.trans (mul_le_mul_of_nonneg_right hC_le zero_le)
  exact ⟨a, μ, ha, hμ_sum, hreal_lower, hreal_bound, hrecon⟩

end Vilenkin
