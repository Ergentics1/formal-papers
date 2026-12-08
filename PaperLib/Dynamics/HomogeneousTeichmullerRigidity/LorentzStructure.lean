module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzBoundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Structure Theory of `O⁺(n, 1)` and `SO⁺(n, 1)`: Decompositions and Mautner Generation

Building on `LorentzBoundary`, this module develops the Lie-theoretic decomposition theory and
Mautner generation theorem for `O⁺(WithLp 2 (E × ℝ))` and `SO⁺(WithLp 2 (E × ℝ))`:

1. **Subgroups `A`, `N⁺`, `N⁻`**: `lorentzBoost`, `lorentzUpperHorocycle`,
   `lorentzLowerHorocycle` and their `SO⁺` counterparts `lorentzBoostSO`,
   `lorentzUpperHorocycleSO`, `lorentzLowerHorocycleSO`, with exact group laws, continuity,
   geodesic–horocycle conjugation formulas, and membership in
   `Dynamics.backwardHorosphericalSubgroup` and `Dynamics.forwardHorosphericalSubgroup`.
2. **Iwasawa and Cartan decompositions**: `specialLorentzHomeomorphUpperHalfSpaceProdK`,
   `existsUnique_iwasawa_decomp`, `exists_cartan_decomp`, and transitivity of `O⁺` / `SO⁺` on
   ordered pairs of distinct boundary points.
3. **Mautner generation theorem**: `sl2ToLorentz`, `sl2ToLorentzSO`, and
   `mautnerSubgroup_lorentzBoostSO_eq_top` (for `1 ≤ Module.finrank ℝ E`).
-/

@[expose] public section

noncomputable section

open Filter Manifold Metric Set Topology
open scoped InnerProductSpace MatrixGroups Pointwise

namespace TauCeti

/-! ### 1. Subgroups `A`, `N⁺`, `N⁻`, Conjugation, Iwasawa, and Cartan Decompositions -/

section SubgroupsAndDecompositions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geodesic boost `a_t = lorentzSimilarity (exp t) _ id 0` in `O⁺(WithLp 2 (E × ℝ))`. -/
def lorentzBoost (t : ℝ) : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  lorentzSimilarity (Real.exp t) (Real.exp_pos t) (LinearIsometryEquiv.refl ℝ E) 0

theorem lorentzBoost_eq_similarity (t : ℝ) :
    lorentzBoost (E := E) t =
      lorentzSimilarity (Real.exp t) (Real.exp_pos t) (LinearIsometryEquiv.refl ℝ E) 0 := rfl

@[simp] theorem lorentzBoost_zero : lorentzBoost (E := E) 0 = 1 := by
  simp [lorentzBoost, Real.exp_zero]

theorem lorentzBoost_add (s t : ℝ) :
    lorentzBoost (E := E) (s + t) = lorentzBoost s * lorentzBoost t := by
  simp only [lorentzBoost, lorentzSimilarity_mul, Real.exp_add, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero]

@[simp] theorem lorentzBoost_inv (t : ℝ) : (lorentzBoost (E := E) t)⁻¹ = lorentzBoost (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← lorentzBoost_add, add_neg_cancel, lorentzBoost_zero])

@[simp] theorem lorentzBoost_pow (t : ℝ) (n : ℕ) :
    lorentzBoost (E := E) t ^ n = lorentzBoost (n * t) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← lorentzBoost_add]; congr 1; push_cast; ring

theorem lorentzBoost_apply_base (t : ℝ) :
    lorentzBoost (E := E) t (1, 0) = (Real.cosh t, WithLp.toLp 2 (0, Real.sinh t)) := by
  rw [lorentzBoost, lorentzSimilarity_apply_eq]
  simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, add_zero, mul_one,
    LinearIsometryEquiv.coe_refl, id_eq, inner_zero_right, mul_zero, norm_zero,
    zero_pow two_ne_zero, smul_zero, ← Real.exp_neg]
  exact Prod.ext (Real.cosh_eq t).symm ((WithLp.ext_iff 2).mpr (Prod.ext rfl (Real.sinh_eq t).symm))

/-- Upper unipotent horocycle `n⁺(b) = lorentzSimilarity 1 _ id b`. -/
def lorentzUpperHorocycle (b : E) : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) b

theorem lorentzUpperHorocycle_eq_similarity (b : E) :
    lorentzUpperHorocycle b = lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) b := rfl

@[simp] theorem lorentzUpperHorocycle_zero : lorentzUpperHorocycle (0 : E) = 1 :=
  lorentzSimilarity_one

theorem lorentzUpperHorocycle_add (b₁ b₂ : E) :
    lorentzUpperHorocycle (b₁ + b₂) =
      lorentzUpperHorocycle b₁ * lorentzUpperHorocycle b₂ := by
  simp only [lorentzUpperHorocycle, lorentzSimilarity_mul, mul_one, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.coe_refl, id_eq, one_smul, add_comm]

@[simp] theorem lorentzUpperHorocycle_inv (b : E) :
    (lorentzUpperHorocycle b)⁻¹ = lorentzUpperHorocycle (-b) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← lorentzUpperHorocycle_add, add_neg_cancel, lorentzUpperHorocycle_zero])

/-- Lower unipotent horocycle `n⁻(b) = J * n⁺(b) * J`. -/
def lorentzLowerHorocycle (b : E) : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  lorentzUnitInversion * lorentzUpperHorocycle b * lorentzUnitInversion

@[simp] theorem lorentzLowerHorocycle_zero : lorentzLowerHorocycle (0 : E) = 1 := by
  simp [lorentzLowerHorocycle]

theorem lorentzLowerHorocycle_add (b₁ b₂ : E) :
    lorentzLowerHorocycle (b₁ + b₂) =
      lorentzLowerHorocycle b₁ * lorentzLowerHorocycle b₂ := by
  simp only [lorentzLowerHorocycle, lorentzUpperHorocycle_add]
  have hJ : (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
    lorentzUnitInversion_mul_self
  calc lorentzUnitInversion * (lorentzUpperHorocycle b₁ * lorentzUpperHorocycle b₂) *
          lorentzUnitInversion
      = lorentzUnitInversion * lorentzUpperHorocycle b₁ *
          (lorentzUnitInversion * lorentzUnitInversion) *
          lorentzUpperHorocycle b₂ * lorentzUnitInversion := by rw [hJ]; group
    _ = _ := by group

@[simp] theorem lorentzLowerHorocycle_inv (b : E) :
    (lorentzLowerHorocycle b)⁻¹ = lorentzLowerHorocycle (-b) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← lorentzLowerHorocycle_add, add_neg_cancel, lorentzLowerHorocycle_zero])

/-- Geodesic conjugation expands upper horocycles: `a_t n⁺(b) a_t⁻¹ = n⁺(e^t • b)`. -/
theorem lorentzBoost_conj_upperHorocycle (t : ℝ) (b : E) :
    lorentzBoost t * lorentzUpperHorocycle b * (lorentzBoost t)⁻¹ =
      lorentzUpperHorocycle (Real.exp t • b) := by
  rw [lorentzBoost_inv, lorentzBoost, lorentzBoost, lorentzUpperHorocycle, lorentzUpperHorocycle,
    lorentzSimilarity_mul, lorentzSimilarity_mul]
  simp only [LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq, mul_one,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, smul_zero, add_zero, zero_add]

/-- Geodesic conjugation contracts lower horocycles: `a_t n⁻(b) a_t⁻¹ = n⁻(e^{-t} • b)`. -/
theorem lorentzBoost_conj_lowerHorocycle (t : ℝ) (b : E) :
    lorentzBoost t * lorentzLowerHorocycle b * (lorentzBoost t)⁻¹ =
      lorentzLowerHorocycle (Real.exp (-t) • b) := by
  have hJ : ∀ s : ℝ, lorentzUnitInversion * lorentzBoost (E := E) s * lorentzUnitInversion =
      lorentzBoost (-s) := fun s ↦ by
    rw [lorentzBoost, lorentzBoost, lorentzUnitInversion_conj_similarity_zero]
    simp [Real.exp_neg]
  have hJJ : (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
    lorentzUnitInversion_mul_self
  rw [lorentzLowerHorocycle, lorentzLowerHorocycle, lorentzBoost_inv]
  calc lorentzBoost t * (lorentzUnitInversion * lorentzUpperHorocycle b * lorentzUnitInversion) *
          lorentzBoost (-t)
      = (lorentzUnitInversion * lorentzUnitInversion) * lorentzBoost t * lorentzUnitInversion *
          lorentzUpperHorocycle b * lorentzUnitInversion * lorentzBoost (-t) *
          (lorentzUnitInversion * lorentzUnitInversion) := by rw [hJJ]; group
    _ = lorentzUnitInversion * ((lorentzUnitInversion * lorentzBoost t * lorentzUnitInversion) *
          lorentzUpperHorocycle b *
          (lorentzUnitInversion * lorentzBoost (-t) * lorentzUnitInversion)) *
          lorentzUnitInversion := by group
    _ = lorentzUnitInversion * (lorentzBoost (-t) * lorentzUpperHorocycle b *
          (lorentzBoost (-t))⁻¹) * lorentzUnitInversion := by
        rw [hJ t, hJ (-t), neg_neg, lorentzBoost_inv, neg_neg]
    _ = lorentzUnitInversion * lorentzUpperHorocycle (Real.exp (-t) • b) *
          lorentzUnitInversion := by rw [lorentzBoost_conj_upperHorocycle]

section FiniteDimSubgroups

variable [FiniteDimensional ℝ E]

theorem continuous_lorentzBoost : Continuous (lorentzBoost (E := E)) := by
  refine OrthochronousLorentz.continuous_of_apply fun v ↦ ?_
  have hfun : (fun t : ℝ ↦ lorentzBoost t v) = fun t ↦
      ((Real.exp t * (v.1 + v.2.snd) + Real.exp (-t) * (v.1 - v.2.snd)) / 2,
        WithLp.toLp 2 (v.2.fst,
          (Real.exp t * (v.1 + v.2.snd) - Real.exp (-t) * (v.1 - v.2.snd)) / 2)) := by
    funext t; rw [lorentzBoost, lorentzSimilarity_apply_eq]; simp [Real.exp_neg]
  rw [hfun]
  have he1 : Continuous (fun t : ℝ ↦ Real.exp t * (v.1 + v.2.snd)) :=
    Real.continuous_exp.mul continuous_const
  have he2 : Continuous (fun t : ℝ ↦ Real.exp (-t) * (v.1 - v.2.snd)) :=
    (Real.continuous_exp.comp continuous_neg).mul continuous_const
  exact ((he1.add he2).div_const 2).prodMk
    ((WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp
      (continuous_const.prodMk ((he1.sub he2).div_const 2)))

theorem continuous_lorentzUpperHorocycle : Continuous (lorentzUpperHorocycle (E := E)) := by
  refine OrthochronousLorentz.continuous_of_apply fun v ↦ ?_
  have hfun : (fun b : E ↦ lorentzUpperHorocycle b v) = fun b ↦
      let u := v.1 - v.2.snd
      let w' := (v.1 + v.2.snd) + 2 * ⟪v.2.fst, b⟫_ℝ + ‖b‖ ^ 2 * u
      ((w' + u) / 2, WithLp.toLp 2 (v.2.fst + u • b, (w' - u) / 2)) := by
    funext b; rw [lorentzUpperHorocycle, lorentzSimilarity_apply_eq]; simp
  rw [hfun]
  have hw' : Continuous (fun b : E ↦
      (v.1 + v.2.snd) + 2 * ⟪v.2.fst, b⟫_ℝ + ‖b‖ ^ 2 * (v.1 - v.2.snd)) :=
    (continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))).add
      ((continuous_norm.pow 2).mul continuous_const)
  exact ((hw'.add continuous_const).div_const 2).prodMk
    ((WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp
      ((continuous_const.add (continuous_const.smul continuous_id)).prodMk
        ((hw'.sub continuous_const).div_const 2)))

theorem continuous_lorentzLowerHorocycle : Continuous (lorentzLowerHorocycle (E := E)) :=
  (continuous_const.mul continuous_lorentzUpperHorocycle).mul continuous_const

theorem lorentzBoost_mem_SO (t : ℝ) :
    lorentzBoost (E := E) t ∈ specialOrthochronousLorentzSubgroup (WithLp 2 (E × ℝ)) :=
  mem_specialOrthochronousLorentz_of_continuous_path continuous_lorentzBoost lorentzBoost_zero t

theorem lorentzUpperHorocycle_mem_SO (b : E) :
    lorentzUpperHorocycle b ∈ specialOrthochronousLorentzSubgroup (WithLp 2 (E × ℝ)) := by
  have hpath : Continuous (fun s : ℝ ↦ lorentzUpperHorocycle (s • b)) :=
    continuous_lorentzUpperHorocycle.comp (continuous_id.smul continuous_const)
  simpa using mem_specialOrthochronousLorentz_of_continuous_path hpath (by simp) 1

theorem lorentzLowerHorocycle_mem_SO (b : E) :
    lorentzLowerHorocycle b ∈ specialOrthochronousLorentzSubgroup (WithLp 2 (E × ℝ)) := by
  rw [mem_specialOrthochronousLorentzSubgroup, lorentzLowerHorocycle]
  have hu : (OrthochronousLorentz.detHom (lorentzUpperHorocycle b) : ℝ) = 1 :=
    mem_specialOrthochronousLorentzSubgroup.mp (lorentzUpperHorocycle_mem_SO b)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hu, mul_one, ← Units.val_mul, ← map_mul,
    lorentzUnitInversion_mul_self, map_one, Units.val_one]

/-- Geodesic boost in `SO⁺(WithLp 2 (E × ℝ))`. -/
def lorentzBoostSO (t : ℝ) : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  ⟨lorentzBoost t, lorentzBoost_mem_SO t⟩

@[simp] theorem coe_lorentzBoostSO (t : ℝ) : (lorentzBoostSO (E := E) t).1 = lorentzBoost t := rfl

@[simp] theorem lorentzBoostSO_zero : lorentzBoostSO (E := E) 0 = 1 := Subtype.ext lorentzBoost_zero

theorem lorentzBoostSO_add (s t : ℝ) :
    lorentzBoostSO (E := E) (s + t) = lorentzBoostSO s * lorentzBoostSO t :=
  Subtype.ext (lorentzBoost_add s t)

@[simp] theorem lorentzBoostSO_inv (t : ℝ) :
    (lorentzBoostSO (E := E) t)⁻¹ = lorentzBoostSO (-t) := Subtype.ext (lorentzBoost_inv t)

@[simp] theorem lorentzBoostSO_pow (t : ℝ) (n : ℕ) :
    lorentzBoostSO (E := E) t ^ n = lorentzBoostSO (n * t) :=
  Subtype.ext (by simpa only [SubmonoidClass.coe_pow, coe_lorentzBoostSO] using
    lorentzBoost_pow (E := E) t n)

theorem continuous_lorentzBoostSO : Continuous (lorentzBoostSO (E := E)) :=
  continuous_lorentzBoost.subtype_mk _

/-- Upper horocycle in `SO⁺(WithLp 2 (E × ℝ))`. -/
def lorentzUpperHorocycleSO (b : E) : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  ⟨lorentzUpperHorocycle b, lorentzUpperHorocycle_mem_SO b⟩

@[simp] theorem coe_lorentzUpperHorocycleSO (b : E) :
    (lorentzUpperHorocycleSO b).1 = lorentzUpperHorocycle b := rfl

@[simp] theorem lorentzUpperHorocycleSO_zero : lorentzUpperHorocycleSO (0 : E) = 1 :=
  Subtype.ext lorentzUpperHorocycle_zero

theorem lorentzUpperHorocycleSO_add (b₁ b₂ : E) :
    lorentzUpperHorocycleSO (b₁ + b₂) =
      lorentzUpperHorocycleSO b₁ * lorentzUpperHorocycleSO b₂ :=
  Subtype.ext (lorentzUpperHorocycle_add b₁ b₂)

@[simp] theorem lorentzUpperHorocycleSO_inv (b : E) :
    (lorentzUpperHorocycleSO b)⁻¹ = lorentzUpperHorocycleSO (-b) :=
  Subtype.ext (lorentzUpperHorocycle_inv b)

theorem continuous_lorentzUpperHorocycleSO : Continuous (lorentzUpperHorocycleSO (E := E)) :=
  continuous_lorentzUpperHorocycle.subtype_mk _

/-- Lower horocycle in `SO⁺(WithLp 2 (E × ℝ))`. -/
def lorentzLowerHorocycleSO (b : E) : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  ⟨lorentzLowerHorocycle b, lorentzLowerHorocycle_mem_SO b⟩

@[simp] theorem coe_lorentzLowerHorocycleSO (b : E) :
    (lorentzLowerHorocycleSO b).1 = lorentzLowerHorocycle b := rfl

@[simp] theorem lorentzLowerHorocycleSO_zero : lorentzLowerHorocycleSO (0 : E) = 1 :=
  Subtype.ext lorentzLowerHorocycle_zero

theorem lorentzLowerHorocycleSO_add (b₁ b₂ : E) :
    lorentzLowerHorocycleSO (b₁ + b₂) =
      lorentzLowerHorocycleSO b₁ * lorentzLowerHorocycleSO b₂ :=
  Subtype.ext (lorentzLowerHorocycle_add b₁ b₂)

@[simp] theorem lorentzLowerHorocycleSO_inv (b : E) :
    (lorentzLowerHorocycleSO b)⁻¹ = lorentzLowerHorocycleSO (-b) :=
  Subtype.ext (lorentzLowerHorocycle_inv b)

theorem continuous_lorentzLowerHorocycleSO : Continuous (lorentzLowerHorocycleSO (E := E)) :=
  continuous_lorentzLowerHorocycle.subtype_mk _

theorem lorentzBoostSO_conj_upperHorocycleSO (t : ℝ) (b : E) :
    lorentzBoostSO t * lorentzUpperHorocycleSO b * (lorentzBoostSO t)⁻¹ =
      lorentzUpperHorocycleSO (Real.exp t • b) :=
  Subtype.ext (lorentzBoost_conj_upperHorocycle t b)

theorem lorentzBoostSO_conj_lowerHorocycleSO (t : ℝ) (b : E) :
    lorentzBoostSO t * lorentzLowerHorocycleSO b * (lorentzBoostSO t)⁻¹ =
      lorentzLowerHorocycleSO (Real.exp (-t) • b) :=
  Subtype.ext (lorentzBoost_conj_lowerHorocycle t b)

/-- Every upper horocycle lies in `Dynamics.backwardHorosphericalSubgroup (lorentzBoostSO 1)`. -/
theorem lorentzUpperHorocycleSO_mem_backwardHorosphericalSubgroup (b : E) :
    lorentzUpperHorocycleSO b ∈
      Dynamics.backwardHorosphericalSubgroup (lorentzBoostSO (E := E) 1) := by
  rw [Dynamics.mem_backwardHorosphericalSubgroup_iff]
  have hfun : (fun n : ℕ ↦ (lorentzBoostSO (E := E) 1 ^ n)⁻¹ * lorentzUpperHorocycleSO b *
        lorentzBoostSO 1 ^ n) =
      fun n : ℕ ↦ lorentzUpperHorocycleSO (Real.exp (-(n : ℝ)) • b) := by
    funext n
    rw [lorentzBoostSO_pow, mul_one, lorentzBoostSO_inv]
    simpa only [lorentzBoostSO_inv, neg_neg] using
      lorentzBoostSO_conj_upperHorocycleSO (-(n : ℝ)) b
  rw [hfun, ← lorentzUpperHorocycleSO_zero (E := E)]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) • b) atTop (𝓝 (0 : E)) := by
    simpa only [Function.comp_def, zero_smul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).smul
        (tendsto_const_nhds (x := b))
  exact (continuous_lorentzUpperHorocycleSO.continuousAt (x := (0 : E))).tendsto.comp hexp

/-- Every lower horocycle lies in `Dynamics.forwardHorosphericalSubgroup (lorentzBoostSO 1)`. -/
theorem lorentzLowerHorocycleSO_mem_forwardHorosphericalSubgroup (b : E) :
    lorentzLowerHorocycleSO b ∈
      Dynamics.forwardHorosphericalSubgroup (lorentzBoostSO (E := E) 1) := by
  rw [Dynamics.mem_forwardHorosphericalSubgroup_iff]
  have hfun : (fun n : ℕ ↦ lorentzBoostSO (E := E) 1 ^ n * lorentzLowerHorocycleSO b *
        (lorentzBoostSO 1 ^ n)⁻¹) =
      fun n : ℕ ↦ lorentzLowerHorocycleSO (Real.exp (-(n : ℝ)) • b) := by
    funext n; rw [lorentzBoostSO_pow, mul_one, lorentzBoostSO_conj_lowerHorocycleSO]
  rw [hfun, ← lorentzLowerHorocycleSO_zero (E := E)]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) • b) atTop (𝓝 (0 : E)) := by
    simpa only [Function.comp_def, zero_smul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).smul
        (tendsto_const_nhds (x := b))
  exact (continuous_lorentzLowerHorocycleSO.continuousAt (x := (0 : E))).tendsto.comp hexp

/-- The soluble section `p = (x, t) ↦ n⁺(x) * a_{log t}` in `SO⁺`. -/
def upperHalfSpaceIwasawaSection (p : UpperHalfSpace E) :
    SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) :=
  lorentzUpperHorocycleSO (p : WithLp 2 (E × ℝ)).fst *
    lorentzBoostSO (Real.log (UpperHalfSpace.height p))

theorem upperHalfSpaceIwasawaSection_smul_base (p : UpperHalfSpace E) :
    (upperHalfSpaceIwasawaSection p).1 • cayleyToHyperboloid upperHalfSpaceBasePoint =
      cayleyToHyperboloid p := by
  have hpos : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
  have hcoe : (upperHalfSpaceIwasawaSection p).1 =
      lorentzSimilarity (UpperHalfSpace.height p) hpos (.refl ℝ E)
        (p : WithLp 2 (E × ℝ)).fst := by
    change lorentzUpperHorocycle (p : WithLp 2 (E × ℝ)).fst *
        lorentzBoost (Real.log (UpperHalfSpace.height p)) = _
    rw [lorentzUpperHorocycle, lorentzBoost, lorentzSimilarity_mul]
    simp only [one_mul, LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq,
      one_smul, zero_add, Real.exp_log hpos]
  rw [hcoe, ← cayleyToHyperboloid_similarity]
  congr 1
  apply UpperHalfSpace.ext
  apply (WithLp.ext_iff 2).mpr
  simp only [UpperHalfSpace.coe_similarity_apply, coe_upperHalfSpaceBasePoint,
    height_upperHalfSpaceBasePoint, WithLp.toLp_fst, map_zero, smul_zero, zero_add, mul_one,
    WithLp.ofLp_toLp]
  exact Prod.ext rfl (UpperHalfSpace.snd_coe p).symm

theorem continuous_upperHalfSpaceIwasawaSection :
    Continuous (upperHalfSpaceIwasawaSection (E := E)) := by
  have hcoe : Continuous (UpperHalfSpace.coe (E := E)) := UpperHalfSpace.contMDiff_coe.continuous
  have hfst : Continuous (fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).fst) :=
    (WithLp.fstL 2 ℝ E ℝ).continuous.comp hcoe
  have hht : Continuous (fun p : UpperHalfSpace E ↦ UpperHalfSpace.height p) := by
    have heq : (UpperHalfSpace.height (E := E)) =
        (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe :=
      funext fun p ↦ (UpperHalfSpace.snd_coe p).symm
    rw [heq]; exact (WithLp.sndL 2 ℝ E ℝ).continuous.comp hcoe
  exact (continuous_lorentzUpperHorocycleSO.comp hfst).mul
    (continuous_lorentzBoostSO.comp (hht.log fun p ↦ (UpperHalfSpace.height_pos p).ne'))

/-- **Iwasawa homeomorphism** `SO⁺(WithLp 2 (E × ℝ)) ≃ₜ UpperHalfSpace E × K`. -/
def specialLorentzHomeomorphUpperHalfSpaceProdK :
    SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) ≃ₜ
      UpperHalfSpace E × specialLorentzBaseStabilizer (WithLp 2 (E × ℝ)) where
  toFun g :=
    let p := hyperboloidToUpperHalfSpace
      (g.1 • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
    (p, ⟨(upperHalfSpaceIwasawaSection p)⁻¹ * g, by
      rw [mem_specialLorentzBaseStabilizer_iff]
      have h1 : ((upperHalfSpaceIwasawaSection p)⁻¹ * g).1 •
          cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) =
          cayleyToHyperboloid upperHalfSpaceBasePoint := by
        change ((upperHalfSpaceIwasawaSection p).1⁻¹ * g.1) • _ = _
        rw [mul_smul, ← cayley_hyperboloidToUpperHalfSpace (g.1 • cayleyToHyperboloid _),
          ← upperHalfSpaceIwasawaSection_smul_base p, inv_smul_smul]
      simpa only [OrthochronousLorentz.coe_smul_hyperboloid, cayleyToHyperboloid_basePoint] using
        congrArg Subtype.val h1⟩)
  invFun pk := upperHalfSpaceIwasawaSection pk.1 * pk.2.1
  left_inv g := by dsimp only; group
  right_inv pk := by
    rcases pk with ⟨p, k⟩
    have hko : k.1.1 • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) =
        cayleyToHyperboloid upperHalfSpaceBasePoint := Subtype.ext (by
      simpa only [OrthochronousLorentz.coe_smul_hyperboloid, cayleyToHyperboloid_basePoint] using
        mem_specialLorentzBaseStabilizer_iff.mp k.2)
    have hp : hyperboloidToUpperHalfSpace
        ((upperHalfSpaceIwasawaSection p * k.1).1 •
          cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) = p := by
      change hyperboloidToUpperHalfSpace (((upperHalfSpaceIwasawaSection p).1 * k.1.1) • _) = p
      rw [mul_smul, hko, upperHalfSpaceIwasawaSection_smul_base p,
        hyperboloidToUpperHalfSpace_cayley]
    refine Prod.ext hp (Subtype.ext ?_)
    dsimp only; rw [hp]; group
  continuous_toFun := by
    let pFun : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) → UpperHalfSpace E :=
      fun g ↦ hyperboloidToUpperHalfSpace (g.1 • cayleyToHyperboloid upperHalfSpaceBasePoint)
    have hp : Continuous pFun :=
      PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph.symm.continuous.comp
        (OrthochronousLorentz.continuous_smul_hyperboloid.comp
          (continuous_subtype_val.prodMk continuous_const))
    have hk : Continuous (fun g ↦ (upperHalfSpaceIwasawaSection (pFun g))⁻¹ * g) :=
      ((continuous_upperHalfSpaceIwasawaSection.comp hp).inv).mul continuous_id
    exact hp.prodMk (hk.subtype_mk _)
  continuous_invFun :=
    (continuous_upperHalfSpaceIwasawaSection.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)

@[simp] theorem fst_specialLorentzHomeomorphUpperHalfSpaceProdK
    (g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) :
    (specialLorentzHomeomorphUpperHalfSpaceProdK g).1 =
      hyperboloidToUpperHalfSpace
        (g.1 • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) := rfl

@[simp] theorem specialLorentzHomeomorphUpperHalfSpaceProdK_symm_apply
    (p : UpperHalfSpace E) (k : specialLorentzBaseStabilizer (WithLp 2 (E × ℝ))) :
    specialLorentzHomeomorphUpperHalfSpaceProdK.symm (p, k) =
      lorentzUpperHorocycleSO (p : WithLp 2 (E × ℝ)).fst *
        lorentzBoostSO (Real.log (UpperHalfSpace.height p)) * k.1 := rfl

theorem specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst
    (g₁ g₂ : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) :
    (specialLorentzHomeomorphUpperHalfSpaceProdK (g₁ * g₂)).1 =
      lorentzToUpperHalfSpaceIsom g₁.1 (specialLorentzHomeomorphUpperHalfSpaceProdK g₂).1 := by
  simp [fst_specialLorentzHomeomorphUpperHalfSpaceProdK, lorentzToUpperHalfSpaceIsom_apply,
    mul_smul]

theorem specialLorentzHomeomorphUpperHalfSpaceProdK_mul_right
    (g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))
    (k : specialLorentzBaseStabilizer (WithLp 2 (E × ℝ))) :
    specialLorentzHomeomorphUpperHalfSpaceProdK (g * k.1) =
      ((specialLorentzHomeomorphUpperHalfSpaceProdK g).1,
        (specialLorentzHomeomorphUpperHalfSpaceProdK g).2 * k) := by
  have hko : k.1.1 • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) =
      cayleyToHyperboloid upperHalfSpaceBasePoint := Subtype.ext (by
    simpa only [OrthochronousLorentz.coe_smul_hyperboloid, cayleyToHyperboloid_basePoint] using
      mem_specialLorentzBaseStabilizer_iff.mp k.2)
  have hfst : (specialLorentzHomeomorphUpperHalfSpaceProdK (g * k.1)).1 =
      (specialLorentzHomeomorphUpperHalfSpaceProdK g).1 := by
    change hyperboloidToUpperHalfSpace ((g.1 * k.1.1) • _) =
      hyperboloidToUpperHalfSpace (g.1 • _)
    rw [mul_smul, hko]
  refine Prod.ext hfst (Subtype.ext ?_)
  change (upperHalfSpaceIwasawaSection
      (specialLorentzHomeomorphUpperHalfSpaceProdK (g * k.1)).1)⁻¹ * (g * k.1) =
    (upperHalfSpaceIwasawaSection (specialLorentzHomeomorphUpperHalfSpaceProdK g).1)⁻¹ * g * k.1
  rw [hfst, mul_assoc]

/-- **Iwasawa decomposition** `G = N⁺ A K` in `SO⁺(WithLp 2 (E × ℝ))`. -/
theorem existsUnique_iwasawa_decomp (g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) :
    ∃! x : E × ℝ × specialLorentzBaseStabilizer (WithLp 2 (E × ℝ)),
      g = lorentzUpperHorocycleSO x.1 * lorentzBoostSO x.2.1 * x.2.2.1 := by
  let pk := specialLorentzHomeomorphUpperHalfSpaceProdK g
  refine ⟨((pk.1 : WithLp 2 (E × ℝ)).fst, Real.log (UpperHalfSpace.height pk.1), pk.2),
    ?_, ?_⟩
  · exact (specialLorentzHomeomorphUpperHalfSpaceProdK.symm_apply_apply g).symm.trans
      (specialLorentzHomeomorphUpperHalfSpaceProdK_symm_apply pk.1 pk.2)
  · rintro ⟨b, t, k⟩ hg
    let p : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (b, Real.exp t))
      (by simpa using Real.exp_pos t)
    have hsymm : specialLorentzHomeomorphUpperHalfSpaceProdK.symm (p, k) = g := by
      rw [specialLorentzHomeomorphUpperHalfSpaceProdK_symm_apply, hg]
      simp [p, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk, Real.log_exp]
    have hpk : (p, k) = pk := by
      have h := congrArg specialLorentzHomeomorphUpperHalfSpaceProdK hsymm
      rwa [specialLorentzHomeomorphUpperHalfSpaceProdK.apply_symm_apply] at h
    have hp : p = pk.1 := congrArg Prod.fst hpk
    have hk : k = pk.2 := congrArg Prod.snd hpk
    refine Prod.ext ?_ (Prod.ext ?_ hk)
    · rw [← hp]; simp [p, UpperHalfSpace.coe_mk]
    · rw [← hp]; simp [p, UpperHalfSpace.height_mk, Real.log_exp]

end FiniteDimSubgroups

/-- **Cartan decomposition** `G = K A⁺ K` in `O⁺(WithLp 2 (E × ℝ))`. -/
theorem exists_cartan_decomp (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) :
    ∃ (k₁ k₂ : lorentzBaseStabilizer (WithLp 2 (E × ℝ))) (t : ℝ),
      0 ≤ t ∧
      t = Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
        (g • cayleyToHyperboloid upperHalfSpaceBasePoint) ∧
      g = k₁.1 * lorentzBoost t * k₂.1 := by
  let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
  let q := g • o
  let t := Hyperboloid.hyperboloidDist o q
  have ht_nonneg : 0 ≤ t := Hyperboloid.hyperboloidDist_nonneg o q
  have hs_eq : (q : ℝ × WithLp 2 (E × ℝ)).1 = Real.cosh t := by
    have h := Hyperboloid.cosh_hyperboloidDist o q
    rw [show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint] at h
    simpa [t, lorentzForm_apply] using h.symm
  have hv_sq : ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 = Real.sinh t ^ 2 := by
    have h1 := Hyperboloid.time_sq q; rw [hs_eq] at h1
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hsinh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht_nonneg
  have hv_norm : ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ = Real.sinh t := by
    nlinarith [norm_nonneg (q : ℝ × WithLp 2 (E × ℝ)).2]
  have hnorm_e :
      ‖WithLp.toLp 2 ((0 : E), Real.sinh t)‖ = ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ := by
    have hsq : ‖WithLp.toLp 2 ((0 : E), Real.sinh t)‖ ^ 2 = Real.sinh t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp
    rw [hv_norm]; nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), Real.sinh t))]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq hnorm_e
  let k₁ : lorentzBaseStabilizer (WithLp 2 (E × ℝ)) :=
    ⟨lorentzOfLinearIsometryEquiv R, lorentzOfLinearIsometryEquiv_mem_baseStabilizer R⟩
  let g₁ : OrthochronousLorentz (WithLp 2 (E × ℝ)) := k₁.1 * lorentzBoost t
  have hk₁_a : g₁ (1, 0) = g (1, 0) := by
    change k₁.1 (lorentzBoost t (1, 0)) = g (1, 0)
    rw [lorentzBoost_apply_base]
    change (Real.cosh t, R (WithLp.toLp 2 (0, Real.sinh t))) = g (1, 0)
    rw [hR, ← hs_eq]
    have hq_val : (q : ℝ × WithLp 2 (E × ℝ)) = g (1, 0) := by
      rw [show (q : ℝ × WithLp 2 (E × ℝ)) = g (o : ℝ × WithLp 2 (E × ℝ)) from
        OrthochronousLorentz.coe_smul_hyperboloid g o,
        show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint]
    exact Prod.ext (congrArg Prod.fst hq_val) (congrArg Prod.snd hq_val)
  let k₂_val : OrthochronousLorentz (WithLp 2 (E × ℝ)) := g₁⁻¹ * g
  have hk₂_mem : k₂_val ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) := by
    rw [mem_lorentzBaseStabilizer_iff]
    change g₁⁻¹ (g (1, 0)) = (1, 0)
    rw [← hk₁_a, g₁.inv_apply_apply]
  refine ⟨k₁, ⟨k₂_val, hk₂_mem⟩, t, ht_nonneg, rfl, ?_⟩
  change g = g₁ * (g₁⁻¹ * g)
  group

/-- `O⁺(WithLp 2 (E × ℝ))` acts transitively on ordered pairs of distinct boundary points. -/
theorem OrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity
    {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hne : ξ₁ ≠ ξ₂) :
    ∃ g : OrthochronousLorentz (WithLp 2 (E × ℝ)),
      g • ξ₁ = sphereZero ∧ g • ξ₂ = sphereInfinity := by
  obtain ⟨g₁, hg₁⟩ :=
    OrthochronousLorentz.exists_smul_sphere_eq ξ₂ (sphereInfinity (E := E))
  have h1ne : g₁ • ξ₁ ≠ sphereInfinity := fun h ↦
    hne (MulAction.injective g₁ (h.trans hg₁.symm))
  obtain ⟨z, hz⟩ := exists_stereoToSphere_eq h1ne
  refine ⟨lorentzUpperHorocycle (-z) * g₁, ?_, ?_⟩
  · rw [mul_smul, ← hz, lorentzUpperHorocycle, lorentzSimilarity_smul_stereoToSphere]; simp
  · rw [mul_smul, hg₁, lorentzUpperHorocycle, lorentzSimilarity_smul_sphereInfinity]

/-- For `1 ≤ Module.finrank ℝ E`, `SO⁺(WithLp 2 (E × ℝ))` acts transitively on `sphere 0 1`. -/
theorem SpecialOrthochronousLorentz.exists_smul_sphere_eq_prod [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (θ₁ θ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    ∃ g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)), g.1 • θ₁ = θ₂ := by
  have hdimV : 2 ≤ Module.finrank ℝ (WithLp 2 (E × ℝ)) := by
    have heq : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ (E × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq
    rw [heq, Module.finrank_prod, Module.finrank_self]; omega
  exact SpecialOrthochronousLorentz.exists_smul_sphere_eq hdimV θ₁ θ₂

/-- For `1 ≤ Module.finrank ℝ E`, `SO⁺(WithLp 2 (E × ℝ))` acts transitively on ordered
distinct pairs of boundary points. -/
theorem SpecialOrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity
    [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hne : ξ₁ ≠ ξ₂) :
    ∃ g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)),
      g.1 • ξ₁ = sphereZero ∧ g.1 • ξ₂ = sphereInfinity := by
  obtain ⟨g₁, hg₁⟩ :=
    SpecialOrthochronousLorentz.exists_smul_sphere_eq_prod hdim ξ₂ (sphereInfinity (E := E))
  have h1ne : g₁.1 • ξ₁ ≠ sphereInfinity := fun h ↦
    hne (MulAction.injective g₁.1 (h.trans hg₁.symm))
  obtain ⟨z, hz⟩ := exists_stereoToSphere_eq h1ne
  refine ⟨lorentzUpperHorocycleSO (-z) * g₁, ?_, ?_⟩
  · change (lorentzUpperHorocycle (-z) * g₁.1) • ξ₁ = sphereZero
    rw [mul_smul, ← hz, lorentzUpperHorocycle, lorentzSimilarity_smul_stereoToSphere]; simp
  · change (lorentzUpperHorocycle (-z) * g₁.1) • ξ₂ = sphereInfinity
    rw [mul_smul, hg₁, lorentzUpperHorocycle, lorentzSimilarity_smul_sphereInfinity]

end SubgroupsAndDecompositions

/-! ### 2. Mautner Generation Theorem for `SO⁺(WithLp 2 (E × ℝ))` -/

section MautnerGeneration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric-square linear action of a `2 × 2` matrix along a unit vector `e ∈ E`. -/
def sl2ToLorentzLinear (e : E) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (ℝ × WithLp 2 (E × ℝ)) →ₗ[ℝ] (ℝ × WithLp 2 (E × ℝ)) where
  toFun v :=
    let w := v.1 + v.2.snd
    let u := v.1 - v.2.snd
    let y := ⟪v.2.fst, e⟫_ℝ
    let w' := M 0 0 ^ 2 * w + 2 * M 0 0 * M 0 1 * y + M 0 1 ^ 2 * u
    let y' := M 0 0 * M 1 0 * w + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * y + M 0 1 * M 1 1 * u
    let u' := M 1 0 ^ 2 * w + 2 * M 1 0 * M 1 1 * y + M 1 1 ^ 2 * u
    ((w' + u') / 2, WithLp.toLp 2 (v.2.fst + (y' - y) • e, (w' - u') / 2))
  map_add' v₁ v₂ := by
    refine Prod.ext (by simp [inner_add_left]; ring) ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_add,
        inner_add_left]; module
    · simp only [Prod.fst_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_add,
        inner_add_left]; ring
  map_smul' r v := by
    refine Prod.ext (by simp [inner_smul_left]; ring) ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.ofLp_smul,
        smul_eq_mul, RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]; module
    · simp only [Prod.smul_fst, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.ofLp_smul,
        smul_eq_mul, RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]; ring

theorem sl2ToLorentzLinear_mul {e : E} (he : ‖e‖ = 1)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × WithLp 2 (E × ℝ)) :
    sl2ToLorentzLinear e (M₁ * M₂) v =
      sl2ToLorentzLinear e M₁ (sl2ToLorentzLinear e M₂ v) := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hee, mul_one]; ring
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hee, mul_one, add_assoc, ← add_smul]
    congr 2; ring
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hee, mul_one]; ring

theorem sl2ToLorentzLinear_one (e : E) (v : ℝ × WithLp 2 (E × ℝ)) :
    sl2ToLorentzLinear e 1 v = v := by
  have hvf : v.2.ofLp.1 = v.2.fst := rfl
  have hvs : v.2.ofLp.2 = v.2.snd := rfl
  refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]; ring
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, hvf]
    have h0 : 1 * 0 * (v.1 + v.2.snd) + (1 * 1 + 0 * 0) * ⟪v.2.fst, e⟫_ℝ +
        0 * 1 * (v.1 - v.2.snd) - ⟪v.2.fst, e⟫_ℝ = 0 := by ring
    rw [h0, zero_smul, add_zero]
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, hvs]; ring

section FiniteDimMautner

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem sl2ToLorentzLinear_lorentzForm_diag {e : E} (he : ‖e‖ = 1) (M : SL(2, ℝ))
    (v : ℝ × WithLp 2 (E × ℝ)) :
    lorentzForm (sl2ToLorentzLinear e (M : Matrix (Fin 2) (Fin 2) ℝ) v)
      (sl2ToLorentzLinear e (M : Matrix (Fin 2) (Fin 2) ℝ) v) = lorentzForm v v := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hvf : v.2.ofLp.1 = v.2.fst := rfl
  have hvs : v.2.ofLp.2 = v.2.snd := rfl
  have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcomm : ⟪e, v.2.fst⟫_ℝ = ⟪v.2.fst, e⟫_ℝ := real_inner_comm v.2.fst e
  rw [lorentzForm_apply, lorentzForm_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, hvf, hvs, hR,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hcomm, hee]
  linear_combination
    -((v.1 + v.2.snd) * (v.1 - v.2.snd) - ⟪v.2.fst, e⟫_ℝ ^ 2) *
      (M 0 0 * M 1 1 - M 0 1 * M 1 0 + 1) * hdet

/-- Group homomorphism `SL(2, ℝ) →* O⁺(WithLp 2 (E × ℝ))` along a unit vector `e ∈ E`. -/
def sl2ToLorentz {e : E} (he : ‖e‖ = 1) :
    SL(2, ℝ) →* OrthochronousLorentz (WithLp 2 (E × ℝ)) where
  toFun M :=
    let L : (ℝ × WithLp 2 (E × ℝ)) →L[ℝ] (ℝ × WithLp 2 (E × ℝ)) :=
      { toLinearMap := sl2ToLorentzLinear e (M : Matrix (Fin 2) (Fin 2) ℝ)
        cont := (sl2ToLorentzLinear e _).continuous_of_finiteDimensional }
    let Linv : (ℝ × WithLp 2 (E × ℝ)) →L[ℝ] (ℝ × WithLp 2 (E × ℝ)) :=
      { toLinearMap := sl2ToLorentzLinear e ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
        cont := (sl2ToLorentzLinear e _).continuous_of_finiteDimensional }
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.det_coe; rwa [Matrix.det_fin_two] at h
    have hright : ∀ v, L (Linv v) = v := fun v ↦ by
      change sl2ToLorentzLinear e M (sl2ToLorentzLinear e (M⁻¹ : SL(2, ℝ)) v) = v
      rw [← sl2ToLorentzLinear_mul he, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, sl2ToLorentzLinear_one]
    have hleft : ∀ v, Linv (L v) = v := fun v ↦ by
      change sl2ToLorentzLinear e (M⁻¹ : SL(2, ℝ)) (sl2ToLorentzLinear e M v) = v
      rw [← sl2ToLorentzLinear_mul he, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, sl2ToLorentzLinear_one]
    { toEquiv :=
        { toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap Linv.toLinearMap
            (LinearMap.ext hright) (LinearMap.ext hleft)
          continuous_toFun := L.continuous
          continuous_invFun := Linv.continuous }
      lorentzForm_map' :=
        lorentzForm_map_of_diag (L := L) (sl2ToLorentzLinear_lorentzForm_diag he M)
      future_pos' := by
        change 0 < (M 0 0 ^ 2 * (1 + 0) + 2 * M 0 0 * M 0 1 * ⟪(0 : E), e⟫_ℝ +
          M 0 1 ^ 2 * (1 - 0) + (M 1 0 ^ 2 * (1 + 0) + 2 * M 1 0 * M 1 1 * ⟪(0 : E), e⟫_ℝ +
          M 1 1 ^ 2 * (1 - 0))) / 2
        simp only [add_zero, sub_zero, mul_one, inner_zero_left, mul_zero]
        nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0), hdet] }
  map_one' := OrthochronousLorentz.ext fun v ↦ sl2ToLorentzLinear_one e v
  map_mul' M₁ M₂ := OrthochronousLorentz.ext fun v ↦ sl2ToLorentzLinear_mul he M₁ M₂ v

theorem sl2ToLorentz_apply {e : E} (he : ‖e‖ = 1) (M : SL(2, ℝ))
    (v : ℝ × WithLp 2 (E × ℝ)) :
    sl2ToLorentz he M v = sl2ToLorentzLinear e (M : Matrix (Fin 2) (Fin 2) ℝ) v := rfl

theorem sl2ToLorentz_upperHorocycle {e : E} (he : ‖e‖ = 1) (s : ℝ) :
    sl2ToLorentz he (Dynamics.sl2UpperHorocycle s) = lorentzUpperHorocycle (s • e) := by
  apply OrthochronousLorentz.ext; intro v
  rw [sl2ToLorentz_apply, lorentzUpperHorocycle, lorentzSimilarity_apply_eq]
  refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp [sl2ToLorentzLinear, inner_smul_right, norm_smul, he]; ring
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Dynamics.sl2UpperHorocycle_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      WithLp.ofLp_toLp, LinearIsometryEquiv.coe_refl, id_eq, inv_one, smul_smul]
    congr 2; ring
  · simp [sl2ToLorentzLinear, inner_smul_right, norm_smul, he]; ring

theorem sl2ToLorentz_lowerHorocycle {e : E} (he : ‖e‖ = 1) (s : ℝ) :
    sl2ToLorentz he (Dynamics.sl2LowerHorocycle s) = lorentzLowerHorocycle (s • e) := by
  apply OrthochronousLorentz.ext; intro v
  rw [sl2ToLorentz_apply, lorentzLowerHorocycle, OrthochronousLorentz.mul_apply,
    OrthochronousLorentz.mul_apply, lorentzUnitInversion_apply, lorentzUnitInversion_apply,
    lorentzUpperHorocycle, lorentzSimilarity_apply_eq]
  refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp [sl2ToLorentzLinear, inner_smul_right, norm_smul, he]; ring
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Dynamics.sl2LowerHorocycle_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.coe_refl,
      id_eq, inv_one, smul_smul, sub_neg_eq_add]
    congr 2; ring
  · simp [sl2ToLorentzLinear, inner_smul_right, norm_smul, he]; ring

theorem sl2ToLorentz_geodesic {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    sl2ToLorentz he (Dynamics.sl2Geodesic (t / 2)) = lorentzBoost t := by
  have hexp_pos : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  have hexp_neg : Real.exp (-(t / 2)) ^ 2 = (Real.exp t)⁻¹ := by
    rw [sq, ← Real.exp_add, ← neg_add, add_halves, Real.exp_neg]
  have hexp_mul : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply OrthochronousLorentz.ext; intro v
  rw [sl2ToLorentz_apply, lorentzBoost, lorentzSimilarity_apply_eq]
  refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp [sl2ToLorentzLinear, hexp_pos, hexp_neg]
  · simp only [sl2ToLorentzLinear, LinearMap.coe_mk, AddHom.coe_mk, Dynamics.sl2Geodesic_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and, WithLp.ofLp_toLp,
      hexp_mul, LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero]
    have h0 : Real.exp (t / 2) * 0 * (v.1 + v.2.snd) + (1 + 0 * 0) * ⟪v.2.fst, e⟫_ℝ +
        0 * Real.exp (-(t / 2)) * (v.1 - v.2.snd) - ⟪v.2.fst, e⟫_ℝ = 0 := by ring
    rw [h0, zero_smul, add_zero]
  · simp [sl2ToLorentzLinear, hexp_pos, hexp_neg]

private def sl2Rotation (φ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.cos φ else if i = 0 ∧ j = 1 then Real.sin φ
    else if i = 1 ∧ j = 0 then -Real.sin φ else Real.cos φ, by
      rw [Matrix.det_fin_two]; simp [← sq, Real.cos_sq_add_sin_sq]⟩

private def sl2WeylElement : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0, by
      rw [Matrix.det_fin_two]; simp⟩

private lemma sl2ToLorentz_rotation_mem_baseStabilizer {e : E} (he : ‖e‖ = 1) (φ : ℝ) :
    sl2ToLorentz he (sl2Rotation φ) ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) := by
  rw [mem_lorentzBaseStabilizer_iff, sl2ToLorentz_apply]
  refine Prod.ext (by simp [sl2ToLorentzLinear, sl2Rotation, Real.cos_sq_add_sin_sq])
    ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp [sl2ToLorentzLinear, sl2Rotation, mul_comm]
  · simp [sl2ToLorentzLinear, sl2Rotation]

private lemma sl2ToLorentz_rotation_apply_eLast {e : E} (he : ‖e‖ = 1) (φ : ℝ) :
    sl2ToLorentz he (sl2Rotation φ) (0, WithLp.toLp 2 (0, 1)) =
      (0, WithLp.toLp 2 ((-Real.sin (2 * φ)) • e, Real.cos (2 * φ))) := by
  rw [sl2ToLorentz_apply]
  refine Prod.ext (by simp [sl2ToLorentzLinear, sl2Rotation])
    ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · simp only [sl2ToLorentzLinear, sl2Rotation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and, WithLp.toLp_fst,
      WithLp.toLp_snd, WithLp.ofLp_toLp, zero_add, zero_sub, inner_zero_left, mul_zero, mul_one,
      mul_neg, sub_zero, Real.sin_two_mul]
    congr 1; ring
  · simp [sl2ToLorentzLinear, sl2Rotation, Real.cos_two_mul']; ring

private lemma sl2ToLorentz_weyl_apply {e : E} (he : ‖e‖ = 1) (v : ℝ × WithLp 2 (E × ℝ)) :
    sl2ToLorentz he sl2WeylElement v =
      (v.1, WithLp.toLp 2 ((ℝ ∙ e)ᗮ.reflection v.2.fst, -v.2.snd)) := by
  rw [sl2ToLorentz_apply]
  have hrefl : (ℝ ∙ e)ᗮ.reflection v.2.fst =
      v.2.fst + (-(2 * ⟪v.2.fst, e⟫_ℝ)) • e := by
    simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he,
      real_inner_comm e v.2.fst]
    norm_num
    module
  refine Prod.ext (by simp [sl2ToLorentzLinear, sl2WeylElement])
    ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
  · rw [hrefl]
    simp only [sl2ToLorentzLinear, sl2WeylElement, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      WithLp.ofLp_toLp]
    congr 2; ring
  · simp [sl2ToLorentzLinear, sl2WeylElement]; ring

theorem sl2ToLorentz_mem_SO {e : E} (he : ‖e‖ = 1) (M : SL(2, ℝ)) :
    sl2ToLorentz he M ∈ specialOrthochronousLorentzSubgroup (WithLp 2 (E × ℝ)) := by
  have hle : Subgroup.closure (Set.range Dynamics.sl2UpperHorocycle ∪
      Set.range Dynamics.sl2LowerHorocycle) ≤
      (specialOrthochronousLorentzSubgroup (WithLp 2 (E × ℝ))).comap (sl2ToLorentz he) := by
    rw [Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, sl2ToLorentz_upperHorocycle]
      exact lorentzUpperHorocycle_mem_SO (s • e)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, sl2ToLorentz_lowerHorocycle]
      exact lorentzLowerHorocycle_mem_SO (s • e)
  rw [Dynamics.closure_range_sl2Horocycles_eq_top] at hle
  exact hle trivial

/-- Bundled homomorphism `SL(2, ℝ) →* SO⁺(WithLp 2 (E × ℝ))` along a unit vector `e`. -/
def sl2ToLorentzSO {e : E} (he : ‖e‖ = 1) :
    SL(2, ℝ) →* SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) where
  toFun M := ⟨sl2ToLorentz he M, sl2ToLorentz_mem_SO he M⟩
  map_one' := Subtype.ext (map_one (sl2ToLorentz he))
  map_mul' M₁ M₂ := Subtype.ext (map_mul (sl2ToLorentz he) M₁ M₂)

theorem sl2ToLorentzSO_mem_mautner {e : E} (he : ‖e‖ = 1) (M : SL(2, ℝ)) :
    sl2ToLorentzSO he M ∈ Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1) := by
  have hle : Subgroup.closure (Set.range Dynamics.sl2UpperHorocycle ∪
      Set.range Dynamics.sl2LowerHorocycle) ≤
      (Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1)).comap (sl2ToLorentzSO he) := by
    rw [Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap,
        show sl2ToLorentzSO he (Dynamics.sl2UpperHorocycle s) = lorentzUpperHorocycleSO (s • e)
          from Subtype.ext (sl2ToLorentz_upperHorocycle he s)]
      exact Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup _
        (lorentzUpperHorocycleSO_mem_backwardHorosphericalSubgroup (s • e))
    · rw [SetLike.mem_coe, Subgroup.mem_comap,
        show sl2ToLorentzSO he (Dynamics.sl2LowerHorocycle s) = lorentzLowerHorocycleSO (s • e)
          from Subtype.ext (sl2ToLorentz_lowerHorocycle he s)]
      exact Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup _
        (lorentzLowerHorocycleSO_mem_forwardHorosphericalSubgroup (s • e))
  rw [Dynamics.closure_range_sl2Horocycles_eq_top] at hle
  exact hle trivial

private lemma prod_even_reflections_mem_mautner :
    ∀ (l : List E), Even l.length → (∀ v ∈ l, ‖v‖ = 1) →
      ∀ (g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))),
        g.1 = lorentzOfLinearIsometryEquiv
          (linearIsometryEquivProdId (l.map fun v : E ↦ (ℝ ∙ v)ᗮ.reflection).prod) →
        g ∈ Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1)
  | [], _, _, g, hg => by
      have hg1 : g = 1 := Subtype.ext (hg.trans (OrthochronousLorentz.ext fun v ↦ by
        rw [List.map_nil, List.prod_nil, lorentzOfLinearIsometryEquiv_apply,
          linearIsometryEquivProdId_apply]
        exact Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext rfl rfl))))
      rw [hg1]; exact (Dynamics.mautnerSubgroup _).one_mem
  | [_], heven, _, _, _ => by simp at heven
  | u :: v :: rest, heven, hunit, g, hg => by
      have hu : ‖u‖ = 1 := hunit u (List.mem_cons_self ..)
      have hv : ‖v‖ = 1 := hunit v (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrest_unit : ∀ w ∈ rest, ‖w‖ = 1 := fun w hw ↦
        hunit w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      have hrest_even : Even rest.length := by simpa [Nat.even_add_one] using heven
      let wp : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) :=
        sl2ToLorentzSO hu sl2WeylElement * sl2ToLorentzSO hv sl2WeylElement
      have hpair : wp.1 = lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId
          ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection)) := by
        apply OrthochronousLorentz.ext; intro x
        change sl2ToLorentz hu sl2WeylElement (sl2ToLorentz hv sl2WeylElement x) = _
        rw [sl2ToLorentz_weyl_apply hv, sl2ToLorentz_weyl_apply hu,
          lorentzOfLinearIsometryEquiv_apply, linearIsometryEquivProdId_apply]; simp
      have hrest_eq : (wp⁻¹ * g).1 = lorentzOfLinearIsometryEquiv
          (linearIsometryEquivProdId (rest.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod) := by
        have hdecomp : g.1 = wp.1 * lorentzOfLinearIsometryEquiv
            (linearIsometryEquivProdId
              (rest.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod) := by
          rw [hg, hpair]; exact OrthochronousLorentz.ext fun _ ↦ rfl
        change wp.1⁻¹ * g.1 = _
        rw [hdecomp]; group
      rw [show g = wp * (wp⁻¹ * g) by group]
      exact (Dynamics.mautnerSubgroup _).mul_mem
        ((Dynamics.mautnerSubgroup _).mul_mem
          (sl2ToLorentzSO_mem_mautner hu sl2WeylElement)
          (sl2ToLorentzSO_mem_mautner hv sl2WeylElement))
        (prod_even_reflections_mem_mautner rest hrest_even hrest_unit (wp⁻¹ * g) hrest_eq)

omit [FiniteDimensional ℝ E] in
private lemma exists_unit_reflections_of_list (l : List E) :
    ∃ m : List E, (∀ w ∈ m, ‖w‖ = 1) ∧
      (m.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod =
        (l.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x xs ih =>
      obtain ⟨m, hm_unit, hm_prod⟩ := ih
      by_cases hx : x = 0
      · refine ⟨m, hm_unit, ?_⟩
        have href0 : (ℝ ∙ (0 : E))ᗮ.reflection = 1 :=
          LinearIsometryEquiv.ext fun y ↦ by simp [Submodule.reflection_mem_subspace_eq_self]
        rw [hx, List.map_cons, List.prod_cons, href0, one_mul, hm_prod]
      · refine ⟨(‖x‖⁻¹ • x) :: m, ?_, ?_⟩
        · rintro w hw
          rcases List.mem_cons.mp hw with rfl | hwm
          · exact unit_smul_norm hx
          · exact hm_unit w hwm
        · have hspan : (ℝ ∙ (‖x‖⁻¹ • x)) = (ℝ ∙ x) :=
            Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hx)).isUnit x
          simp only [List.map_cons, List.prod_cons, hspan, hm_prod]

/-- **Mautner generation theorem**: for `1 ≤ Module.finrank ℝ E` (i.e. `dim ℍⁿ ≥ 2`), the
Mautner subgroup of `lorentzBoostSO 1` equals all of `SO⁺(WithLp 2 (E × ℝ))`. -/
theorem mautnerSubgroup_lorentzBoostSO_eq_top (hdim : 1 ≤ Module.finrank ℝ E) :
    Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1) = ⊤ := by
  let H := Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1)
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀', he₀'⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e₀'‖⁻¹ • e₀'
  have he₀ : ‖e₀‖ = 1 := unit_smul_norm he₀'
  have hboost : ∀ t : ℝ, lorentzBoostSO (E := E) t ∈ H := fun t ↦ by
    rw [show lorentzBoostSO (E := E) t = sl2ToLorentzSO he₀ (Dynamics.sl2Geodesic (t / 2))
      from Subtype.ext (sl2ToLorentz_geodesic he₀ t).symm]
    exact sl2ToLorentzSO_mem_mautner he₀ _
  have hK : ∀ k : specialLorentzBaseStabilizer (WithLp 2 (E × ℝ)), k.1 ∈ H := fun k ↦ by
    let R := lorentzBaseStabilizerToLinearIsometryEquiv ⟨k.1.1, k.2⟩
    have hR_eq : lorentzOfLinearIsometryEquiv R = k.1.1 :=
      lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv ⟨k.1.1, k.2⟩
    let v : WithLp 2 (E × ℝ) := R (WithLp.toLp 2 (0, 1))
    have hv_norm : ‖v.fst‖ ^ 2 + v.snd ^ 2 = 1 := by
      have hn : ‖v‖ ^ 2 = 1 := by
        rw [LinearIsometryEquiv.norm_map, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        simp
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply] at hn
      simpa [real_inner_self_eq_norm_sq] using hn
    have hex_rot : ∃ r ∈ H, r.1 ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) ∧
        r.1 (0, WithLp.toLp 2 (0, 1)) = (0, v) := by
      by_cases hy : v.fst = 0
      · rcases sq_eq_one_iff.mp (by simpa [hy] using hv_norm : v.snd ^ 2 = 1) with hz1 | hzm1
        · exact ⟨1, H.one_mem, (lorentzBaseStabilizer _).one_mem,
            Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext hy.symm hz1.symm))⟩
        · refine ⟨sl2ToLorentzSO he₀ sl2WeylElement,
            sl2ToLorentzSO_mem_mautner he₀ sl2WeylElement, ?_, ?_⟩
          · rw [mem_lorentzBaseStabilizer_iff]
            change sl2ToLorentz he₀ sl2WeylElement (1, 0) = (1, 0)
            rw [sl2ToLorentz_weyl_apply he₀]; simp
          · change sl2ToLorentz he₀ sl2WeylElement (0, WithLp.toLp 2 (0, 1)) = (0, v)
            rw [sl2ToLorentz_weyl_apply he₀]
            exact Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext (by simp [hy]) (by simp [hzm1])))
      · let e : E := ‖v.fst‖⁻¹ • v.fst
        have he : ‖e‖ = 1 := unit_smul_norm hy
        let φ : ℝ := -(Real.arccos v.snd / 2)
        refine ⟨sl2ToLorentzSO he (sl2Rotation φ),
          sl2ToLorentzSO_mem_mautner he (sl2Rotation φ),
          sl2ToLorentz_rotation_mem_baseStabilizer he φ, ?_⟩
        change sl2ToLorentz he (sl2Rotation φ) (0, WithLp.toLp 2 (0, 1)) = (0, v)
        rw [sl2ToLorentz_rotation_apply_eLast he φ]
        have h2φ : 2 * φ = -Real.arccos v.snd := by simp [φ]; ring
        have hcos : Real.cos (2 * φ) = v.snd := by
          rw [h2φ, Real.cos_neg, Real.cos_arccos (by nlinarith [sq_nonneg ‖v.fst‖])
            (by nlinarith [sq_nonneg ‖v.fst‖])]
        have hsin : -Real.sin (2 * φ) = ‖v.fst‖ := by
          rw [h2φ, Real.sin_neg, neg_neg, Real.sin_arccos,
            show 1 - v.snd ^ 2 = ‖v.fst‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg v.fst)]
        refine Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext ?_ (by simp [hcos])))
        simp only [hsin, e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
        rfl
    obtain ⟨r, hrH, hrK, hre⟩ := hex_rot
    let k' : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)) := r⁻¹ * k.1
    have hk'_K : k'.1 ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) :=
      (lorentzBaseStabilizer _).mul_mem ((lorentzBaseStabilizer _).inv_mem hrK) k.2
    have hk'_e : k'.1 (0, WithLp.toLp 2 (0, 1)) = (0, WithLp.toLp 2 (0, 1)) := by
      change r.1⁻¹ (k.1.1 (0, WithLp.toLp 2 (0, 1))) = (0, WithLp.toLp 2 (0, 1))
      rw [← hR_eq, lorentzOfLinearIsometryEquiv_apply]
      change r.1⁻¹ (0, v) = (0, WithLp.toLp 2 (0, 1))
      rw [← hre, OrthochronousLorentz.inv_apply_apply]
    have hk'_inf : k'.1 • (sphereInfinity (E := E)) = sphereInfinity := Subtype.ext <| by
      rw [OrthochronousLorentz.coe_smul_sphere]
      have hd : ((1 : ℝ), (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) =
          ((1 : ℝ), (0 : WithLp 2 (E × ℝ))) + ((0 : ℝ), WithLp.toLp 2 (0, 1)) := by
        ext <;> simp
      rw [hd, map_add, mem_lorentzBaseStabilizer_iff.mp hk'_K, hk'_e]; simp
    obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hk'_inf
    have hp_eq : UpperHalfSpace.similarity c hc A b upperHalfSpaceBasePoint =
        upperHalfSpaceBasePoint :=
      PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph.injective <| by
      change cayleyToHyperboloid _ = cayleyToHyperboloid _
      rw [cayleyToHyperboloid_similarity]
      exact Subtype.ext (by
        simpa only [OrthochronousLorentz.coe_smul_hyperboloid, cayleyToHyperboloid_basePoint] using
          hsim ▸ mem_lorentzBaseStabilizer_iff.mp hk'_K)
    have hc1 : c = 1 := by simpa using congrArg UpperHalfSpace.height hp_eq
    have hb0 : b = 0 := by
      simpa [UpperHalfSpace.coe_similarity_apply] using
        congrArg (fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).fst) hp_eq
    subst hc1 hb0
    have hk'_A : k'.1 = lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) := by
      rw [hsim, lorentzSimilarity_one_zero]
    have hdetA : A.toLinearMap.det = 1 := by
      have h1 : (OrthochronousLorentz.detHom k'.1 : ℝ) = 1 :=
        mem_specialOrthochronousLorentzSubgroup.mp k'.2
      rw [hk'_A, detHom_lorentzOfLinearIsometryEquiv] at h1
      let eL := WithLp.linearEquiv 2 ℝ (E × ℝ)
      have hconj : (linearIsometryEquivProdId A).toLinearMap =
          (eL.symm : E × ℝ →ₗ[ℝ] WithLp 2 (E × ℝ)).comp
            ((LinearMap.prodMap A.toLinearMap LinearMap.id).comp
              (eL.symm.symm : WithLp 2 (E × ℝ) →ₗ[ℝ] E × ℝ)) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h1
      exact h1
    obtain ⟨l, _, hAl⟩ := A.reflections_generate_dim
    obtain ⟨l_unit, hunit, hprod_eq⟩ := exists_unit_reflections_of_list l
    have hdet_list : ∀ m : List E, (∀ w ∈ m, ‖w‖ = 1) →
        ((m.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod :
          E ≃ₗᵢ[ℝ] E).toLinearMap.det = (-1 : ℝ) ^ m.length := fun m ↦ by
      induction m with
      | nil =>
          intro _; change (LinearMap.id (R := ℝ) (M := E)).det = 1; exact LinearMap.det_id
      | cons x xs ih =>
          intro hm
          have hx0 : x ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [hm x (List.mem_cons_self ..)]; exact one_ne_zero)
          have hdetx : ((ℝ ∙ x)ᗮ.reflection).toLinearMap.det = -1 := by
            have h := Submodule.det_reflection (ℝ ∙ x)ᗮ
            rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hx0, pow_one] at h; exact h
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          change (((ℝ ∙ x)ᗮ.reflection).toLinearMap.comp
            ((xs.map fun w : E ↦ (ℝ ∙ w)ᗮ.reflection).prod).toLinearMap).det = _
          rw [LinearMap.det_comp, hdetx, ih fun w hw ↦ hm w (List.mem_cons_of_mem _ hw)]
    have heven : Even l_unit.length := by
      have hpow : (-1 : ℝ) ^ l_unit.length = 1 := by
        rw [← hdet_list l_unit hunit, hprod_eq, ← hAl, hdetA]
      rcases Nat.even_or_odd l_unit.length with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow] at hpow; norm_num at hpow
    have hk'_mem_H : k' ∈ H :=
      prod_even_reflections_mem_mautner l_unit heven hunit k'
        (by rw [hk'_A, hAl, ← hprod_eq])
    rw [show k.1 = r * k' by simp [k']]
    exact H.mul_mem hrH hk'_mem_H
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨b, t, k⟩, hg, _⟩ := existsUnique_iwasawa_decomp g
  rw [hg]
  exact H.mul_mem (H.mul_mem
    (Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup _
      (lorentzUpperHorocycleSO_mem_backwardHorosphericalSubgroup b))
    (hboost t)) (hK k)

end FiniteDimMautner

end MautnerGeneration

end TauCeti
end
