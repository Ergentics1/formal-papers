module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Lobachevsky
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw
public import PaperLib.Geometry.Incidence.NeutralGeometry.Protractor

/-!
# The Lorentzian Hyperboloid and Beltrami–Klein Neutral Plane Models

Axiomatic neutral (absolute) geometry of the planar Lorentzian upper hyperboloid and projective
Beltrami–Klein disk in `BirkhoffGeometry`: incidence, closed-form `arsinh` rulers, metric
collinearity, Lorentzian half-planes, Pasch's axiom, protractor ray and angle-addition laws,
Side-Angle-Side congruence, strict angular defect, and multiple disjoint parallels.

## Main declarations

- `BirkhoffGeometry.hyperboloidPlaneLines`, `BirkhoffGeometry.hyperboloidPlaneAngle`,
  `BirkhoffGeometry.hyperboloidJoinNormal`,
  `BirkhoffGeometry.isSpacelikeUnit_hyperboloidJoinNormal`,
  `BirkhoffGeometry.lineThrough_hyperboloidPlane_eq`, `BirkhoffGeometry.kleinToHyperboloidEquiv`,
  `BirkhoffGeometry.kleinPlaneLines`, `BirkhoffGeometry.kleinPlaneDist`,
  `BirkhoffGeometry.kleinPlaneAngle`: hyperboloid and Beltrami–Klein lines, geodesic join normals,
  Cayley–Klein distance, vertex-middle angles, and gnomonic equivalence.
- `BirkhoffGeometry.isMetricGeometry_hyperboloidPlane`,
  `BirkhoffGeometry.areCollinear_hyperboloidPlaneLines_iff`,
  `BirkhoffGeometry.isPaschGeometry_hyperboloidPlane`,
  `BirkhoffGeometry.isProtractorGeometry_hyperboloidPlane`,
  `BirkhoffGeometry.satisfiesSAS_hyperboloidPlane`: hyperboloid metric, Pasch, protractor, and SAS.
- `BirkhoffGeometry.isNeutralGeometry_hyperboloidPlane`,
  `BirkhoffGeometry.isNeutralGeometry_kleinPlane`,
  `BirkhoffGeometry.exists_two_disjointParallels_hyperboloidPlane`,
  `BirkhoffGeometry.exists_two_disjointParallels_kleinPlane`,
  `BirkhoffGeometry.hyperboloidPlaneAngle_sum_lt_pi`,
  `BirkhoffGeometry.angularDefect_hyperboloidPlane_pos`: neutral geometry, multiple disjoint
  parallels, and strict angular defect positivity.
-/

@[expose] public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open scoped InnerProductSpace
open TauCeti TauCeti.Hyperboloid
open PaperLib.Geometry.Hyperbolic

namespace BirkhoffGeometry

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

/-! ### Hyperboloid and Beltrami–Klein plane model definitions -/

section Definitions

/-- The line family on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` consisting of the totally
geodesic cuts `TauCeti.Hyperboloid.hyperboloidGeodesic n` orthogonal to unit spacelike normals. -/
def hyperboloidPlaneLines : Set (Set (TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)))) :=
  {l | ∃ n, IsSpacelikeUnit n ∧ l = hyperboloidGeodesic n}

/-- Definitional unfolding of `BirkhoffGeometry.hyperboloidPlaneLines`. -/
lemma hyperboloidPlaneLines_def : hyperboloidPlaneLines =
    {l | ∃ n, IsSpacelikeUnit n ∧ l = hyperboloidGeodesic n} := rfl

/-- Membership criterion for `BirkhoffGeometry.hyperboloidPlaneLines`. -/
@[simp, grind =] theorem mem_hyperboloidPlaneLines_iff {l : Set H₂} :
    l ∈ hyperboloidPlaneLines ↔ ∃ n, IsSpacelikeUnit n ∧ l = hyperboloidGeodesic n := Iff.rfl

/-- Intrinsic unoriented hyperbolic angle `∠bac ∈ [0, π]` at middle vertex `a` on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def hyperboloidPlaneAngle
    (b a c : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))) : ℝ := hyperboloidAngle a b c

/-- Definitional unfolding of `BirkhoffGeometry.hyperboloidPlaneAngle`. -/
lemma hyperboloidPlaneAngle_def :
    hyperboloidPlaneAngle = fun b a c ↦ hyperboloidAngle a b c := rfl

/-- Evaluation of `BirkhoffGeometry.hyperboloidPlaneAngle` as `hyperboloidAngle a b c`. -/
@[simp, grind =] theorem hyperboloidPlaneAngle_apply (b a c : H₂) :
    hyperboloidPlaneAngle b a c = hyperboloidAngle a b c := rfl

/-- The gnomonic radial equivalence between `PaperLib.Geometry.Hyperbolic.KleinBall
  (EuclideanSpace ℝ (Fin 2))` and
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def kleinToHyperboloidEquiv :
    PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) ≃
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  hyperboloidToKlein.symm.toEquiv.trans HyperboloidSpace.toHyperboloid

/-- Definitional unfolding of `BirkhoffGeometry.kleinToHyperboloidEquiv`. -/
lemma kleinToHyperboloidEquiv_def : kleinToHyperboloidEquiv =
    hyperboloidToKlein.symm.toEquiv.trans HyperboloidSpace.toHyperboloid := rfl

/-- Forward evaluation of `BirkhoffGeometry.kleinToHyperboloidEquiv`. -/
@[simp, grind =] theorem kleinToHyperboloidEquiv_apply (u : KleinBall E₂) :
    kleinToHyperboloidEquiv u = (hyperboloidToKlein.symm u).toHyperboloid := rfl

/-- Inverse evaluation of `BirkhoffGeometry.kleinToHyperboloidEquiv`. -/
@[simp, grind =] theorem kleinToHyperboloidEquiv_symm_apply (p : H₂) :
    kleinToHyperboloidEquiv.symm p = hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p) := rfl

/-- The line family on `PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2))`, pulled
  back from
`hyperboloidPlaneLines` along `kleinToHyperboloidEquiv`. -/
noncomputable def kleinPlaneLines : Set (Set (PaperLib.Geometry.Hyperbolic.KleinBall
  (EuclideanSpace ℝ (Fin 2)))) :=
  comapLines kleinToHyperboloidEquiv hyperboloidPlaneLines

/-- Definitional unfolding of `BirkhoffGeometry.kleinPlaneLines`. -/
lemma kleinPlaneLines_def :
    kleinPlaneLines = comapLines kleinToHyperboloidEquiv hyperboloidPlaneLines := rfl

/-- Membership criterion for `BirkhoffGeometry.kleinPlaneLines` via preimage under
`kleinToHyperboloidEquiv.symm`. -/
@[simp, grind =] theorem mem_kleinPlaneLines_iff {l : Set (KleinBall E₂)} :
    l ∈ kleinPlaneLines ↔ kleinToHyperboloidEquiv.symm ⁻¹' l ∈ hyperboloidPlaneLines :=
  mem_comapLines_iff

/-- Intrinsic Cayley–Klein distance on `PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ
  (Fin 2))`, pulled back
from `TauCeti.Hyperboloid.hyperboloidDist` along `kleinToHyperboloidEquiv`. -/
noncomputable def kleinPlaneDist :
    PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) →
      PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) → ℝ :=
  comapDist kleinToHyperboloidEquiv hyperboloidDist

/-- Definitional unfolding of `BirkhoffGeometry.kleinPlaneDist`. -/
lemma kleinPlaneDist_def :
    kleinPlaneDist = comapDist kleinToHyperboloidEquiv hyperboloidDist := rfl

/-- `kleinPlaneDist` coincides with the `MetricSpace` Cayley–Klein distance `dist`. -/
@[simp, grind =] theorem kleinPlaneDist_eq_dist (u v : KleinBall E₂) :
    kleinPlaneDist u v = dist u v := by
  rw [kleinPlaneDist_def, comapDist_apply, kleinToHyperboloidEquiv_apply,
    kleinToHyperboloidEquiv_apply, ← HyperboloidSpace.dist_eq]
  exact hyperboloidToKlein.symm.isometry.dist_eq u v

/-- Intrinsic hyperbolic vertex angle on `PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ
  (Fin 2))`, pulled
back from `hyperboloidPlaneAngle` along `kleinToHyperboloidEquiv`. -/
noncomputable def kleinPlaneAngle :
    PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) →
      PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) →
      PaperLib.Geometry.Hyperbolic.KleinBall (EuclideanSpace ℝ (Fin 2)) → ℝ :=
  comapAngle kleinToHyperboloidEquiv hyperboloidPlaneAngle

/-- Definitional unfolding of `BirkhoffGeometry.kleinPlaneAngle`. -/
lemma kleinPlaneAngle_def :
    kleinPlaneAngle = comapAngle kleinToHyperboloidEquiv hyperboloidPlaneAngle := rfl

/-- Evaluation of `BirkhoffGeometry.kleinPlaneAngle` by pulling back `hyperboloidPlaneAngle`. -/
@[simp, grind =] theorem kleinPlaneAngle_apply (b a c : KleinBall E₂) :
    kleinPlaneAngle b a c = hyperboloidPlaneAngle (kleinToHyperboloidEquiv b)
      (kleinToHyperboloidEquiv a) (kleinToHyperboloidEquiv c) := rfl

end Definitions

/-! ### Incidence, coordinate rulers, collinearity, and plane separation -/

section IncidenceMetricPasch

/-- Coordinate expansion of `lorentzForm` on $\mathbb{R} \times \mathbb{R}^2$:
$\langle x, y \rangle_L = x_1 y_1 + x_2 y_2 - x_0 y_0$. -/
lemma lorentzForm_plane (x y : ℝ × E₂) :
    lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Lorentzian vector triple product identity:
$(x \times_L y) \times_L z = \langle y, z \rangle_L\, x - \langle x, z \rangle_L\, y$. -/
lemma lorentzCross_double (x y z : ℝ × E₂) :
    lorentzCross (lorentzCross x y) z = lorentzForm y z • x - lorentzForm x z • y := by
  refine Prod.ext (by simp only [lorentzForm_plane, lorentzCross_fst, lorentzCross_snd_zero,
      lorentzCross_snd_one, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring) ?_
  ext i; fin_cases i <;>
    (simp only [lorentzForm_plane, lorentzCross_fst, lorentzCross_snd_zero, lorentzCross_snd_one,
      Prod.snd_sub, Prod.smul_snd, PiLp.sub_apply, PiLp.smul_apply, Fin.zero_eta, Fin.mk_one,
      smul_eq_mul]; ring)

private lemma lorentzForm_lorentzCross_sq_eq_amplitude (a b c : H₂) :
    lorentzForm (lorentzCross (a : ℝ × E₂) b) c ^ 2 = hyperboloidAmplitude a b c := by
  have hdet (x y z : ℝ × E₂) : lorentzForm (lorentzCross x y) z ^ 2 =
      -lorentzForm x x * lorentzForm y y * lorentzForm z z -
        2 * lorentzForm x y * lorentzForm x z * lorentzForm y z +
        lorentzForm x x * lorentzForm y z ^ 2 + lorentzForm y y * lorentzForm x z ^ 2 +
        lorentzForm z z * lorentzForm x y ^ 2 := by
    simp only [lorentzForm_plane, lorentzCross_fst, lorentzCross_snd_zero, lorentzCross_snd_one]
    ring
  rw [hdet, lorentzForm_self_eq_neg_one a, lorentzForm_self_eq_neg_one b,
    lorentzForm_self_eq_neg_one c, hyperboloidAmplitude_def, cosh_hyperboloidDist,
    cosh_hyperboloidDist, cosh_hyperboloidDist]; ring

/-- Orthonormal Lorentz-frame expansion of any vector $z \in \mathbb{R} \times \mathbb{R}^2$ in
the basis $(p, u, p \times_L u)$ with $\langle p, p \rangle_L = -1$, $\langle u, u \rangle_L = 1$,
and $\langle p, u \rangle_L = 0$. -/
lemma decompose_lorentz_frame {p u : ℝ × E₂} (hpp : lorentzForm p p = -1)
    (huu : lorentzForm u u = 1) (hpu : lorentzForm p u = 0) (z : ℝ × E₂) :
    z = (-lorentzForm z p) • p + lorentzForm z u • u +
      lorentzForm z (lorentzCross p u) • lorentzCross p u := by
  set w := lorentzCross p u
  have hup : lorentzForm u p = 0 := by rw [lorentzForm_comm, hpu]
  have hww : lorentzForm w w = 1 := by rw [lorentzForm_lorentzCross_self, hpu, hpp, huu]; ring
  have hpw : lorentzCross p w = -u := by
    rw [lorentzCross_anticomm p w, lorentzCross_double, hup, zero_smul, hpp, neg_one_smul,
      zero_sub, neg_neg]
  have huw : lorentzCross u w = -p := by
    rw [lorentzCross_anticomm u w, lorentzCross_double, huu, one_smul, hpu, zero_smul, sub_zero]
  have h1 : lorentzCross w z = lorentzForm z u • p + (-lorentzForm z p) • u := by
    rw [lorentzCross_double, lorentzForm_comm u z, lorentzForm_comm p z, sub_eq_add_neg, ← neg_smul]
  have h2 := lorentzCross_double w z w
  rw [hww, one_smul, h1, lorentzCross_add_left, lorentzCross_smul_left, lorentzCross_smul_left,
    hpw, huw, smul_neg, smul_neg] at h2
  nth_rw 1 [eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h2.symm).symm]; abel

private lemma sinh_dist_pos {a b : H₂} (hab : a ≠ b) : 0 < Real.sinh (hyperboloidDist a b) :=
  Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff a b).mpr hab)

/-- The normalized Lorentzian cross product $(\sinh d_{\mathcal{H}}(p, q))^{-1}(p \times_L q)$
associated to $p, q \in \mathcal{H}^2$. -/
noncomputable def hyperboloidJoinNormal (p q : H₂) : ℝ × E₂ :=
  (Real.sinh (hyperboloidDist p q))⁻¹ • lorentzCross (p : ℝ × E₂) q

/-- Evaluation of `BirkhoffGeometry.hyperboloidJoinNormal` as the normalized Lorentzian cross
product. -/
@[simp, grind =] theorem hyperboloidJoinNormal_apply (p q : H₂) :
    hyperboloidJoinNormal p q =
      (Real.sinh (hyperboloidDist p q))⁻¹ • lorentzCross (p : ℝ × E₂) q := rfl

/-- For distinct points $p \neq q$ in $\mathcal{H}^2$, `hyperboloidJoinNormal p q` is a unit
spacelike normal. -/
theorem isSpacelikeUnit_hyperboloidJoinNormal {p q : H₂} (hpq : p ≠ q) :
    IsSpacelikeUnit (hyperboloidJoinNormal p q) := by
  rw [isSpacelikeUnit_iff, hyperboloidJoinNormal_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [lorentzForm_lorentzCross_self, lorentzForm_self_eq_neg_one p, lorentzForm_self_eq_neg_one q]
  field_simp [(sinh_dist_pos hpq).ne']; linarith [sinh_sq_hyperboloidDist p q]

private lemma lorentzForm_left_joinNormal (a b : H₂) :
    lorentzForm (a : ℝ × E₂) (hyperboloidJoinNormal a b) = 0 := by
  rw [hyperboloidJoinNormal_apply, map_smul, smul_eq_mul, lorentzForm_left_lorentzCross, mul_zero]

private lemma mem_hyperboloidGeodesic_joinNormal_iff {p q : H₂} (hpq : p ≠ q) (r : H₂) :
    r ∈ hyperboloidGeodesic (hyperboloidJoinNormal p q) ↔
      lorentzForm (lorentzCross (p : ℝ × E₂) q) r = 0 := by
  rw [mem_hyperboloidGeodesic, hyperboloidJoinNormal_apply, lorentzForm_comm]
  simp only [map_smul, smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, (sinh_dist_pos hpq).ne',
    false_or]

private lemma eq_hyperboloidGeodesic_joinNormal {p q : H₂} (hpq : p ≠ q) {n : ℝ × E₂}
    (hn : IsSpacelikeUnit n) (hp : p ∈ hyperboloidGeodesic n) (hq : q ∈ hyperboloidGeodesic n) :
    hyperboloidGeodesic n = hyperboloidGeodesic (hyperboloidJoinNormal p q) := by
  set jn := hyperboloidJoinNormal p q
  have hcross : lorentzCross jn n = 0 := by
    rw [show jn = (Real.sinh (hyperboloidDist p q))⁻¹ • lorentzCross (p : ℝ × E₂) q from rfl,
      lorentzCross_smul_left, lorentzCross_double, mem_hyperboloidGeodesic.mp hp,
      mem_hyperboloidGeodesic.mp hq, zero_smul, zero_smul, sub_zero, smul_zero]
  have hsq : lorentzForm jn n ^ 2 = 1 := by
    have h0 := lorentzForm_lorentzCross_self jn n
    rw [hcross, map_zero, isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidJoinNormal hpq),
      isSpacelikeUnit_iff.mp hn] at h0; linarith
  have hprop : n = lorentzForm jn n • jn := by
    have hd := lorentzCross_double jn n jn
    rw [hcross, lorentzCross_zero_left,
      isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidJoinNormal hpq), one_smul,
      lorentzForm_comm n jn, eq_comm, sub_eq_zero] at hd; exact hd.symm
  have hc_ne : lorentzForm jn n ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq; norm_num at hsq
  ext r; rw [mem_hyperboloidGeodesic, mem_hyperboloidGeodesic]
  nth_rw 1 [hprop]; simp only [map_smul, smul_eq_mul, mul_eq_zero, hc_ne, false_or]

private lemma not_areCollinear_of_isNoncollinearTriple {a b c : H₂}
    (hnc : IsNoncollinearTriple a b c) : ¬ AreCollinear hyperboloidPlaneLines a b c := by
  rintro ⟨l, ⟨n, hn, rfl⟩, ha, hb, hc⟩
  have hab := ne_of_isNoncollinearTriple_pq hnc
  rw [eq_hyperboloidGeodesic_joinNormal hab hn ha hb,
    mem_hyperboloidGeodesic_joinNormal_iff hab] at hc
  have hamp := lorentzForm_lorentzCross_sq_eq_amplitude a b c
  rw [hc, zero_pow two_ne_zero] at hamp
  linarith [hyperboloidAmplitude_pos_of_isNoncollinearTriple hnc]

/-- The geodesic family `hyperboloidPlaneLines` forms an axiomatic incidence geometry on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem isIncidenceGeometry_hyperboloidPlaneLines :
    IsIncidenceGeometry hyperboloidPlaneLines := by
  rw [isIncidenceGeometry_iff]
  refine ⟨?_,
    fun p q hpq ↦ ⟨hyperboloidGeodesic (hyperboloidJoinNormal p q),
      ⟨⟨hyperboloidJoinNormal p q, isSpacelikeUnit_hyperboloidJoinNormal hpq, rfl⟩,
        (mem_hyperboloidGeodesic_joinNormal_iff hpq p).mpr (lorentzForm_lorentzCross_left p q),
        (mem_hyperboloidGeodesic_joinNormal_iff hpq q).mpr (lorentzForm_lorentzCross_right p q)⟩,
      fun l ⟨⟨n, hn, hln⟩, hp, hq⟩ ↦
        hln ▸ eq_hyperboloidGeodesic_joinNormal hpq hn (hln ▸ hp) (hln ▸ hq)⟩, ?_⟩
  · rintro l ⟨n, hn, rfl⟩
    set p := geodesicProj hn (parametrization 0)
    have hp : p ∈ hyperboloidGeodesic n := geodesicProj_mem_hyperboloidGeodesic hn _
    have hpn : lorentzForm (p : ℝ × E₂) n = 0 := mem_hyperboloidGeodesic.mp hp
    set v := lorentzCross (p : ℝ × E₂) n
    have hvv : lorentzForm v v = 1 := by
      rw [lorentzForm_lorentzCross_self, hpn, lorentzForm_self_eq_neg_one p,
        isSpacelikeUnit_iff.mp hn]; ring
    have hpv : lorentzForm (p : ℝ × E₂) v = 0 := lorentzForm_left_lorentzCross _ _
    have hv_tan : v ∈ tangent p := by
      rw [mem_tangent]; rw [lorentzForm_apply] at hpv; linarith
    refine ⟨p, hp, perpGeodesicPoint p ⟨v, hv_tan⟩ hvv 1, ?_, fun heq ↦ ?_⟩
    · rw [mem_hyperboloidGeodesic, coe_perpGeodesicPoint]
      have hvn : lorentzForm v n = 0 := lorentzForm_lorentzCross_right _ _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpn, hvn]; ring
    · have hd := hyperboloidDist_perpGeodesicPoint p ⟨v, hv_tan⟩ hvv 1
      rw [← heq, hyperboloidDist_self, abs_one] at hd; exact zero_ne_one hd
  · obtain ⟨a, b, c, hnc⟩ := exists_isNoncollinearTriple
    exact ⟨a, b, c, ne_of_isNoncollinearTriple_pq hnc, ne_of_isNoncollinearTriple_qr hnc,
      ne_of_isNoncollinearTriple_pr hnc, not_areCollinear_of_isNoncollinearTriple hnc⟩

/-- For distinct points $p \neq q$ in $\mathcal{H}^2$, the unique line in `hyperboloidPlaneLines`
containing $p$ and $q$ is the geodesic cut orthogonal to `hyperboloidJoinNormal p q`. -/
theorem lineThrough_hyperboloidPlane_eq {p q : H₂} (hpq : p ≠ q) :
    lineThrough hyperboloidPlaneLines p q = hyperboloidGeodesic (hyperboloidJoinNormal p q) :=
  (eq_lineThrough_of_mem isIncidenceGeometry_hyperboloidPlaneLines hpq
    ⟨hyperboloidJoinNormal p q, isSpacelikeUnit_hyperboloidJoinNormal hpq, rfl⟩
    ((mem_hyperboloidGeodesic_joinNormal_iff hpq p).mpr (lorentzForm_lorentzCross_left p q))
    ((mem_hyperboloidGeodesic_joinNormal_iff hpq q).mpr (lorentzForm_lorentzCross_right p q))).symm

/-- Intrinsic hyperboloid distance is a symmetric positive-definite distance function on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem isDistanceFunction_hyperboloidDist :
    IsDistanceFunction (TauCeti.Hyperboloid.hyperboloidDist (E := EuclideanSpace ℝ (Fin 2))) :=
  isDistanceFunction_iff.mpr
    ⟨hyperboloidDist_nonneg, hyperboloidDist_eq_zero_iff, hyperboloidDist_comm⟩

/-- `(hyperboloidPlaneLines, hyperboloidDist)` satisfies Birkhoff's Ruler Postulate. -/
theorem hasRulerPostulate_hyperboloidPlaneLines :
    HasRulerPostulate hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist := by
  rw [hasRulerPostulate_iff]; rintro l ⟨n, hn, rfl⟩
  set p := geodesicProj hn (parametrization 0)
  have hpn : lorentzForm (p : ℝ × E₂) n = 0 := mem_hyperboloidGeodesic.mp
    (geodesicProj_mem_hyperboloidGeodesic hn (parametrization 0))
  have hnn := isSpacelikeUnit_iff.mp hn; have hpp := lorentzForm_self_eq_neg_one p
  set v := lorentzCross (p : ℝ × E₂) n
  have hvv : lorentzForm v v = 1 := by rw [lorentzForm_lorentzCross_self, hpn, hpp, hnn]; ring
  have hpv : lorentzForm (p : ℝ × E₂) v = 0 := lorentzForm_left_lorentzCross _ _
  have hv_tan : v ∈ tangent p := by rw [mem_tangent]; rw [lorentzForm_apply] at hpv; linarith
  have hvp : lorentzForm v p = 0 := by rw [lorentzForm_comm, hpv]
  let f : hyperboloidGeodesic n → ℝ := fun x ↦ Real.arsinh (lorentzForm (x.1 : ℝ × E₂) v)
  have hdecomp (x : hyperboloidGeodesic n) : x.1 = perpGeodesicPoint p ⟨v, hv_tan⟩ hvv (f x) := by
    apply Subtype.ext; rw [coe_perpGeodesicPoint]
    have hd := decompose_lorentz_frame hpp hnn hpn (x.1 : ℝ × E₂)
    rw [mem_hyperboloidGeodesic.mp x.2, zero_smul, add_zero] at hd
    change (x.1 : ℝ × E₂) =
      (-lorentzForm (x.1 : ℝ × E₂) p) • (p : ℝ × E₂) + lorentzForm (x.1 : ℝ × E₂) v • v at hd
    have hcosh_x : -lorentzForm (x.1 : ℝ × E₂) p = Real.cosh (f x) := by
      have hx_self := lorentzForm_self_eq_neg_one x.1; conv_lhs at hx_self => rw [hd]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp, hvv, hpv, hvp]
        at hx_self
      exact (sq_eq_sq₀ (by linarith [one_le_neg_lorentzForm x.1 p]) (Real.cosh_pos (f x)).le).mp
        (by dsimp only [f]; rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity)]; linarith)
    rw [hd, hcosh_x]; dsimp only [f]; rw [Real.sinh_arsinh]
  refine ⟨f, isDistanceFunction_hyperboloidDist.isRulerFor_of_surjective (fun t ↦ ?_) fun x y ↦ ?_⟩
  · refine ⟨⟨perpGeodesicPoint p ⟨v, hv_tan⟩ hvv t, ?_⟩, ?_⟩
    · rw [mem_hyperboloidGeodesic, coe_perpGeodesicPoint]
      have hvn : lorentzForm v n = 0 := lorentzForm_lorentzCross_right _ _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpn, hvn]; ring
    · dsimp only [f]; rw [coe_perpGeodesicPoint]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpv, hvv, mul_zero,
        zero_add, mul_one, Real.arsinh_sinh]
  · rw [hdecomp x, hdecomp y]
    have hdist := HyperboloidSpace.dist_geodesicLine (HyperboloidSpace.ofHyperboloid p)
      ⟨v, hv_tan⟩ hvv (f x) (f y)
    rw [HyperboloidSpace.dist_eq] at hdist
    have heq (s : ℝ) : (HyperboloidSpace.geodesicLine (HyperboloidSpace.ofHyperboloid p)
        ⟨v, hv_tan⟩ hvv s).toHyperboloid = perpGeodesicPoint p ⟨v, hv_tan⟩ hvv s :=
      Subtype.ext (by rw [HyperboloidSpace.val_geodesicLine, coe_perpGeodesicPoint]; rfl)
    rw [heq (f x), heq (f y)] at hdist; exact hdist.symm

/-- `(hyperboloidPlaneLines, hyperboloidDist)` is a metric geometry in the sense of Birkhoff. -/
theorem isMetricGeometry_hyperboloidPlane :
    IsMetricGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist :=
  isMetricGeometry_iff.mpr ⟨isIncidenceGeometry_hyperboloidPlaneLines,
    isDistanceFunction_hyperboloidDist, hasRulerPostulate_hyperboloidPlaneLines⟩

/-- Incidence collinearity on `hyperboloidPlaneLines` is equivalent to the negation of strict
metric triangle noncollinearity `TauCeti.Hyperboloid.IsNoncollinearTriple`. -/
theorem areCollinear_hyperboloidPlaneLines_iff {a b c : H₂} :
    AreCollinear hyperboloidPlaneLines a b c ↔ ¬ IsNoncollinearTriple a b c := by
  refine ⟨fun h hnc ↦ not_areCollinear_of_isNoncollinearTriple hnc h, fun hcol ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact isIncidenceGeometry_hyperboloidPlaneLines.areCollinear_left_left a c
  · refine ⟨hyperboloidGeodesic (hyperboloidJoinNormal a b),
      ⟨hyperboloidJoinNormal a b, isSpacelikeUnit_hyperboloidJoinNormal hab, rfl⟩,
      (mem_hyperboloidGeodesic_joinNormal_iff hab a).mpr (lorentzForm_lorentzCross_left a b),
      (mem_hyperboloidGeodesic_joinNormal_iff hab b).mpr (lorentzForm_lorentzCross_right a b), ?_⟩
    rw [mem_hyperboloidGeodesic_joinNormal_iff hab]; by_contra hne
    have hpos : 0 < hyperboloidAmplitude a b c := by
      rw [← lorentzForm_lorentzCross_sq_eq_amplitude]; exact sq_pos_of_ne_zero hne
    have hac : a ≠ c := fun h ↦ by subst h; exact hne (lorentzForm_lorentzCross_left a b)
    have hsin_sq := sinh_sq_mul_sin_sq_hyperboloidAngle a b c
    have hsin_pos : 0 < Real.sin (hyperboloidAngle a b c) := by
      by_contra hle
      have h0 := le_antisymm (not_lt.mp hle) (sin_hyperboloidAngle_nonneg a b c)
      rw [h0, zero_pow two_ne_zero, mul_zero] at hsin_sq; linarith
    exact hcol ((isNoncollinearTriple_iff_angle_mem_Ioo a b c).mpr ⟨hab.symm, hac.symm,
      lt_of_le_of_ne (hyperboloidAngle_nonneg a b c) fun h0 ↦ by
        rw [← h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos,
      lt_of_le_of_ne (hyperboloidAngle_le_pi a b c) fun hpi ↦ by
        rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos⟩)

private lemma not_areCollinear_hyperboloidPlaneLines_iff {a b c : H₂} :
    ¬ AreCollinear hyperboloidPlaneLines a b c ↔ IsNoncollinearTriple a b c := by
  rw [areCollinear_hyperboloidPlaneLines_iff, not_not]

private lemma metricBetween_hyperboloidPlane_iff {a b c : H₂} :
    MetricBetween hyperboloidPlaneLines hyperboloidDist a b c ↔
      a ≠ b ∧ b ≠ c ∧ hyperboloidDist a b + hyperboloidDist b c = hyperboloidDist a c := by
  rw [metricBetween_iff]
  refine ⟨fun ⟨hab, hbc, _, _, hsum⟩ ↦ ⟨hab, hbc, hsum⟩, fun ⟨hab, hbc, hsum⟩ ↦ ?_⟩
  have hac : a ≠ c := fun h ↦ by
    subst h; rw [hyperboloidDist_self] at hsum
    linarith [isDistanceFunction_hyperboloidDist.pos_of_ne hab,
      isDistanceFunction_hyperboloidDist.pos_of_ne hbc]
  exact ⟨hab, hbc, hac, areCollinear_hyperboloidPlaneLines_iff.mpr
    (fun hnc ↦ by linarith [(isNoncollinearTriple_iff.mp hnc).2.1]), hsum⟩

private lemma exists_cone_comb_of_dist_add {a b p : H₂} (hab : a ≠ b) (hap : a ≠ p) (hpb : p ≠ b)
    (hsum : hyperboloidDist a p + hyperboloidDist p b = hyperboloidDist a b) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ (p : ℝ × E₂) = r • (a : ℝ × E₂) + s • (b : ℝ × E₂) := by
  have hsh_ab := sinh_dist_pos hab
  set r := Real.sinh (hyperboloidDist p b) / Real.sinh (hyperboloidDist a b)
  set s := Real.sinh (hyperboloidDist a p) / Real.sinh (hyperboloidDist a b)
  have hr : 0 < r := div_pos (sinh_dist_pos hpb) hsh_ab
  have hs : 0 < s := div_pos (sinh_dist_pos hap) hsh_ab
  refine ⟨r, s, hr, hs, ?_⟩
  set w : ℝ × E₂ := r • (a : ℝ × E₂) + s • (b : ℝ × E₂)
  have hww : lorentzForm w w = -1 := by
    have hab_f : lorentzForm (a : ℝ × E₂) b = -Real.cosh (hyperboloidDist a b) := by
      linarith [cosh_hyperboloidDist a b]
    have hba_f : lorentzForm (b : ℝ × E₂) a = -Real.cosh (hyperboloidDist a b) := by
      rw [lorentzForm_comm, hab_f]
    simp only [w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one, hab_f, hba_f]
    dsimp only [r, s]; field_simp [hsh_ab.ne']; rw [← hsum, Real.sinh_add, Real.cosh_add]
    linear_combination Real.sinh (hyperboloidDist p b) ^ 2 *
        Real.cosh_sq_sub_sinh_sq (hyperboloidDist a p) +
      Real.sinh (hyperboloidDist a p) ^ 2 * Real.cosh_sq_sub_sinh_sq (hyperboloidDist p b)
  have hmem : w ∈ hyperboloid E₂ := mem_hyperboloid.mpr ⟨by
    simp only [w, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_pos (mul_pos hr (time_pos a)) (mul_pos hs (time_pos b)),
    by linarith [lorentzForm_self w]⟩
  have hpw : lorentzForm (p : ℝ × E₂) (⟨w, hmem⟩ : H₂) = -1 := by
    change lorentzForm (p : ℝ × E₂) w = -1
    have hpa : lorentzForm (p : ℝ × E₂) a = -Real.cosh (hyperboloidDist a p) := by
      rw [lorentzForm_comm]; linarith [cosh_hyperboloidDist a p]
    have hpb_f : lorentzForm (p : ℝ × E₂) b = -Real.cosh (hyperboloidDist p b) := by
      linarith [cosh_hyperboloidDist p b]
    simp only [w, map_add, map_smul, smul_eq_mul, hpa, hpb_f]
    dsimp only [r, s]; field_simp [hsh_ab.ne']; rw [← hsum, Real.sinh_add]; ring
  exact congrArg Subtype.val ((lorentzForm_eq_neg_one_iff p ⟨w, hmem⟩).mp hpw)

private lemma cone_comb_dist_add {a b p : H₂} (hab : a ≠ b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hp : (p : ℝ × E₂) = r • (a : ℝ × E₂) + s • (b : ℝ × E₂)) :
    a ≠ p ∧ p ≠ b ∧ hyperboloidDist a p + hyperboloidDist p b = hyperboloidDist a b := by
  have haa := lorentzForm_self_eq_neg_one a; have hbb := lorentzForm_self_eq_neg_one b
  have hpp := lorentzForm_self_eq_neg_one p
  let C : ℝ := -lorentzForm (a : ℝ × E₂) b
  have hab_f : lorentzForm (a : ℝ × E₂) b = -C := by ring
  have hba : lorentzForm (b : ℝ × E₂) a = -C := by rw [lorentzForm_comm, hab_f]
  have hC1 : 1 < C := by
    rw [show C = Real.cosh (hyperboloidDist a b) from (cosh_hyperboloidDist a b).symm]
    exact Real.one_lt_cosh.mpr (isDistanceFunction_hyperboloidDist.pos_of_ne hab).ne'
  have hC_sq : 1 < C ^ 2 := by nlinarith
  have hnorm : r ^ 2 + 2 * r * s * C + s ^ 2 = 1 := by
    have h := hpp; rw [hp] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, haa, hbb, hab_f, hba] at h
    linarith
  have hap : -lorentzForm (a : ℝ × E₂) p = r + s * C := by
    rw [hp]; simp only [map_add, map_smul, smul_eq_mul, haa, hab_f]; ring
  have hpb : -lorentzForm (p : ℝ × E₂) b = r * C + s := by
    rw [hp]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hab_f, hbb]; ring
  have hap_gt : 1 < -lorentzForm (a : ℝ × E₂) p := by
    rw [hap]; exact (sq_lt_sq₀ zero_le_one (by positivity)).mp (by nlinarith [sq_pos_of_pos hs])
  have hpb_gt : 1 < -lorentzForm (p : ℝ × E₂) b := by
    rw [hpb]; exact (sq_lt_sq₀ zero_le_one (by positivity)).mp (by nlinarith [sq_pos_of_pos hr])
  refine ⟨fun h ↦ by subst h; rw [haa] at hap_gt; norm_num at hap_gt,
    fun h ↦ by subst h; rw [hpp] at hpb_gt; norm_num at hpb_gt, ?_⟩
  apply Real.cosh_injOn
    (add_nonneg (hyperboloidDist_nonneg a p) (hyperboloidDist_nonneg p b))
    (hyperboloidDist_nonneg a b)
  rw [Real.cosh_add, cosh_hyperboloidDist, cosh_hyperboloidDist, cosh_hyperboloidDist,
    hap, hpb, hab_f, neg_neg]
  have hsh_ap : Real.sinh (hyperboloidDist a p) = s * Real.sinh (hyperboloidDist a b) :=
    (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg a p))
      (mul_nonneg hs.le (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg a b)))).mp <| by
      rw [sinh_sq_hyperboloidDist, mul_pow, sinh_sq_hyperboloidDist,
        show lorentzForm (a : ℝ × E₂) p = -(r + s * C) by linarith, hab_f]
      linear_combination hnorm
  have hsh_pb : Real.sinh (hyperboloidDist p b) = r * Real.sinh (hyperboloidDist a b) :=
    (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg p b))
      (mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg a b)))).mp <| by
      rw [sinh_sq_hyperboloidDist, mul_pow, sinh_sq_hyperboloidDist,
        show lorentzForm (p : ℝ × E₂) b = -(r * C + s) by linarith, hab_f]
      linear_combination hnorm
  rw [hsh_ap, hsh_pb]
  linear_combination r * s * (by rw [sinh_sq_hyperboloidDist, hab_f]; ring :
    Real.sinh (hyperboloidDist a b) ^ 2 = C ^ 2 - 1) + C * hnorm

/-- For any ambient normal `n`, the two strict Lorentzian sign half-spaces
`{p | 0 < lorentzForm p n}` and `{p | lorentzForm p n < 0}` form a half-plane pair for
`TauCeti.Hyperboloid.hyperboloidGeodesic n`. -/
theorem isHalfPlanePairFor_hyperboloidGeodesic (n : ℝ × E₂) :
    IsHalfPlanePairFor hyperboloidPlaneLines hyperboloidDist (hyperboloidGeodesic n)
      {p | 0 < lorentzForm (p : ℝ × E₂) n} {p | lorentzForm (p : ℝ × E₂) n < 0} := by
  have hconv (s : ℝ) : IsMetricConvex hyperboloidPlaneLines hyperboloidDist
      {p | 0 < s * lorentzForm (p : ℝ × E₂) n} := by
    rw [isMetricConvex_iff]; rintro a ha b hb hab p hp
    rcases mem_metricSegment_iff.mp hp with rfl | rfl | hbtw
    · exact ha
    · exact hb
    · obtain ⟨hap, hpb, hsum⟩ := metricBetween_hyperboloidPlane_iff.mp hbtw
      obtain ⟨r, t, hr, ht, hcomb⟩ := exists_cone_comb_of_dist_add hab hap hpb hsum
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [hcomb, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]; nlinarith
  have hconv_neg : IsMetricConvex hyperboloidPlaneLines hyperboloidDist
      {p | lorentzForm (p : ℝ × E₂) n < 0} := by
    convert hconv (-1) using 1
    ext p; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isHalfPlanePairFor_iff]
  refine ⟨Set.ext fun p ↦ ?_, Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith,
    by simpa only [one_mul] using hconv 1, hconv_neg, fun a ha b hb ↦ ?_⟩
  · simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, mem_hyperboloidGeodesic]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · simp only [Set.mem_ofPred_eq] at ha hb
    have hab : a ≠ b := fun h ↦ by subst h; linarith
    set α := lorentzForm (a : ℝ × E₂) n; set β := -lorentzForm (b : ℝ × E₂) n
    have hα : 0 < α := ha; have hβ : 0 < β := neg_pos.mpr hb
    set w : ℝ × E₂ := β • (a : ℝ × E₂) + α • (b : ℝ × E₂)
    have hw_cone : w ∈ futureCone E₂ := by
      have ha_c := mem_futureCone.mp (hyperboloid_subset_futureCone a.2)
      have hb_c := mem_futureCone.mp (hyperboloid_subset_futureCone b.2)
      rw [mem_futureCone]
      simp only [w, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have htri := (norm_add_le (β • (a : ℝ × E₂).2) (α • (b : ℝ × E₂).2)).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hβ, abs_of_pos hα])
      nlinarith
    let p : H₂ := ⟨hyperboloidNormalize w, hyperboloidNormalize_mem hw_cone⟩
    set k := (Real.sqrt (minkowskiNormSq w))⁻¹
    have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr (minkowskiNormSq_pos hw_cone))
    have hp_comb : (p : ℝ × E₂) = (k * β) • (a : ℝ × E₂) + (k * α) • (b : ℝ × E₂) := by
      change hyperboloidNormalize w = _
      rw [hyperboloidNormalize_def, smul_add, smul_smul, smul_smul]
    obtain ⟨hap, hpb, hsum⟩ := cone_comb_dist_add hab (mul_pos hk hβ) (mul_pos hk hα) hp_comb
    refine ⟨p, mem_metricSegment_iff.mpr (Or.inr (Or.inr
      (metricBetween_hyperboloidPlane_iff.mpr ⟨hap, hpb, hsum⟩))), ?_⟩
    rw [mem_hyperboloidGeodesic, hp_comb]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; dsimp only [α, β]; ring

/-- `(hyperboloidPlaneLines, hyperboloidDist)` satisfies the Plane Separation Axiom. -/
theorem satisfiesPlaneSeparation_hyperboloidPlane :
    SatisfiesPlaneSeparation hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist :=
  satisfiesPlaneSeparation_iff.mpr fun _ ⟨n, _, hln⟩ ↦
    hln ▸ ⟨_, _, isHalfPlanePairFor_hyperboloidGeodesic n⟩

/-- `(hyperboloidPlaneLines, hyperboloidDist)` is a Pasch geometry. -/
theorem isPaschGeometry_hyperboloidPlane :
    IsPaschGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist :=
  isPaschGeometry_iff.mpr
    ⟨isMetricGeometry_hyperboloidPlane, satisfiesPlaneSeparation_hyperboloidPlane⟩

private lemma sameSide_hyperboloidGeodesic_iff (n : ℝ × E₂) {p q : H₂} :
    SameSide hyperboloidPlaneLines hyperboloidDist (hyperboloidGeodesic n) p q ↔
      0 < lorentzForm (p : ℝ × E₂) n * lorentzForm (q : ℝ × E₂) n := by
  rw [(isHalfPlanePairFor_hyperboloidGeodesic n).sameSide_iff isDistanceFunction_hyperboloidDist]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨hp, hq⟩ ↦ mul_pos hp hq) (fun ⟨hp, hq⟩ ↦ mul_pos_of_neg_of_neg hp hq),
    fun h ↦ (mul_pos_iff.mp h).imp id id⟩

end IncidenceMetricPasch

/-! ### Protractor postulates, SAS congruence, neutrality, and multiple parallels -/

section ProtractorSASAndParallels

private noncomputable def rayUnit (a b : H₂) : ℝ × E₂ :=
  (Real.sinh (hyperboloidDist a b))⁻¹ • (tangentProjection a b : ℝ × E₂)

private lemma lorentzCross_rayUnit {a b : H₂} :
    lorentzCross (a : ℝ × E₂) (rayUnit a b) = hyperboloidJoinNormal a b := by
  rw [rayUnit, lorentzCross_smul_right, coe_tangentProjection, lorentzCross_add_right,
    lorentzCross_smul_right, lorentzCross_self, smul_zero, add_zero, hyperboloidJoinNormal_apply]

private lemma lorentzForm_rayUnit_self {a b : H₂} (hab : a ≠ b) :
    lorentzForm (rayUnit a b) (rayUnit a b) = 1 := by
  rw [rayUnit, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    lorentzForm_tangentProjection_self_eq_sinh_sq]; field_simp [(sinh_dist_pos hab).ne']

private lemma rayUnit_mem_tangent {a b : H₂} : rayUnit a b ∈ tangent a :=
  Submodule.smul_mem _ _ (tangentProjection a b).2

private lemma lorentzForm_self_rayUnit (a b : H₂) : lorentzForm (a : ℝ × E₂) (rayUnit a b) = 0 :=
  lorentzForm_eq_zero_of_mem_tangent a rayUnit_mem_tangent

private lemma lorentzForm_rayUnit_joinNormal (a b : H₂) :
    lorentzForm (rayUnit a b) (hyperboloidJoinNormal a b) = 0 := by
  rw [← lorentzCross_rayUnit, lorentzForm_right_lorentzCross]

private lemma lorentzForm_joinNormal_rayUnit (a b : H₂) :
    lorentzForm (hyperboloidJoinNormal a b) (rayUnit a b) = 0 := by
  rw [lorentzForm_comm, lorentzForm_rayUnit_joinNormal]

private lemma tangentProjection_eq_sinh_smul_rayUnit {a b : H₂} (hab : a ≠ b) :
    (tangentProjection a b : ℝ × E₂) = Real.sinh (hyperboloidDist a b) • rayUnit a b := by
  rw [rayUnit, smul_smul, mul_inv_cancel₀ (sinh_dist_pos hab).ne', one_smul]

private lemma tangentProjection_eq_ray_frame {a b c : H₂} (hab : a ≠ b) :
    (tangentProjection a c : ℝ × E₂) =
      (Real.sinh (hyperboloidDist a c) * Real.cos (hyperboloidPlaneAngle b a c)) • rayUnit a b +
      lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) • hyperboloidJoinNormal a b := by
  have hd := decompose_lorentz_frame (lorentzForm_self_eq_neg_one a) (lorentzForm_rayUnit_self hab)
    (lorentzForm_self_rayUnit a b) (tangentProjection a c : ℝ × E₂)
  have htp_a : lorentzForm (tangentProjection a c : ℝ × E₂) a = 0 := by
    rw [lorentzForm_comm]; exact lorentzForm_eq_zero_of_mem_tangent a (tangentProjection a c).2
  have htp_u : lorentzForm (tangentProjection a c : ℝ × E₂) (rayUnit a b) =
      Real.sinh (hyperboloidDist a c) * Real.cos (hyperboloidPlaneAngle b a c) := by
    rcases eq_or_ne a c with rfl | hac
    · simp [tangentProjection_self]
    · rw [hyperboloidPlaneAngle_apply, cos_hyperboloidAngle, hyperboloidCosAngle_def,
        lorentzForm_comm, rayUnit, map_smul, smul_apply, smul_eq_mul]
      field_simp [(sinh_dist_pos hab).ne', (sinh_dist_pos hac).ne']
  have htp_n : lorentzForm (tangentProjection a c : ℝ × E₂)
      (lorentzCross (a : ℝ × E₂) (rayUnit a b)) =
        lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) := by
    rw [lorentzCross_rayUnit, coe_tangentProjection]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_left_joinNormal, mul_zero, add_zero]
  rw [hd, htp_a, neg_zero, zero_smul, zero_add, htp_u, htp_n, lorentzCross_rayUnit]

private lemma abs_lorentzForm_joinNormal {a b c : H₂} (hab : a ≠ b) (hac : a ≠ c) :
    |lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b)| =
      Real.sinh (hyperboloidDist a c) * Real.sin (hyperboloidPlaneAngle b a c) := by
  have hsin_nn : 0 ≤ Real.sin (hyperboloidPlaneAngle b a c) := by
    rw [hyperboloidPlaneAngle_apply]; exact sin_hyperboloidAngle_nonneg a b c
  have hnorm := lorentzForm_tangentProjection_self_eq_sinh_sq a c
  rw [tangentProjection_eq_ray_frame hab] at hnorm
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, lorentzForm_rayUnit_self hab,
    isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidJoinNormal hab),
    lorentzForm_rayUnit_joinNormal, lorentzForm_joinNormal_rayUnit] at hnorm
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (sinh_dist_pos hac).le hsin_nn)).mp
  rw [sq_abs, mul_pow, Real.sin_sq]; linarith

private lemma mem_open_metricRay_iff_angle_zero {a b x : H₂} (hab : a ≠ b) :
    x ∈ metricRay hyperboloidPlaneLines hyperboloidDist a b \ {a} ↔
      a ≠ x ∧ hyperboloidAngle a b x = 0 := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_metricRay_iff]
  refine ⟨?_, fun ⟨hax, h0⟩ ↦ ⟨?_, hax.symm⟩⟩
  · rintro ⟨rfl | rfl | hbtw | hbtw, hxa⟩
    · exact absurd rfl hxa
    · exact ⟨hab, (hyperboloidAngle_eq_zero_iff hab.symm hab.symm).mpr
        (by rw [hyperboloidDist_self, sub_self, abs_zero])⟩
    · obtain ⟨hax, _, hsum⟩ := metricBetween_hyperboloidPlane_iff.mp hbtw
      refine ⟨hax, (hyperboloidAngle_eq_zero_iff hab.symm hax.symm).mpr ?_⟩
      rw [hyperboloidDist_comm b x, ← hsum, add_sub_cancel_left,
        abs_of_nonneg (hyperboloidDist_nonneg x b)]
    · obtain ⟨_, hbx, hsum⟩ := metricBetween_hyperboloidPlane_iff.mp hbtw
      have hax : a ≠ x := fun h ↦ by
        subst h; rw [hyperboloidDist_self] at hsum
        linarith [isDistanceFunction_hyperboloidDist.pos_of_ne hab,
          isDistanceFunction_hyperboloidDist.pos_of_ne hbx]
      refine ⟨hax, (hyperboloidAngle_eq_zero_iff hab.symm hax.symm).mpr ?_⟩
      rw [← hsum, sub_add_cancel_left, abs_neg, abs_of_nonneg (hyperboloidDist_nonneg b x)]
  · have habs := (hyperboloidAngle_eq_zero_iff hab.symm hax.symm).mp h0
    rcases eq_or_ne x b with rfl | hxb
    · exact Or.inr (Or.inl rfl)
    · rcases le_total (hyperboloidDist a x) (hyperboloidDist a b) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
        refine Or.inr (Or.inr (Or.inl (metricBetween_hyperboloidPlane_iff.mpr ⟨hax, hxb, ?_⟩)))
        rw [hyperboloidDist_comm x b]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs
        exact Or.inr (Or.inr (Or.inr
          (metricBetween_hyperboloidPlane_iff.mpr ⟨hab, hxb.symm, by linarith⟩)))

private lemma rayUnit_eq_of_mem_open_metricRay {a b b' : H₂} (hab : a ≠ b)
    (hb' : b' ∈ metricRay hyperboloidPlaneLines hyperboloidDist a b \ {a}) :
    rayUnit a b' = rayUnit a b := by
  obtain ⟨hab', h0⟩ := (mem_open_metricRay_iff_angle_zero hab).mp hb'
  have htp := tangentProjection_eq_ray_frame (c := b') hab
  have hn0 : lorentzForm (b' : ℝ × E₂) (hyperboloidJoinNormal a b) = 0 := by
    have hs := abs_lorentzForm_joinNormal hab hab'
    rw [hyperboloidPlaneAngle_apply, h0, Real.sin_zero, mul_zero] at hs; exact abs_eq_zero.mp hs
  rw [hyperboloidPlaneAngle_apply, h0, Real.cos_zero, mul_one, hn0, zero_smul, add_zero] at htp
  rw [rayUnit, htp, smul_smul, inv_mul_cancel₀ (sinh_dist_pos hab').ne', one_smul]

private lemma hyperboloidAngle_eq_zero_of_rayUnit_eq {a x y : H₂} (hax : a ≠ x) (hay : a ≠ y)
    (hu : rayUnit a x = rayUnit a y) : hyperboloidAngle a x y = 0 := by
  have htpx := tangentProjection_eq_sinh_smul_rayUnit hax
  have htpy := tangentProjection_eq_sinh_smul_rayUnit hay; rw [← hu] at htpy
  rw [hyperboloidAngle_def, Real.arccos_eq_zero, hyperboloidCosAngle_def, htpx, htpy, map_smul,
    map_smul, smul_apply, smul_eq_mul, smul_eq_mul, lorentzForm_rayUnit_self hax, mul_one]
  exact le_of_eq (by field_simp [(sinh_dist_pos hax).ne', (sinh_dist_pos hay).ne'])

private lemma exists_ray_of_sign {a b : H₂} (hab : a ≠ b) (s : ℝ) (hs : s ^ 2 = 1) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) :
    ∃ c : H₂, 0 < s * lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) ∧
      hyperboloidPlaneAngle b a c = r := by
  have hnn := isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidJoinNormal hab)
  set v : ℝ × E₂ := Real.cos r • rayUnit a b + (s * Real.sin r) • hyperboloidJoinNormal a b
  have hv_tan : v ∈ tangent a := Submodule.add_mem _ (Submodule.smul_mem _ _ rayUnit_mem_tangent)
    (Submodule.smul_mem _ _ (by
      rw [mem_tangent]; have h := lorentzForm_left_joinNormal a b; rw [lorentzForm_apply] at h
      linarith))
  have hvv : lorentzForm v v = 1 := by
    simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_rayUnit_self hab, hnn, lorentzForm_rayUnit_joinNormal,
      lorentzForm_joinNormal_rayUnit]
    linear_combination Real.cos_sq_add_sin_sq r + Real.sin r ^ 2 * hs
  let c := perpGeodesicPoint a ⟨v, hv_tan⟩ hvv 1
  have hsh1 : 0 < Real.sinh (1 : ℝ) := Real.sinh_pos_iff.mpr one_pos
  have hc_dist : hyperboloidDist a c = 1 := by
    change hyperboloidDist a (perpGeodesicPoint a ⟨v, hv_tan⟩ hvv 1) = 1
    rw [hyperboloidDist_perpGeodesicPoint, abs_one]
  have hc_tp : (tangentProjection a c : ℝ × E₂) = Real.sinh 1 • v :=
    congrArg Subtype.val (tangentProjection_perpGeodesicPoint a ⟨v, hv_tan⟩ hvv 1)
  have hcn : lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) =
      Real.sinh 1 * (s * Real.sin r) := by
    rw [coe_perpGeodesicPoint]
    simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_left_joinNormal, lorentzForm_rayUnit_joinNormal, hnn]; ring
  refine ⟨c, ?_, Real.injOn_cos (hyperboloidPlaneAngle_apply b a c ▸ hyperboloidAngle_mem_Icc a b c)
      ⟨hr.1.le, hr.2.le⟩ ?_⟩
  · rw [hcn, show s * (Real.sinh 1 * (s * Real.sin r)) = Real.sinh 1 * Real.sin r by
      linear_combination Real.sinh 1 * Real.sin r * hs]
    exact mul_pos hsh1 (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2)
  · rw [hyperboloidPlaneAngle_apply, cos_hyperboloidAngle, hyperboloidCosAngle_def, hc_tp,
      hc_dist, tangentProjection_eq_sinh_smul_rayUnit hab]
    simp only [v, map_add, map_smul, smul_apply, smul_eq_mul, lorentzForm_rayUnit_self hab,
      lorentzForm_rayUnit_joinNormal]
    field_simp [(sinh_dist_pos hab).ne', hsh1.ne']; ring

private lemma metricRay_eq_of_angle_eq_of_sign {a b c₁ c₂ : H₂} (hab : a ≠ b) (s : ℝ)
    (hs : s ^ 2 = 1) (hc₁ : 0 < s * lorentzForm (c₁ : ℝ × E₂) (hyperboloidJoinNormal a b))
    (hc₂ : 0 < s * lorentzForm (c₂ : ℝ × E₂) (hyperboloidJoinNormal a b))
    (hang : hyperboloidPlaneAngle b a c₁ = hyperboloidPlaneAngle b a c₂) :
    metricRay hyperboloidPlaneLines hyperboloidDist a c₁ =
      metricRay hyperboloidPlaneLines hyperboloidDist a c₂ := by
  have hac₁ : a ≠ c₁ := fun h ↦ by
    subst h; rw [lorentzForm_left_joinNormal, mul_zero] at hc₁; exact lt_irrefl 0 hc₁
  have hac₂ : a ≠ c₂ := fun h ↦ by
    subst h; rw [lorentzForm_left_joinNormal, mul_zero] at hc₂; exact lt_irrefl 0 hc₂
  have hsign_eq (c : H₂) (hac : a ≠ c)
      (hc : 0 < s * lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b)) :
      lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) =
        s * (Real.sinh (hyperboloidDist a c) * Real.sin (hyperboloidPlaneAngle b a c)) := by
    rw [← abs_lorentzForm_joinNormal hab hac]
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [one_mul] at hc ⊢; exact (abs_of_pos hc).symm
    · rw [abs_of_neg (by linarith)]; ring
  have hu_eq : rayUnit a c₁ = rayUnit a c₂ := by
    rw [rayUnit, rayUnit, tangentProjection_eq_ray_frame hab, tangentProjection_eq_ray_frame hab,
      hsign_eq c₁ hac₁ hc₁, hsign_eq c₂ hac₂ hc₂, hang, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 2 <;> field_simp [(sinh_dist_pos hac₁).ne', (sinh_dist_pos hac₂).ne']
  ext x; by_cases hxa : x = a
  · subst hxa; simp [mem_metricRay_iff]
  · rw [show (x ∈ metricRay hyperboloidPlaneLines hyperboloidDist a c₁) ↔
        x ∈ metricRay hyperboloidPlaneLines hyperboloidDist a c₁ \ {a} by simp [hxa],
      show (x ∈ metricRay hyperboloidPlaneLines hyperboloidDist a c₂) ↔
        x ∈ metricRay hyperboloidPlaneLines hyperboloidDist a c₂ \ {a} by simp [hxa],
      mem_open_metricRay_iff_angle_zero hac₁, mem_open_metricRay_iff_angle_zero hac₂]
    exact ⟨fun ⟨hax, h0⟩ ↦ ⟨hax, hyperboloidAngle_eq_zero_of_rayUnit_eq hac₂ hax
        (hu_eq.symm.trans (rayUnit_eq_of_mem_open_metricRay hac₁
          ((mem_open_metricRay_iff_angle_zero hac₁).mpr ⟨hax, h0⟩)).symm)⟩,
      fun ⟨hax, h0⟩ ↦ ⟨hax, hyperboloidAngle_eq_zero_of_rayUnit_eq hac₁ hax
        (hu_eq.trans (rayUnit_eq_of_mem_open_metricRay hac₂
          ((mem_open_metricRay_iff_angle_zero hac₂).mpr ⟨hax, h0⟩)).symm)⟩⟩

/-- `(hyperboloidPlaneLines, hyperboloidDist, hyperboloidPlaneAngle)` satisfies Birkhoff's
protractor ray postulates. -/
theorem hasProtractorRayLaws_hyperboloidPlane :
    HasProtractorRayLaws hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle := by
  rw [hasProtractorRayLaws_iff]
  refine ⟨fun a b c ↦ by
      rw [hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply, hyperboloidAngle_comm],
    fun a b b' c c' hab hac hb' hc' ↦ ?_, fun a b c hnc ↦ ?_, fun a b hab h h' hh ↦ ?_⟩
  · obtain ⟨hab', _⟩ := (mem_open_metricRay_iff_angle_zero hab).mp hb'
    obtain ⟨hac', _⟩ := (mem_open_metricRay_iff_angle_zero hac).mp hc'
    have hcos_eq (x y : H₂) (hx : a ≠ x) (hy : a ≠ y) :
        hyperboloidCosAngle a x y = lorentzForm (rayUnit a x) (rayUnit a y) := by
      rw [rayUnit, rayUnit, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        hyperboloidCosAngle_def]; field_simp [(sinh_dist_pos hx).ne', (sinh_dist_pos hy).ne']
    rw [hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply, hyperboloidAngle_def,
      hyperboloidAngle_def, hcos_eq b c hab hac, hcos_eq b' c' hab' hac',
      rayUnit_eq_of_mem_open_metricRay hab hb', rayUnit_eq_of_mem_open_metricRay hac hc']
  · obtain ⟨_, _, hpos, hlt⟩ := (isNoncollinearTriple_iff_angle_mem_Ioo a b c).mp
      (not_areCollinear_hyperboloidPlaneLines_iff.mp hnc)
    exact ⟨hpos, hlt⟩
  · rw [lineThrough_hyperboloidPlane_eq hab] at hh; let jn := hyperboloidJoinNormal a b
    have h0 := isHalfPlanePairFor_hyperboloidGeodesic jn
    have hmem : ({p : H₂ | 0 < lorentzForm (p : ℝ × E₂) jn} : Set H₂) ∈
        ({h, h'} : Set (Set H₂)) := by
      rw [← h0.pair_eq isMetricGeometry_hyperboloidPlane
        ⟨jn, isSpacelikeUnit_hyperboloidJoinNormal hab, rfl⟩ hh]; exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
    · refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦
        metricRay_eq_of_angle_eq_of_sign hab 1 (by norm_num)
          (by simpa [jn] using hc₁) (by simpa [jn] using hc₂) hang⟩
      obtain ⟨c, hc, hr'⟩ := exists_ray_of_sign hab 1 (by norm_num) hr
      exact ⟨c, by simpa [jn] using hc, hr'⟩
    · rw [Set.mem_singleton_iff] at hmem'
      have hhneg : h = {p : H₂ | lorentzForm (p : ℝ × E₂) jn < 0} := by
        ext p
        have hp1 := Set.ext_iff.mp (hh.1.trans h0.1.symm) p; rw [← hmem'] at hp1
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hp1 ⊢
        exact ⟨fun hph ↦ (hp1.mp (Or.inl hph)).resolve_left fun hpos ↦
            Set.disjoint_left.mp hh.2.1 hph (hmem'.symm ▸ hpos),
          fun hneg ↦ (hp1.mpr (Or.inr hneg)).resolve_right fun hpos ↦
            lt_asymm hneg (by simpa [← hmem'] using hpos)⟩
      subst hhneg; refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦ ?_⟩
      · obtain ⟨c, hc, hr'⟩ := exists_ray_of_sign hab (-1) (by norm_num) hr
        exact ⟨c, by simp only [Set.mem_ofPred_eq]; linarith, hr'⟩
      · simp only [Set.mem_ofPred_eq] at hc₁ hc₂
        exact metricRay_eq_of_angle_eq_of_sign hab (-1) (by norm_num)
          (by linarith) (by linarith) hang

private lemma cos_hyperboloidPlaneAngle_in_ray_frame {a o x y : H₂}
    (hao : a ≠ o) (hax : a ≠ x) (hay : a ≠ y) :
    Real.cos (hyperboloidPlaneAngle x a y) =
      Real.cos (hyperboloidPlaneAngle o a x) * Real.cos (hyperboloidPlaneAngle o a y) +
        lorentzForm (x : ℝ × E₂) (hyperboloidJoinNormal a o) *
          lorentzForm (y : ℝ × E₂) (hyperboloidJoinNormal a o) /
            (Real.sinh (hyperboloidDist a x) * Real.sinh (hyperboloidDist a y)) := by
  rw [hyperboloidPlaneAngle_apply x a y, cos_hyperboloidAngle, hyperboloidCosAngle_def,
    tangentProjection_eq_ray_frame hao, tangentProjection_eq_ray_frame (c := y) hao]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, lorentzForm_rayUnit_self hao,
    isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidJoinNormal hao),
    lorentzForm_rayUnit_joinNormal, lorentzForm_joinNormal_rayUnit, mul_one, mul_zero, add_zero,
    zero_add]
  field_simp [(sinh_dist_pos hax).ne', (sinh_dist_pos hay).ne']

/-- `(hyperboloidPlaneLines, hyperboloidDist, hyperboloidPlaneAngle)` satisfies Birkhoff's
interior and supplementary angle-addition postulates. -/
theorem hasProtractorAdditionLaws_hyperboloidPlane :
    HasProtractorAdditionLaws hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle := by
  rw [hasProtractorAdditionLaws_iff]
  refine ⟨fun a b c p hnc hp ↦ ?_, fun a b c p hb hp_not ↦ ?_⟩
  · have htri := not_areCollinear_hyperboloidPlaneLines_iff.mp hnc
    have hab := ne_of_isNoncollinearTriple_pq htri; have hac := ne_of_isNoncollinearTriple_pr htri
    rw [mem_angleInterior_iff, lineThrough_hyperboloidPlane_eq hab,
      lineThrough_hyperboloidPlane_eq hac, sameSide_hyperboloidGeodesic_iff,
      sameSide_hyperboloidGeodesic_iff] at hp
    have hap : a ≠ p := fun h ↦ by
      subst h; rw [lorentzForm_left_joinNormal, zero_mul] at hp; exact lt_irrefl 0 hp.1
    let jn := hyperboloidJoinNormal a
    have hnc_of_pos {x : H₂} (hax : a ≠ x) (hpos : lorentzForm (p : ℝ × E₂) (jn x) ≠ 0) :
        IsNoncollinearTriple a x p := by
      by_contra hnot
      have hm := (areCollinear_iff_mem_lineThrough isIncidenceGeometry_hyperboloidPlaneLines
        hax p).mp (areCollinear_hyperboloidPlaneLines_iff.mpr hnot)
      rw [lineThrough_hyperboloidPlane_eq hax, mem_hyperboloidGeodesic] at hm; exact hpos hm
    have htri_abp := hnc_of_pos hab (left_ne_zero_of_mul hp.1.ne')
    have htri_apc := (isNoncollinearTriple_iff_angle_mem_Ioo a p c).mpr <| by
      have h := (isNoncollinearTriple_iff_angle_mem_Ioo a c p).mp
        (hnc_of_pos hac (left_ne_zero_of_mul hp.2.ne'))
      rw [hyperboloidAngle_comm] at h; exact ⟨h.2.1, h.1, h.2.2⟩
    have hsh_ab := sinh_dist_pos hab; have hsh_ac := sinh_dist_pos hac
    have hsh_ap := sinh_dist_pos hap
    have hswap_jn (x y : H₂) (hx : Real.sinh (hyperboloidDist a x) ≠ 0)
        (hy : Real.sinh (hyperboloidDist a y) ≠ 0) : lorentzForm (x : ℝ × E₂) (jn y) =
          -(Real.sinh (hyperboloidDist a x) / Real.sinh (hyperboloidDist a y)) *
            lorentzForm (y : ℝ × E₂) (jn x) := by
      have hdet_cyc (u v w : ℝ × E₂) :
          lorentzForm w (lorentzCross u v) = -lorentzForm v (lorentzCross u w) := by
        simp only [lorentzForm_plane, lorentzCross_fst, lorentzCross_snd_zero,
          lorentzCross_snd_one]; ring
      dsimp only [jn]
      rw [hyperboloidJoinNormal_apply, hyperboloidJoinNormal_apply, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hdet_cyc]; field_simp [hx, hy]
    have hopp_sign : lorentzForm (b : ℝ × E₂) (jn p) * lorentzForm (c : ℝ × E₂) (jn p) < 0 := by
      rw [hswap_jn b p hsh_ab.ne' hsh_ap.ne', hswap_jn c p hsh_ac.ne' hsh_ap.ne']
      rw [hswap_jn b c hsh_ab.ne' hsh_ac.ne'] at hp
      have hratio_bc := div_pos hsh_ab hsh_ac
      have hp_ac_c_ab : lorentzForm (p : ℝ × E₂) (jn c) * lorentzForm (c : ℝ × E₂) (jn b) < 0 := by
        nlinarith [hp.2]
      have hp_prod_neg : lorentzForm (p : ℝ × E₂) (jn b) * lorentzForm (p : ℝ × E₂) (jn c) < 0 := by
        refine neg_of_mul_neg_right ?_ (sq_nonneg (lorentzForm (c : ℝ × E₂) (jn b)))
        convert mul_neg_of_pos_of_neg hp.1 hp_ac_c_ab using 1; ring
      have hpos_rat := mul_pos (div_pos hsh_ab hsh_ap) (div_pos hsh_ac hsh_ap); nlinarith
    have hcos_sum : Real.cos (hyperboloidPlaneAngle b a c) =
        Real.cos (hyperboloidPlaneAngle b a p + hyperboloidPlaneAngle p a c) := by
      have habs := abs_of_neg hopp_sign
      rw [abs_mul, abs_lorentzForm_joinNormal hap hab, abs_lorentzForm_joinNormal hap hac] at habs
      have hsym : hyperboloidPlaneAngle p a b = hyperboloidPlaneAngle b a p := by
        rw [hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply, hyperboloidAngle_comm]
      rw [cos_hyperboloidPlaneAngle_in_ray_frame hap hab hac, Real.cos_add, hsym,
        show lorentzForm (b : ℝ × E₂) (jn p) * lorentzForm (c : ℝ × E₂) (jn p) =
          -(Real.sinh (hyperboloidDist a b) * Real.sin (hyperboloidPlaneAngle b a p) *
            (Real.sinh (hyperboloidDist a c) * Real.sin (hyperboloidPlaneAngle p a c))) by
          rw [hsym] at habs; linarith]
      field_simp [hsh_ab.ne', hsh_ac.ne']; ring
    have hcos_sub : Real.cos (hyperboloidPlaneAngle p a c) =
        Real.cos (hyperboloidPlaneAngle b a c - hyperboloidPlaneAngle b a p) := by
      have habs := abs_of_pos hp.1
      rw [abs_mul, abs_lorentzForm_joinNormal hab hap, abs_lorentzForm_joinNormal hab hac] at habs
      rw [cos_hyperboloidPlaneAngle_in_ray_frame hab hap hac, Real.cos_sub,
        show lorentzForm (p : ℝ × E₂) (jn b) * lorentzForm (c : ℝ × E₂) (jn b) =
          Real.sinh (hyperboloidDist a p) * Real.sin (hyperboloidPlaneAngle b a p) *
            (Real.sinh (hyperboloidDist a c) * Real.sin (hyperboloidPlaneAngle b a c)) by linarith]
      field_simp [hsh_ap.ne', hsh_ac.ne']
    set α := hyperboloidPlaneAngle b a p; set β := hyperboloidPlaneAngle p a c
    set γ := hyperboloidPlaneAngle b a c
    have hα : α ∈ Set.Ioo 0 Real.pi :=
      ((isNoncollinearTriple_iff_angle_mem_Ioo a b p).mp htri_abp).2.2
    have hβ : β ∈ Set.Ioo 0 Real.pi :=
      ((isNoncollinearTriple_iff_angle_mem_Ioo a p c).mp htri_apc).2.2
    have hγ : γ ∈ Set.Ioo 0 Real.pi :=
      ((isNoncollinearTriple_iff_angle_mem_Ioo a b c).mp htri).2.2
    have hsin_α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have hsin_γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
    have hsin_eq : Real.sin α * Real.sin (α + β) = Real.sin α * Real.sin γ := by
      have hc1 := hcos_sum; rw [Real.cos_add] at hc1
      have hc2 := hcos_sub; rw [Real.cos_sub] at hc2; rw [Real.sin_add]
      linear_combination Real.cos α * hc1 + hc2 + Real.cos β * Real.sin_sq_add_cos_sq α
    have hsin_sum_pos : 0 < Real.sin (α + β) := by linarith [mul_left_cancel₀ hsin_α.ne' hsin_eq]
    have hsum_le_pi : α + β ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α + β - Real.pi)
        (by linarith [hα.2, hβ.2])
      rw [Real.sin_sub_pi] at hs; linarith
    exact Real.injOn_cos ⟨by linarith [hα.1, hβ.1], hsum_le_pi⟩ ⟨hγ.1.le, hγ.2.le⟩ hcos_sum.symm
  · obtain ⟨hba, hac, hsum⟩ := metricBetween_hyperboloidPlane_iff.mp hb
    have hap : a ≠ p := fun h ↦ hp_not <| by
      subst h
      exact (areCollinear_iff_mem_lineThrough isIncidenceGeometry_hyperboloidPlaneLines
        hb.2.2.1 a).mp hb.2.2.2.1.perm₂₃
    have hpi : hyperboloidAngle a b c = Real.pi := by
      apply (hyperboloidAngle_eq_pi_iff hba hac.symm).mpr
      rw [hyperboloidDist_comm a b]; exact hsum.symm
    have hcn0 : lorentzForm (c : ℝ × E₂) (hyperboloidJoinNormal a b) = 0 := by
      have hs := abs_lorentzForm_joinNormal hba.symm hac
      rw [hyperboloidPlaneAngle_apply, hpi, Real.sin_pi, mul_zero] at hs; exact abs_eq_zero.mp hs
    have hcos_neg :
        Real.cos (hyperboloidPlaneAngle p a c) = -Real.cos (hyperboloidPlaneAngle b a p) := by
      rw [cos_hyperboloidPlaneAngle_in_ray_frame hba.symm hap hac, hcn0, mul_zero, zero_div,
        add_zero, hyperboloidPlaneAngle_apply b a c, hpi, Real.cos_pi, mul_neg_one]
    have hbap_mem := hyperboloidAngle_mem_Icc a b p
    have heq : hyperboloidPlaneAngle p a c = Real.pi - hyperboloidPlaneAngle b a p :=
      Real.injOn_cos (hyperboloidPlaneAngle_apply p a c ▸ hyperboloidAngle_mem_Icc a p c)
        ⟨by rw [hyperboloidPlaneAngle_apply]; linarith [hbap_mem.2],
         by rw [hyperboloidPlaneAngle_apply]; linarith [hbap_mem.1]⟩
        (by rw [Real.cos_pi_sub, hcos_neg])
    linarith

/-- `(hyperboloidPlaneLines, hyperboloidDist, hyperboloidPlaneAngle)` is a protractor geometry. -/
theorem isProtractorGeometry_hyperboloidPlane :
    IsProtractorGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  isProtractorGeometry_iff.mpr ⟨isPaschGeometry_hyperboloidPlane,
    hasProtractorRayLaws_hyperboloidPlane, hasProtractorAdditionLaws_hyperboloidPlane⟩

/-- `(hyperboloidPlaneLines, hyperboloidDist, hyperboloidPlaneAngle)` satisfies the Side-Angle-Side
(SAS) triangle congruence postulate. -/
theorem satisfiesSAS_hyperboloidPlane :
    SatisfiesSAS hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle := by
  rw [satisfiesSAS_iff]; intro a b c a' b' c' _ _ hdab hang hdac
  have hdbc : hyperboloidDist b c = hyperboloidDist b' c' := by
    apply Real.cosh_injOn (hyperboloidDist_nonneg b c) (hyperboloidDist_nonneg b' c')
    rw [cosh_hyperboloidDist_eq_first_law_of_cosines a b c,
      cosh_hyperboloidDist_eq_first_law_of_cosines a' b' c', hdab, hdac,
      ← hyperboloidPlaneAngle_apply, ← hyperboloidPlaneAngle_apply, hang]
  refine ⟨hdbc, ?_, ?_⟩ <;>
    rw [hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply, hyperboloidAngle_def,
      hyperboloidAngle_def, hyperboloidCosAngle_eq_cosh, hyperboloidCosAngle_eq_cosh]
  · rw [hyperboloidDist_comm b a, hyperboloidDist_comm b' a', hdab, hdbc, hdac]
  · rw [hyperboloidDist_comm c a, hyperboloidDist_comm c' a', hyperboloidDist_comm c b,
      hyperboloidDist_comm c' b', hdac, hdbc, hdab]

/-- The Lorentzian hyperboloid plane
`(hyperboloidPlaneLines, hyperboloidDist, hyperboloidPlaneAngle)` is a neutral geometry. -/
theorem isNeutralGeometry_hyperboloidPlane :
    IsNeutralGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  isNeutralGeometry_iff.mpr ⟨isProtractorGeometry_hyperboloidPlane, satisfiesSAS_hyperboloidPlane⟩

/-- The Beltrami–Klein disk `(kleinPlaneLines, kleinPlaneDist, kleinPlaneAngle)` is a neutral
geometry. -/
theorem isNeutralGeometry_kleinPlane :
    IsNeutralGeometry kleinPlaneLines kleinPlaneDist kleinPlaneAngle := by
  rw [kleinPlaneLines_def, kleinPlaneDist_def, kleinPlaneAngle_def]
  exact (isNeutralGeometry_comapLines kleinToHyperboloidEquiv hyperboloidPlaneLines
    hyperboloidDist hyperboloidPlaneAngle).mpr isNeutralGeometry_hyperboloidPlane

/-- **Strict angle-sum inequality** in `hyperboloidPlaneLines`: for every noncollinear triangle
`a, b, c`, the sum of the three interior vertex angles is strictly less than `π`. -/
theorem hyperboloidPlaneAngle_sum_lt_pi {a b c : H₂}
    (hnc : ¬ AreCollinear hyperboloidPlaneLines a b c) :
    hyperboloidPlaneAngle b a c + hyperboloidPlaneAngle a b c + hyperboloidPlaneAngle a c b <
      Real.pi := by
  rw [hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply, hyperboloidPlaneAngle_apply,
    hyperboloidAngle_comm b a c]
  exact hyperboloidAngle_sum_lt_pi (not_areCollinear_hyperboloidPlaneLines_iff.mp hnc)

/-- **Strict angular-defect positivity** in `hyperboloidPlaneLines`: every noncollinear triangle
has strictly positive angular defect `hyperboloidTriangleDefect a b c > 0`. -/
theorem angularDefect_hyperboloidPlane_pos {a b c : H₂}
    (hnc : ¬ AreCollinear hyperboloidPlaneLines a b c) :
    0 < hyperboloidTriangleDefect a b c :=
  hyperboloidTriangleDefect_pos (not_areCollinear_hyperboloidPlaneLines_iff.mp hnc)

/-- **Multiple parallels in the Lorentzian hyperboloid plane**: there exist a line
`l ∈ hyperboloidPlaneLines`, a point `p ∉ l`, and two distinct lines `m₁ ≠ m₂` through `p` both
disjointly parallel to `l`. -/
theorem exists_two_disjointParallels_hyperboloidPlane :
    ∃ l ∈ hyperboloidPlaneLines, ∃ p, p ∉ l ∧ ∃ m₁ m₂, m₁ ≠ m₂ ∧ p ∈ m₁ ∧ p ∈ m₂ ∧
      AreDisjointParallel hyperboloidPlaneLines l m₁ ∧
      AreDisjointParallel hyperboloidPlaneLines l m₂ := by
  let vec (t a b : ℝ) : ℝ × E₂ := (t, WithLp.toLp 2 ![a, b])
  have hlf (t₁ a₁ b₁ t₂ a₂ b₂ : ℝ) :
      lorentzForm (vec t₁ a₁ b₁) (vec t₂ a₂ b₂) = a₁ * a₂ + b₁ * b₂ - t₁ * t₂ := by
    rw [lorentzForm_plane]; simp [vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hunit {t a b : ℝ} (h : a * a + b * b - t * t = 1) : IsSpacelikeUnit (vec t a b) := by
    rw [isSpacelikeUnit_iff, hlf]; exact h
  have hhyp {t a b : ℝ} (ht : 0 < t) (h : t ^ 2 - (a ^ 2 + b ^ 2) = 1) :
      vec t a b ∈ hyperboloid E₂ := by
    rw [mem_hyperboloid, minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simpa [vec, ← pow_two] using ⟨ht, h⟩
  have hmem_pt {t₁ a₁ b₁ : ℝ} (hp : vec t₁ a₁ b₁ ∈ hyperboloid E₂) (t₂ a₂ b₂ : ℝ) :
      (⟨vec t₁ a₁ b₁, hp⟩ : H₂) ∈ hyperboloidGeodesic (vec t₂ a₂ b₂) ↔
        a₁ * a₂ + b₁ * b₂ - t₁ * t₂ = 0 := by
    rw [mem_hyperboloidGeodesic]; exact Eq.congr_left (hlf t₁ a₁ b₁ t₂ a₂ b₂)
  have hn₀ := hunit (t := 0) (a := 1) (b := 0) (by norm_num)
  have hn₁ := hunit (t := 16 / 15) (a := 4 / 3) (b := 3 / 5) (by norm_num)
  have hn₂ := hunit (t := 16 / 15) (a := 4 / 3) (b := -3 / 5) (by norm_num)
  let p : H₂ := ⟨_, hhyp (t := 5 / 3) (a := 4 / 3) (b := 0) (by norm_num) (by norm_num)⟩
  let q : H₂ := ⟨_, hhyp (t := 77 / 45) (a := 8 / 9) (b := 16 / 15) (by norm_num) (by norm_num)⟩
  let l := hyperboloidGeodesic (vec 0 1 0)
  let m₁ := hyperboloidGeodesic (vec (16 / 15) (4 / 3) (3 / 5))
  let m₂ := hyperboloidGeodesic (vec (16 / 15) (4 / 3) (-3 / 5))
  have hl : l ∈ hyperboloidPlaneLines := ⟨_, hn₀, rfl⟩
  have hm₁ : m₁ ∈ hyperboloidPlaneLines := ⟨_, hn₁, rfl⟩
  have hm₂ : m₂ ∈ hyperboloidPlaneLines := ⟨_, hn₂, rfl⟩
  have hdisj₁ := disjoint_hyperboloidGeodesic_of_areUltraparallelPolar
    (areUltraparallelPolar_iff.mpr ⟨hn₀, hn₁, by rw [hlf]; norm_num⟩)
  have hdisj₂ := disjoint_hyperboloidGeodesic_of_areUltraparallelPolar
    (areUltraparallelPolar_iff.mpr ⟨hn₀, hn₂, by rw [hlf]; norm_num⟩)
  have hpl : p ∉ l := by rw [hmem_pt]; norm_num
  have hpm₁ : p ∈ m₁ := by rw [hmem_pt]; norm_num
  have hpm₂ : p ∈ m₂ := by rw [hmem_pt]; norm_num
  have hm₁₂ : m₁ ≠ m₂ := fun heq ↦
    (by rw [hmem_pt]; norm_num : q ∉ m₂) (heq ▸ (by rw [hmem_pt]; norm_num : q ∈ m₁))
  exact ⟨l, hl, p, hpl, m₁, m₂, hm₁₂, hpm₁, hpm₂,
    areDisjointParallel_iff.mpr ⟨hl, hm₁, fun heq ↦ hpl (heq ▸ hpm₁), hdisj₁⟩,
    areDisjointParallel_iff.mpr ⟨hl, hm₂, fun heq ↦ hpl (heq ▸ hpm₂), hdisj₂⟩⟩

/-- **Multiple parallels in the Beltrami–Klein disk**: there exist a chord `l ∈ kleinPlaneLines`,
a point `p ∉ l`, and two distinct chords `m₁ ≠ m₂` through `p` both disjointly parallel to `l`. -/
theorem exists_two_disjointParallels_kleinPlane :
    ∃ l ∈ kleinPlaneLines, ∃ p, p ∉ l ∧ ∃ m₁ m₂, m₁ ≠ m₂ ∧ p ∈ m₁ ∧ p ∈ m₂ ∧
      AreDisjointParallel kleinPlaneLines l m₁ ∧
      AreDisjointParallel kleinPlaneLines l m₂ := by
  obtain ⟨l, _, p, hp, m₁, m₂, hm₁₂, hpm₁, hpm₂, hpar₁, hpar₂⟩ :=
    exists_two_disjointParallels_hyperboloidPlane
  let e := kleinToHyperboloidEquiv
  have hpar {s : Set H₂} (h : AreDisjointParallel hyperboloidPlaneLines l s) :
      AreDisjointParallel kleinPlaneLines (e ⁻¹' l) (e ⁻¹' s) := by
    obtain ⟨hl', hs', hne, hdisj⟩ := areDisjointParallel_iff.mp h
    refine areDisjointParallel_iff.mpr ⟨?_, ?_,
      fun heq ↦ hne (Set.ext fun x ↦ by simpa [e] using congrArg (fun t ↦ e.symm x ∈ t) heq),
      Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ Set.disjoint_left.mp hdisj hu₁ hu₂⟩
    · rw [kleinPlaneLines_def, preimage_mem_comapLines_iff]; exact hl'
    · rw [kleinPlaneLines_def, preimage_mem_comapLines_iff]; exact hs'
  exact ⟨e ⁻¹' l, (areDisjointParallel_iff.mp (hpar hpar₁)).1, e.symm p, by simpa [e] using hp,
    e ⁻¹' m₁, e ⁻¹' m₂,
    fun heq ↦ hm₁₂ (Set.ext fun x ↦ by simpa [e] using congrArg (fun t ↦ e.symm x ∈ t) heq),
    by simpa [e] using hpm₁, by simpa [e] using hpm₂, hpar hpar₁, hpar hpar₂⟩

/-- Positive non-vacuity witness for `hyperboloidPlaneLines`. -/
theorem exists_mem_hyperboloidPlaneLines : ∃ l, l ∈ hyperboloidPlaneLines :=
  let ⟨l, hl, _⟩ := exists_two_disjointParallels_hyperboloidPlane; ⟨l, hl⟩

/-- Negative non-tautology witness for `hyperboloidPlaneLines`. -/
theorem exists_notMem_hyperboloidPlaneLines : ∃ l, l ∉ hyperboloidPlaneLines :=
  ⟨∅, fun h ↦ Set.not_nonempty_empty (isIncidenceGeometry_hyperboloidPlaneLines.nonempty_of_mem h)⟩

/-- Positive non-vacuity witness for `kleinPlaneLines`. -/
theorem exists_mem_kleinPlaneLines : ∃ l, l ∈ kleinPlaneLines :=
  let ⟨l, hl, _⟩ := exists_two_disjointParallels_kleinPlane; ⟨l, hl⟩

/-- Negative non-tautology witness for `kleinPlaneLines`. -/
theorem exists_notMem_kleinPlaneLines : ∃ l, l ∉ kleinPlaneLines :=
  ⟨∅, fun h ↦ Set.not_nonempty_empty
    (isNeutralGeometry_kleinPlane.1.isPaschGeometry.isMetricGeometry.1.nonempty_of_mem h)⟩

end ProtractorSASAndParallels

end BirkhoffGeometry
