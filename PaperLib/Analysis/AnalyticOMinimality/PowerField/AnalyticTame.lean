module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.UniformFinite
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticStruct
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Tame Geometry, Dimension Calculus, and Uniform Puiseux Bounds for `ℝ_an`

Provides the o-minimal topological and dimension-theoretic primitives and the uniform
analytic exponent bound used across the Gabrielov–Miller–Bianconi proof:

## Main declarations

- `Real.OpenBox`, `Real.OMinimalStructure.exists_openBox_subset_or_disjoint`,
  `Real.OMinimalStructure.exists_openBox_subset_of_countable_cover`,
  `Real.OMinimalStructure.empty_interior_frontier`: Baire dichotomy and tame topology for any
  `Real.OMinimalStructure`.
- `Real.OMinimalStructure.exists_openBox_partialDiff`: generic coordinatewise partial
  differentiability of definable maps on open boxes.
- `Real.HasDimLe`, `Real.OMinimalStructure.hasDimLe_zero_iff_finite`,
  `Real.hasDimLe_pred_iff_empty_interior`,
  `Real.OMinimalStructure.hasDimLe_infinite_fibers`,
  `Real.OMinimalStructure.empty_interior_proj_of_rank_lt`: projection dimension calculus and
  the critical-value empty-interior lemma.
- `Real.IsPuiseuxAtZero.eventually_hasDerivAt_and_tendsto_logDeriv`,
  `Real.exists_uniform_puiseux_exponent_bound_analytic`: uniform rational leading-exponent bound
  for `ℝ_an`-definable families via logarithmic derivatives.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 1. Open Boxes, Baire Dichotomy, and Frontier Tameness -/

/-- Open axis-aligned box `∏ i, (a i, b i)` in `Fin n → ℝ`. -/
def OpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, a i < x i ∧ x i < b i}

/-- Unfolding formula for `Real.OpenBox`. -/
lemma openBox_def {n : ℕ} (a b : Fin n → ℝ) :
    OpenBox a b = {x : Fin n → ℝ | ∀ i : Fin n, a i < x i ∧ x i < b i} := rfl

/-- Membership characterization for `Real.OpenBox`. -/
@[simp]
lemma mem_openBox_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ OpenBox a b ↔ ∀ i : Fin n, a i < x i ∧ x i < b i := Iff.rfl

/-- Every `Real.OpenBox` is open in `Fin n → ℝ`. -/
lemma isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (OpenBox a b) := by
  have heq : OpenBox a b = Set.pi Set.univ (fun i : Fin n ↦ Set.Ioo (a i) (b i)) := by
    ext x; simp [OpenBox]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- An `OpenBox a b` is nonempty iff `a i < b i` for every coordinate `i`. -/
lemma openBox_nonempty_iff {n : ℕ} {a b : Fin n → ℝ} :
    (OpenBox a b).Nonempty ↔ ∀ i : Fin n, a i < b i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro hab
    exact ⟨fun i ↦ (a i + b i) / 2, fun i ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩

/-- Inclusion of `OpenBox`es from coordinatewise inequalities. -/
lemma openBox_subset_of_le {n : ℕ} {a b a' b' : Fin n → ℝ}
    (ha : ∀ i, a i ≤ a' i) (hb : ∀ i, b' i ≤ b i) :
    OpenBox a' b' ⊆ OpenBox a b := fun _ hx i ↦
  ⟨(ha i).trans_lt (hx i).1, (hx i).2.trans_le (hb i)⟩

/-- Every `OpenBox` is definable in every `Real.OMinimalStructure`. -/
lemma isDefinable_openBox (D : OMinimalStructure) {n : ℕ} (a b : Fin n → ℝ) :
    D.IsDefinable (OpenBox a b) :=
  (OMinimalStructure.isDef_iInter_fin (D := D) (k := n) (n := n)
    (F := fun i ↦ {x : Fin n → ℝ | a i < x i ∧ x i < b i}) fun i ↦
      OMinimalStructure.isDef_and
        (OMinimalStructure.IsDefinable.const_lt_coord D (a i) i)
        (OMinimalStructure.IsDefinable.coord_lt_const D i (b i))).of_eq (by
    ext x; simp [OpenBox])

/-- Every point of an open set in `Fin n → ℝ` lies in an `OpenBox` contained in that set. -/
lemma exists_openBox_subset_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ x ∈ OpenBox a b ∧ OpenBox a b ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨fun i ↦ x i - r / 2, fun i ↦ x i + r / 2, fun i ↦ by linarith,
    fun i ↦ ⟨by linarith, by linarith⟩, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

/-- A set in `Fin n → ℝ` has nonempty interior iff it contains a nonempty `OpenBox`. -/
lemma nonempty_interior_iff_exists_openBox {n : ℕ} {S : Set (Fin n → ℝ)} :
    (interior S).Nonempty ↔ ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ OpenBox a b ⊆ S := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, b, hab, _, hsub⟩ := exists_openBox_subset_of_isOpen isOpen_interior hx
    exact ⟨a, b, hab, hsub.trans interior_subset⟩
  · rintro ⟨a, b, hab, hsub⟩
    obtain ⟨x, hx⟩ := openBox_nonempty_iff.mpr hab
    exact ⟨x, interior_maximal hsub (isOpen_openBox a b) hx⟩

/-- Helper: every 1-D `D`-definable set contains or avoids some rational subinterval of `(u, v)`. -/
private lemma exists_rat_Ioo_subset_or_disjoint {D : OMinimalStructure} {S : Set ℝ}
    (hS : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ S}) {u v : ℝ} (huv : u < v) :
    ∃ p q : ℚ, u < p ∧ (p : ℝ) < q ∧ (q : ℝ) < v ∧
      (Set.Ioo (p : ℝ) q ⊆ S ∨ Disjoint (Set.Ioo (p : ℝ) q) S) := by
  have hS_fupi : S.IsFiniteUnionOfPointsAndIntervals := by
    have h1 := hS.isFiniteUnionOfPointsAndIntervals_fin_one
    have hset : {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | x 0 ∈ S}} = S := by ext t; simp
    rwa [hset] at h1
  have hS'_fupi : Sᶜ.IsFiniteUnionOfPointsAndIntervals := by
    have h1 := hS.compl.isFiniteUnionOfPointsAndIntervals_fin_one
    have hset : {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | x 0 ∈ S}ᶜ} = Sᶜ := by ext t; simp
    rwa [hset] at h1
  have hfin_fr : (frontier S).Finite := by
    have hsub : frontier S ⊆ (S \ interior S) ∪ (Sᶜ \ interior Sᶜ) := by
      intro t ht
      by_cases htS : t ∈ S
      · exact Or.inl ⟨htS, ht.2⟩
      · refine Or.inr ⟨htS, fun hmem ↦ ?_⟩
        rw [interior_compl] at hmem
        exact hmem ht.1
    exact (hS_fupi.finite_sdiff_interior.union hS'_fupi.finite_sdiff_interior).subset hsub
  have hne : (Set.Ioo u v \ frontier S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (Set.Ioo_infinite huv) (hfin_fr.subset hemp)
  obtain ⟨y, hyIoo, hyFr⟩ := hne
  have hy_mem : y ∈ interior S ∨ y ∈ interior Sᶜ := by
    by_cases hyS : y ∈ S
    · left
      by_contra hni
      exact hyFr ⟨subset_closure hyS, hni⟩
    · right
      rw [interior_compl]
      intro hcl
      exact hyFr ⟨hcl, fun hi ↦ hyS (interior_subset hi)⟩
  have hpick : ∀ T : Set ℝ, y ∈ interior T →
      ∃ p q : ℚ, u < p ∧ (p : ℝ) < q ∧ (q : ℝ) < v ∧ Set.Ioo (p : ℝ) q ⊆ T := by
    intro T hyT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter isOpen_interior) y ⟨hyIoo, hyT⟩
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max u (y - ε) < y from
      max_lt hyIoo.1 (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < min v (y + ε) from
      lt_min hyIoo.2 (by linarith))
    refine ⟨p, q, (le_max_left _ _).trans_lt hp1, hp2.trans hq1,
      hq2.trans_le (min_le_left _ _), fun z hz ↦ interior_subset (hball ?_).2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right u (y - ε)).trans_lt hp1, hz.1],
      by linarith [hq2.trans_le (min_le_right v (y + ε)), hz.2]⟩
  rcases hy_mem with hyInt | hyInt
  · obtain ⟨p, q, hp, hpq, hq, hsub⟩ := hpick S hyInt
    exact ⟨p, q, hp, hpq, hq, Or.inl hsub⟩
  · obtain ⟨p, q, hp, hpq, hq, hsub⟩ := hpick Sᶜ hyInt
    exact ⟨p, q, hp, hpq, hq, Or.inr (Set.disjoint_left.mpr fun z hz ↦ hsub hz)⟩

/-- Helper: if `OpenBox a₂ b₂ ⊆ OpenBox a b` and `OpenBox a₂ b₂` is nonempty, then `a i ≤ a₂ i`
and `b₂ i ≤ b i` for every coordinate `i`. -/
private lemma openBox_le_of_subset {n : ℕ} {a b a₂ b₂ : Fin n → ℝ}
    (hab₂ : ∀ i, a₂ i < b₂ i) (hsub : OpenBox a₂ b₂ ⊆ OpenBox a b) (i : Fin n) :
    a i ≤ a₂ i ∧ b₂ i ≤ b i := by
  obtain ⟨x₂, hx₂⟩ := openBox_nonempty_iff.mpr hab₂
  constructor
  · by_contra hlt
    push Not at hlt
    let y : Fin n → ℝ := Function.update x₂ i ((a₂ i + min (a i) (b₂ i)) / 2)
    have hy_box : y ∈ OpenBox a₂ b₂ := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [y, Function.update_self]
        have hmin : a₂ j < min (a j) (b₂ j) := lt_min hlt (hab₂ j)
        exact ⟨by linarith, by linarith [min_le_right (a j) (b₂ j)]⟩
      · simpa only [y, Function.update_of_ne hji] using hx₂ j
    have hyB := hsub hy_box i
    simp only [y, Function.update_self] at hyB
    linarith [min_le_left (a i) (b₂ i)]
  · by_contra hlt
    push Not at hlt
    let y : Fin n → ℝ := Function.update x₂ i ((max (a₂ i) (b i) + b₂ i) / 2)
    have hy_box : y ∈ OpenBox a₂ b₂ := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [y, Function.update_self]
        have hmax : max (a₂ j) (b j) < b₂ j := max_lt (hab₂ j) hlt
        exact ⟨by linarith [le_max_left (a₂ j) (b j)], by linarith⟩
      · simpa only [y, Function.update_of_ne hji] using hx₂ j
    have hyB := hsub hy_box i
    simp only [y, Function.update_self] at hyB
    linarith [le_max_right (a₂ i) (b i)]

/-- **Baire Box Dichotomy for `Real.OMinimalStructure`**: every nonempty `OpenBox` contains a
nonempty subbox either contained in or disjoint from any `D`-definable set `S`. -/
theorem OMinimalStructure.exists_openBox_subset_or_disjoint {D : OMinimalStructure} :
    ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, D.IsDefinable S →
      ∀ {a b : Fin n → ℝ}, (∀ i, a i < b i) →
        ∃ a' b' : Fin n → ℝ, (∀ i, a i ≤ a' i ∧ a' i < b' i ∧ b' i ≤ b i) ∧
          (OpenBox a' b' ⊆ S ∨ Disjoint (OpenBox a' b') S)
  | 0, S, _, a, b, _ => by
    refine ⟨a, b, fun i ↦ Fin.elim0 i, ?_⟩
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ S
    · exact Or.inl fun x _ ↦ by rwa [Subsingleton.elim x Fin.elim0]
    · exact Or.inr (Set.disjoint_left.mpr fun x _ hx ↦ h0 (Subsingleton.elim x Fin.elim0 ▸ hx))
  | n + 1, S, hS, a, b, hab => by
    let B₀ : Set (Fin n → ℝ) := OpenBox (Fin.init a) (Fin.init b)
    have hB₀_open : IsOpen B₀ := isOpen_openBox _ _
    have hB₀_ne : B₀.Nonempty := openBox_nonempty_iff.mpr fun i ↦ hab i.castSucc
    let ι := {pq : ℚ × ℚ // a (Fin.last n) < pq.1 ∧ (pq.1 : ℝ) < pq.2 ∧
      (pq.2 : ℝ) < b (Fin.last n)}
    let E : ι × Bool → Set (Fin n → ℝ) := fun k ↦
      if k.2 then {x : Fin n → ℝ | ∀ y : ℝ, ((k.1.1.1 : ℝ) < y ∧ y < k.1.1.2) → Fin.snoc x y ∈ S}
      else {x : Fin n → ℝ | ∀ y : ℝ, ((k.1.1.1 : ℝ) < y ∧ y < k.1.1.2) → Fin.snoc x y ∉ S}
    have hE_def : ∀ k : ι × Bool, D.IsDefinable (E k) := by
      rintro ⟨⟨⟨p, q⟩, _⟩, flag⟩
      have hI : D.IsDefinable {w : Fin (n + 1) → ℝ | (p : ℝ) < w (Fin.last n) ∧
          w (Fin.last n) < (q : ℝ)} :=
        OMinimalStructure.isDef_and
          (OMinimalStructure.IsDefinable.const_lt_coord D (p : ℝ) (Fin.last n))
          (OMinimalStructure.IsDefinable.coord_lt_const D (Fin.last n) (q : ℝ))
      have hSnoc : D.IsDefinable
          {w : Fin (n + 1) → ℝ | Fin.snoc (Fin.init w) (w (Fin.last n)) ∈ S} :=
        hS.of_eq (by ext w; simp)
      cases flag
      · exact OMinimalStructure.isDef_forall
          (OMinimalStructure.isDef_imp hI (OMinimalStructure.isDef_not hSnoc))
      · exact OMinimalStructure.isDef_forall (OMinimalStructure.isDef_imp hI hSnoc)
    let G : Option (ι × Bool) → Set (Fin n → ℝ) := fun o ↦
      match o with
      | none => B₀ᶜ
      | some k => closure (E k)
    have hG_closed : ∀ o, IsClosed (G o) := fun o ↦ by
      cases o with
      | none => exact hB₀_open.isClosed_compl
      | some k => exact isClosed_closure
    have hG_cover : ⋃ o, G o = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_cases hxB : x ∈ B₀
      · have hSx : D.IsDefinable {z : Fin 1 → ℝ | z 0 ∈ {y : ℝ | Fin.snoc x y ∈ S}} :=
          OMinimalStructure.isDef_fiber_const hS x
        obtain ⟨p, q, hp, hpq, hq, hcase⟩ :=
          exists_rat_Ioo_subset_or_disjoint hSx (hab (Fin.last n))
        let i0 : ι := ⟨(p, q), hp, hpq, hq⟩
        rcases hcase with hsub | hdisj
        · refine Set.mem_iUnion.mpr ⟨some (i0, true), subset_closure fun y hy ↦ hsub hy⟩
        · refine Set.mem_iUnion.mpr ⟨some (i0, false), subset_closure fun y hy ↦
            Set.disjoint_left.mp hdisj hy⟩
      · exact Set.mem_iUnion.mpr ⟨none, hxB⟩
    have hdense : Dense (⋃ o, interior (G o)) := dense_iUnion_interior_of_closed hG_closed hG_cover
    obtain ⟨x₀, hx₀_B, hx₀_U⟩ := hdense.inter_open_nonempty B₀ hB₀_open hB₀_ne
    obtain ⟨o, hx₀_o⟩ := Set.mem_iUnion.mp hx₀_U
    cases o with
    | none => exact False.elim (interior_subset hx₀_o hx₀_B)
    | some k =>
      obtain ⟨a₁, b₁, hab₁, _, hsub₁⟩ := exists_openBox_subset_of_isOpen
        (hB₀_open.inter isOpen_interior) ⟨hx₀_B, hx₀_o⟩
      obtain ⟨a₂, b₂, hle₂, hcase₂⟩ :=
        OMinimalStructure.exists_openBox_subset_or_disjoint (hE_def k) hab₁
      have hsub₂B : OpenBox a₂ b₂ ⊆ B₀ :=
        (openBox_subset_of_le (fun j ↦ (hle₂ j).1) (fun j ↦ (hle₂ j).2.2)).trans
          (hsub₁.trans Set.inter_subset_left)
      have hsub₂ : OpenBox a₂ b₂ ⊆ E k := by
        rcases hcase₂ with hsub | hdisj
        · exact hsub
        · obtain ⟨x₂, hx₂⟩ := openBox_nonempty_iff.mpr fun i ↦ (hle₂ i).2.1
          have hx₂_cl : x₂ ∈ closure (E k) :=
            interior_subset (hsub₁ (openBox_subset_of_le (fun i ↦ (hle₂ i).1)
              (fun i ↦ (hle₂ i).2.2) hx₂)).2
          obtain ⟨y, hyB, hyE⟩ :=
            _root_.mem_closure_iff.mp hx₂_cl (OpenBox a₂ b₂) (isOpen_openBox a₂ b₂) hx₂
          exact False.elim (Set.disjoint_left.mp hdisj hyB hyE)
      rcases k with ⟨⟨⟨p, q⟩, hp, hpq, hq⟩, flag⟩
      refine ⟨Fin.snoc a₂ (p : ℝ), Fin.snoc b₂ (q : ℝ), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_last] using ⟨hp.le, hpq, hq.le⟩
        · obtain ⟨hal, hbl⟩ := openBox_le_of_subset (fun r ↦ (hle₂ r).2.1) hsub₂B j
          simpa only [Fin.snoc_castSucc] using ⟨hal, (hle₂ j).2.1, hbl⟩
      · cases flag
        · right
          refine Set.disjoint_left.mpr fun z hz ↦ ?_
          have hinit : Fin.init z ∈ OpenBox a₂ b₂ := fun j ↦ by
            simpa only [Fin.init, Fin.snoc_castSucc] using hz j.castSucc
          have hlast : (p : ℝ) < z (Fin.last n) ∧ z (Fin.last n) < q := by
            simpa only [Fin.snoc_last] using hz (Fin.last n)
          have hnot := hsub₂ hinit (z (Fin.last n)) hlast
          simpa only [Fin.snoc_init_self] using hnot
        · left
          intro z hz
          have hinit : Fin.init z ∈ OpenBox a₂ b₂ := fun j ↦ by
            simpa only [Fin.init, Fin.snoc_castSucc] using hz j.castSucc
          have hlast : (p : ℝ) < z (Fin.last n) ∧ z (Fin.last n) < q := by
            simpa only [Fin.snoc_last] using hz (Fin.last n)
          have hmem := hsub₂ hinit (z (Fin.last n)) hlast
          simpa only [Fin.snoc_init_self] using hmem

/-- **Countable Definable Cover Lemma**: if a nonempty `OpenBox` is covered by countably many
`D`-definable sets, some member of the cover contains a nonempty subbox. -/
theorem OMinimalStructure.exists_openBox_subset_of_countable_cover {D : OMinimalStructure}
    {n : ℕ} {ι : Type*} [Countable ι] {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ i, D.IsDefinable (S i)) {a b : Fin n → ℝ} (hab : ∀ j, a j < b j)
    (hcov : OpenBox a b ⊆ ⋃ i, S i) :
    ∃ (i : ι) (a' b' : Fin n → ℝ), (∀ j, a' j < b' j) ∧
      OpenBox a' b' ⊆ OpenBox a b ∧ OpenBox a' b' ⊆ S i := by
  let B := OpenBox a b
  have hB_open : IsOpen B := isOpen_openBox a b
  have hB_ne : B.Nonempty := openBox_nonempty_iff.mpr hab
  let G : Option ι → Set (Fin n → ℝ) := fun o ↦
    match o with
    | none => Bᶜ
    | some i => closure (S i)
  have hG_closed : ∀ o, IsClosed (G o) := fun o ↦ by
    cases o with
    | none => exact hB_open.isClosed_compl
    | some i => exact isClosed_closure
  have hG_cover : ⋃ o, G o = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ B
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      exact Set.mem_iUnion.mpr ⟨some i, subset_closure hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨x₀, hx₀_B, hx₀_U⟩ :=
    (dense_iUnion_interior_of_closed hG_closed hG_cover).inter_open_nonempty B hB_open hB_ne
  obtain ⟨o, hx₀_o⟩ := Set.mem_iUnion.mp hx₀_U
  cases o with
  | none => exact False.elim (interior_subset hx₀_o hx₀_B)
  | some i =>
    obtain ⟨a₁, b₁, hab₁, _, hsub₁⟩ := exists_openBox_subset_of_isOpen
      (hB_open.inter isOpen_interior) ⟨hx₀_B, hx₀_o⟩
    obtain ⟨a₂, b₂, hle₂, hcase₂⟩ :=
      OMinimalStructure.exists_openBox_subset_or_disjoint (hS i) hab₁
    have hsub₂B : OpenBox a₂ b₂ ⊆ B :=
      (openBox_subset_of_le (fun j ↦ (hle₂ j).1) (fun j ↦ (hle₂ j).2.2)).trans
        (hsub₁.trans Set.inter_subset_left)
    rcases hcase₂ with hsub | hdisj
    · exact ⟨i, a₂, b₂, fun j ↦ (hle₂ j).2.1, hsub₂B, hsub⟩
    · obtain ⟨x₂, hx₂⟩ := openBox_nonempty_iff.mpr fun j ↦ (hle₂ j).2.1
      have hx₂_cl : x₂ ∈ closure (S i) :=
        interior_subset (hsub₁ (openBox_subset_of_le (fun j ↦ (hle₂ j).1)
          (fun j ↦ (hle₂ j).2.2) hx₂)).2
      obtain ⟨y, hyB, hyS⟩ :=
        _root_.mem_closure_iff.mp hx₂_cl (OpenBox a₂ b₂) (isOpen_openBox a₂ b₂) hx₂
      exact False.elim (Set.disjoint_left.mp hdisj hyB hyS)

/-- A countable union of `D`-definable sets with empty interior has empty interior. -/
theorem OMinimalStructure.empty_interior_iUnion_countable {D : OMinimalStructure}
    {n : ℕ} {ι : Type*} [Countable ι] {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ i, D.IsDefinable (S i)) (hemp : ∀ i, interior (S i) = ∅) :
    interior (⋃ i, S i) = ∅ := by
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨i, a', b', hab', _, hsub'⟩ :=
    OMinimalStructure.exists_openBox_subset_of_countable_cover hS hab hsub
  have hne_i : (interior (S i)).Nonempty :=
    nonempty_interior_iff_exists_openBox.mpr ⟨a', b', hab', hsub'⟩
  rw [hemp i] at hne_i
  exact Set.not_nonempty_empty hne_i

/-- The union of two `D`-definable sets with empty interior has empty interior. -/
theorem OMinimalStructure.empty_interior_union {D : OMinimalStructure} {n : ℕ}
    {S T : Set (Fin n → ℝ)} (hS : D.IsDefinable S) (hT : D.IsDefinable T)
    (hS0 : interior S = ∅) (hT0 : interior T = ∅) :
    interior (S ∪ T) = ∅ := by
  have heq : S ∪ T = ⋃ b : Bool, if b then S else T := by
    ext x; simp [Bool.exists_bool, or_comm]
  rw [heq]
  exact OMinimalStructure.empty_interior_iUnion_countable
    (fun b ↦ by cases b <;> assumption) (fun b ↦ by cases b <;> assumption)

/-- The frontier of any `D`-definable set in `Fin n → ℝ` has empty interior. -/
theorem OMinimalStructure.empty_interior_frontier {D : OMinimalStructure} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    interior (frontier S) = ∅ := by
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨a', b', hle, hcase⟩ := OMinimalStructure.exists_openBox_subset_or_disjoint hS hab
  obtain ⟨x, hx⟩ := openBox_nonempty_iff.mpr fun i ↦ (hle i).2.1
  have hxFr : x ∈ frontier S :=
    hsub (openBox_subset_of_le (fun i ↦ (hle i).1) (fun i ↦ (hle i).2.2) hx)
  rcases hcase with hsub' | hdisj
  · exact hxFr.2 (interior_maximal hsub' (isOpen_openBox a' b') hx)
  · obtain ⟨y, hyB, hyS⟩ :=
      _root_.mem_closure_iff.mp hxFr.1 (OpenBox a' b') (isOpen_openBox a' b') hx
    exact Set.disjoint_left.mp hdisj hyB hyS

/-! ### 2. Generic Partial Differentiability of Definable Maps -/

/-- Helper: extending a `D`-definable function on `U` by `0` outside `U` is `D`-definable
on `univ`. -/
private lemma isDefFun_extend_zero {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    [DecidablePred (· ∈ U)] {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun U f) :
    D.IsDefinableFun Set.univ (fun x ↦ if x ∈ U then f x else 0) := by
  have hU := hf.definable_domain
  refine (hf.glue (OMinimalStructure.IsDefinableFun.const hU.compl 0) ?_ ?_).mono
    (OMinimalStructure.IsDefinable.univ D n) fun x _ ↦ by
      by_cases hx : x ∈ U
      · exact Or.inl hx
      · exact Or.inr hx
  · intro x hx; simp [hx]
  · intro x hx; simp [hx.2]

/-- Helper characterizing `HasDerivAt g d t₀` on an open interval by a polynomial-slope formula. -/
private lemma hasDerivAt_iff_slope_sq {g : ℝ → ℝ} {d t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 t₀) :
    HasDerivAt g d t₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
        (t ≠ t₀ ∧ t₀ - δ < t ∧ t < t₀ + δ) →
        t ∈ U ∧ (g t - g t₀ - d * (t - t₀)) ^ 2 ≤ (ε * (t - t₀)) ^ 2 := by
  have hslope : ∀ t ≠ t₀, (g t - g t₀) / (t - t₀) - d =
      (g t - g t₀ - d * (t - t₀)) / (t - t₀) := fun t hne ↦ by
    have : t - t₀ ≠ 0 := sub_ne_zero.mpr hne; field_simp
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hd ε hε
    obtain ⟨δ₁, hδ₁, hδ₁t⟩ := hd ε hε
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ⟨hne, hlo, hhi⟩ ↦ ?_⟩
    have htd1 : dist t t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩
    have htd2 : t ∈ Metric.ball t₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩
    have hlt := hδ₁t hne htd1
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div,
      div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hlt
    exact ⟨hball htd2, sq_le_sq.mpr (by rw [abs_mul, abs_of_pos hε]; exact hlt.le)⟩
  · intro hall ε hε
    obtain ⟨δ, hδ, hδt⟩ := hall (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t hne htd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at htd
    obtain ⟨_, hsq⟩ := hδt t ⟨hne, by linarith, by linarith⟩
    have habs : |g t - g t₀ - d * (t - t₀)| ≤ ε / 2 * |t - t₀| := by
      simpa only [abs_mul, abs_of_pos (half_pos hε)] using sq_le_sq.mp hsq
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div]
    linarith [(div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr habs]

/-- Definability of the coordinatewise partial differentiability locus on an `OpenBox`. -/
lemma OMinimalStructure.isDefinable_partialDiffAt {D : OMinimalStructure} {n : ℕ}
    {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun (OpenBox a b) f) (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ OpenBox a b ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)} := by
  classical
  let B := OpenBox a b
  have hB : D.IsDefinable B := isDefinable_openBox D a b
  let f₀ : (Fin n → ℝ) → ℝ := fun x ↦ if x ∈ B then f x else 0
  have hf₀ : D.IsDefinableFun Set.univ f₀ := isDefFun_extend_zero hf
  have hupd_map : D.IsDefinableMap Set.univ
      (fun w : Fin (n + 1) → ℝ ↦ Function.update (Fin.init w) i (w (Fin.last n))) := by
    refine OMinimalStructure.isDefinableMap_iff.mpr
      ⟨OMinimalStructure.IsDefinable.univ D (n + 1), fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      exact (OMinimalStructure.isDef_fun_last D n).congr fun w _ ↦ by simp
    · exact (OMinimalStructure.isDef_fun_comp_init
        (OMinimalStructure.isDef_fun_proj D j)).congr fun w _ ↦ by
        simp [Function.update_of_ne hji]
  let idMap : D.IsDefinableMap Set.univ (id : (Fin n → ℝ) → Fin n → ℝ) :=
    OMinimalStructure.isDef_map_id D n
  have h_x4 : D.IsDefinableMap Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ Fin.init (Fin.init (Fin.init (Fin.init w)))) :=
    OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
      OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init idMap
  have h_d4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ Fin.init (Fin.init (Fin.init w)) (Fin.last n)) :=
    OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D n)
  have h_e4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ Fin.init (Fin.init w) (Fin.last (n + 1))) :=
    OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init
      (OMinimalStructure.isDef_fun_last D (n + 1))
  have h_r4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ Fin.init w (Fin.last (n + 2))) :=
    OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D (n + 2))
  have h_t4 : D.IsDefinableFun Set.univ (fun w : Fin (n + 4) → ℝ ↦ w (Fin.last (n + 3))) :=
    OMinimalStructure.isDef_fun_last D (n + 3)
  have h_xi4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ Fin.init (Fin.init (Fin.init (Fin.init w))) i) :=
    (OMinimalStructure.isDefinableMap_iff.mp h_x4).2 i
  have h_ft4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦
        f₀ (Function.update (Fin.init (Fin.init (Fin.init (Fin.init w))))
          i (w (Fin.last (n + 3))))) :=
    (hf₀.comp_map (hupd_map.comp (OMinimalStructure.isDef_map_snoc h_x4 h_t4)
      fun _ _ ↦ Set.mem_univ _) fun _ _ ↦ Set.mem_univ _).congr fun _ _ ↦ by simp
  have h_fx4 : D.IsDefinableFun Set.univ
      (fun w : Fin (n + 4) → ℝ ↦ f₀ (Fin.init (Fin.init (Fin.init (Fin.init w))))) :=
    hf₀.comp_map h_x4 fun _ _ ↦ Set.mem_univ _
  have hPrem := OMinimalStructure.isDef_and
    (OMinimalStructure.isDef_not (OMinimalStructure.isDef_fun_eq h_t4 h_xi4))
    (OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_lt (h_xi4.sub h_r4) h_t4)
      (OMinimalStructure.isDef_fun_lt h_t4 (h_xi4.add h_r4)))
  have hInU := OMinimalStructure.isDef_and
    (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ (a i)) h_t4)
    (OMinimalStructure.isDef_fun_lt h_t4 (OMinimalStructure.isDef_fun_const D _ (b i)))
  let hL := (h_ft4.sub h_fx4).sub (h_d4.mul (h_t4.sub h_xi4))
  let hR := h_e4.mul (h_t4.sub h_xi4)
  have hDiffSq := OMinimalStructure.isDef_fun_le (hL.mul hL) (hR.mul hR)
  have hMain := OMinimalStructure.isDef_and hB <|
    ((OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        (OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
            (OMinimalStructure.isDef_fun_last D _)) <|
          (OMinimalStructure.isDef_imp hPrem <|
            OMinimalStructure.isDef_and hInU hDiffSq).forall_snoc).exists_snoc
      ).forall_snoc).exists_snoc
  refine hMain.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  refine and_congr_right fun hxB ↦ ?_
  have hxB' : x ∈ B := hxB
  have hmemU : Set.Ioo (a i) (b i) ∈ 𝓝 (x i) := Ioo_mem_nhds (hxB i).1 (hxB i).2
  constructor
  · rintro ⟨d, hd⟩
    refine HasDerivAt.differentiableAt (f' := d)
      ((hasDerivAt_iff_slope_sq hmemU).mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hδt⟩ := hd ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    obtain ⟨htIoo, hsq⟩ := hδt t ht
    have hupdB : Function.update x i t ∈ B := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using htIoo
      · simpa only [Function.update_of_ne hji] using hxB j
    refine ⟨htIoo, ?_⟩
    simpa only [f₀, hxB', hupdB, ↓reduceIte, Function.update_eq_self, sq] using hsq
  · intro hdiff
    refine ⟨deriv (fun t ↦ f (Function.update x i t)) (x i), fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδt⟩ := (hasDerivAt_iff_slope_sq hmemU).mp hdiff.hasDerivAt ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    obtain ⟨htIoo, hsq⟩ := hδt t ht
    have hupdB : Function.update x i t ∈ B := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self, Set.mem_Ioo] using htIoo
      · simpa only [Function.update_of_ne hji] using hxB j
    refine ⟨⟨htIoo.1, htIoo.2⟩, ?_⟩
    simpa only [f₀, hxB', hupdB, ↓reduceIte, Function.update_eq_self, sq] using hsq

/-- A 1-D `D`-definable function on `(u, v)` (`u < v`) is differentiable at some point
of `(u, v)`. -/
private lemma exists_differentiableAt_on_Ioo {D : OMinimalStructure} {u v : ℝ} (huv : u < v)
    {g : ℝ → ℝ} (hg : D.IsDefinableFun {x : Fin 1 → ℝ | u < x 0 ∧ x 0 < v} (fun x ↦ g (x 0))) :
    ∃ t ∈ Set.Ioo u v, DifferentiableAt ℝ g t := by
  have hg_lang : D.lang.IsDefinable₁On Set.univ g (Set.Ioo u v) :=
    ⟨OMinimalStructure.definable_lang_iff.mpr hg.definable_domain,
      OMinimalStructure.definable_lang_iff.mpr (hg.of_eq <| Set.ext fun _ ↦ by
        simp only [mem_ofPred_eq, Set.mem_graphOn, Set.mem_Ioo, Fin.init, Fin.castSucc_zero,
          Fin.last]
        tauto)⟩
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On huv hg_lang
  let c₀ : ℝ := c (0 : Fin (k + 1)).castSucc
  let c₁ : ℝ := c (0 : Fin (k + 1)).succ
  have hc₀₁ : c₀ < c₁ := hc_mono (Fin.castSucc_lt_succ (i := 0))
  have hc_sub : Set.Ioo c₀ c₁ ⊆ Set.Ioo u v := fun t ht ↦ by
    have h0 : u = c₀ := by simpa only [c₀, Fin.castSucc_zero] using hc0.symm
    have h1 : c₁ ≤ v := by
      rw [← hclast]; exact hc_mono.monotone (Fin.le_last _)
    exact ⟨h0.symm ▸ ht.1, ht.2.trans_le h1⟩
  have hfrom : ∀ h : ℝ → ℝ, MonotoneOn h (Set.Ioo c₀ c₁) →
      ∃ t ∈ Set.Ioo c₀ c₁, DifferentiableAt ℝ h t := fun h hm ↦ by
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo c₀ c₁ → DifferentiableAt ℝ h x :=
      hm.ae_differentiableWithinAt_of_mem.mono fun x hx hmem ↦
        (hx hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)
    by_contra hnone
    push Not at hnone
    rw [MeasureTheory.ae_iff] at hae
    have hzero : MeasureTheory.volume (Set.Ioo c₀ c₁) = 0 :=
      MeasureTheory.measure_mono_null (s := Set.Ioo c₀ c₁) (by
        intro x hx hd
        exact hnone x hx (hd hx)) hae
    rw [Real.volume_Ioo] at hzero
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc₀₁)).ne' hzero
  rcases (hcells 0).2 with ⟨C, hC⟩ | hmono | hanti
  · obtain ⟨t, ht, hd⟩ := hfrom g fun _ hx _ hy _ ↦ by rw [hC _ hx, hC _ hy]
    exact ⟨t, hc_sub ht, hd⟩
  · obtain ⟨t, ht, hd⟩ := hfrom g hmono.monotoneOn
    exact ⟨t, hc_sub ht, hd⟩
  · obtain ⟨t, ht, hd⟩ := hfrom (fun x ↦ -g x) fun _ hx _ hy hxy ↦
      neg_le_neg (hanti.antitoneOn hx hy hxy)
    exact ⟨t, hc_sub ht, by simpa using hd.neg⟩

/-- Single coordinate/component step for generic partial differentiability. -/
private lemma exists_openBox_partialDiff_single {D : OMinimalStructure} {n : ℕ}
    {a b : Fin n → ℝ} (hab : ∀ r, a r < b r) {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun (OpenBox a b) f) (i : Fin n) :
    ∃ a' b' : Fin n → ℝ, (∀ r, a r ≤ a' r ∧ a' r < b' r ∧ b' r ≤ b r) ∧
      ∀ x ∈ OpenBox a' b', DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i) := by
  let E := {x : Fin n → ℝ | x ∈ OpenBox a b ∧
    DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i)}
  have hE : D.IsDefinable E := OMinimalStructure.isDefinable_partialDiffAt hf i
  obtain ⟨a', b', hle, hcase⟩ := OMinimalStructure.exists_openBox_subset_or_disjoint hE hab
  refine ⟨a', b', hle, ?_⟩
  rcases hcase with hsub | hdisj
  · exact fun x hx ↦ (hsub hx).2
  · exfalso
    obtain ⟨x₀, hx₀⟩ := openBox_nonempty_iff.mpr fun r ↦ (hle r).2.1
    have hbox_sub : OpenBox a' b' ⊆ OpenBox a b :=
      openBox_subset_of_le (fun r ↦ (hle r).1) (fun r ↦ (hle r).2.2)
    have hU₁ : D.IsDefinable {z : Fin 1 → ℝ | a' i < z 0 ∧ z 0 < b' i} :=
      OMinimalStructure.isDef_and
        (OMinimalStructure.IsDefinable.const_lt_coord D (a' i) 0)
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 (b' i))
    have hmap : D.IsDefinableMap {z : Fin 1 → ℝ | a' i < z 0 ∧ z 0 < b' i}
        (fun z : Fin 1 → ℝ ↦ Function.update x₀ i (z 0)) := by
      refine OMinimalStructure.isDefinableMap_iff.mpr ⟨hU₁, fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        exact (OMinimalStructure.IsDefinableFun.proj hU₁ 0).congr fun _ _ ↦ by simp
      · exact (OMinimalStructure.IsDefinableFun.const hU₁ (x₀ j)).congr fun _ _ ↦ by
          simp [Function.update_of_ne hji]
    have hg_def : D.IsDefinableFun {z : Fin 1 → ℝ | a' i < z 0 ∧ z 0 < b' i}
        (fun z : Fin 1 → ℝ ↦ f (Function.update x₀ i (z 0))) :=
      hf.comp_map hmap fun z hz ↦ hbox_sub fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using ⟨hz.1, hz.2⟩
        · simpa only [Function.update_of_ne hji] using hx₀ j
    obtain ⟨t₀, ht₀, hd⟩ :=
      exists_differentiableAt_on_Ioo (hle i).2.1 (g := fun t ↦ f (Function.update x₀ i t)) hg_def
    have hupd_mem : Function.update x₀ i t₀ ∈ OpenBox a' b' := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using ⟨ht₀.1, ht₀.2⟩
      · simpa only [Function.update_of_ne hji] using hx₀ j
    have hupd_E : Function.update x₀ i t₀ ∈ E := by
      refine ⟨hbox_sub hupd_mem, ?_⟩
      simpa only [Function.update_self, Function.update_idem] using hd
    exact Set.disjoint_left.mp hdisj hupd_mem hupd_E

/-- **Generic Partial Differentiability**: every `D`-definable map `s : OpenBox a b → Fin N → ℝ`
is coordinatewise partially differentiable on some nonempty subbox `OpenBox a' b' ⊆ OpenBox a b`. -/
theorem OMinimalStructure.exists_openBox_partialDiff {D : OMinimalStructure} {n N : ℕ}
    {a b : Fin n → ℝ} (hab : ∀ r, a r < b r) {s : (Fin n → ℝ) → Fin N → ℝ}
    (hs : D.IsDefinableMap (OpenBox a b) s) :
    ∃ a' b' : Fin n → ℝ, (∀ r, a' r < b' r) ∧ OpenBox a' b' ⊆ OpenBox a b ∧
      ∀ (x : Fin n → ℝ), x ∈ OpenBox a' b' →
        ∀ (i : Fin n) (j : Fin N),
          DifferentiableAt ℝ (fun t : ℝ ↦ s (Function.update x i t) j) (x i) := by
  have hcomp : ∀ j : Fin N, D.IsDefinableFun (OpenBox a b) (fun x ↦ s x j) :=
    (OMinimalStructure.isDefinableMap_iff.mp hs).2
  have hind : ∀ (L : List (Fin n × Fin N)),
      ∃ a' b' : Fin n → ℝ, (∀ r, a' r < b' r) ∧ OpenBox a' b' ⊆ OpenBox a b ∧
        ∀ p ∈ L, ∀ x ∈ OpenBox a' b',
          DifferentiableAt ℝ (fun t : ℝ ↦ s (Function.update x p.1 t) p.2) (x p.1) := by
    intro L
    induction L with
    | nil => exact ⟨a, b, hab, Set.Subset.rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons p ps ih =>
      obtain ⟨a₁, b₁, hab₁, hsub₁, hps⟩ := ih
      have hfp : D.IsDefinableFun (OpenBox a₁ b₁) (fun x ↦ s x p.2) :=
        (hcomp p.2).mono (isDefinable_openBox D a₁ b₁) hsub₁
      obtain ⟨a₂, b₂, hle₂, hp₂⟩ := exists_openBox_partialDiff_single hab₁ hfp p.1
      have hsub₂₁ : OpenBox a₂ b₂ ⊆ OpenBox a₁ b₁ :=
        openBox_subset_of_le (fun r ↦ (hle₂ r).1) (fun r ↦ (hle₂ r).2.2)
      refine ⟨a₂, b₂, fun r ↦ (hle₂ r).2.1, hsub₂₁.trans hsub₁, fun q hq x hx ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp₂ x hx
      · exact hps q hq' x (hsub₂₁ hx)
  obtain ⟨a', b', hab', hsub', hall⟩ :=
    hind (List.product (List.finRange n) (List.finRange N))
  refine ⟨a', b', hab', hsub', fun x hx i j ↦ hall (i, j) ?_ x hx⟩
  exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩

/-! ### 3. Projection Dimension Calculus (`HasDimLe`) and Critical-Value Lemma -/

/-- A subset `X ⊆ Fin n → ℝ` has dimension at most `d` (`HasDimLe X d`) if every projection of `X`
onto `d + 1` distinct coordinates has empty interior. -/
def HasDimLe {n : ℕ} (X : Set (Fin n → ℝ)) (d : ℕ) : Prop :=
  ∀ σ : Fin (d + 1) → Fin n, Function.Injective σ →
    interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' X) = ∅

/-- Unfolding formula for `Real.HasDimLe`. -/
lemma hasDimLe_def {n : ℕ} (X : Set (Fin n → ℝ)) (d : ℕ) :
    HasDimLe X d ↔ ∀ σ : Fin (d + 1) → Fin n, Function.Injective σ →
      interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' X) = ∅ := Iff.rfl

/-- `HasDimLe` is downward-closed under set inclusion. -/
lemma HasDimLe.subset {n d : ℕ} {X Y : Set (Fin n → ℝ)} (hXY : X ⊆ Y) (hY : HasDimLe Y d) :
    HasDimLe X d := fun σ hσ ↦
  Set.eq_empty_of_subset (interior_mono (Set.image_mono hXY)) (hY σ hσ)

/-- `HasDimLe` is monotone in the dimension bound `d`. -/
lemma HasDimLe.mono {n d₁ d₂ : ℕ} {X : Set (Fin n → ℝ)} (hd : d₁ ≤ d₂) (hX : HasDimLe X d₁) :
    HasDimLe X d₂ := by
  intro σ hσ
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  let ι : Fin (d₁ + 1) → Fin (d₂ + 1) := Fin.castLE (Nat.succ_le_succ hd)
  have hι : Function.Injective ι := Fin.castLE_injective (Nat.succ_le_succ hd)
  have hbox_sub : OpenBox (a ∘ ι) (b ∘ ι) ⊆ (fun x : Fin n → ℝ ↦ x ∘ (σ ∘ ι)) '' X := by
    intro u hu
    let v : Fin (d₂ + 1) → ℝ := fun j ↦
      if h : j.val < d₁ + 1 then u ⟨j.val, h⟩ else (a j + b j) / 2
    have hv : v ∈ OpenBox a b := fun j ↦ by
      by_cases h : j.val < d₁ + 1
      · have hj : ι ⟨j.val, h⟩ = j := by ext; rfl
        simpa only [v, h, ↓reduceDIte, Function.comp_apply, hj] using hu ⟨j.val, h⟩
      · simp only [v, h, ↓reduceDIte]
        exact ⟨by linarith [hab j], by linarith [hab j]⟩
    obtain ⟨x, hxX, hxv⟩ := hsub hv
    refine ⟨x, hxX, funext fun k ↦ ?_⟩
    have hval := congrFun hxv (ι k)
    have hlt : (ι k).val < d₁ + 1 := k.isLt
    have hkeq : (⟨(ι k).val, hlt⟩ : Fin (d₁ + 1)) = k := by ext; rfl
    simpa only [Function.comp_apply, v, hlt, ↓reduceDIte, hkeq] using hval
  have hne₁ : (interior ((fun x : Fin n → ℝ ↦ x ∘ (σ ∘ ι)) '' X)).Nonempty :=
    nonempty_interior_iff_exists_openBox.mpr ⟨a ∘ ι, b ∘ ι, fun k ↦ hab (ι k), hbox_sub⟩
  rw [hX (σ ∘ ι) (hσ.comp hι)] at hne₁
  exact Set.not_nonempty_empty hne₁

/-- Every subset of `Fin n → ℝ` has `HasDimLe X d` whenever `n ≤ d`. -/
lemma HasDimLe.of_le_dim {n d : ℕ} (X : Set (Fin n → ℝ)) (hnd : n ≤ d) : HasDimLe X d := by
  intro σ hσ
  have hcard := Fintype.card_le_of_injective σ hσ
  simp only [Fintype.card_fin] at hcard
  omega

/-- The empty set has `HasDimLe ∅ d` for all `d`. -/
lemma HasDimLe.empty {n d : ℕ} : HasDimLe (∅ : Set (Fin n → ℝ)) d := fun _ _ ↦ by simp

/-- Every finite subset of `Fin n → ℝ` has `HasDimLe X 0`. -/
lemma HasDimLe.of_finite {n : ℕ} {X : Set (Fin n → ℝ)} (hX : X.Finite) : HasDimLe X 0 := by
  intro σ _
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  have hfin : (OpenBox a b).Finite := (hX.image _).subset hsub
  have hinf : (OpenBox a b).Infinite := by
    have hmap : Set.Ioo (a 0) (b 0) ⊆ (fun u : Fin 1 → ℝ ↦ u 0) '' OpenBox a b := fun t ht ↦
      ⟨![t], fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact ⟨ht.1, ht.2⟩, rfl⟩
    intro hf
    exact Set.Ioo_infinite (hab 0) ((hf.image _).subset hmap)
  exact hinf hfin

/-- Coordinate projection along any injective map `τ : Fin k → Fin n` preserves `HasDimLe`. -/
lemma HasDimLe.image_proj {n k d : ℕ} {X : Set (Fin n → ℝ)} (hX : HasDimLe X d)
    {τ : Fin k → Fin n} (hτ : Function.Injective τ) :
    HasDimLe ((fun x : Fin n → ℝ ↦ x ∘ τ) '' X) d := by
  intro σ hσ
  have heq : (fun y : Fin k → ℝ ↦ y ∘ σ) '' ((fun x : Fin n → ℝ ↦ x ∘ τ) '' X) =
      (fun x : Fin n → ℝ ↦ x ∘ (τ ∘ σ)) '' X := by
    ext u; simp [Set.mem_image, Function.comp_assoc]
  rw [heq]
  exact hX (τ ∘ σ) (hτ.comp hσ)

/-- Definability of coordinate image `(fun x ↦ x ∘ σ) '' X`. -/
lemma OMinimalStructure.isDefinable_image_coord {D : OMinimalStructure} {n k : ℕ}
    {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X) (σ : Fin k → Fin n) :
    D.IsDefinable ((fun x : Fin n → ℝ ↦ x ∘ σ) '' X) := by
  let R : Set (Fin (k + n) → ℝ) :=
    {z : Fin (k + n) → ℝ | (fun i : Fin n ↦ z (Fin.natAdd k i)) ∈ X ∧
      ∀ j : Fin k, z (Fin.castAdd n j) = z (Fin.natAdd k (σ j))}
  have hR : D.IsDefinable R :=
    OMinimalStructure.isDef_and
      (hX.preimage_coord (Fin.natAdd k))
      ((OMinimalStructure.isDef_iInter_fin (D := D) (k := k) (n := k + n)
        (F := fun j ↦ {z : Fin (k + n) → ℝ | z (Fin.castAdd n j) = z (Fin.natAdd k (σ j))})
        fun j ↦ OMinimalStructure.IsDefinable.eq_coord D (Fin.castAdd n j)
          (Fin.natAdd k (σ j))).of_eq (by ext z; simp))
  refine hR.exists_append.of_eq (Set.ext fun u ↦ ?_)
  simp only [R, mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hxX, hxeq⟩
    refine ⟨x, ?_, funext fun j ↦ ?_⟩
    · simpa only [Fin.append_right] using hxX
    · simpa only [Function.comp_apply, Fin.append_left, Fin.append_right] using (hxeq j).symm
  · rintro ⟨x, hxX, rfl⟩
    refine ⟨x, ?_, fun j ↦ ?_⟩
    · simpa only [Fin.append_right] using hxX
    · simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-- The union of two `D`-definable sets with `HasDimLe _ d` has `HasDimLe _ d`. -/
lemma OMinimalStructure.hasDimLe_union {D : OMinimalStructure} {n d : ℕ}
    {X Y : Set (Fin n → ℝ)} (hX : D.IsDefinable X) (hY : D.IsDefinable Y)
    (hdX : HasDimLe X d) (hdY : HasDimLe Y d) :
    HasDimLe (X ∪ Y) d := by
  intro σ hσ
  rw [Set.image_union]
  exact OMinimalStructure.empty_interior_union
    (OMinimalStructure.isDefinable_image_coord hX σ)
    (OMinimalStructure.isDefinable_image_coord hY σ) (hdX σ hσ) (hdY σ hσ)

/-- Finite union of `D`-definable sets with `HasDimLe _ d` has `HasDimLe _ d`. -/
lemma OMinimalStructure.hasDimLe_biUnion_finset {D : OMinimalStructure} {n d : ℕ}
    {ι : Type*} (s : Finset ι) {X : ι → Set (Fin n → ℝ)}
    (hdef : ∀ i ∈ s, D.IsDefinable (X i)) (hdim : ∀ i ∈ s, HasDimLe (X i) d) :
    HasDimLe (⋃ i ∈ s, X i) d := by
  classical
  have hdef_biUnion : ∀ (t : Finset ι), (∀ i ∈ t, D.IsDefinable (X i)) →
      D.IsDefinable (⋃ i ∈ t, X i) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using OMinimalStructure.IsDefinable.empty D n
    | @insert a t ha ih =>
      intro ht
      rw [Finset.set_biUnion_insert]
      exact (ht a (Finset.mem_insert_self a t)).union
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simpa using HasDimLe.empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact OMinimalStructure.hasDimLe_union
      (hdef a (Finset.mem_insert_self a s))
      (hdef_biUnion s fun i hi ↦ hdef i (Finset.mem_insert_of_mem hi))
      (hdim a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hdef i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hdim i (Finset.mem_insert_of_mem hi)))

/-- A `D`-definable set has `HasDimLe X 0` iff it is finite. -/
theorem OMinimalStructure.hasDimLe_zero_iff_finite {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X) :
    HasDimLe X 0 ↔ X.Finite := by
  refine ⟨fun h0 ↦ ?_, HasDimLe.of_finite⟩
  have hcoord : ∀ i : Fin n, ((fun x : Fin n → ℝ ↦ x i) '' X).Finite := by
    intro i
    let σ : Fin 1 → Fin n := fun _ ↦ i
    have hσ : Function.Injective σ := fun a b _ ↦ Subsingleton.elim a b
    have hdef : D.IsDefinable {z : Fin 1 → ℝ | z 0 ∈ (fun x : Fin n → ℝ ↦ x i) '' X} :=
      (OMinimalStructure.isDefinable_image_coord hX σ).of_eq (Set.ext fun z ↦ by
        simp only [mem_ofPred_eq, Set.mem_image]
        exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, by simpa [σ] using congrFun heq 0⟩,
          fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, funext fun j ↦ by
            obtain rfl : j = 0 := Subsingleton.elim j 0; exact heq⟩⟩)
    by_contra hinf
    obtain ⟨u, v, huv, hsub⟩ := OMinimalStructure.exists_Ioo_subset_of_infinite hdef hinf
    have hbox : OpenBox ![u] ![v] ⊆ (fun x : Fin n → ℝ ↦ x ∘ σ) '' X := fun z hz ↦ by
      have hz0 : z 0 ∈ Set.Ioo u v := ⟨(hz 0).1, (hz 0).2⟩
      obtain ⟨x, hx, hxi⟩ := hsub hz0
      exact ⟨x, hx, funext fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact hxi⟩
    have hne : (interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' X)).Nonempty :=
      nonempty_interior_iff_exists_openBox.mpr
        ⟨![u], ![v], fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact huv, hbox⟩
    rw [h0 σ hσ] at hne
    exact Set.not_nonempty_empty hne
  have hsub : X ⊆ Set.pi Set.univ (fun i : Fin n ↦ (fun x : Fin n → ℝ ↦ x i) '' X) :=
    fun x hx i _ ↦ ⟨x, hx, rfl⟩
  exact (Set.Finite.pi fun i ↦ hcoord i).subset hsub

/-- In `Fin (n + 1) → ℝ`, `HasDimLe X n` holds iff `interior X = ∅`. -/
theorem hasDimLe_pred_iff_empty_interior {n : ℕ} {X : Set (Fin (n + 1) → ℝ)} :
    HasDimLe X n ↔ interior X = ∅ := by
  constructor
  · intro h
    have heq : (fun x : Fin (n + 1) → ℝ ↦ x ∘ id) '' X = X := by ext x; simp
    rw [← heq]
    exact h id Function.injective_id
  · intro hemp σ hσ
    by_contra hne
    obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
      (Set.nonempty_iff_ne_empty.mpr hne)
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have hbox : OpenBox (a ∘ e.symm) (b ∘ e.symm) ⊆ X := by
      intro x hx
      have hxe : x ∘ σ ∈ OpenBox a b := fun i ↦ by
        have hi : e.symm (σ i) = i := e.symm_apply_apply i
        simpa only [Function.comp_apply, hi] using hx (σ i)
      obtain ⟨y, hyX, hyx⟩ := hsub hxe
      have heq : y = x := funext fun j ↦ by
        have hj := congrFun hyx (e.symm j)
        have hσj : σ (e.symm j) = j := e.apply_symm_apply j
        simpa only [Function.comp_apply, hσj] using hj
      rwa [← heq]
    have hneX : (interior X).Nonempty :=
      nonempty_interior_iff_exists_openBox.mpr ⟨a ∘ e.symm, b ∘ e.symm, fun j ↦ hab _, hbox⟩
    rw [hemp] at hneX
    exact Set.not_nonempty_empty hneX

/-- **Fiber Dimension Lemma**: if `X ⊆ Fin (n + 1) → ℝ` is `D`-definable with `HasDimLe X (d + 1)`,
then for any coordinate `i : Fin (n + 1)`, the locus of base points with infinite `i`-fiber has
`HasDimLe _ d`. -/
theorem OMinimalStructure.hasDimLe_infinite_fibers {D : OMinimalStructure} {n d : ℕ}
    {X : Set (Fin (n + 1) → ℝ)} (hX : D.IsDefinable X) (hdim : HasDimLe X (d + 1))
    (i : Fin (n + 1)) :
    HasDimLe {x : Fin n → ℝ | {y : ℝ | Fin.insertNth i y x ∈ X}.Infinite} d := by
  intro σ hσ
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  let σ' : Fin (d + 2) → Fin (n + 1) := Fin.snoc (i.succAbove ∘ σ) i
  have hσ'_inj : Function.Injective σ' := by
    intro r₁ r₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) r₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) r₂ <;>
      intro heq
    · rfl
    · simp only [σ', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at heq
      exact False.elim (Fin.succAbove_ne i (σ j₂) heq.symm)
    · simp only [σ', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at heq
      exact False.elim (Fin.succAbove_ne i (σ j₁) heq)
    · simp only [σ', Fin.snoc_castSucc, Function.comp_apply] at heq
      exact congrArg Fin.castSucc (hσ (Fin.succAbove_right_injective heq))
  let Y : Set (Fin (d + 2) → ℝ) := (fun z : Fin (n + 1) → ℝ ↦ z ∘ σ') '' X
  have hY : D.IsDefinable Y := OMinimalStructure.isDefinable_image_coord hX σ'
  let ι := {pq : ℚ × ℚ // pq.1 < pq.2}
  let E : ι → Set (Fin (d + 1) → ℝ) := fun pq ↦
    {u : Fin (d + 1) → ℝ | ∀ y : ℝ, ((pq.1.1 : ℝ) < y ∧ y < pq.1.2) → Fin.snoc u y ∈ Y}
  have hE_def : ∀ pq : ι, D.IsDefinable (E pq) := by
    rintro ⟨⟨p, q⟩, _⟩
    have hI : D.IsDefinable {w : Fin (d + 2) → ℝ |
        (p : ℝ) < w (Fin.last (d + 1)) ∧ w (Fin.last (d + 1)) < (q : ℝ)} :=
      OMinimalStructure.isDef_and
        (OMinimalStructure.IsDefinable.const_lt_coord D (p : ℝ) (Fin.last (d + 1)))
        (OMinimalStructure.IsDefinable.coord_lt_const D (Fin.last (d + 1)) (q : ℝ))
    have hSnoc : D.IsDefinable
        {w : Fin (d + 2) → ℝ | Fin.snoc (Fin.init w) (w (Fin.last (d + 1))) ∈ Y} :=
      hY.of_eq (by ext w; simp)
    exact OMinimalStructure.isDef_forall (OMinimalStructure.isDef_imp hI hSnoc)
  have hcov : OpenBox a b ⊆ ⋃ pq : ι, E pq := by
    intro u hu
    obtain ⟨x, hxInf, rfl⟩ := hsub hu
    have hsubY : {y : ℝ | Fin.insertNth i y x ∈ X} ⊆ {y : ℝ | Fin.snoc (x ∘ σ) y ∈ Y} := by
      intro y hy
      refine ⟨Fin.insertNth i y x, hy, funext fun r ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simp only [Function.comp_apply, σ', Fin.snoc_last, Fin.insertNth_apply_same]
      · simp only [Function.comp_apply, σ', Fin.snoc_castSucc, Fin.insertNth_apply_succAbove]
    have hinfY : {y : ℝ | Fin.snoc (x ∘ σ) y ∈ Y}.Infinite := hxInf.mono hsubY
    have hdefY : D.IsDefinable {z : Fin 1 → ℝ | z 0 ∈ {y : ℝ | Fin.snoc (x ∘ σ) y ∈ Y}} :=
      OMinimalStructure.isDef_fiber_const hY (x ∘ σ)
    obtain ⟨u₀, v₀, huv₀, hIoo⟩ := OMinimalStructure.exists_Ioo_subset_of_infinite hdefY hinfY
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn huv₀
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    refine Set.mem_iUnion.mpr ⟨⟨(p, q), Rat.cast_lt.mp hq1⟩, fun y hy ↦
      hIoo ⟨hp1.trans hy.1, hy.2.trans hq2⟩⟩
  obtain ⟨⟨⟨p, q⟩, hpq⟩, a', b', hab', _, hsubE⟩ :=
    OMinimalStructure.exists_openBox_subset_of_countable_cover hE_def hab hcov
  have hboxY : OpenBox (Fin.snoc a' (p : ℝ)) (Fin.snoc b' (q : ℝ)) ⊆ Y := by
    intro w hw
    have hinit : Fin.init w ∈ OpenBox a' b' := fun j ↦ by
      simpa only [Fin.init, Fin.snoc_castSucc] using hw j.castSucc
    have hlast : (p : ℝ) < w (Fin.last (d + 1)) ∧ w (Fin.last (d + 1)) < q := by
      simpa only [Fin.snoc_last] using hw (Fin.last (d + 1))
    have hmem := hsubE hinit (w (Fin.last (d + 1))) hlast
    simpa only [Fin.snoc_init_self] using hmem
  have hneY : (interior Y).Nonempty :=
    nonempty_interior_iff_exists_openBox.mpr
      ⟨Fin.snoc a' (p : ℝ), Fin.snoc b' (q : ℝ), fun r ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simpa only [Fin.snoc_last] using Rat.cast_lt.mpr hpq
        · simpa only [Fin.snoc_castSucc] using hab' j, hboxY⟩
  rw [hdim σ' hσ'_inj] at hneY
  exact Set.not_nonempty_empty hneY

/-- **Critical-Value Empty-Interior Lemma**: if `M ⊆ Fin (n + m) → ℝ` is `D`-definable and
annihilated by functions `h : Fin c → (Fin (n + m) → ℝ) → ℝ` that are differentiable at every
`z ∈ M` and satisfy that the coordinate projection `v ↦ v ∘ Fin.castAdd m` is NOT surjective on
`⋂ a, ker (fderiv ℝ (h a) z)` for every `z ∈ M`, then the projection of `M` to `Fin n → ℝ` has
empty interior. -/
theorem OMinimalStructure.empty_interior_proj_of_rank_lt {D : OMinimalStructure} {n m c : ℕ}
    {M : Set (Fin (n + m) → ℝ)} (hM : D.IsDefinable M)
    {h : Fin c → (Fin (n + m) → ℝ) → ℝ}
    (hdiff : ∀ a : Fin c, ∀ z ∈ M, DifferentiableAt ℝ (h a) z)
    (hzero : ∀ a : Fin c, ∀ z ∈ M, h a z = 0)
    (hrank : ∀ z ∈ M, ¬ Function.Surjective
      (fun v : {v : Fin (n + m) → ℝ // ∀ a : Fin c, fderiv ℝ (h a) z v = 0} ↦
        fun i : Fin n ↦ v.1 (Fin.castAdd m i))) :
    interior ((fun z : Fin (n + m) → ℝ ↦ fun i : Fin n ↦ z (Fin.castAdd m i)) '' M) = ∅ := by
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ := nonempty_interior_iff_exists_openBox.mp
    (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨s, hs_map, hs_wit⟩ := OMinimalStructure.exists_definableMap_skolem hM
  have hs_box : D.IsDefinableMap (OpenBox a b) s :=
    OMinimalStructure.isDefinableMap_iff.mpr ⟨isDefinable_openBox D a b, fun i ↦
      ((OMinimalStructure.isDefinableMap_iff.mp hs_map).2 i).mono (isDefinable_openBox D a b)
        fun _ _ ↦ Set.mem_univ _⟩
  obtain ⟨a', b', hab', hsub', hpd⟩ := OMinimalStructure.exists_openBox_partialDiff hab hs_box
  obtain ⟨x₀, hx₀⟩ := openBox_nonempty_iff.mpr hab'
  let S : (Fin n → ℝ) → Fin (n + m) → ℝ := fun x ↦ Fin.append x (s x)
  have hS_mem : ∀ x ∈ OpenBox a' b', S x ∈ M := fun x hx ↦ by
    obtain ⟨z, hzM, hzx⟩ := hsub (hsub' hx)
    refine hs_wit x ⟨fun j ↦ z (Fin.natAdd n j), ?_⟩
    have heq : Fin.append x (fun j ↦ z (Fin.natAdd n j)) = z := by
      ext r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simpa only [Fin.append_left] using (congrFun hzx i).symm
      · simp only [Fin.append_right]
    rwa [heq]
  have hS_pd : ∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ ↦ S (Function.update x₀ i t)) (x₀ i) := by
    intro i
    refine differentiableAt_pi.mpr fun r ↦ ?_
    refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) r
    · by_cases hki : k = i
      · subst hki
        exact differentiableAt_id.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [S, Fin.append_left])
      · exact (differentiableAt_const (x₀ k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [S, Fin.append_left, Function.update_of_ne hki])
    · exact (hpd x₀ hx₀ i j).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [S, Fin.append_right])
  let v : Fin n → Fin (n + m) → ℝ := fun i ↦
    deriv (fun t : ℝ ↦ S (Function.update x₀ i t)) (x₀ i)
  have hv_ker : ∀ (i : Fin n) (a : Fin c), fderiv ℝ (h a) (S x₀) (v i) = 0 := by
    intro i a
    have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ h a (S (Function.update x₀ i t)))
        (fderiv ℝ (h a) (S x₀) (v i)) (x₀ i) := by
      have h1 : HasFDerivAt (h a) (fderiv ℝ (h a) (S x₀)) (S (Function.update x₀ i (x₀ i))) := by
        simpa only [Function.update_eq_self] using (hdiff a (S x₀) (hS_mem x₀ hx₀)).hasFDerivAt
      exact h1.comp_hasDerivAt (x₀ i) (hS_pd i).hasDerivAt
    have hconst : (fun t : ℝ ↦ h a (S (Function.update x₀ i t))) =ᶠ[𝓝 (x₀ i)] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhds (hx₀ i).1 (hx₀ i).2] with t ht
      refine hzero a _ (hS_mem _ fun k ↦ ?_)
      by_cases hki : k = i
      · subst hki; simpa only [Function.update_self] using ⟨ht.1, ht.2⟩
      · simpa only [Function.update_of_ne hki] using hx₀ k
    exact hcomp_deriv.unique ((hasDerivAt_const (x₀ i) (0 : ℝ)).congr_of_eventuallyEq hconst)
  have hv_proj : ∀ (i k : Fin n), v i (Fin.castAdd m k) = if k = i then 1 else 0 := by
    intro i k
    have h1 : HasDerivAt (fun t : ℝ ↦ S (Function.update x₀ i t) (Fin.castAdd m k))
        (v i (Fin.castAdd m k)) (x₀ i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
        (Fin.castAdd m k)).hasFDerivAt.comp_hasDerivAt (x₀ i) (hS_pd i).hasDerivAt
    by_cases hki : k = i
    · subst hki
      have h2 : HasDerivAt (fun t : ℝ ↦ S (Function.update x₀ k t) (Fin.castAdd m k)) 1 (x₀ k) :=
        (hasDerivAt_id (x₀ k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [S, Fin.append_left])
      simpa only [↓reduceIte] using h1.unique h2
    · have h2 : HasDerivAt (fun t : ℝ ↦ S (Function.update x₀ i t) (Fin.castAdd m k)) 0 (x₀ i) :=
        (hasDerivAt_const (x₀ i) (x₀ k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [S, Fin.append_left, Function.update_of_ne hki])
      simpa only [hki, ↓reduceIte] using h1.unique h2
  refine hrank (S x₀) (hS_mem x₀ hx₀) fun w ↦ ?_
  refine ⟨⟨∑ i : Fin n, w i • v i, fun a ↦ ?_⟩, funext fun k ↦ ?_⟩
  · simp only [map_sum, map_smul, hv_ker, smul_zero, Finset.sum_const_zero]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_proj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### 4. Uniform Puiseux Leading-Exponent Bound for `ℝ_an` -/

/-- Any `D`-definable subset of `ℝ` contained in `ℚ` is finite. -/
theorem OMinimalStructure.finite_of_subset_ratCast {D : OMinimalStructure} {E : Set ℝ}
    (hE : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ E})
    (hQ : E ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    E.Finite := by
  by_contra hinf
  obtain ⟨u, v, huv, hsub⟩ := OMinimalStructure.exists_Ioo_subset_of_infinite hE hinf
  obtain ⟨r, hr_irr, hru, hrv⟩ := exists_irrational_btwn huv
  exact hr_irr (hQ (hsub ⟨hru, hrv⟩))

/-- Every non-eventually-zero Puiseux germ `g` at `0⁺` is eventually differentiable on `(0, δ)`
with logarithmic derivative `r * deriv g r / g r` converging to its rational leading exponent. -/
lemma IsPuiseuxAtZero.eventually_hasDerivAt_and_tendsto_logDeriv {g : ℝ → ℝ}
    (hg : IsPuiseuxAtZero g) (h0 : ¬ g =ᶠ[𝓝[>] 0] 0) :
    ∃ (q : ℚ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun r : ℝ ↦ g r / r ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, HasDerivAt g (deriv g r) r) ∧
      Tendsto (fun r : ℝ ↦ r * deriv g r / g r) (𝓝[>] 0) (𝓝 (q : ℝ)) := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with hz | ⟨p, hp, m, h, hh, hh0, hev⟩
  · exact absurd hz h0
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
  let q : ℚ := (m : ℚ) / (p : ℚ)
  let u : ℝ → ℝ := fun r ↦ r ^ ((p : ℝ)⁻¹)
  have hu_tend0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt u 0 :=
      Real.continuousAt_rpow_const 0 ((p : ℝ)⁻¹) (Or.inr hp_inv_pos.le)
    simpa only [u, Real.zero_rpow hp_inv_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend0
      (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ Real.rpow_pos_of_pos hr _)
  have hev_g : ∀ᶠ r : ℝ in 𝓝[>] 0, g r = (u r) ^ m * h (u r) := by
    filter_upwards [hu_tend.eventually hev, self_mem_nhdsWithin] with r hr hr0
    have hpow : (u r) ^ p = r := Real.rpow_inv_natCast_pow hr0.le hp.ne'
    simpa only [hpow] using hr
  have hq_lim : Tendsto (fun r : ℝ ↦ g r / r ^ (q : ℝ)) (𝓝[>] 0) (𝓝 (h 0)) := by
    have hcomp : Tendsto (fun r : ℝ ↦ h (u r)) (𝓝[>] 0) (𝓝 (h 0)) :=
      hh.continuousAt.tendsto.comp hu_tend0
    refine hcomp.congr' ?_
    filter_upwards [hev_g, self_mem_nhdsWithin] with r hr hr0
    have hzpow : (u r) ^ m = r ^ (q : ℝ) := by
      simp only [u, q]
      rw [← Real.rpow_intCast, ← Real.rpow_mul hr0.le]
      congr 1; push_cast; ring
    rw [hr, hzpow, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr0 _).ne']
  have hh_diff : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt h (deriv h t) t :=
    hh.eventually_analyticAt.mono fun t ht ↦ ht.differentiableAt.hasDerivAt
  have hh_ne : ∀ᶠ t : ℝ in 𝓝 0, h t ≠ 0 :=
    hh.continuousAt.eventually_ne hh0
  have hev_eq_nhds : ∀ᶠ r : ℝ in 𝓝[>] 0, g =ᶠ[𝓝 r] (fun s ↦ (u s) ^ m * h (u s)) := by
    obtain ⟨ε, hε, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_g
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    exact Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hIoo hs
  have hev_deriv : ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt g (((m : ℝ) * (u r) ^ (m - 1) * h (u r) + (u r) ^ m * deriv h (u r)) *
        ((p : ℝ)⁻¹ * r ^ ((p : ℝ)⁻¹ - 1))) r := by
    filter_upwards [hev_eq_nhds, hu_tend0.eventually hh_diff, self_mem_nhdsWithin]
      with r hloc hhd hr0
    have hu_pos : 0 < u r := Real.rpow_pos_of_pos hr0 _
    have hdu : HasDerivAt u ((p : ℝ)⁻¹ * r ^ ((p : ℝ)⁻¹ - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
    have hdm : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * (u r) ^ (m - 1)) (u r) :=
      hasDerivAt_zpow m (u r) (Or.inl hu_pos.ne')
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ m * h t)
        ((m : ℝ) * (u r) ^ (m - 1) * h (u r) + (u r) ^ m * deriv h (u r)) (u r) :=
      hdm.mul hhd
    exact (hprod.comp r hdu).congr_of_eventuallyEq hloc
  refine ⟨q, h 0, hh0, hq_lim, hev_deriv.mono fun r hr ↦ hr.differentiableAt.hasDerivAt, ?_⟩
  have hlim_rhs : Tendsto (fun r : ℝ ↦ (m : ℝ) / p + (u r / p) * deriv h (u r) / h (u r))
      (𝓝[>] 0) (𝓝 (q : ℝ)) := by
    have hterm2 : Tendsto (fun r : ℝ ↦ (u r / p) * deriv h (u r) / h (u r))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ u r / p) (𝓝[>] 0) (𝓝 (0 / p)) :=
        hu_tend0.div_const (p : ℝ)
      have h2 : Tendsto (fun r : ℝ ↦ deriv h (u r)) (𝓝[>] 0) (𝓝 (deriv h 0)) :=
        hh.deriv.continuousAt.tendsto.comp hu_tend0
      have h3 : Tendsto (fun r : ℝ ↦ h (u r)) (𝓝[>] 0) (𝓝 (h 0)) :=
        hh.continuousAt.tendsto.comp hu_tend0
      have h123 := (h1.mul h2).div h3 hh0
      have h0 : (0 / (p : ℝ)) * deriv h 0 / h 0 = 0 := by simp
      rw [h0] at h123
      exact h123
    have hq_eq : (q : ℝ) = (m : ℝ) / p + 0 := by simp [q]
    rw [hq_eq]
    exact tendsto_const_nhds.add hterm2
  refine hlim_rhs.congr' ?_
  filter_upwards [hev_g, hev_deriv, hu_tend0.eventually hh_ne, self_mem_nhdsWithin]
    with r hg_eq hdr hh_nz hr0
  have hu_pos : 0 < u r := Real.rpow_pos_of_pos hr0 _
  have hru : r * ((p : ℝ)⁻¹ * r ^ ((p : ℝ)⁻¹ - 1)) = u r / p := by
    have hpow : r * r ^ ((p : ℝ)⁻¹ - 1) = u r := by
      simpa only [u, Real.rpow_one, add_sub_cancel] using
        (Real.rpow_add hr0 1 ((p : ℝ)⁻¹ - 1)).symm
    calc r * ((p : ℝ)⁻¹ * r ^ ((p : ℝ)⁻¹ - 1))
        = (p : ℝ)⁻¹ * (r * r ^ ((p : ℝ)⁻¹ - 1)) := by ring
      _ = u r / p := by rw [hpow, div_eq_inv_mul]
  have hzm : (u r) ^ (m - 1) * u r = (u r) ^ m := by
    rw [zpow_sub_one₀ hu_pos.ne', mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hdr.deriv, hg_eq]
  have hzm_ne : (u r) ^ m ≠ 0 := (zpow_pos hu_pos m).ne'
  calc (m : ℝ) / p + u r / p * deriv h (u r) / h (u r)
      = ((m : ℝ) * (u r) ^ (m - 1) * h (u r) + (u r) ^ m * deriv h (u r)) * (u r / p) /
          ((u r) ^ m * h (u r)) := by
        field_simp [hpR, hh_nz, hzm_ne]
        rw [← hzm]; ring
    _ = r * (((m : ℝ) * (u r) ^ (m - 1) * h (u r) + (u r) ^ m * deriv h (u r)) *
          ((p : ℝ)⁻¹ * r ^ ((p : ℝ)⁻¹ - 1))) / ((u r) ^ m * h (u r)) := by
        rw [← hru]; ring

/-- **Uniform Puiseux Exponent Bound for `ℝ_an`-Definable Families**: for every `ℝ_an`-definable
parameter family `φ : U ⊆ ℝ^{n+1} → ℝ`, there exists `K₀ : ℕ` (independent of `x`) bounding the
rational leading exponent at `r = 0⁺` of every eventually-positive slice `r ↦ φ (Fin.snoc x r)`. -/
theorem exists_uniform_puiseux_exponent_bound_analytic {n : ℕ}
    {U : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hφ : analyticOMinimalStructure.IsDefinableFun U φ) :
    ∃ K₀ : ℕ, ∀ x : Fin n → ℝ,
      (∀ᶠ r : ℝ in 𝓝[>] 0, Fin.snoc x r ∈ U ∧ 0 < φ (Fin.snoc x r)) →
      ∃ (q : ℚ) (c : ℝ), (q : ℝ) ≤ K₀ ∧ 0 < c ∧
        Tendsto (fun r : ℝ ↦ φ (Fin.snoc x r) / r ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  classical
  let D := analyticOMinimalStructure
  have hU : D.IsDefinable U := hφ.definable_domain
  let φ₀ : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ if z ∈ U then φ z else 0
  have hφ₀ : D.IsDefinableFun Set.univ φ₀ := isDefFun_extend_zero hφ
  let E : Set ℝ := {e : ℝ | ∃ x : Fin n → ℝ,
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ r : ℝ, (0 < r ∧ r < δ₀) →
      Fin.snoc x r ∈ U ∧ 0 < φ₀ (Fin.snoc x r)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ r : ℝ, (0 < r ∧ r < δ₁) →
      ∃ d : ℝ,
        (∀ ε' : ℝ, 0 < ε' → ∃ δ' : ℝ, 0 < δ' ∧ ∀ r' : ℝ,
          (r' ≠ r ∧ r - δ' < r' ∧ r' < r + δ') →
          Fin.snoc x r' ∈ U ∧
          ((φ₀ (Fin.snoc x r') - φ₀ (Fin.snoc x r)) - d * (r' - r)) *
            ((φ₀ (Fin.snoc x r') - φ₀ (Fin.snoc x r)) - d * (r' - r)) ≤
          (ε' * (r' - r)) * (ε' * (r' - r))) ∧
        (r * d - e * φ₀ (Fin.snoc x r)) * (r * d - e * φ₀ (Fin.snoc x r)) ≤
          (ε * φ₀ (Fin.snoc x r)) * (ε * φ₀ (Fin.snoc x r)))}
  have hE_def : D.IsDefinable {z : Fin 1 → ℝ | z 0 ∈ E} := by
    have hx_map : D.IsDefinableMap Set.univ
        (fun w : Fin (1 + n) → ℝ ↦ fun i : Fin n ↦ w (Fin.natAdd 1 i)) :=
      OMinimalStructure.isDefinableMap_iff.mpr
        ⟨OMinimalStructure.IsDefinable.univ D (1 + n),
          fun i ↦ OMinimalStructure.isDef_fun_proj D (Fin.natAdd 1 i)⟩
    have h_x2 := OMinimalStructure.isDef_map_comp_init
      (OMinimalStructure.isDef_map_comp_init hx_map)
    have h_r2 := OMinimalStructure.isDef_fun_last D ((1 + n) + 1)
    have h_snoc2 := OMinimalStructure.isDef_map_snoc h_x2 h_r2
    have hP₁ := (OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
        (OMinimalStructure.isDef_fun_last D _)) <|
      (OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0) h_r2)
          (OMinimalStructure.isDef_fun_lt h_r2
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))) <|
        OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_preimage_map h_snoc2 hU)
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
            (hφ₀.comp_map h_snoc2 fun _ _ ↦ Set.mem_univ _))).forall_snoc).exists_snoc
    have h_x4 := OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
      OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx_map
    have h_e4 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init
        (OMinimalStructure.isDef_fun_proj D (0 : Fin (1 + n)))
    have h_eps4 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D (1 + n))
    have h_r4 := OMinimalStructure.isDef_fun_comp_init
      (OMinimalStructure.isDef_fun_last D ((1 + n) + 2))
    have h_d4 := OMinimalStructure.isDef_fun_last D ((1 + n) + 3)
    have h_snoc4 := OMinimalStructure.isDef_map_snoc h_x4 h_r4
    have h_φr4 := hφ₀.comp_map h_snoc4 fun _ _ ↦ Set.mem_univ _
    let hL4 := (h_r4.mul h_d4).sub (h_e4.mul h_φr4)
    let hR4 := h_eps4.mul h_φr4
    have hRatio := OMinimalStructure.isDef_fun_le (hL4.mul hL4) (hR4.mul hR4)
    have h_x7 := OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
      OMinimalStructure.isDef_map_comp_init h_x4
    have h_r7 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init h_r4
    have h_d7 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init h_d4
    have h_ep7 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init
      (OMinimalStructure.isDef_fun_last D ((1 + n) + 4))
    have h_dp7 := OMinimalStructure.isDef_fun_comp_init
      (OMinimalStructure.isDef_fun_last D ((1 + n) + 5))
    have h_rp7 := OMinimalStructure.isDef_fun_last D ((1 + n) + 6)
    have h_snoc7p := OMinimalStructure.isDef_map_snoc h_x7 h_rp7
    have h_φrp7 := hφ₀.comp_map h_snoc7p fun _ _ ↦ Set.mem_univ _
    have h_φr7 := OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
      OMinimalStructure.isDef_fun_comp_init h_φr4
    let hL7 := (h_φrp7.sub h_φr7).sub (h_d7.mul (h_rp7.sub h_r7))
    let hR7 := h_ep7.mul (h_rp7.sub h_r7)
    have hSlope := OMinimalStructure.isDef_imp
      (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_not (OMinimalStructure.isDef_fun_eq h_rp7 h_r7))
        (OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_fun_lt (h_r7.sub h_dp7) h_rp7)
          (OMinimalStructure.isDef_fun_lt h_rp7 (h_r7.add h_dp7))))
      (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_preimage_map h_snoc7p hU)
        (OMinimalStructure.isDef_fun_le (hL7.mul hL7) (hR7.mul hR7)))
    have hP₂ := (OMinimalStructure.isDef_imp
      (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
        (OMinimalStructure.isDef_fun_last D _)) <|
      (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        (OMinimalStructure.isDef_imp
          (OMinimalStructure.isDef_and
            (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
              (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_last D _)
              (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))) <|
          (OMinimalStructure.isDef_and
            ((OMinimalStructure.isDef_imp
              (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
                (OMinimalStructure.isDef_fun_last D _)) <|
              (OMinimalStructure.isDef_and
                (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
                  (OMinimalStructure.isDef_fun_last D _)) <|
                hSlope.forall_snoc).exists_snoc).forall_snoc)
            hRatio).exists_snoc).forall_snoc).exists_snoc).forall_snoc
    refine (hP₁.inter hP₂).exists_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [E, mem_ofPred_eq, mem_inter_iff, Function.comp_apply, Fin.init_snoc, Fin.snoc_last]
    refine exists_congr fun x ↦ ?_
    have h0 : Fin.append z x 0 = z 0 := by
      have hc : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := rfl
      rw [hc, Fin.append_left]
    have hx_eq : (fun i : Fin n ↦ Fin.append z x (Fin.natAdd 1 i)) = x :=
      funext fun i ↦ Fin.append_right z x i
    simp only [h0, hx_eq]
  have hslice_puis : ∀ (x : Fin n → ℝ) (δ₀ : ℝ), 0 < δ₀ →
      (∀ r : ℝ, (0 < r ∧ r < δ₀) → Fin.snoc x r ∈ U ∧ 0 < φ (Fin.snoc x r)) →
      IsPuiseuxAtZero (fun r ↦ φ (Fin.snoc x r)) ∧
      ¬ (fun r ↦ φ (Fin.snoc x r)) =ᶠ[𝓝[>] 0] 0 := by
    intro x δ₀ hδ₀ hpos
    have hdom : D.IsDefinable {z : Fin 1 → ℝ | 0 < z 0 ∧ z 0 < δ₀} :=
      OMinimalStructure.isDef_and
        (OMinimalStructure.IsDefinable.const_lt_coord D 0 0)
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 δ₀)
    have hmap : D.IsDefinableMap {z : Fin 1 → ℝ | 0 < z 0 ∧ z 0 < δ₀}
        (fun z : Fin 1 → ℝ ↦ Fin.snoc x (z 0)) := by
      refine OMinimalStructure.isDefinableMap_iff.mpr ⟨hdom, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact (OMinimalStructure.IsDefinableFun.proj hdom 0).congr fun _ _ ↦ by simp
      · exact (OMinimalStructure.IsDefinableFun.const hdom (x j)).congr fun _ _ ↦ by simp
    have hf1 : D.IsDefinableFun {z : Fin 1 → ℝ | 0 < z 0 ∧ z 0 < δ₀}
        (fun z : Fin 1 → ℝ ↦ φ (Fin.snoc x (z 0))) :=
      hφ.comp_map hmap fun z hz ↦ (hpos (z 0) hz).1
    refine ⟨isPuiseuxAtZero_of_isDefinableFun_analytic hδ₀ hf1, fun h0 ↦ ?_⟩
    obtain ⟨r, hr, hr0⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₀) h0).exists
    exact (hpos r hr).2.ne' hr0
  have hE_sub : E ⊆ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro e ⟨x, ⟨δ₀, hδ₀, hpos₀⟩, hlim⟩
    have hpos : ∀ r : ℝ, (0 < r ∧ r < δ₀) → Fin.snoc x r ∈ U ∧ 0 < φ (Fin.snoc x r) := by
      intro r hr
      obtain ⟨h1, h2⟩ := hpos₀ r hr
      exact ⟨h1, by simpa only [φ₀, h1, ↓reduceIte] using h2⟩
    obtain ⟨hpuis, hnz⟩ := hslice_puis x δ₀ hδ₀ hpos
    obtain ⟨q, _, _, _, hderiv_ev, hlog_tend⟩ :=
      hpuis.eventually_hasDerivAt_and_tendsto_logDeriv hnz
    refine ⟨q, ?_⟩
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁r⟩ := hlim (ε / 2) (half_pos hε)
    have hev_q : ∀ᶠ r : ℝ in 𝓝[>] 0,
        |r * deriv (fun s ↦ φ (Fin.snoc x s)) r / φ (Fin.snoc x r) - (q : ℝ)| < ε / 2 :=
      Metric.tendsto_nhds.mp hlog_tend (ε / 2) (half_pos hε)
    obtain ⟨r, ⟨⟨hr0, hr1⟩, hdr⟩, hq_close⟩ :=
      (Filter.Eventually.and (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)) hderiv_ev)
        hev_q).exists
    have hr_d0 : 0 < r ∧ r < δ₀ := ⟨hr0, hr1.trans_le (min_le_left _ _)⟩
    have hr_d1 : 0 < r ∧ r < δ₁ := ⟨hr0, hr1.trans_le (min_le_right _ _)⟩
    obtain ⟨d, hd_slope, hd_ratio⟩ := hδ₁r r hr_d1
    have hmemU : {s : ℝ | Fin.snoc x s ∈ U} ∈ 𝓝 r :=
      Filter.mem_of_superset (Ioo_mem_nhds hr_d0.1 hr_d0.2) fun s hs ↦ (hpos s hs).1
    have hd_has : HasDerivAt (fun s ↦ φ (Fin.snoc x s)) d r :=
      (hasDerivAt_iff_slope_sq hmemU).mpr fun ε' hε' ↦ by
        obtain ⟨δ', hδ', hδ'r⟩ := hd_slope ε' hε'
        refine ⟨δ', hδ', fun r' hr' ↦ ?_⟩
        obtain ⟨hr'U, hsq⟩ := hδ'r r' hr'
        have hrU : Fin.snoc x r ∈ U := (hpos r hr_d0).1
        refine ⟨hr'U, ?_⟩
        simpa only [φ₀, hrU, hr'U, ↓reduceIte, sq] using hsq
    have hd_eq : d = deriv (fun s ↦ φ (Fin.snoc x s)) r := hd_has.unique hdr
    have hφ_pos : 0 < φ (Fin.snoc x r) := (hpos r hr_d0).2
    have hratio : |r * d - e * φ (Fin.snoc x r)| ≤ ε / 2 * φ (Fin.snoc x r) := by
      have h1 : (r * d - e * φ (Fin.snoc x r)) ^ 2 ≤ (ε / 2 * φ (Fin.snoc x r)) ^ 2 := by
        simpa only [φ₀, (hpos r hr_d0).1, ↓reduceIte, sq] using hd_ratio
      simpa only [abs_mul, abs_of_pos (half_pos hε), abs_of_pos hφ_pos] using sq_le_sq.mp h1
    have he_close : |r * d / φ (Fin.snoc x r) - e| ≤ ε / 2 := by
      have hrew : r * d / φ (Fin.snoc x r) - e =
          (r * d - e * φ (Fin.snoc x r)) / φ (Fin.snoc x r) := by
        field_simp [hφ_pos.ne']
      rw [hrew, abs_div, abs_of_pos hφ_pos, div_le_iff₀ hφ_pos]
      exact hratio
    rw [hd_eq] at he_close
    have htri := abs_sub_le (q : ℝ) (r * deriv (fun s ↦ φ (Fin.snoc x s)) r / φ (Fin.snoc x r)) e
    rw [abs_sub_comm (q : ℝ) (r * deriv (fun s ↦ φ (Fin.snoc x s)) r / φ (Fin.snoc x r))] at htri
    linarith
  have hE_fin : E.Finite := OMinimalStructure.finite_of_subset_ratCast hE_def hE_sub
  obtain ⟨M, hM⟩ := hE_fin.bddAbove
  refine ⟨Nat.ceil (max M 0), fun x hx ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  obtain ⟨hpuis, hnz⟩ := hslice_puis x δ₀ hδ₀ fun r hr ↦ hpos hr
  obtain ⟨q, c, hc_ne, hlim_q, hderiv_ev, hlog_tend⟩ :=
    hpuis.eventually_hasDerivAt_and_tendsto_logDeriv hnz
  have hc_pos : 0 < c := by
    have hc_ge : 0 ≤ c := ge_of_tendsto hlim_q <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀) fun r hr ↦
        div_nonneg (hpos hr).2.le (Real.rpow_pos_of_pos hr.1 _).le
    exact lt_of_le_of_ne hc_ge hc_ne.symm
  have hq_mem : (q : ℝ) ∈ E := by
    refine ⟨x, ⟨δ₀, hδ₀, fun r hr ↦ ⟨(hpos hr).1, by
      simpa only [φ₀, (hpos hr).1, ↓reduceIte] using (hpos hr).2⟩⟩, fun ε hε ↦ ?_⟩
    have hev_all : ∀ᶠ r : ℝ in 𝓝[>] 0,
        r < δ₀ ∧ HasDerivAt (fun s ↦ φ (Fin.snoc x s)) (deriv (fun s ↦ φ (Fin.snoc x s)) r) r ∧
        |r * deriv (fun s ↦ φ (Fin.snoc x s)) r / φ (Fin.snoc x r) - (q : ℝ)| < ε :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₀)
        (Filter.Eventually.and hderiv_ev (Metric.tendsto_nhds.mp hlog_tend ε hε))).mono
        fun r ⟨hr, hd, hcl⟩ ↦ ⟨hr.2, hd, hcl⟩
    obtain ⟨δ₁, hδ₁, hIoo₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_all
    refine ⟨δ₁, hδ₁, fun r hr₁ ↦ ?_⟩
    obtain ⟨hr_lt, hdr, hcl⟩ := hIoo₁ hr₁
    have hr_d0 : 0 < r ∧ r < δ₀ := ⟨hr₁.1, hr_lt⟩
    have hφ_pos : 0 < φ (Fin.snoc x r) := (hpos hr_d0).2
    refine ⟨deriv (fun s ↦ φ (Fin.snoc x s)) r, fun ε' hε' ↦ ?_, ?_⟩
    · have hmemU : {s : ℝ | Fin.snoc x s ∈ U} ∈ 𝓝 r :=
        Filter.mem_of_superset (Ioo_mem_nhds hr_d0.1 hr_d0.2) fun s hs ↦ (hpos hs).1
      obtain ⟨δ', hδ', hδ'r⟩ := (hasDerivAt_iff_slope_sq hmemU).mp hdr ε' hε'
      refine ⟨δ', hδ', fun r' hr' ↦ ?_⟩
      obtain ⟨hr'U, hsq⟩ := hδ'r r' hr'
      change Fin.snoc x r' ∈ U at hr'U
      refine ⟨hr'U, ?_⟩
      simpa only [φ₀, (hpos hr_d0).1, hr'U, ↓reduceIte, sq] using hsq
    · have hrew : r * deriv (fun s ↦ φ (Fin.snoc x s)) r / φ (Fin.snoc x r) - (q : ℝ) =
          (r * deriv (fun s ↦ φ (Fin.snoc x s)) r - (q : ℝ) * φ (Fin.snoc x r)) /
            φ (Fin.snoc x r) := by field_simp [hφ_pos.ne']
      rw [hrew, abs_div, abs_of_pos hφ_pos, div_lt_iff₀ hφ_pos] at hcl
      have hsq : (r * deriv (fun s ↦ φ (Fin.snoc x s)) r - (q : ℝ) * φ (Fin.snoc x r)) ^ 2 ≤
          (ε * φ (Fin.snoc x r)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_mul, abs_of_pos hε, abs_of_pos hφ_pos]; exact hcl.le)
      simpa only [φ₀, (hpos hr_d0).1, ↓reduceIte, sq] using hsq
  exact ⟨q, c, ((hM hq_mem).trans (le_max_left M 0)).trans (Nat.le_ceil _), hc_pos, hlim_q⟩

/-- Corollary: if `φ (x, r)` has Puiseux exponent bound `K₀` and satisfies `φ (x, r) ≤ C * r^(K₀+1)`
eventually as `r → 0⁺`, then `φ (x, r)` cannot be eventually positive at `r = 0⁺`. -/
theorem not_eventually_pos_of_le_pow_succ {f : ℝ → ℝ} {K₀ : ℕ} {q : ℚ} {c C : ℝ}
    (hq : (q : ℝ) ≤ K₀) (hc : 0 < c)
    (hlim : Tendsto (fun r : ℝ ↦ f r / r ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c))
    (hle : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ≤ C * r ^ (K₀ + 1)) : False := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, c / 2 < f r / r ^ (q : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ (max C 1) * r < c / 2 := by
    have hlim0 : Tendsto (fun r : ℝ ↦ (max C 1) * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using
        (tendsto_const_nhds (x := max C 1)).mul
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
      hlim0.eventually (Iio_mem_nhds (half_pos hc))] with r hr0 hr1 hr2
    exact ⟨hr0, hr1.2, hr2⟩
  obtain ⟨r, hf_lo, ⟨hr0, hr1, hr2⟩, hf_hi⟩ := (h1.and (h2.and hle)).exists
  have hrq : 0 < r ^ (q : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hpow : r ^ (K₀ + 1) / r ^ (q : ℝ) ≤ r := by
    rw [← Real.rpow_natCast r (K₀ + 1), ← Real.rpow_sub hr0]
    have hexp : (1 : ℝ) ≤ ((K₀ + 1 : ℕ) : ℝ) - (q : ℝ) := by push_cast; linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hexp
  have hdiv : f r / r ^ (q : ℝ) ≤ (max C 1) * r := by
    calc f r / r ^ (q : ℝ)
        ≤ C * r ^ (K₀ + 1) / r ^ (q : ℝ) := div_le_div_of_nonneg_right hf_hi hrq.le
      _ = C * (r ^ (K₀ + 1) / r ^ (q : ℝ)) := by ring
      _ ≤ (max C 1) * (r ^ (K₀ + 1) / r ^ (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (div_nonneg (pow_nonneg hr0.le _) hrq.le)
      _ ≤ (max C 1) * r :=
          mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_right C 1))
  linarith

end Real
