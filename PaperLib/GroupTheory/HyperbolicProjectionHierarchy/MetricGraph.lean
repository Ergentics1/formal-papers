module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric
public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Unit-Edge Metric Graphs and Geodesic Blowups

Given a connected simple graph `Γ` on a vertex type `V : Type u`, this module constructs its
unit-edge metric realization `PaperLib.GroupTheory.MetricGraph Γ : Type u` by attaching isometric
unit intervals `[0, 1]` along the edges of `Γ`, establishes its geodesic metric structure and
nearest-vertex quasi-isometry, and proves geodesicity of BBF blowups over metric graphs.

## Main declarations

- `Metric.exists_isGeodesicSegment_of_dist_eq_add`,
  `Metric.isGeodesicSegment_comp_of_dist_le_of_dist_eq`
- `PaperLib.GroupTheory.MetricGraph`, `PaperLib.GroupTheory.MetricGraph.vertIncl`,
  `PaperLib.GroupTheory.MetricGraph.metricSpace`,
  `PaperLib.GroupTheory.MetricGraph.dist_vertIncl`,
  `PaperLib.GroupTheory.MetricGraph.edgeCurve`,
  `PaperLib.GroupTheory.MetricGraph.edgeCurve_zero`,
  `PaperLib.GroupTheory.MetricGraph.edgeCurve_one`,
  `PaperLib.GroupTheory.MetricGraph.edgeCurve_symm`,
  `PaperLib.GroupTheory.MetricGraph.dist_edgeCurve_eq`,
  `PaperLib.GroupTheory.MetricGraph.isGeodesicSegment_edgeCurve`
- `PaperLib.GroupTheory.MetricGraph.exists_anchor_vertDist`,
  `PaperLib.GroupTheory.MetricGraph.exists_vert_dist_le_half`,
  `PaperLib.GroupTheory.MetricGraph.toVert`,
  `PaperLib.GroupTheory.MetricGraph.dist_self_vertIncl_toVert_le`,
  `PaperLib.GroupTheory.MetricGraph.isQuasiIsometricEmbedding_toVert`,
  `PaperLib.GroupTheory.MetricGraph.isQuasiIsometricEmbedding_toVert_wordMetricSpace`,
  `PaperLib.GroupTheory.MetricGraph.isGeodesicSpace`,
  `PaperLib.GroupTheory.MetricGraph.nontrivial_top_fin_two`,
  `PaperLib.GroupTheory.MetricGraph.dist_vertIncl_top_fin_two`
- `Metric.QuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph`
-/

public section

open Set

/-! ### General Geodesic Concatenation Helpers -/

namespace Metric

/-- Concatenating two geodesic segments `γ₁` (from `x` to `y`) and `γ₂` (from `y` to `z`) along
a metric-collinear triple `dist x z = dist x y + dist y z` yields a geodesic segment from `x` to
`z`. -/
theorem exists_isGeodesicSegment_of_dist_eq_add {M : Type*} [MetricSpace M] {x y z : M}
    {γ₁ γ₂ : ℝ → M} (h₁ : TauCeti.IsGeodesicSegment γ₁ x y)
    (h₂ : TauCeti.IsGeodesicSegment γ₂ y z) (hcol : dist x z = dist x y + dist y z) :
    ∃ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x z := by
  by_cases hxy0 : dist x y = 0; · exact eq_of_dist_eq_zero hxy0 ▸ ⟨γ₂, h₂⟩
  by_cases hyz0 : dist y z = 0; · exact eq_of_dist_eq_zero hyz0 ▸ ⟨γ₁, h₁⟩
  have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy0)
  have hyz_pos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm hyz0)
  have hxz_pos : 0 < dist x z := by linarith
  let a : ℝ := dist x y / dist x z
  have ha0 : 0 < a := div_pos hxy_pos hxz_pos
  have ha1 : a < 1 := (div_lt_one hxz_pos).mpr (by linarith)
  have h1a : 0 < 1 - a := by linarith
  have ha_mul : a * dist x z = dist x y := div_mul_cancel₀ _ hxz_pos.ne'
  have h1a_mul : (1 - a) * dist x z = dist y z := by linear_combination -ha_mul + hcol
  let γ : ℝ → M := fun t ↦ if t ≤ a then γ₁ (t / a) else γ₂ ((t - a) / (1 - a))
  have hγR (u : ℝ) (hu : a ≤ u) : γ u = γ₂ ((u - a) / (1 - a)) := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp [γ, div_self ha0.ne', h₁.target, h₂.source]
    · simp [γ, not_le.mpr hlt]
  have hdistL {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ a) :
      dist (γ u) (γ v) = (v - u) * dist x z := by
    simp only [γ, huv.trans hva, hva, ↓reduceIte]
    rw [h₁.dist_eq _ ⟨div_nonneg hu ha0.le, (div_le_one ha0).mpr (huv.trans hva)⟩
      _ ⟨div_nonneg (hu.trans huv) ha0.le, (div_le_one ha0).mpr hva⟩,
      abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) ha0.le), ← ha_mul]
    field_simp [ha0.ne']
  have hdistR {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
      dist (γ u) (γ v) = (v - u) * dist x z := by
    rw [hγR u hau, hγR v (hau.trans huv), h₂.dist_eq _
      ⟨div_nonneg (sub_nonneg.mpr hau) h1a.le, (div_le_one h1a).mpr (by linarith)⟩ _
      ⟨div_nonneg (sub_nonneg.mpr (hau.trans huv)) h1a.le, (div_le_one h1a).mpr (by linarith)⟩,
      abs_sub_comm, ← sub_div, sub_sub_sub_cancel_right,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) h1a.le), ← h1a_mul]
    field_simp [h1a.ne']
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, ha0.le, h₁.source])
    (by simp [γ, not_le.mpr ha1, div_self h1a.ne', h₂.target]) fun s hs t ht hst ↦ ?_⟩
  by_cases hta : t ≤ a; · exact (hdistL hs.1 hst hta).le
  by_cases has : a ≤ s; · exact (hdistR has hst ht.2).le
  have htri := dist_triangle (γ s) (γ a) (γ t)
  rw [hdistL hs.1 (le_of_not_ge has) le_rfl, hdistR le_rfl (le_of_not_ge hta) ht.2] at htri
  linarith

/-- A $1$-Lipschitz map preserves any geodesic segment whose endpoint distance is preserved. -/
theorem isGeodesicSegment_comp_of_dist_le_of_dist_eq {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] {f : M → N}
    (hf : ∀ a b : M, dist (f a) (f b) ≤ dist a b) {x y : M} {γ : ℝ → M}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (heq : dist (f x) (f y) = dist x y) :
    TauCeti.IsGeodesicSegment (f ∘ γ) (f x) (f y) :=
  TauCeti.isGeodesicSegment_of_dist_le (by simp [hγ.source]) (by simp [hγ.target])
    fun s hs t ht hst ↦ by
      calc dist (f (γ s)) (f (γ t)) ≤ dist (γ s) (γ t) := hf _ _
        _ = |s - t| * dist x y := hγ.dist_eq s hs t ht
        _ = (t - s) * dist (f x) (f y) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), heq]

end Metric

/-! ### Unit-Edge Metric Graph Realization -/

namespace PaperLib.GroupTheory

section MetricGraphDef
open SimpleGraph
variable {V : Type*}

private abbrev GEdge (Γ : SimpleGraph V) : Type _ := {e : V × V // Γ.Adj e.1 e.2}

private def GEdge.rev {Γ : SimpleGraph V} (e : GEdge Γ) : GEdge Γ := ⟨(e.1.2, e.1.1), e.2.symm⟩

private lemma GEdge.rev_rev {Γ : SimpleGraph V} (e : GEdge Γ) : e.rev.rev = e := rfl

private lemma GEdge.rev_ne_self {Γ : SimpleGraph V} (e : GEdge Γ) : e.rev ≠ e :=
  fun h ↦ e.2.ne (congrArg (fun d : GEdge Γ ↦ d.1.1) h).symm

private abbrev GRawPoint (Γ : SimpleGraph V) : Type _ := V ⊕ (GEdge Γ × Icc (0 : ℝ) 1)

private inductive GRawStep (Γ : SimpleGraph V) : GRawPoint Γ → GRawPoint Γ → Prop
  | attachSrc (e : GEdge Γ) (t : Icc (0 : ℝ) 1) (ht : (t : ℝ) = 0) :
      GRawStep Γ (.inr (e, t)) (.inl e.1.1)
  | attachTgt (e : GEdge Γ) (t : Icc (0 : ℝ) 1) (ht : (t : ℝ) = 1) :
      GRawStep Γ (.inr (e, t)) (.inl e.1.2)
  | revEdge (e : GEdge Γ) (t s : Icc (0 : ℝ) 1) (hts : (s : ℝ) = 1 - (t : ℝ)) :
      GRawStep Γ (.inr (e, t)) (.inr (e.rev, s))

/-- The unit-edge metric graph realization of a simple graph `Γ : SimpleGraph V`, obtained by
attaching an isometric copy of `[0, 1]` along each edge of `Γ`. Lives in the same universe as
`V`. -/
def MetricGraph (Γ : SimpleGraph V) : Type _ := Quot (GRawStep Γ)

private def gMkRaw {Γ : SimpleGraph V} (x : GRawPoint Γ) : MetricGraph Γ := Quot.mk (GRawStep Γ) x

private lemma exists_gMkRaw {Γ : SimpleGraph V} (z : MetricGraph Γ) :
    ∃ r : GRawPoint Γ, gMkRaw r = z := Quot.inductionOn z fun r ↦ ⟨r, rfl⟩

/-- Canonical inclusion of vertices `V` into `PaperLib.GroupTheory.MetricGraph Γ`. -/
def MetricGraph.vertIncl {Γ : SimpleGraph V} (v : V) : MetricGraph Γ := gMkRaw (.inl v)

private def gAnchor {Γ : SimpleGraph V} (x : GRawPoint Γ) (a : Bool) : V × ℝ :=
  match x, a with
  | .inl v, _ => (v, 0)
  | .inr (e, t), false => (e.1.1, t)
  | .inr (e, t), true => (e.1.2, 1 - t)

private lemma gAnchor_snd_nonneg {Γ : SimpleGraph V} (x : GRawPoint Γ) (a : Bool) :
    0 ≤ (gAnchor x a).2 := by
  rcases x with _ | ⟨_, t⟩; · exact le_rfl
  cases a <;> [exact t.2.1; exact sub_nonneg.mpr t.2.2]

private lemma gDist_adj {Γ : SimpleGraph V} (e : GEdge Γ) : (Γ.dist e.1.1 e.1.2 : ℝ) = 1 := by
  exact_mod_cast (dist_eq_one_iff_adj (G := Γ)).mpr e.2

private lemma gDist_adj_symm {Γ : SimpleGraph V} (e : GEdge Γ) : (Γ.dist e.1.2 e.1.1 : ℝ) = 1 := by
  rw [dist_comm]; exact gDist_adj e

private lemma gDist_anchor_le {Γ : SimpleGraph V} (x : GRawPoint Γ) (a b : Bool) :
    (Γ.dist (gAnchor x a).1 (gAnchor x b).1 : ℝ) ≤ (gAnchor x a).2 + (gAnchor x b).2 := by
  rcases x with v | ⟨e, t⟩; · simp [gAnchor]
  cases a <;> cases b <;>
    simp only [gAnchor, dist_self, Nat.cast_zero, gDist_adj e, gDist_adj_symm e] <;>
    linarith [t.2.1, t.2.2]

private noncomputable def gBridgeBranch (Γ : SimpleGraph V) (x y : GRawPoint Γ)
    (a b : Bool) : ℝ :=
  (gAnchor x a).2 + (Γ.dist (gAnchor x a).1 (gAnchor y b).1 : ℝ) + (gAnchor y b).2

private noncomputable def gBridgeDist (Γ : SimpleGraph V) (x y : GRawPoint Γ) : ℝ :=
  min (min (gBridgeBranch Γ x y false false) (gBridgeBranch Γ x y false true))
      (min (gBridgeBranch Γ x y true false) (gBridgeBranch Γ x y true true))

private lemma gBridgeDist_le_branch {Γ : SimpleGraph V} (x y : GRawPoint Γ) (a b : Bool) :
    gBridgeDist Γ x y ≤ gBridgeBranch Γ x y a b := by
  cases a <;> cases b <;> first
    | exact (min_le_left _ _).trans (min_le_left _ _)
    | exact (min_le_left _ _).trans (min_le_right _ _)
    | exact (min_le_right _ _).trans (min_le_left _ _)
    | exact (min_le_right _ _).trans (min_le_right _ _)

private lemma exists_branch_eq_gBridgeDist {Γ : SimpleGraph V} (x y : GRawPoint Γ) :
    ∃ a b : Bool, gBridgeDist Γ x y = gBridgeBranch Γ x y a b := by
  rcases min_choice (min (gBridgeBranch Γ x y false false) (gBridgeBranch Γ x y false true))
      (min (gBridgeBranch Γ x y true false) (gBridgeBranch Γ x y true true)) with h1 | h2
  · rcases min_choice (gBridgeBranch Γ x y false false) (gBridgeBranch Γ x y false true) with
      h11 | h12 <;> [exact ⟨false, false, by rw [gBridgeDist, h1, h11]⟩;
      exact ⟨false, true, by rw [gBridgeDist, h1, h12]⟩]
  · rcases min_choice (gBridgeBranch Γ x y true false) (gBridgeBranch Γ x y true true) with
      h21 | h22 <;> [exact ⟨true, false, by rw [gBridgeDist, h2, h21]⟩;
      exact ⟨true, true, by rw [gBridgeDist, h2, h22]⟩]

private lemma le_gBridgeDist_iff {Γ : SimpleGraph V} {x y : GRawPoint Γ} {c : ℝ} :
    c ≤ gBridgeDist Γ x y ↔ ∀ a b : Bool, c ≤ gBridgeBranch Γ x y a b :=
  ⟨fun h a b ↦ h.trans (gBridgeDist_le_branch x y a b),
    fun h ↦ let ⟨a, b, hab⟩ := exists_branch_eq_gBridgeDist x y; hab ▸ h a b⟩

private lemma gBridgeDist_comm {Γ : SimpleGraph V} (x y : GRawPoint Γ) :
    gBridgeDist Γ x y = gBridgeDist Γ y x := by
  have hbr (a b : Bool) : gBridgeBranch Γ x y a b = gBridgeBranch Γ y x b a := by
    simp only [gBridgeBranch, SimpleGraph.dist_comm (u := (gAnchor x a).1)]; ring
  exact le_antisymm (le_gBridgeDist_iff.mpr fun a b ↦ hbr b a ▸ gBridgeDist_le_branch x y b a)
    (le_gBridgeDist_iff.mpr fun a b ↦ hbr a b ▸ gBridgeDist_le_branch y x b a)

private noncomputable def gRawDist (Γ : SimpleGraph V) (x y : GRawPoint Γ) : ℝ :=
  match x, y with
  | .inr (e₁, s), .inr (e₂, t) => by
      classical exact if e₁ = e₂ then |(s : ℝ) - (t : ℝ)|
        else if e₁ = e₂.rev then |(s : ℝ) - (1 - (t : ℝ))|
        else gBridgeDist Γ (.inr (e₁, s)) (.inr (e₂, t))
  | x, y => gBridgeDist Γ x y

private lemma gRawDist_comm {Γ : SimpleGraph V} (x y : GRawPoint Γ) :
    gRawDist Γ x y = gRawDist Γ y x := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact gBridgeDist_comm _ _
  classical simp only [gRawDist]
  by_cases h1 : e₁ = e₂; · subst h1; simp only [↓reduceIte]; exact abs_sub_comm _ _
  by_cases h2 : e₁ = e₂.rev
  · subst h2; simp only [e₂.rev_ne_self, Ne.symm e₂.rev_ne_self, GEdge.rev_rev, ↓reduceIte]
    congr 1; ring
  · have h2' : e₂ ≠ e₁.rev := fun h ↦ h2 (by rw [h, GEdge.rev_rev])
    simp only [h1, Ne.symm h1, h2, h2', ↓reduceIte]; exact gBridgeDist_comm _ _

private lemma gBridgeDist_rev_left {Γ : SimpleGraph V} (e : GEdge Γ) (t s : Icc (0 : ℝ) 1)
    (hts : (s : ℝ) = 1 - (t : ℝ)) (z : GRawPoint Γ) :
    gBridgeDist Γ (.inr (e, t)) z = gBridgeDist Γ (.inr (e.rev, s)) z := by
  have hbr (a b : Bool) :
      gBridgeBranch Γ (.inr (e.rev, s)) z a b = gBridgeBranch Γ (.inr (e, t)) z (!a) b := by
    cases a <;> simp [gBridgeBranch, gAnchor, GEdge.rev, hts]
  refine le_antisymm (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
    (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
  · rw [hbr a b]; exact gBridgeDist_le_branch _ z (!a) b
  · simpa [hbr (!a) b] using gBridgeDist_le_branch (.inr (e.rev, s)) z (!a) b

private lemma gRawDist_le_gBridgeDist {Γ : SimpleGraph V} (x y : GRawPoint Γ) :
    gRawDist Γ x y ≤ gBridgeDist Γ x y := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact le_rfl
  classical
  have hsame (d : GEdge Γ) (p q : Icc (0 : ℝ) 1) :
      |(p : ℝ) - (q : ℝ)| ≤ gBridgeDist Γ (.inr (d, p)) (.inr (d, q)) := by
    refine le_gBridgeDist_iff.mpr fun a b ↦ ?_
    cases a <;> cases b <;>
      simp only [gBridgeBranch, gAnchor, dist_self, Nat.cast_zero,
        gDist_adj d, gDist_adj_symm d] <;>
      exact abs_sub_le_iff.mpr ⟨by linarith [p.2.1, p.2.2, q.2.1, q.2.2],
        by linarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩
  simp only [gRawDist]; split_ifs with h1 h2
  · exact h1 ▸ hsame e₁ s t
  · subst h2
    let t' : Icc (0 : ℝ) 1 := ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
    rw [gBridgeDist_comm, gBridgeDist_rev_left e₂ t t' rfl, gBridgeDist_comm]
    exact hsame e₂.rev s t'
  · exact le_rfl

private lemma gRawDist_revEdge_left {Γ : SimpleGraph V} (e : GEdge Γ) (t s : Icc (0 : ℝ) 1)
    (hts : (s : ℝ) = 1 - (t : ℝ)) (z : GRawPoint Γ) :
    gRawDist Γ (.inr (e, t)) z = gRawDist Γ (.inr (e.rev, s)) z := by
  rcases z with w | ⟨e₂, u⟩; · exact gBridgeDist_rev_left e t s hts (.inl w)
  classical simp only [gRawDist]
  by_cases h1 : e = e₂
  · subst h1; simp only [e.rev_ne_self, ↓reduceIte, hts]; rw [← abs_neg]; congr 1; ring
  · by_cases h2 : e = e₂.rev
    · subst h2; simp only [e₂.rev_ne_self, GEdge.rev_rev, ↓reduceIte, hts]
      rw [← abs_neg]; congr 1; ring
    · have hne1 : e.rev ≠ e₂ := fun h ↦ h2 (by rw [← h, GEdge.rev_rev])
      have hne2 : e.rev ≠ e₂.rev := fun h ↦ h1 (by
        simpa [GEdge.rev_rev] using congrArg GEdge.rev h)
      simp only [h1, h2, hne1, hne2, ↓reduceIte]
      exact gBridgeDist_rev_left e t s hts (.inr (e₂, u))

private lemma gRawDist_attachSrc_left {Γ : SimpleGraph V} (hconn : Γ.Connected) (e : GEdge Γ)
    (t : Icc (0 : ℝ) 1) (ht : (t : ℝ) = 0) (z : GRawPoint Γ) :
    gRawDist Γ (.inr (e, t)) z = gRawDist Γ (.inl e.1.1) z := by
  have hbr_eq (y : GRawPoint Γ) :
      gBridgeDist Γ (.inr (e, t)) y = gBridgeDist Γ (.inl e.1.1) y := by
    refine le_antisymm (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
      (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [gBridgeBranch, gAnchor, ht] using gBridgeDist_le_branch (.inr (e, t)) y false b
    · cases a
      · simpa [gBridgeBranch, gAnchor, ht] using gBridgeDist_le_branch (.inl e.1.1) y false b
      · have htri : (Γ.dist e.1.1 (gAnchor y b).1 : ℝ) ≤
            (Γ.dist e.1.1 e.1.2 : ℝ) + (Γ.dist e.1.2 (gAnchor y b).1 : ℝ) := by
          exact_mod_cast hconn.dist_triangle (u := e.1.1) (v := e.1.2) (w := (gAnchor y b).1)
        rw [gDist_adj e] at htri
        have hbase := gBridgeDist_le_branch (.inl e.1.1) y false b
        change gBridgeDist Γ (.inl e.1.1) y ≤ 0 + (Γ.dist e.1.1 (gAnchor y b).1 : ℝ) +
          (gAnchor y b).2 at hbase
        change gBridgeDist Γ (.inl e.1.1) y ≤ (1 - (t : ℝ)) +
          (Γ.dist e.1.2 (gAnchor y b).1 : ℝ) + (gAnchor y b).2
        linarith [ht, htri, hbase]
  have hsrc (d : GEdge Γ) (v : Icc (0 : ℝ) 1) :
      gBridgeDist Γ (.inl d.1.1) (.inr (d, v)) = (v : ℝ) := by
    refine le_antisymm ?_ (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [gBridgeBranch, gAnchor] using
        gBridgeDist_le_branch (.inl d.1.1) (.inr (d, v)) false false
    · cases a <;> cases b <;>
        simp only [gBridgeBranch, gAnchor, dist_self, Nat.cast_zero, gDist_adj d] <;>
        linarith [v.2.2]
  rcases z with w | ⟨e₂, u⟩; · exact hbr_eq (.inl w)
  classical simp only [gRawDist]; split_ifs with h1 h2
  · subst h1; rw [ht, zero_sub, abs_neg, abs_of_nonneg u.2.1, hsrc e u]
  · subst h2
    let u' : Icc (0 : ℝ) 1 := ⟨1 - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩
    rw [ht, zero_sub, abs_neg, abs_of_nonneg u'.2.1, gBridgeDist_comm,
      gBridgeDist_rev_left e₂ u u' rfl, gBridgeDist_comm, hsrc e₂.rev u']
  · exact hbr_eq (.inr (e₂, u))

private lemma gRawDist_step_left {Γ : SimpleGraph V} (hconn : Γ.Connected) {a b : GRawPoint Γ}
    (hs : GRawStep Γ a b) (z : GRawPoint Γ) : gRawDist Γ a z = gRawDist Γ b z := by
  rcases hs with ⟨e, t, ht⟩ | ⟨e, t, ht⟩ | ⟨e, t, s, hts⟩
  · exact gRawDist_attachSrc_left hconn e t ht z
  · let z0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    exact (gRawDist_revEdge_left e t z0 (by simp [z0, ht]) z).trans
      (gRawDist_attachSrc_left hconn e.rev z0 rfl z)
  · exact gRawDist_revEdge_left e t s hts z

private lemma gRawDist_step_right {Γ : SimpleGraph V} (hconn : Γ.Connected) {a b : GRawPoint Γ}
    (hs : GRawStep Γ a b) (z : GRawPoint Γ) : gRawDist Γ z a = gRawDist Γ z b := by
  rw [gRawDist_comm z a, gRawDist_step_left hconn hs z, gRawDist_comm b z]

private noncomputable def gDistFun {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    MetricGraph Γ → MetricGraph Γ → ℝ :=
  Quot.lift (fun x ↦ Quot.lift (gRawDist Γ x) (fun _ _ hs ↦ gRawDist_step_right hconn hs x))
    (fun _ _ hs ↦ funext fun y ↦ Quot.inductionOn y fun z ↦ gRawDist_step_left hconn hs z)

private def GSameEdge {Γ : SimpleGraph V} : GRawPoint Γ → GRawPoint Γ → Prop
  | .inr (e₁, _), .inr (e₂, _) => e₁ = e₂ ∨ e₁ = e₂.rev
  | _, _ => False

private lemma gSameEdge_symm {Γ : SimpleGraph V} {x y : GRawPoint Γ} (h : GSameEdge x y) :
    GSameEdge y x := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> try exact h
  exact h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, GEdge.rev_rev]))

private lemma gSameEdge_trans {Γ : SimpleGraph V} {x y z : GRawPoint Γ}
    (hxy : GSameEdge x y) (hyz : GSameEdge y z) : GSameEdge x z := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> rcases z with _ | ⟨e₃, _⟩ <;>
    try exact False.elim hxy
  · exact False.elim hyz
  · rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;>
      simp [GSameEdge, GEdge.rev_rev]

private lemma gRawDist_eq_gBridgeDist_of_not_same {Γ : SimpleGraph V} {x y : GRawPoint Γ}
    (h : ¬ GSameEdge x y) : gRawDist Γ x y = gBridgeDist Γ x y := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try rfl
  classical simp [gRawDist, show e₁ ≠ e₂ from fun heq ↦ h (Or.inl heq),
    show e₁ ≠ e₂.rev from fun heq ↦ h (Or.inr heq)]

private lemma gBridgeDist_le_same_add_bridge {Γ : SimpleGraph V} {x y : GRawPoint Γ}
    (hxy : GSameEdge x y) (z : GRawPoint Γ) :
    gBridgeDist Γ x z ≤ gRawDist Γ x y + gBridgeDist Γ y z := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hxy
  obtain ⟨c, b, hyz⟩ := exists_branch_eq_gBridgeDist (.inr (e₂, t)) z; rw [hyz]; classical
  rcases hxy with rfl | rfl
  · simp only [gRawDist, ↓reduceIte]; have hbr := gBridgeDist_le_branch (.inr (e₁, s)) z c b
    cases c <;> simp only [gBridgeBranch, gAnchor] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (t : ℝ)), neg_le_abs ((s : ℝ) - (t : ℝ))]
  · simp only [gRawDist, e₂.rev_ne_self, ↓reduceIte]
    have hbr := gBridgeDist_le_branch (.inr (e₂.rev, s)) z (!c) b
    cases c <;> simp only [gBridgeBranch, gAnchor, GEdge.rev, Bool.not_false,
      Bool.not_true] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (1 - (t : ℝ))), neg_le_abs ((s : ℝ) - (1 - (t : ℝ)))]

private lemma gBridgeDist_triangle {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (x y z : GRawPoint Γ) :
    gBridgeDist Γ x z ≤ gBridgeDist Γ x y + gBridgeDist Γ y z := by
  obtain ⟨a, c₁, hxy⟩ := exists_branch_eq_gBridgeDist x y
  obtain ⟨c₂, b, hyz⟩ := exists_branch_eq_gBridgeDist y z; rw [hxy, hyz]
  have hmid := gDist_anchor_le y c₁ c₂
  have htri1 : (Γ.dist (gAnchor x a).1 (gAnchor z b).1 : ℝ) ≤
      (Γ.dist (gAnchor x a).1 (gAnchor y c₁).1 : ℝ) +
        (Γ.dist (gAnchor y c₁).1 (gAnchor z b).1 : ℝ) := by
    exact_mod_cast hconn.dist_triangle
  have htri2 : (Γ.dist (gAnchor y c₁).1 (gAnchor z b).1 : ℝ) ≤
      (Γ.dist (gAnchor y c₁).1 (gAnchor y c₂).1 : ℝ) +
        (Γ.dist (gAnchor y c₂).1 (gAnchor z b).1 : ℝ) := by
    exact_mod_cast hconn.dist_triangle
  have hbr := gBridgeDist_le_branch x z a b; simp only [gBridgeBranch] at hbr ⊢; linarith

private lemma gRawDist_triangle {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (x y z : GRawPoint Γ) :
    gRawDist Γ x z ≤ gRawDist Γ x y + gRawDist Γ y z := by
  by_cases hxy : GSameEdge x y <;> by_cases hyz : GSameEdge y z
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> rcases z with _ | ⟨e₃, u⟩ <;>
      try exact False.elim hxy
    · exact False.elim hyz
    · classical
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
      · simp only [gRawDist, ↓reduceIte]; exact abs_sub_le (s : ℝ) (t : ℝ) (u : ℝ)
      · simp only [gRawDist, e₃.rev_ne_self, ↓reduceIte]
        exact abs_sub_le (s : ℝ) (t : ℝ) (1 - u)
      · simp only [gRawDist, e₂.rev_ne_self, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (1 - (t : ℝ)) (1 - (u : ℝ))
        have heq : (1 - (t : ℝ)) - (1 - (u : ℝ)) = -((t : ℝ) - (u : ℝ)) := by ring
        rwa [heq, abs_neg] at htri
      · simp only [gRawDist, e₃.rev_ne_self, Ne.symm e₃.rev_ne_self, GEdge.rev_rev, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (1 - (t : ℝ)) (u : ℝ)
        have heq : (1 - (t : ℝ)) - (u : ℝ) = -((t : ℝ) - (1 - (u : ℝ))) := by ring
        rwa [heq, abs_neg] at htri
  · have hxz : ¬ GSameEdge x z := fun h ↦ hyz (gSameEdge_trans (gSameEdge_symm hxy) h)
    rw [gRawDist_eq_gBridgeDist_of_not_same hxz, gRawDist_eq_gBridgeDist_of_not_same hyz]
    exact gBridgeDist_le_same_add_bridge hxy z
  · have hxz : ¬ GSameEdge x z := fun h ↦ hxy (gSameEdge_trans h (gSameEdge_symm hyz))
    rw [gRawDist_comm x z, gRawDist_comm x y, gRawDist_comm y z,
      gRawDist_eq_gBridgeDist_of_not_same (mt gSameEdge_symm hxz),
      gRawDist_eq_gBridgeDist_of_not_same (mt gSameEdge_symm hxy)]
    exact (gBridgeDist_le_same_add_bridge (gSameEdge_symm hyz) x).trans_eq (add_comm _ _)
  · rw [gRawDist_eq_gBridgeDist_of_not_same hxy, gRawDist_eq_gBridgeDist_of_not_same hyz]
    exact (gRawDist_le_gBridgeDist x z).trans (gBridgeDist_triangle hconn x y z)

private lemma gRawDist_self {Γ : SimpleGraph V} (x : GRawPoint Γ) : gRawDist Γ x x = 0 := by
  rcases x with u | ⟨e, s⟩
  · refine le_antisymm ?_ (le_gBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [gRawDist, gBridgeBranch, gAnchor] using
        gBridgeDist_le_branch (Γ := Γ) (.inl u) (.inl u) false false
    · simp [gBridgeBranch, gAnchor]
  · classical simp [gRawDist]

private lemma gQuot_eq_anchor_of_snd_zero {Γ : SimpleGraph V} (x : GRawPoint Γ) (a : Bool)
    (ha : (gAnchor x a).2 = 0) :
    gMkRaw x = MetricGraph.vertIncl (gAnchor x a).1 := by
  rcases x with _ | ⟨e, t⟩; · rfl
  cases a
  · exact Quot.sound (GRawStep.attachSrc e t ha)
  · simp only [gAnchor] at ha; exact Quot.sound (GRawStep.attachTgt e t (by linarith))

private lemma gQuot_eq_of_gRawDist_eq_zero {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {x y : GRawPoint Γ} (hd : gRawDist Γ x y = 0) : gMkRaw x = gMkRaw y := by
  by_cases hsame : GSameEdge x y
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hsame
    classical
    rcases hsame with rfl | rfl
    · simp only [gRawDist, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd; rw [Subtype.ext hd]
    · simp only [gRawDist, e₂.rev_ne_self, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd
      exact (Quot.sound (GRawStep.revEdge e₂ t s hd)).symm
  · rw [gRawDist_eq_gBridgeDist_of_not_same hsame] at hd
    obtain ⟨a, b, hab⟩ := exists_branch_eq_gBridgeDist x y
    rw [hab] at hd; simp only [gBridgeBranch] at hd
    have hx0 := gAnchor_snd_nonneg x a; have hy0 := gAnchor_snd_nonneg y b
    have hd0 : (0 : ℝ) ≤ (Γ.dist (gAnchor x a).1 (gAnchor y b).1 : ℝ) := Nat.cast_nonneg _
    have heq : (gAnchor x a).1 = (gAnchor y b).1 :=
      hconn.dist_eq_zero_iff.mp (by exact_mod_cast (show (Γ.dist _ _ : ℝ) = 0 by linarith))
    rw [gQuot_eq_anchor_of_snd_zero x a (by linarith),
      gQuot_eq_anchor_of_snd_zero y b (by linarith), heq]

/-- Shortest-path `MetricSpace` structure on `PaperLib.GroupTheory.MetricGraph Γ` for any
connected simple graph `Γ`. -/
@[instance_reducible]
noncomputable def MetricGraph.metricSpace {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    MetricSpace (MetricGraph Γ) where
  dist := gDistFun hconn
  dist_self x := Quot.inductionOn x fun r ↦ gRawDist_self r
  dist_comm x y := Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦ gRawDist_comm r₁ r₂
  dist_triangle x y z := Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
    Quot.inductionOn z fun r₃ ↦ gRawDist_triangle hconn r₁ r₂ r₃
  eq_of_dist_eq_zero {x y} := Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
    gQuot_eq_of_gRawDist_eq_zero hconn

/-- Vertex inclusion `PaperLib.GroupTheory.MetricGraph.vertIncl` preserves graph distance
identically. -/
theorem MetricGraph.dist_vertIncl {Γ : SimpleGraph V} (hconn : Γ.Connected) (u v : V) :
    @Dist.dist _ (MetricGraph.metricSpace hconn).toDist
      (MetricGraph.vertIncl (Γ := Γ) u) (MetricGraph.vertIncl (Γ := Γ) v) =
      (Γ.dist u v : ℝ) := by
  change gRawDist Γ (.inl u) (.inl v) = (Γ.dist u v : ℝ)
  simp only [gRawDist, gBridgeDist, gBridgeBranch, gAnchor, zero_add, add_zero, min_self]

/-- Unit-interval edge curve along an edge `u ~ v` of `Γ` inside
`PaperLib.GroupTheory.MetricGraph Γ`. -/
noncomputable def MetricGraph.edgeCurve {Γ : SimpleGraph V} {u v : V} (hadj : Γ.Adj u v)
    (s : ℝ) : MetricGraph Γ :=
  gMkRaw (.inr (⟨(u, v), hadj⟩,
    ⟨max 0 (min 1 s), le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩))

private lemma gEdgeCurve_eq_mkRaw {Γ : SimpleGraph V} {u v : V} (hadj : Γ.Adj u v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    MetricGraph.edgeCurve hadj s = gMkRaw (.inr (⟨(u, v), hadj⟩, ⟨s, hs⟩)) := by
  have hs' : max 0 (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  simp only [MetricGraph.edgeCurve, hs']

/-- At parameter `0`, the unit-interval edge curve along `u ~ v` starts at `vertIncl u`. -/
@[simp] theorem MetricGraph.edgeCurve_zero {Γ : SimpleGraph V} {u v : V} (hadj : Γ.Adj u v) :
    MetricGraph.edgeCurve hadj 0 = MetricGraph.vertIncl u := by
  rw [gEdgeCurve_eq_mkRaw hadj (left_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (GRawStep.attachSrc _ _ rfl)

/-- At parameter `1`, the unit-interval edge curve along `u ~ v` ends at `vertIncl v`. -/
@[simp] theorem MetricGraph.edgeCurve_one {Γ : SimpleGraph V} {u v : V} (hadj : Γ.Adj u v) :
    MetricGraph.edgeCurve hadj 1 = MetricGraph.vertIncl v := by
  rw [gEdgeCurve_eq_mkRaw hadj (right_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (GRawStep.attachTgt _ _ rfl)

/-- Reversing the orientation of an edge `u ~ v` reparametrizes its edge curve by `s ↦ 1 - s` on
`[0, 1]`. -/
theorem MetricGraph.edgeCurve_symm {Γ : SimpleGraph V} {u v : V} (hadj : Γ.Adj u v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    MetricGraph.edgeCurve hadj.symm s = MetricGraph.edgeCurve hadj (1 - s) := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  rw [gEdgeCurve_eq_mkRaw hadj.symm hs, gEdgeCurve_eq_mkRaw hadj hs']
  exact Quot.sound (GRawStep.revEdge _ _ _ rfl)

/-- Along an attached unit edge curve, the metric distance between parameters `s, t ∈ [0, 1]`
equals `|s - t|`. -/
theorem MetricGraph.dist_edgeCurve_eq {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {u v : V} (hadj : Γ.Adj u v) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    @Dist.dist _ (MetricGraph.metricSpace hconn).toDist
      (MetricGraph.edgeCurve hadj s) (MetricGraph.edgeCurve hadj t) = |s - t| := by
  rw [gEdgeCurve_eq_mkRaw hadj hs, gEdgeCurve_eq_mkRaw hadj ht]
  change gRawDist Γ (.inr (⟨(u, v), hadj⟩, ⟨s, hs⟩)) (.inr (⟨(u, v), hadj⟩, ⟨t, ht⟩)) = |s - t|
  classical simp [gRawDist]

/-- Each unit-interval edge curve along `u ~ v` is a `TauCeti.IsGeodesicSegment` from
`vertIncl u` to `vertIncl v` in `PaperLib.GroupTheory.MetricGraph Γ`. -/
theorem MetricGraph.isGeodesicSegment_edgeCurve {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {u v : V} (hadj : Γ.Adj u v) :
    @TauCeti.IsGeodesicSegment (MetricGraph Γ) (MetricGraph.metricSpace hconn).toPseudoMetricSpace
      (MetricGraph.edgeCurve hadj) (MetricGraph.vertIncl u) (MetricGraph.vertIncl v) :=
  @TauCeti.isGeodesicSegment_of_dist_le (MetricGraph Γ)
    (MetricGraph.metricSpace hconn).toPseudoMetricSpace
    (MetricGraph.edgeCurve hadj) (MetricGraph.vertIncl u) (MetricGraph.vertIncl v)
    (MetricGraph.edgeCurve_zero hadj) (MetricGraph.edgeCurve_one hadj) fun s hs t ht hst ↦ by
      have hd1 : (Γ.dist u v : ℝ) = 1 := by
        exact_mod_cast (dist_eq_one_iff_adj (G := Γ)).mpr hadj
      rw [MetricGraph.dist_edgeCurve_eq hconn hadj hs ht, MetricGraph.dist_vertIncl hconn u v,
        hd1, mul_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Two-branch vertex distance formula for `PaperLib.GroupTheory.MetricGraph`: every point `z` has
two endpoint vertices `u₀, u₁` and a parameter `t ∈ [0, 1]` such that its distance to every vertex
`w` is `min (t + Γ.dist u₀ w) ((1 - t) + Γ.dist u₁ w)`. -/
theorem MetricGraph.exists_anchor_vertDist {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (z : MetricGraph Γ) :
    ∃ (u₀ u₁ : V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      ∀ w : V, @Dist.dist _ (MetricGraph.metricSpace hconn).toDist z (MetricGraph.vertIncl w) =
        min (t + (Γ.dist u₀ w : ℝ)) ((1 - t) + (Γ.dist u₁ w : ℝ)) := by
  obtain ⟨r, rfl⟩ := exists_gMkRaw z
  rcases r with v | ⟨e, s⟩
  · refine ⟨v, v, 0, left_mem_Icc.mpr zero_le_one, fun w ↦ ?_⟩
    rw [show gMkRaw (.inl v) = MetricGraph.vertIncl v from rfl,
      MetricGraph.dist_vertIncl hconn v w, zero_add, sub_zero, min_eq_left (by linarith)]
  · refine ⟨e.1.1, e.1.2, (s : ℝ), s.2, fun w ↦ ?_⟩
    change gRawDist Γ (.inr (e, s)) (.inl w) = _
    simp only [gRawDist, gBridgeDist, gBridgeBranch, gAnchor, add_zero, min_self]

/-- Every point of `PaperLib.GroupTheory.MetricGraph Γ` lies within distance `1 / 2` of some
vertex. -/
theorem MetricGraph.exists_vert_dist_le_half {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (z : MetricGraph Γ) :
    ∃ v : V, @Dist.dist _ (MetricGraph.metricSpace hconn).toDist z (MetricGraph.vertIncl v) ≤
      (1 : ℝ) / 2 := by
  obtain ⟨u₀, u₁, t, _, hdist⟩ := MetricGraph.exists_anchor_vertDist hconn z
  by_cases ht' : t ≤ (1 : ℝ) / 2
  · refine ⟨u₀, ?_⟩
    rw [hdist u₀]
    exact (min_le_left _ _).trans (by simp; linarith)
  · refine ⟨u₁, ?_⟩
    rw [hdist u₁]
    exact (min_le_right _ _).trans (by simp; linarith)

/-- Chosen nearest vertex of a point in `PaperLib.GroupTheory.MetricGraph Γ`
(at distance `≤ 1 / 2`). -/
noncomputable def MetricGraph.toVert {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (z : MetricGraph Γ) : V :=
  (MetricGraph.exists_vert_dist_le_half hconn z).choose

/-- Every point `z` of `PaperLib.GroupTheory.MetricGraph Γ` lies within distance `1 / 2` of its
chosen nearest vertex `MetricGraph.toVert hconn z`. -/
theorem MetricGraph.dist_self_vertIncl_toVert_le {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (z : MetricGraph Γ) :
    @Dist.dist _ (MetricGraph.metricSpace hconn).toDist z
      (MetricGraph.vertIncl (MetricGraph.toVert hconn z)) ≤ (1 : ℝ) / 2 :=
  (MetricGraph.exists_vert_dist_le_half hconn z).choose_spec

/-- The nearest-vertex retraction `PaperLib.GroupTheory.MetricGraph.toVert` is a
`(1, 1)`-quasi-isometric embedding into the vertex graph metric `hconn.metricSpace`. -/
theorem MetricGraph.isQuasiIsometricEmbedding_toVert {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    @Metric.IsQuasiIsometricEmbedding (MetricGraph Γ) V
      (MetricGraph.metricSpace hconn).toPseudoMetricSpace hconn.metricSpace.toPseudoMetricSpace
      1 1 (MetricGraph.toVert hconn) := by
  let _ : MetricSpace (MetricGraph Γ) := MetricGraph.metricSpace hconn
  let _ : MetricSpace V := hconn.metricSpace
  rw [Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨le_rfl, zero_le_one, fun z₁ z₂ ↦ ?_⟩
  have h1 := MetricGraph.dist_self_vertIncl_toVert_le hconn z₁
  have h2 := MetricGraph.dist_self_vertIncl_toVert_le hconn z₂
  have hvd : Dist.dist (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₁))
      (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₂)) =
      Dist.dist (MetricGraph.toVert hconn z₁) (MetricGraph.toVert hconn z₂) := by
    rw [MetricGraph.dist_vertIncl hconn]; rfl
  have htri1 := dist_triangle4 z₁ (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₁))
    (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₂)) z₂
  have htri2 := dist_triangle4 (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₁)) z₁ z₂
    (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₂))
  rw [_root_.dist_comm (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₂)) z₂] at htri1
  rw [_root_.dist_comm (MetricGraph.vertIncl (Γ := Γ) (MetricGraph.toVert hconn z₁)) z₁] at htri2
  rw [inv_one, one_mul]
  constructor <;> linarith

/-- For a Cayley graph `SimpleGraph.mulCayley S` (`Subgroup.closure S = ⊤`), `MetricGraph.toVert`
is a `(1, 1)`-quasi-isometric embedding into `Group.wordMetricSpace hS`. -/
theorem MetricGraph.isQuasiIsometricEmbedding_toVert_wordMetricSpace
    {G : Type*} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤) :
    @Metric.IsQuasiIsometricEmbedding (MetricGraph (SimpleGraph.mulCayley S)) G
      (MetricGraph.metricSpace (Group.connected_mulCayley hS)).toPseudoMetricSpace
      (Group.wordMetricSpace hS).toPseudoMetricSpace
      1 1 (MetricGraph.toVert (Group.connected_mulCayley hS)) := by
  rw [← Group.mulCayley_metricSpace_eq_wordMetricSpace hS]
  exact MetricGraph.isQuasiIsometricEmbedding_toVert (Group.connected_mulCayley hS)

private lemma exists_gGeodesic_to_anchor {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (r : GRawPoint Γ) (a : Bool) :
    ∃ γ : ℝ → MetricGraph Γ,
      @TauCeti.IsGeodesicSegment _ (MetricGraph.metricSpace hconn).toPseudoMetricSpace
        γ (gMkRaw r) (MetricGraph.vertIncl (gAnchor r a).1) ∧
      @Dist.dist _ (MetricGraph.metricSpace hconn).toDist
        (gMkRaw r) (MetricGraph.vertIncl (gAnchor r a).1) = (gAnchor r a).2 := by
  let _ : MetricSpace (MetricGraph Γ) := MetricGraph.metricSpace hconn
  rcases r with v | ⟨e, t⟩
  · exact ⟨fun _ ↦ MetricGraph.vertIncl v, TauCeti.isGeodesicSegment_const _, _root_.dist_self _⟩
  · have hmk : gMkRaw (.inr (e, t)) = MetricGraph.edgeCurve e.2 (t : ℝ) :=
      (gEdgeCurve_eq_mkRaw e.2 t.2).symm
    have hseg := MetricGraph.isGeodesicSegment_edgeCurve hconn e.2
    cases a
    · have hsub := hseg.comp_lineMap t.2 (left_mem_Icc.mpr zero_le_one)
      rw [← hmk, MetricGraph.edgeCurve_zero] at hsub
      refine ⟨_, hsub, ?_⟩
      dsimp only [gAnchor]
      rw [hmk, ← MetricGraph.edgeCurve_zero e.2,
        MetricGraph.dist_edgeCurve_eq hconn e.2 t.2 (left_mem_Icc.mpr zero_le_one),
        sub_zero, abs_of_nonneg t.2.1]
    · have hsub := hseg.comp_lineMap t.2 (right_mem_Icc.mpr zero_le_one)
      rw [← hmk, MetricGraph.edgeCurve_one] at hsub
      refine ⟨_, hsub, ?_⟩
      dsimp only [gAnchor]
      rw [hmk, ← MetricGraph.edgeCurve_one e.2,
        MetricGraph.dist_edgeCurve_eq hconn e.2 t.2 (right_mem_Icc.mpr zero_le_one),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]

private lemma exists_gGeodesic_vertIncl {Γ : SimpleGraph V} (hconn : Γ.Connected) (u v : V) :
    ∃ γ : ℝ → MetricGraph Γ,
      @TauCeti.IsGeodesicSegment _ (MetricGraph.metricSpace hconn).toPseudoMetricSpace
        γ (MetricGraph.vertIncl u) (MetricGraph.vertIncl v) := by
  let _ : MetricSpace (MetricGraph Γ) := MetricGraph.metricSpace hconn
  obtain ⟨w, hw⟩ := hconn.exists_isGeodesic u v
  induction w with
  | nil => exact ⟨_, TauCeti.isGeodesicSegment_const _⟩
  | @cons a b c hadj rest ih =>
    have hrest : rest.IsGeodesic :=
      hw.subwalk ⟨Walk.cons hadj Walk.nil, Walk.nil, by simp⟩
    obtain ⟨γ₂, hγ₂⟩ := ih hrest
    have hd1 : (Γ.dist a b : ℝ) = 1 := by
      exact_mod_cast (dist_eq_one_iff_adj (G := Γ)).mpr hadj
    have hcol : Dist.dist (MetricGraph.vertIncl (Γ := Γ) a) (MetricGraph.vertIncl (Γ := Γ) c) =
        Dist.dist (MetricGraph.vertIncl (Γ := Γ) a) (MetricGraph.vertIncl (Γ := Γ) b) +
          Dist.dist (MetricGraph.vertIncl (Γ := Γ) b) (MetricGraph.vertIncl (Γ := Γ) c) := by
      rw [MetricGraph.dist_vertIncl hconn, MetricGraph.dist_vertIncl hconn,
        MetricGraph.dist_vertIncl hconn, hd1, ← hw, ← hrest, Walk.length_cons,
        Nat.cast_add, Nat.cast_one, add_comm]
    exact Metric.exists_isGeodesicSegment_of_dist_eq_add
      (MetricGraph.isGeodesicSegment_edgeCurve hconn hadj) hγ₂ hcol

/-- Every unit-edge metric graph of a connected simple graph is a geodesic space. -/
theorem MetricGraph.isGeodesicSpace {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    @TauCeti.IsGeodesicSpace (MetricGraph Γ)
      (MetricGraph.metricSpace hconn).toPseudoMetricSpace := by
  let _ : MetricSpace (MetricGraph Γ) := MetricGraph.metricSpace hconn
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  obtain ⟨r₁, rfl⟩ := exists_gMkRaw z₁
  obtain ⟨r₂, rfl⟩ := exists_gMkRaw z₂
  by_cases hsame : GSameEdge r₁ r₂
  · rcases r₁ with _ | ⟨e₁, t₁⟩ <;> rcases r₂ with _ | ⟨e₂, t₂⟩ <;> try exact False.elim hsame
    rcases hsame with rfl | rfl
    · have hseg := (MetricGraph.isGeodesicSegment_edgeCurve hconn e₁.2).comp_lineMap t₁.2 t₂.2
      rw [gEdgeCurve_eq_mkRaw e₁.2 t₁.2, gEdgeCurve_eq_mkRaw e₁.2 t₂.2] at hseg
      exact ⟨_, hseg⟩
    · have ht₁' : 1 - (t₁ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr t₁.2.2, sub_le_self _ t₁.2.1⟩
      have hseg := (MetricGraph.isGeodesicSegment_edgeCurve hconn e₂.2).comp_lineMap ht₁' t₂.2
      rw [← MetricGraph.edgeCurve_symm e₂.2 t₁.2, gEdgeCurve_eq_mkRaw e₂.2.symm t₁.2,
        gEdgeCurve_eq_mkRaw e₂.2 t₂.2] at hseg
      exact ⟨_, hseg⟩
  · obtain ⟨a, b, hab⟩ := exists_branch_eq_gBridgeDist r₁ r₂
    obtain ⟨γ₁, hγ₁, hd₁⟩ := exists_gGeodesic_to_anchor hconn r₁ a
    obtain ⟨γ₂, hγ₂, hd₂⟩ := exists_gGeodesic_to_anchor hconn r₂ b
    obtain ⟨γm, hγm⟩ := exists_gGeodesic_vertIncl hconn (gAnchor r₁ a).1 (gAnchor r₂ b).1
    have htotal : Dist.dist (gMkRaw r₁) (gMkRaw r₂) =
        Dist.dist (gMkRaw r₁) (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₁ a).1) +
        Dist.dist (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₁ a).1)
          (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) +
        Dist.dist (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) (gMkRaw r₂) := by
      have hd₂' : Dist.dist (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) (gMkRaw r₂) =
          (gAnchor r₂ b).2 := by
        rw [_root_.dist_comm]; exact hd₂
      change gRawDist Γ r₁ r₂ = _
      rw [gRawDist_eq_gBridgeDist_of_not_same hsame, hab, gBridgeBranch, hd₁, hd₂',
        MetricGraph.dist_vertIncl hconn]
    have hcol1 : Dist.dist (gMkRaw r₁) (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) =
        Dist.dist (gMkRaw r₁) (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₁ a).1) +
        Dist.dist (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₁ a).1)
          (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) :=
      le_antisymm (_root_.dist_triangle _ _ _) (by
        linarith [_root_.dist_triangle (gMkRaw r₁)
          (MetricGraph.vertIncl (Γ := Γ) (gAnchor r₂ b).1) (gMkRaw r₂)])
    obtain ⟨γ₁₂, hγ₁₂⟩ := Metric.exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγm hcol1
    exact Metric.exists_isGeodesicSegment_of_dist_eq_add hγ₁₂ hγ₂.reverse (by linarith)

/-- On the complete graph on `Fin 2`, the embedded vertices `0` and `1` lie at distance `1` in
`PaperLib.GroupTheory.MetricGraph (⊤ : SimpleGraph (Fin 2))`. -/
theorem MetricGraph.dist_vertIncl_top_fin_two :
    @Dist.dist _ (MetricGraph.metricSpace
        (SimpleGraph.connected_top (V := Fin 2))).toDist
      (MetricGraph.vertIncl (Γ := (⊤ : SimpleGraph (Fin 2))) 0)
      (MetricGraph.vertIncl (Γ := (⊤ : SimpleGraph (Fin 2))) 1) = 1 := by
  rw [MetricGraph.dist_vertIncl (SimpleGraph.connected_top (V := Fin 2))]
  exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj (G := (⊤ : SimpleGraph (Fin 2)))).mpr (by decide)

/-- Non-vacuity witness: `PaperLib.GroupTheory.MetricGraph (⊤ : SimpleGraph (Fin 2))` is
nontrivial. -/
theorem MetricGraph.nontrivial_top_fin_two :
    Nontrivial (MetricGraph (⊤ : SimpleGraph (Fin 2))) :=
  ⟨⟨MetricGraph.vertIncl 0, MetricGraph.vertIncl 1, fun h ↦ by
    have hd := MetricGraph.dist_vertIncl_top_fin_two
    let _ : MetricSpace (MetricGraph (⊤ : SimpleGraph (Fin 2))) :=
      MetricGraph.metricSpace (SimpleGraph.connected_top (V := Fin 2))
    rw [h, _root_.dist_self] at hd
    norm_num at hd⟩⟩

end MetricGraphDef

end PaperLib.GroupTheory

/-! ### General Geodesicity of Blowups Over Metric-Graph Pieces -/

namespace Metric

section QuasiTreeGeodesic
open PaperLib.GroupTheory

private lemma mem_of_subset_finite_nat_shifts {T : Set ℝ} {d : ℝ}
    (hle : ∀ r ∈ T, d ≤ r) (happrox : ∀ ε > 0, ∃ r ∈ T, r < d + ε)
    {C : Finset ℝ} (hshift : ∀ r ∈ T, ∃ c ∈ C, ∃ n : ℕ, r = c + (n : ℝ)) :
    d ∈ T := by
  let S : Set ℝ := T ∩ Ico d (d + 1)
  have hSfin : S.Finite := by
    have hsub : S ⊆ ⋃ c ∈ (C : Set ℝ),
        {r : ℝ | d ≤ r ∧ r < d + 1 ∧ ∃ n : ℕ, r = c + (n : ℝ)} := by
      intro r ⟨hrT, hrd, hr1⟩
      obtain ⟨c, hcC, n, rfl⟩ := hshift r hrT
      exact mem_biUnion hcC ⟨hrd, hr1, n, rfl⟩
    refine (C.finite_toSet.biUnion fun c _ ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ ?_
    rcases hr₁ with ⟨h1d, h1u, n₁, rfl⟩
    rcases hr₂ with ⟨h2d, h2u, n₂, rfl⟩
    have hlt1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by linarith
    have hlt2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by linarith
    have hn1 : n₁ < n₂ + 1 := by exact_mod_cast hlt1
    have hn2 : n₂ < n₁ + 1 := by exact_mod_cast hlt2
    rw [show n₁ = n₂ by omega]
  obtain ⟨r₀, hr₀T, hr₀lt⟩ := happrox 1 zero_lt_one
  have hFne : hSfin.toFinset.Nonempty :=
    ⟨r₀, hSfin.mem_toFinset.mpr ⟨hr₀T, hle r₀ hr₀T, hr₀lt⟩⟩
  let m : ℝ := hSfin.toFinset.min' hFne
  have hmS : m ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ hFne)
  rcases eq_or_lt_of_le hmS.2.1 with hdm | hdm
  · exact hdm ▸ hmS.1
  · obtain ⟨r, hrT, hrlt⟩ := happrox (m - d) (sub_pos.mpr hdm)
    have hrF : r ∈ hSfin.toFinset :=
      hSfin.mem_toFinset.mpr ⟨hrT, hle r hrT, by linarith [hmS.2.2]⟩
    have hmle : m ≤ r := Finset.min'_le _ r hrF
    linarith

private lemma walkChain_cost_from_vert {ι : Type*} {V : ι → Type*} {Γ : ∀ i, SimpleGraph (V i)}
    (hconnΓ : ∀ i, (Γ i).Connected)
    {π : ∀ i, ι → Set (MetricGraph (Γ i))}
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = MetricGraph.vertIncl v)
    {K : ℝ} {L_nat : ℕ} {u v : Σ i, MetricGraph (Γ i)}
    (w : @QuasiTreeOfSpaces.WalkChain ι (fun i ↦ MetricGraph (Γ i))
      (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K u v)
    {v₀ : V u.1} (hu : u.2 = MetricGraph.vertIncl v₀) :
    ∃ (n : ℕ) (v_end : V v.1),
      @QuasiTreeOfSpaces.WalkChain.cost ι (fun i ↦ MetricGraph (Γ i))
        (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K (L_nat : ℝ) u v w =
        (n : ℝ) + @Dist.dist _ (MetricGraph.metricSpace (hconnΓ v.1)).toDist
          (MetricGraph.vertIncl v_end) v.2 := by
  let _ : ∀ i, MetricSpace (MetricGraph (Γ i)) :=
    fun i ↦ MetricGraph.metricSpace (hconnΓ i)
  induction w with
  | single p q =>
    refine ⟨0, v₀, ?_⟩
    simp only [QuasiTreeOfSpaces.WalkChain.cost_single, Nat.cast_zero, zero_add]
    exact congrArg (fun x ↦ dist x q) hu
  | @step i j p a ha hadj b hb v rest ih =>
    obtain ⟨v_a, hva⟩ := hπ_vert ha
    obtain ⟨v_b, hvb⟩ := hπ_vert hb
    obtain ⟨n', v_end, hrest⟩ := ih (v₀ := v_b) hvb
    refine ⟨(Γ i).dist v₀ v_a + L_nat + n', v_end, ?_⟩
    dsimp only at hu
    have hd : dist p a = ((Γ i).dist v₀ v_a : ℝ) := by
      rw [hu, hva]; exact MetricGraph.dist_vertIncl (hconnΓ i) v₀ v_a
    simp only [QuasiTreeOfSpaces.WalkChain.cost_step, hd, hrest, Nat.cast_add]
    ring

private lemma exists_min_walkChain_of_metricGraph {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected)
    {π : ∀ i, ι → Set (MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = MetricGraph.vertIncl v)
    {K : ℝ} (hconn : (@projectionGraph ι (fun i ↦ MetricGraph (Γ i))
      (fun i ↦ (MetricGraph.metricSpace (hconnΓ i)).toPseudoMetricSpace)
      π K).Connected)
    {L_nat : ℕ} (i j : ι) (p : MetricGraph (Γ i))
    (q : MetricGraph (Γ j)) :
    ∃ w : @QuasiTreeOfSpaces.WalkChain ι (fun k ↦ MetricGraph (Γ k))
        (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K ⟨i, p⟩ ⟨j, q⟩,
      @QuasiTreeOfSpaces.WalkChain.cost ι (fun k ↦ MetricGraph (Γ k))
        (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K (L_nat : ℝ) _ _ w =
        @Dist.dist _ (@instDistQuasiTreeOfSpaces ι (fun k ↦ MetricGraph (Γ k))
          (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K (L_nat : ℝ))
          (@QuasiTreeOfSpaces.pieceIncl ι (fun k ↦ MetricGraph (Γ k))
            (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K (L_nat : ℝ) i p)
          (@QuasiTreeOfSpaces.pieceIncl ι (fun k ↦ MetricGraph (Γ k))
            (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K (L_nat : ℝ) j q) := by
  classical
  let _ : ∀ k, MetricSpace (MetricGraph (Γ k)) :=
    fun k ↦ MetricGraph.metricSpace (hconnΓ k)
  let d : ℝ := dist (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i p)
    (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) j q)
  let T : Set ℝ := {r : ℝ | ∃ w : QuasiTreeOfSpaces.WalkChain π K ⟨i, p⟩ ⟨j, q⟩,
    w.cost (L_nat : ℝ) = r}
  obtain ⟨u₀, u₁, tp, _, hdp⟩ :=
    MetricGraph.exists_anchor_vertDist (hconnΓ i) p
  obtain ⟨w₀, w₁, tq, _, hdq⟩ :=
    MetricGraph.exists_anchor_vertDist (hconnΓ j) q
  let d₀ : ℝ := if h : i = j then dist (h ▸ p) q else 0
  let C : Finset ℝ := {d₀, tp + tq, tp + (1 - tq), (1 - tp) + tq, (1 - tp) + (1 - tq)}
  have hmem : d ∈ T := mem_of_subset_finite_nat_shifts (C := C)
    (fun r ⟨w, hr⟩ ↦
      hr ▸ QuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost (Nat.cast_nonneg _) w)
    (fun ε hε ↦ by
      obtain ⟨w, hw⟩ := QuasiTreeOfSpaces.exists_walkChain_cost_lt hπ_ne hconn
        (show d < d + ε by linarith)
      exact ⟨w.cost (L_nat : ℝ), ⟨w, rfl⟩, hw⟩)
    fun r ⟨w, hr⟩ ↦ by
      subst hr
      cases w with
      | single p' q' =>
        refine ⟨d₀, by simp [C], 0, ?_⟩
        simp [d₀]
      | @step _ j' _ a ha hadj b hb _ rest =>
        obtain ⟨v_a, hva⟩ := hπ_vert ha
        obtain ⟨v_b, hvb⟩ := hπ_vert hb
        obtain ⟨n, v_end, hrest⟩ :=
          walkChain_cost_from_vert hconnΓ hπ_vert (L_nat := L_nat) rest hvb
        let w' : QuasiTreeOfSpaces.WalkChain π K ⟨i, p⟩ ⟨j, q⟩ :=
          QuasiTreeOfSpaces.WalkChain.step
            (X := fun k ↦ MetricGraph (Γ k)) p ha hadj hb rest
        have hcost : w'.cost (L_nat : ℝ) =
            dist p (MetricGraph.vertIncl v_a) + ((L_nat + n : ℕ) : ℝ) +
            dist q (MetricGraph.vertIncl v_end) := by
          simp only [w', QuasiTreeOfSpaces.WalkChain.cost_step, hrest, hva, Nat.cast_add,
            dist_comm q (MetricGraph.vertIncl v_end)]
          ring
        change ∃ c ∈ C, ∃ m : ℕ, w'.cost (L_nat : ℝ) = c + (m : ℝ)
        rw [hcost, hdp v_a, hdq v_end]
        rcases min_choice (tp + ((Γ i).dist u₀ v_a : ℝ))
            ((1 - tp) + ((Γ i).dist u₁ v_a : ℝ)) with hp' | hp' <;>
          rcases min_choice (tq + ((Γ j).dist w₀ v_end : ℝ))
            ((1 - tq) + ((Γ j).dist w₁ v_end : ℝ)) with hq' | hq' <;>
          rw [hp', hq']
        · refine ⟨tp + tq, by simp [C],
            (Γ i).dist u₀ v_a + (L_nat + n) + (Γ j).dist w₀ v_end, ?_⟩
          push_cast; ring
        · refine ⟨tp + (1 - tq), by simp [C],
            (Γ i).dist u₀ v_a + (L_nat + n) + (Γ j).dist w₁ v_end, ?_⟩
          push_cast; ring
        · refine ⟨(1 - tp) + tq, by simp [C],
            (Γ i).dist u₁ v_a + (L_nat + n) + (Γ j).dist w₀ v_end, ?_⟩
          push_cast; ring
        · refine ⟨(1 - tp) + (1 - tq), by simp [C],
            (Γ i).dist u₁ v_a + (L_nat + n) + (Γ j).dist w₁ v_end, ?_⟩
          push_cast; ring
  exact hmem

private lemma exists_geodesic_of_min_walkChain {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected)
    {π : ∀ i, ι → Set (MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    {K : ℝ} (hconn : (@projectionGraph ι (fun i ↦ MetricGraph (Γ i))
      (fun i ↦ (MetricGraph.metricSpace (hconnΓ i)).toPseudoMetricSpace)
      π K).Connected)
    {L : ℝ} (hL : 0 < L) {u v : Σ i, MetricGraph (Γ i)}
    (w : @QuasiTreeOfSpaces.WalkChain ι (fun i ↦ MetricGraph (Γ i))
      (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K u v)
    (hw : @QuasiTreeOfSpaces.WalkChain.cost ι (fun i ↦ MetricGraph (Γ i))
        (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L u v w =
      @Dist.dist _ (@instDistQuasiTreeOfSpaces ι (fun i ↦ MetricGraph (Γ i))
        (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L)
        (@QuasiTreeOfSpaces.pieceIncl ι (fun i ↦ MetricGraph (Γ i))
          (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L u.1 u.2)
        (@QuasiTreeOfSpaces.pieceIncl ι (fun i ↦ MetricGraph (Γ i))
          (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L v.1 v.2)) :
    ∃ γ : ℝ → @QuasiTreeOfSpaces ι (fun i ↦ MetricGraph (Γ i))
        (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L,
      @TauCeti.IsGeodesicSegment _
        (@QuasiTreeOfSpaces.metricSpace ι (fun i ↦ MetricGraph (Γ i))
          (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π hπ_ne K hconn L
          hL).toPseudoMetricSpace
        γ (@QuasiTreeOfSpaces.pieceIncl ι (fun i ↦ MetricGraph (Γ i))
          (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L u.1 u.2)
        (@QuasiTreeOfSpaces.pieceIncl ι (fun i ↦ MetricGraph (Γ i))
          (fun i ↦ MetricGraph.metricSpace (hconnΓ i)) π K L v.1 v.2) := by
  let _ : ∀ k, MetricSpace (MetricGraph (Γ k)) :=
    fun k ↦ MetricGraph.metricSpace (hconnΓ k)
  let _ : MetricSpace (QuasiTreeOfSpaces π K L) := QuasiTreeOfSpaces.metricSpace hπ_ne hconn hL
  induction w with
  | @single i p q =>
    dsimp only at hw ⊢
    obtain ⟨γ, hγ⟩ :=
      (MetricGraph.isGeodesicSpace (hconnΓ i)).exists_isGeodesicSegment p q
    exact ⟨_, isGeodesicSegment_comp_of_dist_le_of_dist_eq
      (fun a b ↦ QuasiTreeOfSpaces.pieceIncl_dist_le (π := π) (K := K) hL.le i a b) hγ hw.symm⟩
  | @step i j p a ha hadj b hb v rest ih =>
    dsimp only at hw ⊢
    let z₀ := QuasiTreeOfSpaces.pieceIncl π K L i p
    let z₁ := QuasiTreeOfSpaces.pieceIncl π K L i a
    let z₂ := QuasiTreeOfSpaces.pieceIncl π K L j b
    let z₃ := QuasiTreeOfSpaces.pieceIncl π K L v.1 v.2
    have h01 : dist z₀ z₁ ≤ dist p a :=
      QuasiTreeOfSpaces.pieceIncl_dist_le (π := π) (K := K) hL.le i p a
    have h12 : dist z₁ z₂ = L :=
      QuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj (π := π) (K := K) hL.le hadj ha hb
    have h23 : dist z₂ z₃ ≤ rest.cost L :=
      QuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost hL.le rest
    have htri4 : dist z₀ z₃ ≤ dist z₀ z₁ + dist z₁ z₂ + dist z₂ z₃ :=
      dist_triangle4 z₀ z₁ z₂ z₃
    have hsum : dist z₀ z₃ = dist p a + L + rest.cost L := hw.symm
    have heq01 : dist z₀ z₁ = dist p a := by linarith
    have heq23 : rest.cost L = dist z₂ z₃ := by linarith
    have hcol02 : dist z₀ z₂ = dist z₀ z₁ + dist z₁ z₂ :=
      le_antisymm (dist_triangle z₀ z₁ z₂) (by linarith [dist_triangle z₀ z₂ z₃])
    have hcol03 : dist z₀ z₃ = dist z₀ z₂ + dist z₂ z₃ := by linarith
    obtain ⟨γ_in, hγ_in⟩ :=
      (MetricGraph.isGeodesicSpace (hconnΓ i)).exists_isGeodesicSegment p a
    have hγ₀₁ : TauCeti.IsGeodesicSegment (QuasiTreeOfSpaces.pieceIncl π K L i ∘ γ_in) z₀ z₁ :=
      isGeodesicSegment_comp_of_dist_le_of_dist_eq
        (fun x y ↦ QuasiTreeOfSpaces.pieceIncl_dist_le (π := π) (K := K) hL.le i x y) hγ_in heq01
    have hγ₁₂ : TauCeti.IsGeodesicSegment (QuasiTreeOfSpaces.edgeCurve L hadj ha hb) z₁ z₂ :=
      QuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ_ne hconn hL hadj ha hb
    obtain ⟨γ₂₃, hγ₂₃⟩ := ih heq23
    obtain ⟨γ₀₂, hγ₀₂⟩ := exists_isGeodesicSegment_of_dist_eq_add hγ₀₁ hγ₁₂ hcol02
    exact exists_isGeodesicSegment_of_dist_eq_add hγ₀₂ hγ₂₃ hcol03

/-- Every BBF blowup `Metric.QuasiTreeOfSpaces π K (L_nat : ℝ)` (`0 < L_nat`) whose pieces are
connected unit-edge metric graphs and whose projections land in vertices is a geodesic space
(`TauCeti.IsGeodesicSpace`). -/
theorem QuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected)
    {π : ∀ i, ι → Set (MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = MetricGraph.vertIncl v)
    {K : ℝ} (hconn : (@projectionGraph ι (fun i ↦ MetricGraph (Γ i))
      (fun i ↦ (MetricGraph.metricSpace (hconnΓ i)).toPseudoMetricSpace)
      π K).Connected)
    {L_nat : ℕ} (hL_pos : 0 < L_nat) :
    @TauCeti.IsGeodesicSpace
      (@QuasiTreeOfSpaces ι (fun k ↦ MetricGraph (Γ k))
        (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π K (L_nat : ℝ))
      (@QuasiTreeOfSpaces.metricSpace ι (fun k ↦ MetricGraph (Γ k))
        (fun k ↦ MetricGraph.metricSpace (hconnΓ k)) π hπ_ne K hconn (L_nat : ℝ)
        (Nat.cast_pos.mpr hL_pos)).toPseudoMetricSpace := by
  let _ : ∀ k, MetricSpace (MetricGraph (Γ k)) :=
    fun k ↦ MetricGraph.metricSpace (hconnΓ k)
  have hL : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hL_pos
  let _ : MetricSpace (QuasiTreeOfSpaces π K (L_nat : ℝ)) :=
    QuasiTreeOfSpaces.metricSpace hπ_ne hconn hL
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  rcases QuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq hπ_ne hconn hL z₁ z₂ with
    ⟨i, j, hadj, p, hp, q, hq, s, t, hs, ht, rfl, rfl⟩ |
    ⟨i₁, p₁, i₂, p₂, γ₁, γ₂, hγ₁, hγ₂, hdist⟩
  · exact ⟨_, (QuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ_ne hconn hL
      hadj hp hq).comp_lineMap hs ht⟩
  · obtain ⟨w, hw⟩ := exists_min_walkChain_of_metricGraph hconnΓ hπ_ne hπ_vert hconn
      (L_nat := L_nat) i₁ i₂ p₁ p₂
    obtain ⟨γm, hγm⟩ := exists_geodesic_of_min_walkChain hconnΓ hπ_ne hconn hL w hw
    have hcol1 : dist z₁ (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i₂ p₂) =
        dist z₁ (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i₁ p₁) +
        dist (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i₁ p₁)
          (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i₂ p₂) :=
      le_antisymm (dist_triangle _ _ _) (by
        linarith [dist_triangle z₁
          (QuasiTreeOfSpaces.pieceIncl π K (L_nat : ℝ) i₂ p₂) z₂])
    obtain ⟨γ₁₂, hγ₁₂⟩ := exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγm hcol1
    exact exists_isGeodesicSegment_of_dist_eq_add hγ₁₂ hγ₂ (by linarith)

end QuasiTreeGeodesic

end Metric
