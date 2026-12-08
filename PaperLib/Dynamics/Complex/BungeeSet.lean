module

public import PaperLib.Dynamics.Complex.ClassK
public import PaperLib.Dynamics.Complex.GreenFunction

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Nth
import PaperLib.Dynamics.Complex.ClassK.Classification
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Bungee Sets, Planar-to-Spherical Bridge, and Fatou Component Dichotomy

This module develops the planar dynamical partition of $\mathbb{C}$ into the filled Julia set
$K(f)$, the escaping set $I(f)$, and the bungee set $BU(f) := K(f)^c \cap I(f)^c$ for self-maps
$f : \mathbb{C} \to \mathbb{C}$, establishes complete invariance, continuous iterate invariance,
and affine conjugacy invariance, evaluates $BU$ on constant maps, all complex polynomials, and
the rational witness $z \mapsto (z^2)^{-1}$, bridges planar Fatou/Julia sets to spherical
Fatou/Julia sets on `OnePoint ℂ` via `TauCeti.hurwitz`, proves the Osborne--Sixsmith Fatou
component dichotomy and wandering-domain theorem for bungee sets, and establishes the compact
Fatou orbit-closure lemma for commuting entire maps.

## Main declarations

- `Dynamics.filledJuliaSet`, `Dynamics.escapingSet`, `Dynamics.bungeeSet`: the bounded-orbit,
  escaping, and bungee loci of $f : \mathbb{C} \to \mathbb{C}$, with `_def`, `_iff`,
  subsequential characterizations, pairwise disjointness, and planar partition.
- `Dynamics.preimage_filledJuliaSet_eq`, `Dynamics.preimage_escapingSet_eq`,
  `Dynamics.preimage_bungeeSet_eq`, `Dynamics.filledJuliaSet_iterate_of_continuous`,
  `Dynamics.escapingSet_iterate_of_continuous`, `Dynamics.bungeeSet_iterate_of_continuous`,
  `Dynamics.filledJuliaSet_affine_conj`, `Dynamics.escapingSet_affine_conj`,
  `Dynamics.bungeeSet_affine_conj`: complete invariance, iterate invariance, and affine conjugacy.
- `Dynamics.filledJuliaSet_const`, `Dynamics.escapingSet_const`, `Dynamics.bungeeSet_const`,
  `Dynamics.filledJuliaSet_polynomial_eval`, `Dynamics.bungeeSet_polynomial_eval`,
  `Dynamics.escapingSet_polynomial_eval`, `Dynamics.filledJuliaSet_pow`,
  `Dynamics.escapingSet_pow`, `Dynamics.bungeeSet_pow`, `Dynamics.bungeeSet_inv_sq`,
  `Dynamics.one_half_mem_bungeeSet_inv_sq`: base-case calculations (constants, complex polynomials,
  monomials $z \mapsto z^d$) and nontrivial bungee witness.
- `Dynamics.onePointSome_preimage_sphereFatouSet_eq`,
  `Dynamics.onePointSome_preimage_sphereJuliaSet_eq`: equivalence between planar Fatou/Julia sets
  and spherical Fatou/Julia sets relative to $\{\infty\}$.
- `Dynamics.IsWanderingDomain`, `Dynamics.IsOscillatoryWanderingDomain`,
  `Dynamics.subset_bungeeSet_of_inter_bungeeSet_nonempty`,
  `Dynamics.isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty`,
  `Dynamics.bungeeSet_subset_juliaSet_of_no_oscillatoryWanderingDomain`,
  `Dynamics.one_half_mem_fatouSet_inv_sq`, `Dynamics.not_isWanderingDomain_inv_sq`,
  `Dynamics.not_isOscillatoryWanderingDomain_inv_sq`: wandering and oscillatory wandering domains,
  the Osborne--Sixsmith Fatou-component dichotomy and wandering theorem, and period-2 non-wandering
  witness for $z \mapsto (z^2)^{-1}$.
- `Dynamics.exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet`,
  `Dynamics.filledJuliaSet_inter_subset_comp_of_closure_subset_fatouSet`: uniform local orbit
  boundedness on $\mathcal{F}(f) \cap K(f)$ and compact orbit-closure preservation for commuting
  maps.
-/

@[expose] public section

namespace Dynamics

open Filter Metric Polynomial Set Topology
open scoped OnePoint

/-! ### Planar Dynamical Partition -/

section Definitions

/-- The **filled Julia set** $K(f)$ of a planar map $f : \mathbb{C} \to \mathbb{C}$, consisting
of all points $z \in \mathbb{C}$ whose forward orbit $\{f^{[n]}(z) \mid n \in \mathbb{N}\}$ is
bounded in $\mathbb{C}$. -/
def filledJuliaSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z)}

/-- Definitional unfolding of `Dynamics.filledJuliaSet`. -/
theorem filledJuliaSet_def (f : ℂ → ℂ) :
    filledJuliaSet f = {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z)} := rfl

/-- Membership characterization for `Dynamics.filledJuliaSet`. -/
@[simp, grind =]
theorem mem_filledJuliaSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ filledJuliaSet f ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z) := Iff.rfl

/-- Norm-bound characterization of `Dynamics.filledJuliaSet`. -/
theorem mem_filledJuliaSet_iff_exists_norm_le {f : ℂ → ℂ} {z : ℂ} :
    z ∈ filledJuliaSet f ↔ ∃ R : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ R := by
  rw [mem_filledJuliaSet_iff, isBounded_iff_forall_norm_le]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun n ↦ hR _ ⟨n, rfl⟩⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, by rintro _ ⟨n, rfl⟩; exact hR n⟩⟩

/-- The **escaping set** $I(f)$ of a planar map $f : \mathbb{C} \to \mathbb{C}$, consisting of
all points $z \in \mathbb{C}$ whose forward iterates $f^{[n]}(z)$ tend to infinity along the
cobounded filter. -/
def escapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ)}

/-- Definitional unfolding of `Dynamics.escapingSet`. -/
theorem escapingSet_def (f : ℂ → ℂ) :
    escapingSet f = {z : ℂ | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ)} := rfl

/-- Membership characterization for `Dynamics.escapingSet`. -/
@[simp, grind =]
theorem mem_escapingSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ escapingSet f ↔ Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ) := Iff.rfl

/-- Norm divergence characterization of `Dynamics.escapingSet`. -/
theorem mem_escapingSet_iff_tendsto_norm_atTop {f : ℂ → ℂ} {z : ℂ} :
    z ∈ escapingSet f ↔ Tendsto (fun n : ℕ ↦ ‖f^[n] z‖) atTop atTop :=
  tendsto_norm_atTop_iff_cobounded.symm

/-- The **bungee set** $BU(f) := K(f)^c \cap I(f)^c$ of $f : \mathbb{C} \to \mathbb{C}$,
consisting of points whose forward orbits are neither bounded nor escaping to infinity. -/
def bungeeSet (f : ℂ → ℂ) : Set ℂ := (filledJuliaSet f)ᶜ ∩ (escapingSet f)ᶜ

/-- Definitional unfolding of `Dynamics.bungeeSet`. -/
theorem bungeeSet_def (f : ℂ → ℂ) :
    bungeeSet f = (filledJuliaSet f)ᶜ ∩ (escapingSet f)ᶜ := rfl

/-- Membership characterization for `Dynamics.bungeeSet`. -/
@[simp, grind =]
theorem mem_bungeeSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔ z ∉ filledJuliaSet f ∧ z ∉ escapingSet f := Iff.rfl

/-- The bungee set equals the complement of $I(f) \cup K(f)$. -/
theorem bungeeSet_eq_compl_union (f : ℂ → ℂ) :
    bungeeSet f = (escapingSet f ∪ filledJuliaSet f)ᶜ := by
  rw [bungeeSet_def, compl_union, inter_comm]

/-- **Subsequential characterization of the bungee set**: $z \in BU(f)$ if and only if $z$ has
both a bounded subsequence of iterates and a subsequence escaping to infinity. -/
theorem mem_bungeeSet_iff_exists_subseq {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔
      (∃ R : ℝ, ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k, ‖f^[m k] z‖ ≤ R) ∧
      (∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k ↦ ‖f^[n k] z‖) atTop atTop) := by
  rw [mem_bungeeSet_iff]
  constructor
  · rintro ⟨hzK, hzI⟩
    refine ⟨?_, ?_⟩
    · simp only [mem_escapingSet_iff_tendsto_norm_atTop, Filter.tendsto_atTop,
        eventually_atTop] at hzI
      push Not at hzI; obtain ⟨R, hR⟩ := hzI
      have hinf : {j : ℕ | ‖f^[j] z‖ ≤ R}.Infinite :=
        Set.infinite_iff_exists_gt.mpr fun N ↦
          let ⟨j, hjN, hjR⟩ := hR (N + 1); ⟨j, hjR.le, Nat.lt_of_succ_le hjN⟩
      exact ⟨R, Nat.nth (fun j ↦ ‖f^[j] z‖ ≤ R), Nat.nth_strictMono hinf,
        fun k ↦ Nat.nth_mem_of_infinite hinf k⟩
    · rw [mem_filledJuliaSet_iff_exists_norm_le] at hzK; push Not at hzK
      have hstep : ∀ M : ℕ, ∀ C : ℝ, ∃ j : ℕ, M < j ∧ C < ‖f^[j] z‖ := fun M C ↦ by
        by_contra hnone; push Not at hnone
        let B : ℝ := max C (Finset.sup' (Finset.range (M + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩ fun j ↦ ‖f^[j] z‖)
        obtain ⟨j, hj⟩ := hzK B
        have hj_le : ‖f^[j] z‖ ≤ B := by
          rcases le_or_gt j M with hjM | hjM
          · exact (Finset.le_sup' (fun i ↦ ‖f^[i] z‖)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hjM))).trans (le_max_right _ _)
          · exact (hnone j hjM).trans (le_max_left _ _)
        exact hj.not_ge hj_le
      choose next hnext using hstep
      let g : ℕ → ℕ := Nat.rec 0 fun k prev ↦ next prev (k : ℝ)
      let n : ℕ → ℕ := fun k ↦ g (k + 1)
      exact ⟨n, strictMono_nat_of_lt_succ fun k ↦ (hnext (g (k + 1)) (k + 1 : ℕ)).1,
        tendsto_atTop_mono (fun k ↦ (hnext (g k) (k : ℝ)).2.le) tendsto_natCast_atTop_atTop⟩
  · rintro ⟨⟨R, m, hm, hm_le⟩, ⟨n, _, hn_top⟩⟩
    refine ⟨fun hzK ↦ ?_, fun hzI ↦ ?_⟩
    · obtain ⟨C, hC⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hn_top (C + 1)).exists
      linarith [hC (n k)]
    · have ht := (mem_escapingSet_iff_tendsto_norm_atTop.mp hzI).comp hm.tendsto_atTop
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht (R + 1)).exists
      dsimp only [Function.comp_def] at hk; linarith [hm_le k]

/-- **Bounded-range subsequential characterization of the bungee set**: $z \in BU(f)$ if and only if
the forward orbit of $z$ admits both a subsequence with bounded range in $\mathbb{C}$ and a
subsequence diverging in norm to infinity. -/
theorem mem_bungeeSet_iff_exists_isBounded_subseq {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Bornology.IsBounded (Set.range fun k : ℕ ↦ f^[φ k] z)) ∧
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k : ℕ ↦ ‖f^[ψ k] z‖) atTop atTop) := by
  rw [mem_bungeeSet_iff_exists_subseq]
  refine and_congr_left' ⟨fun ⟨R, φ, hφ, hR⟩ ↦
    ⟨φ, hφ, isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR k⟩⟩,
    fun ⟨φ, hφ, hbdd⟩ ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  exact ⟨R, φ, hφ, fun k ↦ hR _ ⟨k, rfl⟩⟩

/-- The filled Julia set $K(f)$ and escaping set $I(f)$ are disjoint. -/
theorem disjoint_filledJuliaSet_escapingSet (f : ℂ → ℂ) :
    Disjoint (filledJuliaSet f) (escapingSet f) := by
  rw [Set.disjoint_left]; intro z hzK hzI
  obtain ⟨R, hR⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
  obtain ⟨n, hn⟩ :=
    (Filter.tendsto_atTop.mp (mem_escapingSet_iff_tendsto_norm_atTop.mp hzI) (R + 1)).exists
  linarith [hR n]

/-- The filled Julia set $K(f)$ and bungee set $BU(f)$ are disjoint. -/
theorem disjoint_filledJuliaSet_bungeeSet (f : ℂ → ℂ) :
    Disjoint (filledJuliaSet f) (bungeeSet f) :=
  Set.disjoint_left.mpr fun _ hzK hzB ↦ hzB.1 hzK

/-- The escaping set $I(f)$ and bungee set $BU(f)$ are disjoint. -/
theorem disjoint_escapingSet_bungeeSet (f : ℂ → ℂ) :
    Disjoint (escapingSet f) (bungeeSet f) :=
  Set.disjoint_left.mpr fun _ hzI hzB ↦ hzB.2 hzI

/-- The filled Julia set, escaping set, and bungee set partition $\mathbb{C}$. -/
@[simp]
theorem filledJuliaSet_union_escapingSet_union_bungeeSet (f : ℂ → ℂ) :
    filledJuliaSet f ∪ escapingSet f ∪ bungeeSet f = Set.univ := by
  ext z; simp only [mem_union, mem_bungeeSet_iff, mem_univ, iff_true]; tauto

end Definitions

/-! ### Complete Invariance, Iterate Invariance, and Affine Conjugacy -/

section InvarianceAndConjugacy

/-- **Complete invariance of `Dynamics.filledJuliaSet`**: $f^{-1}(K(f)) = K(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_filledJuliaSet_eq (f : ℂ → ℂ) :
    f ⁻¹' filledJuliaSet f = filledJuliaSet f := by
  ext z; simp only [mem_preimage, mem_filledJuliaSet_iff]
  refine ⟨fun hfz ↦ ((Bornology.isBounded_singleton (x := z)).union hfz).subset ?_,
    fun hz ↦ hz.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply ..⟩)⟩
  rintro _ ⟨_ | n, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨n, (Function.iterate_succ_apply f n z).symm⟩]

/-- **Complete invariance of `Dynamics.escapingSet`**: $f^{-1}(I(f)) = I(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_escapingSet_eq (f : ℂ → ℂ) :
    f ⁻¹' escapingSet f = escapingSet f := by
  ext z; simp only [mem_preimage, mem_escapingSet_iff_tendsto_norm_atTop]
  have heq : (fun n : ℕ ↦ ‖f^[n] (f z)‖) = fun n : ℕ ↦ ‖f^[n + 1] z‖ := by
    funext n; rw [← Function.iterate_succ_apply]
  rw [heq]; exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ ‖f^[n] z‖) 1

/-- **Complete invariance of `Dynamics.bungeeSet`**: $f^{-1}(BU(f)) = BU(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_bungeeSet_eq (f : ℂ → ℂ) :
    f ⁻¹' bungeeSet f = bungeeSet f := by
  rw [bungeeSet_def, preimage_inter, preimage_compl, preimage_compl,
    preimage_filledJuliaSet_eq, preimage_escapingSet_eq]

/-- **Iterate invariance of `Dynamics.filledJuliaSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $K(f^{[m]}) = K(f)$. -/
theorem filledJuliaSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : filledJuliaSet (f^[m]) = filledJuliaSet f := by
  ext z; simp only [mem_filledJuliaSet_iff]
  refine ⟨fun hsub ↦ ?_, fun hfull ↦ hfull.subset
    (by rintro _ ⟨q, rfl⟩; exact ⟨m * q, congrFun (Function.iterate_mul f m q) z⟩)⟩
  obtain ⟨C, hC⟩ := hsub.subset_closedBall 0
  refine ((Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦
    ((isCompact_closedBall (0 : ℂ) C).image (hf.iterate r)).isBounded).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [(Nat.mod_add_div n m).symm, Function.iterate_add_apply, Function.iterate_mul]
  exact mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt n hm))
    (mem_image_of_mem _ (hC ⟨n / m, rfl⟩))

/-- **Iterate invariance of `Dynamics.escapingSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $I(f^{[m]}) = I(f)$. -/
theorem escapingSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : escapingSet (f^[m]) = escapingSet f := by
  ext z; simp only [mem_escapingSet_iff_tendsto_norm_atTop]
  refine ⟨fun hm_esc ↦ Filter.tendsto_atTop.mpr fun M ↦ ?_, fun hfull ↦ ?_⟩
  · have hbdd : Bornology.IsBounded (⋃ r ∈ Finset.range m, f^[m - r] '' closedBall (0 : ℂ) M) :=
      (Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦
        ((isCompact_closedBall (0 : ℂ) M).image (hf.iterate (m - r))).isBounded
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hm_esc (C + 1))
    refine eventually_atTop.mpr ⟨m * Q, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let r : ℕ := n % m; let q : ℕ := n / m
    have hr : r < m := Nat.mod_lt n hm
    have hq : Q ≤ q + 1 :=
      (Nat.le_div_iff_mul_le hm |>.mpr (by simpa [mul_comm] using hn)).trans (Nat.le_succ _)
    have hstep : f^[m - r] (f^[n] z) = (f^[m])^[q + 1] z := by
      rw [← Function.iterate_add_apply, ← Function.iterate_mul]
      have hidx : m - r + n = m * (q + 1) := by
        have hdiv : m * q + r = n := Nat.div_add_mod n m
        rw [mul_add, mul_one]; omega
      rw [hidx]
    have hle_C : ‖(f^[m])^[q + 1] z‖ ≤ C := by
      rw [← hstep]
      exact hC _ (mem_biUnion (Finset.mem_range.mpr hr)
        (mem_image_of_mem _ (by simpa [mem_closedBall, dist_zero_right] using hlt.le)))
    linarith [hQ (q + 1) hq]
  · have heq : (fun q : ℕ ↦ ‖(f^[m])^[q] z‖) = fun q : ℕ ↦ ‖f^[m * q] z‖ := by
      funext q; rw [← Function.iterate_mul]
    rw [heq]
    exact hfull.comp (StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab hm)

/-- **Iterate invariance of `Dynamics.bungeeSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $BU(f^{[m]}) = BU(f)$. -/
theorem bungeeSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : bungeeSet (f^[m]) = bungeeSet f := by
  rw [bungeeSet_def, bungeeSet_def, filledJuliaSet_iterate_of_continuous hf hm,
    escapingSet_iterate_of_continuous hf hm]

private lemma affine_conj_iterate {f g : ℂ → ℂ} {a b : ℂ}
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (n : ℕ) (z : ℂ) :
    g^[n] (a * z + b) = a * f^[n] z + b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← hconj, Function.iterate_succ_apply']

/-- **Affine conjugacy invariance of `Dynamics.filledJuliaSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(K(g)) = K(f)$. -/
theorem filledJuliaSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' filledJuliaSet g = filledJuliaSet f := by
  ext z; simp only [mem_preimage, mem_filledJuliaSet_iff_exists_norm_le, affine_conj_iterate hconj]
  constructor
  · rintro ⟨R, hR⟩; refine ⟨(R + ‖b‖) / ‖a‖, fun n ↦ ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr ha)]
    have htri : ‖a * f^[n] z‖ ≤ ‖a * f^[n] z + b‖ + ‖b‖ := by
      simpa using norm_add_le (a * f^[n] z + b) (-b)
    rw [norm_mul, mul_comm ‖a‖] at htri; linarith [hR n]
  · rintro ⟨R, hR⟩; refine ⟨‖a‖ * R + ‖b‖, fun n ↦ ?_⟩
    exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact hR n)

/-- **Affine conjugacy invariance of `Dynamics.escapingSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(I(g)) = I(f)$. -/
theorem escapingSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' escapingSet g = escapingSet f := by
  ext z; simp only [mem_preimage, mem_escapingSet_iff_tendsto_norm_atTop, affine_conj_iterate hconj]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  constructor
  · intro hg; rw [Filter.tendsto_atTop] at hg ⊢; intro M
    filter_upwards [hg (‖a‖ * M + ‖b‖)] with n hn
    have htri : ‖a * f^[n] z + b‖ ≤ ‖a‖ * ‖f^[n] z‖ + ‖b‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    exact le_of_mul_le_mul_left (by linarith) ha_pos
  · intro hf; rw [Filter.tendsto_atTop] at hf ⊢; intro M
    filter_upwards [hf ((M + ‖b‖) / ‖a‖)] with n hn
    have hmul : M + ‖b‖ ≤ ‖a‖ * ‖f^[n] z‖ := by rw [mul_comm]; exact (div_le_iff₀ ha_pos).mp hn
    have htri : ‖a‖ * ‖f^[n] z‖ ≤ ‖a * f^[n] z + b‖ + ‖b‖ := by
      rw [← norm_mul]; simpa using norm_add_le (a * f^[n] z + b) (-b)
    linarith

/-- **Affine conjugacy invariance of `Dynamics.bungeeSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(BU(g)) = BU(f)$. -/
theorem bungeeSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' bungeeSet g = bungeeSet f := by
  rw [bungeeSet_def, preimage_inter, preimage_compl, preimage_compl,
    filledJuliaSet_affine_conj ha hconj, escapingSet_affine_conj ha hconj, bungeeSet_def]

end InvarianceAndConjugacy

/-! ### Base-Case Calculations and Nontrivial Bungee Witnesses -/

section Examples

private lemma const_iterate_apply (c z : ℂ) :
    ∀ n : ℕ, (fun _ : ℂ ↦ c)^[n] z = if n = 0 then z else c
  | 0 => rfl
  | _ + 1 => by rw [Function.iterate_succ_apply']; simp

/-- Every constant map $z \mapsto c$ has filled Julia set $\mathbb{C}$. -/
@[simp]
theorem filledJuliaSet_const (c : ℂ) : filledJuliaSet (fun _ : ℂ ↦ c) = Set.univ := by
  refine eq_univ_of_forall fun z ↦ mem_filledJuliaSet_iff_exists_norm_le.mpr
    ⟨max ‖z‖ ‖c‖, fun n ↦ ?_⟩
  rw [const_iterate_apply]; split_ifs <;> simp

/-- Every constant map $z \mapsto c$ has empty escaping set. -/
@[simp]
theorem escapingSet_const (c : ℂ) : escapingSet (fun _ : ℂ ↦ c) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (disjoint_filledJuliaSet_escapingSet (fun _ : ℂ ↦ c)).notMem_of_mem_left (by simp) hz

/-- Every constant map $z \mapsto c$ has empty bungee set. -/
@[simp]
theorem bungeeSet_const (c : ℂ) : bungeeSet (fun _ : ℂ ↦ c) = ∅ := by
  rw [bungeeSet_def, filledJuliaSet_const, compl_univ, empty_inter]

/-- `Dynamics.filledJuliaSet` of a polynomial evaluation map agrees with
`Polynomial.filledJuliaSet`. -/
theorem filledJuliaSet_polynomial_eval (P : ℂ[X]) :
    filledJuliaSet (fun z ↦ P.eval z) = P.filledJuliaSet := by
  ext z; rw [mem_filledJuliaSet_iff, Polynomial.mem_filledJuliaSet_iff]

private lemma affine_iterate_one_add (b z : ℂ) (n : ℕ) :
    (fun w : ℂ ↦ 1 * w + b)^[n] z = z + (n : ℂ) * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, one_mul]; push_cast; ring

private lemma affine_iterate_fix (a b w₀ z : ℂ) (hw₀ : a * w₀ + b = w₀) (n : ℕ) :
    (fun w : ℂ ↦ a * w + b)^[n] z = w₀ + a ^ n * (z - w₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    calc a * (w₀ + a ^ n * (z - w₀)) + b = (a * w₀ + b) + a * a ^ n * (z - w₀) := by ring
      _ = w₀ + a * a ^ n * (z - w₀) := by rw [hw₀]

private lemma escapingSet_of_bungeeSet_eq_empty {f : ℂ → ℂ} (hb : bungeeSet f = ∅) :
    escapingSet f = (filledJuliaSet f)ᶜ := by
  refine Subset.antisymm (disjoint_filledJuliaSet_escapingSet f).subset_compl_left fun z hz ↦ ?_
  by_contra hne; have hzB : z ∈ bungeeSet f := mem_bungeeSet_iff.mpr ⟨hz, hne⟩
  rw [hb] at hzB; exact hzB

/-- **Polynomial maps have empty bungee sets**: for every $P \in \mathbb{C}[X]$,
$BU(P) = \emptyset$. -/
@[simp]
theorem bungeeSet_polynomial_eval (P : ℂ[X]) : bungeeSet (fun z ↦ P.eval z) = ∅ := by
  rcases Nat.lt_trichotomy P.natDegree 1 with hdeg0 | hdeg1 | hdeg2
  · have hP : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hdeg0)
    have heval : (fun z : ℂ ↦ P.eval z) = fun _ : ℂ ↦ P.coeff 0 := by
      funext z; conv_lhs => rw [hP]; exact Polynomial.eval_C
    rw [heval, bungeeSet_const]
  · obtain ⟨a, b, hP⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg1.le
    have heval : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ a * z + b := by funext z; rw [hP]; simp
    rw [heval]; refine eq_empty_of_forall_notMem fun z hz ↦ ?_; rw [mem_bungeeSet_iff] at hz
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb0 : b = 0
      · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖z‖, fun n ↦ ?_⟩)
        rw [affine_iterate_one_add, hb0, mul_zero, add_zero]
      · refine hz.2 (mem_escapingSet_iff_tendsto_norm_atTop.mpr ?_)
        simp_rw [affine_iterate_one_add]
        have ht_lin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖b‖ - ‖z‖) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const
            (norm_pos_iff.mpr hb0)).atTop_add tendsto_const_nhds
        refine tendsto_atTop_mono (fun n ↦ ?_) ht_lin
        have htri := norm_add_le (z + (n : ℂ) * b) (-z)
        have heq_sub : z + (n : ℂ) * b + -z = (n : ℂ) * b := by ring
        rw [heq_sub, norm_neg, norm_mul, Complex.norm_natCast] at htri; linarith
    · let w₀ : ℂ := b / (1 - a)
      have hw₀ : a * w₀ + b = w₀ := by
        have hne : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        dsimp [w₀]; field_simp [hne]; ring
      rcases le_or_gt ‖a‖ 1 with ha_le | ha_gt
      · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖w₀‖ + ‖z - w₀‖, fun n ↦ ?_⟩)
        rw [affine_iterate_fix a b w₀ z hw₀ n]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        have hpow := mul_le_of_le_one_left (norm_nonneg (z - w₀))
          (pow_le_one₀ (n := n) (norm_nonneg a) ha_le)
        linarith
      · by_cases hzw : z = w₀
        · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖w₀‖, fun n ↦ ?_⟩)
          rw [affine_iterate_fix a b w₀ z hw₀ n, hzw, sub_self, mul_zero, add_zero]
        · refine hz.2 (mem_escapingSet_iff_tendsto_norm_atTop.mpr ?_)
          simp_rw [affine_iterate_fix a b w₀ z hw₀]
          have ht_pow : Tendsto (fun n : ℕ ↦ ‖a‖ ^ n * ‖z - w₀‖ - ‖w₀‖) atTop atTop :=
            ((tendsto_pow_atTop_atTop_of_one_lt ha_gt).atTop_mul_const
              (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))).atTop_add tendsto_const_nhds
          refine tendsto_atTop_mono (fun n ↦ ?_) ht_pow
          have htri := norm_add_le (w₀ + a ^ n * (z - w₀)) (-w₀)
          have heq_sub : w₀ + a ^ n * (z - w₀) + -w₀ = a ^ n * (z - w₀) := by ring
          rw [heq_sub, norm_neg, norm_mul, norm_pow] at htri; linarith
  · ext z; simp only [mem_bungeeSet_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hzK; rw [filledJuliaSet_polynomial_eval] at hzK
    exact mem_escapingSet_iff_tendsto_norm_atTop.mpr
      ((P.mem_escapingSet_iff_tendsto_norm_atTop hdeg2).mp hzK)

/-- `Dynamics.escapingSet` of a polynomial evaluation map agrees with `Polynomial.escapingSet`. -/
theorem escapingSet_polynomial_eval (P : ℂ[X]) :
    escapingSet (fun z ↦ P.eval z) = P.escapingSet := by
  rw [escapingSet_of_bungeeSet_eq_empty (bungeeSet_polynomial_eval P),
    filledJuliaSet_polynomial_eval, P.compl_filledJuliaSet]

/-- For a degree-$d$ monomial $z \mapsto z^d$ ($d \ge 2$), the filled Julia set is the closed unit
disk $\overline{B}(0, 1)$. -/
theorem filledJuliaSet_pow {d : ℕ} (hd : 2 ≤ d) :
    filledJuliaSet (fun z : ℂ ↦ z ^ d) = closedBall (0 : ℂ) 1 := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, filledJuliaSet_polynomial_eval, Polynomial.filledJuliaSet_X_pow hd]

/-- For a degree-$d$ monomial $z \mapsto z^d$ ($d \ge 2$), the escaping set is the exterior
$\{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$. -/
theorem escapingSet_pow {d : ℕ} (hd : 2 ≤ d) :
    escapingSet (fun z : ℂ ↦ z ^ d) = {z : ℂ | 1 < ‖z‖} := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, escapingSet_polynomial_eval, Polynomial.escapingSet_X_pow hd]

/-- For every monomial $z \mapsto z^d$ ($d \in \mathbb{N}$), the bungee set is empty. -/
@[simp]
theorem bungeeSet_pow (d : ℕ) : bungeeSet (fun z : ℂ ↦ z ^ d) = ∅ := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, bungeeSet_polynomial_eval]

private lemma inv_sq_iterate_even (z : ℂ) (k : ℕ) :
    (fun w : ℂ ↦ (w ^ 2)⁻¹)^[2 * k] z = z ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (2 * k) 2, Function.iterate_add_apply, ih,
      Function.iterate_succ_apply', Function.iterate_one, inv_pow, inv_inv, ← pow_mul, pow_succ]
    ring_nf

private lemma inv_sq_iterate_odd (z : ℂ) (k : ℕ) :
    (fun w : ℂ ↦ (w ^ 2)⁻¹)^[2 * k + 1] z = (z ^ (2 * 4 ^ k))⁻¹ := by
  rw [Function.iterate_succ_apply', inv_sq_iterate_even, ← pow_mul, mul_comm (4 ^ k) 2]

/-- **Nontrivial bungee-set computation**: for $f(z) = (z^2)^{-1}$ (with $0 \mapsto 0$),
$BU(f) = \{z \in \mathbb{C} \mid 0 < \lVert z \rVert < 1 \text{ or } 1 < \lVert z \rVert\}$. -/
theorem bungeeSet_inv_sq :
    bungeeSet (fun z : ℂ ↦ (z ^ 2)⁻¹) = {z : ℂ | (0 < ‖z‖ ∧ ‖z‖ < 1) ∨ 1 < ‖z‖} := by
  let f : ℂ → ℂ := fun z ↦ (z ^ 2)⁻¹
  have h2m : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos
  have h2p1m : StrictMono (fun k : ℕ ↦ 2 * k + 1) :=
    fun _ _ hab ↦ Nat.add_lt_add_right (h2m hab) 1
  have h4 : Tendsto (fun k : ℕ ↦ 4 ^ k) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨N, fun k hk ↦ hk.trans (Nat.lt_pow_self (by omega : 1 < 4)).le⟩
  ext z; rw [mem_ofPred_eq]
  rcases eq_or_ne z 0 with rfl | hz0
  · refine iff_of_false (fun h ↦ h.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨0, fun n ↦ ?_⟩)) ?_
    · induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', norm_le_zero_iff.mp ih]; simp
    · rintro (⟨h0, _⟩ | h1) <;> [simp at h0; (simp at h1; norm_num at h1)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · refine iff_of_true ?_ (Or.inl ⟨hz_pos, hlt⟩)
      change z ∈ bungeeSet f; rw [mem_bungeeSet_iff_exists_subseq]
      refine ⟨⟨1, fun k ↦ 2 * k, h2m, fun k ↦ ?_⟩, ⟨fun k ↦ 2 * k + 1, h2p1m, ?_⟩⟩
      · rw [inv_sq_iterate_even, norm_pow]; exact pow_le_one₀ hz_pos.le hlt.le
      · have heq_norm : (fun k : ℕ ↦ ‖f^[2 * k + 1] z‖) =
            fun k : ℕ ↦ (‖z‖⁻¹) ^ (2 * 4 ^ k) := by
          funext k; rw [inv_sq_iterate_odd, norm_inv, norm_pow, inv_pow]
        rw [heq_norm]
        exact (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hz_pos).mpr hlt)).comp
          (StrictMono.tendsto_atTop fun _ _ hab ↦
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hab) two_pos)
    · refine iff_of_false (fun h ↦ h.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨1, fun n ↦ ?_⟩))
        (by rintro (⟨_, _⟩ | _) <;> linarith)
      have hnorm1 : ∀ k : ℕ, ‖f^[k] z‖ = 1 := fun k ↦ by
        induction k with
        | zero => simpa using heq
        | succ k ih => rw [Function.iterate_succ_apply']; simp [f, ih]
      rw [hnorm1 n]
    · refine iff_of_true ?_ (Or.inr hgt)
      change z ∈ bungeeSet f; rw [mem_bungeeSet_iff_exists_subseq]
      refine ⟨⟨1, fun k ↦ 2 * k + 1, h2p1m, fun k ↦ ?_⟩, ⟨fun k ↦ 2 * k, h2m, ?_⟩⟩
      · rw [inv_sq_iterate_odd, norm_inv, norm_pow, inv_le_one_iff₀]
        exact Or.inr (one_le_pow₀ hgt.le)
      · have heq_norm : (fun k : ℕ ↦ ‖f^[2 * k] z‖) = fun k : ℕ ↦ ‖z‖ ^ (4 ^ k) := by
          funext k; rw [inv_sq_iterate_even, norm_pow]
        rw [heq_norm]; exact (tendsto_pow_atTop_atTop_of_one_lt hgt).comp h4

/-- Concrete witness that $1 / 2$ belongs to the bungee set of $z \mapsto (z^2)^{-1}$. -/
theorem one_half_mem_bungeeSet_inv_sq : (1 / 2 : ℂ) ∈ bungeeSet (fun z : ℂ ↦ (z ^ 2)⁻¹) := by
  rw [bungeeSet_inv_sq, mem_ofPred_eq]; left; norm_num

end Examples

/-! ### Planar-to-Spherical Fatou/Julia Bridge -/

section SphericalBridge

private lemma onePointExtend_iterate_coe (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (onePointExtend f)^[n] (z : OnePoint ℂ) = (f^[n] z : OnePoint ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, onePointExtend_coe,
      Function.iterate_succ_apply']

private lemma continuousOn_comp_tendstoLocallyUniformlyOn
    {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    {F : ℕ → X → Y} {g : X → Y} {φ : Y → Z} {s : Set X} {t : Set Y}
    (ht : IsOpen t) (hφ : ContinuousOn φ t)
    (hF : TendstoLocallyUniformlyOn F g atTop s) (hg_cont : ContinuousOn g s)
    (hgs : MapsTo g s t) :
    TendstoLocallyUniformlyOn (fun k ↦ φ ∘ F k) (φ ∘ g) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hF ⊢
  intro x hx
  have h1 : Tendsto (fun p : ℕ × X ↦ g p.2) (atTop ×ˢ 𝓝[s] x) (𝓝 (g x)) :=
    (hg_cont x hx).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun p : ℕ × X ↦ dist (g p.2) (F p.1 p.2)) (atTop ×ˢ 𝓝[s] x) (𝓝 0) :=
    tendsto_uniformity_iff_dist_tendsto_zero.mp (hF x hx)
  have hF_lim : Tendsto (fun p : ℕ × X ↦ F p.1 p.2) (atTop ×ˢ 𝓝[s] x) (𝓝 (g x)) := by
    rw [Metric.tendsto_nhds] at h1 ⊢; intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with p hp1 hp2
    have htri := dist_triangle (F p.1 p.2) (g p.2) (g x)
    rw [dist_comm (F p.1 p.2) (g p.2)] at htri
    have hp2' : dist (g p.2) (F p.1 p.2) < ε / 2 := by simpa using hp2
    linarith
  have hφ_at : ContinuousAt φ (g x) := (hφ (g x) (hgs hx)).continuousAt (ht.mem_nhds (hgs hx))
  exact ((hφ_at.tendsto.comp h1).prodMk_nhds (hφ_at.tendsto.comp hF_lim)).mono_right
    (nhds_le_uniformity (φ (g x)))

private lemma tendstoLocallyUniformlyOn_chart_comp
    (c : OpenPartialHomeomorph (OnePoint ℂ) ℂ) {F : ℕ → ℂ → ℂ} {H : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hF : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (riemannSphereEquiv ∘ H) atTop U)
    (hH_cont : ContinuousOn H U) (hH_src : MapsTo H U c.source) :
    TendstoLocallyUniformlyOn (fun k z ↦ c (F k z : OnePoint ℂ)) (c ∘ H) atTop U := by
  have hφ_cont : ContinuousOn (c ∘ riemannSphereEquiv.symm) (riemannSphereEquiv '' c.source) :=
    c.continuousOn_toFun.comp riemannSphereEquiv.symm.continuous.continuousOn
      fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ by simpa using hx
  have hcomp := continuousOn_comp_tendstoLocallyUniformlyOn
    (riemannSphereEquiv.isOpenMap _ c.open_source) hφ_cont hF
    (riemannSphereEquiv.continuous.comp_continuousOn hH_cont) fun z hz ↦ ⟨H z, hH_src hz, rfl⟩
  exact (hcomp.congr fun k z _ ↦ by simp [Function.comp_apply]).congr_right fun z _ ↦ by
    simp [Function.comp_apply]

private lemma tendsto_riemannSphere_coe_infty :
    Tendsto (fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) (Bornology.cobounded ℂ)
      (𝓝 (riemannSphereEquiv ∞)) := by
  refine riemannSphereEquiv.continuous.continuousAt.tendsto.comp ?_
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

private lemma tendstoLocallyUniformlyOn_riemannSphere_infty_of_cobounded
    {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hesc : TendstoLocallyUniformlyCoboundedOn F U) :
    TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (fun _ ↦ riemannSphereEquiv ∞) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp
    ((Metric.tendsto_nhds.mp tendsto_riemannSphere_coe_infty) ε hε)
  filter_upwards [(tendstoLocallyUniformlyCoboundedOn_iff.mp hesc) K hKU hK R] with k hk z hz
  rw [dist_comm]; exact hR (by simpa [mem_ball, dist_zero_right, not_lt] using hk z hz)

private lemma tendstoLocallyUniformlyCoboundedOn_of_riemannSphere_infty
    {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (fun _ ↦ riemannSphereEquiv ∞) atTop U) :
    TendstoLocallyUniformlyCoboundedOn F U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open] at hconv
  intro K hKU hK M
  let S := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) (max M 0)
  have hS_cl : IsClosed S :=
    ((isCompact_closedBall (0 : ℂ) (max M 0)).image
      (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
  have hinf_notS : riemannSphereEquiv ∞ ∉ S := by
    rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w (riemannSphereEquiv.injective hw)
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hS_cl.isOpen_compl _ hinf_notS
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hK)) ε hε] with k hk z hz
  have hnotS : riemannSphereEquiv (F k z : OnePoint ℂ) ∉ S :=
    hball_ε (by simpa [Metric.mem_ball, dist_comm] using hk z hz)
  by_contra hlt; push Not at hlt
  refine hnotS ⟨F k z, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right]; exact hlt.le.trans (le_max_left M 0)

private lemma hurwitz_sphereLimit_dichotomy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ψ : ℕ → ℕ} {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h (OnePoint.some '' U))
    (hconv : TendstoLocallyUniformlyOn
      (fun k ↦ riemannSphereEquiv ∘ (onePointExtend f)^[ψ k])
      (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' U)) :
    (∀ z ∈ U, h (z : OnePoint ℂ) = ∞) ∨ (∀ z ∈ U, h (z : OnePoint ℂ) ≠ ∞) := by
  let H : ℂ → OnePoint ℂ := h ∘ OnePoint.some
  have hH_cont : ContinuousOn H U :=
    hh_cont.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)
  have hconv_C : TendstoLocallyUniformlyOn
      (fun k z ↦ riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
      (riemannSphereEquiv ∘ H) atTop U :=
    (hconv.comp OnePoint.some (mapsTo_image _ _) OnePoint.continuous_coe.continuousOn).congr
      fun k z _ ↦ by simp [onePointExtend_iterate_coe]
  let S_inf : Set ℂ := {z ∈ U | H z = ∞}
  let S_fin : Set ℂ := {z ∈ U | H z ≠ ∞}
  have hS_fin_open : IsOpen S_fin :=
    hH_cont.isOpen_inter_preimage hU_open OnePoint.isClosed_infty.isOpen_compl
  have hS_inf_open : IsOpen S_inf := by
    rw [isOpen_iff_mem_nhds]; intro z₀ ⟨hz₀U, hz₀_inf⟩
    let N : Set (OnePoint ℂ) := (OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ
    have hN_open : IsOpen N :=
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hN_src : N ⊆ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source]; intro x hx h0
      exact hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    have hz₀_N : H z₀ ∈ N := by
      rw [hz₀_inf]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
      (hU_open.mem_nhds hz₀U) (((hH_cont z₀ hz₀U).continuousAt
        (hU_open.mem_nhds hz₀U)).preimage_mem_nhds (hN_open.mem_nhds hz₀_N)))
    let K₀ := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) 1
    have hK₀_cl : IsClosed K₀ :=
      ((isCompact_closedBall (0 : ℂ) 1).image
        (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
    have hpt : ∀ w : closedBall z₀ r, ∃ δ : ℝ, 0 < δ ∧
        ball (riemannSphereEquiv (H w.1)) (2 * δ) ⊆ K₀ᶜ := fun w ↦ by
      have hnot : riemannSphereEquiv (H w.1) ∉ K₀ := by
        rintro ⟨u, hu, hu_eq⟩
        exact (hball_r w.2).2 ((riemannSphereEquiv.injective hu_eq.symm) ▸ ⟨u, hu, rfl⟩)
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hK₀_cl.isOpen_compl _ hnot
      exact ⟨η / 2, half_pos hη, by simpa [two_mul, add_halves] using hη_sub⟩
    choose δ hδ_pos hδ_sub using hpt
    let W (w : closedBall z₀ r) : Set ℂ :=
      U ∩ (riemannSphereEquiv ∘ H) ⁻¹' ball (riemannSphereEquiv (H w.1)) (δ w)
    obtain ⟨t, ht⟩ := (isCompact_closedBall z₀ r).elim_finite_subcover W
      (fun _ ↦ (riemannSphereEquiv.continuous.comp_continuousOn hH_cont).isOpen_inter_preimage
        hU_open isOpen_ball)
      fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, (hball_r hw).1, mem_ball_self (hδ_pos ⟨w, hw⟩)⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨_, hw_t, _⟩ := mem_iUnion₂.mp (ht (mem_closedBall_self hr.le)); exact ⟨_, hw_t⟩
    let ε : ℝ := t.inf' ht_ne δ
    have hε : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun w _ ↦ hδ_pos w
    have hconv_cb := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hconv_C
      (closedBall z₀ r) (fun z hz ↦ (hball_r hz).1) (isCompact_closedBall z₀ r)
    have hfar : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, 1 < ‖f^[ψ k] z‖ := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv_cb) ε hε] with k hk z hz
      by_contra hle; push Not at hle
      obtain ⟨w, hw_t, hz_Ww⟩ := mem_iUnion₂.mp (ht (ball_subset_closedBall hz))
      have hdist₁ : dist (riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
          (riemannSphereEquiv (H z)) < δ w := by
        rw [dist_comm]; exact (hk z (ball_subset_closedBall hz)).trans_le (Finset.inf'_le δ hw_t)
      have hball_mem : riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ) ∈
          ball (riemannSphereEquiv (H w.1)) (2 * δ w) := by
        rw [Metric.mem_ball, two_mul]
        exact (dist_triangle _ _ _).trans_lt (add_lt_add hdist₁ hz_Ww.2)
      exact hδ_sub w hball_mem
        ⟨f^[ψ k] z, by simpa [mem_closedBall, dist_zero_right] using hle, rfl⟩
    let G : ℕ → ℂ → ℂ := fun k z ↦ (f^[ψ k] z)⁻¹
    have hfar' : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, f^[ψ k] z ≠ 0 :=
      hfar.mono fun k hk z hz ↦ norm_pos_iff.mp (zero_lt_one.trans (hk z hz))
    have hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball z₀ r) :=
      hfar'.mono fun k hk z hz ↦ ((hf.iterate (ψ k) z).inv (hk z hz)).differentiableWithinAt
    have hG_hne : ∃ᶠ k in atTop, ∀ z ∈ ball z₀ r, G k z ≠ 0 :=
      (hfar'.mono fun k hk z hz ↦ inv_ne_zero (hk z hz)).frequently
    have hG_conv : TendstoLocallyUniformlyOn G (OnePoint.invChart ∘ H) atTop (ball z₀ r) := by
      have hcomp := tendstoLocallyUniformlyOn_chart_comp OnePoint.invChart
        (hconv_C.mono (ball_subset_closedBall.trans fun z hz ↦ (hball_r hz).1))
        (hH_cont.mono (ball_subset_closedBall.trans fun z hz ↦ (hball_r hz).1))
        fun z hz ↦ hN_src ((hball_r (ball_subset_closedBall hz)).2)
      exact hcomp.congr fun k z _ ↦ by simp [G, OnePoint.invChart_coe]
    have hzero : ∀ z ∈ ball z₀ r, OnePoint.invChart (H z) = 0 :=
      (TauCeti.hurwitz isOpen_ball (convex_ball z₀ r).isPreconnected
        hG_diff hG_conv hG_hne).resolve_left fun hne ↦ by
        simpa [hz₀_inf, OnePoint.invChart_infty] using hne z₀ (mem_ball_self hr)
    refine _root_.mem_nhds_iff.mpr ⟨ball z₀ r, fun z hz ↦ ⟨(hball_r (ball_subset_closedBall hz)).1,
      ?_⟩, isOpen_ball, mem_ball_self hr⟩
    have hz_N : H z ∈ N := (hball_r (ball_subset_closedBall hz)).2
    rcases eq_or_ne (H z) ∞ with hinf | hne_inf
    · exact hinf
    · exfalso; obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
      have hw0 : w ≠ 0 := fun h0 ↦ hz_N ⟨0, mem_closedBall_self zero_le_one, by rw [← h0, hw]⟩
      have hinv0 := hzero z hz
      rw [← hw, OnePoint.invChart_coe, inv_eq_zero] at hinv0; exact hw0 hinv0
  by_cases hne : (U ∩ S_inf).Nonempty
  · left
    have hsub : U ⊆ S_inf ∪ S_fin := fun z hz ↦
      by_cases (fun h : H z = ∞ ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)
    have hdisj : Disjoint S_inf S_fin := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    exact fun z hz ↦
      (hU_conn.subset_left_of_subset_union hS_inf_open hS_fin_open hdisj hsub hne hz).2
  · right; intro z hz hinf; exact hne ⟨z, hz, hz, hinf⟩

private lemma not_riemannSphere_infty_of_bounded {f : ℂ → ℂ} {ψ : ℕ → ℕ}
    {h : OnePoint ℂ → OnePoint ℂ} {w : ℂ} {R : ℝ}
    (hconv : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv (h (w : OnePoint ℂ)))))
    (hbdd : ∀ k : ℕ, ‖f^[ψ k] w‖ ≤ R) :
    h (w : OnePoint ℂ) ≠ ∞ := by
  let S := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) R
  have hS_cl : IsClosed S :=
    ((isCompact_closedBall (0 : ℂ) R).image
      (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
  have hmem : riemannSphereEquiv (h (w : OnePoint ℂ)) ∈ S :=
    hS_cl.mem_of_tendsto hconv (Eventually.of_forall fun k ↦ by
      rw [onePointExtend_iterate_coe]
      exact ⟨f^[ψ k] w, by simpa [mem_closedBall, dist_zero_right] using hbdd k, rfl⟩)
  rintro hinf; obtain ⟨u, -, hu⟩ := hinf ▸ hmem
  exact OnePoint.coe_ne_infty u (riemannSphereEquiv.injective hu)

private lemma riemannSphere_infty_of_tendsto_norm {f : ℂ → ℂ} {ψ : ℕ → ℕ}
    {h : OnePoint ℂ → OnePoint ℂ} {w : ℂ}
    (hconv : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv (h (w : OnePoint ℂ)))))
    (htop : Tendsto (fun k ↦ ‖f^[ψ k] w‖) atTop atTop) :
    h (w : OnePoint ℂ) = ∞ := by
  have hlim_inf : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv ∞)) :=
    (tendsto_riemannSphere_coe_infty.comp (tendsto_norm_atTop_iff_cobounded.mp htop)).congr
      fun k ↦ by simp [onePointExtend_iterate_coe]
  exact riemannSphereEquiv.injective (tendsto_nhds_unique hconv hlim_inf)

private lemma tendstoLocallyUniformlyOn_onePointImage {f : ℂ → ℂ} {ψ : ℕ → ℕ} {V : Set ℂ}
    {g : ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hF : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
      g atTop V) :
    TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ (onePointExtend f)^[ψ k])
      (g ∘ OnePoint.affineChart) atTop (OnePoint.some '' V) := by
  have hV'_src : OnePoint.some '' V ⊆ OnePoint.affineChart.source := by
    rw [OnePoint.affineChart_source]; rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z
  have hmaps : MapsTo OnePoint.affineChart (OnePoint.some '' V) V := by
    rintro _ ⟨z, hz, rfl⟩; rwa [OnePoint.affineChart_coe]
  refine (hF.comp OnePoint.affineChart hmaps
    (OnePoint.affineChart.continuousOn_toFun.mono hV'_src)).congr fun l x ⟨z, _, hzx⟩ ↦ by
    subst hzx; simp [Function.comp_apply, OnePoint.affineChart_coe, onePointExtend_iterate_coe]

/-- **Planar-to-spherical Fatou bridge**: for every entire map $f : \mathbb{C} \to \mathbb{C}$,
the preimage of `sphereFatouSet {(∞)} (onePointExtend f)` under `OnePoint.some` equals
`fatouSet f`. -/
theorem onePointSome_preimage_sphereFatouSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    OnePoint.some ⁻¹' sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f) = fatouSet f := by
  ext z₀
  rw [mem_preimage, mem_sphereFatouSet_iff, mem_fatouSet_iff, isExtendedNormalAt_iff]
  constructor
  · rintro ⟨W, hWo, hWN, hz₀W⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hWo.preimage OnePoint.continuous_coe) z₀ hz₀W
    let V : Set ℂ := ball z₀ r
    have hV_conn : IsConnected V := (convex_ball z₀ r).isConnected ⟨z₀, mem_ball_self hr⟩
    have hVN : IsNormalIterateOn {(∞ : OnePoint ℂ)} (onePointExtend f) (OnePoint.some '' V) :=
      hWN.mono (image_subset_iff.mpr hball)
    refine ⟨V, isOpen_ball, hV_conn, mem_ball_self hr, fun g hg ↦ ?_⟩
    choose k hk using hg
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hVN.exists_tendstoLocallyUniformlyOn
      (OnePoint.isOpenEmbedding_coe.isOpenMap V isOpen_ball) k
    have hconv_C : TendstoLocallyUniformlyOn
        (fun l z ↦ riemannSphereEquiv (g (φ l) z : OnePoint ℂ))
        (riemannSphereEquiv ∘ (h ∘ OnePoint.some)) atTop V :=
      (hconv.comp OnePoint.some (mapsTo_image _ _) OnePoint.continuous_coe.continuousOn).congr
        fun l z _ ↦ by simp [onePointExtend_iterate_coe, ← hk (φ l)]
    rcases hurwitz_sphereLimit_dichotomy hf isOpen_ball hV_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · refine ⟨φ, hφ, Or.inr (tendstoLocallyUniformlyCoboundedOn_of_riemannSphere_infty
        isOpen_ball (hconv_C.congr_right fun z hz ↦ by simp [hinf z hz]))⟩
    · let h₀ : ℂ → ℂ := OnePoint.affineChart ∘ h ∘ OnePoint.some
      have hconv_h₀ : TendstoLocallyUniformlyOn (fun l ↦ g (φ l)) h₀ atTop V := by
        have hcomp := tendstoLocallyUniformlyOn_chart_comp OnePoint.affineChart hconv_C
          (hh_cont.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _))
          fun z hz ↦ by rw [OnePoint.affineChart_source]; exact hfin z hz
        exact hcomp.congr fun l z _ ↦ by simp [OnePoint.affineChart_coe]
      have hdiff_h₀ : DifferentiableOn ℂ h₀ V :=
        _root_.TendstoLocallyUniformlyOn.differentiableOn hconv_h₀ (Eventually.of_forall fun l ↦ by
          rw [← hk (φ l)]; exact (hf.iterate (k (φ l))).differentiableOn) isOpen_ball
      exact ⟨φ, hφ, Or.inl ⟨h₀, hdiff_h₀, hconv_h₀⟩⟩
  · rintro ⟨V, hVo, _, hz₀V, hVext⟩
    let V' : Set (OnePoint ℂ) := OnePoint.some '' V
    have hV'_open : IsOpen V' := OnePoint.isOpenEmbedding_coe.isOpenMap V hVo
    have hV'_src : V' ⊆ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z
    have hmaps : MapsTo OnePoint.affineChart V' V := by
      rintro _ ⟨z, hz, rfl⟩; rwa [OnePoint.affineChart_coe]
    have haff_cont : ContinuousOn OnePoint.affineChart V' :=
      OnePoint.affineChart.continuousOn_toFun.mono hV'_src
    refine ⟨V', hV'_open, ?_, ⟨z₀, hz₀V, rfl⟩⟩
    refine isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn
      (by rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z)
      (fun n x ⟨z, _, hzx⟩ ↦ by
        subst hzx; rw [onePointExtend_iterate_coe]; exact OnePoint.coe_ne_infty _)
      (fun n ↦ ?_) (fun ψ _ ↦ ?_)
    · refine (OnePoint.continuous_coe.continuousOn.comp
        ((hf.continuous.iterate n).continuousOn.comp haff_cont (mapsTo_univ _ _))
        (mapsTo_univ _ _)).congr ?_
      rintro _ ⟨z, -, rfl⟩; simp [onePointExtend_iterate_coe, OnePoint.affineChart_coe]
    · obtain ⟨φ, hφ, ⟨h₀, hh₀_diff, hh₀_conv⟩ | hesc⟩ :=
        hVext (fun j ↦ f^[ψ j]) (fun j ↦ ⟨ψ j, rfl⟩)
      · let h : OnePoint ℂ → OnePoint ℂ := onePointExtend h₀
        have hh_cont : ContinuousOn h V' := by
          refine (OnePoint.continuous_coe.continuousOn.comp
            (hh₀_diff.continuousOn.comp haff_cont hmaps) (mapsTo_univ _ _)).congr ?_
          rintro _ ⟨z, -, rfl⟩; simp [h, onePointExtend_coe, OnePoint.affineChart_coe]
        have hconv_C : TendstoLocallyUniformlyOn
            (fun l z ↦ riemannSphereEquiv (f^[ψ (φ l)] z : OnePoint ℂ))
            (riemannSphereEquiv ∘ OnePoint.some ∘ h₀) atTop V :=
          continuousOn_comp_tendstoLocallyUniformlyOn (Y := ℂ)
            (φ := fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) isOpen_univ
            (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe).continuousOn
            hh₀_conv hh₀_diff.continuousOn (mapsTo_univ _ _)
        refine ⟨φ, h, hφ, hh_cont, (tendstoLocallyUniformlyOn_onePointImage hconv_C).congr_right
          fun x ⟨z, _, hzx⟩ ↦ by subst hzx; simp [h, onePointExtend_coe, OnePoint.affineChart_coe]⟩
      · exact ⟨φ, fun _ ↦ ∞, hφ, continuousOn_const, tendstoLocallyUniformlyOn_onePointImage
          (tendstoLocallyUniformlyOn_riemannSphere_infty_of_cobounded hVo hesc)⟩

/-- **Planar-to-spherical Julia bridge**: for every entire map $f : \mathbb{C} \to \mathbb{C}$,
the preimage of `sphereJuliaSet {(∞)} (onePointExtend f)` under `OnePoint.some` equals
`juliaSet f`. -/
theorem onePointSome_preimage_sphereJuliaSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    OnePoint.some ⁻¹' sphereJuliaSet {(∞ : OnePoint ℂ)} (onePointExtend f) = juliaSet f := by
  rw [sphereJuliaSet_def, preimage_compl, onePointSome_preimage_sphereFatouSet_eq hf, juliaSet_def]

end SphericalBridge

/-! ### Oscillatory Wandering Domains and Osborne--Sixsmith Dichotomy -/

section OscillatoryWanderingDomains

/-- A **wandering domain** of $f : \mathbb{C} \to \mathbb{C}$ is a Fatou component $U$ of
$\mathcal{F}(f)$ whose forward iterates remain in $\mathcal{F}(f)$ and lie in pairwise disjoint
Fatou components (equivalently, $U$ is not preperiodic). -/
def IsWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧
  (∀ n : ℕ, MapsTo (f^[n]) U (fatouSet f)) ∧
  ∀ m n : ℕ, m ≠ n → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
    Disjoint (connectedComponentIn (fatouSet f) (f^[m] z₁))
      (connectedComponentIn (fatouSet f) (f^[n] z₂))

/-- Definitional unfolding of `Dynamics.IsWanderingDomain`. -/
theorem isWanderingDomain_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsWanderingDomain f U =
      ((∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧
      (∀ n : ℕ, MapsTo (f^[n]) U (fatouSet f)) ∧
      ∀ m n : ℕ, m ≠ n → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        Disjoint (connectedComponentIn (fatouSet f) (f^[m] z₁))
          (connectedComponentIn (fatouSet f) (f^[n] z₂))) := rfl

/-- Characterization of `Dynamics.IsWanderingDomain`. -/
@[simp, grind =]
theorem isWanderingDomain_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsWanderingDomain f U ↔
      (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧
      (∀ n : ℕ, MapsTo (f^[n]) U (fatouSet f)) ∧
      ∀ m n : ℕ, m ≠ n → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        Disjoint (connectedComponentIn (fatouSet f) (f^[m] z₁))
          (connectedComponentIn (fatouSet f) (f^[n] z₂)) := Iff.rfl

/-- An **oscillatory wandering domain** of $f : \mathbb{C} \to \mathbb{C}$ is a wandering domain
$U$ of $f$ contained in the bungee set $BU(f)$. -/
def IsOscillatoryWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsWanderingDomain f U ∧ U ⊆ bungeeSet f

/-- Definitional unfolding of `Dynamics.IsOscillatoryWanderingDomain`. -/
theorem isOscillatoryWanderingDomain_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsOscillatoryWanderingDomain f U = (IsWanderingDomain f U ∧ U ⊆ bungeeSet f) := rfl

/-- Characterization of `Dynamics.IsOscillatoryWanderingDomain`. -/
@[simp, grind =]
theorem isOscillatoryWanderingDomain_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsOscillatoryWanderingDomain f U ↔ IsWanderingDomain f U ∧ U ⊆ bungeeSet f := Iff.rfl

/-- **Osborne--Sixsmith Fatou-component dichotomy**: if a planar Fatou component of an entire map
$f : \mathbb{C} \to \mathbb{C}$ intersects the bungee set $BU(f)$, then the entire Fatou component
is contained in $BU(f)$. -/
theorem subset_bungeeSet_of_inter_bungeeSet_nonempty {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f)
    (hne : (connectedComponentIn (fatouSet f) z₀ ∩ bungeeSet f).Nonempty) :
    connectedComponentIn (fatouSet f) z₀ ⊆ bungeeSet f := by
  let U : Set ℂ := connectedComponentIn (fatouSet f) z₀
  have hU_open : IsOpen U := (isOpen_fatouSet f).connectedComponentIn
  have hU_conn : IsConnected U :=
    ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, isPreconnected_connectedComponentIn⟩
  have hU_sph : OnePoint.some '' U ⊆ sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f) := by
    rintro _ ⟨z, hzU, rfl⟩
    have hzF : z ∈ fatouSet f := connectedComponentIn_subset _ _ hzU
    rwa [← onePointSome_preimage_sphereFatouSet_eq hf] at hzF
  have hN : IsNormalIterateOn {(∞ : OnePoint ℂ)} (onePointExtend f) (OnePoint.some '' U) :=
    (isNormalIterateOn_sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f)).mono hU_sph
  have hU'_open : IsOpen (OnePoint.some '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hU_open
  obtain ⟨w₀, hw₀U, hw₀B⟩ := hne
  obtain ⟨⟨R, m, hm, hm_le⟩, ⟨n, hn, hn_top⟩⟩ := mem_bungeeSet_iff_exists_subseq.mp hw₀B
  intro z hzU; refine mem_bungeeSet_iff.mpr ⟨fun hzK ↦ ?_, fun hzI ↦ ?_⟩
  · obtain ⟨C, hC⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hN.exists_tendstoLocallyUniformlyOn hU'_open n
    rcases hurwitz_sphereLimit_dichotomy hf hU_open hU_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · exact not_riemannSphere_infty_of_bounded (hconv.tendsto_at ⟨z, hzU, rfl⟩)
        (fun k ↦ hC (n (φ k))) (hinf z hzU)
    · exact hfin w₀ hw₀U (riemannSphere_infty_of_tendsto_norm
        (hconv.tendsto_at ⟨w₀, hw₀U, rfl⟩) (hn_top.comp hφ.tendsto_atTop))
  · have hz_top := mem_escapingSet_iff_tendsto_norm_atTop.mp hzI
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hN.exists_tendstoLocallyUniformlyOn hU'_open m
    rcases hurwitz_sphereLimit_dichotomy hf hU_open hU_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · exact not_riemannSphere_infty_of_bounded (hconv.tendsto_at ⟨w₀, hw₀U, rfl⟩)
        (fun k ↦ hm_le (φ k)) (hinf w₀ hw₀U)
    · exact hfin z hzU (riemannSphere_infty_of_tendsto_norm
        (hconv.tendsto_at ⟨z, hzU, rfl⟩) (hz_top.comp (hm.comp hφ).tendsto_atTop))

private lemma iterateDom_onePointExtend_infty {f : ℂ → ℂ} {p : ℕ} (hp : 0 < p) :
    (iterateDom {(∞ : OnePoint ℂ)} (onePointExtend f) p)ᶜ = {(∞ : OnePoint ℂ)} := by
  ext x
  simp only [mem_compl_iff, mem_iterateDom_iff, mem_singleton_iff, not_forall, not_not]
  induction x using OnePoint.rec with
  | infty => exact iff_of_true ⟨0, hp, by simp⟩ rfl
  | coe z =>
    refine iff_of_false ?_ (OnePoint.coe_ne_infty z)
    rintro ⟨j, _, hj⟩
    rw [onePointExtend_iterate_coe] at hj
    exact OnePoint.coe_ne_infty _ hj

private lemma mem_filledJuliaSet_of_tendsto_onePoint_coe {g : ℂ → ℂ} {w a : ℂ}
    (ht : Tendsto (fun k : ℕ ↦ ((g^[k] w : ℂ) : OnePoint ℂ)) atTop (𝓝 (a : OnePoint ℂ))) :
    w ∈ filledJuliaSet g := by
  have hconv : Tendsto (fun k : ℕ ↦ g^[k] w) atTop (𝓝 a) := by
    have h1 := ((OnePoint.affineChart.continuousAt (by simp : (a : OnePoint ℂ) ∈
      OnePoint.affineChart.source)).tendsto).comp ht
    simpa [Function.comp_def, OnePoint.affineChart_coe] using h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
  let R : ℝ := max (‖a‖ + 1) (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖g^[k] w‖)
  refine mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨R, fun k ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · have hdist : dist (g^[k] w) a < 1 := hN k hk
    have htri : ‖g^[k] w‖ ≤ ‖a‖ + dist (g^[k] w) a := by
      have h := norm_add_le a (g^[k] w - a)
      simpa [dist_eq_norm] using h
    exact (by linarith : ‖g^[k] w‖ ≤ ‖a‖ + 1).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun i ↦ ‖g^[i] w‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)

private lemma mem_escapingSet_of_tendsto_onePoint_infty {g : ℂ → ℂ} {w : ℂ}
    (ht : Tendsto (fun k : ℕ ↦ ((g^[k] w : ℂ) : OnePoint ℂ)) atTop (𝓝 (∞ : OnePoint ℂ))) :
    w ∈ escapingSet g := by
  rw [mem_escapingSet_iff_tendsto_norm_atTop, Filter.tendsto_atTop]
  intro M
  let K : Set (OnePoint ℂ) := OnePoint.some '' closedBall (0 : ℂ) (max M 0)
  have hK_cl : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) (max M 0)).image OnePoint.continuous_coe).isClosed
  have hinf_notK : (∞ : OnePoint ℂ) ∉ K := by
    rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu
  filter_upwards [ht (hK_cl.isOpen_compl.mem_nhds hinf_notK)] with k hk
  by_contra hlt; push Not at hlt
  refine hk ⟨g^[k] w, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact hlt.le.trans (le_max_left M 0)

private lemma not_periodic_fatouComponent_subset_bungeeSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) {w₀ : ℂ} (hw₀F : w₀ ∈ fatouSet f)
    {p : ℕ} (hp : 0 < p)
    (hper : MapsTo (f^[p]) (connectedComponentIn (fatouSet f) w₀)
      (connectedComponentIn (fatouSet f) w₀))
    (hsub : connectedComponentIn (fatouSet f) w₀ ⊆ bungeeSet f) : False := by
  let V : Set ℂ := connectedComponentIn (fatouSet f) w₀
  let E : Set (OnePoint ℂ) := {(∞ : OnePoint ℂ)}
  let F : OnePoint ℂ → OnePoint ℂ := onePointExtend f
  let V' : Set (OnePoint ℂ) := OnePoint.some '' V
  have hk : IsClassK E F := isClassK_onePointExtend_of_isTranscendentalEntire hf
  have hdom : (iterateDom E F p)ᶜ = E := iterateDom_onePointExtend_infty hp
  have hsf_eq : sphereFatouSet E F = OnePoint.some '' fatouSet f := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun hx ↦ sphereFatouSet_subset_compl E F hx (mem_singleton _)) ?_
      rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu
    | coe z =>
      constructor
      · intro hz
        exact ⟨z, (onePointSome_preimage_sphereFatouSet_eq hf.differentiable) ▸ hz, rfl⟩
      · rintro ⟨u, hu, huz⟩
        obtain rfl := OnePoint.coe_injective huz
        rwa [← onePointSome_preimage_sphereFatouSet_eq hf.differentiable] at hu
  have hV'_eq : V' = connectedComponentIn (sphereFatouSet E F) (w₀ : OnePoint ℂ) := by
    rw [hsf_eq]
    refine Subset.antisymm ?_ ?_
    · exact (isPreconnected_connectedComponentIn.image OnePoint.some
        OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        ⟨w₀, mem_connectedComponentIn hw₀F, rfl⟩
        (image_mono (connectedComponentIn_subset _ _))
    · let C := connectedComponentIn (OnePoint.some '' fatouSet f) (w₀ : OnePoint ℂ)
      have hC_sub : C ⊆ OnePoint.some '' fatouSet f := connectedComponentIn_subset _ _
      have hC_src : C ⊆ OnePoint.affineChart.source := by
        intro x hx; rw [OnePoint.affineChart_source]
        obtain ⟨u, -, rfl⟩ := hC_sub hx; exact OnePoint.coe_ne_infty u
      have hpre_sub : OnePoint.affineChart '' C ⊆ fatouSet f := by
        rintro _ ⟨x, hxC, rfl⟩
        obtain ⟨u, huF, rfl⟩ := hC_sub hxC
        rwa [OnePoint.affineChart_coe]
      have hpre_conn : IsPreconnected (OnePoint.affineChart '' C) :=
        isPreconnected_connectedComponentIn.image OnePoint.affineChart
          (OnePoint.affineChart.continuousOn_toFun.mono hC_src)
      have hw₀_mem : w₀ ∈ OnePoint.affineChart '' C :=
        ⟨(w₀ : OnePoint ℂ), mem_connectedComponentIn ⟨w₀, hw₀F, rfl⟩, OnePoint.affineChart_coe w₀⟩
      have hsubV : OnePoint.affineChart '' C ⊆ V :=
        hpre_conn.subset_connectedComponentIn hw₀_mem hpre_sub
      intro x hxC
      obtain ⟨u, -, rfl⟩ := hC_sub hxC
      exact ⟨u, hsubV ⟨(u : OnePoint ℂ), hxC, OnePoint.affineChart_coe u⟩, rfl⟩
  have hV'_fc : IsFatouComponent E F V' :=
    ⟨(w₀ : OnePoint ℂ), by rw [hsf_eq]; exact ⟨w₀, hw₀F, rfl⟩, hV'_eq⟩
  have hV'_per : IsPeriodicFatouComponent E F V' p := by
    refine ⟨hp, hV'_fc, ?_⟩
    rintro _ ⟨z, hzV, rfl⟩
    rw [onePointExtend_iterate_coe]
    exact ⟨f^[p] z, hper hzV, rfl⟩
  have hV'_inv : IsInvariantFatouComponent E (F^[p]) V' :=
    hdom ▸ hk.isInvariantFatouComponent_iterate hV'_per
  have hk_p : IsClassK E (F^[p]) := hdom ▸ hk.iterate p
  have hnm_p : ¬ IsMobiusSphere (F^[p]) := fun hmob ↦
    Set.singleton_ne_empty (∞ : OnePoint ℂ) (hk_p.isMobiusSphere_iff_empty_and_injective.mp hmob).1
  have hFp_iter : ∀ (z : ℂ) (k : ℕ),
      (F^[p])^[k] (z : OnePoint ℂ) = ((f^[p])^[k] z : OnePoint ℂ) := fun z k ↦ by
    rw [← Function.iterate_mul, ← Function.iterate_mul, onePointExtend_iterate_coe]
  have hK_eq : filledJuliaSet (f^[p]) = filledJuliaSet f :=
    filledJuliaSet_iterate_of_continuous hf.differentiable.continuous hp
  have hI_eq : escapingSet (f^[p]) = escapingSet f :=
    escapingSet_iterate_of_continuous hf.differentiable.continuous hp
  rcases bakerDominguezHerring_classification_invariantFatouComponent hk_p hnm_p hV'_inv with
    hA | hP | hS | hH | hB
  · obtain ⟨_, x₀, hx₀V', _, _, htend⟩ := hA
    obtain ⟨a, -, rfl⟩ := hx₀V'
    have ht := (htend (w₀ : OnePoint ℂ) ⟨w₀, mem_connectedComponentIn hw₀F, rfl⟩).congr
      (hFp_iter w₀)
    exact (hsub (mem_connectedComponentIn hw₀F)).1
      (hK_eq ▸ mem_filledJuliaSet_of_tendsto_onePoint_coe ht)
  · obtain ⟨_, x₀, ⟨_, hx₀Ec⟩, _, htend⟩ := hP
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx₀Ec
    have ht := (htend (w₀ : OnePoint ℂ) ⟨w₀, mem_connectedComponentIn hw₀F, rfl⟩).congr
      (hFp_iter w₀)
    exact (hsub (mem_connectedComponentIn hw₀F)).1
      (hK_eq ▸ mem_filledJuliaSet_of_tendsto_onePoint_coe ht)
  · obtain ⟨_, φ, _, _, hbij, _, hconj⟩ := hS
    obtain ⟨a, haV, ha_eq⟩ := hbij.mapsTo (Metric.mem_ball_self zero_lt_one)
    have hfix : f^[p] a = a := by
      have h1 : F^[p] (φ 0) = φ 0 := by simpa using hconj 0 (Metric.mem_ball_self zero_lt_one)
      rw [← ha_eq, onePointExtend_iterate_coe] at h1
      exact OnePoint.coe_injective h1
    have haK : a ∈ filledJuliaSet (f^[p]) :=
      mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖a‖, fun k ↦ by
        rw [Function.IsFixedPt.iterate hfix k]⟩
    exact (hsub haV).1 (hK_eq ▸ haK)
  · obtain ⟨_, r, φ, θ, hr0, hr1, _, hbij, hmd, hconj⟩ := hH
    let ρ : ℝ := (r + 1) / 2
    have hr_lt : r < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := hr0.trans hr_lt
    let A : Set ℂ := {u : ℂ | r < ‖u‖ ∧ ‖u‖ < 1}
    let S : Set ℂ := Metric.sphere (0 : ℂ) ρ
    have hSA : S ⊆ A := fun u hu ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hu
      exact ⟨hu ▸ hr_lt, hu ▸ hρ_lt⟩
    have hφS_cpt : IsCompact (φ '' S) :=
      (isCompact_sphere (0 : ℂ) ρ).image_of_continuousOn (hmd.continuousOn.mono hSA)
    have hφS_src : φ '' S ⊆ OnePoint.affineChart.source := by
      rintro _ ⟨u, huS, rfl⟩
      obtain ⟨z, -, hz⟩ := hbij.mapsTo (hSA huS)
      rw [← hz, OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
    have hK_bdd : Bornology.IsBounded (OnePoint.affineChart '' (φ '' S)) :=
      (hφS_cpt.image_of_continuousOn
        (OnePoint.affineChart.continuousOn_toFun.mono hφS_src)).isBounded
    let u₀ : ℂ := (ρ : ℂ)
    have hu₀S : u₀ ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right]
      simpa [u₀, Complex.norm_real, Real.norm_eq_abs] using abs_of_pos hρ_pos
    obtain ⟨a, haV, ha_eq⟩ := hbij.mapsTo (hSA hu₀S)
    let rot : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
    have hrot_norm : ‖rot‖ = 1 := by
      dsimp [rot]
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * θ * Complex.I).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    have hrot_mem : ∀ k : ℕ, rot ^ k * u₀ ∈ S := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, hrot_norm, one_pow, one_mul]
      simpa [S, Metric.mem_sphere, dist_zero_right] using hu₀S
    have hiter_eq : ∀ k : ℕ, (F^[p])^[k] (φ u₀) = φ (rot ^ k * u₀) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hconj _ (hSA (hrot_mem k)), pow_succ']
        congr 1; dsimp only [rot]; ring
    have haK : a ∈ filledJuliaSet (f^[p]) := by
      refine mem_filledJuliaSet_iff.mpr (hK_bdd.subset ?_)
      rintro _ ⟨k, rfl⟩
      have hk_eq : ((f^[p])^[k] a : OnePoint ℂ) = φ (rot ^ k * u₀) := by
        rw [← hFp_iter a k, ha_eq, hiter_eq k]
      exact ⟨φ (rot ^ k * u₀), ⟨rot ^ k * u₀, hrot_mem k, rfl⟩,
        by rw [← hk_eq, OnePoint.affineChart_coe]⟩
    exact (hsub haV).1 (hK_eq ▸ haK)
  · obtain ⟨_, x₀, ⟨_, hx₀E⟩, htend⟩ := hB
    have hx₀_inf : x₀ = ∞ := mem_singleton_iff.mp hx₀E
    subst hx₀_inf
    have ht := (htend (w₀ : OnePoint ℂ) ⟨w₀, mem_connectedComponentIn hw₀F, rfl⟩).congr
      (hFp_iter w₀)
    exact (hsub (mem_connectedComponentIn hw₀F)).2
      (hI_eq ▸ mem_escapingSet_of_tendsto_onePoint_infty ht)

/-- **Osborne--Sixsmith oscillatory wandering domain theorem**: if a Fatou component of an entire
map $f : \mathbb{C} \to \mathbb{C}$ intersects $BU(f)$, then it is an oscillatory wandering
domain (in particular, it is non-preperiodic and contained in $BU(f)$). -/
theorem isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f)
    (hne : (connectedComponentIn (fatouSet f) z₀ ∩ bungeeSet f).Nonempty) :
    IsOscillatoryWanderingDomain f (connectedComponentIn (fatouSet f) z₀) := by
  let U : Set ℂ := connectedComponentIn (fatouSet f) z₀
  have hU_subB : U ⊆ bungeeSet f := subset_bungeeSet_of_inter_bungeeSet_nonempty hf hz₀ hne
  have hf_trans : Complex.IsTranscendentalEntire f := by
    refine ⟨hf, fun P hP ↦ ?_⟩
    obtain ⟨w, -, hwB⟩ := hne
    have hbe : bungeeSet f = ∅ := by
      have : f = fun z ↦ P.eval z := hP
      rw [this, bungeeSet_polynomial_eval]
    rw [hbe] at hwB
    exact hwB
  have hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := by
    by_contra hnone; push Not at hnone
    exact hf_trans.ne_polynomial_eval (Polynomial.C (f 0)) (funext fun z ↦ by simp [hnone z 0])
  have hmaps_F : MapsTo f (fatouSet f) (fatouSet f) := mapsTo_fatouSet_of_nonconstant hf hnc
  have hmaps_iter_F : ∀ n : ℕ, MapsTo (f^[n]) (fatouSet f) (fatouSet f) := fun n ↦
    hmaps_F.iterate n
  have hmaps_U : ∀ n : ℕ, MapsTo (f^[n]) U (fatouSet f) := fun n ↦
    (hmaps_iter_F n).mono_left (connectedComponentIn_subset _ _)
  have hcomp_eq : ∀ (n : ℕ) {z : ℂ}, z ∈ U →
      connectedComponentIn (fatouSet f) (f^[n] z) =
        connectedComponentIn (fatouSet f) (f^[n] z₀) := fun n z hzU ↦ by
    have hpre : IsPreconnected (f^[n] '' U) :=
      isPreconnected_connectedComponentIn.image (f^[n]) (hf.iterate n).continuous.continuousOn
    have hsub : f^[n] '' U ⊆ connectedComponentIn (fatouSet f) (f^[n] z₀) :=
      hpre.subset_connectedComponentIn ⟨z₀, mem_connectedComponentIn hz₀, rfl⟩
        (image_subset_iff.mpr (hmaps_U n))
    exact (connectedComponentIn_eq (hsub ⟨z, hzU, rfl⟩)).symm
  have hmaps_B : ∀ n : ℕ, MapsTo (f^[n]) (bungeeSet f) (bungeeSet f) := fun n ↦
    (show MapsTo f (bungeeSet f) (bungeeSet f) from fun z hz ↦
      (Set.ext_iff.mp (preimage_bungeeSet_eq f) z).mpr hz).iterate n
  refine ⟨⟨⟨z₀, hz₀, rfl⟩, hmaps_U, fun m n hmn z₁ hz₁ z₂ hz₂ ↦ ?_⟩, hU_subB⟩
  rw [hcomp_eq m hz₁, hcomp_eq n hz₂, Set.disjoint_left]
  intro y hym hyn
  have hU_mn : connectedComponentIn (fatouSet f) (f^[m] z₀) =
      connectedComponentIn (fatouSet f) (f^[n] z₀) := by
    rw [connectedComponentIn_eq hym, ← connectedComponentIn_eq hyn]
  have haux : ∀ {a b : ℕ}, a < b →
      connectedComponentIn (fatouSet f) (f^[a] z₀) =
        connectedComponentIn (fatouSet f) (f^[b] z₀) → False := by
    intro a b hab heq
    let p : ℕ := b - a
    have hp : 0 < p := Nat.sub_pos_of_lt hab
    have hwaF : f^[a] z₀ ∈ fatouSet f := hmaps_U a (mem_connectedComponentIn hz₀)
    have hwbF : f^[b] z₀ ∈ fatouSet f := hmaps_U b (mem_connectedComponentIn hz₀)
    have hwaB : f^[a] z₀ ∈ bungeeSet f :=
      hmaps_B a (hU_subB (mem_connectedComponentIn hz₀))
    let V : Set ℂ := connectedComponentIn (fatouSet f) (f^[a] z₀)
    have hVB : V ⊆ bungeeSet f :=
      subset_bungeeSet_of_inter_bungeeSet_nonempty hf hwaF
        ⟨f^[a] z₀, mem_connectedComponentIn hwaF, hwaB⟩
    have hfp_wa : f^[p] (f^[a] z₀) ∈ V := by
      dsimp only [V]
      rw [← Function.iterate_add_apply, show p + a = b by omega, heq]
      exact mem_connectedComponentIn hwbF
    have hper : MapsTo (f^[p]) V V := by
      have hpre : IsPreconnected (f^[p] '' V) :=
        isPreconnected_connectedComponentIn.image (f^[p]) (hf.iterate p).continuous.continuousOn
      have hsub : f^[p] '' V ⊆ connectedComponentIn (fatouSet f) (f^[p] (f^[a] z₀)) :=
        hpre.subset_connectedComponentIn ⟨f^[a] z₀, mem_connectedComponentIn hwaF, rfl⟩
          (image_subset_iff.mpr ((hmaps_iter_F p).mono_left (connectedComponentIn_subset _ _)))
      rw [← connectedComponentIn_eq hfp_wa] at hsub
      exact fun z hz ↦ hsub ⟨z, hz, rfl⟩
    exact not_periodic_fatouComponent_subset_bungeeSet hf_trans hwaF hp hper hVB
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact haux hlt hU_mn
  · exact haux hgt hU_mn.symm

/-- **Bungee-in-Julia criterion**: if an entire map $f : \mathbb{C} \to \mathbb{C}$ admits no
oscillatory wandering domains, then $BU(f) \subseteq \mathcal{J}(f)$. -/
theorem bungeeSet_subset_juliaSet_of_no_oscillatoryWanderingDomain {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hno : ∀ U : Set ℂ, ¬ IsOscillatoryWanderingDomain f U) :
    bungeeSet f ⊆ juliaSet f := by
  intro z₀ hz₀B; by_contra hz₀J; rw [mem_juliaSet_iff, not_not] at hz₀J
  exact hno _ (isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty hf hz₀J
    ⟨z₀, mem_connectedComponentIn hz₀J, hz₀B⟩)

private lemma mem_fatouSet_inv_sq_of_norm_lt_one {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    w ∈ fatouSet (fun z : ℂ ↦ (z ^ 2)⁻¹) := by
  let f : ℂ → ℂ := fun z ↦ (z ^ 2)⁻¹
  let r : ℝ := min (‖w‖ / 2) ((1 - ‖w‖) / 2)
  have hr : 0 < r := lt_min (half_pos hw0) (half_pos (sub_pos.mpr hw1))
  let a : ℝ := ‖w‖ + r
  have ha_pos : 0 < a := add_pos hw0 hr
  have ha_lt : a < 1 := by
    have : r ≤ (1 - ‖w‖) / 2 := min_le_right _ _
    dsimp [a]; linarith
  have hball_bounds : ∀ z ∈ ball w r, 0 < ‖z‖ ∧ ‖z‖ < a := fun z hz ↦ by
    have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hr1 : r ≤ ‖w‖ / 2 := min_le_left _ _
    have htri1 : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
      have h := norm_add_le z (w - z)
      simpa [norm_sub_rev] using h
    have htri2 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      have h := norm_add_le w (z - w)
      simpa using h
    exact ⟨by linarith, by dsimp [a]; linarith⟩
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (f^[n]) (ball w r) := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have heq : f^[k + k] = fun z : ℂ ↦ z ^ (4 ^ k) := by
        funext z; rw [← two_mul, inv_sq_iterate_even]
      rw [heq]; exact (differentiable_pow (4 ^ k)).differentiableOn
    · have heq : f^[2 * k + 1] = fun z : ℂ ↦ (z ^ (2 * 4 ^ k))⁻¹ := by
        funext z; exact inv_sq_iterate_odd z k
      rw [heq]
      intro z hz
      exact ((differentiable_pow (2 * 4 ^ k) z).inv
        (pow_ne_zero _ (norm_pos_iff.mp (hball_bounds z hz).1))).differentiableWithinAt
  have hconn : IsConnected (ball w r) := (convex_ball w r).isConnected ⟨w, mem_ball_self hr⟩
  refine ⟨ball w r, isOpen_ball, hconn, mem_ball_self hr, fun g hg ↦ ?_⟩
  choose k hk using hg
  by_cases hbdd : ∃ M : ℕ, ∀ j : ℕ, k j ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    have hinf : ∃ N ≤ M, {j : ℕ | k j = N}.Infinite := by
      by_contra hnone; push Not at hnone
      have hfin : (⋃ N ≤ M, {j : ℕ | k j = N}).Finite := (Set.finite_Iic M).biUnion hnone
      rw [show (⋃ N ≤ M, {j : ℕ | k j = N}) = Set.univ by ext j; simp [hM j]] at hfin
      exact Set.infinite_univ hfin
    obtain ⟨N, -, hN_inf⟩ := hinf
    let φ : ℕ → ℕ := Nat.nth (fun j ↦ k j = N)
    refine ⟨φ, Nat.nth_strictMono hN_inf, Or.inl ⟨f^[N], hdiff N, ?_⟩⟩
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    refine ⟨univ, univ_mem, Eventually.of_forall fun l u _ ↦ ?_⟩
    rw [← hk (φ l), Nat.nth_mem_of_infinite hN_inf l, dist_self]
    exact hε
  · push Not at hbdd
    have hstep : ∀ p : ℕ × ℕ, ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 < q.2 ∧ k q.1 = q.2 := fun p ↦ by
      let M : ℕ := max p.2 (Finset.sup' (Finset.range (p.1 + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ p.1)⟩ k)
      obtain ⟨j, hj⟩ := hbdd M
      refine ⟨(j, k j), ?_, (le_max_left _ _).trans_lt hj, rfl⟩
      by_contra hle; push Not at hle
      exact hj.not_ge ((Finset.le_sup' k
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _))
    choose nxt hnxt using hstep
    let seq : ℕ → ℕ × ℕ := Nat.rec (0, k 0) fun _ prev ↦ nxt prev
    let ψ : ℕ → ℕ := fun l ↦ (seq l).1
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun l ↦ (hnxt (seq l)).1
    have hk_eq : ∀ l : ℕ, k (ψ l) = (seq l).2 := fun l ↦ by
      cases l with
      | zero => rfl
      | succ l => exact (hnxt (seq l)).2.2
    have hkψ : StrictMono (k ∘ ψ) := strictMono_nat_of_lt_succ fun l ↦ by
      simp only [Function.comp_apply, hk_eq]
      exact (hnxt (seq l)).2.1
    by_cases heven : {l : ℕ | Even (k (ψ l))}.Infinite
    · let α : ℕ → ℕ := Nat.nth (fun l ↦ Even (k (ψ l)))
      have hα : StrictMono α := Nat.nth_strictMono heven
      refine ⟨ψ ∘ α, hψ.comp hα, Or.inl ⟨fun _ ↦ 0, differentiableOn_const 0, ?_⟩⟩
      refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha_lt
      obtain ⟨L, hL⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp (hkψ.comp hα).tendsto_atTop (2 * N))
      refine eventually_atTop.mpr ⟨L, fun l hl z hz ↦ ?_⟩
      obtain ⟨m, hm⟩ := Nat.nth_mem_of_infinite heven l
      change k (ψ (α l)) = m + m at hm
      have h2m : k (ψ (α l)) = 2 * m := by omega
      have hge : N ≤ m := by
        have := hL l hl
        dsimp only [Function.comp_apply] at this
        omega
      have h4m : N ≤ 4 ^ m := hge.trans (Nat.lt_pow_self (by omega : 1 < 4)).le
      have hgz : g (ψ (α l)) z = z ^ (4 ^ m) := by
        rw [← hk (ψ (α l)), h2m]; dsimp only; exact inv_sq_iterate_even z m
      change dist 0 (g (ψ (α l)) z) < ε
      rw [hgz, dist_zero_left, norm_pow]
      calc ‖z‖ ^ (4 ^ m) ≤ a ^ (4 ^ m) :=
            pow_le_pow_left₀ (norm_nonneg z) (hball_bounds z hz).2.le _
        _ ≤ a ^ N := pow_le_pow_of_le_one ha_pos.le ha_lt.le h4m
        _ < ε := hN
    · have hodd : {l : ℕ | Odd (k (ψ l))}.Infinite := by
        by_contra hnot_odd
        have hfin : ({l : ℕ | Even (k (ψ l))} ∪ {l : ℕ | Odd (k (ψ l))}).Finite :=
          (Set.not_infinite.mp heven).union (Set.not_infinite.mp hnot_odd)
        have huniv : {l : ℕ | Even (k (ψ l))} ∪ {l : ℕ | Odd (k (ψ l))} = Set.univ := by
          ext l; simp [Nat.even_or_odd]
        rw [huniv] at hfin
        exact Set.infinite_univ hfin
      let α : ℕ → ℕ := Nat.nth (fun l ↦ Odd (k (ψ l)))
      have hα : StrictMono α := Nat.nth_strictMono hodd
      refine ⟨ψ ∘ α, hψ.comp hα, Or.inr fun K hKV _ M ↦ ?_⟩
      have ha_inv : 1 < a⁻¹ := (one_lt_inv₀ ha_pos).mpr ha_lt
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha_inv) M)
      obtain ⟨L, hL⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp (hkψ.comp hα).tendsto_atTop (2 * N + 1))
      refine eventually_atTop.mpr ⟨L, fun l hl z hz ↦ ?_⟩
      obtain ⟨m, hm⟩ := Nat.nth_mem_of_infinite hodd l
      change k (ψ (α l)) = 2 * m + 1 at hm
      have hge : N ≤ m := by
        have := hL l hl
        dsimp only [Function.comp_apply] at this
        omega
      have h24m : N ≤ 2 * 4 ^ m := by
        have h4m : m < 4 ^ m := Nat.lt_pow_self (by omega : 1 < 4)
        omega
      have hgz : g (ψ (α l)) z = (z ^ (2 * 4 ^ m))⁻¹ := by
        rw [← hk (ψ (α l)), hm]; dsimp only; exact inv_sq_iterate_odd z m
      have hz_pos : 0 < ‖z‖ := (hball_bounds z (hKV hz)).1
      have hz_lt : ‖z‖ < a := (hball_bounds z (hKV hz)).2
      have hinv_le : a⁻¹ ≤ ‖z‖⁻¹ := (inv_le_inv₀ ha_pos hz_pos).mpr hz_lt.le
      change M ≤ ‖g (ψ (α l)) z‖
      rw [hgz, norm_inv, norm_pow, ← inv_pow]
      calc M ≤ (a⁻¹) ^ N := hN N le_rfl
        _ ≤ (a⁻¹) ^ (2 * 4 ^ m) := pow_le_pow_right₀ ha_inv.le h24m
        _ ≤ (‖z‖⁻¹) ^ (2 * 4 ^ m) := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) hinv_le _

/-- Concrete witness that $1 / 2$ belongs to the Fatou set of $z \mapsto (z^2)^{-1}$. -/
theorem one_half_mem_fatouSet_inv_sq : (1 / 2 : ℂ) ∈ fatouSet (fun z : ℂ ↦ (z ^ 2)⁻¹) :=
  mem_fatouSet_inv_sq_of_norm_lt_one (by norm_num) (by norm_num)

/-- **Period-2 non-wandering witness**: for $f_0(z) = (z^2)^{-1}$, no subset $U \subseteq
\mathbb{C}$ containing $1 / 2$ (in particular, the Fatou component of $1 / 2$) is a wandering
domain, since $1 / 2$ and $f_0^{[2]}(1 / 2) = 1 / 16$ lie in the same Fatou component. -/
theorem not_isWanderingDomain_inv_sq {U : Set ℂ} (hU : (1 / 2 : ℂ) ∈ U) :
    ¬ IsWanderingDomain (fun z : ℂ ↦ (z ^ 2)⁻¹) U := by
  let f : ℂ → ℂ := fun z ↦ (z ^ 2)⁻¹
  intro hW
  let S : Set ℂ := ((↑) : ℝ → ℂ) '' Icc (1 / 16 : ℝ) (1 / 2)
  have hS_sub : S ⊆ fatouSet f := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine mem_fatouSet_inv_sq_of_norm_lt_one ?_ ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hS_conn : IsPreconnected S :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hhalf_S : (1 / 2 : ℂ) ∈ S := ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hf2 : f^[2] (1 / 2 : ℂ) = (1 / 16 : ℂ) := by
    have := inv_sq_iterate_even (1 / 2 : ℂ) 1
    simpa [f] using by norm_num [this]
  have hf2_S : f^[2] (1 / 2 : ℂ) ∈ S := by
    rw [hf2]; exact ⟨1 / 16, ⟨le_rfl, by norm_num⟩, by norm_num⟩
  have hS_comp : S ⊆ connectedComponentIn (fatouSet f) (1 / 2 : ℂ) :=
    hS_conn.subset_connectedComponentIn hhalf_S hS_sub
  have hcomp_eq : connectedComponentIn (fatouSet f) (f^[2] (1 / 2 : ℂ)) =
      connectedComponentIn (fatouSet f) (1 / 2 : ℂ) :=
    (connectedComponentIn_eq (hS_comp hf2_S)).symm
  have hdisj := hW.2.2 0 2 (by omega) (1 / 2) hU (1 / 2) hU
  rw [Function.iterate_zero, id_eq, hcomp_eq] at hdisj
  exact Set.disjoint_left.mp hdisj
    (mem_connectedComponentIn one_half_mem_fatouSet_inv_sq)
    (mem_connectedComponentIn one_half_mem_fatouSet_inv_sq)

/-- **Sharpness witness for entirety**: although $1 / 2 \in \mathcal{F}(f_0) \cap BU(f_0)$ for
$f_0(z) = (z^2)^{-1}$, no subset containing $1 / 2$ is an oscillatory wandering domain of $f_0$. -/
theorem not_isOscillatoryWanderingDomain_inv_sq {U : Set ℂ} (hU : (1 / 2 : ℂ) ∈ U) :
    ¬ IsOscillatoryWanderingDomain (fun z : ℂ ↦ (z ^ 2)⁻¹) U :=
  fun h ↦ not_isWanderingDomain_inv_sq hU h.1

end OscillatoryWanderingDomains

/-! ### Compact Fatou Orbit-Closure Lemma -/

section CompactOrbitClosure

/-- **Uniform local boundedness on $\mathcal{F}(f) \cap K(f)$**: for an entire map
$f : \mathbb{C} \to \mathbb{C}$, every point $z_0 \in \mathcal{F}(f) \cap K(f)$ admits a
neighborhood $U \in \mathcal{N}(z_0)$ on which all forward iterates $f^{[n]}$ are uniformly
bounded. -/
theorem exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f ∩ filledJuliaSet f) :
    ∃ U ∈ 𝓝 z₀, ∃ C : ℝ, ∀ n : ℕ, ∀ z ∈ U, ‖f^[n] z‖ ≤ C := by
  obtain ⟨hz₀F, hz₀K⟩ := hz₀
  obtain ⟨V, hVo, _, hz₀V, hVext⟩ := isExtendedNormalAt_iff.mp (mem_fatouSet_iff.mp hz₀F)
  obtain ⟨R, hR⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hz₀K
  have hnorm : IsNormalFamilyOn (Set.range fun n : ℕ ↦ f^[n]) V := fun g hg ↦ by
    obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := (isExtendedNormalOn_iff.mp hVext) g hg
    · exact ⟨φ, h, hφ, hh_diff, hh_conv⟩
    · exfalso
      obtain ⟨l, hl⟩ := ((tendstoLocallyUniformlyCoboundedOn_iff.mp hesc) {z₀}
        (singleton_subset_iff.mpr hz₀V) isCompact_singleton (R + 1)).exists
      obtain ⟨n, hn⟩ := hg (φ l)
      have hle : R + 1 ≤ ‖g (φ l) z₀‖ := hl z₀ (mem_singleton z₀)
      rw [← hn] at hle; linarith [hR n]
  have hbdd := (isNormalFamilyOn_iff_isLocallyBoundedOn hVo
    (by rintro _ ⟨n, rfl⟩; exact (hf.iterate n).differentiableOn)).mp hnorm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo z₀ hz₀V
  obtain ⟨C, hC⟩ := (TauCeti.isLocallyBoundedOn_def.mp hbdd) (closedBall z₀ (r / 2))
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (isCompact_closedBall z₀ (r / 2))
  exact ⟨ball z₀ (r / 2), ball_mem_nhds z₀ (half_pos hr), C, fun n z hz ↦
    hC ⟨f^[n], ⟨n, rfl⟩⟩ z (ball_subset_closedBall hz)⟩

/-- **Compact Fatou orbit-closure lemma**: if $f, g : \mathbb{C} \to \mathbb{C}$ commute, $f$ is
entire, $z_0 \in K(g)$, and $\overline{\{g^{[n]}(z_0) \mid n \in \mathbb{N}\}} \subseteq
\mathcal{F}(f) \cap K(f)$, then $z_0 \in K(f \circ g)$. -/
theorem filledJuliaSet_inter_subset_comp_of_closure_subset_fatouSet
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hcomm : Function.Commute f g)
    {z₀ : ℂ} (hg : z₀ ∈ filledJuliaSet g)
    (hcls : closure (Set.range fun n : ℕ ↦ g^[n] z₀) ⊆ fatouSet f ∩ filledJuliaSet f) :
    z₀ ∈ filledJuliaSet (f ∘ g) := by
  let K : Set ℂ := closure (Set.range fun n : ℕ ↦ g^[n] z₀)
  have hK_cpt : IsCompact K := (mem_filledJuliaSet_iff.mp hg).isCompact_closure
  have hcov_pt : ∀ w ∈ K, ∃ U : Set ℂ, IsOpen U ∧ w ∈ U ∧ ∃ C : ℝ,
      ∀ n : ℕ, ∀ x ∈ U, ‖f^[n] x‖ ≤ C := fun w hw ↦ by
    obtain ⟨U₀, hU₀, C, hC⟩ :=
      exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet hf (hcls hw)
    obtain ⟨U, hUU₀, hUo, hwU⟩ := _root_.mem_nhds_iff.mp hU₀
    exact ⟨U, hUo, hwU, C, fun n x hx ↦ hC n x (hUU₀ hx)⟩
  choose U hUo hwU C hC using fun w : K ↦ hcov_pt w.1 w.2
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U (fun w ↦ hUo w)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hwU ⟨z, hz⟩⟩
  have hs_ne : s.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    simpa [hne] using hs (subset_closure ⟨0, rfl⟩)
  let B : ℝ := s.sup' hs_ne C
  refine mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨B, fun n ↦ ?_⟩
  rw [hcomm.comp_iterate n, Function.comp_apply]
  obtain ⟨w, hw_s, hgn_Uw⟩ := mem_iUnion₂.mp (hs (subset_closure ⟨n, rfl⟩))
  exact (hC w n _ hgn_Uw).trans (Finset.le_sup' C hw_s)

end CompactOrbitClosure

end Dynamics
