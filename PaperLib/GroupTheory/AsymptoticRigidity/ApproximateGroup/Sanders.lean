module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SmallTripling
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Transfer

/-!
# Universe Reduction, Ruzsa Covering, and Sanders's Theorem

Additive-combinatorial foundations for the ultraproduct / Lie-model proof of the
Breuillard–Green–Tao structure theorem:

* Universe reduction `Group.breuillardGreenTaoCosetNilprogression_of_type_zero` via countable
  embedding of `Subgroup.closure A` and injective pushforward of normal-form coset nilprogressions.
* Left and right Ruzsa covering lemmas (`Group.exists_ruzsa_cover_left`,
  `Group.exists_ruzsa_cover_right_one_mem`) for large symmetric subsets inside `A ^ 4`.
* Elementary Hoeffding even-moment inequality (`Group.hoeffding_even_moment`) for finite centered
  averages.
* Sanders's Croot–Sisask `L^{2p}` almost-periodicity theorem (`Group.exists_sanders_subset`)
  producing large symmetric subsets `S ⊆ A ^ 2` with `S ^ m ⊆ A ^ 4`, upgraded via small tripling
  to approximate subgroups (`Group.exists_sanders_approxSubgroup`).
-/

@[expose] public section

open Set Finset
open scoped Pointwise commutatorElement BigOperators

namespace Group

/-! ### Injective Pushforward and Universe Reduction -/

section UniverseReduction

variable {G₀ G : Type*} [Group G₀] [Group G]

private def normalizerMapOfInj {ι : G₀ →* G} (_hι : Function.Injective ι) (H₀ : Subgroup G₀) :
    Subgroup.normalizer (H₀ : Set G₀) →* Subgroup.normalizer ((H₀.map ι : Subgroup G) : Set G) where
  toFun g :=
    ⟨ι g.1, Subgroup.mem_normalizer_iff.mpr fun x ↦ by
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨g.1 * h * g.1⁻¹, ?_, by simp⟩
        exact (Subgroup.mem_normalizer_iff.mp g.2 h).mp hh
      · rintro ⟨h, hh, hEq⟩
        refine ⟨g.1⁻¹ * h * g.1, ?_, ?_⟩
        · have hg := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ g.2) h).mp hh
          simpa [inv_inv] using hg
        · calc ι (g.1⁻¹ * h * g.1) = (ι g.1)⁻¹ * ι h * ι g.1 := by simp
            _ = (ι g.1)⁻¹ * (ι g.1 * x * (ι g.1)⁻¹) * ι g.1 := by rw [hEq]
            _ = x := by group⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' a b := Subtype.ext (map_mul ι a.1 b.1)

private def normalizerQuotientMapOfInj {ι : G₀ →* G} (hι : Function.Injective ι)
    (H₀ : Subgroup G₀) : H₀.normalizerQuotient →* (H₀.map ι).normalizerQuotient :=
  H₀.normalizerQuotientLift
    ((H₀.map ι).normalizerQuotientMk.comp (normalizerMapOfInj hι H₀))
    (fun g hg ↦ by
      rw [MonoidHom.comp_apply, Subgroup.normalizerQuotientMk_eq_one_iff]
      exact ⟨g.1, hg, rfl⟩)

private theorem normalizerQuotientMapOfInj_injective {ι : G₀ →* G} (hι : Function.Injective ι)
    (H₀ : Subgroup G₀) : Function.Injective (normalizerQuotientMapOfInj hι H₀) := by
  unfold normalizerQuotientMapOfInj
  rw [Subgroup.normalizerQuotientLift_injective_iff]
  intro g
  rw [MonoidHom.comp_apply, Subgroup.normalizerQuotientMk_eq_one_iff]
  constructor
  · rintro ⟨h, hh, hEq⟩
    exact hι hEq ▸ hh
  · intro hg
    exact ⟨g.1, hg, rfl⟩

private theorem nilprogression_isInNormalForm_map {Q₀ Q : Type*} [Group Q₀] [Group Q]
    {f : Q₀ →* Q} (hf : Function.Injective f) {r s : ℕ} {C : ℝ} {P₀ : Nilprogression Q₀ r}
    (hP₀ : P₀.IsInNormalForm s C) :
    (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).IsInNormalForm s C := by
  rcases hP₀ with ⟨hC, ⟨hscale, hnil⟩, hut, hinj, hvol⟩
  refine ⟨hC, ⟨hscale, ?_⟩, ?_, ?_, ?_⟩
  · have hsub : (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).subgroup = P₀.subgroup.map f := by
      rw [Nilprogression.subgroup_mk, Nilprogression.subgroup_def, MonoidHom.map_closure,
        Set.range_comp]
    rw [hsub]
    exact (isNilpotentOfStep_congr (Subgroup.equivMapOfInjective P₀.subgroup f hf)).mp hnil
  · intro i j hij b₁ b₂
    have hmem := hut i j hij b₁ b₂
    have hcomm : ⁅signedGen (f (P₀.gen i)) b₁, signedGen (f (P₀.gen j)) b₂⁆ =
        f ⁅signedGen (P₀.gen i) b₁, signedGen (P₀.gen j) b₂⁆ := by
      rw [map_commutatorElement, map_signedGen, map_signedGen]
    change ⁅signedGen (f (P₀.gen i)) b₁, signedGen (f (P₀.gen j)) b₂⁆ ∈ _
    rw [hcomm]
    have htail : tailGen (f ∘ P₀.gen) j = f ∘ tailGen P₀.gen j := rfl
    rw [htail, ← image_noncommProgression f]
    exact Set.mem_image_of_mem f hmem
  · intro n₁ hn₁ n₂ hn₂ hEq
    have hev : ∀ n, evalOrderedBox (f ∘ P₀.gen) n = f (evalOrderedBox P₀.gen n) := fun n ↦ by
      rw [evalOrderedBox_def, evalOrderedBox_def, map_list_prod, List.map_ofFn]
      congr 1; ext i; simp
    rw [hev, hev] at hEq
    exact hinj hn₁ hn₂ (hf hEq)
  · have himg : (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).progression = f '' P₀.progression := by
      rw [Nilprogression.progression_mk, Nilprogression.progression_def]
      exact (image_noncommProgression f P₀.gen P₀.scale).symm
    rw [himg, Set.ncard_image_of_injective _ hf]
    exact hvol

/-- Pushing a normal-form coset nilprogression forward along an injective group homomorphism
preserves rank, step, and normal-form constant. -/
theorem IsCosetNilprogressionInNormalForm.image_of_injective {ι : G₀ →* G}
    (hι : Function.Injective ι) {P₀ : Set G₀} {r s : ℕ} {C : ℝ}
    (hP₀ : IsCosetNilprogressionInNormalForm P₀ r s C) :
    IsCosetNilprogressionInNormalForm (ι '' P₀) r s C := by
  rcases hP₀ with ⟨D₀, ⟨hHfin, hQnf⟩, rfl⟩
  let D : CosetNilprogression G r :=
    { finitePart := D₀.finitePart.map ι
      normalizerGen := fun i ↦ normalizerMapOfInj hι D₀.finitePart (D₀.normalizerGen i)
      scale := D₀.scale }
  refine ⟨D, ⟨hHfin.image ι, ?_⟩, ?_⟩
  · have hq : D.quotientProgression =
        Nilprogression.mk (normalizerQuotientMapOfInj hι D₀.finitePart ∘
          D₀.quotientProgression.gen) D₀.quotientProgression.scale := by
      ext i <;> rfl
    rw [hq]
    exact nilprogression_isInNormalForm_map (normalizerQuotientMapOfInj_injective hι D₀.finitePart)
      hQnf
  · rw [CosetNilprogression.carrier_def, CosetNilprogression.carrier_def, Set.image_mul ι]
    have hH : ((D₀.finitePart.map ι : Subgroup G) : Set G) = ι '' (D₀.finitePart : Set G₀) := rfl
    have hamb : D.ambientGen = ι ∘ D₀.ambientGen := rfl
    rw [hH, hamb, ← image_noncommProgression ι]

private def SmallGroupCopy.{u} (H : Type u) [Small.{0} H] : Type 0 := Shrink.{0} H

private noncomputable instance instGroupSmallGroupCopy.{u} (H : Type u) [Group H] [Small.{0} H] :
    Group (SmallGroupCopy H) := (equivShrink H).symm.group

private noncomputable def smallGroupCopyEquiv.{u} (H : Type u) [Group H] [Small.{0} H] :
    SmallGroupCopy H ≃* H :=
  { toEquiv := (equivShrink H).symm
    map_mul' := fun x y ↦ by
      change (equivShrink H).symm ((equivShrink H) ((equivShrink H).symm x *
        (equivShrink H).symm y)) = _
      exact (equivShrink H).symm_apply_apply _ }

private theorem countable_closure_of_finite {A : Set G} (hA : A.Finite) :
    Countable (Subgroup.closure A) := by
  let _ : Countable A := hA.countable.to_subtype
  let eval : List (A × Bool) → Subgroup.closure A := fun w ↦
    (w.map fun p ↦ if p.2 then ⟨p.1.1, Subgroup.subset_closure p.1.2⟩
      else ⟨p.1.1, Subgroup.subset_closure p.1.2⟩⁻¹).prod
  refine Function.Surjective.countable (f := eval) ?_
  rintro ⟨x, hx⟩
  refine Subgroup.closure_induction (p := fun y hy ↦ ∃ w, eval w = ⟨y, hy⟩) ?_ ?_ ?_ ?_ hx
  · intro a ha; exact ⟨[(⟨a, ha⟩, true)], by simp [eval]⟩
  · exact ⟨[], by simp [eval]; rfl⟩
  · rintro y z hy hz ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    exact ⟨w₁ ++ w₂, by simp [eval, List.map_append, List.prod_append, hw₁, hw₂]⟩
  · rintro y hy ⟨w, hw⟩
    refine ⟨(w.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
    have hinv : ∀ l : List (A × Bool),
        eval (l.map fun p ↦ (p.1, !p.2)).reverse = (eval l)⁻¹ := fun l ↦ by
      induction l with
      | nil => simp [eval]
      | cons hd tl ih =>
        simp only [List.map_cons, List.reverse_cons, eval, List.map_append, List.prod_append,
          List.prod_cons, mul_inv_rev] at ih ⊢
        rw [ih]
        cases hd.2 <;> simp
    rw [hinv w, hw]
    rfl

/-- Universe reduction for the Breuillard–Green–Tao coset nilprogression property: proving the
theorem in `Type 0` implies it in every universe `u`. -/
theorem breuillardGreenTaoCosetNilprogression_of_type_zero.{u}
    (h0 : BreuillardGreenTaoCosetNilprogression.{0}) :
    BreuillardGreenTaoCosetNilprogression.{u} := by
  rw [breuillardGreenTaoCosetNilprogression_iff] at h0 ⊢
  intro K hK
  obtain ⟨Ccov, Cnf, R, S, hCcov, hCnf, hS, hmain⟩ := h0 hK
  refine ⟨Ccov, Cnf, R, S, hCcov, hCnf, hS, fun G _ A hAfin hA ↦ ?_⟩
  let H : Subgroup G := Subgroup.closure A
  have _ : Countable H := countable_closure_of_finite hAfin
  obtain ⟨f, hf⟩ := exists_injective_nat H
  have _ : Small.{0} H := ⟨Set.range f, ⟨Equiv.ofInjective f hf⟩⟩
  let G₀ : Type 0 := SmallGroupCopy H
  let eMul : G₀ ≃* H := smallGroupCopyEquiv H
  let ι : G₀ →* G := H.subtype.comp eMul.toMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective.comp eMul.injective
  let A₀ : Set G₀ := ι ⁻¹' A
  have hιA₀ : ι '' A₀ = A := by
    ext g
    simp only [A₀, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hg
      exact ⟨eMul.symm ⟨g, Subgroup.subset_closure hg⟩, by simp [ι, hg], by simp [ι]⟩
  have hA₀fin : A₀.Finite := hAfin.preimage hι.injOn
  have hA₀ : IsApproximateSubgroup K A₀ := by
    rw [isApproximateSubgroup_iff_exists_finite] at hA ⊢
    rcases hA with ⟨_, h1, hinv, X, hXfin, hXcard, hA2⟩
    have h1₀ : (1 : G₀) ∈ A₀ := by change ι 1 ∈ A; rwa [map_one]
    refine ⟨⟨1, h1₀⟩, h1₀, ?_, ι ⁻¹' (X ∩ (H : Set G)), ?_, ?_, ?_⟩
    · ext x; simp only [A₀, Set.mem_inv, Set.mem_preimage, map_inv]
      rw [← Set.mem_inv, hinv]
    · exact (hXfin.subset Set.inter_subset_left).preimage hι.injOn
    · have hle : (ι ⁻¹' (X ∩ (H : Set G))).ncard ≤ X.ncard := by
        calc (ι ⁻¹' (X ∩ (H : Set G))).ncard
            = (ι '' (ι ⁻¹' (X ∩ (H : Set G)))).ncard := (Set.ncard_image_of_injective _ hι).symm
          _ ≤ (X ∩ (H : Set G)).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _)
              (hXfin.subset Set.inter_subset_left)
          _ ≤ X.ncard := Set.ncard_le_ncard Set.inter_subset_left hXfin
      exact (Nat.cast_le.mpr hle).trans hXcard
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have hab : ι a * ι b ∈ A * A := Set.mul_mem_mul ha hb
      rcases Set.mem_mul.mp (hA2 hab) with ⟨x, hx, c, hc, hxc⟩
      have hxH : x ∈ H := by
        have h1' : ι a * ι b ∈ H :=
          H.mul_mem (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)
        have hxEq : x = (ι a * ι b) * c⁻¹ := by rw [← hxc]; group
        rw [hxEq]; exact H.mul_mem h1' (H.inv_mem (Subgroup.subset_closure hc))
      let x₀ : G₀ := eMul.symm ⟨x, hxH⟩
      let c₀ : G₀ := eMul.symm ⟨c, Subgroup.subset_closure hc⟩
      have hx₀ : ι x₀ = x := by simp [ι, x₀]
      have hc₀ : ι c₀ = c := by simp [ι, c₀]
      have hx₀_mem : x₀ ∈ ι ⁻¹' (X ∩ (H : Set G)) := by
        change ι x₀ ∈ X ∩ (H : Set G); rw [hx₀]; exact ⟨hx, hxH⟩
      have hc₀_mem : c₀ ∈ A₀ := by change ι c₀ ∈ A; rwa [hc₀]
      refine ⟨x₀, hx₀_mem, c₀, hc₀_mem, hι ?_⟩
      rw [map_mul, map_mul, hx₀, hc₀, hxc]
  obtain ⟨X₀, P₀, r, s, hX₀fin, hX₀A4, hr, hs, hP₀nf, hP₀A4, hX₀card, hcov₀⟩ :=
    hmain G₀ A₀ hA₀fin hA₀
  have himgA4 : ι '' (A₀ ^ 4) = A ^ 4 := by
    rw [Set.image_pow, hιA₀]
  refine ⟨ι '' X₀, ι '' P₀, r, s, hX₀fin.image ι, ?_, hr, hs, hP₀nf.image_of_injective hι, ?_,
    ?_, ?_⟩
  · exact himgA4 ▸ Set.image_mono hX₀A4
  · exact himgA4 ▸ Set.image_mono hP₀A4
  · rwa [Set.ncard_image_of_injective _ hι]
  · rw [← hιA₀, ← Set.image_mul ι]
    exact Set.image_mono hcov₀

end UniverseReduction

/-! ### Ruzsa Covering and Elementary Hoeffding Even-Moment Bound -/

section HoeffdingAndCovering

/-- Ruzsa covering for finite symmetric sets: if `1 ∈ S`, `S⁻¹ = S`, `S ⊆ A ^ 4`, `A` is a finite
`K`-approximate subgroup, and `c * A.ncard ≤ S.ncard` (`0 < c`), then there exists a finite
subset `X ⊆ A` with `A ⊆ X * S ^ 2` and `X.ncard ≤ K ^ 4 / c`. -/
theorem exists_ruzsa_cover_left {G : Type*} [Group G] {A S : Set G} {K c : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateSubgroup K A) (hSfin : S.Finite)
    (hS1 : (1 : G) ∈ S) (hSinv : S⁻¹ = S) (hSA : S ⊆ A ^ 4)
    (hc : 0 < c) (hcard : c * (A.ncard : ℝ) ≤ (S.ncard : ℝ)) :
    ∃ X : Set G, X.Finite ∧ X ⊆ A ∧ (X.ncard : ℝ) ≤ K ^ 4 / c ∧ A ⊆ X * S ^ 2 := by
  classical
  let FA : Finset G := hAfin.toFinset
  let FS : Finset G := hSfin.toFinset
  have hFA : (FA : Set G) = A := hAfin.coe_toFinset
  have hFS : (FS : Set G) = S := hSfin.coe_toFinset
  have h1FS : (1 : G) ∈ FS := by rwa [← Finset.mem_coe, hFS]
  have hSinv' : FS⁻¹ = FS := Finset.coe_inj.mp (by rw [Finset.coe_inv, hFS, hSinv])
  let P : Finset G → Prop := fun X ↦ X ⊆ FA ∧ (X : Set G).PairwiseDisjoint (fun x ↦ x • FS)
  have hPempty : P ∅ := ⟨Finset.empty_subset _, by simp⟩
  let valid : Finset (Finset G) := FA.powerset.filter P
  have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), hPempty⟩⟩
  obtain ⟨FX, hFXmem, hFXmax⟩ := valid.exists_max_image Finset.card hvalid_ne
  have hFXP : P FX := (Finset.mem_filter.mp hFXmem).2
  have hFXA : (FX : Set G) ⊆ A := by rw [← hFA]; exact_mod_cast hFXP.1
  have hdisj : (FX.biUnion (fun x ↦ x • FS)).card = FX.card * FS.card := by
    rw [Finset.card_biUnion hFXP.2]
    simp [Finset.card_smul_finset]
  have hsubA5 : (FX.biUnion (fun x ↦ x • FS) : Set G) ⊆ A ^ 5 := by
    intro y hy
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hy
    rcases hy with ⟨x, hx, hyx⟩
    rcases Finset.mem_smul_finset.mp hyx with ⟨s, hs, rfl⟩
    have hxA : x ∈ A := hFXA hx
    have hsA : s ∈ A ^ 4 := hSA (hFS ▸ hs)
    rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
    exact Set.mul_mem_mul hxA hsA
  have hA5fin : (A ^ 5).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hAfin 5
  have hcard_mul : (FX.card : ℝ) * (FS.card : ℝ) ≤ K ^ 4 * (A.ncard : ℝ) := by
    have h1 : FX.card * FS.card ≤ (A ^ 5).ncard := by
      rw [← hdisj, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsubA5 hA5fin
    have h2 : ((A ^ 5).ncard : ℝ) ≤ K ^ 4 * (A.ncard : ℝ) := by
      simpa using hA.ncard_pow_le hAfin 5
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr h1).trans h2
  have hApos : (0 : ℝ) < (A.ncard : ℝ) := by
    have hne : A.Nonempty := ⟨1, hA.one_mem⟩
    exact_mod_cast hne.ncard_pos hAfin
  have hXbound : ((FX : Set G).ncard : ℝ) ≤ K ^ 4 / c := by
    rw [Set.ncard_coe_finset, le_div_iff₀ hc]
    have hFS_ncard : (FS.card : ℝ) = (S.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset, hFS]
    have hstep : (FX.card : ℝ) * (c * (A.ncard : ℝ)) ≤ K ^ 4 * (A.ncard : ℝ) := by
      calc (FX.card : ℝ) * (c * (A.ncard : ℝ))
          ≤ (FX.card : ℝ) * (FS.card : ℝ) := by
            rw [hFS_ncard]; exact mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
        _ ≤ K ^ 4 * (A.ncard : ℝ) := hcard_mul
    nlinarith
  have hcov : A ⊆ (FX : Set G) * S ^ 2 := by
    intro a ha
    have haFA : a ∈ FA := by rwa [← Finset.mem_coe, hFA]
    by_cases haFX : a ∈ FX
    · exact ⟨a, haFX, 1, Set.one_mem_pow hS1, mul_one a⟩
    · have hnot : ¬ Disjoint (a • FS) (FX.biUnion fun x ↦ x • FS) := by
        intro hd
        have hFX' : insert a FX ∈ valid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset haFA hFXP.1), Finset.insert_subset haFA hFXP.1, ?_⟩
          rw [Finset.coe_insert]
          refine hFXP.2.insert fun x hx _ ↦ ?_
          exact hd.mono_right (Finset.subset_biUnion_of_mem (fun y ↦ y • FS) hx)
        have hle := hFXmax (insert a FX) hFX'
        rw [Finset.card_insert_of_notMem haFX] at hle
        omega
      rw [Finset.not_disjoint_iff] at hnot
      rcases hnot with ⟨y, hya, hyb⟩
      rcases Finset.mem_smul_finset.mp hya with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_biUnion.mp hyb with ⟨x, hx, hyx⟩
      rcases Finset.mem_smul_finset.mp hyx with ⟨s₂, hs₂, hEq⟩
      refine ⟨x, hx, s₂ * s₁⁻¹, ?_, ?_⟩
      · rw [sq]
        exact Set.mul_mem_mul (hFS ▸ hs₂) (hSinv ▸ Set.inv_mem_inv.mpr (hFS ▸ hs₁))
      · have hEq' : x * s₂ = a * s₁ := hEq
        calc x * (s₂ * s₁⁻¹) = (x * s₂) * s₁⁻¹ := by rw [mul_assoc]
          _ = (a * s₁) * s₁⁻¹ := by rw [hEq']
          _ = a := by group
  exact ⟨(FX : Set G), FX.finite_toSet, hFXA, hXbound, hcov⟩

/-- Right-translate Ruzsa covering variant with `1 ∈ Y`: `A ⊆ S ^ 2 * Y` and
`Y.ncard ≤ K ^ 4 / c + 1`. -/
theorem exists_ruzsa_cover_right_one_mem {G : Type*} [Group G] {A S : Set G} {K c : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateSubgroup K A) (hSfin : S.Finite)
    (hS1 : (1 : G) ∈ S) (hSinv : S⁻¹ = S) (hSA : S ⊆ A ^ 4)
    (hc : 0 < c) (hcard : c * (A.ncard : ℝ) ≤ (S.ncard : ℝ)) :
    ∃ Y : Set G, Y.Finite ∧ (1 : G) ∈ Y ∧ Y ⊆ A ∧
      (Y.ncard : ℝ) ≤ K ^ 4 / c + 1 ∧ A ⊆ S ^ 2 * Y := by
  obtain ⟨X, hXfin, hXA, hXcard, hcov⟩ :=
    exists_ruzsa_cover_left hAfin hA hSfin hS1 hSinv hSA hc hcard
  let Y : Set G := insert 1 X⁻¹
  have hYfin : Y.Finite := hXfin.inv.insert 1
  have hYA : Y ⊆ A := Set.insert_subset hA.one_mem
    (by rw [← hA.inv_eq_self]; exact Set.inv_subset_inv.mpr hXA)
  have hYcard : (Y.ncard : ℝ) ≤ K ^ 4 / c + 1 := by
    have h1 : Y.ncard ≤ X⁻¹.ncard + 1 := Set.ncard_insert_le 1 X⁻¹
    have h2 : X⁻¹.ncard = X.ncard := by
      have hEq : X⁻¹ = Inv.inv '' X := by ext g; simp [Set.mem_inv]
      rw [hEq]
      exact Set.ncard_image_of_injective X inv_injective
    have h3 : (Y.ncard : ℝ) ≤ (X.ncard : ℝ) + 1 := by exact_mod_cast (h2 ▸ h1)
    linarith
  have hYcov : A ⊆ S ^ 2 * Y := by
    intro a ha
    have hainv : a⁻¹ ∈ A := by rwa [← Set.mem_inv, hA.inv_eq_self]
    rcases Set.mem_mul.mp (hcov hainv) with ⟨x, hx, s, hs, hEq⟩
    have hs' : s⁻¹ ∈ S ^ 2 := by
      have hS2inv : (S ^ 2)⁻¹ = S ^ 2 := by rw [← inv_pow, hSinv]
      rwa [← hS2inv, Set.inv_mem_inv]
    refine ⟨s⁻¹, hs', x⁻¹, Or.inr (Set.inv_mem_inv.mpr hx), ?_⟩
    have hEq' : (x * s)⁻¹ = (a⁻¹)⁻¹ := congrArg Inv.inv hEq
    simpa [mul_inv_rev] using hEq'
  exact ⟨Y, hYfin, Set.mem_insert 1 _, hYA, hYcard, hYcov⟩

private theorem pow_div_factorial_le_exp_add_exp_neg (x : ℝ) (p : ℕ) :
    x ^ (2 * p) / ((2 * p).factorial : ℝ) ≤ Real.exp x + Real.exp (-x) := by
  have hpos : ∀ y : ℝ, 0 ≤ y → y ^ (2 * p) / ((2 * p).factorial : ℝ) ≤ Real.exp y := fun y hy ↦ by
    have hle := Real.sum_le_exp_of_nonneg hy (2 * p + 1)
    have hterm : y ^ (2 * p) / ((2 * p).factorial : ℝ) ≤
        ∑ i ∈ Finset.range (2 * p + 1), y ^ i / (i.factorial : ℝ) := by
      refine Finset.single_le_sum (f := fun i ↦ y ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg hy i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self (2 * p)))
    exact hterm.trans hle
  rcases le_total 0 x with hx | hx
  · exact (hpos x hx).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hneg : 0 ≤ -x := neg_nonneg.mpr hx
    have heven : (-x) ^ (2 * p) = x ^ (2 * p) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [← heven]
    exact (hpos (-x) hneg).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem exp_mul_le_linear_on_Icc (t y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (t * y) ≤ ((1 + y) / 2) * Real.exp t + ((1 - y) / 2) * Real.exp (-t) := by
  have ha : 0 ≤ (1 + y) / 2 := by linarith [hy.1]
  have hb : 0 ≤ (1 - y) / 2 := by linarith [hy.2]
  have hab : (1 + y) / 2 + (1 - y) / 2 = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) ha hb hab
  have harg : ((1 + y) / 2) • t + ((1 - y) / 2) • (-t) = t * y := by
    simp only [smul_eq_mul]; ring
  rw [harg] at hconv
  simpa [smul_eq_mul] using hconv

private theorem cosh_le_exp_sq_div_two (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  rw [← Real.cosh_eq]
  have hhas : HasSum (fun n : ℕ ↦ (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Real.exp (t ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t ^ 2 / 2)
  have hcosh_has : HasSum (fun n : ℕ ↦ t ^ (2 * n) / ((2 * n).factorial : ℝ)) (Real.cosh t) := by
    have h1 : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
    have h2 : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-t)
    have hadd := (h1.add h2).div_const 2
    rw [← Real.cosh_eq] at hadd
    have heven_split : HasSum (fun n : ℕ ↦
        ((t ^ (2 * n) / ((2 * n).factorial : ℝ) + (-t) ^ (2 * n) / ((2 * n).factorial : ℝ)) / 2))
        (Real.cosh t) := by
      have hodd : ∀ n : ℕ,
          (t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) +
            (-t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) / 2 = 0 := fun n ↦ by
        rw [Odd.neg_pow ⟨n, rfl⟩]; ring
      have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by
        dsimp only at h; omega
      refine (hinj.hasSum_iff ?_).mpr hadd
      intro k hk
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso; exact hk ⟨m, by dsimp only; omega⟩
      · exact hodd m
    convert heven_split using 1
    ext n
    rw [Even.neg_pow ⟨n, by omega⟩]
    ring
  refine hasSum_le (fun n ↦ ?_) hcosh_has hhas
  have hfac : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [pow_succ, Nat.factorial_succ, hstep, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : (2 : ℝ) * (m + 1 : ℝ) ≤ ((2 * m + 1) + 1 : ℝ) * (2 * m + 1 : ℝ) := by
        nlinarith
      nlinarith [ih, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m,
        (Nat.cast_nonneg (m.factorial) : (0 : ℝ) ≤ m.factorial)]
  rw [div_pow, ← pow_mul, div_div, mul_comm ((2 : ℝ) ^ n) (n.factorial : ℝ)]
  rw [mul_comm (n.factorial : ℝ) ((2 : ℝ) ^ n)]
  have hnum : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) n
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ n * (n.factorial : ℝ) :=
    mul_pos (pow_pos (by norm_num) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact div_le_div_of_nonneg_left hnum hden1 hfac

private theorem sum_exp_mul_le_of_sum_eq_zero {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∑ a ∈ s, f a = 0) (t : ℝ) :
    ∑ a ∈ s, Real.exp (t * f a) ≤ (s.card : ℝ) * Real.exp (t ^ 2 / 2) := by
  calc ∑ a ∈ s, Real.exp (t * f a)
      ≤ ∑ a ∈ s, (((1 + f a) / 2) * Real.exp t + ((1 - f a) / 2) * Real.exp (-t)) :=
        Finset.sum_le_sum fun a ha ↦ exp_mul_le_linear_on_Icc t (f a) (hf a ha)
    _ = (s.card : ℝ) * ((Real.exp t + Real.exp (-t)) / 2) := by
        have hrew : ∀ a : α,
            ((1 + f a) / 2) * Real.exp t + ((1 - f a) / 2) * Real.exp (-t) =
              (Real.exp t + Real.exp (-t)) / 2 + f a * ((Real.exp t - Real.exp (-t)) / 2) :=
          fun a ↦ by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul, hmean, zero_mul, add_zero]
    _ ≤ (s.card : ℝ) * Real.exp (t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_sq_div_two t) (Nat.cast_nonneg _)

private theorem factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n

private theorem sum_pi_prod_eq_pow {α : Type*} [Fintype α] (k : ℕ) (g : α → ℝ) :
    ∑ a : Fin k → α, ∏ i : Fin k, g (a i) = (∑ x : α, g x) ^ k := by
  simpa [Finset.prod_const] using (Fintype.prod_sum (fun (_ : Fin k) (x : α) ↦ g x)).symm

/-- Elementary Hoeffding even-moment inequality for finite centered averages on `Fin k → s`. -/
theorem hoeffding_even_moment {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∑ a ∈ s, f a = 0)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ∑ a : Fin k → s, ((∑ i : Fin k, f (a i).1) / (k : ℝ)) ^ (2 * p) ≤
      ((s.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := Real.sqrt (2 * (p : ℝ) / (k : ℝ))
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) hkpos)
  have ht2 : t ^ 2 = 2 * (p : ℝ) / (k : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) hkpos.le)
  have hsum_exp : ∀ c : ℝ,
      ∑ a : Fin k → s, Real.exp (c * ∑ i : Fin k, f (a i).1) ≤
        ((s.card : ℝ) ^ k) * Real.exp ((k : ℝ) * c ^ 2 / 2) := fun c ↦ by
    have hprod : ∀ a : Fin k → s,
        Real.exp (c * ∑ i : Fin k, f (a i).1) = ∏ i : Fin k, Real.exp (c * f (a i).1) := fun a ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [sum_pi_prod_eq_pow (g := fun x : s ↦ Real.exp (c * f x.1))]
    have hsingle : ∑ x : s, Real.exp (c * f x.1) ≤ (s.card : ℝ) * Real.exp (c ^ 2 / 2) := by
      have hEq : ∑ x : s, Real.exp (c * f x.1) = ∑ x ∈ s, Real.exp (c * f x) :=
        Finset.sum_coe_sort s (fun x ↦ Real.exp (c * f x))
      rw [hEq]
      exact sum_exp_mul_le_of_sum_eq_zero s f hf hmean c
    calc (∑ x : s, Real.exp (c * f x.1)) ^ k
        ≤ ((s.card : ℝ) * Real.exp (c ^ 2 / 2)) ^ k :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsingle k
      _ = (s.card : ℝ) ^ k * (Real.exp (c ^ 2 / 2)) ^ k := mul_pow _ _ _
      _ = (s.card : ℝ) ^ k * Real.exp ((k : ℝ) * c ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have h1 : ∑ a : Fin k → s, (t * ∑ i : Fin k, f (a i).1) ^ (2 * p) / ((2 * p).factorial : ℝ) ≤
      2 * ((s.card : ℝ) ^ k * Real.exp (p : ℝ)) := by
    have hstep := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → s))) fun a _ ↦
      pow_div_factorial_le_exp_add_exp_neg (t * ∑ i : Fin k, f (a i).1) p
    have hneg_rw : ∀ a : Fin k → s,
        Real.exp (-(t * ∑ i : Fin k, f (a i).1)) = Real.exp ((-t) * ∑ i : Fin k, f (a i).1) :=
      fun a ↦ by ring_nf
    rw [Finset.sum_add_distrib] at hstep
    simp_rw [hneg_rw] at hstep
    have hkt2 : (k : ℝ) * t ^ 2 / 2 = (p : ℝ) := by
      rw [ht2]; field_simp [hkpos.ne']
    have hkt2' : (k : ℝ) * (-t) ^ 2 / 2 = (p : ℝ) := by
      rw [neg_sq, hkt2]
    have hA := hsum_exp t; rw [hkt2] at hA
    have hB := hsum_exp (-t); rw [hkt2'] at hB
    linarith
  have hfac_pos : (0 : ℝ) < ((2 * p).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hkt_pow : ((k : ℝ) * t) ^ (2 * p) = (2 * (p : ℝ) * (k : ℝ)) ^ p := by
    rw [pow_mul, mul_pow, ht2]
    congr 1; field_simp [hkpos.ne']
  have hrewrite :
      ∑ a : Fin k → s, ((∑ i : Fin k, f (a i).1) / (k : ℝ)) ^ (2 * p) =
        (((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p)) *
          ∑ a : Fin k → s, (t * ∑ i : Fin k, f (a i).1) ^ (2 * p) / ((2 * p).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_pow, mul_pow, mul_pow]
    have htne : t ^ (2 * p) ≠ 0 := pow_ne_zero _ htpos.ne'
    have hkne : (k : ℝ) ^ (2 * p) ≠ 0 := pow_ne_zero _ hkpos.ne'
    field_simp [hfac_pos.ne', htne, hkne]
  rw [hrewrite]
  have hcoeff_nonneg : 0 ≤ ((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p) :=
    div_nonneg hfac_pos.le (pow_nonneg (mul_nonneg hkpos.le htpos.le) _)
  have hcoeff_bound :
      (((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p)) * Real.exp (p : ℝ) ≤
        (6 * (p : ℝ) / (k : ℝ)) ^ p := by
    rw [hkt_pow]
    have hfac_le : ((2 * p).factorial : ℝ) ≤ (4 * (p : ℝ) ^ 2) ^ p := by
      have h0 := factorial_le_pow_self (2 * p)
      have hcast : ((2 * p : ℕ) : ℝ) ^ (2 * p) = (4 * (p : ℝ) ^ 2) ^ p := by
        push_cast; rw [pow_mul]; congr 1; ring
      exact hcast ▸ h0
    have hexp_le : Real.exp (p : ℝ) ≤ (3 : ℝ) ^ p := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hEq : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hEq]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he p
    have hden_pos : 0 < (2 * (p : ℝ) * (k : ℝ)) ^ p := pow_pos (by positivity) p
    calc (((2 * p).factorial : ℝ) / (2 * (p : ℝ) * (k : ℝ)) ^ p) * Real.exp (p : ℝ)
        ≤ ((4 * (p : ℝ) ^ 2) ^ p / (2 * (p : ℝ) * (k : ℝ)) ^ p) * (3 : ℝ) ^ p := by
          refine mul_le_mul (div_le_div_of_nonneg_right hfac_le hden_pos.le) hexp_le
            (Real.exp_pos _).le (div_nonneg (pow_nonneg (by positivity) p) hden_pos.le)
      _ = (6 * (p : ℝ) / (k : ℝ)) ^ p := by
          rw [← div_pow, ← mul_pow]
          congr 1; field_simp [hppos.ne', hkpos.ne']; ring
  calc (((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p)) *
        ∑ a : Fin k → s, (t * ∑ i : Fin k, f (a i).1) ^ (2 * p) / ((2 * p).factorial : ℝ)
      ≤ (((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p)) *
          (2 * ((s.card : ℝ) ^ k * Real.exp (p : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hcoeff_nonneg
    _ = ((s.card : ℝ) ^ k) * (2 * ((((2 * p).factorial : ℝ) / ((k : ℝ) * t) ^ (2 * p)) *
          Real.exp (p : ℝ))) := by ring
    _ ≤ ((s.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff_bound (by norm_num))
          (pow_nonneg (Nat.cast_nonneg _) k)

end HoeffdingAndCovering

/-! ### Sanders's Theorem via Croot–Sisask `L^{2p}` Almost-Periodicity -/

section SandersTheorem

/-- Exponent `p ≥ 1` chosen so that `K ^ 2 ≤ 2 ^ p`. -/
noncomputable def sandersExp (K : ℝ) : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (max 1 K)))

/-- Sample size `k ≥ 1` for Sanders's `L^{2p}` almost-periodicity theorem at power `m`. -/
noncomputable def sandersSampleSize (K : ℝ) (m : ℕ) : ℕ :=
  768 * sandersExp K * (max 1 m) ^ 2

/-- Density lower bound `c(K, m) = (2 * K ^ k)⁻¹ > 0` in Sanders's theorem. -/
noncomputable def sandersDensity (K : ℝ) (m : ℕ) : ℝ :=
  (2 * (max 1 K) ^ sandersSampleSize K m)⁻¹

@[simp] theorem sandersExp_pos (K : ℝ) : 1 ≤ sandersExp K := le_max_left 1 _

theorem sq_le_two_pow_sandersExp {K : ℝ} (hK : 1 ≤ K) :
    K ^ 2 ≤ (2 : ℝ) ^ sandersExp K := by
  have hKpos : 0 < K := by linarith
  have hmax : max 1 K = K := max_eq_right hK
  have hlog : 2 * Real.logb 2 K ≤ (sandersExp K : ℝ) := by
    have h1 : (Nat.ceil (2 * Real.logb 2 K) : ℝ) ≤ (sandersExp K : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * Real.logb 2 K) ≤ sandersExp K by
        simp [sandersExp, hmax])
    exact (Nat.le_ceil _).trans h1
  calc K ^ 2 = ((2 : ℝ) ^ (Real.logb 2 K)) ^ 2 := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hKpos]
    _ = (2 : ℝ) ^ (2 * Real.logb 2 K) := by rw [← Real.rpow_mul_natCast (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ (sandersExp K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = (2 : ℝ) ^ sandersExp K := Real.rpow_natCast 2 _

@[simp] theorem sandersDensity_pos (K : ℝ) (m : ℕ) : 0 < sandersDensity K m := by
  unfold sandersDensity
  have h1 : (0 : ℝ) < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  positivity

private theorem l2p_norm_add_le {G : Type*} (s : Finset G) (u v : G → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∑ x ∈ s, |u x + v x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) ≤
      (∑ x ∈ s, |u x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) +
        (∑ x ∈ s, |v x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
  have h2p_ge : (1 : ℝ) ≤ (2 * p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; linarith
  have hpow : ∀ f : G → ℝ,
      ∑ x ∈ s, |f x| ^ (2 * p) = ∑ x ∈ s, |f x| ^ (2 * p : ℝ) := fun f ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [hpow (fun x ↦ u x + v x), hpow u, hpow v]
  exact Real.Lp_add_le s u v h2p_ge

/-- **Sanders's Theorem** (via Croot–Sisask `L^{2p}` almost-periodicity): for every finite
`K`-approximate subgroup `A` (`1 ≤ K`) and `m ≥ 1`, there exists a finite symmetric subset
`S ⊆ A ^ 2` with `1 ∈ S`, `S ^ m ⊆ A ^ 4`, and `sandersDensity K m * A.ncard ≤ S.ncard`. -/
theorem exists_sanders_subset {G : Type*} [Group G] {A : Set G} {K : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateSubgroup K A) {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Set G, S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ S ⊆ A ^ 2 ∧ S ^ m ⊆ A ^ 4 ∧
      sandersDensity K m * (A.ncard : ℝ) ≤ (S.ncard : ℝ) := by
  classical
  have hK : 1 ≤ K := hA.one_le
  let FA : Finset G := hAfin.toFinset
  have hFA : (FA : Set G) = A := hAfin.coe_toFinset
  have hFAcard : (FA.card : ℝ) = (A.ncard : ℝ) := by rw [← Set.ncard_coe_finset, hFA]
  have h1FA : (1 : G) ∈ FA := by rw [← Finset.mem_coe, hFA]; exact hA.one_mem
  have hFAne : FA.Nonempty := ⟨1, h1FA⟩
  have hFApos : (0 : ℝ) < (FA.card : ℝ) := Nat.cast_pos.mpr hFAne.card_pos
  have hFAinv : FA⁻¹ = FA := Finset.coe_inj.mp (by rw [Finset.coe_inv, hFA, hA.inv_eq_self])
  have hFA_inv_mem : ∀ x ∈ FA, x⁻¹ ∈ FA := fun x hx ↦ by
    rw [← hFAinv, Finset.mem_inv]; simpa using hx
  let FA2 : Finset G := FA ^ 2
  let FA3 : Finset G := FA ^ 3
  have hFA2_coe : (FA2 : Set G) = A ^ 2 := by simp [FA2, hFA]
  have hFA3_coe : (FA3 : Set G) = A ^ 3 := by simp [FA3, hFA]
  let p : ℕ := sandersExp K
  let k : ℕ := sandersSampleSize K m
  have hp : 1 ≤ p := sandersExp_pos K
  have hmmax : max 1 m = m := max_eq_right hm
  have hk_eq : k = 768 * p * m ^ 2 := by simp [k, p, sandersSampleSize, hmmax]
  have hk : 1 ≤ k := by rw [hk_eq]; nlinarith
  let ind2 : G → ℝ := fun x ↦ if x ∈ FA2 then 1 else 0
  let h : G → ℝ := fun x ↦ (∑ a ∈ FA, ind2 (a * x)) / (FA.card : ℝ)
  let ha : (Fin k → FA) → G → ℝ := fun a x ↦ (∑ i : Fin k, ind2 ((a i).1 * x)) / (k : ℝ)
  have hh_one : ∀ x ∈ FA, h x = 1 := fun x hx ↦ by
    have hsum : ∑ a ∈ FA, ind2 (a * x) = (FA.card : ℝ) := by
      have hall : ∀ a ∈ FA, ind2 (a * x) = 1 := fun a ha' ↦ by
        simp only [ind2, FA2, sq]
        exact ite_eq_left (Finset.mul_mem_mul ha' hx)
      rw [Finset.sum_congr rfl hall]; simp
    simp [h, hsum, hFApos.ne']
  have hh_zero : ∀ x, x ∉ FA3 → h x = 0 := fun x hx ↦ by
    have hsum : ∑ a ∈ FA, ind2 (a * x) = 0 := by
      refine Finset.sum_eq_zero fun a ha' ↦ ?_
      simp only [ind2]
      refine ite_eq_right fun hmem ↦ hx ?_
      have hmul : a⁻¹ * (a * x) ∈ FA * FA2 := Finset.mul_mem_mul (hFA_inv_mem a ha') hmem
      have hpow : FA * FA2 = FA3 := by simp [FA2, FA3, pow_succ']
      simpa [hpow] using hmul
    simp [h, hsum]
  have hha_zero : ∀ (a : Fin k → FA) (x : G), x ∉ FA3 → ha a x = 0 := fun a x hx ↦ by
    have hsum : ∑ i : Fin k, ind2 ((a i).1 * x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [ind2]
      refine ite_eq_right fun hmem ↦ hx ?_
      have hmul : (a i).1⁻¹ * ((a i).1 * x) ∈ FA * FA2 :=
        Finset.mul_mem_mul (hFA_inv_mem (a i).1 (a i).2) hmem
      have hpow : FA * FA2 = FA3 := by simp [FA2, FA3, pow_succ']
      simpa [hpow] using hmul
    simp [ha, hsum]
  -- Moment bound for each x ∈ FA3
  have hmoment : ∀ x ∈ FA3,
      ∑ a : Fin k → FA, (ha a x - h x) ^ (2 * p) ≤
        ((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p) := fun x _ ↦ by
    let f : G → ℝ := fun g ↦ ind2 (g * x) - h x
    have hf_Icc : ∀ g ∈ FA, f g ∈ Set.Icc (-1 : ℝ) 1 := fun g _ ↦ by
      have hind : ind2 (g * x) ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [ind2]; split_ifs <;> constructor <;> norm_num
      have hh01 : h x ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun a _ ↦ by dsimp [ind2]; split_ifs <;> norm_num)
            hFApos.le
        · rw [div_le_one hFApos]
          calc ∑ a ∈ FA, ind2 (a * x) ≤ ∑ _a ∈ FA, (1 : ℝ) :=
                Finset.sum_le_sum fun a _ ↦ by dsimp [ind2]; split_ifs <;> norm_num
            _ = (FA.card : ℝ) := by simp
      exact ⟨by linarith [hind.1, hh01.2], by linarith [hind.2, hh01.1]⟩
    have hf_mean : ∑ g ∈ FA, f g = 0 := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h]
      field_simp [hFApos.ne']; ring
    have hdiff : ∀ a : Fin k → FA,
        ha a x - h x = (∑ i : Fin k, f (a i).1) / (k : ℝ) := fun a ↦ by
      simp only [ha, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hkpos]
    simp_rw [hdiff]
    exact hoeffding_even_moment FA f hf_Icc hf_mean hk hp
  -- Sum over x ∈ FA3
  have hsum_x : ∑ a : Fin k → FA, ∑ x ∈ FA3, (ha a x - h x) ^ (2 * p) ≤
      (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ * (FA.card : ℝ) := by
    rw [Finset.sum_comm]
    have h1 : ∑ x ∈ FA3, ∑ a : Fin k → FA, (ha a x - h x) ^ (2 * p) ≤
        (FA3.card : ℝ) * (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) := by
      calc ∑ x ∈ FA3, ∑ a : Fin k → FA, (ha a x - h x) ^ (2 * p)
          ≤ ∑ _x ∈ FA3, (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) :=
            Finset.sum_le_sum hmoment
        _ = (FA3.card : ℝ) * (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) := by
            simp
    have hFA3_le : (FA3.card : ℝ) ≤ K ^ 2 * (FA.card : ℝ) := by
      have hcard3 : (FA3.card : ℝ) = ((A ^ 3).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset, hFA3_coe]
      rw [hcard3, hFAcard]
      simpa using hA.ncard_pow_le hAfin 3
    have hK2 : K ^ 2 ≤ (2 : ℝ) ^ p := sq_le_two_pow_sandersExp hK
    have hratio : 2 * (6 * (p : ℝ) / (k : ℝ)) = ((64 : ℝ) * (m : ℝ) ^ 2)⁻¹ := by
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hk_eq]; push_cast; field_simp [hpne, hmne]; ring
    have hpow_step : (2 : ℝ) ^ p * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p) ≤
        (1 / 2 : ℝ) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ := by
      have hleft : (2 : ℝ) ^ p * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p) =
          2 * (2 * (6 * (p : ℝ) / (k : ℝ))) ^ p := by
        rw [mul_pow]; ring
      rw [hleft, hratio]
      have h64 : ((64 : ℝ) * (m : ℝ) ^ 2)⁻¹ ^ p =
          ((4 : ℝ) ^ p)⁻¹ * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ := by
        rw [pow_mul, ← mul_inv, ← mul_pow, inv_pow]
        congr 1; ring
      rw [h64]
      have h4p : (2 : ℝ) * ((4 : ℝ) ^ p)⁻¹ ≤ (1 / 2 : ℝ) := by
        have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ p := by
          calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
            _ ≤ (4 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ p := pow_pos (by norm_num) p
        rw [mul_inv_le_iff₀ h4pos]; linarith
      have hnonneg : (0 : ℝ) ≤ ((4 * (m : ℝ)) ^ (2 * p))⁻¹ := by positivity
      calc 2 * (((4 : ℝ) ^ p)⁻¹ * ((4 * (m : ℝ)) ^ (2 * p))⁻¹)
          = (2 * ((4 : ℝ) ^ p)⁻¹) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ := by ring
        _ ≤ (1 / 2 : ℝ) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ :=
          mul_le_mul_of_nonneg_right h4p hnonneg
    calc ∑ x ∈ FA3, ∑ a : Fin k → FA, (ha a x - h x) ^ (2 * p)
        ≤ (FA3.card : ℝ) * (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) := h1
      _ ≤ (K ^ 2 * (FA.card : ℝ)) * (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) :=
          mul_le_mul_of_nonneg_right hFA3_le (by positivity)
      _ ≤ ((2 : ℝ) ^ p * (FA.card : ℝ)) *
            (((FA.card : ℝ) ^ k) * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg _)) (by positivity)
      _ = ((FA.card : ℝ) ^ k) * (FA.card : ℝ) *
            ((2 : ℝ) ^ p * (2 * (6 * (p : ℝ) / (k : ℝ)) ^ p)) := by ring
      _ ≤ ((FA.card : ℝ) ^ k) * (FA.card : ℝ) *
            ((1 / 2 : ℝ) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹) :=
          mul_le_mul_of_nonneg_left hpow_step (by positivity)
      _ = (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) * ((4 * (m : ℝ)) ^ (2 * p))⁻¹ * (FA.card : ℝ) := by
          ring
  -- Markov's inequality: define good tuples Ω
  let thresh : ℝ := ((4 * (m : ℝ)) ^ (2 * p))⁻¹ * (FA.card : ℝ)
  have hthresh_pos : 0 < thresh := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let Ω : Finset (Fin k → FA) :=
    Finset.univ.filter fun a ↦ ∑ x ∈ FA3, (ha a x - h x) ^ (2 * p) ≤ thresh
  have hΩcard : (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) ≤ (Ω.card : ℝ) := by
    let bad : Finset (Fin k → FA) :=
      Finset.univ.filter fun a ↦ thresh < ∑ x ∈ FA3, (ha a x - h x) ^ (2 * p)
    have hbad_bound : (bad.card : ℝ) * thresh ≤ (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) * thresh := by
      calc (bad.card : ℝ) * thresh
          = ∑ _a ∈ bad, thresh := by simp
        _ ≤ ∑ a ∈ bad, ∑ x ∈ FA3, (ha a x - h x) ^ (2 * p) :=
            Finset.sum_le_sum fun a ha' ↦ (Finset.mem_filter.mp ha').2.le
        _ ≤ ∑ a : Fin k → FA, ∑ x ∈ FA3, (ha a x - h x) ^ (2 * p) :=
            Finset.sum_le_univ_sum_of_nonneg fun a ↦ Finset.sum_nonneg fun x _ ↦ by
              rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
        _ ≤ (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) * thresh := by
            simpa [thresh, mul_assoc] using hsum_x
    have hbad_le : (bad.card : ℝ) ≤ (1 / 2 : ℝ) * ((FA.card : ℝ) ^ k) :=
      le_of_mul_le_mul_right hbad_bound hthresh_pos
    have hpart : Ω.card + bad.card = Fintype.card (Fin k → FA) := by
      have hdisj : Disjoint Ω bad := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        linarith [(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2]
      have hunion : Ω ∪ bad = Finset.univ := by
        ext a; simp only [Ω, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt _ _)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have htot : (Fintype.card (Fin k → FA) : ℝ) = (FA.card : ℝ) ^ k := by
      simp [Fintype.card_pi, Fintype.card_coe]
    have hpartR : (Ω.card : ℝ) + (bad.card : ℝ) = (FA.card : ℝ) ^ k := by
      rw [← htot]; exact_mod_cast hpart
    linarith
  -- Pigeonhole map Φ : FA × Ω → (Fin k → FA2)
  let Φ : FA × (Fin k → FA) → (Fin k → FA2) := fun p_sa i ↦
    ⟨(p_sa.2 i).1 * p_sa.1.1⁻¹, by
      simpa [FA2, sq] using Finset.mul_mem_mul (p_sa.2 i).2 (hFA_inv_mem p_sa.1.1 p_sa.1.2)⟩
  let dom : Finset (FA × (Fin k → FA)) := Finset.univ ×ˢ Ω
  have hFA2_card : (FA2.card : ℝ) ≤ K * (FA.card : ℝ) := by
    have h1 : (FA2.card : ℝ) = ((A ^ 2).ncard : ℝ) := by rw [← Set.ncard_coe_finset, hFA2_coe]
    rw [h1, hFAcard]
    simpa using hA.ncard_pow_le hAfin 2
  have hcod_card : (Fintype.card (Fin k → FA2) : ℝ) ≤ K ^ k * (FA.card : ℝ) ^ k := by
    have h1 : (Fintype.card (Fin k → FA2) : ℝ) = (FA2.card : ℝ) ^ k := by
      simp [Fintype.card_pi, Fintype.card_coe]
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hFA2_card k
  have hdom_card : (1 / 2 : ℝ) * (FA.card : ℝ) * (FA.card : ℝ) ^ k ≤ (dom.card : ℝ) := by
    have h1 : (dom.card : ℝ) = (FA.card : ℝ) * (Ω.card : ℝ) := by
      simp [dom, Finset.card_product]
    rw [h1]
    nlinarith [hΩcard]
  have hcod_ne : (Finset.univ : Finset (Fin k → FA2)).Nonempty :=
    ⟨fun _ ↦ ⟨1, by simpa [FA2, sq] using Finset.mul_mem_mul h1FA h1FA⟩, Finset.mem_univ _⟩
  -- Pick heaviest fiber b
  obtain ⟨b, -, hbmax⟩ := Finset.univ.exists_max_image
    (fun b : Fin k → FA2 ↦ (dom.filter fun q ↦ Φ q = b).card) hcod_ne
  let Fb := dom.filter fun q ↦ Φ q = b
  have hFb_sum : ∑ y : Fin k → FA2, (dom.filter fun q ↦ Φ q = y).card = dom.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := Φ) (s := dom) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hFb_ge : (dom.card : ℝ) ≤ (Fintype.card (Fin k → FA2) : ℝ) * (Fb.card : ℝ) := by
    have h1 : dom.card ≤ Fintype.card (Fin k → FA2) * Fb.card := by
      calc dom.card = ∑ y : Fin k → FA2, (dom.filter fun q ↦ Φ q = y).card := hFb_sum.symm
        _ ≤ ∑ _y : Fin k → FA2, Fb.card := Finset.sum_le_sum fun y _ ↦ hbmax y (Finset.mem_univ y)
        _ = Fintype.card (Fin k → FA2) * Fb.card := by simp
    exact_mod_cast h1
  have hmaxK : max 1 K = K := max_eq_right hK
  have hFb_density : sandersDensity K m * (A.ncard : ℝ) ≤ (Fb.card : ℝ) := by
    rw [sandersDensity, hmaxK, ← hFAcard]
    have hKpow_pos : (0 : ℝ) < K ^ k := pow_pos (by linarith) k
    have hFAk_pos : (0 : ℝ) < (FA.card : ℝ) ^ k := pow_pos hFApos k
    have h1 : (1 / 2 : ℝ) * (FA.card : ℝ) * (FA.card : ℝ) ^ k ≤
        (K ^ k * (FA.card : ℝ) ^ k) * (Fb.card : ℝ) :=
      hdom_card.trans (hFb_ge.trans (mul_le_mul_of_nonneg_right hcod_card (Nat.cast_nonneg _)))
    have h2 : (1 / 2 : ℝ) * (FA.card : ℝ) ≤ K ^ k * (Fb.card : ℝ) := by
      nlinarith
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  -- Project fiber to T ⊆ A
  let FT : Finset G := Fb.image fun q ↦ q.1.1
  have hFT_card : FT.card = Fb.card := by
    refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_
    have h1 : q₁.1 = q₂.1 := Subtype.ext hEq
    have hΦ1 := (Finset.mem_filter.mp hq₁).2
    have hΦ2 := (Finset.mem_filter.mp hq₂).2
    have h2 : q₁.2 = q₂.2 := by
      ext i
      have hi : (Φ q₁ i).1 = (Φ q₂ i).1 := congrArg (fun f ↦ (f i).1) (hΦ1.trans hΦ2.symm)
      dsimp [Φ] at hi
      rw [hEq] at hi
      exact mul_right_cancel hi
    exact Prod.ext h1 h2
  have hFT_ne : FT.Nonempty := by
    have hpos : (0 : ℝ) < (FT.card : ℝ) := by
      rw [hFT_card]
      exact lt_of_lt_of_le (mul_pos (sandersDensity_pos K m) (hFAcard ▸ hFApos)) hFb_density
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  let FS : Finset G := FT⁻¹ * FT
  let S : Set G := (FS : Set G)
  have hT_sub_A : (FT : Set G) ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, -, rfl⟩
    rw [← hFA]; exact q.1.2
  have hS1 : (1 : G) ∈ S := by
    rcases hFT_ne with ⟨t, ht⟩
    change (1 : G) ∈ (FT⁻¹ * FT : Finset G)
    rw [← inv_mul_cancel t]
    exact Finset.mul_mem_mul (Finset.mem_inv.mpr (by simpa using ht)) ht
  have hSinv : S⁻¹ = S := by
    simp [S, FS, mul_inv_rev]
  have hSA2 : S ⊆ A ^ 2 := by
    have hFT_inv : (FT⁻¹ : Set G) ⊆ A := by
      rw [← hA.inv_eq_self]
      exact Set.inv_subset_inv.mpr hT_sub_A
    calc S = (FT⁻¹ : Set G) * (FT : Set G) := by simp [S, FS]
      _ ⊆ A * A := Set.mul_subset_mul hFT_inv hT_sub_A
      _ = A ^ 2 := by rw [sq]
  have hScard : sandersDensity K m * (A.ncard : ℝ) ≤ (S.ncard : ℝ) := by
    rcases hFT_ne with ⟨t₀, ht₀⟩
    have hsub : (FT.image fun t ↦ t₀⁻¹ * t) ⊆ FS := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact Finset.mul_mem_mul (Finset.mem_inv.mpr (by simpa using ht₀)) ht
    have hinj : (FT.image fun t ↦ t₀⁻¹ * t).card = FT.card :=
      Finset.card_image_of_injective FT (mul_right_injective t₀⁻¹)
    have hle : FT.card ≤ FS.card := hinj ▸ Finset.card_le_card hsub
    rw [Set.ncard_coe_finset]
    exact hFb_density.trans (by rw [← hFT_card]; exact_mod_cast hle)
  -- Almost-periodicity bound for every t ∈ S
  have hap_step : ∀ t ∈ S, ∀ s : Finset G,
      (∑ x ∈ s, |h (t * x) - h x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) ≤
        (1 / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
    intro t ht s
    have ht' : t ∈ FT⁻¹ * FT := ht
    rcases Finset.mem_mul.mp ht' with ⟨u, hu, v, hv, rfl⟩
    have hu' : u⁻¹ ∈ FT := by simpa using hu
    rcases Finset.mem_image.mp hu' with ⟨q₁, hq₁, hq₁_eq⟩
    rcases Finset.mem_image.mp hv with ⟨q₂, hq₂, hq₂_eq⟩
    have hΦeq := (Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm
    have hrel : ∀ i : Fin k, (q₂.2 i).1 = (q₁.2 i).1 * (u * v) := fun i ↦ by
      have hi : (q₁.2 i).1 * q₁.1.1⁻¹ = (q₂.2 i).1 * q₂.1.1⁻¹ :=
        congrArg (fun f ↦ (f i).1) hΦeq
      rw [hq₁_eq, hq₂_eq] at hi
      calc (q₂.2 i).1 = ((q₂.2 i).1 * v⁻¹) * v := by group
        _ = ((q₁.2 i).1 * (u⁻¹)⁻¹) * v := by rw [← hi]
        _ = (q₁.2 i).1 * (u * v) := by group
    have hha_shift : ∀ x : G, ha q₂.2 x = ha q₁.2 ((u * v) * x) := fun x ↦ by
      simp only [ha]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrel i, mul_assoc]
    have hq₁Ω : ∑ x ∈ FA3, (ha q₁.2 x - h x) ^ (2 * p) ≤ thresh :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).2).2
    have hq₂Ω : ∑ x ∈ FA3, (ha q₂.2 x - h x) ^ (2 * p) ≤ thresh :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).2).2
    have habs_eq : ∀ y : ℝ, |y| ^ (2 * p) = y ^ (2 * p) := fun y ↦ by
      rw [pow_mul, sq_abs, ← pow_mul]
    have hbound_fn : ∀ (q : Fin k → FA) (s₀ : Finset G),
        (∑ x ∈ FA3, (ha q x - h x) ^ (2 * p) ≤ thresh) →
        ∑ x ∈ s₀, |ha q x - h x| ^ (2 * p) ≤ thresh := fun q s₀ hq ↦ by
      calc ∑ x ∈ s₀, |ha q x - h x| ^ (2 * p)
          = ∑ x ∈ s₀ ∩ FA3, |ha q x - h x| ^ (2 * p) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            intro x hxs hxnot
            have hx3 : x ∉ FA3 := fun h3 ↦ hxnot (Finset.mem_inter.mpr ⟨hxs, h3⟩)
            rw [hha_zero q x hx3, hh_zero x hx3, sub_self, abs_zero, zero_pow (by omega)]
        _ ≤ ∑ x ∈ FA3, |ha q x - h x| ^ (2 * p) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ ↦ pow_nonneg (abs_nonneg _) _)
        _ = ∑ x ∈ FA3, (ha q x - h x) ^ (2 * p) := by simp_rw [habs_eq]
        _ ≤ thresh := hq
    let f1 : G → ℝ := fun x ↦ h ((u * v) * x) - ha q₁.2 ((u * v) * x)
    let f2 : G → ℝ := fun x ↦ ha q₂.2 x - h x
    have hdecomp : ∀ x : G, h ((u * v) * x) - h x = f1 x + f2 x := fun x ↦ by
      simp only [f1, f2, hha_shift]; ring
    simp_rw [hdecomp]
    have htri := l2p_norm_add_le s f1 f2 hp
    have hf1_le : ∑ x ∈ s, |f1 x| ^ (2 * p) ≤ thresh := by
      let s' : Finset G := s.image fun x ↦ (u * v) * x
      have hsum_img : ∑ x ∈ s, |f1 x| ^ (2 * p) = ∑ y ∈ s', |ha q₁.2 y - h y| ^ (2 * p) := by
        rw [Finset.sum_image (fun x₁ _ x₂ _ hEq ↦ mul_left_cancel hEq)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [f1, abs_sub_comm]
      rw [hsum_img]
      exact hbound_fn q₁.2 s' hq₁Ω
    have hf2_le : ∑ x ∈ s, |f2 x| ^ (2 * p) ≤ thresh := hbound_fn q₂.2 s hq₂Ω
    have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 * p : ℝ) := by positivity
    have hthresh_rpow : thresh ^ ((1 : ℝ) / (2 * p : ℝ)) =
        (1 / (4 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
      dsimp [thresh]
      have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Real.inv_rpow (by positivity),
        ← Real.rpow_natCast (4 * (m : ℝ)) (2 * p), ← Real.rpow_mul h4m_pos.le]
      have h2p_ne : ((2 * p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcancel : ((2 * p : ℕ) : ℝ) * (1 / (2 * (p : ℝ))) = 1 := by
        push_cast; field_simp [show (p : ℝ) ≠ 0 by exact Nat.cast_ne_zero.mpr (by omega)]
      rw [hcancel, Real.rpow_one, one_div]
      simp only [one_div]
    have hb1 : (∑ x ∈ s, |f1 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) ≤
        thresh ^ ((1 : ℝ) / (2 * p : ℝ)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hf1_le hexp_nonneg
    have hb2 : (∑ x ∈ s, |f2 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) ≤
        thresh ^ ((1 : ℝ) / (2 * p : ℝ)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hf2_le hexp_nonneg
    calc (∑ x ∈ s, |f1 x + f2 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ))
        ≤ (∑ x ∈ s, |f1 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) +
            (∑ x ∈ s, |f2 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) := htri
      _ ≤ thresh ^ ((1 : ℝ) / (2 * p : ℝ)) + thresh ^ ((1 : ℝ) / (2 * p : ℝ)) := add_le_add hb1 hb2
      _ = (1 / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
          rw [hthresh_rpow]; ring
  -- Iterate almost-periodicity by induction on j
  have hap_pow : ∀ j : ℕ, ∀ g ∈ S ^ j, ∀ s : Finset G,
      (∑ x ∈ s, |h (g * x) - h x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) ≤
        ((j : ℝ) / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
    intro j
    induction j with
    | zero =>
      intro g hg s
      rw [pow_zero, Set.mem_one] at hg; subst hg
      simp only [one_mul, sub_self, abs_zero, zero_pow (by omega : 2 * p ≠ 0),
        Finset.sum_const_zero, Nat.cast_zero, zero_div, zero_mul]
      rw [Real.zero_rpow (by positivity)]
    | succ j ih =>
      intro g hg s
      rw [pow_succ'] at hg
      rcases Set.mem_mul.mp hg with ⟨t, ht, g', hg', rfl⟩
      let f1 : G → ℝ := fun x ↦ h (t * (g' * x)) - h (g' * x)
      let f2 : G → ℝ := fun x ↦ h (g' * x) - h x
      have hdecomp : ∀ x : G, h ((t * g') * x) - h x = f1 x + f2 x := fun x ↦ by
        simp only [f1, f2, mul_assoc]; ring
      simp_rw [hdecomp]
      have htri := l2p_norm_add_le s f1 f2 hp
      let s' : Finset G := s.image fun x ↦ g' * x
      have hf1_eq : ∑ x ∈ s, |f1 x| ^ (2 * p) = ∑ y ∈ s', |h (t * y) - h y| ^ (2 * p) := by
        rw [Finset.sum_image (fun x₁ _ x₂ _ hEq ↦ mul_left_cancel hEq)]
      have h1 := hap_step t ht s'
      rw [← hf1_eq] at h1
      have h2 := ih g' hg' s
      calc (∑ x ∈ s, |f1 x + f2 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ))
          ≤ (∑ x ∈ s, |f1 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) +
              (∑ x ∈ s, |f2 x| ^ (2 * p)) ^ ((1 : ℝ) / (2 * p : ℝ)) := htri
        _ ≤ (1 / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) +
              ((j : ℝ) / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) :=
            add_le_add h1 h2
        _ = (((j + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) * (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) := by
            push_cast; ring
  -- Deduce S ^ m ⊆ A ^ 4
  have hSmA4 : S ^ m ⊆ A ^ 4 := by
    intro g hg
    by_contra hgnot
    have hgx : ∀ x ∈ FA, g * x ∉ FA3 := fun x hx hmem ↦ hgnot <| by
      have hxA : x ∈ A := hFA ▸ hx
      have hxinv : x⁻¹ ∈ A := by rwa [← Set.mem_inv, hA.inv_eq_self]
      have hgxA3 : g * x ∈ A ^ 3 := hFA3_coe ▸ hmem
      have hmul : (g * x) * x⁻¹ ∈ A ^ 3 * A := Set.mul_mem_mul hgxA3 hxinv
      rw [← pow_succ] at hmul
      simpa using hmul
    have hsum_eq : ∑ x ∈ FA, |h (g * x) - h x| ^ (2 * p) = (FA.card : ℝ) := by
      have hall : ∀ x ∈ FA, |h (g * x) - h x| ^ (2 * p) = 1 := fun x hx ↦ by
        rw [hh_zero (g * x) (hgx x hx), hh_one x hx]; norm_num
      rw [Finset.sum_congr rfl hall]; simp
    have hbound := hap_pow m g hg FA
    rw [hsum_eq] at hbound
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhalf : (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 := by field_simp [hmne]
    rw [hhalf] at hbound
    have hrpow_pos : (0 : ℝ) < (FA.card : ℝ) ^ ((1 : ℝ) / (2 * p : ℝ)) :=
      Real.rpow_pos_of_pos hFApos _
    linarith
  exact ⟨S, FS.finite_toSet, hS1, hSinv, hSA2, hSmA4, hScard⟩

/-- Approximate-subgroup constant for `T = S ^ 4` produced from Sanders's theorem. -/
noncomputable def sandersApproxConst (K : ℝ) (m : ℕ) : ℝ :=
  ((max 1 K) ^ 3 / sandersDensity K (max 8 (4 * m))) ^ 3

theorem one_le_sandersApproxConst {K : ℝ} (hK : 1 ≤ K) (m : ℕ) :
    1 ≤ sandersApproxConst K m := by
  unfold sandersApproxConst sandersDensity
  have hmax : max 1 K = K := max_eq_right hK
  rw [hmax, div_inv_eq_mul]
  have h1 : (1 : ℝ) ≤ K ^ 3 * (2 * K ^ sandersSampleSize K (max 8 (4 * m))) := by
    have hK3 : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK
    have hKk : (1 : ℝ) ≤ K ^ sandersSampleSize K (max 8 (4 * m)) := one_le_pow₀ hK
    nlinarith
  exact one_le_pow₀ h1

/-- Upgraded Sanders theorem returning an approximate subgroup `T ⊆ A ^ 4` with `T ^ m ⊆ A ^ 4`. -/
theorem exists_sanders_approxSubgroup {G : Type*} [Group G] {A : Set G} {K : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateSubgroup K A) {m : ℕ} (_hm : 1 ≤ m) :
    ∃ T : Set G, T.Finite ∧ IsApproximateSubgroup (sandersApproxConst K m) T ∧
      T ⊆ A ^ 4 ∧ T ^ m ⊆ A ^ 4 ∧
      sandersDensity K (max 8 (4 * m)) * (A.ncard : ℝ) ≤ (T.ncard : ℝ) := by
  have hK : 1 ≤ K := hA.one_le
  let m' : ℕ := max 8 (4 * m)
  have hm' : 1 ≤ m' := by omega
  obtain ⟨S, hSfin, hS1, hSinv, hSA2, hSm'A4, hScard⟩ := exists_sanders_subset hAfin hA hm'
  let B : Set G := S ^ 2
  have hBfin : B.Finite := by
    rw [show B = cayleyBall S 2 from (cayleyBall_def S 2).symm]
    exact finite_cayleyBall hSfin 2
  have hB2fin : (B ^ 2).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hBfin 2
  have hB1 : (1 : G) ∈ B := Set.one_mem_pow hS1
  have hBinv : B⁻¹ = B := by simp [B, ← inv_pow, hSinv]
  have hB3_sub : B ^ 3 ⊆ A ^ 4 := by
    have h6 : B ^ 3 = S ^ 6 := by simp [B, ← pow_mul]
    rw [h6]
    exact (Set.pow_subset_pow_right hS1 (show 6 ≤ m' by omega)).trans hSm'A4
  have hS_sub_B : S ⊆ B := Set.subset_pow hS1 (by decide)
  have hBcard : sandersDensity K m' * (A.ncard : ℝ) ≤ (B.ncard : ℝ) :=
    hScard.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hS_sub_B hBfin))
  have hA4fin : (A ^ 4).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hAfin 4
  have hB3_card : ((B ^ 3).ncard : ℝ) ≤ (K ^ 3 / sandersDensity K m') * (B.ncard : ℝ) := by
    have h1 : ((B ^ 3).ncard : ℝ) ≤ ((A ^ 4).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hB3_sub hA4fin)
    have h2 : ((A ^ 4).ncard : ℝ) ≤ K ^ 3 * (A.ncard : ℝ) := by
      simpa using hA.ncard_pow_le hAfin 4
    have hcd : 0 < sandersDensity K m' := sandersDensity_pos K m'
    calc ((B ^ 3).ncard : ℝ) ≤ K ^ 3 * (A.ncard : ℝ) := h1.trans h2
      _ = (K ^ 3 / sandersDensity K m') * (sandersDensity K m' * (A.ncard : ℝ)) := by
          field_simp [hcd.ne']
      _ ≤ (K ^ 3 / sandersDensity K m') * (B.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hBcard (div_nonneg (pow_nonneg (by linarith) 3) hcd.le)
  have hTapprox : IsApproximateSubgroup (sandersApproxConst K m) (B ^ 2) := by
    have hmax : max 1 K = K := max_eq_right hK
    have hEq : sandersApproxConst K m = (K ^ 3 / sandersDensity K m') ^ 3 := by
      simp [sandersApproxConst, m', hmax]
    rw [hEq]
    exact isApproximateSubgroup_sq_of_ncard_pow_three_le hBfin hB1 hBinv hB3_card
  have hT_eq : B ^ 2 = S ^ 4 := by simp [B, ← pow_mul]
  have hT_sub : B ^ 2 ⊆ A ^ 4 := by
    rw [hT_eq]
    exact (Set.pow_subset_pow_right hS1 (show 4 ≤ m' by omega)).trans hSm'A4
  have hTm_sub : (B ^ 2) ^ m ⊆ A ^ 4 := by
    rw [hT_eq, ← pow_mul]
    exact (Set.pow_subset_pow_right hS1 (show 4 * m ≤ m' by exact le_max_right 8 (4 * m))).trans
      hSm'A4
  have hTcard : sandersDensity K m' * (A.ncard : ℝ) ≤ ((B ^ 2).ncard : ℝ) :=
    hBcard.trans (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.subset_pow hB1 (by decide)) hB2fin))
  exact ⟨B ^ 2, hB2fin, hTapprox, hT_sub, hTm_sub, hTcard⟩

end SandersTheorem


end Group
