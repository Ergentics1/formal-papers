module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Full Partition Rank and Slice Rank of Diagonal Tensors

This module proves Naslund's theorem that every diagonal tensor `T : (ι → B) → F` over an
arbitrary field `F` with finite index set `2 ≤ Fintype.card ι` and finite alphabet `B` has full
partition rank and slice rank equal to `Fintype.card B`.

## Main declarations

- `PaperLib.Function.sliceRank_le_card`: `sliceRank T ≤ Fintype.card B` for every tensor
  `T : (ι → B) → R` over a commutative semiring when `ι` is nonempty and `B` is finite.
- `PaperLib.Function.partitionRank_le_card`: `partitionRank T ≤ Fintype.card B` when `ι` is finite
  with `2 ≤ Fintype.card ι` and `B` is finite.
- `PaperLib.Function.card_le_partitionRank_of_isDiagonalTensor`:
  `Fintype.card B ≤ partitionRank T` for every diagonal tensor `T : (ι → B) → F` over a field when
  `2 ≤ Fintype.card ι` and `B` is finite, proved by induction on `Fintype.card ι` using a
  Kronecker pivot-basis large-support lemma for finite-dimensional subspaces of `B → F`.
- `PaperLib.Function.IsDiagonalTensor.partitionRank_eq_card`: `partitionRank T = Fintype.card B`.
- `PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card`: `sliceRank T = Fintype.card B`.
- `PaperLib.Function.not_hasPartitionRankLe_of_card_lt_two` and
  `PaperLib.Function.IsDiagonalTensor.not_hasPartitionRankLe_of_card_lt_two`: when
  `Fintype.card ι < 2`, no nonzero tensor (and in particular no diagonal tensor on a nonempty
  alphabet `B`) admits a finite partition-rank decomposition.
- `PaperLib.Function.hasSliceRankLe_one_of_card_eq_one`,
  `PaperLib.Function.sliceRank_eq_one_of_card_eq_one`, and
  `PaperLib.Function.sliceRank_lt_card_of_card_eq_one`: when `Fintype.card ι = 1`, every tensor
  is a single mode slice (`HasSliceRankLe T 1`), every nonzero tensor has `sliceRank T = 1`, and
  `sliceRank T < Fintype.card B` whenever `2 ≤ Fintype.card B`, showing that `2 ≤ Fintype.card ι`
  cannot be relaxed to `Fintype.card ι = 1` in `IsDiagonalTensor.sliceRank_eq_card`.
-/

public section

namespace PaperLib.Function

section UpperBounds

variable {ι B R : Type*} [Fintype B] [CommSemiring R]

/-- Every array tensor `T : (ι → B) → R` on a nonempty mode set `ι` and finite alphabet `B`
decomposes into `Fintype.card B` mode slices along a fixed coordinate, hence has
`sliceRank T ≤ Fintype.card B`. -/
theorem sliceRank_le_card [Nonempty ι] (T : (ι → B) → R) :
    sliceRank T ≤ Fintype.card B := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let S : B → (ι → B) → R := fun b x ↦
    (if x i₀ = b then (1 : R) else 0) * T (insertCoord i₀ b (fun j ↦ x j.1))
  have hS : ∀ b : B, IsModeSlice i₀ (S b) := fun b ↦
    ⟨fun u ↦ if u = b then (1 : R) else 0,
      fun w ↦ T (insertCoord i₀ b w), fun _ ↦ rfl⟩
  have hsum : T = ∑ b : B, S b := by
    ext x
    simp only [Finset.sum_apply, S, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [insertCoord_restrict_self]
  have hle : HasSliceRankLe T (∑ _ : B, 1) :=
    hsum ▸ hasSliceRankLe_sum Finset.univ fun b _ ↦ (hS b).hasSliceRankLe_one
  simpa using hle.sliceRank_le

/-- When `2 ≤ Fintype.card ι` and `B` is finite, every tensor `T : (ι → B) → R` satisfies
`partitionRank T ≤ Fintype.card B`. -/
theorem partitionRank_le_card [Fintype ι] (hι : 2 ≤ Fintype.card ι) (T : (ι → B) → R) :
    partitionRank T ≤ Fintype.card B := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact (partitionRank_le_sliceRank hι T).trans (sliceRank_le_card T)

end UpperBounds

section SubspaceLargeSupport

variable {F : Type*} [Field F] {B : Type*}

/-- **Pivot-basis lemma (`\label{lem:pr-subspace-large-support}(a)`)**: every finite-dimensional
`d`-dimensional subspace `V ≤ B → F` admits `d` pairwise distinct pivot coordinates `b : Fin d ↪ B`
and `d` vectors `e : Fin d → V` satisfying `(e r : B → F) (b s) = δ_{r, s}`. -/
private theorem exists_pivot_basis_of_finrank_eq :
    ∀ (d : ℕ) (V : Submodule F (B → F)) [Module.Finite F V], Module.finrank F V = d →
      ∃ (b : Fin d ↪ B) (e : Fin d → V),
        ∀ r s : Fin d, (e r : B → F) (b s) = if r = s then 1 else 0
  | 0, _, _, _ =>
    ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, Fin.elim0, fun r ↦ r.elim0⟩
  | d + 1, V, _, hV => by
    let bas : Module.Basis (Fin (d + 1)) F V := (Module.finBasis F V).reindex (finCongr hV)
    let f : Fin d → B → F := fun r ↦ (bas r.castSucc : B → F)
    let W : Submodule F (B → F) := Submodule.span F (Set.range f)
    have hWV : W ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact (bas r.castSucc).2
    have hli : LinearIndependent F f :=
      (bas.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective d)).map'
        V.subtype (Submodule.ker_subtype V)
    have hW : Module.finrank F W = d := by
      simpa [W] using finrank_span_eq_card hli
    let v : B → F := (bas (Fin.last d) : B → F)
    have hvV : v ∈ V := (bas (Fin.last d)).2
    have hvW : v ∉ W := by
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      have hcV : ∑ r : Fin d, c r • bas r.castSucc = bas (Fin.last d) := by
        apply Subtype.ext
        simpa [f, v] using hc
      have hcoord := congr_arg (fun z : V ↦ bas.repr z (Fin.last d)) hcV
      simp [Fin.castSucc_ne_last] at hcoord
    have : Module.Finite F W :=
      Module.Finite.of_injective (Submodule.inclusion hWV) (Submodule.inclusion_injective hWV)
    obtain ⟨b, w, hbw⟩ := exists_pivot_basis_of_finrank_eq d W hW
    let u : B → F := v - ∑ r : Fin d, v (b r) • (w r : B → F)
    have huV : u ∈ V := V.sub_mem hvV (V.sum_mem fun r _ ↦ V.smul_mem _ (hWV (w r).2))
    have hu0 : u ≠ 0 := by
      intro heq
      have hv_eq : v = ∑ r : Fin d, v (b r) • (w r : B → F) := sub_eq_zero.mp heq
      apply hvW
      rw [hv_eq]
      exact W.sum_mem fun r _ ↦ W.smul_mem _ (w r).2
    have hub : ∀ s : Fin d, u (b s) = 0 := by
      intro s
      simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbw,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    obtain ⟨b_last, hub_last⟩ : ∃ x : B, u x ≠ 0 := Function.ne_iff.mp hu0
    have hb_ne : ∀ s : Fin d, b s ≠ b_last := fun s hEq ↦ hub_last (hEq ▸ hub s)
    let bFun : Fin (d + 1) → B := Fin.snoc b b_last
    have hbFun : Function.Injective bFun := by
      intro i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
        intro hEq
      · rfl
      · simp only [bFun, Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact False.elim (hb_ne j₀ hEq.symm)
      · simp only [bFun, Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact False.elim (hb_ne i₀ hEq)
      · simp only [bFun, Fin.snoc_castSucc] at hEq
        exact congr_arg Fin.castSucc (b.injective hEq)
    let e_last : V := ⟨(u b_last)⁻¹ • u, V.smul_mem _ huV⟩
    let e_cast : Fin d → V := fun r ↦
      ⟨(w r : B → F) - (w r : B → F) b_last • (e_last : B → F),
        V.sub_mem (hWV (w r).2) (V.smul_mem _ e_last.2)⟩
    let e' : Fin (d + 1) → V := Fin.snoc e_cast e_last
    refine ⟨⟨bFun, hbFun⟩, e', fun r s ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r <;> refine Fin.lastCases ?_ (fun s₀ ↦ ?_) s
    · simp [e', bFun, e_last, inv_mul_cancel₀ hub_last]
    · simp [e', bFun, e_last, hub s₀, (Fin.castSucc_ne_last s₀).symm]
    · simp [e', bFun, e_cast, e_last, inv_mul_cancel₀ hub_last, Fin.castSucc_ne_last]
    · simp [e', bFun, e_cast, e_last, hbw r₀ s₀, hub s₀, Fin.castSucc_inj]

/-- **Large-support lemma (`\label{lem:pr-subspace-large-support}(b)`)**: every subspace
`V ≤ B → F` contains a vector `h ∈ V` whose support has cardinality at least `Module.finrank F V`.
-/
private theorem exists_finset_subset_support_of_finrank_le [Fintype B] [DecidableEq F]
    (V : Submodule F (B → F)) :
    ∃ h ∈ V, Module.finrank F V ≤ (Finset.univ.filter fun b : B ↦ h b ≠ 0).card := by
  obtain ⟨b, e, hbe⟩ := exists_pivot_basis_of_finrank_eq (Module.finrank F V) V rfl
  let h : V := ∑ r : Fin (Module.finrank F V), e r
  refine ⟨(h : B → F), h.2, ?_⟩
  have hsub : Finset.univ.map b ⊆ Finset.univ.filter fun x : B ↦ (h : B → F) x ≠ 0 := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨s, -, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    have hval : (h : B → F) (b s) = 1 := by
      simp [h, Finset.sum_apply, hbe]
    rw [hval]
    exact one_ne_zero
  simpa using Finset.card_le_card hsub

end SubspaceLargeSupport

section DiagonalLowerBound

/-- Contracting a diagonal tensor `T : (ι → B) → F` against `h : B → F` at mode `i₀` against a
constant complementary tuple `fun _ ↦ c` collapses the sum to `h c * T (fun _ ↦ c)`. -/
private theorem sum_mul_insertCoord_const_of_isDiagonalTensor
    {ι B F : Type*} [Fintype B] [Semiring F] {T : (ι → B) → F} (hT : IsDiagonalTensor T)
    (i₀ : ι) (j₁ : {j : ι // j ≠ i₀}) (h : B → F) (c : B) :
    ∑ b : B, h b * T (insertCoord i₀ b (fun _ : {j : ι // j ≠ i₀} ↦ c)) =
      h c * T (fun _ ↦ c) := by
  classical
  have hconst : insertCoord i₀ c (fun _ : {j : ι // j ≠ i₀} ↦ c) = fun _ ↦ c := by
    ext j; by_cases hj : j = i₀ <;> simp [hj]
  rw [Finset.sum_eq_single c]
  · rw [hconst]
  · intro b _ hb
    have hT0 : T (insertCoord i₀ b (fun _ : {j : ι // j ≠ i₀} ↦ c)) = 0 := by
      refine hT.eq_zero_of_ne (i := i₀) (j := j₁.1) ?_
      simpa [j₁.2] using hb
    simp [hT0]
  · intro hc; exact False.elim (hc (Finset.mem_univ c))

/-- Inductive core of Naslund's partition rank lower bound
(`\label{thm:pr-diagonal-partition-rank}`): for every `k ≥ 2`, every finite index set `ι` with
`Fintype.card ι = k`, every finite alphabet `B`, every field `F`, and every diagonal tensor
`T : (ι → B) → F`, any decomposition of `T` as a sum of `r` partition-rank-one tensors satisfies
`Fintype.card B ≤ r`. -/
private theorem card_le_of_sum_isPartitionRankOne.{u, v, w}
    (k : ℕ) :
    2 ≤ k →
      ∀ {ι : Type u} {B : Type v} {F : Type w} [Fintype ι] (_ : Fintype.card ι = k)
        [Fintype B] [Field F] {T : (ι → B) → F} (_ : IsDiagonalTensor T)
        {r : ℕ} {P : Fin r → (ι → B) → F} (_ : ∀ s, IsPartitionRankOne (P s))
        (_ : T = ∑ s, P s),
        Fintype.card B ≤ r := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ι B F _ hcard _ _ T hT r P hP hsum
    classical
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let i₀ : ι := Classical.arbitrary ι
    have hJcard : Fintype.card {j : ι // j ≠ i₀} = k - 1 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun j : ι ↦ j ≠ i₀) = Finset.univ.erase i₀ := by ext j; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega
    have hex : ∀ s : Fin r, ∃ (C : Set ι) (_ : i₀ ∈ C) (_ : Cᶜ.Nonempty)
        (u : (C → B) → F) (v : (↑Cᶜ → B) → F),
        ∀ x : ι → B, P s x = u (fun j ↦ x j.1) * v (fun j ↦ x j.1) := by
      intro s
      obtain ⟨A, ⟨a, ha⟩, hAc, f, g, hfg⟩ := isPartitionRankOne_iff_bipartition.mp (hP s)
      by_cases hi₀ : i₀ ∈ A
      · exact ⟨A, hi₀, hAc, f, g, hfg⟩
      · exact ⟨Aᶜ, hi₀, ⟨a, not_not.mpr ha⟩, g,
          fun w ↦ f (fun j : A ↦ w ⟨j.1, not_not.mpr j.2⟩), fun x ↦ by rw [hfg x, mul_comm]⟩
    choose C hCi₀ hCc u v hP_eq using hex
    let M₁ : Finset (Fin r) := Finset.univ.filter fun s ↦ C s = {i₀}
    let M₂ : Finset (Fin r) := Finset.univ.filter fun s ↦ C s ≠ {i₀}
    have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr (by simp [M₁, M₂])
    have hunion : M₁ ∪ M₂ = Finset.univ := by ext s; simp [M₁, M₂, em]
    have hcards : M₁.card + M₂.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    let uTilde : Fin r → B → F := fun s b ↦ u s (fun _ ↦ b)
    let vTilde : Fin r → ({j : ι // j ≠ i₀} → B) → F := fun s w ↦
      v s (fun j : ↑(C s)ᶜ ↦ w ⟨j.1, fun hji ↦ j.2 (hji ▸ hCi₀ s)⟩)
    have hP_M₁ : ∀ {s : Fin r}, s ∈ M₁ → ∀ (b : B) (y : {j : ι // j ≠ i₀} → B),
        P s (insertCoord i₀ b y) = uTilde s b * vTilde s y := by
      intro s hs b y
      have hCs : C s = {i₀} := (Finset.mem_filter.mp hs).2
      rw [hP_eq s]
      congr 1
      · congr 1; ext ⟨j, hj⟩
        have hji₀ : j = i₀ := by simpa [hCs] using hj
        subst hji₀; simp
      · congr 1; ext ⟨j, hj⟩
        have hji₀ : j ≠ i₀ := fun hEq ↦ hj (hEq ▸ hCi₀ s)
        simp [hji₀]
    let L : (B → F) →ₗ[F] (M₁ → F) :=
      { toFun := fun h s ↦ ∑ b : B, h b * uTilde s.1 b
        map_add' := fun h₁ h₂ ↦ by ext s; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c h ↦ by ext s; simp [mul_assoc, Finset.mul_sum] }
    let V : Submodule F (B → F) := LinearMap.ker L
    have hdim : Fintype.card B ≤ Module.finrank F V + M₁.card := by
      have hrn : Module.finrank F (LinearMap.range L) + Module.finrank F V =
          Module.finrank F (B → F) := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_fintype_fun_eq_card] at hrn
      have hle : Module.finrank F (LinearMap.range L) ≤ M₁.card := by
        simpa [Module.finrank_fintype_fun_eq_card] using (Submodule.finrank_le (LinearMap.range L))
      omega
    have hcontract : ∀ (h : B → F) (_ : h ∈ V) (y : {j : ι // j ≠ i₀} → B),
        ∑ b : B, h b * T (insertCoord i₀ b y) =
          ∑ s ∈ M₂, ∑ b : B, h b * P s (insertCoord i₀ b y) := by
      intro h hhV y
      calc
        ∑ b : B, h b * T (insertCoord i₀ b y)
          = ∑ b : B, h b * ∑ s : Fin r, P s (insertCoord i₀ b y) := by
              simp only [hsum, Finset.sum_apply]
        _ = ∑ s : Fin r, ∑ b : B, h b * P s (insertCoord i₀ b y) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = (∑ s ∈ M₁, ∑ b : B, h b * P s (insertCoord i₀ b y)) +
              (∑ s ∈ M₂, ∑ b : B, h b * P s (insertCoord i₀ b y)) := by
              rw [← Finset.sum_union hdisj, hunion]
        _ = ∑ s ∈ M₂, ∑ b : B, h b * P s (insertCoord i₀ b y) := by
              have hM₁0 : ∑ s ∈ M₁, ∑ b : B, h b * P s (insertCoord i₀ b y) = 0 := by
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                have hs0 : ∑ b : B, h b * uTilde s b = 0 :=
                  congr_fun (LinearMap.mem_ker.mp hhV) ⟨s, hs⟩
                simp_rw [hP_M₁ hs, ← mul_assoc, ← Finset.sum_mul, hs0, zero_mul]
              rw [hM₁0, zero_add]
    have : Nonempty {j : ι // j ≠ i₀} := Fintype.card_pos_iff.mp (by omega)
    let j₁ : {j : ι // j ≠ i₀} := Classical.arbitrary _
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hM₂_empty : M₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hsM₂
        have hsne : C s ≠ {i₀} := (Finset.mem_filter.mp hsM₂).2
        have hex_j : ∃ j ∈ C s, j ≠ i₀ := by
          by_contra! hall; apply hsne; ext j
          exact ⟨fun hj ↦ by simp [hall j hj], fun hj ↦ (Set.mem_singleton_iff.mp hj) ▸ hCi₀ s⟩
        rcases hex_j with ⟨j, hjC, hji₀⟩
        obtain ⟨j₂, hj₂⟩ := hCc s
        have hj₂' : j₂ ∉ C s := hj₂
        have hj₂i₀ : j₂ ≠ i₀ := fun hEq ↦ hj₂' (hEq ▸ hCi₀ s)
        have hj₂j : j₂ ≠ j := fun hEq ↦ hj₂' (hEq ▸ hjC)
        have hcard3 : ({i₀, j, j₂} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hji₀, Ne.symm hj₂i₀]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hj₂j]), Finset.card_singleton] at hcard3
        omega
      have hM₁_card : M₁.card = r := by
        rw [hM₂_empty, Finset.card_empty, add_zero] at hcards; exact hcards
      by_contra hlt
      have hVpos : 1 ≤ Module.finrank F V := by omega
      have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVpos; omega
      obtain ⟨h, hhV, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      obtain ⟨b₀, hb₀⟩ : ∃ b : B, h b ≠ 0 := Function.ne_iff.mp hh0
      have h0 := hcontract h hhV (fun _ ↦ b₀)
      rw [hM₂_empty, Finset.sum_empty,
        sum_mul_insertCoord_const_of_isDiagonalTensor hT i₀ j₁ h b₀] at h0
      exact mul_ne_zero hb₀ (hT.diag_ne_zero b₀) h0
    · by_cases hBm₁ : Fintype.card B ≤ M₁.card
      · omega
      obtain ⟨h, hhV, hhsupp⟩ := exists_finset_subset_support_of_finrank_le V
      let S := {b : B // h b ≠ 0}
      have hScard : Fintype.card S = (Finset.univ.filter fun b : B ↦ h b ≠ 0).card :=
        Fintype.card_subtype _
      let Th : ({j : ι // j ≠ i₀} → S) → F := fun y ↦
        ∑ b : B, h b * T (insertCoord i₀ b (fun j ↦ (y j).1))
      have hTh_diag : IsDiagonalTensor Th := by
        refine ⟨fun c ↦ ?_, fun y hy a₁ a₂ ↦ ?_⟩
        · dsimp [Th]
          rw [sum_mul_insertCoord_const_of_isDiagonalTensor hT i₀ j₁ h c.1]
          exact mul_ne_zero c.2 (hT.diag_ne_zero c.1)
        · have hex_b : ∃ b : B, h b * T (insertCoord i₀ b (fun j ↦ (y j).1)) ≠ 0 := by
            by_contra! hall; exact hy (Finset.sum_eq_zero fun b _ ↦ hall b)
          rcases hex_b with ⟨b, hb⟩
          have heq : (y a₁).1 = (y a₂).1 := by
            simpa [a₁.2, a₂.2] using hT.2 _ (right_ne_zero_of_mul hb) a₁.1 a₂.1
          exact Subtype.ext heq
      let eM₂ : Fin M₂.card ≃ M₂ := (M₂.equivFin).symm
      let Q : Fin M₂.card → ({j : ι // j ≠ i₀} → S) → F := fun idx y ↦
        ∑ b : B, h b * P (eM₂ idx).1 (insertCoord i₀ b (fun j ↦ (y j).1))
      have hTh_sum : Th = ∑ idx : Fin M₂.card, Q idx := by
        ext y; dsimp [Th]
        rw [hcontract h hhV (fun j ↦ (y j).1), ← Finset.sum_coe_sort M₂, Finset.sum_apply]
        exact (Equiv.sum_comp eM₂ (fun s : M₂ ↦
          ∑ b : B, h b * P s.1 (insertCoord i₀ b (fun j ↦ (y j).1)))).symm
      have hQ : ∀ idx : Fin M₂.card, IsPartitionRankOne (Q idx) := by
        intro idx
        let s : Fin r := (eM₂ idx).1
        have hsM₂ : C s ≠ {i₀} := (Finset.mem_filter.mp (eM₂ idx).2).2
        rw [isPartitionRankOne_iff_bipartition]
        let C' : Set {j : ι // j ≠ i₀} := {j : {j : ι // j ≠ i₀} | j.1 ∈ C s}
        have hC'ne : C'.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; apply hsM₂; ext j
          refine ⟨fun hjC ↦ ?_, fun hj ↦ hj ▸ hCi₀ s⟩
          by_contra hji₀; have hm : (⟨j, hji₀⟩ : {j : ι // j ≠ i₀}) ∈ C' := hjC; simp [hemp] at hm
        have hC'cne : C'ᶜ.Nonempty := by
          obtain ⟨j₂, hj₂⟩ := hCc s
          have hj₂' : j₂ ∉ C s := hj₂
          exact ⟨⟨j₂, fun hEq ↦ hj₂' (hEq ▸ hCi₀ s)⟩, hj₂'⟩
        let f' : (C' → S) → F := fun w ↦
          ∑ b : B, h b * u s (fun j : C s ↦
            if hj : j.1 = i₀ then b else (w ⟨⟨j.1, hj⟩, j.2⟩).1)
        let g' : (↑C'ᶜ → S) → F := fun z ↦
          v s (fun j : ↑(C s)ᶜ ↦ (z ⟨⟨j.1, fun hji ↦ j.2 (hji ▸ hCi₀ s)⟩, j.2⟩).1)
        refine ⟨C', hC'ne, hC'cne, f', g', fun y ↦ ?_⟩
        dsimp [Q, s, f', g']; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hP_eq (eM₂ idx).1, ← mul_assoc]
        congr 1
        · congr 2; ext ⟨j, hj⟩; by_cases hji₀ : j = i₀ <;> simp [hji₀]
        · congr 1; ext ⟨j, hj⟩
          have hji₀ : j ≠ i₀ := fun hEq ↦ hj (hEq ▸ hCi₀ (eM₂ idx).1)
          simp [hji₀]
      have hIH := ih (k - 1) (by omega) (by omega) hJcard hTh_diag hQ hTh_sum
      omega

/-- **Naslund's partition rank lower bound (`\label{thm:pr-diagonal-partition-rank}`)**:
for every finite index set `ι` with `2 ≤ Fintype.card ι`, every finite alphabet `B`, every field
`F`, and every diagonal tensor `T : (ι → B) → F`, one has `Fintype.card B ≤ partitionRank T`. -/
theorem card_le_partitionRank_of_isDiagonalTensor
    {ι B F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype B] [Field F]
    {T : (ι → B) → F} (hT : IsDiagonalTensor T) :
    Fintype.card B ≤ partitionRank T := by
  obtain ⟨m, P, hm, hP, hsum⟩ := hasPartitionRankLe_partitionRank hι T
  exact (card_le_of_sum_isPartitionRankOne (Fintype.card ι) hι rfl hT hP hsum).trans hm

/-- Every diagonal tensor `T : (ι → B) → F` over a field with `2 ≤ Fintype.card ι` and `B`
finite has full partition rank `partitionRank T = Fintype.card B`. -/
theorem IsDiagonalTensor.partitionRank_eq_card
    {ι B F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype B] [Field F]
    {T : (ι → B) → F} (hT : IsDiagonalTensor T) :
    partitionRank T = Fintype.card B :=
  le_antisymm (partitionRank_le_card hι T) (card_le_partitionRank_of_isDiagonalTensor hι hT)

/-- Every diagonal tensor `T : (ι → B) → F` over a field with `2 ≤ Fintype.card ι` and `B`
finite has full slice rank `sliceRank T = Fintype.card B`. -/
theorem IsDiagonalTensor.sliceRank_eq_card
    {ι B F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype B] [Field F]
    {T : (ι → B) → F} (hT : IsDiagonalTensor T) :
    sliceRank T = Fintype.card B := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact le_antisymm (sliceRank_le_card T)
    ((hT.partitionRank_eq_card hι).symm.trans_le (partitionRank_le_sliceRank hι T))

end DiagonalLowerBound

section Sharpness

/-- When `Fintype.card ι < 2`, no nontrivial bipartition of `ι` exists, so no nonzero tensor
`T : (ι → B) → R` admits a finite partition-rank decomposition. -/
theorem not_hasPartitionRankLe_of_card_lt_two
    {ι B R : Type*} [Fintype ι] (hι : Fintype.card ι < 2)
    [CommSemiring R] {T : (ι → B) → R} (hT : T ≠ 0) (r : ℕ) :
    ¬ HasPartitionRankLe T r := by
  rintro ⟨m, S, -, hS, rfl⟩
  cases m with
  | zero => exact hT (by simp)
  | succ m =>
    rcases isPartitionRankOne_iff_bipartition.mp (hS 0) with
      ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩
    have hcard : 2 ≤ Fintype.card ι :=
      Fintype.one_lt_card_iff.mpr ⟨a, b, fun h ↦ hb (h ▸ ha)⟩
    omega

/-- When `Fintype.card ι < 2` and `B` is nonempty, no diagonal tensor `T : (ι → B) → R` admits a
finite partition-rank decomposition, showing why `2 ≤ Fintype.card ι` is required for partition
rank to be finitely attained in `IsDiagonalTensor.partitionRank_eq_card`. -/
theorem IsDiagonalTensor.not_hasPartitionRankLe_of_card_lt_two
    {ι B R : Type*} [Fintype ι] (hι : Fintype.card ι < 2)
    [Nonempty B] [CommSemiring R] {T : (ι → B) → R} (hT : IsDiagonalTensor T) (r : ℕ) :
    ¬ HasPartitionRankLe T r := by
  have hne : T ≠ 0 := by
    intro h0
    exact hT.diag_ne_zero (Classical.arbitrary B) (congr_fun h0 _)
  exact PaperLib.Function.not_hasPartitionRankLe_of_card_lt_two hι hne r

/-- When `Fintype.card ι = 1`, every tensor `T : (ι → B) → R` is a single mode slice and therefore
satisfies `HasSliceRankLe T 1`. -/
theorem hasSliceRankLe_one_of_card_eq_one
    {ι B R : Type*} [Fintype ι] (hι : Fintype.card ι = 1)
    [CommSemiring R] (T : (ι → B) → R) :
    HasSliceRankLe T 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  refine IsModeSlice.hasSliceRankLe_one (i := i₀)
    ⟨fun u ↦ T (fun _ ↦ u), fun _ ↦ 1, fun x ↦ ?_⟩
  have hx : (fun _ : ι ↦ x i₀) = x := funext fun j ↦ congrArg x (Subsingleton.elim i₀ j)
  dsimp only
  rw [hx, mul_one]

/-- When `Fintype.card ι = 1` and `B` is finite, every nonzero tensor `T : (ι → B) → R` has
slice rank equal to `1` (genuinely attained via `HasSliceRankLe T 1`). -/
theorem sliceRank_eq_one_of_card_eq_one
    {ι B R : Type*} [Fintype ι] (hι : Fintype.card ι = 1)
    [Finite B] [CommSemiring R] {T : (ι → B) → R} (hT : T ≠ 0) :
    sliceRank T = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hle : sliceRank T ≤ 1 := (hasSliceRankLe_one_of_card_eq_one hι T).sliceRank_le
  have hne0 : sliceRank T ≠ 0 := by
    intro h0
    exact hT (hasSliceRankLe_zero_iff.mp (sliceRank_le_iff.mp h0.le))
  omega

/-- When `Fintype.card ι = 1` and `2 ≤ Fintype.card B`, every tensor `T : (ι → B) → R` satisfies
`sliceRank T ≤ 1 < Fintype.card B` (attained via `HasSliceRankLe T 1`), showing that
`2 ≤ Fintype.card ι` cannot be relaxed to `Fintype.card ι = 1` in
`IsDiagonalTensor.sliceRank_eq_card`. -/
theorem sliceRank_lt_card_of_card_eq_one
    {ι B R : Type*} [Fintype ι] (hι : Fintype.card ι = 1)
    [Fintype B] (hB : 2 ≤ Fintype.card B) [CommSemiring R] (T : (ι → B) → R) :
    sliceRank T < Fintype.card B :=
  lt_of_le_of_lt (hasSliceRankLe_one_of_card_eq_one hι T).sliceRank_le (by omega)

/-- `constOneWitness32` on `(Fin 3 → Fin 2) → ℚ` is semi-diagonal (`IsSemiDiagonal`) yet has
`partitionRank constOneWitness32 = 1 < 2 = Fintype.card (Fin 2)`, demonstrating that
`IsSemiDiagonal` cannot replace `IsDiagonalTensor` in `IsDiagonalTensor.partitionRank_eq_card`. -/
private theorem isSemiDiagonal_partitionRank_lt_card_witness :
    IsSemiDiagonal constOneWitness32 ∧
      partitionRank constOneWitness32 < Fintype.card (Fin 2) :=
  ⟨isSemiDiagonal_constOneWitness32, by simp [partitionRank_constOneWitness32]⟩

end Sharpness

end PaperLib.Function
