module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.RadoSupersaturation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.Combinatorics.HypergraphRegularity.ContainerTree
import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparse random Rado 1-statement (`Matrix.random_rado_proof`). -/

open Finset
open TauCeti.UniformHypergraph hiding bernoulliWeight bernoulliWeight_nonneg bernoulliWeight_def
open scoped BigOperators

namespace Matrix

public section

/-- Universe-polymorphic sparse random Rado 1-statement. -/
theorem random_rado_proof.{u, v} {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ)
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m < Fintype.card n)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = Fintype.card m)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : n, i ≠ j →
      ∃ x : n → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j)
    {q : ℕ} (hq : 2 ≤ q) :
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let m1 : ℝ := sSup ((fun W : Finset n ↦
      ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
        ((AQ.rank : ℝ) -
          ((AQ.submatrix id fun j : {j : n // j ∉ W} ↦ j.1).rank : ℝ)))) ''
      {W : Finset n | 2 ≤ #W ∧ AQ.rank + 1 <
        #W + (AQ.submatrix id fun j : {j : n // j ∉ W} ↦ j.1).rank})
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ N, 0 ≤ p N ∧ p N ≤ 1) →
        (∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ (-(1 / m1)) ≤ p N) →
        Filter.Tendsto (fun N ↦
          ∑ S ∈ (Icc 1 N).powerset,
            Set.indicator {S | ∀ χ : ℕ → Fin q, ∃ x : n → ℕ,
              (∀ j, x j ∈ S) ∧ Function.Injective x ∧
                (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
                A.mulVec (fun j ↦ (x j : ℤ)) = 0}
              (Finset.bernoulliWeight (p N) (Icc 1 N)) S)
          Filter.atTop (nhds 1) := by
  classical
  intro AQ m1
  let eM := Fintype.equivFin m
  let eN := Fintype.equivFin n
  let A' := A.submatrix eM.symm eN.symm
  let AQ' := A'.map (Int.cast : ℤ → ℚ)
  have hmv {R : Type} [CommSemiring R] (B : Matrix m n R) (x : n → R) (h : B.mulVec x = 0) :
      (B.submatrix eM.symm eN.symm).mulVec (x ∘ eN.symm) = 0 := by
    ext r; simpa only [mulVec, dotProduct, submatrix_apply, Function.comp_apply, Pi.zero_apply]
      using (Fintype.sum_equiv eN.symm _ _ fun _ ↦ rfl).trans (congrFun h (eM.symm r))
  have hrank' : AQ'.rank = Fintype.card m := (rank_submatrix AQ eM.symm eN.symm).trans hrank
  have hpr' : A'.IsPartitionRegular := isPartitionRegular_iff.mpr fun _ _ _ c ↦ by
    obtain ⟨i, x, hx, hs⟩ := hpr.exists_mono_mulVec_eq_zero c
    exact ⟨x ∘ eN.symm, isMonoVec_iff.mpr ⟨i, fun _ ↦ hx _⟩,
      hmv A (fun j ↦ (x j : ℤ)) hs⟩
  have hirred' i j (hij : i ≠ j) : ∃ x, AQ'.mulVec x = 0 ∧ x i ≠ x j := by
    obtain ⟨x, hs, hne⟩ := hirred (eN.symm i) (eN.symm j) fun h ↦ hij (eN.symm.injective h)
    exact ⟨x ∘ eN.symm, hmv AQ x hs, hne⟩
  let m1' : ℝ := sSup ((fun W : Finset (Fin (Fintype.card n)) ↦
    ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
      ((AQ'.rank : ℝ) -
        ((AQ'.submatrix id fun j :
          {j : Fin (Fintype.card n) // j ∉ W} ↦ j.1).rank : ℝ)))) ''
    {W | 2 ≤ #W ∧ AQ'.rank + 1 <
      #W + (AQ'.submatrix id fun j : {j : Fin (Fintype.card n) // j ∉ W} ↦ j.1).rank})
  have hm1_eq : m1' = m1 := by
    have hsr (W : Finset n) :
        (AQ'.submatrix id fun j : {j // j ∉ W.map eN.toEmbedding} ↦ j.1).rank =
          (AQ.submatrix id fun j : {j // j ∉ W} ↦ j.1).rank := by
      let eW : {j // j ∉ W.map eN.toEmbedding} ≃ {j // j ∉ W} :=
        eN.symm.subtypeEquiv fun j ↦ by simp
      exact (congrArg rank (by ext r j; simp [AQ', AQ, A', eW] :
        AQ'.submatrix id (fun j : {j // j ∉ W.map eN.toEmbedding} ↦ j.1) =
          (AQ.submatrix id fun j : {j // j ∉ W} ↦ j.1).submatrix eM.symm eW)).trans
        (rank_submatrix _ eM.symm eW)
    dsimp only [m1', m1]; congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W', ⟨h2, hg⟩, rfl⟩
      let W := W'.map eN.symm.toEmbedding
      have hm : W.map eN.toEmbedding = W' := by ext j; simp [W]
      rw [← hm] at h2 hg ⊢
      exact ⟨W, ⟨by rwa [card_map] at h2, by rw [hrank', card_map, hsr W] at hg; rwa [hrank]⟩,
        by simp only [hrank', hsr W, card_map]; rw [hrank]⟩
    · rintro ⟨W, ⟨h2, hg⟩, rfl⟩
      exact ⟨W.map eN.toEmbedding,
        ⟨by rwa [card_map], by rw [hrank', card_map, hsr W]; rwa [hrank] at hg⟩,
        by rw [card_map, hrank', hrank, hsr W]⟩
  let IsRado (S : Finset ℕ) : Prop :=
    ∀ χ : ℕ → Fin q, ∃ x : Fin (Fintype.card n) → ℕ,
      (∀ j, x j ∈ S) ∧ Function.Injective x ∧ (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
        A'.mulVec (fun j ↦ (x j : ℤ)) = 0
  have hset_eq : {S | IsRado S} =
      {S | ∀ χ : ℕ → Fin q, ∃ x : n → ℕ,
        (∀ j, x j ∈ S) ∧ Function.Injective x ∧ (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
          A.mulVec (fun j ↦ (x j : ℤ)) = 0} := by
    ext S; simp only [Set.mem_ofPred_eq, IsRado]
    refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
    · obtain ⟨x, hS, hi, ⟨c, hc⟩, hs⟩ := h χ
      refine ⟨x ∘ eN, fun _ ↦ hS _, hi.comp eN.injective, ⟨c, fun _ ↦ hc _⟩, by
        ext r; simpa only [mulVec, dotProduct, Function.comp_apply, Pi.zero_apply] using
          (Fintype.sum_equiv eN (fun j ↦ A r j * (x (eN j) : ℤ))
            (fun j ↦ A' (eM r) j * (x j : ℤ)) fun j ↦ by simp [A']).trans
            (congrFun hs (eM r))⟩
    · obtain ⟨x, hS, hi, ⟨c, hc⟩, hs⟩ := h χ
      exact ⟨x ∘ eN.symm, fun _ ↦ hS _, hi.comp eN.symm.injective, ⟨c, fun _ ↦ hc _⟩,
        hmv A (fun j ↦ (x j : ℤ)) hs⟩
  rw [← hm1_eq, ← hset_eq]
  obtain ⟨_, hn3, hm1, _⟩ := oneDensity_properties_of_irredundant A' hm hmn hrank' hpr' hirred'
  obtain ⟨K, ε, δ, N₀, hK, hε0, hε1, hδ, hN₀, hpkg⟩ :=
    radoHypergraph_container_package A' hm hmn hrank' hpr' hirred' (by omega : 1 ≤ q)
  obtain ⟨D, Ct, hCt, htree⟩ :=
    exists_disjointContainerTree.{0} (r := Fintype.card n) (by omega) hK hε0 hε1
  let L : ℕ := q * D
  let Cr : ℝ := max 1 (max (Ct / (2 : ℝ) ^ L)
    (16 * (L : ℝ) ^ 2 * (Real.exp 1 * (2 : ℝ) ^ L) * Ct / δ ^ 2 + 1))
  have hCr : 0 < Cr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Cr, hCr, fun p hp hp_ev ↦ ?_⟩
  let prob (N : ℕ) : ℝ :=
    ∑ S ∈ (Icc 1 N).powerset, Set.indicator {S | IsRado S} (bernoulliWeight (p N) (Icc 1 N)) S
  have hle : ∀ᶠ N in Filter.atTop, prob N ≤ 1 := Filter.Eventually.of_forall fun N ↦
    (sum_le_sum fun S _ ↦ by
      by_cases h : IsRado S <;>
        simp [Set.indicator, h, bernoulliWeight_nonneg (hp N).1 (hp N).2]).trans_eq
      (sum_bernoulliWeight_powerset (p N) (Icc 1 N))
  have hgap : ∀ᶠ N in Filter.atTop,
      1 - prob N ≤ Real.exp (-(δ * Cr / 2) * (N : ℝ) ^ (1 - 1 / m1')) := by
    filter_upwards [hp_ev, Filter.eventually_ge_atTop N₀] with N hpN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀.trans hN)
    obtain ⟨hne, hb, homit⟩ := hpkg N hN
    let τ : ℝ := (N : ℝ) ^ (-(1 / m1'))
    have hτ : 0 < τ := Real.rpow_pos_of_pos hNpos _
    let sτ : ℝ := Ct * τ
    have hsτ : 0 < sτ := mul_pos hCt hτ
    have hp_pos : 0 < p N := (mul_pos hCr hτ).trans_le hpN
    let V := ↥(Icc 1 N)
    obtain ⟨Φ, M, cont, hMprop, hIprop⟩ := htree (radoHypergraph A' N) hτ hne hb
    let rS : ℕ := ⌊sτ * (Fintype.card V : ℝ)⌋₊
    let eP : Fin q × Fin D ≃ Fin L := finProdFinEquiv
    let pack (f : Fin q → Fin D → Finset V) (k : Fin L) := f (eP.symm k).1 (eP.symm k).2
    have hunp (f : Fin q → Fin D → Finset V) c :
        (fun i ↦ pack f (eP (c, i))) = f c := by ext i x; simp [pack]
    let pEmb : (Fin q → Fin D → Finset V) ↪ (Fin L → Finset V) :=
      ⟨pack, fun f₁ f₂ h ↦ by
        ext c i x; have := congrFun h (eP (c, i))
        simp only [pack, Equiv.symm_apply_apply] at this; rw [this]⟩
    let Mf (R : Fin L → Finset V) :=
      (Fintype.piFinset fun c ↦ M fun i ↦ R (eP (c, i))).map pEmb
    let Tof (R μ : Fin L → Finset V) : Finset V :=
      univ \ univ.biUnion fun c ↦ cont (fun i ↦ R (eP (c, i))) (fun i ↦ μ (eP (c, i)))
    let Dall := (Fintype.piFinset fun _ : Fin L ↦
      powersetLe (univ : Finset V) rS).filter (IsDisjointIncrementTuple L rS)
    let emb : V ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hRsl (R : Fin L → Finset V) (hR : IsDisjointIncrementTuple L rS R) c :
        IsDisjointIncrementTuple D rS fun i ↦ R (eP (c, i)) := by
      rw [isDisjointIncrementTuple_iff] at hR ⊢
      exact ⟨fun _ _ h ↦ hR.1 fun he ↦ h (Prod.mk.inj (eP.injective he)).2,
        fun _ ↦ hR.2 _⟩
    have hMR R (hR : IsDisjointIncrementTuple L rS R) : #(Mf R) ≤ 2 ^ (L * ∑ k, #(R k)) := by
      rw [card_map, Fintype.card_piFinset]
      refine (prod_le_prod fun c _ ↦ (hMprop _ (hRsl R hR c)).1).trans ?_
      rw [prod_pow_eq_pow_sum, ← mul_sum, ← Fintype.sum_prod_type',
        Fintype.sum_equiv eP _ (fun k ↦ #(R k)) fun ⟨_, _⟩ ↦ rfl]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left D (by omega)))
    have hcov : (univ : Finset V).powerset.filter (fun U ↦ ¬ IsRado (U.map emb)) ⊆
        Dall.biUnion fun R ↦ (Mf R).biUnion fun μ ↦
          (univ : Finset V).powerset.filter fun U ↦
            univ.biUnion R ⊆ U ∧ Disjoint (Tof R μ) U := by
      intro U hU
      rcases mem_filter.mp hU with ⟨hUp, hnot⟩
      dsimp only [IsRado] at hnot; push Not at hnot; obtain ⟨χ, hχ⟩ := hnot
      let I c := U.filter fun v ↦ χ v.1 = c
      have hIi c : (radoHypergraph A' N).IsWeakIndep (I c) :=
        isWeakIndep_iff.mpr fun e he hs ↦ by
          obtain ⟨_, x, hi, him, hsol⟩ := (mem_radoHypergraph_edges A' N).mp he
          have hv j : x j ∈ I c := hs (him ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)
          exact hχ (fun j ↦ (x j).1)
            (fun j ↦ mem_map.mpr ⟨x j, (mem_filter.mp (hv j)).1, rfl⟩)
            (Subtype.val_injective.comp hi) ⟨c, fun j ↦ (mem_filter.mp (hv j)).2⟩ hsol
      let hi c := hIprop (I c) (hIi c)
      let fI c := Φ (I c)
      let μOf c := (hi c).2.choose
      have hμs c := (hi c).2.choose_spec
      have hφ c := isDisjointIncrementTuple_iff.mp (hi c).1
      have hsub c i : fI c i ⊆ I c :=
        (subset_biUnion_of_mem (fI c) (mem_univ i)).trans (hμs c).2.1
      let Ra := pack fI
      have hRd : IsDisjointIncrementTuple L rS Ra := isDisjointIncrementTuple_iff.mpr
        ⟨fun k₁ k₂ hne ↦ by
          by_cases hc : (eP.symm k₁).1 = (eP.symm k₂).1
          · simpa only [Ra, pack, hc] using (hφ _).1 fun h ↦
              hne (eP.symm.injective (Prod.ext hc h))
          · exact Disjoint.mono (hsub _ _) (hsub _ _) <| disjoint_left.mpr fun _ h1 h2 ↦
              hc ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
         fun _ ↦ (hφ _).2 _⟩
      refine mem_biUnion.mpr ⟨Ra, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦
          mem_powersetLe.mpr ⟨subset_univ _, (isDisjointIncrementTuple_iff.mp hRd).2 k⟩, hRd⟩,
        mem_biUnion.mpr ⟨pack μOf, mem_map.mpr ⟨μOf, Fintype.mem_piFinset.mpr fun c ↦ by
            simpa only [Ra, hunp] using (hμs c).1, rfl⟩,
          mem_filter.mpr ⟨hUp,
            biUnion_subset.mpr fun _ _ ↦ (hsub _ _).trans (filter_subset _ _),
            disjoint_left.mpr fun v hvT hvU ↦ (mem_sdiff.mp hvT).2 <| mem_biUnion.mpr
              ⟨χ v.1, mem_univ _, by
                simpa only [Ra, hunp] using
                  (hμs (χ v.1)).2.2 (mem_filter.mpr ⟨hvU, rfl⟩)⟩⟩⟩⟩
    let w := bernoulliWeight (p N) (univ : Finset V)
    have hbw U : 0 ≤ w U := bernoulliWeight_nonneg (hp N).1 (hp N).2 univ U
    let cell (R μ : Fin L → Finset V) : ℝ :=
      ∑ U ∈ (univ : Finset V).powerset.filter
        (fun U ↦ univ.biUnion R ⊆ U ∧ Disjoint (Tof R μ) U), w U
    have hunion : 1 - prob N ≤ ∑ R ∈ Dall, ∑ μ ∈ Mf R, cell R μ := by
      have hcm : 1 - prob N =
          ∑ U ∈ (univ : Finset V).powerset.filter (fun U ↦ ¬ IsRado (U.map emb)), w U := by
        rw [show 1 - prob N = ∑ S ∈ (Icc 1 N).powerset.filter (fun S ↦ ¬ IsRado S),
            bernoulliWeight (p N) (Icc 1 N) S by
          dsimp only [prob]
          rw [← sum_bernoulliWeight_powerset (p N) (Icc 1 N), ← sum_sub_distrib, sum_filter]
          exact sum_congr rfl fun S _ ↦ by by_cases h : IsRado S <;> simp [Set.indicator, h]]
        symm
        refine sum_bij (fun U _ ↦ U.map emb) (fun U h ↦ ?_)
          (fun _ _ _ _ h ↦ Finset.map_injective emb h) (fun S h ↦ ?_) fun U _ ↦ ?_
        · rcases mem_filter.mp h with ⟨_, hn⟩
          exact mem_filter.mpr ⟨mem_powerset.mpr fun _ hx ↦ by
            rcases mem_map.mp hx with ⟨v, -, rfl⟩; exact v.2, hn⟩
        · rcases mem_filter.mp h with ⟨hp', hn⟩
          have hm : (S.subtype (· ∈ Icc 1 N)).map emb = S := by
            ext x; simp only [mem_map, emb, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨_, h, he⟩ ↦ he ▸ mem_subtype.mp h,
              fun h ↦ ⟨⟨x, mem_powerset.mp hp' h⟩, mem_subtype.mpr h, rfl⟩⟩
          exact ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hm.symm ▸ hn⟩, hm⟩
        · have hsub : U.map emb ⊆ Icc 1 N := fun _ hx ↦ by
            rcases mem_map.mp hx with ⟨v, -, rfl⟩; exact v.2
          simp only [w, V, bernoulliWeight_def, card_sdiff_of_subset (subset_univ U),
            card_sdiff_of_subset hsub, card_univ, Fintype.card_coe, card_map]
      rw [hcm]
      have hbi {ι : Type} (s : Finset ι) (g : ι → Finset (Finset V)) :
          ∑ U ∈ s.biUnion g, w U ≤ ∑ i ∈ s, ∑ U ∈ g i, w U := by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [biUnion_insert, sum_insert ha]
          linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := w),
            sum_nonneg fun U (_ : U ∈ g a ∩ s.biUnion g) ↦ hbw U]
      exact (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ hbw _).trans <|
        (hbi Dall _).trans <| sum_le_sum fun _ _ ↦ hbi _ _
    have hcell R (hR : IsDisjointIncrementTuple L rS R) μ (hμ : μ ∈ Mf R) :
        cell R μ ≤ (p N) ^ #(univ.biUnion R) * Real.exp (-δ * p N * N) := by
      by_cases hd : Disjoint (Tof R μ) (univ.biUnion R)
      · have hTsub : Tof R μ ⊆ univ \ univ.biUnion R := fun v hv ↦
          mem_sdiff.mpr ⟨mem_univ v, fun h ↦ disjoint_left.mp hd hv h⟩
        have hTc : δ * N ≤ #(Tof R μ) := homit _ fun c ↦ by
          rcases mem_map.mp hμ with ⟨f, hf, rfl⟩
          change (#((radoHypergraph A' N).induce
            (cont (fun i ↦ R (eP (c, i))) fun i ↦ pack f (eP (c, i)))).edges : ℝ) ≤ _
          rw [hunp]; exact (hMprop _ (hRsl R hR c)).2 _ (Fintype.mem_piFinset.mp hf c)
        have h1 := sum_bernoulliWeight_disjoint_mgf (subset_univ (univ.biUnion R)) hTsub (p N) 0
        have hce : cell R μ = (p N) ^ #(univ.biUnion R) * (1 - p N) ^ #(Tof R μ) := by
          dsimp only [cell, w]
          rw [show ∑ U ∈ (univ : Finset V).powerset.filter
                (fun U ↦ univ.biUnion R ⊆ U ∧ Disjoint (Tof R μ) U),
                bernoulliWeight (p N) univ U =
              ∑ U ∈ (univ : Finset V).powerset, bernoulliWeight (p N) univ U *
                (if univ.biUnion R ⊆ U then (0 : ℝ) ^ #(Tof R μ ∩ U) else 0) by
            rw [sum_filter]; refine sum_congr rfl fun U _ ↦ ?_
            by_cases hS' : univ.biUnion R ⊆ U
            · by_cases hD : Disjoint (Tof R μ) U
              · simp [hS', hD, disjoint_iff_inter_eq_empty.mp hD]
              · simp [hS', hD, zero_pow fun h0 ↦
                  hD (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0))]
            · simp [hS'], h1, mul_zero, add_zero]
        rw [hce]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hp N).1 _)
        refine (pow_le_pow_left₀ (sub_nonneg.mpr (hp N).2)
          (by linarith [Real.add_one_le_exp (-(p N))] : 1 - p N ≤ Real.exp (-(p N))) _).trans ?_
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      · dsimp only [cell]
        rw [sum_eq_zero fun _ hU ↦
          absurd ((mem_filter.mp hU).2.2.mono_right (mem_filter.mp hU).2.1) hd]
        positivity
    have hθu : sτ ≤ (2 : ℝ) ^ L * p N := by
      have h1 : Ct ≤ (2 : ℝ) ^ L * Cr := by
        have : Ct / (2 : ℝ) ^ L ≤ Cr := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ (by positivity)] at this; linarith
      nlinarith
    have hse := sum_disjointIncrement_mul_le (D := Dall) (fun _ hR ↦ (mem_filter.mp hR).2)
      hsτ (hp N).1 hθu (Real.exp_pos _).le hMR hcell
    have hent : (L : ℝ) * sτ * Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p N) / sτ) *
        (Fintype.card V : ℝ) ≤ (δ / 2) * p N * N := by
      dsimp only [V]; rw [Fintype.card_coe, Nat.card_Icc, add_tsub_cancel_right]
      let Al : ℝ := Real.exp 1 * (2 : ℝ) ^ L
      let x : ℝ := sτ / p N
      have hx0 : 0 < x := div_pos hsτ hp_pos
      have hA0 : 0 < Al := by positivity
      have hx : x * Cr ≤ Ct := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]; dsimp only [sτ]; nlinarith
      have hCge : 16 * (L : ℝ) ^ 2 * Al * Ct ≤ Cr * δ ^ 2 := by
        have h1 : 16 * (L : ℝ) ^ 2 * Al * Ct / δ ^ 2 + 1 ≤ Cr :=
          (le_max_right _ _).trans (le_max_right _ _)
        exact (div_le_iff₀ (by positivity)).mp (by linarith)
      have hsq : 4 * (L : ℝ) ^ 2 * (Al * x) ≤ (δ / 2) ^ 2 := by
        have : 4 * (L : ℝ) ^ 2 * (Al * x) * Cr ≤ 4 * (L : ℝ) ^ 2 * Al * Ct := by
          nlinarith [show 0 ≤ 4 * (L : ℝ) ^ 2 * Al by positivity]
        nlinarith
      have hl : (L : ℝ) * (x * Real.log (Al / x)) ≤ δ / 2 := by
        have h1 : Real.log (Al / x) ≤ 2 * Real.sqrt (Al / x) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hA0 hx0))
          have : Real.log (Al / x) = 2 * Real.log (Real.sqrt (Al / x)) := by
            conv_lhs => rw [← Real.sq_sqrt (div_pos hA0 hx0).le]
            rw [Real.log_pow, Nat.cast_ofNat]
          linarith
        have h2 : (2 * (L : ℝ) * x * Real.sqrt (Al / x)) ^ 2 = 4 * (L : ℝ) ^ 2 * (Al * x) := by
          rw [mul_pow, Real.sq_sqrt (div_pos hA0 hx0).le]; field_simp [hx0.ne']; ring
        have h3 : 2 * (L : ℝ) * x * Real.sqrt (Al / x) ≤ δ / 2 := by
          nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (L : ℝ) * x)
            (Real.sqrt_nonneg (Al / x))]
        have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L : ℝ) * x)
        linarith
      rw [show (L : ℝ) * sτ * Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p N) / sτ) =
          p N * ((L : ℝ) * (x * Real.log (Al / x))) by
        rw [show Real.exp 1 * ((2 : ℝ) ^ L * p N) / sτ = Al / x by
          dsimp only [Al, x]; field_simp [hsτ.ne', hp_pos.ne']]
        dsimp only [x]; field_simp [hp_pos.ne']]
      nlinarith [mul_pos hp_pos hNpos]
    refine hunion.trans (hse.trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (N : ℝ) ^ (1 - 1 / m1') = τ * N := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one, mul_comm]
    rw [this]; nlinarith [mul_pos hδ hNpos, show Cr * τ ≤ p N from hpN]
  have h0 : Filter.Tendsto
      (fun N : ℕ ↦ 1 - Real.exp (-(δ * Cr / 2) * (N : ℝ) ^ (1 - 1 / m1')))
      Filter.atTop (nhds 1) := by
    have hα : 0 < 1 - 1 / m1' := sub_pos.mpr ((div_lt_one (by linarith)).mpr hm1)
    simpa using tendsto_const_nhds.sub <| Real.tendsto_exp_atBot.comp <|
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < δ * Cr / 2)) <|
        (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds
    (hgap.mono fun _ h ↦ by linarith) hle

end

end Matrix
