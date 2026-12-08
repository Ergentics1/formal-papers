module

public import PaperLib.Combinatorics.HypergraphRegularity.WeightedScythe
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
import Mathlib.Analysis.SpecificLimits.Basic

/-! Weighted hypergraph container theorem and disjoint-increment container tree. -/

open Finset
open scoped BigOperators

namespace TauCeti.UniformHypergraph

public section

private def st {V : Type*} [Fintype V] {D : ℕ}
    (f : Finset V → Finset V → Fin D → Finset V)
    (g : Finset V → (Fin D → Finset V) → Finset V) (I : Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => g (st f g I ℓ) (f (st f g I ℓ) I)

private def tr {V : Type*} [Fintype V] {D : ℕ}
    (g : Finset V → (Fin D → Finset V) → Finset V)
    (T : ℕ → Fin D → Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => g (tr g T ℓ) (T ℓ)

private lemma tr_eq_st {V : Type*} [Fintype V] {D : ℕ}
    (f : Finset V → Finset V → Fin D → Finset V)
    (g : Finset V → (Fin D → Finset V) → Finset V)
    (I : Finset V) (T : ℕ → Fin D → Finset V) :
    ∀ ℓ, (∀ j < ℓ, T j = f (st f g I j) I) → tr g T ℓ = st f g I ℓ
  | 0, _ => rfl
  | ℓ + 1, h => by rw [tr, st, tr_eq_st f g I T ℓ fun j hj ↦ h j (by omega), h ℓ (by omega)]

/-- Weighted hypergraph container theorem (Balogh--Morris--Samotij). -/
theorem exists_weightedContainer.{u} {r : ℕ} (hr : 1 ≤ r) :
    ∀ {K ε : ℝ}, 0 < K → 0 < ε → ε < 1 →
      ∃ (D : ℕ) (C : ℝ), 0 < C ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (w : Finset V → ℕ) {τ : ℝ},
          0 < τ → 0 < totalWeight w → IsWeightBounded r w K τ →
          ∃ (S : Finset V → Fin D → Finset V) (g : (Fin D → Finset V) → Finset V),
            ∀ I : Finset V, IsWeightIndep w I →
              (∀ j : Fin D, S I j ⊆ I) ∧
              (∀ j : Fin D, (#(S I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
              I ⊆ g (S I) ∧
              (totalWeight (restrictWeight w (g (S I))) : ℝ) ≤ ε * (totalWeight w : ℝ) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    by_cases hr' : r' = 0
    · subst hr'; rename_i K ε; intro _ hε0 _
      refine ⟨0, 1, zero_lt_one, fun {V} _ _ w τ _ _ hb ↦ ?_⟩
      obtain ⟨g, hg⟩ := exists_weightedContainer_one w hb.isUniformWeight
      exact ⟨fun _ ↦ Fin.elim0, g, fun I hI ↦
        ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, (hg I hI).1,
         by rw [(hg I hI).2, Nat.cast_zero]; positivity⟩⟩
    · rename_i K ε; intro hK hε0 _
      classical
      let K₁ : ℝ := K / ε
      have hK₁ : 0 < K₁ := div_pos hK hε0
      let B : ℝ := 1 + 2 * K₁ * max 1 K₁
      let M : ℝ := 16 * (2 : ℝ) ^ (r' + 1) * K₁ * B
      have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
      have hM : 0 < M := by dsimp only [M]; positivity
      obtain ⟨D', C', _, hrec⟩ :=
        ih (by omega) hM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      let C : ℝ := max (16 * B) (max (4 * B / (r' + 1 : ℕ)) C')
      let δ : ℝ := min (1 / (4 * max 1 K₁)) (1 / (2 * max 1 M))
      have hC : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * B) (le_max_left _ _)
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ1 : δ < 1 := (min_le_left _ _).trans_lt
        (by rw [div_lt_one (by positivity)]; linarith [le_max_left (1 : ℝ) K₁])
      have hδM : δ ≤ 1 / (2 * M) := (min_le_right _ _).trans <|
        one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right (1 : ℝ) M])
      have hδK : δ ≤ 1 / (4 * K₁) := (min_le_left _ _).trans <|
        one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right (1 : ℝ) K₁])
      obtain ⟨L₀, hL₀⟩ :=
        exists_pow_lt_of_lt_one (div_pos hε0 hK) (by linarith : 1 - δ < 1)
      let L := L₀ + 1
      have hL : (1 - δ) ^ L < ε / K := (pow_le_pow_of_le_one (by linarith) (by linarith)
        (Nat.le_succ L₀)).trans_lt hL₀
      refine ⟨L * (D' + 1), C, hC, fun {V} _ _ w τ hτ hw hb ↦ ?_⟩
      by_cases hτl : 1 / (16 * B) ≤ τ
      · refine ⟨fun I _ ↦ I, fun T ↦ T ⟨0, by positivity⟩, fun I hI ↦
          ⟨fun _ ↦ Subset.rfl, fun _ ↦ by
            have h1 : 1 ≤ 16 * B * τ := by rw [div_le_iff₀ (by positivity)] at hτl; linarith
            have h2 : (#I : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ I
            have h3 : 16 * B ≤ C := le_max_left _ _
            have : 1 ≤ C * τ := by nlinarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)],
           Subset.rfl, by
            have hz : totalWeight (restrictWeight w I) = 0 := by
              rw [totalWeight_def]; exact sum_eq_zero fun e _ ↦ by
                simp only [restrictWeight_apply]; split_ifs with h
                · by_contra hn; exact hI.not_subset (Nat.pos_of_ne_zero hn) h
                · rfl
            rw [hz, Nat.cast_zero]; positivity⟩⟩
      · push Not at hτl
        let hd (U : Finset V) : Prop := ε * totalWeight w < totalWeight (restrictWeight w U)
        have hsc (U : Finset V) (h : hd U) := scythe_single_run (by omega : 2 ≤ r' + 1) hK₁ hτ
          (by rw [totalWeight_pullbackWeight]
              exact_mod_cast (mul_pos hε0 (Nat.cast_pos.mpr hw)).trans h)
          (isWeightBounded_pullbackWeight hK.le hτ.le hε0 hb U h.le) hτl
        let a U h := (hsc U h).choose_spec.choose
        let P U h S₀ : Prop :=
          0 < totalWeight (a U h S₀) ∧ IsWeightBounded r' (a U h S₀) M τ
        let emb (U : Finset V) : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let fS (U I : Finset V) : Fin (D' + 1) → Finset V :=
          if h : hd U then
            let Is := I.subtype (· ∈ U)
            let S₀ := (hsc U h).choose Is
            Fin.cons (S₀.map (emb U)) fun j ↦
              if hP : P U h S₀ then ((hrec (a U h S₀) hτ hP.1 hP.2).choose Is j).map (emb U)
              else ∅
          else fun _ ↦ ∅
        let gS (U : Finset V) (T : Fin (D' + 1) → Finset V) : Finset V :=
          if h : hd U then
            let S₀ := (T 0).subtype (· ∈ U)
            if hP : P U h S₀ then
              ((hrec (a U h S₀) hτ hP.1 hP.2).choose_spec.choose
                fun j ↦ (T j.succ).subtype (· ∈ U)).map (emb U)
            else (univ \ (hsc U h).choose_spec.choose_spec.choose S₀).map (emb U)
          else U
        have hstep (U I : Finset V) (hI : IsWeightIndep w I) (hIU : I ⊆ U) :
            (∀ j, fS U I j ⊆ I) ∧ (∀ j, (#(fS U I j) : ℝ) ≤ C * τ * Fintype.card V) ∧
            I ⊆ gS U (fS U I) ∧ gS U (fS U I) ⊆ U ∧
            ((totalWeight (restrictWeight w (gS U (fS U I))) : ℝ) ≤ ε * totalWeight w ∨
              (#(gS U (fS U I)) : ℝ) ≤ (1 - δ) * #U) := by
          by_cases h : hd U
          · let Is := I.subtype (· ∈ U)
            let S₀ := (hsc U h).choose Is
            obtain ⟨hSsub, hScard, hWdisj, haInd, hcases⟩ :=
              (hsc U h).choose_spec.choose_spec.choose_spec Is (isWeightIndep_pullbackWeight hI)
            have h0eq : fS U I 0 = S₀.map (emb U) := by simp [fS, h, S₀, Is]
            have h0 : (fS U I 0).subtype (· ∈ U) = S₀ := by
              rw [h0eq]; ext ⟨v, hv⟩; simp [emb, hv]
            have hcardU : (Fintype.card ↥U : ℝ) ≤ Fintype.card V := by
              rw [Fintype.card_coe]; exact_mod_cast card_le_univ U
            have hsub0 : S₀.map (emb U) ⊆ I := fun _ hv ↦ by
              rcases mem_map.mp hv with ⟨u, hu, rfl⟩; exact mem_subtype.mp (hSsub hu)
            have hsc0 : (#(S₀.map (emb U)) : ℝ) ≤ C * τ * Fintype.card V := by
              rw [card_map]
              have h4 : 4 * B / (r' + 1 : ℕ) ≤ C := (le_max_left _ C').trans (le_max_right _ _)
              exact hScard.trans <| mul_le_mul (mul_le_mul_of_nonneg_right h4 hτ.le) hcardU
                (Nat.cast_nonneg _) (by positivity)
            have hsubU (A : Finset ↥U) : A.map (emb U) ⊆ U := fun _ hv ↦ by
              rcases mem_map.mp hv with ⟨⟨_, hu⟩, -, rfl⟩; exact hu
            by_cases hP : P U h S₀
            · let rc := hrec (a U h S₀) hτ hP.1 hP.2
              have hs := rc.choose_spec.choose_spec Is haInd
              have hsucc (j : Fin D') : fS U I j.succ = (rc.choose Is j).map (emb U) := by
                simp only [fS, h, ↓reduceDIte, Fin.cons_succ]
                split_ifs with hP'; · rfl
                · exact absurd hP hP'
              have ht : (fun j ↦ (fS U I j.succ).subtype (· ∈ U)) = rc.choose Is := by
                ext j ⟨v, hv⟩; simp [hsucc, emb, hv]
              have hge : gS U (fS U I) = (rc.choose_spec.choose (rc.choose Is)).map (emb U) := by
                dsimp only [gS]; simp only [h, ↓reduceDIte]
                rw [h0]; simp only [hP, ↓reduceDIte, ht]
              have hC' : C' ≤ C := (le_max_right _ C').trans (le_max_right _ _)
              refine ⟨Fin.cases (h0eq ▸ hsub0) fun j _ hv ↦ by
                  rw [hsucc] at hv; rcases mem_map.mp hv with ⟨u, hu, rfl⟩
                  exact mem_subtype.mp (hs.1 j hu),
                Fin.cases (h0eq ▸ hsc0) fun j ↦ by
                  rw [hsucc, card_map]
                  exact (hs.2.1 j).trans <| mul_le_mul (mul_le_mul_of_nonneg_right hC' hτ.le)
                    hcardU (Nat.cast_nonneg _) (by positivity),
                hge ▸ fun v hv ↦
                  mem_map.mpr ⟨⟨v, hIU hv⟩, hs.2.2.1 (mem_subtype.mpr hv), rfl⟩,
                hge ▸ hsubU _, Or.inr <| hge ▸ by
                  let Cu := rc.choose_spec.choose (rc.choose Is)
                  have hE : (0 : ℝ) < totalWeight (a U h S₀) := Nat.cast_pos.mpr hP.1
                  have hsub : (totalWeight (a U h S₀) : ℝ) -
                      totalWeight (restrictWeight (a U h S₀) Cu) ≤
                      ∑ v ∈ univ \ Cu, (weightCodegree (a U h S₀) {v} : ℝ) := by
                    rw [← Nat.cast_sub (totalWeight_le_of_le fun _ ↦ by
                      simp only [restrictWeight_apply]; split_ifs <;> omega), ← Nat.cast_sum]
                    exact_mod_cast totalWeight_sub_restrictWeight_le _ Cu
                  have hdeg : (∑ v ∈ univ \ Cu, (weightCodegree (a U h S₀) {v} : ℝ)) *
                      Fintype.card ↥U ≤ #(univ \ Cu) * (M * totalWeight (a U h S₀)) := by
                    rw [sum_mul]; exact (sum_le_sum fun v _ ↦ by
                      simpa using hP.2.codegree_le le_rfl (by omega) (card_singleton v)).trans_eq
                      (by simp)
                  have h2 := le_of_mul_le_mul_right (by
                    have := hs.2.2.2
                    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ↥U)] :
                    (Fintype.card ↥U : ℝ) * totalWeight (a U h S₀) ≤
                      #(univ \ Cu) * (2 * M) * totalWeight (a U h S₀)) hE
                  have hc : (#(univ \ Cu) : ℝ) + #Cu = Fintype.card ↥U := by
                    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ Cu)).trans card_univ
                  have : (Fintype.card ↥U : ℝ) / (2 * M) ≤ #(univ \ Cu) := by
                    rw [div_le_iff₀ (by positivity)]; linarith
                  have hhalf : (#Cu : ℝ) ≤ (1 - 1 / (2 * M)) * Fintype.card ↥U := by
                    nlinarith [show (1 - 1 / (2 * M)) * Fintype.card ↥U =
                      Fintype.card ↥U - Fintype.card ↥U / (2 * M) by ring]
                  rw [card_map]; simpa only [Fintype.card_coe] using
                    hhalf.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
            · have hsucc (j : Fin D') : fS U I j.succ = ∅ := by
                simp only [fS, h, ↓reduceDIte, Fin.cons_succ]
                split_ifs with hP'; · exact absurd hP' hP
                · rfl
              have hge : gS U (fS U I) =
                  (univ \ (hsc U h).choose_spec.choose_spec.choose S₀).map (emb U) := by
                simp only [gS, h, ↓reduceDIte, h0, hP]
              refine ⟨Fin.cases (h0eq ▸ hsub0) fun j ↦ by rw [hsucc]; exact empty_subset _,
                Fin.cases (h0eq ▸ hsc0) fun j ↦ by
                  rw [hsucc, card_empty, Nat.cast_zero]; positivity,
                hge ▸ fun v hv ↦ mem_map.mpr ⟨⟨v, hIU hv⟩, mem_sdiff.mpr ⟨mem_univ _,
                  disjoint_right.mp hWdisj (mem_subtype.mpr hv)⟩, rfl⟩,
                hge ▸ hsubU _, Or.inr <| hge ▸ by
                  rw [card_map]; simpa only [Fintype.card_coe] using
                    (hcases.resolve_right hP).trans
                      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
          · exact ⟨fun _ ↦ by simp [fS, h],
              fun _ ↦ by simp only [fS, h, ↓reduceDIte, card_empty, Nat.cast_zero]; positivity,
              by simpa [gS, h] using hIU, by simp [gS, h],
              Or.inl (by simpa [gS, h] using not_lt.mp h)⟩
        let eLD : Fin L × Fin (D' + 1) ≃ Fin (L * (D' + 1)) := finProdFinEquiv
        let S (I : Finset V) (k : Fin (L * (D' + 1))) :=
          fS (st fS gS I (eLD.symm k).1.1) I (eLD.symm k).2
        let g (T : Fin (L * (D' + 1)) → Finset V) :=
          tr gS (fun ℓ j ↦ if hℓ : ℓ < L then T (eLD (⟨ℓ, hℓ⟩, j)) else ∅) L
        refine ⟨S, g, fun I hI ↦ ?_⟩
        have hinv (ℓ : ℕ) : I ⊆ st fS gS I ℓ ∧
            ((totalWeight (restrictWeight w (st fS gS I ℓ)) : ℝ) ≤ ε * totalWeight w ∨
              (#(st fS gS I ℓ) : ℝ) ≤ (1 - δ) ^ ℓ * Fintype.card V) := by
          induction ℓ with
          | zero =>
            simp only [st, pow_zero, one_mul, card_univ]; exact ⟨subset_univ _, Or.inr le_rfl⟩
          | succ ℓ ihℓ =>
            obtain ⟨_, _, hIn, hsub, hdisj⟩ := hstep _ I hI ihℓ.1
            refine ⟨hIn, ?_⟩
            by_cases hlow :
                (totalWeight (restrictWeight w (st fS gS I ℓ)) : ℝ) ≤ ε * totalWeight w
            · left
              exact (Nat.cast_le.mpr <| totalWeight_le_of_le fun _ ↦ by
                simp only [restrictWeight_apply]; split_ifs with h1 h2
                exacts [le_rfl, absurd (h1.trans hsub) h2, Nat.zero_le _, le_rfl]).trans hlow
            · exact hdisj.elim Or.inl fun hsh ↦ Or.inr <| hsh.trans <| by
                have h1 := mul_le_mul_of_nonneg_left (ihℓ.2.resolve_left hlow)
                  (by linarith : 0 ≤ 1 - δ)
                linarith [show (1 - δ) * ((1 - δ) ^ ℓ * Fintype.card V) =
                  (1 - δ) ^ (ℓ + 1) * Fintype.card V by rw [pow_succ']; ring]
        have hge : g (S I) = st fS gS I L :=
          tr_eq_st fS gS I _ L fun ℓ hℓ ↦ by ext j v; simp [hℓ, S]
        refine ⟨fun k ↦ (hstep _ I hI (hinv _).1).1 _,
          fun k ↦ (hstep _ I hI (hinv _).1).2.1 _,
          hge ▸ (hinv L).1, hge ▸ (hinv L).2.elim id fun hcard ↦ ?_⟩
        by_contra hgt; push Not at hgt
        let UL := st fS gS I L
        have hN : (0 : ℝ) < Fintype.card V :=
          Nat.cast_pos.mpr (card_pos_of_totalWeight_pos (by omega) hb.isUniformWeight hw)
        have hsum : totalWeight (restrictWeight w UL) ≤ ∑ v ∈ UL, weightCodegree w {v} := by
          have h1 := sum_weightCodegree_singleton (r := r' + 1) (w := restrictWeight w UL) <|
            isUniformWeight_iff.mpr fun _ he ↦ by
              simp only [restrictWeight_apply] at he; split_ifs at he
              exacts [hb.isUniformWeight.card_eq he, by omega]
          have h2 : ∑ v : V, weightCodegree (restrictWeight w UL) {v} =
              ∑ v ∈ UL, weightCodegree (restrictWeight w UL) {v} :=
            (sum_subset (subset_univ UL) fun v _ hv ↦ by
              rw [weightCodegree_def]; exact sum_eq_zero fun e he ↦ by
                have hn : ¬ e ⊆ UL :=
                  fun h ↦ hv (h (singleton_subset_iff.mp (mem_filter.mp he).2))
                simp [restrictWeight_apply, hn]).symm
          have h3 : ∑ v ∈ UL, weightCodegree (restrictWeight w UL) {v} ≤
              ∑ v ∈ UL, weightCodegree w {v} :=
            sum_le_sum fun _ _ ↦ weightCodegree_le_of_le
              (fun _ ↦ by simp only [restrictWeight_apply]; split_ifs <;> omega) _
          have := Nat.le_mul_of_pos_left (totalWeight (restrictWeight w UL))
            (by omega : 1 ≤ r' + 1)
          omega
        have hc : (totalWeight (restrictWeight w UL) : ℝ) ≤
            ∑ v ∈ UL, (weightCodegree w {v} : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hsum
        have hd : (totalWeight (restrictWeight w UL) : ℝ) * Fintype.card V ≤
            #UL * (K * totalWeight w) := (mul_le_mul_of_nonneg_right hc hN.le).trans <| by
          rw [sum_mul]; exact (sum_le_sum fun v _ ↦ by
            simpa using hb.codegree_le le_rfl (by omega) (card_singleton v)).trans_eq (by simp)
        have h1 := mul_lt_mul_of_pos_right (hcard.trans_lt (mul_lt_mul_of_pos_right hL hN))
          (mul_pos hK (Nat.cast_pos.mpr hw))
        rw [show (ε / K * Fintype.card V) * (K * totalWeight w) =
            ε * totalWeight w * Fintype.card V by field_simp [hK.ne']] at h1
        nlinarith

/-- Simple hypergraph container theorem for `(K, τ)`-codegree-bounded `r`-uniform hypergraphs. -/
theorem exists_uniformHypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r) {K ε : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → H.edges.Nonempty → H.IsCodegreeBounded K τ →
        ∃ (S : Finset V → Fin D → Finset V) (g : (Fin D → Finset V) → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            (∀ j : Fin D, S I j ⊆ I) ∧
            (∀ j : Fin D, (#(S I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
            I ⊆ g (S I) ∧
            (#(H.induce (g (S I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  obtain ⟨D, C, hC, h⟩ := exists_weightedContainer.{u} hr hK hε0 hε1
  refine ⟨D, C, hC, fun {V} _ _ H τ hτ hne hb ↦ ?_⟩
  obtain ⟨S, g, hSg⟩ := h (indicatorWeight H) hτ
    (by rw [totalWeight_indicatorWeight]; exact card_pos.mpr hne)
    (isWeightBounded_indicatorWeight hb)
  exact ⟨S, g, fun I hI ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hSg I ((isWeightIndep_indicatorWeight_iff H I).mpr hI)
    exact ⟨h1, h2, h3, by
      simpa only [totalWeight_restrictWeight_indicatorWeight,
        totalWeight_indicatorWeight] using h4⟩⟩

/-- Disjoint-increment container tree matching `ContainerTransference`. -/
theorem exists_disjointContainerTree.{u} {r : ℕ} (hr : 1 ≤ r) {K ε : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → H.edges.Nonempty → H.IsCodegreeBounded K τ →
        let rStar := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
        ∃ (Φ : Finset V → Fin D → Finset V)
          (M : (Fin D → Finset V) → Finset (Fin D → Finset V))
          (cont : (Fin D → Finset V) → (Fin D → Finset V) → Finset V),
          (∀ R, IsDisjointIncrementTuple D rStar R →
            #(M R) ≤ 2 ^ (D * ∑ i, #(R i)) ∧
            ∀ μ ∈ M R, (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (∀ I : Finset V, H.IsWeakIndep I →
            IsDisjointIncrementTuple D rStar (Φ I) ∧
            ∃ μ ∈ M (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ) := by
  classical
  obtain ⟨D, C, hC, hcont⟩ := exists_uniformHypergraph_container.{u} hr hK hε0 hε1
  refine ⟨D, C, hC, fun {V} _ _ H τ hτ hne hb ↦ ?_⟩
  obtain ⟨S, g, hSg⟩ := hcont H hτ hne hb
  let Φ (I : Finset V) (i : Fin D) := S I i \ (univ.filter (· < i)).biUnion (S I)
  let cont (R μ : Fin D → Finset V) := g fun i ↦ R i ∪ μ i
  let M (R : Fin D → Finset V) :=
    (Fintype.piFinset fun i ↦ ((univ.filter (· < i)).biUnion R).powerset).filter
      fun μ ↦ (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * #H.edges
  refine ⟨Φ, M, cont, fun R _ ↦ ⟨?_, fun _ h ↦ (mem_filter.mp h).2⟩, fun I hI ↦ ?_⟩
  · refine (card_filter_le _ _).trans ((Fintype.card_piFinset _).trans_le ?_)
    simp only [card_powerset, Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right (by omega) <| (sum_le_sum fun _ _ ↦
      (card_le_card (biUnion_subset_biUnion_of_subset_left R (filter_subset _ _))).trans
        card_biUnion_le).trans_eq (by simp [smul_eq_mul])
  · obtain ⟨h1, h2, h3, h4⟩ := hSg I hI
    have hlt {i j : Fin D} (h : i < j) : Disjoint (Φ I i) (Φ I j) :=
      disjoint_left.mpr fun _ hxi hxj ↦ (mem_sdiff.mp hxj).2
        (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, (mem_sdiff.mp hxi).1⟩)
    let μ (i : Fin D) := S I i ∩ (univ.filter (· < i)).biUnion (Φ I)
    have hbu i : (univ.filter (· < i)).biUnion (Φ I) = (univ.filter (· < i)).biUnion (S I) := by
      ext x; simp only [Φ, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff]
      refine ⟨fun ⟨j, h1, h2, _⟩ ↦ ⟨j, h1, h2⟩, fun ⟨j, h1, h2⟩ ↦ ?_⟩
      let T := univ.filter fun k ↦ x ∈ S I k
      have hn : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
      exact ⟨T.min' hn, (min'_le T j (mem_filter.mpr ⟨mem_univ _, h2⟩)).trans_lt h1,
        (mem_filter.mp (min'_mem T hn)).2, fun ⟨k, hk, hxk⟩ ↦
          not_lt.mpr (min'_le T k (mem_filter.mpr ⟨mem_univ _, hxk⟩)) hk⟩
    have hce : cont (Φ I) μ = g (S I) := congrArg g (by ext i x; simp [Φ, μ, hbu])
    exact ⟨isDisjointIncrementTuple_iff.mpr
        ⟨fun _ _ h ↦ (lt_or_gt_of_ne h).elim hlt fun h ↦ (hlt h).symm,
         fun i ↦ (card_le_card sdiff_subset).trans (Nat.le_floor (h2 i))⟩,
      μ, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_powerset.mpr inter_subset_right,
        hce ▸ h4⟩,
      biUnion_subset.mpr fun i _ ↦ sdiff_subset.trans (h1 i), hce ▸ h3⟩

end

end TauCeti.UniformHypergraph
