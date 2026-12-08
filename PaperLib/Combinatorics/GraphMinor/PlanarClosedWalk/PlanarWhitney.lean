module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Finite Whitney Uniqueness for 3-Connected Planar Maps

This module completes the proof of **Whitney's Unique Embedding Theorem** for finite 3-connected
genus-0 planar maps (`SimpleGraph.RotationScheme.IsPlanarMap.eq_or_eq_rev_of_threeConnected`): any
two genus-0 rotation schemes `R₁, R₂` on a finite 3-connected graph `G` satisfy
`R₂ = R₁ ∨ R₂ = R₁.rev`.

Building on `PlanarFace.lean`, we prove:
1. **No 3 common neighbors** (`not_three_common_neighbors_of_components`) for two distinct
   components of `G - V(F)`.
2. **Connected complement** (`RotationScheme.IsPlanarMap.connected_induce_compl_faceWalk`):
   `G - V(F)` is nonempty and connected.
3. **Face preservation and sign propagation**
   (`RotationScheme.IsPlanarMap.eq_or_eq_rev_of_threeConnected`): every facial corner sequence of
   `R₁` is preserved or reversed in `R₂`, and minimum degree `≥ 3` forces global agreement
   `R₂ = R₁` or `R₂ = R₁.rev`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Connected Complement of Every Facial Cycle -/

section ConnectedComplement

/-- **No 3 Common Neighbors**: two distinct components of `G - V(F)` cannot share three distinct
neighbors on a facial cycle `F = R.faceWalk d₀`. -/
private lemma not_three_common_neighbors_of_components [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (h3 : G.IsVertexConnected 3) (d₀ : G.Dart)
    {C₁ C₂ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent} (hC : C₁ ≠ C₂)
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < (R.faceWalk d₀).length) (hi₂ : i₂ < (R.faceWalk d₀).length)
    (hi₃ : i₃ < (R.faceWalk d₀).length) (h12 : i₁ < i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ha₁ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₁]'hi₁))
    (ha₂ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₂]'hi₂))
    (ha₃ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₃]'hi₃))
    (hb₁ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₁]'hi₁))
    (hb₂ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₂]'hi₂))
    (hb₃ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₃]'hi₃)) : False := by
  have h2c : G.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2c d₀
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  let S : Set V := {v | v ∈ F}
  let u₁ := F[i₁]'hi₁
  let u₂ := F[i₂]'hi₂
  let u₃ := F[i₃]'hi₃
  have hu12 : u₁ ≠ u₂ := fun h ↦ by have := hnd.getElem_inj_iff.mp h; omega
  have hu13 : u₁ ≠ u₃ := fun h ↦ h13 (hnd.getElem_inj_iff.mp h)
  have hu23 : u₂ ≠ u₃ := fun h ↦ h23 (hnd.getElem_inj_iff.mp h)
  obtain ⟨z, hz, π₁, π₂, π₃, hzC, hπ1_p, hπ2_p, hπ3_p, hπ1_ne, hπ2_ne, hπ3_ne,
      hπ1_C, hπ2_C, hπ3_C, hπ12, hπ13, hπ23⟩ :=
    exists_tripod_of_component (S := S) C₁ (List.getElem_mem hi₁) (List.getElem_mem hi₂)
      (List.getElem_mem hi₃) hu12 hu13 hu23 ha₁ ha₂ ha₃
  obtain ⟨w, hw, σ₁, σ₂, σ₃, hwC, hσ1_p, hσ2_p, hσ3_p, hσ1_ne, hσ2_ne, hσ3_ne,
      hσ1_C, hσ2_C, hσ3_C, hσ12, hσ13, hσ23⟩ :=
    exists_tripod_of_component (S := S) C₂ (List.getElem_mem hi₁) (List.getElem_mem hi₂)
      (List.getElem_mem hi₃) hu12 hu13 hu23 hb₁ hb₂ hb₃
  have hC12_disj : ∀ {x : V}, (∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₁) →
      ¬ (∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₂) := by
    rintro x ⟨hx, h1⟩ ⟨_, h2⟩
    exact hC (h1.symm.trans h2)
  have hsup_split : ∀ {a b : V} (q : G.Walk a b) {x : V},
      x ∈ q.support → x ∈ q.support.dropLast ∨ x = b := by
    intro a b q x hx
    have heq : q.support = q.support.dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q)]
      rw [Walk.getLast_support]
    rw [heq, List.mem_append, List.mem_singleton] at hx
    exact hx
  let P₁ : G.Walk u₁ u₂ := π₁.reverse.append π₂
  let P₂ : G.Walk u₂ u₁ := σ₂.reverse.append σ₁
  have hP1_path : P₁.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hcons := walk_support_eq_cons_tail π₂
    have hnd2 := hπ2_p.support_nodup
    rw [hcons, List.nodup_cons] at hnd2
    rw [List.nodup_append]
    refine ⟨hπ1_p.reverse.support_nodup, hnd2.2, ?_⟩
    rintro x hx1 _ hy2 rfl
    rw [Walk.support_reverse, List.mem_reverse] at hx1
    have hcons1 := walk_support_eq_cons_tail π₁
    rw [hcons1, List.mem_cons] at hx1
    rcases hx1 with rfl | hx1'
    · exact hnd2.1 hy2
    · exact hπ12 x hx1' (List.mem_of_mem_tail hy2)
  have hP2_path : P₂.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hcons := walk_support_eq_cons_tail σ₁
    have hnd1 := hσ1_p.support_nodup
    rw [hcons, List.nodup_cons] at hnd1
    rw [List.nodup_append]
    refine ⟨hσ2_p.reverse.support_nodup, hnd1.2, ?_⟩
    rintro x hx2 _ hy1 rfl
    rw [Walk.support_reverse, List.mem_reverse] at hx2
    have hcons2 := walk_support_eq_cons_tail σ₂
    rw [hcons2, List.mem_cons] at hx2
    rcases hx2 with rfl | hx2'
    · exact hnd1.1 hy1
    · exact hσ12 x hy1 (List.mem_of_mem_tail hx2')
  have hP1_ne : P₁.darts ≠ [] := by simp [P₁, Walk.darts_append, Walk.darts_reverse, hπ1_ne]
  have hP2_ne : P₂.darts ≠ [] := by simp [P₂, Walk.darts_append, Walk.darts_reverse, hσ2_ne]
  have hP1_tail_eq : P₁.support.tail = P₁.support.tail.dropLast ++ [u₂] := by
    have hcons := walk_support_eq_cons_tail P₁
    have hne_tail : P₁.support.tail ≠ [] := by
      intro hnil
      have hlen1 : P₁.support.length = 1 := by rw [hcons, hnil]; rfl
      rw [Walk.length_support] at hlen1
      have hpos : 0 < P₁.length := by
        rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hP1_ne
      omega
    conv_lhs => rw [← List.dropLast_append_getLast hne_tail]
    have hlast : P₁.support.tail.getLast hne_tail = u₂ := by
      have h1 : (u₁ :: P₁.support.tail).getLast (by simp) = P₁.support.tail.getLast hne_tail :=
        List.getLast_cons hne_tail
      rw [← h1]
      have h2 : (u₁ :: P₁.support.tail).getLast (by simp) =
          P₁.support.getLast (Walk.support_ne_nil P₁) := by
        simp only [← hcons]
      rw [h2, Walk.getLast_support]
    rw [hlast]
  have hP1_intC : ∀ x ∈ P₁.support.tail.dropLast,
      ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₁ := by
    intro x hx
    have ⟨hxu1, hxu2⟩ := ne_endpoints_of_mem_path_int hP1_path hx
    have hx_mem : x ∈ P₁.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    rw [Walk.support_append, List.mem_append] at hx_mem
    rcases hx_mem with hx1 | hx2
    · rw [Walk.support_reverse, List.mem_reverse] at hx1
      rcases hsup_split π₁ hx1 with hdl | rfl
      · exact hπ1_C x hdl
      · exact (hxu1 rfl).elim
    · rcases hsup_split π₂ (List.mem_of_mem_tail hx2) with hdl | rfl
      · exact hπ2_C x hdl
      · exact (hxu2 rfl).elim
  have hP2_memC : ∀ x ∈ P₂.support, x = u₁ ∨ x = u₂ ∨
      ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₂ := by
    intro x hx
    rw [Walk.support_append, List.mem_append] at hx
    rcases hx with hx2 | hx1
    · rw [Walk.support_reverse, List.mem_reverse] at hx2
      rcases hsup_split σ₂ hx2 with hdl | rfl
      · exact Or.inr (Or.inr (hσ2_C x hdl))
      · exact Or.inr (Or.inl rfl)
    · rcases hsup_split σ₁ (List.mem_of_mem_tail hx1) with hdl | rfl
      · exact Or.inr (Or.inr (hσ1_C x hdl))
      · exact Or.inl rfl
  have hP12_disj : ∀ x ∈ P₁.support.tail.dropLast, x ∉ P₂.support := fun x hx1 hx2 ↦ by
    have hC1 := hP1_intC x hx1
    rcases hP2_memC x hx2 with rfl | rfl | hC2
    · exact hC1.1 (List.getElem_mem hi₁)
    · exact hC1.1 (List.getElem_mem hi₂)
    · exact hC12_disj hC1 hC2
  let K := P₁.support.dropLast ++ P₂.support.dropLast
  obtain ⟨hK_cl, hK_nd⟩ :=
    isClosedSeqWalk_cycle_of_two_paths P₁ P₂ hP1_path hP2_path hP1_ne hP2_ne hP12_disj
  have hπ1_len : 1 ≤ π₁.length := by
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hπ1_ne
  have hπ2_len : 1 ≤ π₂.length := by
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hπ2_ne
  have hσ1_len : 1 ≤ σ₁.length := by
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hσ1_ne
  have hσ2_len : 1 ≤ σ₂.length := by
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hσ2_ne
  have hP1_dl_len : P₁.support.dropLast.length = π₁.length + π₂.length := by
    rw [List.length_dropLast, Walk.length_support, Walk.length_append, Walk.length_reverse]; omega
  have hP2_dl_len : P₂.support.dropLast.length = σ₂.length + σ₁.length := by
    rw [List.length_dropLast, Walk.length_support, Walk.length_append, Walk.length_reverse]; omega
  have hK_len_eq : K.length = π₁.length + π₂.length + σ₂.length + σ₁.length := by
    simp only [K, List.length_append, hP1_dl_len, hP2_dl_len]; omega
  have hK_len : 3 ≤ K.length := by omega
  let k₁ : ℕ := 0
  let k₂ : ℕ := π₁.length
  let k₃ : ℕ := π₁.length + π₂.length
  let k₄ : ℕ := π₁.length + π₂.length + σ₂.length
  have hk4_lt : k₄ < K.length := by omega
  have hK_at_k1 : K[k₁]'(by omega) = u₁ := by
    simp only [K, k₁]
    rw [List.getElem_append_left (by omega), List.getElem_dropLast, List.getElem_eq_iff]
    rw [walk_support_eq_cons_tail P₁]; rfl
  have hK_at_k2 : K[k₂]'(by omega) = z := by
    simp only [K, k₂]
    rw [List.getElem_append_left (by omega), List.getElem_dropLast]
    simp only [P₁, Walk.support_append]
    have hrev_len : π₁.reverse.support.length = π₁.length + 1 := by
      rw [Walk.length_support, Walk.length_reverse]
    rw [List.getElem_append_left (by omega)]
    have hlast : π₁.reverse.support[π₁.length]'(by omega) =
        π₁.reverse.support.getLast (Walk.support_ne_nil _) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast, Walk.getLast_support]
  have hK_at_k3 : K[k₃]'(by omega) = u₂ := by
    simp only [K, k₃]
    rw [List.getElem_append_right (by omega), List.getElem_dropLast]
    have hidx : π₁.length + π₂.length - P₁.support.dropLast.length = 0 := by omega
    simp only [hidx]
    rw [List.getElem_eq_iff, walk_support_eq_cons_tail P₂]; rfl
  have hK_at_k4 : K[k₄]'hk4_lt = w := by
    simp only [K, k₄]
    rw [List.getElem_append_right (by omega), List.getElem_dropLast]
    have hidx : π₁.length + π₂.length + σ₂.length - P₁.support.dropLast.length = σ₂.length := by
      omega
    simp only [hidx, P₂, Walk.support_append]
    have hrev_len : σ₂.reverse.support.length = σ₂.length + 1 := by
      rw [Walk.length_support, Walk.length_reverse]
    rw [List.getElem_append_left (by omega)]
    have hlast : σ₂.reverse.support[σ₂.length]'(by omega) =
        σ₂.reverse.support.getLast (Walk.support_ne_nil _) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast, Walk.getLast_support]
  have hK_mem_F : ∀ x ∈ K, x ∈ F → x = u₁ ∨ x = u₂ := by
    intro x hxK hxF
    rw [List.mem_append] at hxK
    rcases hxK with hx1 | hx2
    · have hx1' : x ∈ P₁.support := List.dropLast_subset _ hx1
      by_cases h1 : x = u₁
      · exact Or.inl h1
      · by_cases h2 : x = u₂
        · exact Or.inr h2
        · exfalso
          have hx_int : x ∈ P₁.support.tail.dropLast := by
            rw [walk_support_eq_cons_tail P₁, List.mem_cons] at hx1'
            rcases hx1' with rfl | hxr
            · exact (h1 rfl).elim
            · rw [hP1_tail_eq, List.mem_append, List.mem_singleton] at hxr
              rcases hxr with hdl | rfl
              · exact hdl
              · exact (h2 rfl).elim
          exact (hP1_intC x hx_int).1 hxF
    · rcases hP2_memC x (List.dropLast_subset _ hx2) with rfl | rfl | hC2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hC2.1 hxF).elim
  have hu3_notK : u₃ ∉ K := fun hu3K ↦ by
    rcases hK_mem_F u₃ hu3K (List.getElem_mem hi₃) with h | h
    · exact hu13 h.symm
    · exact hu23 h.symm
  have hF_disj_K_edges : ∀ e ∈ cycleEdgeSet F, e ∉ cycleEdgeSet K := by
    intro e heF heK
    rcases heK with ⟨⟨a, b⟩, ⟨m, hm, hp⟩, rfl⟩
    have ha_eq : a = K[m]'hm := congrArg Prod.fst hp
    have hb_eq : b = K[(m + 1) % K.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
    have haK : a ∈ K := ha_eq ▸ List.getElem_mem hm
    have hbK : b ∈ K := hb_eq ▸ List.getElem_mem (Nat.mod_lt _ (by omega))
    have hboth := mem_of_mem_cycleEdgeSet heF
    have ha_u : a = u₁ ∨ a = u₂ := hK_mem_F a haK hboth.1
    have hb_u : b = u₁ ∨ b = u₂ := hK_mem_F b hbK hboth.2
    have hm_is : m = k₁ ∨ m = k₃ := by
      rcases ha_u with rfl | rfl
      · left; exact hK_nd.getElem_inj_iff.mp (ha_eq.symm.trans hK_at_k1.symm)
      · right; exact hK_nd.getElem_inj_iff.mp (ha_eq.symm.trans hK_at_k3.symm)
    have hm1_is : (m + 1) % K.length = k₁ ∨ (m + 1) % K.length = k₃ := by
      rcases hb_u with rfl | rfl
      · left; exact hK_nd.getElem_inj_iff.mp (hb_eq.symm.trans hK_at_k1.symm)
      · right; exact hK_nd.getElem_inj_iff.mp (hb_eq.symm.trans hK_at_k3.symm)
    rcases hm_is with rfl | rfl
    · have : (k₁ + 1) % K.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [this] at hm1_is; omega
    · have : (k₃ + 1) % K.length = k₃ + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this] at hm1_is; omega
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hK_cl hK_nd hK_len
  have hF_fwd_col : ∀ k : ℕ, χ ((R.facePerm ^ k) d₀) = χ d₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hχ.1, ih]
  have hF_dart_eq : ∀ {d : G.Dart} {m : ℕ} (hm : m < F.length),
      d.toProd = (F[m]'hm, F[(m + 1) % F.length]'(Nat.mod_lt _ (by omega))) →
      d = (R.facePerm ^ m) d₀ := by
    intro d m hm hp
    apply Dart.ext _ _
    apply Prod.ext
    · exact (congrArg Prod.fst hp).trans (R.getElem_faceWalk d₀ hm)
    · have hstep : ((R.facePerm ^ m) d₀).snd =
          F[(m + 1) % F.length]'(Nat.mod_lt _ (by omega)) := by
        rcases facePerm_pow_mem_cycleOrderedPairs R d₀ hm with ⟨j, hj, hpj⟩
        have hjm : j = m := hnd.getElem_inj_iff.mp
          ((congrArg Prod.fst hpj).symm.trans (R.getElem_faceWalk d₀ hm).symm)
        subst hjm; exact congrArg Prod.snd hpj
      exact (congrArg Prod.snd hp).trans hstep.symm
  have hF_edge_col : ∀ d : G.Dart, d.edge ∈ cycleEdgeSet F → χ d = χ d₀ := by
    intro d hd
    rcases (dart_edge_mem_cycleEdgeSet_iff d).mp hd with ⟨m, hm, hp⟩ | ⟨m, hm, hp⟩
    · rw [hF_dart_eq hm hp, hF_fwd_col]
    · rw [← hχ.2.1 d (hF_disj_K_edges d.edge hd), hF_dart_eq hm hp, hF_fwd_col]
  obtain ⟨P_raw, hPraw_ne, hPraw_path, hPraw_int, hPraw_edges⟩ :=
    exists_cycle_arc_avoiding hcl hnd hlen hi₁ hi₂ hi₃ h12 h13.symm h23.symm
  let P_arc : G.Walk (K[k₁]'(by omega)) (K[k₃]'(by omega)) :=
    P_raw.copy hK_at_k1.symm hK_at_k3.symm
  have hParc_ne : P_arc.darts ≠ [] := by simpa [P_arc] using hPraw_ne
  have hParc_path : P_arc.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]; exact hPraw_path.support_nodup
  have hParc_edges : ∀ e ∈ P_arc.edges, e ∉ cycleEdgeSet K := fun e he ↦ by
    rw [Walk.edges_copy] at he; exact hF_disj_K_edges e (hPraw_edges e he)
  have hParc_int : ∀ x ∈ P_arc.support.tail.dropLast, x ∉ K := fun x hx hxK ↦ by
    rw [Walk.support_copy] at hx
    obtain ⟨hxF, hxu1, hxu2, _⟩ := hPraw_int x hx
    rcases hK_mem_F x hxK hxF with rfl | rfl
    · exact hxu1 rfl
    · exact hxu2 rfl
  have hParc_col : χ (P_arc.darts.head hParc_ne) = χ d₀ := by
    have hed : (P_arc.darts.head hParc_ne).edge ∈ cycleEdgeSet F := by
      have := walk_head_darts_edge_mem P_arc hParc_ne
      rw [Walk.edges_copy] at this; exact hPraw_edges _ this
    exact hF_edge_col _ hed
  let Q_raw : G.Walk z w := π₃.append σ₃.reverse
  have hQraw_path : Q_raw.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd3' := hσ3_p.reverse.support_nodup
    have hcons := walk_support_eq_cons_tail σ₃.reverse
    rw [hcons, List.nodup_cons] at hnd3'
    rw [List.nodup_append]
    refine ⟨hπ3_p.support_nodup, hnd3'.2, ?_⟩
    rintro x hx1 _ hy2 rfl
    have hy2_dl : x ∈ σ₃.support.dropLast := by
      have : σ₃.reverse.support.tail = σ₃.support.dropLast.reverse := by
        rw [Walk.support_reverse, List.tail_reverse]
      rw [this, List.mem_reverse] at hy2; exact hy2
    have hC2 := hσ3_C x hy2_dl
    rcases hsup_split π₃ hx1 with hdl | rfl
    · exact hC12_disj (hπ3_C x hdl) hC2
    · exact hC2.1 (List.getElem_mem hi₃)
  have hQraw_ne : Q_raw.darts ≠ [] := by simp [Q_raw, Walk.darts_append, hπ3_ne]
  let Q_mid : G.Walk (K[k₂]'(by omega)) (K[k₄]'hk4_lt) :=
    Q_raw.copy hK_at_k2.symm hK_at_k4.symm
  have hQmid_ne : Q_mid.darts ≠ [] := by simpa [Q_mid] using hQraw_ne
  have hQmid_path : Q_mid.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]; exact hQraw_path.support_nodup
  have hπ3_tail_notK : ∀ x ∈ π₃.support.tail, x ∉ K := by
    intro x hx hxK
    rcases hsup_split π₃ (List.mem_of_mem_tail hx) with hdl | rfl
    · have hC1 := hπ3_C x hdl
      rw [List.mem_append] at hxK
      rcases hxK with hx1 | hx2
      · have hxP1 : x ∈ P₁.support := List.dropLast_subset _ hx1
        rw [Walk.support_append, List.mem_append] at hxP1
        rcases hxP1 with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1
          have hcons := walk_support_eq_cons_tail π₁
          rw [hcons, List.mem_cons] at h1
          rcases h1 with rfl | h1'
          · have hnd3 := hπ3_p.support_nodup
            have hcons3 := walk_support_eq_cons_tail π₃
            rw [hcons3, List.nodup_cons] at hnd3
            exact hnd3.1 hx
          · exact hπ13 x h1' (List.mem_of_mem_tail hx)
        · exact hπ23 x h2 (List.mem_of_mem_tail hx)
      · rcases hP2_memC x (List.dropLast_subset _ hx2) with rfl | rfl | hC2
        · exact hC1.1 (List.getElem_mem hi₁)
        · exact hC1.1 (List.getElem_mem hi₂)
        · exact hC12_disj hC1 hC2
    · exact hu3_notK hxK
  have hσ3_tail_notK : ∀ x ∈ σ₃.support.tail, x ∉ K := by
    intro x hx hxK
    rcases hsup_split σ₃ (List.mem_of_mem_tail hx) with hdl | rfl
    · have hC2 := hσ3_C x hdl
      rw [List.mem_append] at hxK
      rcases hxK with hx1 | hx2
      · have hxP1 : x ∈ P₁.support := List.dropLast_subset _ hx1
        have hcons := walk_support_eq_cons_tail P₁
        rw [hcons, List.mem_cons] at hxP1
        rcases hxP1 with rfl | hx1'
        · exact hC2.1 (List.getElem_mem hi₁)
        · rw [hP1_tail_eq, List.mem_append, List.mem_singleton] at hx1'
          rcases hx1' with hint | rfl
          · exact hC12_disj (hP1_intC x hint) hC2
          · exact hC2.1 (List.getElem_mem hi₂)
      · have hxP2 : x ∈ P₂.support := List.dropLast_subset _ hx2
        rw [Walk.support_append, List.mem_append] at hxP2
        rcases hxP2 with h2 | h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          have hcons := walk_support_eq_cons_tail σ₂
          rw [hcons, List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · have hnd3 := hσ3_p.support_nodup
            have hcons3 := walk_support_eq_cons_tail σ₃
            rw [hcons3, List.nodup_cons] at hnd3
            exact hnd3.1 hx
          · exact hσ23 x h2' (List.mem_of_mem_tail hx)
        · exact hσ13 x h1 (List.mem_of_mem_tail hx)
    · exact hu3_notK hxK
  have hQmid_int : ∀ x ∈ Q_mid.support.tail.dropLast, x ∉ K := by
    intro x hx
    rw [Walk.support_copy] at hx
    have ⟨hxz, hxw⟩ := ne_endpoints_of_mem_path_int hQraw_path hx
    have hx_mem : x ∈ Q_raw.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    rw [Walk.support_append, List.mem_append] at hx_mem
    rcases hx_mem with h1 | h2
    · have hcons := walk_support_eq_cons_tail π₃
      rw [hcons, List.mem_cons] at h1
      rcases h1 with rfl | h1'
      · exact (hxz rfl).elim
      · exact hπ3_tail_notK x h1'
    · have h2' : x ∈ σ₃.support := by
        have := List.mem_of_mem_tail h2
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hcons := walk_support_eq_cons_tail σ₃
      rw [hcons, List.mem_cons] at h2'
      rcases h2' with rfl | h2''
      · exact (hxw rfl).elim
      · exact hσ3_tail_notK x h2''
  have hQmid_len2 : 2 ≤ Q_mid.length := by
    rw [Walk.length_copy, Walk.length_append, Walk.length_reverse]
    have h1 : 1 ≤ π₃.length := by
      rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hπ3_ne
    have h2 : 1 ≤ σ₃.length := by
      rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hσ3_ne
    omega
  have hQmid_edges : ∀ e ∈ Q_mid.edges, e ∉ cycleEdgeSet K := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q_mid he hQmid_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hQmid_int _ hxint hboth.1
      · exact hQmid_int _ hxint hboth.2
  have hπ3_edges : ∀ e ∈ π₃.edges, e ∉ cycleEdgeSet K := fun e he ↦
    hQmid_edges e (by rw [Walk.edges_copy, Walk.edges_append]; exact List.mem_append_left _ he)
  have hπ3_int : ∀ x ∈ π₃.support.tail.dropLast, x ∉ K := fun x hx ↦
    hπ3_tail_notK x (List.dropLast_subset _ hx)
  have hQmid_col : χ (Q_mid.darts.head hQmid_ne) = χ d₀ := by
    have hhd : Q_mid.darts.head hQmid_ne = π₃.darts.head hπ3_ne := by
      simp only [Q_mid, Q_raw, Walk.darts_copy, Walk.darts_append,
        List.head_append_of_ne_nil hπ3_ne]
    rw [hhd, hχ.eq_last_dart_of_walk π₃ hπ3_ne hπ3_edges hπ3_int]
    have hlast_fst : (π₃.darts.getLast hπ3_ne).symm.fst = ((R.facePerm ^ i₃) d₀).fst := by
      have hlast_snd : ∀ {a b : V} (q : G.Walk a b) (hq : q.darts ≠ []),
          (q.darts.getLast hq).snd = b := by
        intro a b q
        induction q with
        | nil => intro hq; exact (hq rfl).elim
        | @cons x y t hxy r ih =>
          intro hq
          cases r with
          | nil => simp
          | cons hyt r' =>
            simp only [Walk.darts_cons]
            exact ih (by simp)
      exact (hlast_snd π₃ hπ3_ne).trans (R.getElem_faceWalk d₀ hi₃)
    have hnotK' : (π₃.darts.getLast hπ3_ne).symm.fst ∉ K := by
      rw [hlast_fst, ← R.getElem_faceWalk d₀ hi₃]; exact hu3_notK
    rw [hχ.eq_of_fst_eq_of_not_mem hlast_fst hnotK', hF_fwd_col]
  have hdisj_PQ : ∀ x ∈ P_arc.support.tail.dropLast, x ∉ Q_mid.support := by
    intro x hx hxQ
    rw [Walk.support_copy] at hx hxQ
    obtain ⟨hxF, _, _, hxu3⟩ := hPraw_int x hx
    rw [Walk.support_append, List.mem_append] at hxQ
    rcases hxQ with hx1 | hx2
    · rcases hsup_split π₃ hx1 with hdl | rfl
      · exact (hπ3_C x hdl).1 hxF
      · exact hxu3 rfl
    · have hx2' : x ∈ σ₃.support := by
        have := List.mem_of_mem_tail hx2
        rwa [Walk.support_reverse, List.mem_reverse] at this
      rcases hsup_split σ₃ hx2' with hdl | rfl
      · exact (hσ3_C x hdl).1 hxF
      · exact hxu3 rfl
  exact hP.not_same_side_crossing_paths hK_cl hK_nd hK_len hχ
    (show k₁ < k₂ by omega) (show k₂ < k₃ by omega) (show k₃ < k₄ by omega) hk4_lt
    P_arc hParc_path hParc_ne hParc_edges hParc_int
    Q_mid hQmid_path hQmid_ne hQmid_edges hQmid_int hdisj_PQ
    (hParc_col.trans hQmid_col.symm)

/-- Rotating a face by `R.facePerm ^ k` preserves its vertex membership. -/
private lemma mem_faceWalk_facePerm_pow [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (d₀ : G.Dart) (k : ℕ) (v : V) :
    v ∈ R.faceWalk ((R.facePerm ^ k) d₀) ↔ v ∈ R.faceWalk d₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, R.faceWalk_facePerm (R.hasFiniteFace_of_finite _)]
    have hrot : ∀ L : List V, v ∈ rotateSeqWalk L ↔ v ∈ L := fun L ↦ by
      cases L with
      | nil => rfl
      | cons a rest => simp [rotateSeqWalk_cons, or_comm]
    rw [hrot, ih]

/-- In a finite 3-connected graph, every vertex has degree at least 3: given any two vertices
`a, b`, `u` has a neighbor distinct from `a` and `b`. -/
private lemma IsVertexConnected.exists_adj_ne_two [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (u a b : V) : ∃ w : V, w ≠ a ∧ w ≠ b ∧ G.Adj u w := by
  classical
  have hcard4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
  have hex : ∃ x : V, x ≠ u ∧ x ≠ a ∧ x ≠ b := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set V) ⊆ ({u, a, b} : Set V) := fun x _ ↦ by
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = a
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall x h1 h2))
    have hle : Nat.card V ≤ ({u, a, b} : Set V).ncard := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3le : ({u, a, b} : Set V).ncard ≤ 3 := by
      calc ({u, a, b} : Set V).ncard ≤ ({a, b} : Set V).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({b} : Set V).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
        _ = 3 := by simp
    omega
  obtain ⟨x, hxu, hxa, hxb⟩ := hex
  have hS_lt : ({a, b} : Set V).encard < 3 := by
    have hle : ({a, b} : Set V).encard ≤ 2 := by
      calc ({a, b} : Set V).encard ≤ ({b} : Set V).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; decide
    exact lt_of_le_of_lt hle (by decide)
  by_cases huab : u ∈ ({a, b} : Set V)
  · have hS' : (({a, b} : Set V) \ {u}).encard < 3 :=
      lt_of_le_of_lt (Set.encard_le_encard Set.sdiff_subset) hS_lt
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h3.isVertexReachable u x)
      hS' (fun h ↦ h.2 rfl)
      (fun h ↦ by rcases h.1 with rfl | rfl <;> [exact hxa rfl; exact hxb rfl])
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ =>
      have hw : w ∉ ({a, b} : Set V) \ {u} := hp w (by simp [Walk.start_mem_support])
      exact ⟨w, fun hwa ↦ hw ⟨Or.inl hwa, huw.ne'⟩,
        fun hwb ↦ hw ⟨Or.inr hwb, huw.ne'⟩, huw⟩
  · obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h3.isVertexReachable u x)
      hS_lt huab (by rintro (rfl | rfl) <;> [exact hxa rfl; exact hxb rfl])
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ =>
      have hw : w ∉ ({a, b} : Set V) := hp w (by simp [Walk.start_mem_support])
      exact ⟨w, fun h ↦ hw (Or.inl h), fun h ↦ hw (Or.inr h), huw⟩

/-- **Connected Complement of a Face**: in a finite 3-connected planar map `(G, R)`, removing the
vertices of any facial cycle `F = R.faceWalk d₀` leaves a nonempty connected subgraph. -/
theorem RotationScheme.IsPlanarMap.connected_induce_compl_faceWalk [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (h3 : G.IsVertexConnected 3) (d₀ : G.Dart) :
    (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).Connected := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  let F := R.faceWalk d₀
  have hFlen : F.length = (R.faceWalk d₀).length := rfl
  let S : Set V := {v | v ∈ F}
  have hne : Nonempty (Sᶜ : Set V) := by
    obtain ⟨w, hw1, hw2, hadj⟩ := h3.exists_adj_ne_two
      (F[0]'(by omega)) (F[1]'(by omega)) (F[F.length - 1]'(by omega))
    refine ⟨⟨w, fun hwF ↦ ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwF
    have hmem := hP.faceWalk_no_chord_of_threeConnected h3 d₀ (List.getElem_mem (by omega))
      (List.getElem_mem hj) hadj
    rcases (mem_cycleEdgeSet_getElem_iff hnd hlen (by omega) hj).mp hmem with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      exact hw1 (by subst h1; rfl)
    · by_cases hlast : j + 1 < F.length
      · rw [Nat.mod_eq_of_lt hlast] at h2; omega
      · have : j = F.length - 1 := by omega
        exact hw2 (by subst this; rfl)
  refine { preconnected := ?_, nonempty := hne }
  by_contra hnot_pre
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x₁, x₂, hnot_reach⟩ := hnot_pre
  let C₁ := (G.induce Sᶜ).connectedComponentMk x₁
  let C₂ := (G.induce Sᶜ).connectedComponentMk x₂
  have hC12 : C₁ ≠ C₂ := fun h ↦ hnot_reach (ConnectedComponent.exact h)
  have hthree_nbrs : ∀ (d' : G.Dart) (hS_eq : {v | v ∈ R.faceWalk d'} = S)
      (C C' : (G.induce Sᶜ).ConnectedComponent), C ≠ C' →
      3 ≤ ({i : Fin (R.faceWalk d').length | ∃ w : (Sᶜ : Set V),
        (G.induce Sᶜ).connectedComponentMk w = C ∧
          G.Adj ((R.faceWalk d')[i.1]'i.2) w.1}).ncard := by
    intro d' hS_eq C C' hCC'
    obtain ⟨hnd', _⟩ := hP.faceWalk_nodup_of_twoConnected h2 d'
    let N_C : Set V := {u | u ∈ S ∧ ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj u w.1}
    have h3N : 3 ≤ N_C.encard := by
      by_contra hlt
      push Not at hlt
      obtain ⟨y₁, rfl⟩ := C.exists_rep
      obtain ⟨y₂, rfl⟩ := C'.exists_rep
      have hy1 : y₁.1 ∉ N_C := fun h ↦ y₁.2 h.1
      have hy2 : y₂.1 ∉ N_C := fun h ↦ y₂.2 h.1
      obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
        (h3.isVertexReachable y₁.1 y₂.1) hlt hy1 hy2
      have hbad : ∀ {a b : V} (q : G.Walk a b),
          (∀ x ∈ q.support, x ∉ N_C) →
          (ha : a ∉ S) → (G.induce Sᶜ).connectedComponentMk ⟨a, ha⟩ =
            (G.induce Sᶜ).connectedComponentMk y₁ →
          (hb : b ∉ S) → (G.induce Sᶜ).connectedComponentMk ⟨b, hb⟩ ≠
            (G.induce Sᶜ).connectedComponentMk y₁ → False := by
        intro a b q
        induction q with
        | nil => intro _ ha h1 hb h2; exact h2 (by convert h1)
        | @cons u v w huv r ih =>
          intro hq hu huC hw hwC
          by_cases hvS : v ∈ S
          · exact hq v (by simp [Walk.start_mem_support]) ⟨hvS, ⟨u, hu⟩, huC, huv.symm⟩
          · have hvC : (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩ =
                (G.induce Sᶜ).connectedComponentMk y₁ :=
              (ConnectedComponent.sound (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hvS⟩
                from huv)).symm).trans huC
            exact ih (fun x hx ↦ hq x (by simp [hx])) hvS hvC hw hwC
      exact hbad p hp y₁.2 rfl y₂.2 hCC'.symm
    let I_C : Set (Fin (R.faceWalk d').length) := {i | ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj ((R.faceWalk d')[i.1]'i.2) w.1}
    have himg : (fun i : Fin (R.faceWalk d').length ↦ (R.faceWalk d')[i.1]'i.2) '' I_C = N_C := by
      ext u; simp only [Set.mem_image, I_C, N_C, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hS_eq ▸ List.getElem_mem i.2, hi⟩
      · rintro ⟨huS, hw⟩
        have huF' : u ∈ R.faceWalk d' := by rwa [← hS_eq] at huS
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp huF'
        exact ⟨⟨k, hk⟩, hw, rfl⟩
    have hinj : Function.Injective (fun i : Fin (R.faceWalk d').length ↦
        (R.faceWalk d')[i.1]'i.2) := fun i j hij ↦ Fin.ext (hnd'.getElem_inj_iff.mp hij)
    have hcard_eq : I_C.ncard = N_C.ncard := by
      rw [← himg, Set.ncard_image_of_injective I_C hinj]
    have h3N' : 3 ≤ N_C.ncard := by
      have := (Set.toFinite N_C).cast_ncard_eq
      rw [← this] at h3N
      exact_mod_cast h3N
    exact hcard_eq.symm ▸ h3N'
  let A₀ : Set (Fin F.length) := {i | ∃ w : (Sᶜ : Set V),
    (G.induce Sᶜ).connectedComponentMk w = C₁ ∧ G.Adj (F[i.1]'i.2) w.1}
  let B₀ : Set (Fin F.length) := {i | ∃ w : (Sᶜ : Set V),
    (G.induce Sᶜ).connectedComponentMk w = C₂ ∧ G.Adj (F[i.1]'i.2) w.1}
  have hB₀_card : 3 ≤ B₀.ncard := hthree_nbrs d₀ rfl C₂ C₁ hC12.symm
  have hex_b₀ : ∃ b₀ ∈ B₀, b₀ ∉ A₀ := by
    by_contra hall; push Not at hall
    obtain ⟨j₁, hj₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B₀.ncard ≠ 0)
    have hcard1 : 2 ≤ (B₀ \ {j₁}).ncard := by
      have := Set.ncard_sdiff_singleton_add_one hj₁ (Set.toFinite B₀); omega
    obtain ⟨j₂, hj₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (B₀ \ {j₁}).ncard ≠ 0)
    have hcard2 : 1 ≤ ((B₀ \ {j₁}) \ {j₂}).ncard := by
      have := Set.ncard_sdiff_singleton_add_one hj₂ (Set.toFinite _); omega
    obtain ⟨j₃, hj₃⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((B₀ \ {j₁}) \ {j₂}).ncard ≠ 0)
    have hj1B : j₁ ∈ B₀ := hj₁
    have hj2B : j₂ ∈ B₀ := hj₂.1
    have hj3B : j₃ ∈ B₀ := hj₃.1.1
    have hne12 : j₁.1 ≠ j₂.1 := fun h ↦ hj₂.2 (Fin.ext h.symm)
    have hne13 : j₁.1 ≠ j₃.1 := fun h ↦ hj₃.1.2 (Fin.ext h.symm)
    have hne23 : j₂.1 ≠ j₃.1 := fun h ↦ hj₃.2 (Fin.ext h.symm)
    have hsym_adj : ∀ {i : Fin F.length} {C},
        (∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj (F[i.1]'i.2) w.1) →
        ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 (F[i.1]'i.2) := by
      rintro i C ⟨w, hw, ha⟩; exact ⟨w, hw, ha.symm⟩
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · exact not_three_common_neighbors_of_components hP h3 d₀ hC12 j₁.2 j₂.2 j₃.2
        hlt hne13 hne23 (hsym_adj (hall j₁ hj1B)) (hsym_adj (hall j₂ hj2B))
        (hsym_adj (hall j₃ hj3B)) (hsym_adj hj1B) (hsym_adj hj2B) (hsym_adj hj3B)
    · exact not_three_common_neighbors_of_components hP h3 d₀ hC12 j₂.2 j₁.2 j₃.2
        hgt hne23 hne13 (hsym_adj (hall j₂ hj2B)) (hsym_adj (hall j₁ hj1B))
        (hsym_adj (hall j₃ hj3B)) (hsym_adj hj2B) (hsym_adj hj1B) (hsym_adj hj3B)
  obtain ⟨b₀, hb₀B, hb₀_notA⟩ := hex_b₀
  let d' : G.Dart := (R.facePerm ^ b₀.1) d₀
  let F' := R.faceWalk d'
  have hF'len : F'.length = (R.faceWalk d').length := rfl
  have hS_iff : ∀ v : V, v ∈ F' ↔ v ∈ S := fun v ↦ mem_faceWalk_facePerm_pow R d₀ b₀.1 v
  have hS_eq : {v : V | v ∈ F'} = S := Set.ext hS_iff
  obtain ⟨hnd', hlen'⟩ := hP.faceWalk_nodup_of_twoConnected h2 d'
  have hF'0 : F'[0]'(by omega) = F[b₀.1]'b₀.2 := by
    rw [R.getElem_faceWalk d' (by omega), pow_zero, Equiv.Perm.one_apply,
      R.getElem_faceWalk d₀ b₀.2]
  let A_fin : Finset ℕ := (Finset.range F'.length).filter (fun k ↦
    ∃ hk : k < F'.length, ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C₁ ∧ G.Adj (F'[k]'hk) w.1)
  have hA_card : 3 ≤ A_fin.card := by
    have h3A := hthree_nbrs d' hS_eq C₁ C₂ hC12
    let I_A : Set (Fin F'.length) := {i | ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C₁ ∧ G.Adj (F'[i.1]'i.2) w.1}
    change 3 ≤ I_A.ncard at h3A
    have himg : (fun i : Fin F'.length ↦ i.1) '' I_A = (A_fin : Set ℕ) := by
      ext k; simp only [Set.mem_image, I_A, A_fin, Finset.coe_filter, Set.mem_ofPred_eq,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨k, hk⟩, hw, rfl⟩; exact ⟨hk, hk, hw⟩
      · rintro ⟨hk, _, hw⟩; exact ⟨⟨k, hk⟩, hw, rfl⟩
    have hnc : I_A.ncard = A_fin.card := by
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective I_A Fin.val_injective]
    omega
  have hA_ne : A_fin.Nonempty := Finset.card_pos.mp (by omega)
  let a_R : ℕ := A_fin.min' hA_ne
  let a_L : ℕ := A_fin.max' hA_ne
  have haR_mem : a_R ∈ A_fin := Finset.min'_mem A_fin hA_ne
  have haL_mem : a_L ∈ A_fin := Finset.max'_mem A_fin hA_ne
  have haR_lt : a_R < F'.length := (Finset.mem_range.mp (Finset.mem_filter.mp haR_mem).1)
  have haL_lt : a_L < F'.length := (Finset.mem_range.mp (Finset.mem_filter.mp haL_mem).1)
  have h0_notA : 0 ∉ A_fin := by
    intro h0
    obtain ⟨_, hw⟩ := (Finset.mem_filter.mp h0).2
    rw [hF'0] at hw
    exact hb₀_notA hw
  have h0_lt_aR : 0 < a_R := by
    by_contra h0; exact h0_notA (show a_R = 0 by omega ▸ haR_mem)
  have haR_lt_aL : a_R < a_L := by
    by_contra hge
    have heq : a_R = a_L := le_antisymm (Finset.min'_le A_fin a_L haL_mem) (by omega)
    have hsub : A_fin ⊆ {a_R} := fun x hx ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' A_fin x hx) (Finset.min'_le A_fin x hx)
    have := Finset.card_le_card hsub; simp at this; omega
  have haR_adj : ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C₁ ∧ G.Adj (F'[a_R]'haR_lt) w.1 :=
    (Finset.mem_filter.mp haR_mem).2.2
  have haL_adj : ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = C₁ ∧ G.Adj (F'[a_L]'haL_lt) w.1 :=
    (Finset.mem_filter.mp haL_mem).2.2
  let S₂ : Set V := {F'[a_R]'haR_lt, F'[a_L]'haL_lt}
  have hS₂_lt : S₂.encard < 3 := by
    have hle : S₂.encard ≤ 2 := by
      calc S₂.encard ≤ ({F'[a_L]'haL_lt} : Set V).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; decide
    exact lt_of_le_of_lt hle (by decide)
  have hx1_notS2 : x₁.1 ∉ S₂ := by
    rintro (h | h)
    · exact x₁.2 ((hS_iff x₁.1).mp (h ▸ List.getElem_mem haR_lt))
    · exact x₁.2 ((hS_iff x₁.1).mp (h ▸ List.getElem_mem haL_lt))
  have hx2_notS2 : x₂.1 ∉ S₂ := by
    rintro (h | h)
    · exact x₂.2 ((hS_iff x₂.1).mp (h ▸ List.getElem_mem haR_lt))
    · exact x₂.2 ((hS_iff x₂.1).mp (h ▸ List.getElem_mem haL_lt))
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
    (h3.isVertexReachable x₂.1 x₁.1) hS₂_lt hx2_notS2 hx1_notS2
  let U : Set V := {v |
    (∃ k, ∃ hk : k < F'.length, (k < a_R ∨ a_L < k) ∧ v = F'[k]'hk) ∨
    (∃ hv : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ ≠ C₁ ∧
      ∃ k, ∃ hk : k < F'.length, (k < a_R ∨ a_L < k) ∧
        ∃ w : (Sᶜ : Set V),
          (G.induce Sᶜ).connectedComponentMk w = (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ ∧
          G.Adj (F'[k]'hk) w.1)}
  have hx2_U : x₂.1 ∈ U := Or.inr ⟨x₂.2, hC12.symm, 0, by omega, Or.inl h0_lt_aR,
    by rw [hF'0]; exact hb₀B⟩
  have hx1_notU : x₁.1 ∉ U := by
    rintro (⟨k, hk, _, h⟩ | ⟨_, hneC, _⟩)
    · exact x₁.2 ((hS_iff x₁.1).mp (h ▸ List.getElem_mem hk))
    · exact hneC rfl
  have hstep_U : ∀ {u v : V}, u ∈ U → G.Adj u v → v ∉ S₂ → v ∈ U := by
    intro u v huU huv hvS2
    rcases huU with ⟨k, hk, hkJ, rfl⟩ | ⟨huS, hu_neC1, k, hk, hkJ, w, hwC, hkw⟩
    · by_cases hvS : v ∈ S
      · have hvF' : v ∈ F' := (hS_iff v).mpr hvS
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvF'
        have hm_neR : m ≠ a_R := fun h ↦ hvS2 (Or.inl (by subst h; rfl))
        have hm_neL : m ≠ a_L := fun h ↦ hvS2 (Or.inr (by subst h; rfl))
        have hch := hP.faceWalk_no_chord_of_threeConnected h3 d' (List.getElem_mem hk)
          (List.getElem_mem hm) huv
        rcases (mem_cycleEdgeSet_getElem_iff hnd' hlen' hk hm).mp hch with h1 | h2
        · refine Or.inl ⟨m, hm, ?_, rfl⟩
          by_cases hkl : k + 1 < F'.length
          · rw [Nat.mod_eq_of_lt hkl] at h1; omega
          · rw [show k + 1 = F'.length by omega, Nat.mod_self] at h1; omega
        · refine Or.inl ⟨m, hm, ?_, rfl⟩
          by_cases hml : m + 1 < F'.length
          · rw [Nat.mod_eq_of_lt hml] at h2; omega
          · rw [show m + 1 = F'.length by omega, Nat.mod_self] at h2; omega
      · have hv_neC1 : (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩ ≠ C₁ := by
          intro hC1
          have hkA : k ∈ A_fin := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk, hk, ⟨v, hvS⟩, hC1, huv⟩
          have h1 := Finset.min'_le A_fin k hkA
          have h2 := Finset.le_max' A_fin k hkA
          omega
        exact Or.inr ⟨hvS, hv_neC1, k, hk, hkJ, ⟨v, hvS⟩, rfl, huv⟩
    · by_cases hvS : v ∈ S
      · have hvF' : v ∈ F' := (hS_iff v).mpr hvS
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvF'
        have hm_neR : m ≠ a_R := fun h ↦ hvS2 (Or.inl (by subst h; rfl))
        have hm_neL : m ≠ a_L := fun h ↦ hvS2 (Or.inr (by subst h; rfl))
        by_cases hmJ : m < a_R ∨ a_L < m
        · exact Or.inl ⟨m, hm, hmJ, rfl⟩
        · exfalso
          have hm_mid : a_R < m ∧ m < a_L := by omega
          let eS : (G.induce Sᶜ) ≃g (G.induce {v | v ∈ F'}ᶜ) :=
            { toFun := fun y ↦ ⟨y.1, fun h ↦ y.2 ((hS_iff y.1).mp h)⟩
              invFun := fun y ↦ ⟨y.1, fun h ↦ y.2 ((hS_iff y.1).mpr h)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          let C₁' : (G.induce {v | v ∈ F'}ᶜ).ConnectedComponent :=
            (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk (eS x₁)
          let C₂' : (G.induce {v | v ∈ F'}ᶜ).ConnectedComponent :=
            (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk (eS ⟨u, huS⟩)
          have hlift : ∀ {y z : (Sᶜ : Set V)},
              (G.induce Sᶜ).connectedComponentMk y = (G.induce Sᶜ).connectedComponentMk z ↔
              (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk (eS y) =
              (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk (eS z) := by
            intro y z
            simp only [ConnectedComponent.eq]
            exact ⟨fun ⟨q⟩ ↦ ⟨q.map eS.toHom⟩, fun ⟨q⟩ ↦ ⟨q.map eS.symm.toHom⟩⟩
          have hC'_ne : C₁' ≠ C₂' := fun h ↦ hu_neC1 ((hlift.mpr h).symm)
          have hadj_trans : ∀ {idx : ℕ} (hidx : idx < F'.length) {rep : (Sᶜ : Set V)},
              (∃ q : (Sᶜ : Set V),
                (G.induce Sᶜ).connectedComponentMk q = (G.induce Sᶜ).connectedComponentMk rep ∧
                G.Adj (F'[idx]'hidx) q.1) →
              ∃ q : ({v | v ∈ F'}ᶜ : Set V),
                (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk q =
                  (G.induce {v | v ∈ F'}ᶜ).connectedComponentMk (eS rep) ∧
                G.Adj (F'[idx]'hidx) q.1 := by
            rintro idx hidx rep ⟨q, hq, ha⟩
            exact ⟨eS q, hlift.mp hq, ha⟩
          have hC1_R := hadj_trans haR_lt (rep := x₁) haR_adj
          have hC1_L := hadj_trans haL_lt (rep := x₁) haL_adj
          have hC2_k := hadj_trans hk (rep := ⟨u, huS⟩) ⟨w, hwC, hkw⟩
          have hC2_m := hadj_trans hm (rep := ⟨u, huS⟩) ⟨⟨u, huS⟩, rfl, huv.symm⟩
          rcases hkJ with hk_lt | hk_gt
          · exact not_alternating_four_of_components hP h3 d' hC'_ne.symm
              hk_lt hm_mid.1 hm_mid.2 haL_lt hC2_k hC1_R hC2_m hC1_L
          · exact not_alternating_four_of_components hP h3 d' hC'_ne
              hm_mid.1 hm_mid.2 hk_gt hk hC1_R hC2_m hC1_L hC2_k
      · have hvC : (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩ =
            (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩ :=
          ConnectedComponent.sound (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩
            from huv)).symm
        exact Or.inr ⟨hvS, hvC ▸ hu_neC1, k, hk, hkJ, w, hwC.trans hvC.symm, hkw⟩
  have hwalk_U : ∀ {a b : V} (q : G.Walk a b),
      (∀ x ∈ q.support, x ∉ S₂) → a ∈ U → b ∈ U := by
    intro a b q
    induction q with
    | nil => intro _ ha; exact ha
    | @cons x y z hxy r ih =>
      intro hq hx
      exact ih (fun t ht ↦ hq t (by simp [ht]))
        (hstep_U hx hxy (hq y (by simp [Walk.start_mem_support])))
  exact hx1_notU (hwalk_U p hp hx2_U)

end ConnectedComplement

/-! ### 2. Face Preservation and Finite Whitney Uniqueness -/

section WhitneyUniqueness

/-- Under a Jordan side coloring `χ`, all darts based at vertices along a walk avoiding `L` receive
the same color. -/
private lemma IsCycleSide.eq_of_walk_avoid {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∉ L) {d₁ d₂ : G.Dart} (h1 : d₁.fst = u) (h2 : d₂.fst = v) :
    χ d₁ = χ d₂ := by
  induction p generalizing d₁ with
  | nil =>
    exact hχ.eq_of_fst_eq_of_not_mem (h1.trans h2.symm) (hp _ (by simp [h1]))
  | @cons a b c hab q ih =>
    have ha : a ∉ L := hp a (by simp)
    let e : G.Dart := ⟨(a, b), hab⟩
    have hnot : e.edge ∉ cycleEdgeSet L := fun hmem ↦ ha (mem_of_mem_cycleEdgeSet hmem).1
    have hstep1 : χ d₁ = χ e := hχ.eq_of_fst_eq_of_not_mem h1 (h1 ▸ ha)
    have hstep2 : χ e = χ e.symm := (hχ.2.1 e hnot).symm
    have hstep3 : χ e.symm = χ d₂ := ih (fun x hx ↦ hp x (by simp [hx])) rfl h2
    exact hstep1.trans (hstep2.trans hstep3)

/-- **Face Preservation or Reversal**: for any facial cycle `F = R₁.faceWalk d₀` in a finite
3-connected planar map `(G, R₁)` and any second genus-0 planar map `R₂` on `G`, either `R₂.rot`
agrees with `R₁.rot` on all corner backward darts of `F`, or `R₂.rev.rot` does. -/
private lemma faceWalk_rot_eq_or_rev_eq [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {R₁ R₂ : G.RotationScheme}
    (hP₁ : R₁.IsPlanarMap) (hP₂ : R₂.IsPlanarMap) (d₀ : G.Dart) :
    (∀ (i : ℕ), i < (R₁.faceWalk d₀).length →
      let j := (i + (R₁.faceWalk d₀).length - 1) % (R₁.faceWalk d₀).length
      R₂.rot ((R₁.facePerm ^ j) d₀).symm = R₁.rot ((R₁.facePerm ^ j) d₀).symm) ∨
    (∀ (i : ℕ), i < (R₁.faceWalk d₀).length →
      let j := (i + (R₁.faceWalk d₀).length - 1) % (R₁.faceWalk d₀).length
      R₂.rev.rot ((R₁.facePerm ^ j) d₀).symm = R₁.rot ((R₁.facePerm ^ j) d₀).symm) := by
  have h2 : G.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP₁.faceWalk_nodup_of_twoConnected h2 d₀
  have hcl : G.IsClosedSeqWalk (R₁.faceWalk d₀) :=
    R₁.isClosedSeqWalk_faceWalk (R₁.hasFiniteFace_of_finite d₀)
  let F := R₁.faceWalk d₀
  have hFlen : F.length = (R₁.faceWalk d₀).length := rfl
  obtain ⟨χ₂, hχ₂⟩ := hP₂.exists_cycle_side hcl hnd hlen
  have hconn := hP₁.connected_induce_compl_faceWalk h3 d₀
  have hoff_snd : ∀ d : G.Dart, d.fst ∈ F → d.edge ∉ cycleEdgeSet F → d.snd ∉ F := by
    intro d hfst hoff hsnd
    exact hoff (hP₁.faceWalk_no_chord_of_threeConnected h3 d₀ hfst hsnd d.adj)
  have hall_eq : ∀ d₁ d₂ : G.Dart, d₁.fst ∈ F → d₁.edge ∉ cycleEdgeSet F →
      d₂.fst ∈ F → d₂.edge ∉ cycleEdgeSet F → χ₂ d₁ = χ₂ d₂ := by
    intro d₁ d₂ hf1 ho1 hf2 ho2
    have hs1 : d₁.snd ∉ F := hoff_snd d₁ hf1 ho1
    have hs2 : d₂.snd ∉ F := hoff_snd d₂ hf2 ho2
    obtain ⟨q⟩ := hconn.preconnected ⟨d₁.snd, hs1⟩ ⟨d₂.snd, hs2⟩
    let qG := liftInduceWalk q
    have hq_avoid : ∀ x ∈ qG.support, x ∉ F := fun x hx ↦ liftInduceWalk_mem q hx
    rw [← hχ₂.2.1 d₁ ho1, ← hχ₂.2.1 d₂ ho2]
    exact hχ₂.eq_of_walk_avoid qG hq_avoid rfl rfl
  have hex_out : ∃ d_out : G.Dart, d_out.fst ∈ F ∧ d_out.edge ∉ cycleEdgeSet F := by
    obtain ⟨w, hw1, hw2, hadj⟩ := h3.exists_adj_ne_two
      (F[0]'(by omega)) (F[1]'(by omega)) (F[F.length - 1]'(by omega))
    refine ⟨⟨(F[0]'(by omega), w), hadj⟩, List.getElem_mem (by omega), fun hmem ↦ ?_⟩
    have hwF : w ∈ F := (mem_of_mem_cycleEdgeSet hmem).2
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwF
    rcases (mem_cycleEdgeSet_getElem_iff hnd hlen (by omega) hj).mp hmem with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; exact hw1 (by subst h1; rfl)
    · by_cases hlast : j + 1 < F.length
      · rw [Nat.mod_eq_of_lt hlast] at h2; omega
      · exact hw2 (by congr 1; omega)
  obtain ⟨d_out, hdout_fst, hdout_off⟩ := hex_out
  cases hb : χ₂ d_out
  · left
    intro i hi
    obtain ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot_eq⟩ := faceWalk_corner_darts R₁ d₀ hi
    let j := (i + F.length - 1) % F.length
    let d_fwd := (R₁.facePerm ^ i) d₀
    let d_bwd := ((R₁.facePerm ^ j) d₀).symm
    change R₂.rot d_bwd = R₁.rot d_bwd
    rw [show R₁.rot d_bwd = d_fwd from hrot_eq]
    let e := R₂.rot d_bwd
    have he_col : χ₂ e = true := hχ₂.rot_eq_true_of_bwd hbwd_mem
    have he_fst : e.fst = F[i]'hi := (R₂.fst_rot d_bwd).trans hbwd_fst
    have he_mem : e.edge ∈ cycleEdgeSet F := by
      by_contra hoff
      have hcol :=
        (hall_eq e d_out (he_fst ▸ List.getElem_mem hi) hoff hdout_fst hdout_off).trans hb
      rw [he_col] at hcol; exact Bool.noConfusion hcol
    rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd (hbwd_fst.trans hfwd_fst.symm)
        (he_fst.trans hfwd_fst.symm) hfwd_mem hbwd_mem he_mem with h | h
    · exact h
    · exfalso
      have hbf : χ₂ d_bwd = false := hχ₂.eq_false_of_bwd hbwd_mem
      rw [h, hbf] at he_col; exact Bool.noConfusion he_col
  · right
    intro i hi
    obtain ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot_eq⟩ := faceWalk_corner_darts R₁ d₀ hi
    let j := (i + F.length - 1) % F.length
    let d_fwd := (R₁.facePerm ^ i) d₀
    let d_bwd := ((R₁.facePerm ^ j) d₀).symm
    change R₂.rev.rot d_bwd = R₁.rot d_bwd
    rw [show R₁.rot d_bwd = d_fwd from hrot_eq]
    let e := R₂.rot d_fwd
    have he_col : χ₂ e = false := hχ₂.rot_eq_false_of_fwd hfwd_mem
    have he_fst : e.fst = F[i]'hi := (R₂.fst_rot d_fwd).trans hfwd_fst
    have he_mem : e.edge ∈ cycleEdgeSet F := by
      by_contra hoff
      have hcol :=
        (hall_eq e d_out (he_fst ▸ List.getElem_mem hi) hoff hdout_fst hdout_off).trans hb
      rw [he_col] at hcol; exact Bool.noConfusion hcol
    have he_eq : R₂.rot d_fwd = d_bwd := by
      rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd (hbwd_fst.trans hfwd_fst.symm)
          (he_fst.trans hfwd_fst.symm) hfwd_mem hbwd_mem he_mem with h | h
      · exfalso
        have hft : χ₂ d_fwd = true := hχ₂.2.2.2 d_fwd hfwd_mem
        rw [h, hft] at he_col; exact Bool.noConfusion he_col
      · exact h
    rw [RotationScheme.rev_rot, ← he_eq]
    exact R₂.rot.symm_apply_apply d_fwd

/-- In a finite 3-connected graph, no rotation scheme has a 1-cycle or 2-cycle
(`R.rot (R.rot d) ≠ d`). -/
private lemma RotationScheme.rot_rot_ne_self_of_threeConnected [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    R.rot (R.rot d) ≠ d := by
  intro h2cyc
  obtain ⟨w, hw1, hw2, hadj⟩ := h3.exists_adj_ne_two d.fst d.snd (R.rot d).snd
  let d' : G.Dart := ⟨(d.fst, w), hadj⟩
  obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (show d.fst = d'.fst from rfl)
  have hpow : ∀ z : ℤ, (R.rot ^ z) d = d ∨ (R.rot ^ z) d = R.rot d := by
    have hinv_d : R.rot⁻¹ d = R.rot d := by
      apply R.rot.injective
      change R.rot (R.rot.symm d) = R.rot (R.rot d)
      rw [R.rot.apply_symm_apply, h2cyc]
    have hinv_rd : R.rot⁻¹ (R.rot d) = d := R.rot.symm_apply_apply d
    intro z
    induction z using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg R.rot h)
      · exact Or.inl (by rw [h, h2cyc])
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h, hinv_d])
      · exact Or.inl (by rw [h, hinv_rd])
  rcases hpow k with h | h
  · rw [h] at hk; exact hw1 (congrArg (fun x : G.Dart ↦ x.snd) hk.symm)
  · rw [h] at hk; exact hw2 (congrArg (fun x : G.Dart ↦ x.snd) hk.symm)

/-- **Finite Whitney Uniqueness Theorem**: any two genus-0 planar rotation schemes on a finite
3-connected graph are either identical or global reversals of each other. -/
theorem RotationScheme.IsPlanarMap.eq_or_eq_rev_of_threeConnected [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {R₁ R₂ : G.RotationScheme}
    (hP₁ : R₁.IsPlanarMap) (hP₂ : R₂.IsPlanarMap) :
    R₂ = R₁ ∨ R₂ = R₁.rev := by
  have hface_pair : ∀ d : G.Dart,
      (R₂.rot d = R₁.rot d ∧ R₂.rot (R₁.facePerm d.symm).symm = R₁.rot (R₁.facePerm d.symm).symm) ∨
      (R₂.rev.rot d = R₁.rot d ∧
        R₂.rev.rot (R₁.facePerm d.symm).symm = R₁.rot (R₁.facePerm d.symm).symm) := by
    intro d
    have h2 : G.IsVertexConnected 2 := h3.two_of_three
    obtain ⟨_, hlen⟩ := hP₁.faceWalk_nodup_of_twoConnected h2 d.symm
    rcases faceWalk_rot_eq_or_rev_eq h3 hP₁ hP₂ d.symm with hpos | hneg
    · left
      have h1 := hpos 1 (by omega)
      have h2' := hpos 2 (by omega)
      have hj1 : (1 + (R₁.faceWalk d.symm).length - 1) % (R₁.faceWalk d.symm).length = 0 := by
        rw [show 1 + (R₁.faceWalk d.symm).length - 1 = (R₁.faceWalk d.symm).length by omega,
          Nat.mod_self]
      have hj2 : (2 + (R₁.faceWalk d.symm).length - 1) % (R₁.faceWalk d.symm).length = 1 := by
        rw [show 2 + (R₁.faceWalk d.symm).length - 1 = 1 + (R₁.faceWalk d.symm).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hj1, hj2, pow_zero, pow_one, Equiv.Perm.one_apply, Dart.symm_symm] at h1 h2'
      exact ⟨h1, h2'⟩
    · right
      have h1 := hneg 1 (by omega)
      have h2' := hneg 2 (by omega)
      have hj1 : (1 + (R₁.faceWalk d.symm).length - 1) % (R₁.faceWalk d.symm).length = 0 := by
        rw [show 1 + (R₁.faceWalk d.symm).length - 1 = (R₁.faceWalk d.symm).length by omega,
          Nat.mod_self]
      have hj2 : (2 + (R₁.faceWalk d.symm).length - 1) % (R₁.faceWalk d.symm).length = 1 := by
        rw [show 2 + (R₁.faceWalk d.symm).length - 1 = 1 + (R₁.faceWalk d.symm).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hj1, hj2, pow_zero, pow_one, Equiv.Perm.one_apply, Dart.symm_symm] at h1 h2'
      exact ⟨h1, h2'⟩
  have hmut : ∀ d : G.Dart, R₂.rot d = R₁.rot d → R₂.rev.rot d ≠ R₁.rot d := by
    intro d hpos hneg
    have h2cyc : R₂.rot (R₂.rot d) = d := by
      have : R₂.rot (R₂.rev.rot d) = d := R₂.rot.apply_symm_apply d
      rwa [hneg, ← hpos] at this
    exact R₂.rot_rot_ne_self_of_threeConnected h3 d h2cyc
  have hstep_rot : ∀ d : G.Dart, R₂.rot d = R₁.rot d → R₂.rot (R₁.rot d) = R₁.rot (R₁.rot d) := by
    intro d hd
    rcases hface_pair (R₁.rot d) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact hpos
    · exfalso
      have h1 : R₂.rot (R₁.rot (R₁.rot d)) = R₁.rot d := by
        rw [← hneg]; exact R₂.rot.apply_symm_apply (R₁.rot d)
      exact R₁.rot_rot_ne_self_of_threeConnected h3 d (R₂.rot.injective (h1.trans hd.symm))
  have hsame_vtx : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst →
      R₂.rot d₁ = R₁.rot d₁ → R₂.rot d₂ = R₁.rot d₂ := by
    intro d₁ d₂ hfst h1
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    obtain ⟨m, hm⟩ := (R₁.sameCycle_of_fst_eq hfst).exists_nat_pow_eq
    suffices ∀ n : ℕ, R₂.rot ((R₁.rot ^ n) d₁) = R₁.rot ((R₁.rot ^ n) d₁) from hm ▸ this m
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep_rot _ ih
  have hstep_edge : ∀ d : G.Dart, R₂.rot d = R₁.rot d → R₂.rot d.symm = R₁.rot d.symm := by
    intro d hd
    let d' : G.Dart := R₁.rot⁻¹ d
    have hd'_pos : R₂.rot d' = R₁.rot d' := hsame_vtx (R₁.fst_rot_symm d).symm hd
    rcases hface_pair d' with ⟨_, hnext⟩ | ⟨hneg, _⟩
    · have heq : (R₁.facePerm d'.symm).symm = d.symm := by
        rw [RotationScheme.facePerm_apply, Dart.symm_symm]
        exact congrArg Dart.symm (R₁.rot.apply_symm_apply d)
      rwa [heq] at hnext
    · exact (hmut d' hd'_pos hneg).elim
  have hcard4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
  have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨v₀⟩ := hneV
  obtain ⟨w₀, _, _, hadj₀⟩ := h3.exists_adj_ne_two v₀ v₀ v₀
  let d₀ : G.Dart := ⟨(v₀, w₀), hadj₀⟩
  have hprop_pos : ∀ {R₂' : G.RotationScheme}
      (hsame : ∀ {a b : G.Dart}, a.fst = b.fst → R₂'.rot a = R₁.rot a → R₂'.rot b = R₁.rot b)
      (hedge : ∀ a : G.Dart, R₂'.rot a = R₁.rot a → R₂'.rot a.symm = R₁.rot a.symm),
      R₂'.rot d₀ = R₁.rot d₀ → R₂' = R₁ := by
    intro R₂' hsame hedge h0
    apply RotationScheme.ext
    apply Equiv.ext
    intro d
    obtain ⟨p⟩ := (h3.connected (by decide)) d₀.fst d.fst
    have hwalk : ∀ {u v : V} (q : G.Walk u v) {a b : G.Dart},
        a.fst = u → b.fst = v → R₂'.rot a = R₁.rot a → R₂'.rot b = R₁.rot b := by
      intro u v q
      induction q with
      | nil => intro a b ha hb hpos; exact hsame (ha.trans hb.symm) hpos
      | @cons x y z hxy r ih =>
        intro a b ha hb hpos
        let e : G.Dart := ⟨(x, y), hxy⟩
        exact ih (a := e.symm) rfl hb (hedge e (hsame ha hpos))
    exact hwalk p rfl rfl h0
  rcases hface_pair d₀ with ⟨hpos₀, _⟩ | ⟨hneg₀, _⟩
  · exact Or.inl (hprop_pos hsame_vtx hstep_edge hpos₀)
  · right
    have hface_rev : ∀ d : G.Dart,
        (R₂.rev.rot d = R₁.rot d ∧
          R₂.rev.rot (R₁.facePerm d.symm).symm = R₁.rot (R₁.facePerm d.symm).symm) ∨
        (R₂.rot d = R₁.rot d ∧
          R₂.rot (R₁.facePerm d.symm).symm = R₁.rot (R₁.facePerm d.symm).symm) :=
      fun d ↦ (hface_pair d).symm
    have hmut_rev : ∀ d : G.Dart, R₂.rev.rot d = R₁.rot d → R₂.rot d ≠ R₁.rot d :=
      fun d h1 h2 ↦ hmut d h2 h1
    have hstep_rot_rev : ∀ d : G.Dart,
        R₂.rev.rot d = R₁.rot d → R₂.rev.rot (R₁.rot d) = R₁.rot (R₁.rot d) := by
      intro d hd
      rcases hface_rev (R₁.rot d) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact hpos
      · exfalso
        have h1 : R₂.rev.rot (R₁.rot (R₁.rot d)) = R₁.rot d := by
          rw [← hneg, RotationScheme.rev_rot]; exact R₂.rot.symm_apply_apply (R₁.rot d)
        exact R₁.rot_rot_ne_self_of_threeConnected h3 d (R₂.rev.rot.injective (h1.trans hd.symm))
    have hsame_rev : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst →
        R₂.rev.rot d₁ = R₁.rot d₁ → R₂.rev.rot d₂ = R₁.rot d₂ := by
      intro d₁ d₂ hfst h1
      have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      obtain ⟨m, hm⟩ := (R₁.sameCycle_of_fst_eq hfst).exists_nat_pow_eq
      suffices ∀ n : ℕ, R₂.rev.rot ((R₁.rot ^ n) d₁) = R₁.rot ((R₁.rot ^ n) d₁) from hm ▸ this m
      intro n
      induction n with
      | zero => exact h1
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep_rot_rev _ ih
    have hstep_edge_rev : ∀ d : G.Dart,
        R₂.rev.rot d = R₁.rot d → R₂.rev.rot d.symm = R₁.rot d.symm := by
      intro d hd
      let d' : G.Dart := R₁.rot⁻¹ d
      have hd'_pos : R₂.rev.rot d' = R₁.rot d' := hsame_rev (R₁.fst_rot_symm d).symm hd
      rcases hface_rev d' with ⟨_, hnext⟩ | ⟨hneg, _⟩
      · have heq : (R₁.facePerm d'.symm).symm = d.symm := by
          rw [RotationScheme.facePerm_apply, Dart.symm_symm]
          exact congrArg Dart.symm (R₁.rot.apply_symm_apply d)
        rwa [heq] at hnext
      · exact (hmut_rev d' hd'_pos hneg).elim
    have hrev_eq : R₂.rev = R₁ := hprop_pos hsame_rev hstep_edge_rev hneg₀
    rw [← hrev_eq, RotationScheme.rev_rev]

end WhitneyUniqueness

end SimpleGraph
