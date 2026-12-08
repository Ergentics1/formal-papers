module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Domination Polynomials of Corona Products and the Integer Domination Root Conjecture

Domination numbers, dominating-set characterizations, and domination polynomials for the
Frucht–Harary corona `SimpleGraph.corona` (`G.corona H` on `V ⊕ V × W`, re-exported from
`PaperLib.Combinatorics.FailedZeroForcing.Products`), together with elementary integer-root
constraints, unit-fiber corona root classifications realizing `-2`, empty-fiber hypothesis-sharpness
witnesses, and the canonical open-conjecture predicate `SimpleGraph.DominationIntegerRootConjecture`
for Question 3.6 of Alikhani, Brown, and Jahari (2016).

## Main declarations

- **Corona neighborhoods and boundary isomorphisms**:
  `SimpleGraph.Iso.coronaCongr_symm_apply_inl`, `SimpleGraph.Iso.coronaCongr_symm_apply_inr`,
  `SimpleGraph.closedNeighborSet_corona_inl`, `SimpleGraph.closedNeighborSet_corona_inr`,
  `SimpleGraph.coronaIsEmptyIso`, `SimpleGraph.botCoronaIsoSigma`.
- **Corona dominating sets and domination number**:
  `SimpleGraph.isDominatingSet_corona_iff`, `SimpleGraph.isDominatingSet_corona_iff_of_nonempty`,
  `SimpleGraph.isDominatingSet_corona_iff_bot`, `SimpleGraph.dominatingFinsets_corona_eq_bot`,
  `SimpleGraph.dominationNumber_corona`, `SimpleGraph.dominationNumber_corona_of_isEmpty`.
- **Corona domination polynomials and integer roots**:
  `SimpleGraph.dominationPolynomial_bot_unit_corona`, `SimpleGraph.dominationPolynomial_corona`,
  `SimpleGraph.dominationPolynomial_corona_congr_card`,
  `SimpleGraph.isRoot_dominationPolynomial_corona_iff`,
  `SimpleGraph.dominationPolynomial_corona_of_card_eq_one`,
  `SimpleGraph.dominationPolynomial_corona_of_unique`,
  `SimpleGraph.isRoot_dominationPolynomial_corona_of_card_eq_one_iff`,
  `SimpleGraph.isRoot_dominationPolynomial_corona_of_unique_iff`,
  `SimpleGraph.isRoot_neg_two_dominationPolynomial_corona_of_unique`,
  `SimpleGraph.eq_neg_two_of_isRoot_corona_of_unique`,
  `SimpleGraph.dominationPolynomial_corona_of_isEmpty`.
- **Elementary integer-root constraints and Question 3.6 conjecture**:
  `SimpleGraph.eval_zero_dominationPolynomial`, `SimpleGraph.isRoot_zero_dominationPolynomial_iff`,
  `SimpleGraph.eval_dominationPolynomial_pos_of_pos`,
  `SimpleGraph.not_isRoot_dominationPolynomial_of_pos`,
  `SimpleGraph.le_neg_one_of_ne_zero_of_isRoot_dominationPolynomial`,
  `SimpleGraph.DominationIntegerRootConjecture`, `SimpleGraph.dominationIntegerRootConjecture_def`,
  `SimpleGraph.dominationIntegerRootConjecture_iff`,
  `SimpleGraph.dominationIntegerRootConjecture_iff_forall_fintype`,
  `SimpleGraph.dominationIntegerRootConjecture_iff_forall_fintype_unrestricted`,
  `SimpleGraph.DominationIntegerRootConjecture.eq_neg_two_of_isRoot`.
- **Positive and sharpness witnesses**:
  `SimpleGraph.dominationPolynomial_corona_top_fin_two_top_fin_one`,
  `SimpleGraph.isRoot_neg_two_corona_top_fin_two_top_fin_one`,
  `SimpleGraph.dominationPolynomial_corona_bot_empty`,
  `SimpleGraph.dominationPolynomial_corona_bot_fin_two_bot_empty_ne`,
  `SimpleGraph.dominationNumber_corona_top_fin_two_bot_empty_ne`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Closed Neighborhoods and Boundary Isomorphisms of Corona Products -/

section CoronaStructure

variable {V V' W W' : Type*}

lemma Iso.coronaCongr_symm_apply_inl {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') (u : V') :
    (Iso.coronaCongr e₁ e₂).symm (Sum.inl u) = Sum.inl (e₁.symm u) := rfl

lemma Iso.coronaCongr_symm_apply_inr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V' × W') :
    (Iso.coronaCongr e₁ e₂).symm (Sum.inr p) = Sum.inr (e₁.symm p.1, e₂.symm p.2) := rfl

/-- Closed neighborhood of a base vertex `Sum.inl u` in `G.corona H`. -/
theorem closedNeighborSet_corona_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.corona H).closedNeighborSet (Sum.inl u) =
      Sum.inl '' G.closedNeighborSet u ∪ Sum.inr '' ({u} ×ˢ (Set.univ : Set W)) := by
  ext (v | ⟨v, w⟩) <;> simp [mem_closedNeighborSet, eq_comm]

/-- Closed neighborhood of a fiber vertex `Sum.inr p` in `G.corona H`. -/
theorem closedNeighborSet_corona_inr (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.corona H).closedNeighborSet (Sum.inr p) =
      insert (Sum.inl p.1) (Sum.inr '' ({p.1} ×ˢ H.closedNeighborSet p.2)) := by
  rcases p with ⟨u, a⟩
  ext (v | ⟨v, w⟩) <;> simp [mem_closedNeighborSet, eq_comm, and_or_left]

/-- When the fiber vertex type `W` is empty, `G.corona H` is canonically isomorphic to `G`. -/
def coronaIsEmptyIso [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.corona H ≃g G where
  toFun
    | .inl u => u
    | .inr p => isEmptyElim p.2
  invFun := Sum.inl
  left_inv
    | .inl _ => rfl
    | .inr p => isEmptyElim p.2
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | p
    · rcases y with v | q
      · rfl
      · exact isEmptyElim q.2
    · exact isEmptyElim p.2

@[simp]
lemma coronaIsEmptyIso_apply_inl [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    coronaIsEmptyIso G H (Sum.inl u) = u := rfl

@[simp]
lemma coronaIsEmptyIso_symm_apply [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (coronaIsEmptyIso G H).symm u = Sum.inl u := rfl

/-- The corona `(⊥ : SimpleGraph V).corona H` over an edgeless base graph decomposes as the
`V`-indexed disjoint union `sigmaGraph` of copies of `(⊥ : SimpleGraph Unit).corona H`. -/
def botCoronaIsoSigma (V : Type*) (H : SimpleGraph W) :
    (⊥ : SimpleGraph V).corona H ≃g
      sigmaGraph fun _ : V ↦ (⊥ : SimpleGraph Unit).corona H where
  toFun
    | .inl u => ⟨u, .inl ()⟩
    | .inr (u, w) => ⟨u, .inr ((), w)⟩
  invFun
    | ⟨u, .inl ()⟩ => .inl u
    | ⟨u, .inr ((), w)⟩ => .inr (u, w)
  left_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl
  right_inv
    | ⟨_, .inl ()⟩ => rfl
    | ⟨_, .inr ((), _)⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, a⟩ <;> rcases y with v | ⟨v, b⟩
    · simp [sigmaGraph_adj_mk]
    · simp only [Equiv.coe_fn_mk, sigmaGraph_adj_mk, corona_adj_inl_inr]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by subst h; rfl⟩⟩
    · simp only [Equiv.coe_fn_mk, sigmaGraph_adj_mk, corona_adj_inr_inl]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by subst h; rfl⟩⟩
    · simp only [Equiv.coe_fn_mk, sigmaGraph_adj_mk, corona_adj_inr_inr]
      refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
      · subst h
        exact ⟨rfl, (corona_adj_inr_inr.mp hadj).2⟩
      · subst h
        exact ⟨rfl, corona_adj_inr_inr.mpr ⟨rfl, hadj⟩⟩

@[simp]
lemma botCoronaIsoSigma_apply_inl (V : Type*) (H : SimpleGraph W) (u : V) :
    botCoronaIsoSigma V H (Sum.inl u) = ⟨u, Sum.inl ()⟩ := rfl

@[simp]
lemma botCoronaIsoSigma_apply_inr (V : Type*) (H : SimpleGraph W) (p : V × W) :
    botCoronaIsoSigma V H (Sum.inr p) = ⟨p.1, Sum.inr ((), p.2)⟩ := rfl

@[simp]
lemma botCoronaIsoSigma_symm_apply_inl (V : Type*) (H : SimpleGraph W) (u : V) :
    (botCoronaIsoSigma V H).symm ⟨u, Sum.inl ()⟩ = Sum.inl u := rfl

@[simp]
lemma botCoronaIsoSigma_symm_apply_inr (V : Type*) (H : SimpleGraph W) (u : V) (w : W) :
    (botCoronaIsoSigma V H).symm ⟨u, Sum.inr ((), w)⟩ = Sum.inr (u, w) := rfl

end CoronaStructure

/-! ### 2. Dominating Sets and Domination Number of Corona Products -/

section CoronaDomination

variable {V W : Type*}

/-- Unrestricted characterization of dominating sets in `G.corona H` across arbitrary (possibly
empty) fiber vertex types `W`: `S` dominates `G.corona H` iff for every `u : V`, either `Sum.inl u`
belongs to `S`, or the `u`-fiber slice of `S` dominates `H` and `u` has a neighbor in `S` (either
in its fiber or in `G`). -/
theorem isDominatingSet_corona_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ V × W)) :
    (G.corona H).IsDominatingSet S ↔
      ∀ u : V, Sum.inl u ∈ S ∨
        (H.IsDominatingSet ((fun w ↦ Sum.inr (u, w)) ⁻¹' S) ∧
          ((∃ w : W, Sum.inr (u, w) ∈ S) ∨ ∃ v : V, Sum.inl v ∈ S ∧ G.Adj u v)) := by
  simp only [isDominatingSet_iff]
  refine ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · by_cases hu : Sum.inl u ∈ S
    · exact Or.inl hu
    · refine Or.inr ⟨fun w ↦ ?_, ?_⟩
      · rcases h (Sum.inr (u, w)) with hw | ⟨z, hz, hadj⟩
        · exact Or.inl hw
        · rcases z with v | ⟨v, b⟩
          · obtain rfl : u = v := corona_adj_inr_inl.mp hadj
            exact absurd hz hu
          · obtain ⟨rfl, hadjH⟩ := corona_adj_inr_inr.mp hadj
            exact Or.inr ⟨b, hz, hadjH⟩
      · obtain ⟨y, hy, hadj⟩ := (h (Sum.inl u)).resolve_left hu
        rcases y with v | ⟨v, w⟩
        · exact Or.inr ⟨v, hy, corona_adj_inl_inl.mp hadj⟩
        · obtain rfl : u = v := corona_adj_inl_inr.mp hadj
          exact Or.inl ⟨w, hy⟩
  · rcases x with u | ⟨u, w⟩
    · rcases h u with hu | ⟨_, ⟨w, hw⟩ | ⟨v, hv, hadj⟩⟩
      · exact Or.inl hu
      · exact Or.inr ⟨Sum.inr (u, w), hw, rfl⟩
      · exact Or.inr ⟨Sum.inl v, hv, hadj⟩
    · rcases h u with hu | ⟨hdom, _⟩
      · exact Or.inr ⟨Sum.inl u, hu, rfl⟩
      · rcases hdom w with hw | ⟨b, hb, hadj⟩
        · exact Or.inl hw
        · exact Or.inr ⟨Sum.inr (u, b), hb, rfl, hadj⟩

/-- When `W` is nonempty, `S` dominates `G.corona H` iff for every base vertex `u : V`, either
`Sum.inl u ∈ S` or the `u`-fiber slice `{w : W | Sum.inr (u, w) ∈ S}` dominates `H`. -/
theorem isDominatingSet_corona_iff_of_nonempty [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) (S : Set (V ⊕ V × W)) :
    (G.corona H).IsDominatingSet S ↔
      ∀ u : V, Sum.inl u ∈ S ∨ H.IsDominatingSet ((fun w ↦ Sum.inr (u, w)) ⁻¹' S) := by
  rw [isDominatingSet_corona_iff]
  refine forall_congr' fun u ↦ or_congr_right ⟨fun ⟨hH, _⟩ ↦ hH, fun hH ↦ ⟨hH, Or.inl ?_⟩⟩
  by_contra hne
  push Not at hne
  have hemp : (fun w ↦ Sum.inr (u, w)) ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr hne
  rw [hemp, isDominatingSet_empty_iff] at hH
  exact not_isEmpty_of_nonempty W hH

/-- When `W` is nonempty, domination in `G.corona H` is independent of the edges of `G`. -/
theorem isDominatingSet_corona_iff_bot [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ V × W)) :
    (G.corona H).IsDominatingSet S ↔ ((⊥ : SimpleGraph V).corona H).IsDominatingSet S := by
  rw [isDominatingSet_corona_iff_of_nonempty, isDominatingSet_corona_iff_of_nonempty]

/-- When `W` is nonempty, `G.corona H` and `(⊥ : SimpleGraph V).corona H` have identical
dominating finsets. -/
theorem dominatingFinsets_corona_eq_bot [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominatingFinsets = ((⊥ : SimpleGraph V).corona H).dominatingFinsets := by
  ext S
  simp [isDominatingSet_corona_iff_bot]

private def coronaBaseProj : V ⊕ V × W → V
  | .inl u => u
  | .inr p => p.1

/-- For finite `V` and finite nonempty `W`, the domination number of `G.corona H` equals `|V|`. -/
theorem dominationNumber_corona [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationNumber = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (V ⊕ V × W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hdom : (G.corona H).IsDominatingSet (S₀ : Set (V ⊕ V × W)) :=
      (isDominatingSet_corona_iff_of_nonempty G H _).mpr fun u ↦ Or.inl (by simp [S₀])
    exact ((G.corona H).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by simp [S₀])
  · obtain ⟨S, hS, hcard⟩ := (G.corona H).exists_isDominatingSet_card_eq_dominationNumber
    have hfib := (isDominatingSet_corona_iff_of_nonempty G H (S : Set (V ⊕ V × W))).mp hS
    have himg : S.image coronaBaseProj = Finset.univ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      rcases hfib u with hu | hH
      · exact ⟨Sum.inl u, hu, rfl⟩
      · have hne : ((fun w : W ↦ Sum.inr (u, w)) ⁻¹' (S : Set (V ⊕ V × W))).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hemp
          rw [hemp, isDominatingSet_empty_iff] at hH
          exact not_isEmpty_of_nonempty W hH
        obtain ⟨w, hw⟩ := hne
        exact ⟨Sum.inr (u, w), hw, rfl⟩
    calc
      Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = (S.image coronaBaseProj).card := by rw [himg]
      _ ≤ S.card := Finset.card_image_le
      _ = (G.corona H).dominationNumber := hcard

/-- When `W` is empty, the domination number of `G.corona H` equals `G.dominationNumber`. -/
theorem dominationNumber_corona_of_isEmpty [Fintype V] [Fintype W] [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationNumber = G.dominationNumber :=
  (coronaIsEmptyIso G H).dominationNumber_eq

end CoronaDomination

/-! ### 3. Domination Polynomial of Corona Products -/

section CoronaDominationPolynomial

variable {V V' W : Type*}

private lemma sum_X_pow_card_univ [Fintype W] :
    ∑ T : Finset W, (Polynomial.X : Polynomial ℤ) ^ T.card =
      (1 + Polynomial.X) ^ Fintype.card W := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun T (_ : T ∈ (Finset.univ : Finset (Finset W))) ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le T.card_le_univ),
    add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow Polynomial.X 1 (Fintype.card W)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : ((Finset.univ : Finset (Finset W)).filter fun T ↦ T.card = k) =
      (Finset.univ : Finset W).powersetCard k := by
    ext T; simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
    Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
    one_pow, mul_one, mul_comm]

private def unitCoronaFiberEmb : W ↪ Unit ⊕ Unit × W where
  toFun w := Sum.inr ((), w)
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj h)).2

@[simp]
private lemma unitCoronaFiberEmb_apply (w : W) :
    unitCoronaFiberEmb w = Sum.inr ((), w) := rfl

private def unitCoronaInlEmb (W : Type*) :
    Finset W ↪ Finset (Unit ⊕ Unit × W) where
  toFun T := Finset.cons (Sum.inl ()) (T.map unitCoronaFiberEmb) (by simp)
  inj' T₁ T₂ h := by
    ext w
    have hw := congrArg (fun S : Finset (Unit ⊕ Unit × W) ↦ Sum.inr ((), w) ∈ S) h
    simpa using hw

private lemma unitCoronaInlEmb_apply (T : Finset W) :
    unitCoronaInlEmb W T = Finset.cons (Sum.inl ()) (T.map unitCoronaFiberEmb) (by simp) := rfl

@[simp]
private lemma mem_unitCoronaInlEmb_inl (T : Finset W) :
    Sum.inl () ∈ unitCoronaInlEmb W T := by
  rw [unitCoronaInlEmb_apply]
  exact Finset.mem_cons_self _ _

@[simp]
private lemma mem_unitCoronaInlEmb_inr (T : Finset W) (w : W) :
    Sum.inr ((), w) ∈ unitCoronaInlEmb W T ↔ w ∈ T := by
  rw [unitCoronaInlEmb_apply, Finset.mem_cons]
  simp

private lemma card_unitCoronaInlEmb (T : Finset W) :
    (unitCoronaInlEmb W T).card = 1 + T.card := by
  rw [unitCoronaInlEmb_apply, Finset.card_cons, Finset.card_map, add_comm]

private def unitCoronaNotInlEmb (W : Type*) : Finset W ↪ Finset (Unit ⊕ Unit × W) where
  toFun T := T.map unitCoronaFiberEmb
  inj' T₁ T₂ h := by
    ext w
    have hw := congrArg (fun S : Finset (Unit ⊕ Unit × W) ↦ Sum.inr ((), w) ∈ S) h
    simpa using hw

private lemma unitCoronaNotInlEmb_apply (T : Finset W) :
    unitCoronaNotInlEmb W T = T.map unitCoronaFiberEmb := rfl

@[simp]
private lemma notMem_unitCoronaNotInlEmb_inl (T : Finset W) :
    Sum.inl () ∉ unitCoronaNotInlEmb W T := by
  rw [unitCoronaNotInlEmb_apply]
  simp

@[simp]
private lemma mem_unitCoronaNotInlEmb_inr (T : Finset W) (w : W) :
    Sum.inr ((), w) ∈ unitCoronaNotInlEmb W T ↔ w ∈ T := by
  rw [unitCoronaNotInlEmb_apply]
  simp

@[simp]
private lemma card_unitCoronaNotInlEmb (T : Finset W) :
    (unitCoronaNotInlEmb W T).card = T.card := by
  rw [unitCoronaNotInlEmb_apply, Finset.card_map]

/-- For a single-vertex base graph and finite nonempty `W`,
$D(K_1 \circ H, x) = x(1 + x)^{|W|} + D(H, x)$. -/
theorem dominationPolynomial_bot_unit_corona [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    ((⊥ : SimpleGraph Unit).corona H).dominationPolynomial =
      Polynomial.X * (1 + Polynomial.X) ^ Fintype.card W + H.dominationPolynomial := by
  classical
  let K := (⊥ : SimpleGraph Unit).corona H
  rw [K.dominationPolynomial_eq_sum_dominatingFinsets,
    ← Finset.filter_union_filter_not_eq (fun S : Finset (Unit ⊕ Unit × W) ↦ Sum.inl () ∈ S)
      K.dominatingFinsets,
    Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
  congr 1
  · have h₁ : (K.dominatingFinsets.filter fun S ↦ Sum.inl () ∈ S) =
        (Finset.univ : Finset (Finset W)).map (unitCoronaInlEmb W) := by
      ext S
      simp only [Finset.mem_filter, mem_dominatingFinsets, Finset.mem_map, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨_, hinl⟩ ↦ ⟨S.preimage unitCoronaFiberEmb unitCoronaFiberEmb.injective.injOn,
          ?_⟩, ?_⟩
      · ext x
        rcases x with u | ⟨u, w⟩
        · obtain rfl := Subsingleton.elim u ()
          simp [hinl]
        · obtain rfl := Subsingleton.elim u ()
          simp
      · rintro ⟨T, rfl⟩
        refine ⟨(isDominatingSet_corona_iff_of_nonempty _ H
          (unitCoronaInlEmb W T : Set (Unit ⊕ Unit × W))).mpr fun u ↦ ?_, by simp⟩
        obtain rfl := Subsingleton.elim u ()
        exact Or.inl (by simp)
    rw [h₁, Finset.sum_map]
    have hsum : ∑ T : Finset W, (Polynomial.X : Polynomial ℤ) ^ (unitCoronaInlEmb W T).card =
        ∑ T : Finset W, Polynomial.X * Polynomial.X ^ T.card :=
      Finset.sum_congr rfl fun T _ ↦ by rw [card_unitCoronaInlEmb, pow_add, pow_one]
    rw [hsum, ← Finset.mul_sum, sum_X_pow_card_univ]
  · have h₂ : (K.dominatingFinsets.filter fun S ↦ Sum.inl () ∉ S) =
        H.dominatingFinsets.map (unitCoronaNotInlEmb W) := by
      ext S
      simp only [Finset.mem_filter, mem_dominatingFinsets, Finset.mem_map]
      refine ⟨fun ⟨hdom, hnot⟩ ↦ ?_, ?_⟩
      · have hfib := (isDominatingSet_corona_iff_of_nonempty _ H
          (S : Set (Unit ⊕ Unit × W))).mp hdom ()
        have hnot' : Sum.inl () ∉ (S : Set (Unit ⊕ Unit × W)) := Finset.mem_coe.not.mpr hnot
        have hH : H.IsDominatingSet
            ((fun w ↦ Sum.inr ((), w)) ⁻¹' (S : Set (Unit ⊕ Unit × W))) :=
          hfib.resolve_left hnot'
        let T : Finset W := S.preimage unitCoronaFiberEmb unitCoronaFiberEmb.injective.injOn
        have hT : (T : Set W) = (fun w ↦ Sum.inr ((), w)) ⁻¹' (S : Set (Unit ⊕ Unit × W)) := by
          ext w; simp [T]
        refine ⟨T, hT ▸ hH, ?_⟩
        ext x
        rcases x with u | ⟨u, w⟩
        · obtain rfl := Subsingleton.elim u ()
          simp [hnot]
        · obtain rfl := Subsingleton.elim u ()
          simp [T]
      · rintro ⟨T, hT, rfl⟩
        refine ⟨(isDominatingSet_corona_iff_of_nonempty _ H
          (unitCoronaNotInlEmb W T : Set (Unit ⊕ Unit × W))).mpr fun u ↦ ?_, by simp⟩
        obtain rfl := Subsingleton.elim u ()
        refine Or.inr ?_
        have hpre : (fun w ↦ Sum.inr ((), w)) ⁻¹'
            (unitCoronaNotInlEmb W T : Set (Unit ⊕ Unit × W)) = (T : Set W) := by
          ext w; simp
        rwa [hpre]
    rw [h₂, Finset.sum_map, H.dominationPolynomial_eq_sum_dominatingFinsets]
    exact Finset.sum_congr rfl fun T _ ↦ by simp

/-- **Domination polynomial of a corona product**: for finite `V` and finite nonempty `W`,
$D(G \circ H, x) = (x(1 + x)^{|W|} + D(H, x))^{|V|}$. -/
theorem dominationPolynomial_corona [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationPolynomial =
      (Polynomial.X * (1 + Polynomial.X) ^ Fintype.card W + H.dominationPolynomial) ^
        Fintype.card V := by
  have heq : (G.corona H).dominationPolynomial =
      ((⊥ : SimpleGraph V).corona H).dominationPolynomial := by
    rw [dominationPolynomial_eq_sum_dominatingFinsets,
      dominationPolynomial_eq_sum_dominatingFinsets, dominatingFinsets_corona_eq_bot]
  rw [heq, (botCoronaIsoSigma V H).dominationPolynomial_eq, dominationPolynomial_sigmaGraph,
    Finset.prod_const, Finset.card_univ, dominationPolynomial_bot_unit_corona]

/-- When `W` is nonempty, two base graphs of equal order yield the same corona domination
polynomial with `H`, regardless of their edge sets. -/
theorem dominationPolynomial_corona_congr_card [Fintype V] [Fintype V'] [Fintype W] [Nonempty W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph V') (H : SimpleGraph W)
    (h : Fintype.card V = Fintype.card V') :
    (G₁.corona H).dominationPolynomial = (G₂.corona H).dominationPolynomial := by
  rw [dominationPolynomial_corona, dominationPolynomial_corona, h]

/-- Integer root criterion for `G.corona H` when both `V` and `W` are finite and nonempty. -/
theorem isRoot_dominationPolynomial_corona_iff [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℤ) :
    (G.corona H).dominationPolynomial.IsRoot m ↔
      m * (1 + m) ^ Fintype.card W + H.dominationPolynomial.eval m = 0 := by
  rw [dominationPolynomial_corona, Polynomial.IsRoot.def, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, pow_eq_zero_iff Fintype.card_ne_zero]

private lemma dominationPolynomial_of_card_eq_one [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W = 1) : H.dominationPolynomial = Polynomial.X := by
  obtain ⟨uW⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hW
  have hinst : ‹Fintype W› = @Unique.fintype W uW := Subsingleton.elim _ _
  subst hinst
  exact H.dominationPolynomial_of_unique

/-- For a fiber graph `H` of cardinality `1`, $D(G \circ H, x) = (x^2 + 2x)^{|V|}$. -/
theorem dominationPolynomial_corona_of_card_eq_one [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hW : Fintype.card W = 1) :
    (G.corona H).dominationPolynomial =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ Fintype.card V := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rw [dominationPolynomial_corona, hW, H.dominationPolynomial_of_card_eq_one hW]
  congr 1
  ring

/-- For a unit-order fiber graph (`[Unique W]`), $D(G \circ H, x) = (x^2 + 2x)^{|V|}$. -/
theorem dominationPolynomial_corona_of_unique [Fintype V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationPolynomial =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ Fintype.card V :=
  dominationPolynomial_corona_of_card_eq_one G H Fintype.card_unique

/-- For finite nonempty `V` and fiber cardinality `|W| = 1`, the integer roots of `D(G \circ H, x)`
are precisely `0` and `-2`. -/
theorem isRoot_dominationPolynomial_corona_of_card_eq_one_iff [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hW : Fintype.card W = 1) (m : ℤ) :
    (G.corona H).dominationPolynomial.IsRoot m ↔ m = 0 ∨ m = -2 := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rw [isRoot_dominationPolynomial_corona_iff, hW, H.dominationPolynomial_of_card_eq_one hW,
    Polynomial.eval_X, pow_one]
  have hfac : m * (1 + m) + m = m * (m + 2) := by ring
  rw [hfac, mul_eq_zero]
  exact or_congr_right ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- For finite nonempty `V` and unit-order `W`, the integer roots of `D(G \circ H, x)` are
precisely `0` and `-2`. -/
theorem isRoot_dominationPolynomial_corona_of_unique_iff [Fintype V] [Nonempty V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℤ) :
    (G.corona H).dominationPolynomial.IsRoot m ↔ m = 0 ∨ m = -2 :=
  isRoot_dominationPolynomial_corona_of_card_eq_one_iff G H Fintype.card_unique m

/-- Every corona `G.corona H` with finite nonempty `V` and `[Unique W]` admits `-2` as an integer
domination root. -/
theorem isRoot_neg_two_dominationPolynomial_corona_of_unique [Fintype V] [Nonempty V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationPolynomial.IsRoot (-2) :=
  (isRoot_dominationPolynomial_corona_of_unique_iff G H (-2)).mpr (Or.inr rfl)

/-- Every nonzero integer domination root of `G.corona H` with finite nonempty `V` and `[Unique W]`
equals `-2`. -/
theorem eq_neg_two_of_isRoot_corona_of_unique [Fintype V] [Nonempty V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) {m : ℤ} (hm : m ≠ 0)
    (hroot : (G.corona H).dominationPolynomial.IsRoot m) : m = -2 :=
  ((isRoot_dominationPolynomial_corona_of_unique_iff G H m).mp hroot).resolve_left hm

/-- When `W` is empty, `D(G \circ H, x) = D(G, x)`. -/
theorem dominationPolynomial_corona_of_isEmpty [Fintype V] [Fintype W] [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).dominationPolynomial = G.dominationPolynomial :=
  (coronaIsEmptyIso G H).dominationPolynomial_eq

end CoronaDominationPolynomial

/-! ### 4. Elementary Integer-Root Bounds and the Alikhani–Brown–Jahari Conjecture -/

section IntegerRootsAndConjecture

variable {V : Type*}

/-- Evaluating `G.dominationPolynomial` at `0` recovers `G.dominationCount 0`. -/
theorem eval_zero_dominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial.eval 0 = (G.dominationCount 0 : ℤ) := by
  rw [dominationPolynomial_eq_sum_range, Polynomial.eval_finsetSum,
    Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by simp)]
  simp

/-- `0` is a root of `G.dominationPolynomial` iff `V` is nonempty. -/
theorem isRoot_zero_dominationPolynomial_iff [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial.IsRoot 0 ↔ Nonempty V := by
  rw [Polynomial.IsRoot.def, eval_zero_dominationPolynomial, Nat.cast_eq_zero]
  by_cases hV : Nonempty V
  · exact iff_of_true G.dominationCount_zero_of_nonempty hV
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact iff_of_false (by simp [G.dominationCount_zero_of_isEmpty]) hV

/-- At every positive integer `m > 0`, `G.dominationPolynomial.eval m` is strictly positive. -/
theorem eval_dominationPolynomial_pos_of_pos [Fintype V] (G : SimpleGraph V) {m : ℤ}
    (hm : 0 < m) : 0 < G.dominationPolynomial.eval m := by
  rw [dominationPolynomial_eq_sum_dominatingFinsets, Polynomial.eval_finsetSum]
  exact Finset.sum_pos' (fun S _ ↦ by simp [pow_nonneg hm.le])
    ⟨Finset.univ, G.univ_mem_dominatingFinsets, by simp [pow_pos hm]⟩

/-- No positive integer `m > 0` can be a root of `G.dominationPolynomial`. -/
theorem not_isRoot_dominationPolynomial_of_pos [Fintype V] (G : SimpleGraph V) {m : ℤ}
    (hm : 0 < m) : ¬ G.dominationPolynomial.IsRoot m :=
  (G.eval_dominationPolynomial_pos_of_pos hm).ne'

/-- Every nonzero integer root of `G.dominationPolynomial` is strictly negative (`m ≤ -1`). -/
theorem le_neg_one_of_ne_zero_of_isRoot_dominationPolynomial [Fintype V] (G : SimpleGraph V)
    {m : ℤ} (hm : m ≠ 0) (hroot : G.dominationPolynomial.IsRoot m) : m ≤ -1 := by
  by_contra hlt
  exact G.not_isRoot_dominationPolynomial_of_pos (by omega) hroot

/-- The **Domination Integer Root Conjecture** (Question 3.6 of S. Alikhani, J. I. Brown, and
S. Jahari, *On the domination polynomials of friendship graphs*, Filomat **30**(1) (2016),
169–178): `-2` is the only possible nonzero integer root of the domination polynomial of a finite
nonempty simple graph. -/
def DominationIntegerRootConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (m : ℤ),
    m ≠ 0 → G.dominationPolynomial.IsRoot m → m = -2

lemma dominationIntegerRootConjecture_def :
    DominationIntegerRootConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (m : ℤ),
        m ≠ 0 → G.dominationPolynomial.IsRoot m → m = -2 := rfl

@[simp, grind =]
lemma dominationIntegerRootConjecture_iff :
    DominationIntegerRootConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (m : ℤ),
        m ≠ 0 → G.dominationPolynomial.IsRoot m → m = -2 := Iff.rfl

/-- Universe-polymorphic conditional elimination of `SimpleGraph.DominationIntegerRootConjecture`
on any finite simple graph `G : SimpleGraph V` (including empty `V`, where `D(G, x) = 1` has no
roots). -/
theorem DominationIntegerRootConjecture.eq_neg_two_of_isRoot [Fintype V]
    (h : DominationIntegerRootConjecture) (G : SimpleGraph V) {m : ℤ} (hm : m ≠ 0)
    (hroot : G.dominationPolynomial.IsRoot m) : m = -2 := by
  by_cases hV : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let n : ℕ := Fintype.card V - 1
    have hcard : Fintype.card V = n + 1 := by omega
    let e : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard
    let iso : G ≃g G.comap e.symm := ⟨e, by simp⟩
    rw [iso.dominationPolynomial_eq] at hroot
    exact h n (G.comap e.symm) m hm hroot
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.dominationPolynomial_of_isEmpty, Polynomial.IsRoot.def, Polynomial.eval_one] at hroot
    exact absurd hroot one_ne_zero

/-- `SimpleGraph.DominationIntegerRootConjecture` is equivalent to its quantified form over all
finite nonempty vertex types `V : Type`. -/
theorem dominationIntegerRootConjecture_iff_forall_fintype :
    DominationIntegerRootConjecture ↔
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℤ),
        m ≠ 0 → G.dominationPolynomial.IsRoot m → m = -2 :=
  ⟨fun h _ _ _ G _ hm hroot ↦ h.eq_neg_two_of_isRoot G hm hroot,
    fun h _ G m hm hroot ↦ h G m hm hroot⟩

/-- `SimpleGraph.DominationIntegerRootConjecture` is also equivalent to the unrestricted statement
over all finite (possibly empty) vertex types `V : Type`, since `D(∅, x) = 1` has no roots. -/
theorem dominationIntegerRootConjecture_iff_forall_fintype_unrestricted :
    DominationIntegerRootConjecture ↔
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℤ),
        m ≠ 0 → G.dominationPolynomial.IsRoot m → m = -2 :=
  ⟨fun h _ _ G _ hm hroot ↦ h.eq_neg_two_of_isRoot G hm hroot,
    fun h _ G m hm hroot ↦ h G m hm hroot⟩

end IntegerRootsAndConjecture

/-! ### 5. Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `SimpleGraph.dominationPolynomial_corona`: the 4-vertex corona
`K_2 ∘ K_1` has domination polynomial $(x^2 + 2x)^2$. -/
theorem dominationPolynomial_corona_top_fin_two_top_fin_one :
    ((⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 1))).dominationPolynomial =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 := by
  simpa using dominationPolynomial_corona_of_card_eq_one (⊤ : SimpleGraph (Fin 2))
    (⊤ : SimpleGraph (Fin 1)) (Fintype.card_fin 1)

/-- Positive nonzero integer root witness: `-2 ≠ 0` is an integer domination root of
`(⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 1))`. -/
theorem isRoot_neg_two_corona_top_fin_two_top_fin_one :
    (-2 : ℤ) ≠ 0 ∧
      ((⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph (Fin 1))).dominationPolynomial.IsRoot
        (-2) :=
  ⟨by decide, (isRoot_dominationPolynomial_corona_of_card_eq_one_iff
    (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1)) (Fintype.card_fin 1) (-2)).mpr
    (Or.inr rfl)⟩

/-- Empty-fiber specialization: `G.corona (⊥ : SimpleGraph Empty)` has domination polynomial
`G.dominationPolynomial`. -/
theorem dominationPolynomial_corona_bot_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.corona (⊥ : SimpleGraph Empty)).dominationPolynomial = G.dominationPolynomial :=
  dominationPolynomial_corona_of_isEmpty G (⊥ : SimpleGraph Empty)

/-- Sharpness witness for `[Nonempty W]` in `SimpleGraph.dominationPolynomial_corona`: for
`G = (⊥ : SimpleGraph (Fin 2))` and `H = (⊥ : SimpleGraph Empty)`, `D(G ∘ H, x) = x^2` differs
from the nonempty-fiber formula $(x(1 + x)^0 + 1)^2 = (x + 1)^2$. -/
theorem dominationPolynomial_corona_bot_fin_two_bot_empty_ne :
    ((⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationPolynomial =
        Polynomial.X ^ 2 ∧
      ((⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationPolynomial ≠
        (Polynomial.X * (1 + Polynomial.X) ^ Fintype.card Empty +
          (⊥ : SimpleGraph Empty).dominationPolynomial) ^ Fintype.card (Fin 2) := by
  have hdom :
      ((⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationPolynomial =
        Polynomial.X ^ 2 := by
    rw [dominationPolynomial_corona_bot_empty, dominationPolynomial_bot_fin_two]
  refine ⟨hdom, fun h ↦ ?_⟩
  rw [hdom] at h
  have heval := congrArg (Polynomial.eval (0 : ℤ)) h
  simp at heval

/-- Sharpness witness for `[Nonempty W]` in `SimpleGraph.dominationNumber_corona`: for
`G = (⊤ : SimpleGraph (Fin 2))` and `H = (⊥ : SimpleGraph Empty)`, `γ(G ∘ H) = 1 ≠ 2 = |V|`. -/
theorem dominationNumber_corona_top_fin_two_bot_empty_ne :
    ((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationNumber = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationNumber ≠
        Fintype.card (Fin 2) := by
  have hnum : ((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph Empty)).dominationNumber = 1 := by
    rw [dominationNumber_corona_of_isEmpty, dominationNumber_top_fin_two]
  exact ⟨hnum, by simp [hnum]⟩

end Witnesses

end SimpleGraph
