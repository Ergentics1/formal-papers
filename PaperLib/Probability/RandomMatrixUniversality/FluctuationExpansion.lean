module

public import PaperLib.Probability.RandomMatrixUniversality.PartialExpectation

/-!
# Fluctuation-Averaging Factor Grammar, Expansion, and Uniform Moment Bounds

Algebraic factor grammar, structural rank-one expansion, and uniform `L^(4p)` / `L^(2p)` moment
bounds for single resolvent factors used in high-moment fluctuation averaging.

## Main contents
1. Inverse-diagonal rank-one update identity `inv_minorResolvent_self_sub_insert` and algebraic
   factor grammar `OffEntry`, `InvDiagEntry`, `FluctFactor`, together with measurability
   (`FluctFactor.measurable_rawEval`) and independence (`FluctFactor.indepOf_rawEval`) results.
2. Structural list expansion `exists_expandOffList`, `exists_expandInvDiagList`,
   `exists_expandFactor`, and terminal base decomposition `exists_base_decomp`.
3. Good-event definition `fluctGoodSet`, conjugation selector `maybeConj`, evaluated factor
   `factorEval`, uniform `L^(4p)` raw moment bound `rawEval_L4p_bound`, and good/bad-event
   `L^(2p)` factor bound `factorEval_L2p_bound`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Inverse-diagonal rank-one update and `FluctFactor` grammar -/

section FluctFactorGrammar

variable {N : ℕ}

/-- Exact rank-one update identity for inverse diagonal resolvent entries:
`(G^{(T)}_{ww})⁻¹ - (G^{(jT)}_{ww})⁻¹ = - G^{(T)}_{wj} G^{(T)}_{jw} (G^{(T)}_{ww})⁻¹
(G^{(T)}_{jj})⁻¹ (G^{(jT)}_{ww})⁻¹`. -/
theorem inv_minorResolvent_self_sub_insert {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {w j : Fin N}
    (hw : w ∉ T) (hj : j ∉ T) (hwj : w ≠ j) :
    (minorResolvent A T z w w)⁻¹ - (minorResolvent A (insert j T) z w w)⁻¹ =
      (-1 : ℂ) * (minorResolvent A T z w j * minorResolvent A T z j w) *
        ((minorResolvent A T z w w)⁻¹ * (minorResolvent A T z j j)⁻¹ *
          (minorResolvent A (insert j T) z w w)⁻¹) := by
  have hw' : w ∉ insert j T := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | ht
    · exact hwj rfl
    · exact hw ht
  have hg1 : minorResolvent A T z w w ≠ 0 := minorResolvent_self_ne_zero hA T hz hw
  have hg2 : minorResolvent A (insert j T) z w w ≠ 0 :=
    minorResolvent_self_ne_zero hA (insert j T) hz hw'
  have hgj : minorResolvent A T z j j ≠ 0 := minorResolvent_self_ne_zero hA T hz hj
  have hupd := minorResolvent_rank_one_update hA T hz hw hw hj hwj hwj
  field_simp [hgj] at hupd
  field_simp [hg1, hg2, hgj]
  linear_combination -hupd

/-- An off-diagonal resolvent entry `G^{(T)}_{a b}` with `a ≠ b` and `a, b ∉ T`. -/
structure OffEntry (N : ℕ) where
  /-- Excluded minor vertex set `T`. -/
  T : Finset (Fin N)
  /-- Row index `a`. -/
  a : Fin N
  /-- Column index `b`. -/
  b : Fin N
  /-- Distinctness `a ≠ b`. -/
  hab : a ≠ b
  /-- Row index not excluded. -/
  ha : a ∉ T
  /-- Column index not excluded. -/
  hb : b ∉ T

/-- Evaluation of an `OffEntry` on the upper-triangular product space. -/
def OffEntry.eval (z : ℂ) (e : OffEntry N) (u : IsoUIdx N → ℂ) : ℂ :=
  minorResolvent (upperMatrix u) e.T z e.a e.b

/-- An inverse diagonal resolvent entry `(G^{(T)}_{w w})⁻¹` with `w ∉ T`. -/
structure InvDiagEntry (N : ℕ) where
  /-- Excluded minor vertex set `T`. -/
  T : Finset (Fin N)
  /-- Diagonal vertex `w`. -/
  w : Fin N
  /-- Vertex not excluded. -/
  hw : w ∉ T

/-- Evaluation of an `InvDiagEntry` on the upper-triangular product space. -/
def InvDiagEntry.eval (z : ℂ) (d : InvDiagEntry N) (u : IsoUIdx N → ℂ) : ℂ :=
  (minorResolvent (upperMatrix u) d.T z d.w d.w)⁻¹

/-- Factor grammar for high-moment fluctuation averaging: either an unexpanded inverse diagonal
`base T hk` representing `(G^{(T)}_{k k})⁻¹`, or a signed product `prod` of `≥ 2` off-diagonal
entries and `≤ 2 * off.length - 1` inverse diagonal entries. -/
inductive FluctFactor (N : ℕ) (k : Fin N) where
  /-- Unexpanded inverse diagonal `(G^{(T)}_{k k})⁻¹` with `k ∉ T`. -/
  | base (T : Finset (Fin N)) (hk : k ∉ T)
  /-- Signed product of off-diagonal and inverse-diagonal resolvent entries. -/
  | prod (sign : ℤ) (off : List (OffEntry N)) (invDiag : List (InvDiagEntry N))
      (hsign : sign = 1 ∨ sign = -1) (hoff : 2 ≤ off.length)
      (hinv : invDiag.length ≤ 2 * off.length - 1)

/-- Off-diagonal exponent of a `FluctFactor`: `1` for `base`, `off.length` for `prod`. -/
@[simp] def FluctFactor.exp {k : Fin N} : FluctFactor N k → ℕ
  | .base _ _ => 1
  | .prod _ off _ _ _ _ => off.length

/-- Excess exponent `exp - 1`: `0` for `base`, `off.length - 1 ≥ 1` for `prod`. -/
@[simp] def FluctFactor.excess {k : Fin N} (M : FluctFactor N k) : ℕ :=
  M.exp - 1

/-- Number of inverse diagonal entries in a `FluctFactor`. -/
@[simp] def FluctFactor.invCount {k : Fin N} : FluctFactor N k → ℕ
  | .base _ _ => 1
  | .prod _ _ inv _ _ _ => inv.length

theorem FluctFactor.excess_def {k : Fin N} (M : FluctFactor N k) : M.excess = M.exp - 1 := by
  rfl

@[simp] theorem FluctFactor.exp_base {k : Fin N} (T : Finset (Fin N)) (hk : k ∉ T) :
    (FluctFactor.base T hk).exp = 1 := by
  rfl

theorem FluctFactor.one_le_exp {k : Fin N} (M : FluctFactor N k) : 1 ≤ M.exp := by
  cases M with
  | base _ _ => exact le_rfl
  | prod _ _ _ _ hoff _ => simp only [FluctFactor.exp]; omega

theorem FluctFactor.invCount_le {k : Fin N} (M : FluctFactor N k) :
    M.invCount ≤ 2 * M.exp - 1 := by
  cases M with
  | base _ _ => simp
  | prod _ _ _ _ _ hinv => exact hinv

/-- Raw evaluation (before applying `Q_k`) of a `FluctFactor` on `IsoUIdx N → ℂ`. -/
def FluctFactor.rawEval {k : Fin N} (z : ℂ) : FluctFactor N k → (IsoUIdx N → ℂ) → ℂ
  | .base T _ => fun u ↦ (minorResolvent (upperMatrix u) T z k k)⁻¹
  | .prod s off inv _ _ _ => fun u ↦
      (s : ℂ) * (off.map fun e ↦ e.eval z u).prod * (inv.map fun d ↦ d.eval z u).prod

@[simp] theorem FluctFactor.rawEval_base {k : Fin N} (z : ℂ) (T : Finset (Fin N)) (hk : k ∉ T)
    (u : IsoUIdx N → ℂ) :
    (FluctFactor.base T hk).rawEval z u = (minorResolvent (upperMatrix u) T z k k)⁻¹ := by
  rfl

/-- Predicate asserting all superscript sets inside `M` are subsets of `S`. -/
def FluctFactor.SuperscriptSub {k : Fin N} (S : Finset (Fin N)) : FluctFactor N k → Prop
  | .base T _ => T ⊆ S
  | .prod _ off inv _ _ _ => (∀ e ∈ off, e.T ⊆ S) ∧ (∀ d ∈ inv, d.T ⊆ S)

@[simp] theorem FluctFactor.SuperscriptSub_base {k : Fin N} (S T : Finset (Fin N)) (hk : k ∉ T) :
    (FluctFactor.base T hk).SuperscriptSub S ↔ T ⊆ S := by
  rfl

/-- Predicate asserting all lower indices inside `M` belong to `insert k S`. -/
def FluctFactor.LowersSub {k : Fin N} (S : Finset (Fin N)) : FluctFactor N k → Prop
  | .base _ _ => True
  | .prod _ off inv _ _ _ =>
      (∀ e ∈ off, e.a ∈ insert k S ∧ e.b ∈ insert k S) ∧ (∀ d ∈ inv, d.w ∈ insert k S)

@[simp] theorem FluctFactor.LowersSub_base {k : Fin N} (S T : Finset (Fin N)) (hk : k ∉ T) :
    (FluctFactor.base T hk).LowersSub S ↔ True := by
  rfl

/-- Predicate asserting `j` belongs to every superscript set inside `M`. -/
def FluctFactor.HasSuper {k : Fin N} (j : Fin N) : FluctFactor N k → Prop
  | .base T _ => j ∈ T
  | .prod _ off inv _ _ _ => (∀ e ∈ off, j ∈ e.T) ∧ (∀ d ∈ inv, j ∈ d.T)

theorem FluctFactor.SuperscriptSub.mono {k : Fin N} {S₁ S₂ : Finset (Fin N)} (hsub : S₁ ⊆ S₂)
    {M : FluctFactor N k} (h : M.SuperscriptSub S₁) : M.SuperscriptSub S₂ := by
  cases M with
  | base T _ => exact h.trans hsub
  | prod _ off inv _ _ _ =>
    exact ⟨fun e he ↦ (h.1 e he).trans hsub, fun d hd ↦ (h.2 d hd).trans hsub⟩

theorem FluctFactor.LowersSub.mono {k : Fin N} {S₁ S₂ : Finset (Fin N)} (hsub : S₁ ⊆ S₂)
    {M : FluctFactor N k} (h : M.LowersSub S₁) : M.LowersSub S₂ := by
  cases M with
  | base _ _ => trivial
  | prod _ off inv _ _ _ =>
    have hins : insert k S₁ ⊆ insert k S₂ := Finset.insert_subset_insert k hsub
    exact ⟨fun e he ↦ ⟨hins (h.1 e he).1, hins (h.1 e he).2⟩, fun d hd ↦ hins (h.2 d hd)⟩

private lemma measurable_list_prod {α : Type*} [MeasurableSpace α] (fs : List (α → ℂ))
    (hfs : ∀ f ∈ fs, Measurable f) : Measurable (fun x ↦ (fs.map fun f ↦ f x).prod) := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hfs f (by simp)).mul (ih fun g hg ↦ hfs g (by simp [hg]))

private lemma indepOf_list_prod {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (fs : List ((ι → ℂ) → ℂ)) (hfs : ∀ f ∈ fs, IndepOf S f) :
    IndepOf S (fun u ↦ (fs.map fun f ↦ f u).prod) := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hfs f (by simp)).mul (ih fun g hg ↦ hfs g (by simp [hg]))

theorem FluctFactor.measurable_rawEval {k : Fin N} (z : ℂ) (M : FluctFactor N k) :
    Measurable (M.rawEval z) := by
  cases M with
  | base T _ =>
    exact (measurable_minorResolvent_upperMatrix T z k k).inv
  | prod s off inv _ _ _ =>
    refine (measurable_const.mul ?_).mul ?_
    · have := measurable_list_prod (off.map fun e ↦ e.eval z) fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩
        exact measurable_minorResolvent_upperMatrix e.T z e.a e.b
      simpa [List.map_map, Function.comp_def] using this
    · have := measurable_list_prod (inv.map fun d ↦ d.eval z) fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨d, _, rfl⟩
        exact (measurable_minorResolvent_upperMatrix d.T z d.w d.w).inv
      simpa [List.map_map, Function.comp_def] using this

theorem FluctFactor.indepOf_rawEval {k j : Fin N} (z : ℂ) {M : FluctFactor N k}
    (hM : M.HasSuper j) : IndepOf (upperTouchSet j) (M.rawEval z) := by
  cases M with
  | base T _ =>
    exact indepOf_inv_minorResolvent_of_mem hM z k
  | prod s off inv _ _ _ =>
    refine ((indepOf_const _ _).mul ?_).mul ?_
    · have := indepOf_list_prod (off.map fun e ↦ e.eval z) fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨e, he, rfl⟩
        exact indepOf_minorResolvent_of_mem (hM.1 e he) z e.a e.b
      simpa [List.map_map, Function.comp_def] using this
    · have := indepOf_list_prod (inv.map fun d ↦ d.eval z) fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨d, hd, rfl⟩
        exact indepOf_inv_minorResolvent_of_mem (hM.2 d hd) z d.w
      simpa [List.map_map, Function.comp_def] using this

end FluctFactorGrammar

/-! ### Section 2: Structural list expansion and terminal base decomposition -/

section StructuralExpansion

variable {N : ℕ}

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℂ) (f : α → ℂ) :
    c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [mul_add, ih]

theorem list_sum_map_mul_right {α : Type*} (l : List α) (c : ℂ) (f : α → ℂ) :
    (l.map f).sum * c = (l.map fun x ↦ f x * c).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [add_mul, ih]

private lemma exists_expandOffList {j : Fin N} {S : Finset (Fin N)} {z : ℂ} (hz : z.im ≠ 0)
    (off : List (OffEntry N))
    (hlow : ∀ e ∈ off, e.a ≠ j ∧ e.b ≠ j)
    (hsup : ∀ e ∈ off, e.T ⊆ S) :
    ∃ (off' : List (OffEntry N))
      (rems : List (List (OffEntry N) × List (InvDiagEntry N))),
      off'.length = off.length ∧
      (∀ e ∈ off', e.a ≠ j ∧ e.b ≠ j ∧ e.T ⊆ insert j S ∧ j ∈ e.T) ∧
      (∀ e ∈ off', ∃ e₀ ∈ off, e.a = e₀.a ∧ e.b = e₀.b) ∧
      rems.length ≤ off.length ∧
      (∀ r ∈ rems,
        r.1.length = off.length + 1 ∧
        r.2.length = 1 ∧
        (∀ e ∈ r.1, (e.a = j ∨ ∃ e₀ ∈ off, e.a = e₀.a ∨ e.a = e₀.b) ∧
          (e.b = j ∨ ∃ e₀ ∈ off, e.b = e₀.a ∨ e.b = e₀.b) ∧ e.T ⊆ insert j S) ∧
        (∀ d ∈ r.2, d.w = j ∧ d.T ⊆ S)) ∧
      ∀ u : IsoUIdx N → ℂ,
        (off.map fun e ↦ e.eval z u).prod =
          (off'.map fun e ↦ e.eval z u).prod +
            (rems.map fun r ↦
              (r.1.map fun e ↦ e.eval z u).prod * (r.2.map fun d ↦ d.eval z u).prod).sum := by
  induction off with
  | nil => exact ⟨[], [], rfl, by simp, by simp, le_rfl, by simp, fun _ ↦ by simp⟩
  | cons e rest ih =>
    have hlow_e := hlow e (by simp)
    have hsup_e := hsup e (by simp)
    obtain ⟨rest', rems_r, hlen_r, hprop_r, horig_r, hrlen, hrprop, hreq⟩ :=
      ih (fun x hx ↦ hlow x (by simp [hx])) (fun x hx ↦ hsup x (by simp [hx]))
    by_cases hj : j ∈ e.T
    · refine ⟨e :: rest', rems_r.map fun r ↦ (e :: r.1, r.2), by simp [hlen_r], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlow_e.1, hlow_e.2, hsup_e.trans (Finset.subset_insert j S), hj⟩
        · exact hprop_r x hx
      · intro x hx
        rcases List.mem_cons.mp hx with hxe | hx
        · exact ⟨e, by simp, by rw [hxe], by rw [hxe]⟩
        · obtain ⟨e₀, he₀, h1, h2⟩ := horig_r x hx
          exact ⟨e₀, by simp [he₀], h1, h2⟩
      · simp only [List.length_map, List.length_cons]; omega
      · intro r hr
        rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
        obtain ⟨hl1, hl2, hp1, hp2⟩ := hrprop r₀ hr₀
        refine ⟨by simp [hl1], hl2, fun x hx ↦ ?_, hp2⟩
        rcases List.mem_cons.mp hx with hxe | hx
        · rw [hxe]
          exact ⟨Or.inr ⟨e, by simp, Or.inl rfl⟩, Or.inr ⟨e, by simp, Or.inr rfl⟩,
            hsup_e.trans (Finset.subset_insert j S)⟩
        · obtain ⟨ha, hb, hT⟩ := hp1 x hx
          refine ⟨ha.imp_right fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, by simp [he₀], h⟩,
            hb.imp_right fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, by simp [he₀], h⟩, hT⟩
      · intro u
        simp only [List.map_cons, List.prod_cons, hreq u, mul_add, List.map_map]
        congr 1
        rw [list_sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun r _ ↦ ?_
        simp only [Function.comp_def, List.map_cons, List.prod_cons]; ring
    · let e' : OffEntry N :=
        { T := insert j e.T, a := e.a, b := e.b, hab := e.hab
          ha := fun hm ↦ (Finset.mem_insert.mp hm).elim hlow_e.1 e.ha
          hb := fun hm ↦ (Finset.mem_insert.mp hm).elim hlow_e.2 e.hb }
      let e₁ : OffEntry N := { T := e.T, a := e.a, b := j, hab := hlow_e.1, ha := e.ha, hb := hj }
      let e₂ : OffEntry N :=
        { T := e.T, a := j, b := e.b, hab := hlow_e.2.symm, ha := hj, hb := e.hb }
      let dj : InvDiagEntry N := { T := e.T, w := j, hw := hj }
      refine ⟨e' :: rest', (e₁ :: e₂ :: rest, [dj]) :: rems_r.map fun r ↦ (e' :: r.1, r.2),
        by simp [hlen_r], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlow_e.1, hlow_e.2, Finset.insert_subset_insert j hsup_e,
            Finset.mem_insert_self j e.T⟩
        · exact hprop_r x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨e, by simp, rfl, rfl⟩
        · obtain ⟨e₀, he₀, h1, h2⟩ := horig_r x hx
          exact ⟨e₀, by simp [he₀], h1, h2⟩
      · simp only [List.length_cons, List.length_map]; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨by simp, rfl, fun x hx ↦ ?_, fun d hd ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Or.inr ⟨e, by simp, Or.inl rfl⟩, Or.inl rfl,
                hsup_e.trans (Finset.subset_insert j S)⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨Or.inl rfl, Or.inr ⟨e, by simp, Or.inr rfl⟩,
                  hsup_e.trans (Finset.subset_insert j S)⟩
              · exact ⟨Or.inr ⟨x, by simp [hx], Or.inl rfl⟩,
                  Or.inr ⟨x, by simp [hx], Or.inr rfl⟩,
                  (hsup x (by simp [hx])).trans (Finset.subset_insert j S)⟩
          · rcases List.mem_singleton.mp hd with rfl
            exact ⟨rfl, hsup_e⟩
        · rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
          obtain ⟨hl1, hl2, hp1, hp2⟩ := hrprop r₀ hr₀
          refine ⟨by simp [hl1], hl2, fun x hx ↦ ?_, hp2⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Or.inr ⟨e, by simp, Or.inl rfl⟩, Or.inr ⟨e, by simp, Or.inr rfl⟩,
              Finset.insert_subset_insert j hsup_e⟩
          · obtain ⟨ha, hb, hT⟩ := hp1 x hx
            refine ⟨ha.imp_right fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, by simp [he₀], h⟩,
              hb.imp_right fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, by simp [he₀], h⟩, hT⟩
      · intro u
        have hupd : e.eval z u = e'.eval z u + e₁.eval z u * e₂.eval z u * dj.eval z u := by
          dsimp only [OffEntry.eval, InvDiagEntry.eval, e', e₁, e₂, dj]
          rw [minorResolvent_rank_one_update (isHermitian_upperMatrix u) e.T hz e.ha e.hb hj
            hlow_e.1 hlow_e.2, div_eq_mul_inv]
        have htail : e'.eval z u *
            (rems_r.map fun r ↦
              (r.1.map fun x ↦ x.eval z u).prod * (r.2.map fun d ↦ d.eval z u).prod).sum =
            ((rems_r.map fun r ↦ (e' :: r.1, r.2)).map fun r ↦
              (r.1.map fun x ↦ x.eval z u).prod * (r.2.map fun d ↦ d.eval z u).prod).sum := by
          rw [list_sum_map_mul_left, List.map_map]
          congr 1; refine List.map_congr_left fun r _ ↦ ?_
          simp only [Function.comp_def, List.map_cons, List.prod_cons]; ring
        simp only [List.map_cons, List.prod_cons, List.sum_cons, List.map_nil, List.prod_nil,
          mul_one]
        calc e.eval z u * (rest.map fun x ↦ x.eval z u).prod
            = e'.eval z u * (rest.map fun x ↦ x.eval z u).prod +
                e₁.eval z u * e₂.eval z u * dj.eval z u *
                  (rest.map fun x ↦ x.eval z u).prod := by rw [hupd]; ring
          _ = e'.eval z u * ((rest'.map fun x ↦ x.eval z u).prod +
                (rems_r.map fun r ↦
                  (r.1.map fun x ↦ x.eval z u).prod *
                    (r.2.map fun d ↦ d.eval z u).prod).sum) +
                e₁.eval z u * e₂.eval z u * dj.eval z u *
                  (rest.map fun x ↦ x.eval z u).prod := by rw [hreq u]
          _ = e'.eval z u * (rest'.map fun x ↦ x.eval z u).prod +
                (e₁.eval z u * (e₂.eval z u * (rest.map fun x ↦ x.eval z u).prod) * dj.eval z u +
                  ((rems_r.map fun r ↦ (e' :: r.1, r.2)).map fun r ↦
                    (r.1.map fun x ↦ x.eval z u).prod *
                      (r.2.map fun d ↦ d.eval z u).prod).sum) := by
              rw [mul_add, htail]; ring

private lemma exists_expandInvDiagList {j : Fin N} {S : Finset (Fin N)} {z : ℂ} (hz : z.im ≠ 0)
    (inv : List (InvDiagEntry N))
    (hlow : ∀ d ∈ inv, d.w ≠ j)
    (hsup : ∀ d ∈ inv, d.T ⊆ S) :
    ∃ (inv' : List (InvDiagEntry N))
      (rems : List (List (OffEntry N) × List (InvDiagEntry N))),
      inv'.length = inv.length ∧
      (∀ d ∈ inv', d.w ≠ j ∧ d.T ⊆ insert j S ∧ j ∈ d.T) ∧
      (∀ d ∈ inv', ∃ d₀ ∈ inv, d.w = d₀.w) ∧
      rems.length ≤ inv.length ∧
      (∀ r ∈ rems,
        r.1.length = 2 ∧
        r.2.length = inv.length + 2 ∧
        (∀ e ∈ r.1, (e.a = j ∨ ∃ d₀ ∈ inv, e.a = d₀.w) ∧
          (e.b = j ∨ ∃ d₀ ∈ inv, e.b = d₀.w) ∧ e.T ⊆ S) ∧
        (∀ d ∈ r.2, (d.w = j ∨ ∃ d₀ ∈ inv, d.w = d₀.w) ∧ d.T ⊆ insert j S)) ∧
      ∀ u : IsoUIdx N → ℂ,
        (inv.map fun d ↦ d.eval z u).prod =
          (inv'.map fun d ↦ d.eval z u).prod +
            (rems.map fun r ↦
              (-1 : ℂ) * (r.1.map fun e ↦ e.eval z u).prod *
                (r.2.map fun d ↦ d.eval z u).prod).sum := by
  induction inv with
  | nil => exact ⟨[], [], rfl, by simp, by simp, le_rfl, by simp, fun _ ↦ by simp⟩
  | cons d rest ih =>
    have hlow_d := hlow d (by simp)
    have hsup_d := hsup d (by simp)
    obtain ⟨rest', rems_r, hlen_r, hprop_r, horig_r, hrlen, hrprop, hreq⟩ :=
      ih (fun x hx ↦ hlow x (by simp [hx])) (fun x hx ↦ hsup x (by simp [hx]))
    by_cases hj : j ∈ d.T
    · refine ⟨d :: rest', rems_r.map fun r ↦ (r.1, d :: r.2), by simp [hlen_r], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlow_d, hsup_d.trans (Finset.subset_insert j S), hj⟩
        · exact hprop_r x hx
      · intro x hx
        rcases List.mem_cons.mp hx with hxd | hx
        · exact ⟨d, by simp, by rw [hxd]⟩
        · obtain ⟨d₀, hd₀, h1⟩ := horig_r x hx
          exact ⟨d₀, by simp [hd₀], h1⟩
      · simp only [List.length_map, List.length_cons]; omega
      · intro r hr
        rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
        obtain ⟨hl1, hl2, hp1, hp2⟩ := hrprop r₀ hr₀
        refine ⟨hl1, by simp [hl2], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨ha, hb, hT⟩ := hp1 x hx
          exact ⟨ha.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩,
            hb.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩, hT⟩
        · rcases List.mem_cons.mp hx with hxd | hx
          · rw [hxd]
            exact ⟨Or.inr ⟨d, by simp, rfl⟩, hsup_d.trans (Finset.subset_insert j S)⟩
          · obtain ⟨hw, hT⟩ := hp2 x hx
            exact ⟨hw.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩, hT⟩
      · intro u
        simp only [List.map_cons, List.prod_cons, hreq u, mul_add, List.map_map]
        congr 1
        rw [list_sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun r _ ↦ ?_
        simp only [Function.comp_def, List.map_cons, List.prod_cons]; ring
    · let d' : InvDiagEntry N :=
        { T := insert j d.T, w := d.w
          hw := fun hm ↦ (Finset.mem_insert.mp hm).elim hlow_d d.hw }
      let e₁ : OffEntry N := { T := d.T, a := d.w, b := j, hab := hlow_d, ha := d.hw, hb := hj }
      let e₂ : OffEntry N :=
        { T := d.T, a := j, b := d.w, hab := hlow_d.symm, ha := hj, hb := d.hw }
      let dj : InvDiagEntry N := { T := d.T, w := j, hw := hj }
      refine ⟨d' :: rest', ([e₁, e₂], d :: dj :: d' :: rest) :: rems_r.map fun r ↦ (r.1, d' :: r.2),
        by simp [hlen_r], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlow_d, Finset.insert_subset_insert j hsup_d, Finset.mem_insert_self j d.T⟩
        · exact hprop_r x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨d, by simp, rfl⟩
        · obtain ⟨d₀, hd₀, h1⟩ := horig_r x hx
          exact ⟨d₀, by simp [hd₀], h1⟩
      · simp only [List.length_cons, List.length_map]; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨rfl, by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Or.inr ⟨d, by simp, rfl⟩, Or.inl rfl, hsup_d⟩
            · rcases List.mem_singleton.mp hx with rfl
              exact ⟨Or.inl rfl, Or.inr ⟨d, by simp, rfl⟩, hsup_d⟩
          · rcases List.mem_cons.mp hx with hxd | hx
            · rw [hxd]
              exact ⟨Or.inr ⟨d, by simp, rfl⟩, hsup_d.trans (Finset.subset_insert j S)⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨Or.inl rfl, hsup_d.trans (Finset.subset_insert j S)⟩
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨Or.inr ⟨d, by simp, rfl⟩, Finset.insert_subset_insert j hsup_d⟩
                · exact ⟨Or.inr ⟨x, by simp [hx], rfl⟩,
                    (hsup x (by simp [hx])).trans (Finset.subset_insert j S)⟩
        · rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
          obtain ⟨hl1, hl2, hp1, hp2⟩ := hrprop r₀ hr₀
          refine ⟨hl1, by simp [hl2], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · obtain ⟨ha, hb, hT⟩ := hp1 x hx
            exact ⟨ha.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩,
              hb.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩, hT⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨Or.inr ⟨d, by simp, rfl⟩, Finset.insert_subset_insert j hsup_d⟩
            · obtain ⟨hw, hT⟩ := hp2 x hx
              exact ⟨hw.imp_right fun ⟨d₀, hd₀, h⟩ ↦ ⟨d₀, by simp [hd₀], h⟩, hT⟩
      · intro u
        have hupd : d.eval z u =
            d'.eval z u + (-1 : ℂ) * (e₁.eval z u * e₂.eval z u) *
              (d.eval z u * dj.eval z u * d'.eval z u) := by
          have h := inv_minorResolvent_self_sub_insert (isHermitian_upperMatrix u) d.T hz d.hw hj
            hlow_d
          dsimp only [OffEntry.eval, InvDiagEntry.eval, d', e₁, e₂, dj]
          linear_combination h
        have htail : d'.eval z u *
            (rems_r.map fun r ↦
              (-1 : ℂ) * (r.1.map fun x ↦ x.eval z u).prod *
                (r.2.map fun x ↦ x.eval z u).prod).sum =
            ((rems_r.map fun r ↦ (r.1, d' :: r.2)).map fun r ↦
              (-1 : ℂ) * (r.1.map fun x ↦ x.eval z u).prod *
                (r.2.map fun x ↦ x.eval z u).prod).sum := by
          rw [list_sum_map_mul_left, List.map_map]
          congr 1; refine List.map_congr_left fun r _ ↦ ?_
          simp only [Function.comp_def, List.map_cons, List.prod_cons]; ring
        simp only [List.map_cons, List.prod_cons, List.sum_cons, List.map_nil, List.prod_nil,
          mul_one]
        calc d.eval z u * (rest.map fun x ↦ x.eval z u).prod
            = (d'.eval z u + (-1 : ℂ) * (e₁.eval z u * e₂.eval z u) *
                (d.eval z u * dj.eval z u * d'.eval z u)) *
                (rest.map fun x ↦ x.eval z u).prod := congrArg (· * _) hupd
          _ = d'.eval z u * (rest.map fun x ↦ x.eval z u).prod +
                (-1 : ℂ) * (e₁.eval z u * e₂.eval z u) *
                  (d.eval z u * dj.eval z u * d'.eval z u) *
                  (rest.map fun x ↦ x.eval z u).prod := by ring
          _ = d'.eval z u * ((rest'.map fun x ↦ x.eval z u).prod +
                (rems_r.map fun r ↦
                  (-1 : ℂ) * (r.1.map fun x ↦ x.eval z u).prod *
                    (r.2.map fun x ↦ x.eval z u).prod).sum) +
                (-1 : ℂ) * (e₁.eval z u * e₂.eval z u) *
                  (d.eval z u * dj.eval z u * d'.eval z u) *
                  (rest.map fun x ↦ x.eval z u).prod := by rw [hreq u]
          _ = d'.eval z u * (rest'.map fun x ↦ x.eval z u).prod +
                ((-1 : ℂ) * (e₁.eval z u * e₂.eval z u) *
                  (d.eval z u * (dj.eval z u *
                    (d'.eval z u * (rest.map fun x ↦ x.eval z u).prod))) +
                  ((rems_r.map fun r ↦ (r.1, d' :: r.2)).map fun r ↦
                    (-1 : ℂ) * (r.1.map fun x ↦ x.eval z u).prod *
                      (r.2.map fun x ↦ x.eval z u).prod).sum) := by
              rw [mul_add, htail]; ring

/-- Full structural expansion of a single `FluctFactor N k` at a vertex `j ∉ insert k S`. -/
theorem exists_expandFactor {k j : Fin N} {S : Finset (Fin N)} {z : ℂ} (hz : z.im ≠ 0)
    (hjS : j ∉ insert k S) (M : FluctFactor N k)
    (hsup : M.SuperscriptSub S) (hlow : M.LowersSub S) :
    ∃ (M' : FluctFactor N k) (rems : List (FluctFactor N k)),
      M'.exp = M.exp ∧
      M'.HasSuper j ∧
      M'.SuperscriptSub (insert j S) ∧
      M'.LowersSub S ∧
      rems.length ≤ 3 * M.exp ∧
      (∀ R ∈ rems,
        M.exp + 1 ≤ R.exp ∧ R.exp ≤ M.exp + 2 ∧
        R.SuperscriptSub (insert j S) ∧
        R.LowersSub (insert j S)) ∧
      ∀ u : IsoUIdx N → ℂ,
        M.rawEval z u = M'.rawEval z u + (rems.map fun R ↦ R.rawEval z u).sum := by
  have hjk : k ≠ j := fun h ↦ hjS (h ▸ Finset.mem_insert_self k S)
  cases M with
  | base T hk =>
    by_cases hjT : j ∈ T
    · refine ⟨.base T hk, [], rfl, hjT, hsup.trans (Finset.subset_insert j S), trivial,
        by simp, by simp, fun _ ↦ by simp⟩
    · let hk' : k ∉ insert j T := fun hm ↦ (Finset.mem_insert.mp hm).elim hjk hk
      let e₁ : OffEntry N := { T := T, a := k, b := j, hab := hjk, ha := hk, hb := hjT }
      let e₂ : OffEntry N := { T := T, a := j, b := k, hab := hjk.symm, ha := hjT, hb := hk }
      let dk : InvDiagEntry N := { T := T, w := k, hw := hk }
      let dj : InvDiagEntry N := { T := T, w := j, hw := hjT }
      let dk' : InvDiagEntry N := { T := insert j T, w := k, hw := hk' }
      let R : FluctFactor N k := .prod (-1) [e₁, e₂] [dk, dj, dk'] (Or.inr rfl) le_rfl (by simp)
      refine ⟨.base (insert j T) hk', [R], rfl, Finset.mem_insert_self j T,
        Finset.insert_subset_insert j hsup, trivial, by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_singleton.mp hx with rfl
        have hk_mem : k ∈ insert k (insert j S) := Finset.mem_insert_self _ _
        have hj_mem : j ∈ insert k (insert j S) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        refine ⟨by simp [R], by simp [R], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hsup.trans (Finset.subset_insert j S)
          · rcases List.mem_singleton.mp he with rfl
            exact hsup.trans (Finset.subset_insert j S)
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hsup.trans (Finset.subset_insert j S)
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact hsup.trans (Finset.subset_insert j S)
            · rcases List.mem_singleton.mp hd with rfl
              exact Finset.insert_subset_insert j hsup
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨hk_mem, hj_mem⟩
          · rcases List.mem_singleton.mp he with rfl
            exact ⟨hj_mem, hk_mem⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hk_mem
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact hj_mem
            · rcases List.mem_singleton.mp hd with rfl; exact hk_mem
      · intro u
        have h := inv_minorResolvent_self_sub_insert (isHermitian_upperMatrix u) T hz hk hjT hjk
        simp only [FluctFactor.rawEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, List.prod_cons, List.prod_nil, mul_one, R, OffEntry.eval, InvDiagEntry.eval,
          e₁, e₂, dk, dj, dk', Int.cast_neg, Int.cast_one]
        linear_combination h
  | prod s off inv hsign hoff hinv =>
    have hlow_off : ∀ e ∈ off, e.a ≠ j ∧ e.b ≠ j := fun e he ↦
      ⟨fun h ↦ hjS (h ▸ (hlow.1 e he).1), fun h ↦ hjS (h ▸ (hlow.1 e he).2)⟩
    have hlow_inv : ∀ d ∈ inv, d.w ≠ j := fun d hd h ↦ hjS (h ▸ hlow.2 d hd)
    obtain ⟨off', rems_o, hlen_o, hprop_o, horig_o, hrolen, hroprop, hroeq⟩ :=
      exists_expandOffList hz off hlow_off hsup.1
    obtain ⟨inv', rems_i, hlen_i, hprop_i, horig_i, hrilen, hriprop, hrieq⟩ :=
      exists_expandInvDiagList hz inv hlow_inv hsup.2
    let M' : FluctFactor N k :=
      .prod s off' inv' hsign (by omega) (by omega)
    let rems1 : List (FluctFactor N k) :=
      rems_o.attach.map fun ⟨r, hr⟩ ↦
        have h1 := (hroprop r hr).1
        have h2 := (hroprop r hr).2.1
        .prod s r.1 (r.2 ++ inv) hsign (by omega) (by simp only [List.length_append]; omega)
    let hneg_sign : -s = 1 ∨ -s = -1 := hsign.elim (fun h ↦ Or.inr (by omega))
      (fun h ↦ Or.inl (by omega))
    let rems2 : List (FluctFactor N k) :=
      rems_i.attach.map fun ⟨r, hr⟩ ↦
        have h1 := (hriprop r hr).1
        have h2 := (hriprop r hr).2.1
        .prod (-s) (off' ++ r.1) r.2 hneg_sign (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega)
    have hsub_low : insert k S ⊆ insert k (insert j S) :=
      Finset.insert_subset_insert k (Finset.subset_insert j S)
    have hj_low : j ∈ insert k (insert j S) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self j S)
    refine ⟨M', rems1 ++ rems2, hlen_o, ⟨fun e he ↦ (hprop_o e he).2.2.2,
      fun d hd ↦ (hprop_i d hd).2.2⟩,
      ⟨fun e he ↦ (hprop_o e he).2.2.1, fun d hd ↦ (hprop_i d hd).2.1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e₀, he₀, ha, hb⟩ := horig_o e he
      exact ⟨ha ▸ (hlow.1 e₀ he₀).1, hb ▸ (hlow.1 e₀ he₀).2⟩
    · intro d hd
      obtain ⟨d₀, hd₀, hw⟩ := horig_i d hd
      exact hw ▸ hlow.2 d₀ hd₀
    · simp only [List.length_append, List.length_map, List.length_attach, rems1, rems2,
        FluctFactor.exp]
      omega
    · intro R hR
      rcases List.mem_append.mp hR with hR | hR
      · rcases List.mem_map.mp hR with ⟨⟨r, hr⟩, _, rfl⟩
        obtain ⟨hl1, hl2, hp1, hp2⟩ := hroprop r hr
        refine ⟨by simp [hl1], by simp [hl1], ⟨fun e he ↦ (hp1 e he).2.2, fun d hd ↦ ?_⟩,
          ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩⟩
        · rcases List.mem_append.mp hd with hd | hd
          · exact (hp2 d hd).2.trans (Finset.subset_insert j S)
          · exact (hsup.2 d hd).trans (Finset.subset_insert j S)
        · obtain ⟨ha, hb, _⟩ := hp1 e he
          refine ⟨ha.elim (fun h ↦ h ▸ hj_low) fun ⟨e₀, he₀, h⟩ ↦
              h.elim (fun h ↦ h ▸ hsub_low (hlow.1 e₀ he₀).1)
                (fun h ↦ h ▸ hsub_low (hlow.1 e₀ he₀).2),
            hb.elim (fun h ↦ h ▸ hj_low) fun ⟨e₀, he₀, h⟩ ↦
              h.elim (fun h ↦ h ▸ hsub_low (hlow.1 e₀ he₀).1)
                (fun h ↦ h ▸ hsub_low (hlow.1 e₀ he₀).2)⟩
        · rcases List.mem_append.mp hd with hd | hd
          · exact (hp2 d hd).1 ▸ hj_low
          · exact hsub_low (hlow.2 d hd)
      · rcases List.mem_map.mp hR with ⟨⟨r, hr⟩, _, rfl⟩
        obtain ⟨hl1, hl2, hp1, hp2⟩ := hriprop r hr
        refine ⟨by simp [hlen_o, hl1], by simp [hlen_o, hl1],
          ⟨fun e he ↦ ?_, fun d hd ↦ (hp2 d hd).2⟩,
          ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩⟩
        · rcases List.mem_append.mp he with he | he
          · exact (hprop_o e he).2.2.1
          · exact (hp1 e he).2.2.trans (Finset.subset_insert j S)
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨e₀, he₀, ha, hb⟩ := horig_o e he
            exact ⟨ha ▸ hsub_low (hlow.1 e₀ he₀).1, hb ▸ hsub_low (hlow.1 e₀ he₀).2⟩
          · obtain ⟨ha, hb, _⟩ := hp1 e he
            exact ⟨ha.elim (fun h ↦ h ▸ hj_low) fun ⟨d₀, hd₀, h⟩ ↦ h ▸ hsub_low (hlow.2 d₀ hd₀),
              hb.elim (fun h ↦ h ▸ hj_low) fun ⟨d₀, hd₀, h⟩ ↦ h ▸ hsub_low (hlow.2 d₀ hd₀)⟩
        · exact (hp2 d hd).1.elim (fun h ↦ h ▸ hj_low)
            fun ⟨d₀, hd₀, h⟩ ↦ h ▸ hsub_low (hlow.2 d₀ hd₀)
    · intro u
      have hs1 : (rems1.map fun R ↦ R.rawEval z u).sum =
          (s : ℂ) * (rems_o.map fun r ↦
            (r.1.map fun e ↦ e.eval z u).prod * (r.2.map fun d ↦ d.eval z u).prod).sum *
              (inv.map fun d ↦ d.eval z u).prod := by
        rw [list_sum_map_mul_left, list_sum_map_mul_right]
        dsimp only [rems1]
        rw [List.map_map]
        congr 1
        refine List.ext_get (by simp) fun n h1 h2 ↦ ?_
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_attach, Function.comp_def,
          FluctFactor.rawEval, List.map_append, List.prod_append]; ring
      have hs2 : (rems2.map fun R ↦ R.rawEval z u).sum =
          (s : ℂ) * (off'.map fun e ↦ e.eval z u).prod *
            (rems_i.map fun r ↦
              (-1 : ℂ) * (r.1.map fun e ↦ e.eval z u).prod *
                (r.2.map fun d ↦ d.eval z u).prod).sum := by
        rw [list_sum_map_mul_left]
        dsimp only [rems2]
        rw [List.map_map]
        congr 1
        refine List.ext_get (by simp) fun n h1 h2 ↦ ?_
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_attach, Function.comp_def,
          FluctFactor.rawEval, List.map_append, List.prod_append, Int.cast_neg]; ring
      rw [List.map_append, List.sum_append]
      change (s : ℂ) * (off.map fun e ↦ e.eval z u).prod * (inv.map fun d ↦ d.eval z u).prod =
        (s : ℂ) * (off'.map fun e ↦ e.eval z u).prod * (inv'.map fun d ↦ d.eval z u).prod +
          ((rems1.map fun R ↦ R.rawEval z u).sum + (rems2.map fun R ↦ R.rawEval z u).sum)
      calc (s : ℂ) * (off.map fun e ↦ e.eval z u).prod * (inv.map fun d ↦ d.eval z u).prod
          = (s : ℂ) * ((off'.map fun e ↦ e.eval z u).prod +
              (rems_o.map fun r ↦
                (r.1.map fun e ↦ e.eval z u).prod * (r.2.map fun d ↦ d.eval z u).prod).sum) *
              (inv.map fun d ↦ d.eval z u).prod := by rw [hroeq u]
        _ = (s : ℂ) * (off'.map fun e ↦ e.eval z u).prod * (inv.map fun d ↦ d.eval z u).prod +
              (rems1.map fun R ↦ R.rawEval z u).sum := by rw [hs1]; ring
        _ = (s : ℂ) * (off'.map fun e ↦ e.eval z u).prod *
              ((inv'.map fun d ↦ d.eval z u).prod +
                (rems_i.map fun r ↦
                  (-1 : ℂ) * (r.1.map fun e ↦ e.eval z u).prod *
                    (r.2.map fun d ↦ d.eval z u).prod).sum) +
              (rems1.map fun R ↦ R.rawEval z u).sum := by rw [hrieq u]
        _ = (s : ℂ) * (off'.map fun e ↦ e.eval z u).prod * (inv'.map fun d ↦ d.eval z u).prod +
              ((rems1.map fun R ↦ R.rawEval z u).sum + (rems2.map fun R ↦ R.rawEval z u).sum) := by
            rw [hs2]; ring

/-- Terminal decomposition of `(G^{(T)}_{k k})⁻¹` into `(G^{(∅)}_{k k})⁻¹` plus at most `T.card`
`prod` factors of `exp = 2` and `invCount = 3` whose superscripts are subsets of `T`. -/
theorem exists_base_decomp {k : Fin N} {z : ℂ} (hz : z.im ≠ 0)
    (T : Finset (Fin N)) (hk : k ∉ T) :
    ∃ rems : List (FluctFactor N k),
      rems.length ≤ T.card ∧
      (∀ R ∈ rems, R.exp = 2 ∧ R.invCount = 3 ∧ R.SuperscriptSub T) ∧
      ∀ u : IsoUIdx N → ℂ,
        (minorResolvent (upperMatrix u) T z k k)⁻¹ =
          (minorResolvent (upperMatrix u) ∅ z k k)⁻¹ +
            (rems.map fun R ↦ R.rawEval z u).sum := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | @insert j S hj ih =>
    have hkj : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_insert_self j S)
    have hkS : k ∉ S := fun h ↦ hk (Finset.mem_insert_of_mem h)
    obtain ⟨rems_S, hlen_S, hprop_S, heq_S⟩ := ih hkS
    let e₁ : OffEntry N := { T := S, a := k, b := j, hab := hkj, ha := hkS, hb := hj }
    let e₂ : OffEntry N := { T := S, a := j, b := k, hab := hkj.symm, ha := hj, hb := hkS }
    let dk : InvDiagEntry N := { T := S, w := k, hw := hkS }
    let dj : InvDiagEntry N := { T := S, w := j, hw := hj }
    let dk' : InvDiagEntry N := { T := insert j S, w := k, hw := hk }
    let R0 : FluctFactor N k := .prod 1 [e₁, e₂] [dk, dj, dk'] (Or.inl rfl) le_rfl (by simp)
    refine ⟨R0 :: rems_S, by rw [Finset.card_insert_of_notMem hj]; simp; omega, ?_, ?_⟩
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · refine ⟨rfl, rfl, ⟨?_, ?_⟩⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Finset.subset_insert j S
          · rcases List.mem_singleton.mp he with rfl; exact Finset.subset_insert j S
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Finset.subset_insert j S
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact Finset.subset_insert j S
            · rcases List.mem_singleton.mp hd with rfl; exact subset_rfl
      · obtain ⟨h1, h2, h3⟩ := hprop_S R hR
        exact ⟨h1, h2, h3.mono (Finset.subset_insert j S)⟩
    · intro u
      have h := inv_minorResolvent_self_sub_insert (isHermitian_upperMatrix u) S hz hkS hj hkj
      have hR0 : R0.rawEval z u =
          (minorResolvent (upperMatrix u) S z k j * minorResolvent (upperMatrix u) S z j k) *
            ((minorResolvent (upperMatrix u) S z k k)⁻¹ *
              (minorResolvent (upperMatrix u) S z j j)⁻¹ *
              (minorResolvent (upperMatrix u) (insert j S) z k k)⁻¹) := by
        simp only [R0, FluctFactor.rawEval, List.map_cons, List.prod_cons, List.map_nil,
          List.prod_nil, mul_one, OffEntry.eval, InvDiagEntry.eval, e₁, e₂, dk, dj, dk',
          Int.cast_one, one_mul]
        ring
      rw [List.map_cons, List.sum_cons, hR0]
      linear_combination heq_S u - h

end StructuralExpansion

/-! ### Section 3: Good-event bounds and uniform `L^(4p)` / `L^(2p)` factor estimates -/

section AnalyticFactorBounds

variable {N : ℕ}

/-- Measurable good event on the upper-triangular product space `IsoUIdx N → ℂ` for fluctuation
averaging with radial scale `r ≥ 1`: lower bound `c_lo / r` on `‖G_{ii}‖`, upper bound
`Φ / r ^ 2` on `‖G_{ij}‖` (`i ≠ j`), and upper bound `Φ` on `‖Q_i((G^{(∅)}_{ii})⁻¹)‖`. -/
def fluctGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) (r c_lo Φ : ℝ) : Set (IsoUIdx N → ℂ) :=
  {u | (∀ i : Fin N, c_lo / r ≤ ‖minorResolvent (upperMatrix u) ∅ z i i‖) ∧
       (∀ i j : Fin N, i ≠ j → ‖minorResolvent (upperMatrix u) ∅ z i j‖ ≤ Φ / r ^ 2) ∧
       (∀ i : Fin N, ‖partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
         (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u‖ ≤ Φ)}

@[simp] theorem mem_fluctGoodSet_iff {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {z : ℂ} {r c_lo Φ : ℝ} {u : IsoUIdx N → ℂ} :
    u ∈ fluctGoodSet H P z r c_lo Φ ↔
      (∀ i : Fin N, c_lo / r ≤ ‖minorResolvent (upperMatrix u) ∅ z i i‖) ∧
      (∀ i j : Fin N, i ≠ j → ‖minorResolvent (upperMatrix u) ∅ z i j‖ ≤ Φ / r ^ 2) ∧
      (∀ i : Fin N, ‖partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
        (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u‖ ≤ Φ) := by
  rfl

theorem measurableSet_fluctGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℂ) (r c_lo Φ : ℝ) :
    MeasurableSet (fluctGoodSet H P z r c_lo Φ) := by
  have h1 : MeasurableSet
      {u : IsoUIdx N → ℂ | ∀ i : Fin N, c_lo / r ≤ ‖minorResolvent (upperMatrix u) ∅ z i i‖} := by
    rw [show {u : IsoUIdx N → ℂ |
        ∀ i : Fin N, c_lo / r ≤ ‖minorResolvent (upperMatrix u) ∅ z i i‖} =
        ⋂ i : Fin N, {u | c_lo / r ≤ ‖minorResolvent (upperMatrix u) ∅ z i i‖} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_minorResolvent_upperMatrix ∅ z i i).norm
  have h2 : MeasurableSet
      {u : IsoUIdx N → ℂ |
        ∀ i j : Fin N, i ≠ j → ‖minorResolvent (upperMatrix u) ∅ z i j‖ ≤ Φ / r ^ 2} := by
    rw [show {u : IsoUIdx N → ℂ |
        ∀ i j : Fin N, i ≠ j → ‖minorResolvent (upperMatrix u) ∅ z i j‖ ≤ Φ / r ^ 2} =
        ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≠ j,
          {u | ‖minorResolvent (upperMatrix u) ∅ z i j‖ ≤ Φ / r ^ 2} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_minorResolvent_upperMatrix ∅ z i j).norm measurable_const
  have h3 : MeasurableSet
      {u : IsoUIdx N → ℂ | ∀ i : Fin N, ‖partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
        (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u‖ ≤ Φ} := by
    rw [show {u : IsoUIdx N → ℂ | ∀ i : Fin N,
        ‖partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
          (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u‖ ≤ Φ} =
        ⋂ i : Fin N, {u | ‖partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
          (fun x ↦ (minorResolvent (upperMatrix x) ∅ z i i)⁻¹) u‖ ≤ Φ} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le
        (partialFluct_stronglyMeasurable (wignerEntryMeasures H P) (upperTouchSet i)
          (measurable_minorResolvent_upperMatrix ∅ z i i).inv.stronglyMeasurable).measurable.norm
        measurable_const
  exact h1.inter (h2.inter h3)

/-- Conjugation selector for the `2p`-fold moment expansion: identity on `a < p`, complex
conjugation on `a ≥ p`. -/
def maybeConj (p : ℕ) (a : Fin (2 * p)) (w : ℂ) : ℂ :=
  if a.val < p then w else conj w

@[simp] theorem norm_maybeConj (p : ℕ) (a : Fin (2 * p)) (w : ℂ) :
    ‖maybeConj p a w‖ = ‖w‖ := by
  dsimp only [maybeConj]; split_ifs <;> simp

theorem maybeConj_of_lt {p : ℕ} {a : Fin (2 * p)} (h : a.val < p) (w : ℂ) :
    maybeConj p a w = w := by
  simp only [maybeConj, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

theorem maybeConj_of_not_lt {p : ℕ} {a : Fin (2 * p)} (h : ¬ a.val < p) (w : ℂ) :
    maybeConj p a w = star w := by
  simp only [maybeConj, ite_eq_right_iff, Complex.star_def]; exact fun hp ↦ absurd hp h

theorem maybeConj_add (p : ℕ) (a : Fin (2 * p)) (x y : ℂ) :
    maybeConj p a (x + y) = maybeConj p a x + maybeConj p a y := by
  dsimp only [maybeConj]; split_ifs <;> simp

theorem maybeConj_zero (p : ℕ) (a : Fin (2 * p)) : maybeConj p a 0 = 0 := by
  dsimp only [maybeConj]; split_ifs <;> simp

theorem maybeConj_list_sum (p : ℕ) (a : Fin (2 * p)) (l : List ℂ) :
    maybeConj p a l.sum = (l.map (maybeConj p a)).sum := by
  induction l with
  | nil => simp [maybeConj_zero]
  | cons x rest ih => simp [maybeConj_add, ih]

theorem measurable_maybeConj (p : ℕ) (a : Fin (2 * p)) : Measurable (maybeConj p a) := by
  by_cases h : a.val < p
  · have heq : maybeConj p a = id := funext (maybeConj_of_lt h)
    rw [heq]; exact measurable_id
  · have heq : maybeConj p a = star := funext (maybeConj_of_not_lt h)
    rw [heq]; exact Complex.continuous_conj.measurable

theorem IndepOf.maybeConj {ι : Type*} [DecidableEq ι] {S : Finset ι} (p : ℕ) (a : Fin (2 * p))
    {f : (ι → ℂ) → ℂ} (hf : IndepOf S f) :
    IndepOf S (fun u ↦ _root_.ProbabilityTheory.maybeConj p a (f u)) := by
  by_cases h : a.val < p
  · have heq : (fun u ↦ _root_.ProbabilityTheory.maybeConj p a (f u)) = f :=
      funext fun u ↦ maybeConj_of_lt h (f u)
    rw [heq]; exact hf
  · have heq : (fun u ↦ _root_.ProbabilityTheory.maybeConj p a (f u)) = fun u ↦ star (f u) :=
      funext fun u ↦ maybeConj_of_not_lt h (f u)
    rw [heq]; exact hf.conj

theorem maybeConj_partialFluct {ι : Type*} [DecidableEq ι] (ν : ι → Measure ℂ) (S : Finset ι)
    (p : ℕ) (a : Fin (2 * p)) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) :
    maybeConj p a (partialFluct ν S f u) = partialFluct ν S (fun x ↦ maybeConj p a (f x)) u := by
  by_cases h : a.val < p
  · simp_rw [maybeConj_of_lt h]
  · simp_rw [maybeConj_of_not_lt h]
    exact (partialFluct_conj ν S f u).symm

/-- Evaluated factor `maybeConj p a (Q_{i a}(M.rawEval z))` for slot `a : Fin (2 * p)`. -/
def factorEval {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) {p : ℕ} {i : Fin (2 * p) → Fin N} (a : Fin (2 * p))
    (M : FluctFactor N (i a)) (u : IsoUIdx N → ℂ) : ℂ :=
  maybeConj p a (partialFluct (wignerEntryMeasures H P) (upperTouchSet (i a)) (M.rawEval z) u)

theorem factorEval_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) {p : ℕ} {i : Fin (2 * p) → Fin N} (a : Fin (2 * p))
    (M : FluctFactor N (i a)) (u : IsoUIdx N → ℂ) :
    factorEval H P z a M u =
      maybeConj p a
        (partialFluct (wignerEntryMeasures H P) (upperTouchSet (i a)) (M.rawEval z) u) := by
  rfl

theorem measurable_factorEval {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℂ) {p : ℕ} {i : Fin (2 * p) → Fin N} (a : Fin (2 * p)) (M : FluctFactor N (i a)) :
    Measurable (factorEval H P z a M) :=
  (measurable_maybeConj p a).comp
    (partialFluct_stronglyMeasurable (wignerEntryMeasures H P) (upperTouchSet (i a))
      (M.measurable_rawEval z).stronglyMeasurable).measurable

theorem indepOf_factorEval {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) {p : ℕ} {i : Fin (2 * p) → Fin N} (a : Fin (2 * p)) {j : Fin N}
    {M : FluctFactor N (i a)} (hM : M.HasSuper j) :
    IndepOf (upperTouchSet j) (factorEval H P z a M) :=
  (indepOf_partialFluct (wignerEntryMeasures H P) (upperTouchSet (i a)) (upperTouchSet j)
    (M.indepOf_rawEval z hM)).maybeConj p a

theorem partialFluct_list_sum_ae {ι : Type*} [DecidableEq ι] [Fintype ι]
    (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι)
    (fs : List ((ι → ℂ) → ℂ)) (hfs : ∀ f ∈ fs, Integrable f (Measure.pi ν)) :
    partialFluct ν S (fun u ↦ (fs.map fun f ↦ f u).sum) =ᵐ[Measure.pi ν]
      fun u ↦ (fs.map fun f ↦ partialFluct ν S f u).sum := by
  have hint_sum : ∀ l : List ((ι → ℂ) → ℂ), (∀ g ∈ l, Integrable g (Measure.pi ν)) →
      Integrable (fun u ↦ (l.map fun g ↦ g u).sum) (Measure.pi ν) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons g rs ihr =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      exact (hl g (by simp)).add (ihr fun x hx ↦ hl x (by simp [hx]))
  induction fs with
  | nil =>
    refine .of_forall fun u ↦ ?_
    exact partialFluct_of_indepOf ν (indepOf_const S 0) u
  | cons f rest ih =>
    have hf : Integrable f (Measure.pi ν) := hfs f (by simp)
    have hrest : ∀ g ∈ rest, Integrable g (Measure.pi ν) := fun g hg ↦ hfs g (by simp [hg])
    have hadd := partialFluct_add_ae ν S hf (hint_sum rest hrest)
    filter_upwards [hadd, ih hrest] with u hu1 hu2
    simp only [List.map_cons, List.sum_cons]
    exact hu1.trans (by rw [hu2])

theorem integral_list_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (fs : List (α → ℂ)) (hfs : ∀ f ∈ fs, Integrable f μ) :
    Integrable (fun u ↦ (fs.map fun f ↦ f u).sum) μ ∧
      ∫ u, (fs.map fun f ↦ f u).sum ∂μ = (fs.map fun f ↦ ∫ u, f u ∂μ).sum := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hf := hfs f (by simp)
    obtain ⟨hr_int, hr_eq⟩ := ih fun g hg ↦ hfs g (by simp [hg])
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hf.add hr_int, (integral_add hf hr_int).trans (by rw [hr_eq])⟩

private lemma list_prod_norm_le {α : Type*} (l : List α) (f : α → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ l, ‖f x‖ ≤ C) : ‖(l.map f).prod‖ ≤ C ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    exact mul_le_mul (hf a (by simp)) (ih fun x hx ↦ hf x (by simp [hx]))
      (norm_nonneg _) hC

theorem rawEval_L4p_bound {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {k : Fin N} (M : FluctFactor N k) (hexp : M.exp ≤ 2 * p + 2) :
    let μ := Measure.pi (wignerEntryMeasures H P)
    let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
    let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
    Integrable (fun u ↦ ‖M.rawEval z u‖ ^ (4 * p)) μ ∧
      ∫ u, ‖M.rawEval z u‖ ^ (4 * p) ∂μ ≤ M_raw ^ (4 * p) := by
  intro μ M_inv M_raw
  have hM_inv_ge1 : 1 ≤ M_inv := by
    have h1 : 0 ≤ ‖z‖ := norm_nonneg z
    have h2 : 0 ≤ ((N : ℝ) / |z.im|) * K ^ 2 := by positivity
    dsimp only [M_inv]; linarith
  have hmax1 : 1 ≤ max (1 : ℝ) |z.im|⁻¹ := le_max_left _ _
  have hmax2 : 1 ≤ max (1 : ℝ) M_inv := le_max_left _ _
  have hMinv_le_max : M_inv ≤ max 1 M_inv := le_max_right _ _
  have hinv_bd (T : Finset (Fin N)) (w : Fin N) (hw : w ∉ T) (q : ℕ) (hq1 : 1 ≤ q)
      (hq2 : q ≤ 4 * p * (4 * p + 3)) :
      Integrable (fun u ↦ ‖(minorResolvent (upperMatrix u) T z w w)⁻¹‖ ^ q) μ ∧
        ∫ u, ‖(minorResolvent (upperMatrix u) T z w w)⁻¹‖ ^ q ∂μ ≤ M_inv ^ q := by
    have h2q : 2 * q ≤ 8 * p * (4 * p + 3) := by
      calc 2 * q ≤ 2 * (4 * p * (4 * p + 3)) := Nat.mul_le_mul_left 2 hq2
        _ = 8 * p * (4 * p + 3) := by ring
    exact integral_norm_pow_inv_minorResolvent_le hW hN hK hq1
      (fun a b ↦ (hLp a b).mono_exponent (by exact_mod_cast h2q))
      (fun a b m hm1 hm2 ↦ hmom a b m hm1 (hm2.trans h2q)) T hz hw
  cases M with
  | base T hk =>
    obtain ⟨hint, hbd⟩ := hinv_bd T k hk (4 * p) (by omega) (by nlinarith)
    refine ⟨hint, hbd.trans (pow_le_pow_left₀ (by linarith) ?_ (4 * p))⟩
    have h1 : (1 : ℝ) ≤ (max 1 |z.im|⁻¹) ^ (2 * p + 2) := one_le_pow₀ hmax1
    have h2 : M_inv ≤ (max 1 M_inv) ^ (4 * p + 3) :=
      hMinv_le_max.trans (le_self_pow₀ hmax2 (by omega))
    dsimp only [M_raw]; nlinarith
  | prod s off inv hsign hoff hinv =>
    simp only [FluctFactor.exp] at hexp
    have hinv_len : inv.length ≤ 4 * p + 3 := by omega
    have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hsign with rfl | rfl <;> simp
    have hoff_bd (u : IsoUIdx N → ℂ) :
        ‖(off.map fun e ↦ e.eval z u).prod‖ ≤ (max 1 |z.im|⁻¹) ^ (2 * p + 2) := by
      refine (list_prod_norm_le off (fun e ↦ e.eval z u) (C := max 1 |z.im|⁻¹) (by positivity)
        fun e _ ↦ ?_).trans ?_
      · exact (norm_minorResolvent_apply_le (isHermitian_upperMatrix u) e.T hz e.a e.b).trans
          (le_max_right _ _)
      · exact pow_le_pow_right₀ hmax1 hexp
    have hinv_prod : Integrable (fun u ↦ ‖(inv.map fun d ↦ d.eval z u).prod‖ ^ (4 * p)) μ ∧
        ∫ u, ‖(inv.map fun d ↦ d.eval z u).prod‖ ^ (4 * p) ∂μ ≤
          ((max 1 M_inv) ^ (4 * p + 3)) ^ (4 * p) := by
      set m := inv.length
      by_cases hm0 : m = 0
      · have hnil : inv = [] := List.eq_nil_of_length_eq_zero hm0
        subst hnil
        simp only [List.map_nil, List.prod_nil, norm_one, one_pow, integrable_const, integral_const,
          probReal_univ, one_smul, true_and]
        exact one_le_pow₀ (one_le_pow₀ hmax2)
      · have hm1 : 1 ≤ m := by omega
        let f : Fin m → (IsoUIdx N → ℂ) → ℂ := fun idx u ↦
          (((‖(inv.get idx).eval z u‖ ^ (4 * p) : ℝ) : ℂ))
        let B : Fin m → ℝ := fun _ ↦ M_inv ^ (4 * p)
        have hholder := integral_prod_norm_le_prod_bound (μ := μ) hm1
          (f := f) (B := B) (fun _ ↦ by positivity)
          (fun idx ↦ (Complex.continuous_ofReal.comp (continuous_norm.pow (4 * p))).measurable.comp
            (measurable_minorResolvent_upperMatrix _ z _ _).inv |>.aestronglyMeasurable)
          (fun idx ↦ by
            have h := (hinv_bd (inv.get idx).T (inv.get idx).w (inv.get idx).hw
              (4 * p * m) (by nlinarith) (by nlinarith)).1
            convert h using 1; funext u
            dsimp only [f, InvDiagEntry.eval]
            rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul])
          (fun idx ↦ by
            have h := (hinv_bd (inv.get idx).T (inv.get idx).w (inv.get idx).hw
              (4 * p * m) (by nlinarith) (by nlinarith)).2
            have heq : (fun u ↦ ‖f idx u‖ ^ m) =
                fun u ↦ ‖(inv.get idx).eval z u‖ ^ (4 * p * m) := by
              funext u
              dsimp only [f]
              rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul]
            rw [heq]; dsimp only [B]; rw [← pow_mul]; exact h)
        have hprod_eq (u : IsoUIdx N → ℂ) :
            ‖(inv.map fun d ↦ d.eval z u).prod‖ ^ (4 * p) = ‖∏ idx : Fin m, f idx u‖ := by
          have hl : (inv.map fun d ↦ d.eval z u).prod = ∏ idx : Fin m, (inv.get idx).eval z u := by
            rw [← List.prod_ofFn]
            congr 1; exact List.ext_get (by simp [m]) (by simp)
          rw [hl, norm_prod, ← Finset.prod_pow, norm_prod]
          refine Finset.prod_congr rfl fun idx _ ↦ ?_
          dsimp only [f]
          rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        simp_rw [hprod_eq]
        refine ⟨hholder.1.norm, ?_⟩
        have hre : ∫ u, ‖∏ idx : Fin m, f idx u‖ ∂μ = ‖∫ u, (∏ idx : Fin m, f idx u) ∂μ‖ := by
          have hof : (fun u ↦ ∏ idx : Fin m, f idx u) =
              fun u ↦ ((‖∏ idx : Fin m, f idx u‖ : ℝ) : ℂ) := by
            funext u
            have h1 : ∏ idx : Fin m, f idx u =
                ((∏ idx : Fin m, ‖(inv.get idx).eval z u‖ ^ (4 * p) : ℝ) : ℂ) := by
              simp [f, Complex.ofReal_prod]
            rw [h1, Complex.norm_real,
              Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
          rw [hof, integral_complex_ofReal, Complex.norm_real,
            Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [hre]
        refine hholder.2.trans ?_
        simp only [B, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← pow_mul, mul_comm (4 * p) m, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by linarith) hMinv_le_max m).trans
            (pow_le_pow_right₀ hmax2 hinv_len)) (4 * p)
    have hpt (u : IsoUIdx N → ℂ) :
        ‖(FluctFactor.prod s off inv hsign hoff hinv : FluctFactor N k).rawEval z u‖ ^ (4 * p) ≤
          ((max 1 |z.im|⁻¹) ^ (2 * p + 2)) ^ (4 * p) *
            ‖(inv.map fun d ↦ d.eval z u).prod‖ ^ (4 * p) := by
      simp only [FluctFactor.rawEval, norm_mul, hs_norm, one_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hoff_bd u) (4 * p)) (pow_nonneg (norm_nonneg _) _)
    have hmeas : AEStronglyMeasurable
        (fun u ↦ ‖(FluctFactor.prod s off inv hsign hoff hinv :
          FluctFactor N k).rawEval z u‖ ^ (4 * p)) μ :=
      ((FluctFactor.measurable_rawEval z _).norm.pow_const (4 * p)).aestronglyMeasurable
    have hlhs_int := (hinv_prod.1.const_mul _).mono' hmeas (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt u)
    refine ⟨hlhs_int, (integral_mono hlhs_int (hinv_prod.1.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul]
    calc ((max 1 |z.im|⁻¹) ^ (2 * p + 2)) ^ (4 * p) *
          ∫ u, ‖(inv.map fun d ↦ d.eval z u).prod‖ ^ (4 * p) ∂μ
        ≤ ((max 1 |z.im|⁻¹) ^ (2 * p + 2)) ^ (4 * p) *
          ((max 1 M_inv) ^ (4 * p + 3)) ^ (4 * p) :=
          mul_le_mul_of_nonneg_left hinv_prod.2 (by positivity)
      _ = M_raw ^ (4 * p) := by dsimp only [M_raw]; rw [mul_pow]

private lemma norm_rawEval_prod_le_on_good {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo) (hΦ_nn : 0 ≤ Φ)
    {K_card : ℕ} (hsmall_T : (K_card : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    {S : Finset (Fin N)} (hS : S.card ≤ K_card)
    {k : Fin N} {s : ℤ} {off : List (OffEntry N)} {inv : List (InvDiagEntry N)}
    {hsign : s = 1 ∨ s = -1} {hoff : 2 ≤ off.length} {hinv : inv.length ≤ 2 * off.length - 1}
    (hsup : (FluctFactor.prod (k := k) s off inv hsign hoff hinv).SuperscriptSub S)
    {u : IsoUIdx N → ℂ} (hu : u ∈ fluctGoodSet H P z r c_lo Φ) :
    ‖(FluctFactor.prod (k := k) s off inv hsign hoff hinv).rawEval z u‖ ≤
      (2 * Φ) ^ off.length * (max 1 (2 / c_lo)) ^ inv.length := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set c_lo' : ℝ := c_lo / r
  set Φ' : ℝ := Φ / r ^ 2
  have hc_lo' : 0 < c_lo' := div_pos hc_lo hr_pos
  have hΦ'_nn : 0 ≤ Φ' := div_nonneg hΦ_nn (sq_nonneg r)
  have hcard_bd (T : Finset (Fin N)) (hTS : T ⊆ S) :
      (T.card : ℝ) * (8 * Φ' ^ 2 / c_lo') ≤ min (c_lo' / 2) Φ' := by
    have hle : (T.card : ℝ) ≤ (K_card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hTS).trans hS
    have hbase : (T.card : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ :=
      (mul_le_mul_of_nonneg_right hle (by positivity)).trans hsmall_T
    have heq : (T.card : ℝ) * (8 * Φ' ^ 2 / c_lo') =
        ((T.card : ℝ) * (8 * Φ ^ 2 / c_lo)) / r ^ 3 := by
      dsimp only [c_lo', Φ']; field_simp [hr_pos.ne', hc_lo.ne']
    rw [heq]
    have hr3_ge_r : r ≤ r ^ 3 := le_self_pow₀ hr (by norm_num)
    have hr3_ge_r2 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
    refine le_min ?_ ?_
    · calc ((T.card : ℝ) * (8 * Φ ^ 2 / c_lo)) / r ^ 3
          ≤ (c_lo / 2) / r ^ 3 :=
            div_le_div_of_nonneg_right (hbase.trans (min_le_left _ _)) (by positivity)
        _ ≤ (c_lo / 2) / r := div_le_div_of_nonneg_left (by positivity) hr_pos hr3_ge_r
        _ = c_lo' / 2 := by dsimp only [c_lo']; ring
    · calc ((T.card : ℝ) * (8 * Φ ^ 2 / c_lo)) / r ^ 3
          ≤ Φ / r ^ 3 :=
            div_le_div_of_nonneg_right (hbase.trans (min_le_right _ _)) (by positivity)
        _ ≤ Φ / r ^ 2 := div_le_div_of_nonneg_left hΦ_nn (by positivity) hr3_ge_r2
  have hoff_each (e : OffEntry N) (he : e ∈ off) : ‖e.eval z u‖ ≤ (2 * Φ) / r ^ 2 := by
    have hdiff := minorResolvent_sub_empty_le (isHermitian_upperMatrix u) hz hc_lo' hΦ'_nn
      hu.1 hu.2.1 e.T (hcard_bd e.T (hsup.1 e he)) e.a e.b e.ha e.hb
    have hdiff2 : ‖e.eval z u - minorResolvent (upperMatrix u) ∅ z e.a e.b‖ ≤ Φ' :=
      hdiff.trans ((hcard_bd e.T (hsup.1 e he)).trans (min_le_right _ _))
    have h0 : ‖minorResolvent (upperMatrix u) ∅ z e.a e.b‖ ≤ Φ' := hu.2.1 e.a e.b e.hab
    have htri' := norm_add_le (e.eval z u - minorResolvent (upperMatrix u) ∅ z e.a e.b)
      (minorResolvent (upperMatrix u) ∅ z e.a e.b)
    rw [sub_add_cancel] at htri'
    have : 2 * Φ' = (2 * Φ) / r ^ 2 := by dsimp only [Φ']; ring
    linarith
  have hinv_each (d : InvDiagEntry N) (hd : d ∈ inv) :
      ‖d.eval z u‖ ≤ max 1 (2 / c_lo) * r := by
    have hdiff := minorResolvent_sub_empty_le (isHermitian_upperMatrix u) hz hc_lo' hΦ'_nn
      hu.1 hu.2.1 d.T (hcard_bd d.T (hsup.2 d hd)) d.w d.w d.hw d.hw
    have hdiff2 : ‖minorResolvent (upperMatrix u) d.T z d.w d.w -
        minorResolvent (upperMatrix u) ∅ z d.w d.w‖ ≤ c_lo' / 2 :=
      hdiff.trans ((hcard_bd d.T (hsup.2 d hd)).trans (min_le_left _ _))
    have h0 : c_lo' ≤ ‖minorResolvent (upperMatrix u) ∅ z d.w d.w‖ := hu.1 d.w
    have htri := norm_add_le (minorResolvent (upperMatrix u) d.T z d.w d.w)
      (minorResolvent (upperMatrix u) ∅ z d.w d.w - minorResolvent (upperMatrix u) d.T z d.w d.w)
    rw [add_sub_cancel, norm_sub_rev] at htri
    have hge : c_lo' / 2 ≤ ‖minorResolvent (upperMatrix u) d.T z d.w d.w‖ := by linarith
    dsimp only [InvDiagEntry.eval]
    rw [norm_inv]
    refine (inv_anti₀ (by positivity) hge).trans ?_
    have heq : (c_lo' / 2)⁻¹ = (2 / c_lo) * r := by
      dsimp only [c_lo']; field_simp [hr_pos.ne', hc_lo.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le
  have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hsign with rfl | rfl <;> simp
  simp only [FluctFactor.rawEval, norm_mul, hs_norm, one_mul]
  have hprod := mul_le_mul
    (list_prod_norm_le off (fun e ↦ e.eval z u) (C := (2 * Φ) / r ^ 2) (by positivity) hoff_each)
    (list_prod_norm_le inv (fun d ↦ d.eval z u) (C := max 1 (2 / c_lo) * r)
      (by positivity) hinv_each)
    (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  rw [div_pow, ← pow_mul, mul_pow (max 1 (2 / c_lo)) r]
  have hr_ratio : r ^ inv.length / r ^ (2 * off.length) ≤ 1 :=
    (div_le_one (pow_pos hr_pos _)).mpr (pow_le_pow_right₀ hr (by omega))
  calc (2 * Φ) ^ off.length / r ^ (2 * off.length) *
        ((max 1 (2 / c_lo)) ^ inv.length * r ^ inv.length)
      = ((2 * Φ) ^ off.length * (max 1 (2 / c_lo)) ^ inv.length) *
          (r ^ inv.length / r ^ (2 * off.length)) := by ring
    _ ≤ ((2 * Φ) ^ off.length * (max 1 (2 / c_lo)) ^ inv.length) * 1 :=
        mul_le_mul_of_nonneg_left hr_ratio (by positivity)
    _ = (2 * Φ) ^ off.length * (max 1 (2 / c_lo)) ^ inv.length := mul_one _

theorem factorEval_L2p_bound {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo Φ : ℝ} (hr : 1 ≤ r) (hc_lo : 0 < c_lo)
    (hΦ_pos : 0 < Φ) (hΦ_le1 : Φ ≤ 1)
    (hsmall_T : ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo) ≤ min (c_lo / 2) Φ)
    (hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z r c_lo Φ)ᶜ) ≤
        Φ ^ (2 * p * (2 * p + 2)))
    {i : Fin (2 * p) → Fin N} (a : Fin (2 * p)) {S : Finset (Fin N)} (hS : S.card ≤ 2 * p + 2)
    (M : FluctFactor N (i a)) (hexp : M.exp ≤ 2 * p + 2) (hsup : M.SuperscriptSub S) :
    let μ := Measure.pi (wignerEntryMeasures H P)
    let C_one : ℝ := 4 * (2 * p + 4) * (2 : ℝ) ^ (2 * p + 2) * (max 1 (2 / c_lo)) ^ (4 * p + 3)
    Integrable (fun u ↦ ‖factorEval H P z a M u‖ ^ (2 * p)) μ ∧
      ∫ u, ‖factorEval H P z a M u‖ ^ (2 * p) ∂μ ≤ (C_one * Φ ^ M.exp) ^ (2 * p) := by
  intro μ C_one
  set ν := wignerEntryMeasures H P
  set E := fluctGoodSet H P z r c_lo Φ
  set M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
  set M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
  set C_lo : ℝ := max 1 (2 / c_lo)
  have hE : MeasurableSet E := measurableSet_fluctGoodSet H P z r c_lo Φ
  have hClo1 : 1 ≤ C_lo := le_max_left _ _
  have hMraw_nn : 0 ≤ M_raw := by positivity
  have h2p_ge1 : 1 ≤ 2 * p := by omega
  have hΦpow_ge (e : ℕ) (he : e ≤ 2 * p + 2) :
      Φ ^ (2 * p * (2 * p + 2)) ≤ (Φ ^ e) ^ (2 * p) := by
    rw [← pow_mul, mul_comm e (2 * p)]
    exact pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 (Nat.mul_le_mul_left (2 * p) he)
  have hprod_bd (s : ℤ) (off : List (OffEntry N)) (inv : List (InvDiagEntry N))
      (hsign : s = 1 ∨ s = -1) (hoff : 2 ≤ off.length) (hinv : inv.length ≤ 2 * off.length - 1)
      (he_le : off.length ≤ 2 * p + 2)
      (hsup_p : (FluctFactor.prod (k := i a) s off inv hsign hoff hinv).SuperscriptSub S) :
      let P_f : FluctFactor N (i a) := .prod s off inv hsign hoff hinv
      Integrable (fun u ↦ ‖factorEval H P z a P_f u‖ ^ (2 * p)) μ ∧
        ∫ u, ‖factorEval H P z a P_f u‖ ^ (2 * p) ∂μ ≤
          (4 * (2 : ℝ) ^ off.length * C_lo ^ inv.length * Φ ^ off.length) ^ (2 * p) := by
    intro P_f
    set b : ℝ := (2 * Φ) ^ off.length * C_lo ^ inv.length
    have hb_ge : Φ ^ off.length ≤ b := by
      have h1 : Φ ^ off.length ≤ (2 * Φ) ^ off.length :=
        pow_le_pow_left₀ hΦ_pos.le (by linarith) _
      have h2 : 1 ≤ C_lo ^ inv.length := one_le_pow₀ hClo1
      dsimp only [b]; nlinarith [pow_nonneg hΦ_pos.le off.length]
    obtain ⟨h4p_int, h4p_bd⟩ := rawEval_L4p_bound hW hN hK hp hLp hmom hz P_f he_le
    have hsplit := integral_norm_pow_split_event (μ := μ) hE h2p_ge1 (by positivity : 0 ≤ b)
      hMraw_nn measureReal_nonneg (P_f.measurable_rawEval z).aestronglyMeasurable
      (by simpa [show 2 * (2 * p) = 4 * p by ring] using h4p_int)
      (fun u hu ↦ norm_rawEval_prod_le_on_good hz hr hc_lo hΦ_pos.le hsmall_T hS hsup_p hu)
      (by simpa [show 2 * (2 * p) = 4 * p by ring] using h4p_bd) le_rfl
    have hQ := integral_norm_pow_partialFluct_le ν (upperTouchSet (i a)) h2p_ge1
      (P_f.measurable_rawEval z).stronglyMeasurable hsplit.1
    have hnorm_eq : (fun u ↦ ‖factorEval H P z a P_f u‖ ^ (2 * p)) =
        fun u ↦ ‖partialFluct ν (upperTouchSet (i a)) (P_f.rawEval z) u‖ ^ (2 * p) := by
      funext u; rw [factorEval_def, norm_maybeConj]
    rw [hnorm_eq]
    refine ⟨hQ.1, hQ.2.trans ?_⟩
    have htail : M_raw ^ (2 * p) * Real.sqrt (μ.real Eᶜ) ≤ b ^ (2 * p) := by
      have h1 : M_raw ^ (2 * p) ≤ (2 * M_raw) ^ (2 * p) :=
        pow_le_pow_left₀ hMraw_nn (by linarith) _
      have h2 : M_raw ^ (2 * p) * Real.sqrt (μ.real Eᶜ) ≤
          (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real Eᶜ) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      exact (h2.trans hδ_small).trans ((hΦpow_ge off.length he_le).trans
        (pow_le_pow_left₀ (by positivity) hb_ge (2 * p)))
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * p) := pow_le_pow_right₀ (by norm_num) h2p_ge1
    calc (2 : ℝ) ^ (2 * p) * ∫ u, ‖P_f.rawEval z u‖ ^ (2 * p) ∂μ
        ≤ (2 : ℝ) ^ (2 * p) * (b ^ (2 * p) + M_raw ^ (2 * p) * Real.sqrt (μ.real Eᶜ)) :=
          mul_le_mul_of_nonneg_left hsplit.2 (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * p) * (2 * b ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (by linarith [htail]) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (2 * p) * b ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
      _ = (4 * (2 : ℝ) ^ off.length * C_lo ^ inv.length * Φ ^ off.length) ^ (2 * p) := by
          dsimp only [b]; rw [← mul_assoc, ← mul_pow, ← mul_pow, mul_pow 2 Φ]
          congr 1; ring
  cases M with
  | prod s off inv hsign hoff hinv =>
    simp only [FluctFactor.exp] at hexp ⊢
    obtain ⟨hint, hbd⟩ := hprod_bd s off inv hsign hoff hinv hexp hsup
    refine ⟨hint, hbd.trans (pow_le_pow_left₀ (by positivity) ?_ (2 * p))⟩
    have h1 : (2 : ℝ) ^ off.length ≤ (2 : ℝ) ^ (2 * p + 2) := pow_le_pow_right₀ (by norm_num) hexp
    have h2 : C_lo ^ inv.length ≤ C_lo ^ (4 * p + 3) :=
      pow_le_pow_right₀ hClo1 (by omega)
    have h3 : (1 : ℝ) ≤ (2 * p + 4 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hprod_le : (2 : ℝ) ^ off.length * C_lo ^ inv.length ≤
        (2 : ℝ) ^ (2 * p + 2) * C_lo ^ (4 * p + 3) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 4 * (2 : ℝ) ^ off.length * C_lo ^ inv.length ≤ C_one := by
      dsimp only [C_one]
      have hnn : 0 ≤ (2 : ℝ) ^ (2 * p + 2) * C_lo ^ (4 * p + 3) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  | base T hk =>
    simp only [FluctFactor.exp, pow_one]
    have hT_card : T.card ≤ 2 * p + 2 := (Finset.card_le_card hsup).trans hS
    obtain ⟨rems, hlen, hprop, hdecomp⟩ := exists_base_decomp hz T hk
    let M0 : FluctFactor N (i a) := .base ∅ (Finset.notMem_empty (i a))
    have hbase0_bd :
        Integrable (fun u ↦ ‖factorEval H P z a M0 u‖ ^ (2 * p)) μ ∧
        ∫ u, ‖factorEval H P z a M0 u‖ ^ (2 * p) ∂μ ≤ (2 * Φ) ^ (2 * p) := by
      obtain ⟨h4p_int, h4p_bd⟩ := rawEval_L4p_bound hW hN hK hp hLp hmom hz M0 (by simp [M0])
      have hQ4 := integral_norm_pow_partialFluct_le ν (upperTouchSet (i a)) (by omega : 1 ≤ 4 * p)
        (M0.measurable_rawEval z).stronglyMeasurable h4p_int
      have hQ4_bd : ∫ u, ‖factorEval H P z a M0 u‖ ^ (4 * p) ∂μ ≤ (2 * M_raw) ^ (4 * p) := by
        have heq : (fun u ↦ ‖factorEval H P z a M0 u‖ ^ (4 * p)) =
            fun u ↦ ‖partialFluct ν (upperTouchSet (i a)) (M0.rawEval z) u‖ ^ (4 * p) := by
          funext u; rw [factorEval_def, norm_maybeConj]
        rw [heq, mul_pow]
        exact hQ4.2.trans (mul_le_mul_of_nonneg_left h4p_bd (by positivity))
      have hQ4_int : Integrable (fun u ↦ ‖factorEval H P z a M0 u‖ ^ (2 * (2 * p))) μ := by
        convert hQ4.1 using 1; funext u
        rw [show 2 * (2 * p) = 4 * p by ring, factorEval_def, norm_maybeConj]
      have hsplit := integral_norm_pow_split_event (μ := μ) (M := 2 * M_raw) hE h2p_ge1 hΦ_pos.le
        (by positivity) measureReal_nonneg (measurable_factorEval H P z a M0).aestronglyMeasurable
        hQ4_int (fun u hu ↦ by simpa [factorEval, M0, FluctFactor.rawEval] using hu.2.2 (i a))
        (by simpa [show 2 * (2 * p) = 4 * p by ring] using hQ4_bd) le_rfl
      refine ⟨hsplit.1, hsplit.2.trans ?_⟩
      have htail : (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real Eᶜ) ≤ Φ ^ (2 * p) :=
        hδ_small.trans (by simpa [pow_one] using hΦpow_ge 1 (by omega))
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (2 * p) := pow_le_pow_right₀ (by norm_num) h2p_ge1
      calc Φ ^ (2 * p) + (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real Eᶜ)
          ≤ 2 * Φ ^ (2 * p) := by linarith [htail]
        _ ≤ (2 : ℝ) ^ (2 * p) * Φ ^ (2 * p) :=
            mul_le_mul_of_nonneg_right h2le (pow_nonneg hΦ_pos.le _)
        _ = (2 * Φ) ^ (2 * p) := (mul_pow 2 Φ (2 * p)).symm
    have hrem_int (R : FluctFactor N (i a)) (hR : R ∈ rems) : Integrable (R.rawEval z) μ := by
      have hexpR : R.exp ≤ 2 * p + 2 := by rw [(hprop R hR).1]; omega
      exact integrable_of_integrable_norm_pow (by omega : 1 ≤ 4 * p)
        (R.measurable_rawEval z).aestronglyMeasurable
        (rawEval_L4p_bound hW hN hK hp hLp hmom hz R hexpR).1
    have hbase0_raw_int : Integrable (M0.rawEval z) μ :=
      integrable_of_integrable_norm_pow (by omega : 1 ≤ 4 * p)
        (M0.measurable_rawEval z).aestronglyMeasurable
        (rawEval_L4p_bound hW hN hK hp hLp hmom hz M0 (by simp [M0])).1
    have hsum_raw_int : Integrable (fun u ↦ (rems.map fun R ↦ R.rawEval z u).sum) μ := by
      have := (integral_list_sum (rems.map fun R ↦ R.rawEval z) fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨R, hR, rfl⟩; exact hrem_int R hR).1
      simpa [List.map_map, Function.comp_def] using this
    have hae_fluct : factorEval H P z a (.base T hk) =ᵐ[μ]
        fun u ↦ factorEval H P z a M0 u +
          (rems.map fun R ↦ factorEval H P z a R u).sum := by
      have hraw_eq : (FluctFactor.base (k := i a) T hk).rawEval z =
          fun u ↦ M0.rawEval z u + (rems.map fun R ↦ R.rawEval z u).sum := funext hdecomp
      have h1 := partialFluct_add_ae ν (upperTouchSet (i a)) hbase0_raw_int hsum_raw_int
      have h2 := partialFluct_list_sum_ae ν (upperTouchSet (i a))
        (rems.map fun R ↦ R.rawEval z) fun f hf ↦ by
          rcases List.mem_map.mp hf with ⟨R, hR, rfl⟩; exact hrem_int R hR
      filter_upwards [h1, h2] with u hu1 hu2
      dsimp only [factorEval]
      rw [hraw_eq, hu1]
      simp only [List.map_map, Function.comp_def] at hu2 ⊢
      rw [hu2, maybeConj_add, maybeConj_list_sum, List.map_map]
      rfl
    let m := rems.length
    let f_sum : Fin (m + 1) → (IsoUIdx N → ℂ) → ℂ := fun idx u ↦
      if h : idx.val = 0 then factorEval H P z a M0 u
      else factorEval H P z a (rems.get ⟨idx.val - 1, by omega⟩) u
    let B_sum : Fin (m + 1) → ℝ := fun idx ↦
      if idx.val = 0 then 2 * Φ else 16 * C_lo ^ 3 * Φ
    have hrem_bd (r : Fin m) :
        Integrable (fun u ↦ ‖factorEval H P z a (rems.get r) u‖ ^ (2 * p)) μ ∧
          ∫ u, ‖factorEval H P z a (rems.get r) u‖ ^ (2 * p) ∂μ ≤
            (16 * C_lo ^ 3 * Φ) ^ (2 * p) := by
      have hR_mem : rems.get r ∈ rems := List.get_mem rems r
      obtain ⟨he2, hi3, hsubT⟩ := hprop (rems.get r) hR_mem
      cases hR : rems.get r with
      | base _ _ => rw [hR] at he2; simp at he2
      | prod s off inv hsign hoff hinv =>
        rw [hR] at he2 hi3 hsubT
        simp only [FluctFactor.exp, FluctFactor.invCount] at he2 hi3
        obtain ⟨hint_r, hbd_r⟩ := hprod_bd s off inv hsign hoff hinv (by omega) (hsubT.mono hsup)
        refine ⟨hint_r, hbd_r.trans (pow_le_pow_left₀ (by positivity) ?_ (2 * p))⟩
        rw [he2, hi3]
        have hΦ2 : Φ ^ 2 ≤ Φ := by nlinarith
        have hnn : 0 ≤ (16 : ℝ) * C_lo ^ 3 := by positivity
        nlinarith
    have hmink := integral_norm_sum_pow_le (μ := μ) (Finset.univ : Finset (Fin (m + 1)))
      (f := f_sum) (B := B_sum) h2p_ge1
      (fun idx _ ↦ by dsimp only [B_sum]; split_ifs <;> positivity)
      (fun idx _ ↦ by
        dsimp only [f_sum]; split_ifs
        · exact (measurable_factorEval H P z a M0).aestronglyMeasurable
        · exact (measurable_factorEval H P z a _).aestronglyMeasurable)
      (fun idx _ ↦ by
        dsimp only [f_sum]; split_ifs
        · exact hbase0_bd.1
        · exact (hrem_bd ⟨idx.val - 1, by omega⟩).1)
      (fun idx _ ↦ by
        dsimp only [f_sum, B_sum]; split_ifs
        · exact hbase0_bd.2
        · exact (hrem_bd ⟨idx.val - 1, by omega⟩).2)
    have hsum_eq (u : IsoUIdx N → ℂ) :
        ∑ idx : Fin (m + 1), f_sum idx u =
          factorEval H P z a M0 u +
            (rems.map fun R ↦ factorEval H P z a R u).sum := by
      rw [Fin.sum_univ_succ]
      have h0 : f_sum 0 u = factorEval H P z a M0 u := rfl
      rw [h0]
      congr 1
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_get (by simp [m]) (fun idx h1 h2 ↦ by simp [f_sum])
    have hae_norm : (fun u ↦ ‖factorEval H P z a (.base T hk) u‖ ^ (2 * p)) =ᵐ[μ]
        fun u ↦ ‖∑ idx : Fin (m + 1), f_sum idx u‖ ^ (2 * p) :=
      hae_fluct.mono fun u hu ↦ by dsimp only; rw [hu, hsum_eq]
    refine ⟨hmink.1.congr hae_norm.symm, ?_⟩
    rw [integral_congr_ae hae_norm]
    refine hmink.2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun idx _ ↦ by
      dsimp only [B_sum]; split_ifs <;> positivity) ?_ (2 * p))
    have hB_sum : ∑ idx : Fin (m + 1), B_sum idx =
        (2 + (m : ℝ) * 16 * C_lo ^ 3) * Φ := by
      rw [Fin.sum_univ_succ]
      simp only [B_sum, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hB_sum]
    refine mul_le_mul_of_nonneg_right ?_ hΦ_pos.le
    have hm_le : (m : ℝ) ≤ (2 * p + 2 : ℝ) := by exact_mod_cast hlen.trans hT_card
    have h2_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * p + 2) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * p + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hC_ge : C_lo ^ 3 ≤ C_lo ^ (4 * p + 3) := pow_le_pow_right₀ hClo1 (by omega)
    have hC3_ge1 : (1 : ℝ) ≤ C_lo ^ 3 := one_le_pow₀ hClo1
    dsimp only [C_one]
    have hprod_ge : 64 * (2 * p + 4 : ℝ) * C_lo ^ 3 ≤
        4 * (2 * p + 4 : ℝ) * (2 : ℝ) ^ (2 * p + 2) * C_lo ^ (4 * p + 3) := by
      have : 16 * C_lo ^ 3 ≤ (2 : ℝ) ^ (2 * p + 2) * C_lo ^ (4 * p + 3) :=
        mul_le_mul h2_ge hC_ge (by positivity) (by positivity)
      have hnn : (0 : ℝ) ≤ 4 * (2 * p + 4 : ℝ) := by positivity
      nlinarith
    nlinarith

end AnalyticFactorBounds


end ProbabilityTheory
end
end
