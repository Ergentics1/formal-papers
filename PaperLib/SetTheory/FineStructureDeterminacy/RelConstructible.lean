module

public import PaperLib.SetTheory.FineStructureDeterminacy.AnalyticDeterminacy
public import PaperLib.SetTheory.InnerModel.Constructible

/-!
# Relativized Constructibility $L[A]$ and Elementary Self-Embeddings

Inner-model theory for Gödel's relativized constructible hierarchy $L[A]$
(`ZFSet.relConstructibleClass`) and basic preservation properties of
$\mathcal{L}_{\in, P}$-elementary self-embeddings $j : (L[a], \in, a) \hookrightarrow_e
(L[a], \in, a)$:
1. **Inner-model theorem for $L[A]$**: continuous cumulative filtration, almost-universality,
   rudimentary closure, relativized Comprehension (via Montague–Lévy reflection), and
   `ZFClass.IsInnerModel (ZFSet.relConstructibleClass A)`, together with coincidence of the
   stages $L_n[A] = V_n$ and $L_\omega[A] = V_\omega$ and membership of the real code
   `ZFSet.baireRealToZFSet a ∈ Descriptive.relConstructibleReal a`.
2. **$\mathcal{L}_{\in, P}$-to-$\mathcal{L}_{\in}$ reduction**: restriction of
   `Language.setWithPred.ElementaryEmbedding` to `Language.set.ElementaryEmbedding`
   (`Descriptive.elemToSet`).
3. **Preservation laws for elementary self-embeddings**: preservation of membership, inclusion,
   and ordinals; the induced ordinal map `Descriptive.jOrd` with strict monotonicity,
   `α ≤ jOrd j α`, preservation of `0`, successors, and finite ordinals, and `Ordinal.omega0 < κ`
   for any critical point `κ`.
4. **Derived filter**: definition of `Descriptive.derivedFilter`,
   $U_j = \{X \in \mathcal{P}(\kappa) \cap L[a] \mid \kappa \in j(X)\}$.

## Main declarations
* `ZFSet.isCumulativeFiltration_relConstructible`, `ZFSet.isAlmostUniversal_relConstructibleClass`,
  `ZFSet.isRudimentaryClosed_relConstructibleClass`,
  `ZFSet.satisfiesComprehension_relConstructibleClass`, `ZFSet.isInnerModel_relConstructibleClass`,
  `ZFSet.baireRealToZFSet_mem_relConstructibleReal`.
* `Descriptive.elemToSet`, `Descriptive.jOrd`, `Descriptive.strictMono_jOrd`,
  `Descriptive.le_jOrd`, `Descriptive.omega0_lt_crit`, `Descriptive.derivedFilter`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### Inner-model theory for relativized constructibility $L[A]$ -/

namespace ZFSet

section RelConstructibleInnerModel

/-- Every earlier stage `L_α[A]` is an element of every strictly later stage `L_β[A]`. -/
theorem relConstructibleStage_mem_of_lt (A : ZFClass.{u}) {α β : Ordinal.{u}} (h : α < β) :
    relConstructibleStage A α ∈ relConstructibleStage A β := by
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => simp at h
  | add_one γ ih =>
    rw [relConstructibleStage_add_one]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp h) with hlt | rfl
    · exact definablePowerset_subset_relDefinablePowerset A _
        ((isTransitive_relConstructibleStage A γ).subset_definablePowerset (ih hlt))
    · exact definablePowerset_subset_relDefinablePowerset A _ (self_mem_definablePowerset _)
  | limit γ hγ ih =>
    rw [relConstructibleStage_of_isSuccLimit A hγ]
    exact mem_iUnion.mpr ⟨⟨α + 1, hγ.succ_lt h⟩, ih (α + 1) (hγ.succ_lt h) (lt_add_one α)⟩

/-- Every stage `L_α[A]` belongs to the relativized constructible class `L[A]`. -/
theorem relConstructibleStage_mem_relConstructibleClass (A : ZFClass.{u}) (α : Ordinal.{u}) :
    relConstructibleStage A α ∈ relConstructibleClass A :=
  mem_relConstructibleClass_iff.mpr
    ⟨α + 1, relConstructibleStage_mem_of_lt A (lt_add_of_pos_right α zero_lt_one)⟩

/-- The transfinite hierarchy `(L_α[A])_{α ∈ On}` is a continuous cumulative filtration of
`relConstructibleClass A`. -/
theorem isCumulativeFiltration_relConstructible (A : ZFClass.{u}) :
    ZFClass.IsCumulativeFiltration (relConstructibleStage A) (relConstructibleClass A) :=
  ZFClass.isCumulativeFiltration_iff.mpr
    ⟨fun _ _ ↦ relConstructibleStage_subset_of_le A,
     fun _ ho ↦ relConstructibleStage_of_isSuccLimit A ho,
     (relConstructibleClass_def A).symm⟩

/-- Every subset of `relConstructibleClass A` is contained in some element of
`relConstructibleClass A`. -/
theorem isAlmostUniversal_relConstructibleClass (A : ZFClass.{u}) :
    ZFClass.IsAlmostUniversal (relConstructibleClass A) :=
  ZFClass.isAlmostUniversal_of_filtration (isCumulativeFiltration_relConstructible A).monotone
    (isCumulativeFiltration_relConstructible A).iUnion_eq
    (relConstructibleStage_mem_relConstructibleClass A)

private lemma exists_mem_relConstructible_both {A : ZFClass.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ relConstructibleClass A) (hy : y ∈ relConstructibleClass A) :
    ∃ α : Ordinal.{u}, x ∈ relConstructibleStage A α ∧ y ∈ relConstructibleStage A α :=
  let ⟨α, hxα⟩ := mem_relConstructibleClass_iff.mp hx
  let ⟨β, hyβ⟩ := mem_relConstructibleClass_iff.mp hy
  ⟨max α β, relConstructibleStage_subset_of_le A (le_max_left α β) hxα,
    relConstructibleStage_subset_of_le A (le_max_right α β) hyβ⟩

/-- The relativized constructible class `relConstructibleClass A` is closed under all rudimentary
set operations (`∅`, `ω`, unordered pair, unary union, set difference, and Cartesian product). -/
theorem isRudimentaryClosed_relConstructibleClass (A : ZFClass.{u}) :
    ZFClass.IsRudimentaryClosed (relConstructibleClass A) :=
  ZFClass.isRudimentaryClosed_iff.mpr
    ⟨Ordinal.toZFSet_zero ▸ toZFSet_mem_relConstructibleClass A 0,
     omega_eq_toZFSet_omega0 ▸ toZFSet_mem_relConstructibleClass A Ordinal.omega0,
     fun _ _ hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_relConstructible_both hx hy
       mem_relConstructibleClass_iff.mpr ⟨α + 1, relConstructibleStage_add_one A α ▸
         definablePowerset_subset_relDefinablePowerset A _ (upair_mem_definablePowerset hxα hyα)⟩,
     fun _ hx ↦ let ⟨α, hxα⟩ := mem_relConstructibleClass_iff.mp hx
       mem_relConstructibleClass_iff.mpr ⟨α + 1, relConstructibleStage_add_one A α ▸
         definablePowerset_subset_relDefinablePowerset A _
           (sUnion_mem_definablePowerset_of_isTransitive
             (isTransitive_relConstructibleStage A α) hxα)⟩,
     fun _ _ hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_relConstructible_both hx hy
       mem_relConstructibleClass_iff.mpr ⟨α + 1, relConstructibleStage_add_one A α ▸
         definablePowerset_subset_relDefinablePowerset A _
           (sdiff_mem_definablePowerset_of_isTransitive
             (isTransitive_relConstructibleStage A α) hxα hyα)⟩,
     fun x y hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_relConstructible_both hx hy
       mem_relConstructibleClass_iff.mpr ⟨α + 1 + 1 + 1, by
         have hsub1 := definablePowerset_subset_relDefinablePowerset A (relConstructibleStage A α)
         have hsub2 := definablePowerset_subset_relDefinablePowerset A
           (relConstructibleStage A (α + 1))
         have hsub3 := definablePowerset_subset_relDefinablePowerset A
           (relConstructibleStage A (α + 1 + 1))
         have htrans0 := isTransitive_relConstructibleStage A α
         have htrans1 := isTransitive_relConstructibleStage A (α + 1)
         have htrans2 := isTransitive_relConstructibleStage A (α + 1 + 1)
         have hstep1 : relConstructibleStage A α ⊆ relConstructibleStage A (α + 1) :=
           relConstructibleStage_subset_of_le A le_self_add
         have hstep2 : relConstructibleStage A (α + 1) ⊆ relConstructibleStage A (α + 1 + 1) :=
           relConstructibleStage_subset_of_le A le_self_add
         rw [relConstructibleStage_add_one, relConstructibleStage_add_one,
           relConstructibleStage_add_one]
         -- Use prod_mem_definablePowerset_iterate_three_of_isTransitive via monotonicity
         -- Instead directly verify prod x y ∈ (relConstructibleStage A (α+1+1)).definablePowerset
         have hmem_pair : ∀ a ∈ x, ∀ b ∈ y, pair a b ∈ relConstructibleStage A (α + 1 + 1) := by
           intro a ha b hb
           have ha' : a ∈ relConstructibleStage A α := htrans0.mem_trans ha hxα
           have hb' : b ∈ relConstructibleStage A α := htrans0.mem_trans hb hyα
           have hs : ({a} : ZFSet.{u}) ∈ relConstructibleStage A (α + 1) :=
             relConstructibleStage_add_one A α ▸ hsub1 (singleton_mem_definablePowerset ha')
           have hu : ({a, b} : ZFSet.{u}) ∈ relConstructibleStage A (α + 1) :=
             relConstructibleStage_add_one A α ▸ hsub1 (upair_mem_definablePowerset ha' hb')
           exact relConstructibleStage_add_one A (α + 1) ▸ hsub2 (upair_mem_definablePowerset hs hu)
         have hprod_sub : prod x y ⊆ relConstructibleStage A (α + 1 + 1) := by
           intro z hz
           obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hz
           exact hmem_pair a ha b hb
         -- prod x y is definable over relConstructibleStage A (α+1+1) since x, y, singletons,
         -- and upairs all lie in relConstructibleStage A (α+1+1)
         have hx2 : x ∈ relConstructibleStage A (α + 1 + 1) := hstep2 (hstep1 hxα)
         have hy2 : y ∈ relConstructibleStage A (α + 1 + 1) := hstep2 (hstep1 hyα)
         let t := relConstructibleStage A (α + 1 + 1)
         have ht_cls : ZFClass.IsTransitiveClass (t : ZFClass.{u}) :=
           ZFClass.isTransitiveClass_coe_iff.mpr htrans2
         have hdef : prod x y ∈ t.definablePowerset := by
           let vr {k : ℕ} (i : Fin k) : Language.set.Term ((t : ZFClass.{u}) ⊕ Fin k) :=
             Term.var (Sum.inr i)
           let vz := vr (0 : Fin 1).castSucc.castSucc.castSucc.castSucc
           let va := vr (Fin.last 1).castSucc.castSucc.castSucc
           let vb := vr (Fin.last 2).castSucc.castSucc
           let vs := vr (Fin.last 3).castSucc
           let vp := vr (Fin.last 4)
           let φ : Language.set.BoundedFormula (t : ZFClass.{u}) 1 :=
             (((((va.bdMem (Term.var (Sum.inl ⟨x, hx2⟩))) ⊓
               (vb.bdMem (Term.var (Sum.inl ⟨y, hy2⟩)))) ⊓
               ZFClass.isUpairFormula va va vs) ⊓
               ZFClass.isUpairFormula va vb vp) ⊓
               ZFClass.isUpairFormula vs vp vz).ex.ex.ex.ex
           refine mem_definablePowerset_iff_boundedFormula.mpr ⟨hprod_sub, φ, fun z ↦ ?_⟩
           simp only [φ, vz, va, vb, vs, vp, vr, BoundedFormula.realize_ex,
             BoundedFormula.realize_inf,
             ZFClass.realize_isUpairFormula (M := (t : ZFClass.{u})) ht_cls,
             Term.realize_bdMem, Matrix.cons_val_zero, Term.realize_var, Sum.elim_inl,
             Sum.elim_inr, id_eq, Fin.snoc_last, Fin.snoc_castSucc, ZFClass.relMap_memSymb,
             Matrix.cons_val_one]
           refine ⟨fun hz ↦ ?_, ?_⟩
           · obtain ⟨a, ha, b, hb, hpair⟩ := mem_prod.mp hz
             have ha0 : a ∈ relConstructibleStage A α := htrans0.mem_trans ha hxα
             have hb0 : b ∈ relConstructibleStage A α := htrans0.mem_trans hb hyα
             have hs : ({a} : ZFSet.{u}) ∈ t :=
               hstep2 (relConstructibleStage_add_one A α ▸
                 hsub1 (singleton_mem_definablePowerset ha0))
             have hu : ({a, b} : ZFSet.{u}) ∈ t :=
               hstep2 (relConstructibleStage_add_one A α ▸
                 hsub1 (upair_mem_definablePowerset ha0 hb0))
             refine ⟨⟨a, hstep2 (hstep1 ha0)⟩, ⟨b, hstep2 (hstep1 hb0)⟩, ⟨{a}, hs⟩, ⟨{a, b}, hu⟩,
               ⟨⟨⟨⟨ha, hb⟩, ?_⟩, rfl⟩, hpair⟩⟩
             ext w; simp
           · rintro ⟨a, b, s, p, ⟨⟨⟨⟨ha, hb⟩, hs⟩, hp⟩, hz⟩⟩
             have hs' : s.1 = ({a.1} : ZFSet.{u}) := by
               rw [hs]; ext w; simp
             rw [hz, hs', hp]
             exact mem_prod.mpr ⟨a.1, ha, b.1, hb, rfl⟩
         simpa only [relConstructibleStage_add_one] using hsub3 hdef⟩⟩

/-- **Relativized Comprehension in $L[A]$**: `relConstructibleClass A` satisfies
`ZFClass.SatisfiesComprehension` for `Language.set`. -/
theorem satisfiesComprehension_relConstructibleClass (A : ZFClass.{u}) :
    ZFClass.SatisfiesComprehension (relConstructibleClass A) := by
  refine ZFClass.satisfiesComprehension_iff.mpr fun x hx φ ↦ ?_
  obtain ⟨β, hxβ⟩ := mem_relConstructibleClass_iff.mp hx
  obtain ⟨α, hβα, _, φ_α, hφ_α⟩ :=
    (isCumulativeFiltration_relConstructible A).exists_gt_restrict_formula_reflects φ β
  have hxα : x ∈ relConstructibleStage A α := relConstructibleStage_subset_of_le A hβα.le hxβ
  have hx_sub : x ⊆ relConstructibleStage A α :=
    (isTransitive_relConstructibleStage A α).subset_of_mem hxα
  let y_φ : ZFSet.{u} := (relConstructibleStage A α).sep fun z ↦
    ∃ hz : z ∈ relConstructibleStage A α, φ_α.Realize (Sum.elim id ![⟨z, hz⟩])
  have hy_φ : y_φ ∈ (relConstructibleStage A α).definablePowerset :=
    mem_definablePowerset_iff.mpr ⟨sep_subset, φ_α, fun _ ↦ by simp [y_φ]⟩
  have hinter : x ∩ y_φ ∈ relConstructibleStage A (α + 1) :=
    relConstructibleStage_add_one A α ▸
      definablePowerset_subset_relDefinablePowerset A _
        (inter_mem_definablePowerset
          ((isTransitive_relConstructibleStage A α).subset_definablePowerset hxα) hy_φ)
  have heq : x.sep (fun z ↦ ∃ hz : z ∈ relConstructibleClass A,
      φ.Realize (Sum.elim id ![⟨z, hz⟩])) = x ∩ y_φ := by
    ext z; rw [mem_sep, mem_inter]; refine and_congr_right fun hzx ↦ ?_
    have hzα : z ∈ relConstructibleStage A α := hx_sub hzx
    have hzL : z ∈ relConstructibleClass A :=
      (isCumulativeFiltration_relConstructible A).coe_subset α hzα
    have hincl : Set.inclusion ((isCumulativeFiltration_relConstructible A).coe_subset α) ∘
        ![⟨z, hzα⟩] = ![⟨z, hzL⟩] := funext (Fin.forall_fin_one.mpr rfl)
    simp only [y_φ, mem_sep, hzα, hzL, exists_true_left, true_and, hφ_α ![⟨z, hzα⟩], hincl]
  exact mem_relConstructibleClass_iff.mpr ⟨α + 1, heq ▸ hinter⟩

/-- **Inner-Model Theorem for $L[A]$**: for every class `A`, `ZFSet.relConstructibleClass A` is a
proper-class inner model of $\mathrm{ZF}$. -/
theorem isInnerModel_relConstructibleClass (A : ZFClass.{u}) :
    ZFClass.IsInnerModel (relConstructibleClass A) :=
  ZFClass.isInnerModel_iff.mpr
    ⟨isTransitiveClass_relConstructibleClass A,
     isRudimentaryClosed_relConstructibleClass A,
     isAlmostUniversal_relConstructibleClass A,
     satisfiesComprehension_relConstructibleClass A,
     toZFSet_mem_relConstructibleClass A⟩

private lemma finite_vonNeumann_natCast (n : ℕ) :
    (vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u}).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, vonNeumann_add_one]
    have hpow : (Set.powerset (vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u})).Finite :=
      ih.powerset
    refine Set.Finite.of_finite_image (f := fun y : ZFSet.{u} ↦ (y : Set ZFSet.{u})) ?_ ?_
    · refine hpow.subset ?_
      rintro _ ⟨y, hy, rfl⟩ z hz
      exact mem_powerset.mp hy hz
    · intro a _ b _ hab
      exact ZFSet.ext fun z ↦ Set.ext_iff.mp hab z

/-- Every finite stage `L_n[A]` coincides with the von Neumann stage `V_n`. -/
theorem relConstructibleStage_natCast (A : ZFClass.{u}) (n : ℕ) :
    relConstructibleStage A (n : Ordinal.{u}) = vonNeumann (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, relConstructibleStage_add_one, vonNeumann_add_one, ih]
    refine subset_antisymm (fun y hy ↦ mem_powerset.mpr (subset_of_mem_relDefinablePowerset hy)) ?_
    rw [← definablePowerset_eq_powerset_of_finite (finite_vonNeumann_natCast n)]
    exact definablePowerset_subset_relDefinablePowerset A _

/-- The `ω`-th stage `L_ω[A]` coincides with the hereditarily finite sets `V_ω`. -/
theorem relConstructibleStage_omega0 (A : ZFClass.{u}) :
    relConstructibleStage A (Ordinal.omega0 : Ordinal.{u}) =
      vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [relConstructibleStage_of_isSuccLimit A Ordinal.isSuccLimit_omega0,
    vonNeumann_of_isSuccPrelimit Ordinal.isSuccLimit_omega0.isSuccPrelimit]
  ext z
  simp only [mem_iUnion, Subtype.exists, Set.mem_Iio]
  constructor
  · rintro ⟨α, hα, hz⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨n, hα, relConstructibleStage_natCast A n ▸ hz⟩
  · rintro ⟨α, hα, hz⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨n, hα, (relConstructibleStage_natCast A n).symm ▸ hz⟩

/-- The `ZFSet`-encoded graph `baireRealToZFSet x` of a Baire real `x` belongs to `L[x]`
(already at stage `ω + 1`). -/
theorem baireRealToZFSet_mem_relConstructibleReal (x : ℕ → ℕ) :
    baireRealToZFSet.{u} x ∈ Descriptive.relConstructibleReal.{u} x := by
  refine mem_relConstructibleClass_iff.mpr ⟨Ordinal.omega0 + 1, ?_⟩
  rw [relConstructibleStage_add_one, mem_relDefinablePowerset_iff]
  have hsub : baireRealToZFSet.{u} x ⊆
      relConstructibleStage (baireRealToZFSet.{u} x : ZFClass.{u}) Ordinal.omega0 := by
    rw [relConstructibleStage_omega0]
    intro z hz
    rw [mem_vonNeumann]
    exact (rank_lt_of_mem hz).trans_eq (rank_baireRealToZFSet_eq_omega0 x)
  refine ⟨hsub, ?_⟩
  let _ : Language.setWithPred.Structure
      (relConstructibleStage (baireRealToZFSet.{u} x : ZFClass.{u}) Ordinal.omega0 : ZFClass.{u}) :=
    ZFClass.setWithPredStructure (baireRealToZFSet.{u} x : ZFClass.{u}) _
  let φ : Language.setWithPred.Formula
      ((relConstructibleStage (baireRealToZFSet.{u} x : ZFClass.{u}) Ordinal.omega0 : ZFClass.{u}) ⊕
        Fin 1) :=
    Language.setWithPredPredSymb.boundedFormula₁ (Term.var (Sum.inl (Sum.inr 0)))
  refine ⟨φ, fun z ↦ ?_⟩
  rfl

end RelConstructibleInnerModel

end ZFSet

/-! ### Elementary embedding preservation and derived $L[a]$-ultrafilter -/

namespace Descriptive

section SharpEmbeddingAPI

open ZFSet

/-- Restrict an $\mathcal{L}_{\in, P}$-elementary embedding on `relConstructibleReal x` to a pure
$\mathcal{L}_{\in}$-elementary embedding. -/
noncomputable def elemToSet {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) :
    Language.set.ElementaryEmbedding
      (relConstructibleReal.{u} x) (relConstructibleReal.{u} x) where
  toFun := j
  map_formula' := by
    intro n φ v
    let _ := relConstructibleRealStructure.{u} x
    have hexp : Language.setToSetWithPred.IsExpansionOn (relConstructibleReal.{u} x) :=
      ⟨fun f _ ↦ Empty.elim f, fun R _ ↦ by cases R; rfl⟩
    have h1 := Language.setToSetWithPred.realize_onFormula (M := relConstructibleReal.{u} x) φ
      (v := j ∘ v)
    have h2 := Language.setToSetWithPred.realize_onFormula (M := relConstructibleReal.{u} x) φ
      (v := v)
    rw [← h1, ← h2]
    exact j.map_formula (Language.setToSetWithPred.onFormula φ) v

@[simp]
lemma elemToSet_apply {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (u : relConstructibleReal.{u} x) :
    elemToSet j u = j u := rfl

lemma elemToSet_mem_iff {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (u v : relConstructibleReal.{u} x) :
    (j u).1 ∈ (j v).1 ↔ u.1 ∈ v.1 := by
  let φ : Language.set.Formula (Fin 2) :=
    (Term.var (Sum.inl (0 : Fin 2))).bdMem (Term.var (Sum.inl (1 : Fin 2)))
  have h := (elemToSet j).map_formula φ ![u, v]
  simpa [φ, Formula.Realize, BoundedFormula.Realize, Term.realize_bdMem, ZFClass.relMap_memSymb]
    using h

lemma elemToSet_subset_iff {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (u v : relConstructibleReal.{u} x) :
    (j u).1 ⊆ (j v).1 ↔ u.1 ⊆ v.1 := by
  have htrans := isTransitiveClass_relConstructibleClass (baireRealToZFSet.{u} x : ZFClass.{u})
  let φ : Language.set.Formula (Fin 2) :=
    (((&0).bdMem (Term.var (Sum.inl (0 : Fin 2)))).imp
      ((&0).bdMem (Term.var (Sum.inl (1 : Fin 2))))).all
  have hreal (a b : relConstructibleReal.{u} x) : φ.Realize ![a, b] ↔ a.1 ⊆ b.1 := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, Term.realize_var, Sum.elim_inl, ZFClass.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h z hz ↦ h ⟨z, htrans a.2 hz⟩ hz, fun h z hz ↦ h hz⟩
  have h := (elemToSet j).map_formula φ ![u, v]
  have hcomp : elemToSet j ∘ ![u, v] = ![j u, j v] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, hreal, hreal] at h
  exact h

lemma elemToSet_isOrdinal_iff {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (u : relConstructibleReal.{u} x) :
    (j u).1.IsOrdinal ↔ u.1.IsOrdinal := by
  have htrans := isTransitiveClass_relConstructibleClass (baireRealToZFSet.{u} x : ZFClass.{u})
  have h := (elemToSet j).map_boundedFormula ZFSet.thetaOrd Empty.elim ![u]
  have hcomp1 : elemToSet j ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have hcomp2 : elemToSet j ∘ ![u] = ![j u] := funext (Fin.forall_fin_one.mpr rfl)
  rw [hcomp1, hcomp2] at h
  rw [← ZFSet.realize_thetaOrd_iff_isOrdinal htrans Empty.elim (j u),
    ← ZFSet.realize_thetaOrd_iff_isOrdinal htrans Empty.elim u]
  exact h

/-- Canonical packaging of `α.toZFSet` as an element of `relConstructibleReal x`. -/
noncomputable def ordElem (x : ℕ → ℕ) (α : Ordinal.{u}) : relConstructibleReal.{u} x :=
  ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩

/-- The ordinal map `On → On` induced by an elementary self-embedding `j` of `(L[x], ∈, x)`. -/
noncomputable def jOrd {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (α : Ordinal.{u}) : Ordinal.{u} :=
  (j (ordElem x α)).1.rank

lemma toZFSet_jOrd {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (α : Ordinal.{u}) :
    (jOrd j α).toZFSet = (j (ordElem x α)).1 := by
  have hord : (j (ordElem x α)).1.IsOrdinal :=
    (elemToSet_isOrdinal_iff j (ordElem x α)).mpr (ZFSet.isOrdinal_toZFSet α)
  exact hord.toZFSet_rank_eq

/-- The ordinal map `jOrd j` induced by an elementary self-embedding `j` of `(L[x], ∈, x)` is
strictly monotone. -/
lemma strictMono_jOrd {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) :
    StrictMono (jOrd j) := by
  intro α β hαβ
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_jOrd, toZFSet_jOrd, elemToSet_mem_iff]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hαβ

/-- Every elementary self-embedding `j` of `(L[x], ∈, x)` satisfies `α ≤ jOrd j α` for every
ordinal `α`. -/
lemma le_jOrd {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (α : Ordinal.{u}) : α ≤ jOrd j α :=
  (strictMono_jOrd j).id_le α

lemma jOrd_lt_iff {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    {α β : Ordinal.{u}} : jOrd j α < jOrd j β ↔ α < β :=
  (strictMono_jOrd j).lt_iff_lt

lemma jOrd_zero {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) :
    jOrd j 0 = 0 := by
  have htrans := isTransitiveClass_relConstructibleClass (baireRealToZFSet.{u} x : ZFClass.{u})
  let φ : Language.set.Formula (Fin 1) :=
    ((&0).bdMem (Term.var (Sum.inl (0 : Fin 1)))).not.all
  have hreal (u : relConstructibleReal.{u} x) : φ.Realize ![u] ↔ u.1 = ∅ := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_not,
      Term.realize_bdMem, Term.realize_var, Sum.elim_inl, ZFClass.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ (h ⟨z, htrans u.2 hz⟩ hz).elim,
      fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩, fun hu z hz ↦ ZFSet.notMem_empty z.1 (hu ▸ hz)⟩
  have h := (elemToSet j).map_formula φ ![ordElem x 0]
  have hcomp : elemToSet j ∘ ![ordElem x 0] = ![j (ordElem x 0)] :=
    funext (Fin.forall_fin_one.mpr rfl)
  rw [hcomp, hreal, hreal] at h
  have h0 : (j (ordElem x 0)).1 = ∅ := h.mpr Ordinal.toZFSet_zero
  rw [jOrd, h0, ZFSet.rank_empty]

lemma jOrd_add_one {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (α : Ordinal.{u}) :
    jOrd j (α + 1) = jOrd j α + 1 := by
  have htrans := isTransitiveClass_relConstructibleClass (baireRealToZFSet.{u} x : ZFClass.{u})
  let φ : Language.set.Formula (Fin 2) :=
    (((&0).bdMem (Term.var (Sum.inl (1 : Fin 2)))).iff
      (((&0).bdMem (Term.var (Sum.inl (0 : Fin 2)))) ⊔
        ((&0).bdEqual (Term.var (Sum.inl (0 : Fin 2)))))).all
  have hreal (a b : relConstructibleReal.{u} x) : φ.Realize ![a, b] ↔ b.1 = insert a.1 a.1 := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl, ZFClass.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
    refine ⟨fun h ↦ ZFSet.ext fun z ↦ ?_, fun h z ↦ by
      rw [h, ZFSet.mem_insert_iff, or_comm]⟩
    rw [ZFSet.mem_insert_iff]
    refine ⟨fun hzb ↦ (h ⟨z, htrans b.2 hzb⟩).mp hzb |>.symm, ?_⟩
    rintro (rfl | hza)
    · exact (h a).mpr (Or.inr rfl)
    · exact (h ⟨z, htrans a.2 hza⟩).mpr (Or.inl hza)
  have h := (elemToSet j).map_formula φ ![ordElem x α, ordElem x (α + 1)]
  have hcomp : elemToSet j ∘ ![ordElem x α, ordElem x (α + 1)] =
      ![j (ordElem x α), j (ordElem x (α + 1))] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, hreal, hreal] at h
  have h1 : (j (ordElem x (α + 1))).1 = insert (j (ordElem x α)).1 (j (ordElem x α)).1 :=
    h.mpr (Ordinal.toZFSet_add_one α)
  apply Ordinal.toZFSet_injective
  rw [toZFSet_jOrd, Ordinal.toZFSet_add_one, toZFSet_jOrd, h1]

lemma jOrd_natCast {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (n : ℕ) : jOrd j (n : Ordinal.{u}) = (n : Ordinal.{u}) := by
  induction n with
  | zero => simpa using jOrd_zero j
  | succ n ih => rw [Nat.cast_succ, jOrd_add_one, ih]

/-- Every critical point `κ` of an elementary self-embedding of `(L[x], ∈, x)` is strictly above
`ω`. -/
lemma omega0_lt_crit {x : ℕ → ℕ}
    {j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)}
    {κ : Ordinal.{u}}
    (hcrit : κ.toZFSet ∈ (j (ordElem x κ)).1) :
    Ordinal.omega0 < κ := by
  have hjκ : κ < jOrd j κ := by
    rwa [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_jOrd]
  have hne_nat (n : ℕ) : κ ≠ (n : Ordinal.{u}) := fun heq ↦ by
    subst heq; rw [jOrd_natCast] at hjκ; exact lt_irrefl _ hjκ
  have hge : Ordinal.omega0 ≤ κ := by
    by_contra hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (not_le.mp hlt)
    exact hne_nat n hn
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  subst heq
  have htrans := isTransitiveClass_relConstructibleClass (baireRealToZFSet.{u} x : ZFClass.{u})
  let φ : Language.set.Formula (Fin 1) :=
    (((&0).bdMem (Term.var (Sum.inl (0 : Fin 1)))).imp
      ((((&1).bdMem (&0)).not.all) ⊔
       (((&1).bdMem (&0)) ⊓
        (((&2).bdMem (&0)).iff (((&2).bdMem (&1)) ⊔ ((&2).bdEqual (&1)))).all).ex)).all
  have hreal (u : relConstructibleReal.{u} x) :
      φ.Realize ![u] ↔
        ∀ z ∈ u.1, z = ∅ ∨ ∃ w ∈ z, z = insert w w := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_iff, Term.realize_bdMem,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subtype.ext_iff]
    constructor
    · intro h z hz
      rcases h ⟨z, htrans u.2 hz⟩ hz with h0 | ⟨w, hwz, hins⟩
      · exact Or.inl (ZFSet.ext fun t ↦ ⟨fun ht ↦ (h0 ⟨t, htrans (htrans u.2 hz) ht⟩ ht).elim,
          fun ht ↦ (ZFSet.notMem_empty t ht).elim⟩)
      · refine Or.inr ⟨w.1, hwz, ZFSet.ext fun t ↦ ?_⟩
        rw [ZFSet.mem_insert_iff]
        refine ⟨fun ht ↦ ((hins ⟨t, htrans (htrans u.2 hz) ht⟩).mp ht).symm, ?_⟩
        rintro (rfl | htw)
        · exact (hins w).mpr (Or.inr rfl)
        · exact (hins ⟨t, htrans w.2 htw⟩).mpr (Or.inl htw)
    · intro h z hz
      rcases h z.1 hz with hz0 | ⟨w, hwz, hzw⟩
      · exact Or.inl fun t ht ↦ ZFSet.notMem_empty t.1 (hz0 ▸ ht)
      · refine Or.inr ⟨⟨w, htrans z.2 hwz⟩, hwz, fun t ↦ ?_⟩
        change t.1 ∈ z.1 ↔ t.1 ∈ w ∨ t.1 = w
        rw [hzw, ZFSet.mem_insert_iff, or_comm]
  have h := (elemToSet j).map_formula φ ![ordElem x Ordinal.omega0]
  have hcomp : elemToSet j ∘ ![ordElem x Ordinal.omega0] = ![j (ordElem x Ordinal.omega0)] :=
    funext (Fin.forall_fin_one.mpr rfl)
  rw [hcomp, hreal, hreal] at h
  have hom : ∀ z ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
      z = ∅ ∨ ∃ w ∈ z, z = insert w w := by
    intro z hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    cases n with
    | zero => exact Or.inl (by simp)
    | succ n =>
      refine Or.inr ⟨(n : Ordinal.{u}).toZFSet, ?_, ?_⟩
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp)
      · rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
  have hbad := h.mpr hom (Ordinal.omega0 : Ordinal.{u}).toZFSet hcrit
  rcases hbad with h0 | ⟨w, hw, hins⟩
  · have hm : (0 : Ordinal.{u}).toZFSet ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    exact ZFSet.notMem_empty _ (h0 ▸ hm)
  · obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    have hEq : (Ordinal.omega0 : Ordinal.{u}) = α + 1 :=
      Ordinal.toZFSet_injective (hins.trans (Ordinal.toZFSet_add_one α).symm)
    exact (Ordinal.isSuccLimit_omega0.succ_lt hα).ne
      (by simpa [Order.succ_eq_add_one] using hEq.symm)

/-- The derived $L[x]$-ultrafilter on `κ` associated to an elementary self-embedding `j` with
critical point `κ`: `U_j = {X ∈ P(κ) ∩ L[x] | κ ∈ j(X)}`. -/
def derivedFilter {x : ℕ → ℕ}
    (j : let _ := relConstructibleRealStructure.{u} x
      Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x))
    (κ : Ordinal.{u}) : Set ZFSet.{u} :=
  {X : ZFSet.{u} | ∃ hX : X ∈ relConstructibleReal.{u} x,
    X ⊆ κ.toZFSet ∧ κ.toZFSet ∈ (j ⟨X, hX⟩).1}

end SharpEmbeddingAPI

end Descriptive

