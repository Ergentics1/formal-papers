module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Kunen's `CH` Scattered Compact Strong S-Space Construction

Under the Continuum Hypothesis (`CH`), this module constructs a Kunen compactum `K : Type u`
satisfying `ContinuousMap.IsKunenCompactum K` as the one-point compactification of a locally
compact Hausdorff scattered topology on `ω₁` refining the Cantor topology (Kunen 1981).

## Construction outline

1. Identify `Omega1.{u} := (Ordinal.omega 1 : Ordinal.{u}).ToType` (of cardinality `ℵ₁`, with
   countable initial segments and strict upper bounds for countable subsets), fix an injection
   `cantor : Omega1.{u} → (ℕ → Bool)`, and under `CH` fix a surjection
   `enum : Omega1.{u} → (Σ n : ℕ, ℕ → Fin n → Omega1.{u})`.
2. By transfinite recursion on `α : Omega1.{u}`, construct a decreasing sequence of compact open
   neighborhoods `kunenU α m ⊆ ballCyl α m ∩ Set.Iic α` that captures every Cantor-cluster slice
   arising from earlier enumerated sequences `enum δ` (`δ < α`).
3. Let `KunenPt.{u} hch` carry the generated locally compact Hausdorff topology, and let
   `K := OnePoint (KunenPt.{u} hch)` be its Alexandrov one-point compactification.
4. Establish all six topological clauses of `ContinuousMap.IsKunenCompactum K`:
   compactness and Hausdorffness (from `OnePoint`), scatteredness (least ordinal in any nonempty
   subset meeting `KunenPt`), weight and cardinality `ℵ₁`, and hereditary separability of every
   finite power `Fin n → K` (via the hybrid-closure induction and finite decomposition into
   diagonals, strict-monotone cones, and `OnePoint` slices); norm-dense Dirac span and existence
   of an `ω₁`-indexed semibiorthogonal Dirac system then follow automatically from
   `ContinuousMap.IsKunenCompactum`.

## Main declarations

- `ContinuousMap.exists_isKunenCompactum_of_ch`
-/

@[expose] public section

open Cardinal Filter Set Topology
open scoped OnePoint

universe u

namespace ContinuousMap

section KunenLine

/-! ### 1. Cardinal and order preliminaries on `ω₁` under `CH` -/

private abbrev Omega1 : Type u :=
  (Ordinal.omega 1 : Ordinal.{u}).ToType

private theorem mk_omega1 : #Omega1.{u} = Cardinal.aleph 1 := by
  change #((Ordinal.omega 1 : Ordinal.{u}).ToType) = Cardinal.aleph 1
  rw [← Cardinal.ord_aleph 1, Cardinal.mk_ord_toType]

private theorem nonempty_omega1 : Nonempty Omega1.{u} :=
  Cardinal.mk_ne_zero_iff.mp (by rw [mk_omega1]; exact (Cardinal.aleph_pos 1).ne')

private theorem countable_Iio_omega1 (α : Omega1.{u}) : Countable (Set.Iio α) := by
  let e : Omega1.{u} ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
    (Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm
  have hcnt : Countable (Set.Iio (e α).1) :=
    (Cardinal.countable_Iio_of_lt_omega_one (e α).2).to_subtype
  let f : Set.Iio α → Set.Iio (e α).1 := fun β ↦ ⟨(e β.1).1, e.lt_iff_lt.mpr β.2⟩
  have hf : Function.Injective f := by
    intro β₁ β₂ h
    have h1 : (e β₁.1).1 = (e β₂.1).1 := congrArg (Subtype.val : Set.Iio (e α).1 → Ordinal.{u}) h
    exact Subtype.ext (e.injective (Subtype.ext h1))
  exact hf.countable

private theorem exists_gt_of_countable {S : Set Omega1.{u}} (hS : S.Countable) :
    ∃ γ : Omega1.{u}, ∀ α ∈ S, α < γ := by
  by_contra h
  push Not at h
  have hcov : (Set.univ : Set Omega1.{u}) ⊆ ⋃ α ∈ S, Set.Iic α := by
    intro γ _
    obtain ⟨α, hαS, hγα⟩ := h γ
    exact Set.mem_biUnion hαS hγα
  have hIic_cnt : ∀ α : Omega1.{u}, (Set.Iic α).Countable := fun α ↦ by
    have hEq : Set.Iic α = Set.Iio α ∪ {α} := by
      ext β
      simp [le_iff_lt_or_eq]
    rw [hEq]
    have hIio : Countable (Set.Iio α) := countable_Iio_omega1 α
    exact (Set.countable_coe_iff.mp hIio).union (Set.countable_singleton α)
  have huniv_cnt : (Set.univ : Set Omega1.{u}).Countable :=
    (hS.biUnion fun α _ ↦ hIic_cnt α).mono hcov
  have hcnt : Countable Omega1.{u} := Set.countable_univ_iff.mp huniv_cnt
  have hle : #Omega1.{u} ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [mk_omega1] at hle
  have hlt : (Cardinal.aleph0 : Cardinal.{u}) < Cardinal.aleph 1 := by
    simp
  exact not_lt_of_ge hle hlt

private theorem exists_cantor_injective :
    ∃ f : Omega1.{u} → (ℕ → Bool), Function.Injective f := by
  have hmk : #(ULift.{u} (ℕ → Bool)) = Cardinal.continuum.{u} := by
    rw [Cardinal.mk_uLift, Cardinal.mk_arrow, Cardinal.mk_fintype Bool, Cardinal.mk_nat]
    have hcard : (Fintype.card Bool : Cardinal.{0}) = 2 := by norm_num
    rw [hcard, Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0,
      Cardinal.lift_continuum]
  have hle : #Omega1.{u} ≤ #(ULift.{u} (ℕ → Bool)) := by
    rw [mk_omega1, hmk]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  refine ⟨fun α ↦ (e α).down, fun α₁ α₂ h ↦ e.injective ?_⟩
  exact ULift.ext h

private noncomputable def cantor : Omega1.{u} → (ℕ → Bool) :=
  exists_cantor_injective.choose

private theorem cantor_injective : Function.Injective (cantor.{u}) :=
  exists_cantor_injective.choose_spec

private def cyl (w : List Bool) : Set Omega1.{u} :=
  { β | ∀ i : Fin w.length, cantor β i.1 = w[i] }

private def ballCyl (α : Omega1.{u}) (m : ℕ) : Set Omega1.{u} :=
  { β | ∀ i : ℕ, i < m → cantor β i = cantor α i }

private theorem mem_ballCyl_self (α : Omega1.{u}) (m : ℕ) : α ∈ ballCyl α m :=
  fun _ _ ↦ rfl

private theorem ballCyl_antitone (α : Omega1.{u}) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ballCyl α m₂ ⊆ ballCyl α m₁ :=
  fun _ hβ i hi ↦ hβ i (lt_of_lt_of_le hi hm)

private theorem ballCyl_eq_of_mem {α β : Omega1.{u}} {m : ℕ} (hβ : β ∈ ballCyl α m) :
    ballCyl β m = ballCyl α m := by
  ext γ
  exact ⟨fun hγ i hi ↦ (hγ i hi).trans (hβ i hi),
    fun hγ i hi ↦ (hγ i hi).trans (hβ i hi).symm⟩

private theorem ballCyl_eq_cyl_ofFn (α : Omega1.{u}) (m : ℕ) :
    ballCyl α m = cyl (List.ofFn fun i : Fin m ↦ cantor α i.1) := by
  ext β
  constructor
  · intro h i
    change cantor β i.1 = (List.ofFn fun j : Fin m ↦ cantor α j.1)[i.1]
    rw [List.getElem_ofFn]
    exact h i.1 (by simpa using i.2)
  · intro h i hi
    have hi' : i < (List.ofFn fun j : Fin m ↦ cantor α j.1).length := by simpa using hi
    have hmem := h ⟨i, hi'⟩
    simpa [List.getElem_ofFn] using hmem

private def IsCantorCluster (α : Omega1.{u}) (B : Set Omega1.{u}) : Prop :=
  ∀ m : ℕ, ∃ y ∈ B, y ∈ ballCyl α m

private abbrev SeqSpace : Type u :=
  Σ n : ℕ, ℕ → Fin n → Omega1.{u}

private theorem exists_enum_surjective (hch : Cardinal.ContinuumHypothesis) :
    ∃ f : Omega1.{u} → SeqSpace.{u}, Function.Surjective f := by
  have hch_eq : Cardinal.continuum.{u} = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mp hch
  obtain ⟨α₀⟩ := nonempty_omega1.{u}
  let enc : SeqSpace.{u} → ULift.{u} ℕ × (ULift.{u} ℕ → Omega1.{u}) :=
    fun p ↦ (ULift.up p.1, fun k ↦
      if h : (Nat.unpair k.down).2 < p.1 then
        p.2 (Nat.unpair k.down).1 ⟨(Nat.unpair k.down).2, h⟩
      else α₀)
  have henc_inj : Function.Injective enc := by
    rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    have hn : n₁ = n₂ := congrArg (fun x ↦ x.1.down) h
    subst hn
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext r j
    have hfun := congrArg (fun x ↦ x.2 (ULift.up (Nat.pair r j.1))) h
    simp only [enc, Nat.unpair_pair, j.2, ↓reduceDIte] at hfun
    exact hfun
  have hle_prod : #SeqSpace.{u} ≤ #(ULift.{u} ℕ × (ULift.{u} ℕ → Omega1.{u})) :=
    Cardinal.mk_le_of_injective henc_inj
  have hnat : #(ULift.{u} ℕ) = Cardinal.aleph0.{u} := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hprod : #(ULift.{u} ℕ × (ULift.{u} ℕ → Omega1.{u})) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_arrow, hnat, mk_omega1,
      ← hch_eq, Cardinal.lift_id, Cardinal.lift_id, Cardinal.continuum_power_aleph0,
      Cardinal.aleph0_mul_continuum]
  have hle : #SeqSpace.{u} ≤ #Omega1.{u} := by
    rw [mk_omega1]
    exact hle_prod.trans hprod.le
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hle
  have hne : Nonempty SeqSpace.{u} := ⟨⟨0, fun _ i ↦ i.elim0⟩⟩
  exact ⟨Function.invFun ι, fun s ↦ ⟨ι s, Function.leftInverse_invFun ι.injective s⟩⟩

private noncomputable def enum (hch : Cardinal.ContinuumHypothesis) :
    Omega1.{u} → SeqSpace.{u} :=
  (exists_enum_surjective hch).choose

private theorem enum_surjective (hch : Cardinal.ContinuumHypothesis) :
    Function.Surjective (enum.{u} hch) :=
  (exists_enum_surjective hch).choose_spec

/-! ### 2. Transfinite construction of compact open basic neighborhoods -/

private structure StageParam (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) where
  δ : Set.Iio α
  k : Fin (enum hch δ.1).1
  β : Fin k.1 → Set.Iio α
  m : Fin k.1 → ℕ
  w : Fin (enum hch δ.1).1 → List Bool

private theorem countable_stageParam (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    Countable (StageParam hch α) := by
  have hIio : Countable (Set.Iio α) := countable_Iio_omega1 α
  let enc : StageParam hch α →
      Σ (δ : Set.Iio α) (k : Fin (enum hch δ.1).1),
        (Fin k.1 → Set.Iio α) × (Fin k.1 → ℕ) × (Fin (enum hch δ.1).1 → List Bool) :=
    fun p ↦ ⟨p.δ, p.k, (p.β, p.m, p.w)⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨δ₁, k₁, β₁, m₁, w₁⟩ ⟨δ₂, k₂, β₂, m₂, w₂⟩ h
    dsimp only [enc] at h
    cases h
    rfl
  exact henc_inj.countable

private def sliceSet (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (p : StageParam hch α) : Set Omega1.{u} :=
  { y | y < α ∧ ∃ r : ℕ,
      (∀ j : Fin p.k.1, (enum hch p.δ.1).2 r ⟨j.1, j.2.trans p.k.2⟩ ∈
          ih (p.β j).1 (p.β j).2 (p.m j)) ∧
      (enum hch p.δ.1).2 r p.k = y ∧
      (∀ j : Fin (enum hch p.δ.1).1, p.k.1 < j.1 →
          (enum hch p.δ.1).2 r j ∈ cyl (p.w j)) }

private def ActiveParam (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) : Set (StageParam hch α) :=
  { p | IsCantorCluster α (sliceSet hch α ih p) }

private noncomputable def activeSurj (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (hne : (ActiveParam hch α ih).Nonempty) :
    ℕ → ActiveParam hch α ih :=
  have : Countable (StageParam hch α) := countable_stageParam hch α
  have : Countable (ActiveParam hch α ih) := Subtype.countable
  have : Nonempty (ActiveParam hch α ih) := hne.to_subtype
  (exists_surjective_nat (ActiveParam hch α ih)).choose

private theorem activeSurj_surjective (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (hne : (ActiveParam hch α ih).Nonempty) :
    Function.Surjective (activeSurj hch α ih hne) :=
  have : Countable (StageParam hch α) := countable_stageParam hch α
  have : Countable (ActiveParam hch α ih) := Subtype.countable
  have : Nonempty (ActiveParam hch α ih) := hne.to_subtype
  (exists_surjective_nat (ActiveParam hch α ih)).choose_spec

private noncomputable def activePt (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (hne : (ActiveParam hch α ih).Nonempty) (j : ℕ) :
    Omega1.{u} :=
  ((activeSurj hch α ih hne (Nat.unpair j).1).2 j).choose

private theorem activePt_spec (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (hne : (ActiveParam hch α ih).Nonempty) (j : ℕ) :
    activePt hch α ih hne j ∈
        sliceSet hch α ih (activeSurj hch α ih hne (Nat.unpair j).1).1 ∧
      activePt hch α ih hne j ∈ ballCyl α j :=
  ((activeSurj hch α ih hne (Nat.unpair j).1).2 j).choose_spec

private theorem activePt_lt (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) (hne : (ActiveParam hch α ih).Nonempty) (j : ℕ) :
    activePt hch α ih hne j < α :=
  (activePt_spec hch α ih hne j).1.1

private noncomputable def kunenStep (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    (ih : ∀ β < α, ℕ → Set Omega1.{u}) : ℕ → Set Omega1.{u} := by
  classical
  exact if hne : (ActiveParam hch α ih).Nonempty then
    fun m ↦ {α} ∪ ⋃ (j : ℕ) (_ : m ≤ j),
      ih (activePt hch α ih hne j) (activePt_lt hch α ih hne j) j
  else
    fun _ ↦ {α}

private noncomputable def kunenU (hch : Cardinal.ContinuumHypothesis) :
    Omega1.{u} → ℕ → Set Omega1.{u} :=
  WellFounded.fix wellFounded_lt (kunenStep hch)

private theorem kunenU_eq_step (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    kunenU hch α = kunenStep hch α (fun β _ ↦ kunenU hch β) :=
  WellFounded.fix_eq wellFounded_lt (kunenStep hch) α

private theorem mem_kunenU_self (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) (m : ℕ) :
    α ∈ kunenU hch α m := by
  rw [kunenU_eq_step]
  unfold kunenStep
  split_ifs <;> simp

private theorem kunenU_subset_Iic (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    ∀ m : ℕ, kunenU hch α m ⊆ Set.Iic α :=
  wellFounded_lt.induction (C := fun α ↦ ∀ m : ℕ, kunenU hch α m ⊆ Set.Iic α) α fun α ih m y hy ↦ by
    rw [kunenU_eq_step] at hy
    unfold kunenStep at hy
    split_ifs at hy with hne
    · rcases hy with hy | hy
      · rw [Set.mem_singleton_iff] at hy
        exact hy.le
      · simp only [Set.mem_iUnion] at hy
        obtain ⟨j, -, hyj⟩ := hy
        have hlt := activePt_lt hch α (fun β _ ↦ kunenU hch β) hne j
        exact (ih _ hlt j hyj).trans hlt.le
    · rw [Set.mem_singleton_iff] at hy
      exact hy.le

private theorem kunenU_subset_ballCyl (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    ∀ m : ℕ, kunenU hch α m ⊆ ballCyl α m :=
  wellFounded_lt.induction (C := fun α ↦ ∀ m : ℕ, kunenU hch α m ⊆ ballCyl α m) α
    fun α ih m y hy ↦ by
    rw [kunenU_eq_step] at hy
    unfold kunenStep at hy
    split_ifs at hy with hne
    · rcases hy with hy | hy
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact mem_ballCyl_self α m
      · simp only [Set.mem_iUnion] at hy
        obtain ⟨j, hmj, hyj⟩ := hy
        have hlt := activePt_lt hch α (fun β _ ↦ kunenU hch β) hne j
        have hball := (activePt_spec hch α (fun β _ ↦ kunenU hch β) hne j).2
        have hy_xj : y ∈ ballCyl (activePt hch α (fun β _ ↦ kunenU hch β) hne j) j :=
          ih _ hlt j hyj
        rw [ballCyl_eq_of_mem hball] at hy_xj
        exact ballCyl_antitone α hmj hy_xj
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact mem_ballCyl_self α m

private theorem kunenU_antitone (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u})
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : kunenU hch α m₂ ⊆ kunenU hch α m₁ := by
  intro y hy
  rw [kunenU_eq_step] at hy ⊢
  unfold kunenStep at hy ⊢
  split_ifs at hy ⊢ with hne
  · rcases hy with rfl | hy
    · exact Or.inl rfl
    · right
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨j, hmj, hyj⟩ := hy
      exact ⟨j, hm.trans hmj, hyj⟩
  · exact hy

private theorem exists_kunenU_subset_of_mem (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    ∀ (m : ℕ) {y : Omega1.{u}}, y ∈ kunenU hch α m → ∃ k : ℕ, kunenU hch y k ⊆ kunenU hch α m :=
  wellFounded_lt.induction
    (C := fun α ↦ ∀ (m : ℕ) {y : Omega1.{u}},
      y ∈ kunenU hch α m → ∃ k : ℕ, kunenU hch y k ⊆ kunenU hch α m)
    α fun α ih m y hy ↦ by
    by_cases hyα : y = α
    · subst hyα
      exact ⟨m, Subset.rfl⟩
    · have hy' := hy
      rw [kunenU_eq_step] at hy'
      unfold kunenStep at hy'
      split_ifs at hy' with hne
      · rcases hy' with rfl | hy'
        · exact (hyα rfl).elim
        · simp only [Set.mem_iUnion] at hy'
          obtain ⟨j, hmj, hyj⟩ := hy'
          have hlt := activePt_lt hch α (fun β _ ↦ kunenU hch β) hne j
          obtain ⟨k, hk⟩ := ih _ hlt j hyj
          refine ⟨k, fun z hz ↦ ?_⟩
          rw [kunenU_eq_step]
          unfold kunenStep
          simp only [hne, ↓reduceDIte]
          right
          exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hmj, hk hz⟩⟩
      · rw [Set.mem_singleton_iff] at hy'
        exact (hyα hy').elim

/-! ### 3. Locally compact Hausdorff topology on `KunenPt hch` -/

private structure KunenPt (_hch : Cardinal.ContinuumHypothesis) : Type u where
  val : Omega1.{u}

private noncomputable def kunenU' (hch : Cardinal.ContinuumHypothesis) (x : KunenPt.{u} hch)
    (m : ℕ) : Set (KunenPt.{u} hch) :=
  KunenPt.val ⁻¹' kunenU.{u} hch x.val m

private noncomputable def kunenBasis' (hch : Cardinal.ContinuumHypothesis) :
    Set (Set (KunenPt.{u} hch)) :=
  Set.range fun p : KunenPt.{u} hch × ℕ ↦ kunenU' hch p.1 p.2

private noncomputable instance instTopologicalSpaceKunenPt (hch : Cardinal.ContinuumHypothesis) :
    TopologicalSpace (KunenPt.{u} hch) :=
  TopologicalSpace.generateFrom (kunenBasis'.{u} hch)

private theorem isTopologicalBasis_kunenBasis' (hch : Cardinal.ContinuumHypothesis) :
    TopologicalSpace.IsTopologicalBasis (kunenBasis'.{u} hch) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨⟨x₁, m₁⟩, rfl⟩ _ ⟨⟨x₂, m₂⟩, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨k₁, hk₁⟩ := exists_kunenU_subset_of_mem hch x₁.val m₁ hy₁
    obtain ⟨k₂, hk₂⟩ := exists_kunenU_subset_of_mem hch x₂.val m₂ hy₂
    refine ⟨kunenU' hch y (max k₁ k₂), ⟨(y, max k₁ k₂), rfl⟩, mem_kunenU_self hch y.val _, ?_⟩
    intro z hz
    exact ⟨hk₁ (kunenU_antitone hch y.val (le_max_left k₁ k₂) hz),
      hk₂ (kunenU_antitone hch y.val (le_max_right k₁ k₂) hz)⟩
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨kunenU' hch x 0, ⟨(x, 0), rfl⟩, mem_kunenU_self hch x.val 0⟩

private theorem mem_kunenU'_self (hch : Cardinal.ContinuumHypothesis) (x : KunenPt.{u} hch)
    (m : ℕ) : x ∈ kunenU' hch x m :=
  mem_kunenU_self hch x.val m

private theorem isOpen_kunenU' (hch : Cardinal.ContinuumHypothesis) (x : KunenPt.{u} hch)
    (m : ℕ) : IsOpen (kunenU' hch x m) :=
  (isTopologicalBasis_kunenBasis' hch).isOpen ⟨(x, m), rfl⟩

private theorem exists_kunenU'_subset_of_isOpen (hch : Cardinal.ContinuumHypothesis)
    {V : Set (KunenPt.{u} hch)} (hV : IsOpen V) {x : KunenPt.{u} hch} (hx : x ∈ V) :
    ∃ m : ℕ, kunenU' hch x m ⊆ V := by
  obtain ⟨_, ⟨⟨y, n⟩, rfl⟩, hxy, hyV⟩ :=
    (isTopologicalBasis_kunenBasis' hch).isOpen_iff.mp hV x hx
  obtain ⟨m, hm⟩ := exists_kunenU_subset_of_mem hch y.val n hxy
  exact ⟨m, fun z hz ↦ hyV (hm hz)⟩

private instance instT2SpaceKunenPt (hch : Cardinal.ContinuumHypothesis) :
    T2Space (KunenPt.{u} hch) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hval : x.val ≠ y.val := fun h ↦ hxy (by cases x; cases y; simpa using h)
  have hne : cantor x.val ≠ cantor y.val := fun h ↦ hval (cantor_injective h)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, cantor x.val i ≠ cantor y.val i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine ⟨kunenU' hch x (i + 1), kunenU' hch y (i + 1),
    isOpen_kunenU' hch x (i + 1), isOpen_kunenU' hch y (i + 1),
    mem_kunenU'_self hch x (i + 1), mem_kunenU'_self hch y (i + 1), ?_⟩
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hzx' := kunenU_subset_ballCyl hch x.val (i + 1) hzx i (Nat.lt_succ_self i)
  have hzy' := kunenU_subset_ballCyl hch y.val (i + 1) hzy i (Nat.lt_succ_self i)
  exact hi (hzx'.symm.trans hzy')

private theorem isCompact_kunenU' (hch : Cardinal.ContinuumHypothesis) (α : Omega1.{u}) :
    ∀ m : ℕ, IsCompact (kunenU'.{u} hch ⟨α⟩ m) :=
  wellFounded_lt.induction (C := fun α ↦ ∀ m : ℕ, IsCompact (kunenU'.{u} hch ⟨α⟩ m)) α
    fun α ih m ↦ by
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hcov
    have hα_mem : (⟨α⟩ : KunenPt.{u} hch) ∈ ⋃ i, U i := hcov (mem_kunenU'_self hch ⟨α⟩ m)
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hα_mem
    obtain ⟨N, hN⟩ := exists_kunenU'_subset_of_isOpen hch (hU_open i₀) hi₀
    have hstep := kunenU_eq_step hch α
    unfold kunenStep at hstep
    split_ifs at hstep with hne
    · have hfin : ∀ j : ℕ, j ∈ Finset.Ico m N →
          ∃ F : Finset ι, kunenU'.{u} hch ⟨activePt hch α (fun β _ ↦ kunenU hch β) hne j⟩ j ⊆
            ⋃ i ∈ F, U i := by
        intro j hj
        have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
        have hlt := activePt_lt hch α (fun β _ ↦ kunenU hch β) hne j
        have hsub : kunenU'.{u} hch ⟨activePt hch α (fun β _ ↦ kunenU hch β) hne j⟩ j ⊆
            ⋃ i, U i := by
          intro z hz
          apply hcov
          change z.val ∈ kunenU hch α m
          rw [hstep]
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hmj, hz⟩⟩)
        exact (ih _ hlt j).elim_finite_subcover U hU_open hsub
      choose F hF using hfin
      classical
      refine ⟨insert i₀ ((Finset.Ico m N).attach.biUnion fun j ↦ F j.1 j.2), fun z hz ↦ ?_⟩
      change z.val ∈ kunenU hch α m at hz
      rw [hstep] at hz
      rcases hz with hzα | hz
      · have hz_eq : z = ⟨α⟩ := by cases z; simpa using hzα
        subst hz_eq
        exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
      · simp only [Set.mem_iUnion] at hz
        obtain ⟨j, hmj, hzj⟩ := hz
        by_cases hjN : j < N
        · have hjIco : j ∈ Finset.Ico m N := Finset.mem_Ico.mpr ⟨hmj, hjN⟩
          obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp (hF j hjIco hzj)
          refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem ?_, hzi⟩
          exact Finset.mem_biUnion.mpr ⟨⟨j, hjIco⟩, Finset.mem_attach _ _, hiF⟩
        · have hNj : N ≤ j := Nat.le_of_not_lt hjN
          have hzN : z ∈ kunenU'.{u} hch ⟨α⟩ N := by
            change z.val ∈ kunenU hch α N
            rw [hstep]
            exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hNj, hzj⟩⟩)
          exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hN hzN⟩
    · refine ⟨{i₀}, fun z hz ↦ ?_⟩
      change z.val ∈ kunenU hch α m at hz
      rw [hstep, Set.mem_singleton_iff] at hz
      have hz_eq : z = ⟨α⟩ := by cases z; simpa using hz
      subst hz_eq
      exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, hi₀⟩

private instance instWeaklyLocallyCompactSpaceKunenPt (hch : Cardinal.ContinuumHypothesis) :
    WeaklyLocallyCompactSpace (KunenPt.{u} hch) where
  exists_compact_mem_nhds x :=
    ⟨kunenU' hch x 0, isCompact_kunenU' hch x.val 0,
      (isOpen_kunenU' hch x 0).mem_nhds (mem_kunenU'_self hch x 0)⟩

/-! ### 4. Key closure lemma and hereditary separability of all finite powers -/

private theorem keyClosure_seq (hch : Cardinal.ContinuumHypothesis) (δ : Omega1.{u}) :
    let n := (enum hch δ).1
    let f := (enum hch δ).2
    ∃ γ : Omega1.{u},
      ∀ (p : Fin n → Omega1.{u}),
        StrictMono p →
        (∀ i : Fin n, γ ≤ p i) →
        (∀ w : Fin n → List Bool, (∀ j : Fin n, p j ∈ cyl (w j)) →
          ∃ r : ℕ, ∀ j : Fin n, f r j ∈ cyl (w j)) →
        ∀ m : Fin n → ℕ, ∃ r : ℕ, ∀ j : Fin n, f r j ∈ kunenU hch (p j) (m j) := by
  intro n f
  let S : Set Omega1.{u} :=
    {δ} ∪ Set.range (fun q : ℕ × Fin n ↦ f q.1 q.2)
  have hS_cnt : S.Countable :=
    (Set.countable_singleton δ).union (Set.countable_range _)
  obtain ⟨γ, hγ⟩ := exists_gt_of_countable hS_cnt
  refine ⟨γ, fun p hp_mono hp_ge hp_cantor ↦ ?_⟩
  have hδ_lt_γ : δ < γ := hγ δ (Or.inl rfl)
  have hf_lt_γ : ∀ (r : ℕ) (j : Fin n), f r j < γ := fun r j ↦
    hγ (f r j) (Or.inr ⟨(r, j), rfl⟩)
  have hHybrid : ∀ (k : ℕ) (hk : k ≤ n),
      ∀ (m : Fin k → ℕ) (w : Fin n → List Bool),
        (∀ j : Fin n, k ≤ j.1 → p j ∈ cyl (w j)) →
        ∃ r : ℕ,
          (∀ j : Fin k, f r ⟨j.1, j.2.trans_le hk⟩ ∈
            kunenU hch (p ⟨j.1, j.2.trans_le hk⟩) (m j)) ∧
          (∀ j : Fin n, k ≤ j.1 → f r j ∈ cyl (w j)) := by
    intro k
    induction k with
    | zero =>
      intro _ m w hw
      obtain ⟨r, hr⟩ := hp_cantor w (fun j ↦ hw j (Nat.zero_le j.1))
      exact ⟨r, fun j ↦ j.elim0, fun j _ ↦ hr j⟩
    | succ k ih =>
      intro hk1 m' w' hw'
      have hk : k < n := hk1
      have hk_le : k ≤ n := hk.le
      let kFin : Fin n := ⟨k, hk⟩
      let α : Omega1.{u} := p kFin
      have hδ_lt_α : δ < α := hδ_lt_γ.trans_le (hp_ge kFin)
      let param : StageParam hch α :=
        { δ := ⟨δ, hδ_lt_α⟩
          k := kFin
          β := fun j ↦ ⟨p ⟨j.1, j.2.trans hk⟩, hp_mono (show (⟨j.1, j.2.trans hk⟩ : Fin n) < kFin
            from j.2)⟩
          m := fun j ↦ m' ⟨j.1, j.2.trans (Nat.lt_succ_self k)⟩
          w := w' }
      have hactive : param ∈ ActiveParam hch α (fun β _ ↦ kunenU hch β) := by
        intro M
        let wM : List Bool := List.ofFn fun i : Fin M ↦ cantor α i.1
        let wTest : Fin n → List Bool := fun j ↦ if j.1 = k then wM else w' j
        have hwTest : ∀ j : Fin n, k ≤ j.1 → p j ∈ cyl (wTest j) := by
          intro j hj
          by_cases hjk : j.1 = k
          · have hj_eq : j = kFin := Fin.ext hjk
            subst hj_eq
            simp only [wTest, kFin, ↓reduceIte, wM, ← ballCyl_eq_cyl_ofFn]
            exact mem_ballCyl_self α M
          · simp only [wTest, hjk, ↓reduceIte]
            exact hw' j (Nat.succ_le_of_lt (lt_of_le_of_ne hj (Ne.symm hjk)))
        obtain ⟨r, hr_lt, hr_ge⟩ := ih hk_le param.m wTest hwTest
        refine ⟨f r kFin, ?_, ?_⟩
        · refine ⟨(hf_lt_γ r kFin).trans_le (hp_ge kFin), r, ?_, rfl, ?_⟩
          · intro j
            exact hr_lt j
          · intro j hj
            have hne : j.1 ≠ k := ne_of_gt hj
            have hmem := hr_ge j (le_of_lt hj)
            simp only [wTest, hne, ↓reduceIte] at hmem
            exact hmem
        · have hmem := hr_ge kFin le_rfl
          simp only [wTest, kFin, ↓reduceIte, wM, ← ballCyl_eq_cyl_ofFn] at hmem
          exact hmem
      have hne : (ActiveParam hch α (fun β _ ↦ kunenU hch β)).Nonempty := ⟨param, hactive⟩
      obtain ⟨a, ha⟩ := activeSurj_surjective hch α (fun β _ ↦ kunenU hch β) hne ⟨param, hactive⟩
      let N : ℕ := m' ⟨k, Nat.lt_succ_self k⟩
      let j₀ : ℕ := Nat.pair a N
      have hNj₀ : N ≤ j₀ := Nat.right_le_pair a N
      have hspec := activePt_spec hch α (fun β _ ↦ kunenU hch β) hne j₀
      have hsurj_eq : activeSurj hch α (fun β _ ↦ kunenU hch β) hne (Nat.unpair j₀).1 =
          ⟨param, hactive⟩ := by
        rw [Nat.unpair_pair, ha]
      have hslice : activePt hch α (fun β _ ↦ kunenU hch β) hne j₀ ∈
          sliceSet hch α (fun β _ ↦ kunenU hch β) param := by
        simpa [hsurj_eq] using hspec.1
      obtain ⟨-, r, hr_lt, hr_eq, hr_gt⟩ := hslice
      have hr_eq' : f r kFin = activePt hch α (fun β _ ↦ kunenU hch β) hne j₀ := hr_eq
      have hxj₀_mem : activePt hch α (fun β _ ↦ kunenU hch β) hne j₀ ∈ kunenU hch α N := by
        rw [kunenU_eq_step]
        unfold kunenStep
        simp only [hne, ↓reduceDIte]
        right
        exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hNj₀, mem_kunenU_self hch _ j₀⟩⟩
      refine ⟨r, ?_, fun j hj ↦ hr_gt j hj⟩
      intro j
      by_cases hjk : j.1 < k
      · exact hr_lt ⟨j.1, hjk⟩
      · have hjeq : j.1 = k := le_antisymm (Nat.le_of_lt_succ j.2) (Nat.le_of_not_lt hjk)
        have hj_fin : (⟨j.1, j.2.trans_le hk1⟩ : Fin n) = kFin := Fin.ext hjeq
        have hj_fin' : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
        rw [hj_fin, hj_fin', hr_eq']
        exact hxj₀_mem
  intro m
  obtain ⟨r, hr, -⟩ := hHybrid n le_rfl m (fun _ ↦ []) fun j hj ↦ (not_le_of_gt j.2 hj).elim
  exact ⟨r, fun j ↦ hr j⟩

private theorem keyClosure (hch : Cardinal.ContinuumHypothesis) (n : ℕ)
    (f : ℕ → Fin n → Omega1.{u}) :
    ∃ γ : Omega1.{u},
      ∀ (p : Fin n → Omega1.{u}),
        StrictMono p →
        (∀ i : Fin n, γ ≤ p i) →
        (∀ w : Fin n → List Bool, (∀ j : Fin n, p j ∈ cyl (w j)) →
          ∃ r : ℕ, ∀ j : Fin n, f r j ∈ cyl (w j)) →
        ∀ m : Fin n → ℕ, ∃ r : ℕ, ∀ j : Fin n, f r j ∈ kunenU hch (p j) (m j) := by
  obtain ⟨δ, hδ⟩ := enum_surjective hch ⟨n, f⟩
  have h := keyClosure_seq hch δ
  dsimp only at h
  rw [hδ] at h
  exact h

private theorem isEmbedding_of_continuous_retract {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {j : X → Z} {inv : Y → Z}
    (hf : Continuous f) (hj : Topology.IsEmbedding j) (hinv : Continuous inv)
    (hcomp : ∀ x, inv (f x) = j x) : Topology.IsEmbedding f := by
  refine ⟨⟨?_⟩, fun x₁ x₂ h ↦ hj.injective (by rw [← hcomp x₁, ← hcomp x₂, h])⟩
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (hj.eq_induced ▸ hU)
    refine isOpen_induced_iff.mpr ⟨inv ⁻¹' W, hW_open.preimage hinv, ?_⟩
    ext x
    change inv (f x) ∈ W ↔ x ∈ U
    rw [hcomp x, ← hW_eq]
    rfl
  · obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    exact hV_open.preimage hf

private theorem isHereditarilySeparable_of_countable_union {X ι : Type*} [TopologicalSpace X]
    [Countable ι] (A : ι → Set X) (hcov : ⋃ i, A i = Set.univ)
    (hA : ∀ i, TopologicalSpace.IsHereditarilySeparable (A i)) :
    TopologicalSpace.IsHereditarilySeparable X := by
  refine ⟨fun Y ↦ ?_⟩
  have hsep : ∀ i : ι, ∃ D : Set Y, D.Countable ∧
      ∀ y : Y, y.1 ∈ A i → y ∈ closure D := by
    intro i
    let Yi : Set (A i) := { a | a.1 ∈ Y }
    have : TopologicalSpace.SeparableSpace Yi := (hA i).separableSpace_subtype Yi
    obtain ⟨Di, hDi_cnt, hDi_dense⟩ := TopologicalSpace.exists_countable_dense Yi
    let gi : Yi → Y := fun a ↦ ⟨a.1.1, a.2⟩
    have hgi_cont : Continuous gi :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine ⟨gi '' Di, hDi_cnt.image gi, fun y hyAi ↦ ?_⟩
    rw [mem_closure_iff]
    intro W hW_open hyW
    let z : Yi := ⟨⟨y.1, hyAi⟩, y.2⟩
    have hz : z ∈ gi ⁻¹' W := hyW
    obtain ⟨d, hdW, hdDi⟩ := hDi_dense.inter_open_nonempty (gi ⁻¹' W) (hW_open.preimage hgi_cont)
      ⟨z, hz⟩
    exact ⟨gi d, hdW, ⟨d, hdDi, rfl⟩⟩
  choose D hD_cnt hD_cl using hsep
  refine ⟨⟨⋃ i, D i, Set.countable_iUnion hD_cnt, fun y ↦ ?_⟩⟩
  have hy_mem : y.1 ∈ ⋃ i, A i := hcov ▸ Set.mem_univ y.1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
  exact closure_mono (Set.subset_iUnion D i) (hD_cl i y hi)

private theorem isHereditarilySeparable_fin_kunenPt (hch : Cardinal.ContinuumHypothesis) :
    ∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → KunenPt.{u} hch)
  | 0 => inferInstance
  | n + 1 => by
    have : TopologicalSpace.IsHereditarilySeparable (Fin n → KunenPt.{u} hch) :=
      isHereditarilySeparable_fin_kunenPt hch n
    let MonoCone : Set (Fin (n + 1) → KunenPt.{u} hch) :=
      { q | StrictMono fun i ↦ (q i).val }
    have hMono : TopologicalSpace.IsHereditarilySeparable MonoCone := by
      refine ⟨fun S ↦ ?_⟩
      by_cases hSne : S.Nonempty
      · let valOf : S → Fin (n + 1) → Omega1.{u} := fun s i ↦ (s.1.1 i).val
        let Φ : S → Fin (n + 1) → ℕ → Bool := fun s i ↦ cantor (valOf s i)
        have : TopologicalSpace.SeparableSpace (Set.range Φ) := inferInstance
        obtain ⟨E, hE_cnt, hE_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range Φ)
        obtain ⟨s₀, hs₀⟩ := hSne
        have hEne : E.Nonempty := by
          obtain ⟨y, -, hyE⟩ := hE_dense.inter_open_nonempty Set.univ isOpen_univ
            ⟨⟨Φ ⟨s₀, hs₀⟩, ⟨⟨s₀, hs₀⟩, rfl⟩⟩, trivial⟩
          exact ⟨y, hyE⟩
        obtain ⟨e, he_eq⟩ := hE_cnt.exists_eq_range hEne
        have hg_ex : ∀ r : ℕ, ∃ s : S, Φ s = (e r).1 := fun r ↦ (e r).2
        choose g hg using hg_ex
        let f : ℕ → Fin (n + 1) → Omega1.{u} := fun r ↦ valOf (g r)
        obtain ⟨γ, hγ⟩ := keyClosure hch (n + 1) f
        have hcantor_all : ∀ (s : S) (w : Fin (n + 1) → List Bool),
            (∀ j : Fin (n + 1), valOf s j ∈ cyl (w j)) →
            ∃ r : ℕ, ∀ j : Fin (n + 1), f r j ∈ cyl (w j) := by
          intro s w hw
          let W : Set (Fin (n + 1) → ℕ → Bool) :=
            { c | ∀ j : Fin (n + 1), ∀ i : Fin (w j).length, c j i.1 = (w j)[i] }
          have hW_open : IsOpen W := by
            have hEq : W = ⋂ j : Fin (n + 1), ⋂ i : Fin (w j).length,
                { c : Fin (n + 1) → ℕ → Bool | c j i.1 = (w j)[i] } := by
              ext c
              simp [W]
            rw [hEq]
            refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun i ↦ ?_
            have hcont : Continuous (fun c : Fin (n + 1) → ℕ → Bool ↦ c j i.1) :=
              (continuous_apply (A := fun _ : ℕ ↦ Bool) i.1).comp
                (continuous_apply (A := fun _ : Fin (n + 1) ↦ ℕ → Bool) j)
            exact (isOpen_discrete ({(w j)[i]} : Set Bool)).preimage hcont
          have hΦsW : (⟨Φ s, ⟨s, rfl⟩⟩ : Set.range Φ) ∈ Subtype.val ⁻¹' W := by
            intro j i
            exact hw j i
          obtain ⟨y, hyW, hyE⟩ := hE_dense.inter_open_nonempty (Subtype.val ⁻¹' W)
            (hW_open.preimage continuous_subtype_val) ⟨⟨Φ s, ⟨s, rfl⟩⟩, hΦsW⟩
          rw [he_eq] at hyE
          obtain ⟨r, rfl⟩ := hyE
          refine ⟨r, fun j i ↦ ?_⟩
          have hrW : Φ (g r) j i.1 = (w j)[i] := by
            rw [hg r]
            exact hyW j i
          exact hrW
        have hHyp : ∀ p : Fin (n + 1) × Set.Iio γ,
            ∃ D : Set S, D.Countable ∧
              ∀ s : S, valOf s p.1 = p.2.1 → s ∈ closure D := by
          intro ⟨i, β⟩
          let H : Set S := { s | valOf s i = β.1 }
          let jMap : H → Fin (n + 1) → KunenPt.{u} hch := fun s ↦ s.1.1.1
          have hjEmb : Topology.IsEmbedding jMap :=
            Topology.IsEmbedding.subtypeVal.comp
              (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
          let del : H → Fin n → KunenPt.{u} hch := fun s k ↦ jMap s (i.succAbove k)
          have hdel_cont : Continuous del :=
            continuous_pi fun k ↦ (continuous_apply _).comp hjEmb.continuous
          let ins : (Fin n → KunenPt.{u} hch) → Fin (n + 1) → KunenPt.{u} hch :=
            fun r ↦ i.insertNth ⟨β.1⟩ r
          have hins_cont : Continuous ins := by
            refine continuous_pi fun l ↦ ?_
            by_cases hli : l = i
            · subst l
              simpa [ins, Fin.insertNth_apply_same] using continuous_const
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hli
              simpa [ins, Fin.insertNth_apply_succAbove] using continuous_apply k
          have hcomp : ∀ s : H, ins (del s) = jMap s := by
            intro s
            funext l
            by_cases hli : l = i
            · subst l
              simp only [ins, Fin.insertNth_apply_same]
              have hval : (jMap s i).val = β.1 := s.2
              cases hpt : jMap s i with
              | mk v =>
                rw [hpt] at hval
                exact congrArg KunenPt.mk hval.symm
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hli
              simp [ins, del, Fin.insertNth_apply_succAbove]
          have hdel_emb : Topology.IsEmbedding del :=
            isEmbedding_of_continuous_retract hdel_cont hjEmb hins_cont hcomp
          have : TopologicalSpace.IsHereditarilySeparable H := hdel_emb.isHereditarilySeparable
          have : TopologicalSpace.SeparableSpace H := inferInstance
          obtain ⟨DH, hDH_cnt, hDH_dense⟩ := TopologicalSpace.exists_countable_dense H
          refine ⟨Subtype.val '' DH, hDH_cnt.image Subtype.val, fun s hs ↦ ?_⟩
          rw [mem_closure_iff]
          intro U hU_open hsU
          obtain ⟨d, hdU, hdDH⟩ := hDH_dense.inter_open_nonempty
            (Subtype.val ⁻¹' U) (hU_open.preimage continuous_subtype_val) ⟨⟨s, hs⟩, hsU⟩
          exact ⟨d.1, hdU, ⟨d, hdDH, rfl⟩⟩
        choose DH hDH_cnt hDH_cl using hHyp
        have hIio : Countable (Set.Iio γ) := countable_Iio_omega1 γ
        let D : Set S := Set.range g ∪ ⋃ p : Fin (n + 1) × Set.Iio γ, DH p
        have hD_cnt : D.Countable :=
          (Set.countable_range g).union (Set.countable_iUnion hDH_cnt)
        refine ⟨⟨D, hD_cnt, fun s ↦ ?_⟩⟩
        by_cases hlow : ∃ i : Fin (n + 1), valOf s i < γ
        · obtain ⟨i, hi⟩ := hlow
          have hcl := hDH_cl (i, ⟨valOf s i, hi⟩) s rfl
          exact closure_mono (Set.subset_union_of_subset_right
            (Set.subset_iUnion DH (i, ⟨valOf s i, hi⟩)) _) hcl
        · push Not at hlow
          rw [mem_closure_iff]
          intro U hU_open hsU
          have hEmbS : Topology.IsEmbedding (fun t : S ↦ t.1.1) :=
            Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
          obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (hEmbS.eq_induced ▸ hU_open)
          have hsW : s.1.1 ∈ W := by
            rw [← hW_eq] at hsU
            exact hsU
          obtain ⟨u, hu, huW⟩ := isOpen_pi_iff'.mp hW_open s.1.1 hsW
          have hm_ex : ∀ j : Fin (n + 1), ∃ m : ℕ, kunenU' hch (s.1.1 j) m ⊆ u j := fun j ↦
            exists_kunenU'_subset_of_isOpen hch (hu j).1 (hu j).2
          choose m hm using hm_ex
          obtain ⟨r, hr⟩ := hγ (valOf s) s.1.2 hlow (hcantor_all s) m
          have hgrW : (g r).1.1 ∈ W := huW fun j _ ↦ hm j (hr j)
          have hgrU : g r ∈ U := by
            rw [← hW_eq]
            exact hgrW
          exact ⟨g r, hgrU, Or.inl ⟨r, rfl⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        infer_instance
    let ι := { p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2 } ⊕ Equiv.Perm (Fin (n + 1))
    let A : ι → Set (Fin (n + 1) → KunenPt.{u} hch)
      | Sum.inl ⟨(i, j), _⟩ => { q | q i = q j }
      | Sum.inr σ => { q | StrictMono fun i ↦ (q (σ i)).val }
    refine isHereditarilySeparable_of_countable_union A ?_ ?_
    · ext q
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hinj : Function.Injective q
      · let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort fun i ↦ (q i).val
        refine ⟨Sum.inr σ, ?_⟩
        have hmono : Monotone ((fun i ↦ (q i).val) ∘ σ) := Tuple.monotone_sort _
        have hval_inj : Function.Injective (fun i ↦ (q i).val) := fun i₁ i₂ h ↦ by
          dsimp only at h
          apply hinj
          cases h1 : q i₁ with
          | mk v₁ =>
            cases h2 : q i₂ with
            | mk v₂ =>
              rw [h1, h2] at h
              exact congrArg KunenPt.mk h
        exact hmono.strictMono_of_injective (hval_inj.comp σ.injective)
      · unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨i, j, hqij, hij⟩ := hinj
        exact ⟨Sum.inl ⟨(i, j), hij⟩, hqij⟩
    · rintro (⟨⟨i, j⟩, hij⟩ | σ)
      · obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij
        let del : A (Sum.inl ⟨(i, j), hij⟩) → Fin n → KunenPt.{u} hch :=
          fun q k ↦ q.1 (j.succAbove k)
        have hdel_cont : Continuous del :=
          continuous_pi fun k ↦ (continuous_apply _).comp continuous_subtype_val
        let ins : (Fin n → KunenPt.{u} hch) → Fin (n + 1) → KunenPt.{u} hch :=
          fun r ↦ j.insertNth (r k₀) r
        have hins_cont : Continuous ins := by
          refine continuous_pi fun l ↦ ?_
          by_cases hlj : l = j
          · subst l
            simpa [ins, Fin.insertNth_apply_same] using continuous_apply k₀
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
            simpa [ins, Fin.insertNth_apply_succAbove] using continuous_apply k
        have hcomp : ∀ q : A (Sum.inl ⟨(i, j), hij⟩), ins (del q) = q.1 := by
          intro q
          funext l
          by_cases hlj : l = j
          · subst l
            simp only [ins, del, Fin.insertNth_apply_same, hk₀]
            exact q.2
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
            simp [ins, del, Fin.insertNth_apply_succAbove]
        exact (isEmbedding_of_continuous_retract hdel_cont Topology.IsEmbedding.subtypeVal
          hins_cont hcomp).isHereditarilySeparable
      · let e : A (Sum.inr σ) ≃ₜ MonoCone :=
          { toFun := fun q ↦ ⟨fun i ↦ q.1 (σ i), q.2⟩
            invFun := fun q ↦ ⟨fun i ↦ q.1 (σ.symm i), by
              change StrictMono fun i ↦ (q.1 (σ.symm (σ i))).val
              have hq : StrictMono fun i ↦ (q.1 i).val := q.2
              simpa only [Equiv.symm_apply_apply] using hq⟩
            left_inv := fun q ↦ Subtype.ext (funext fun i ↦ by simp)
            right_inv := fun q ↦ Subtype.ext (funext fun i ↦ by simp)
            continuous_toFun := by
              refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
              exact (continuous_apply (σ i)).comp continuous_subtype_val
            continuous_invFun := by
              refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
              exact (continuous_apply (σ.symm i)).comp continuous_subtype_val }
        exact (e.isHereditarilySeparable_iff).mpr hMono

private theorem isHereditarilySeparable_fin_onePoint (hch : Cardinal.ContinuumHypothesis)
    (n : ℕ) : TopologicalSpace.IsHereditarilySeparable (Fin n → OnePoint (KunenPt.{u} hch)) := by
  let slice : Finset (Fin n) → Set (Fin n → OnePoint (KunenPt.{u} hch)) :=
    fun I ↦ { p | ∀ i : Fin n, p i ≠ ∞ ↔ i ∈ I }
  refine isHereditarilySeparable_of_countable_union slice ?_ ?_
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    refine ⟨Finset.univ.filter fun i : Fin n ↦ p i ≠ ∞, fun i ↦ ?_⟩
    simp
  · intro I
    have : TopologicalSpace.IsHereditarilySeparable (Fin I.card → KunenPt.{u} hch) :=
      isHereditarilySeparable_fin_kunenPt.{u} hch I.card
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    have hcoe_ex : ∀ (p : slice I) (k : Fin I.card),
        ∃ x : KunenPt.{u} hch, (x : OnePoint (KunenPt.{u} hch)) = p.1 (eI k).1 := by
      intro p k
      have hne : p.1 (eI k).1 ≠ ∞ := (p.2 (eI k).1).mpr (eI k).2
      cases hval : p.1 (eI k).1 with
      | infty => exact (hne hval).elim
      | coe x => exact ⟨x, rfl⟩
    let toFin : slice I → Fin I.card → KunenPt.{u} hch := fun p k ↦ (hcoe_ex p k).choose
    have htoFin_coe : ∀ (p : slice I) (k : Fin I.card),
        (toFin p k : OnePoint (KunenPt.{u} hch)) = p.1 (eI k).1 :=
      fun p k ↦ (hcoe_ex p k).choose_spec
    have htoFin_cont : Continuous toFin := by
      refine continuous_pi fun k ↦ ?_
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      change Continuous fun p : slice I ↦ (toFin p k : OnePoint (KunenPt.{u} hch))
      have hEq : (fun p : slice I ↦ (toFin p k : OnePoint (KunenPt.{u} hch))) =
          fun p : slice I ↦ p.1 (eI k).1 := funext fun p ↦ htoFin_coe p k
      rw [hEq]
      exact (continuous_apply (eI k).1).comp continuous_subtype_val
    let inv : (Fin I.card → KunenPt.{u} hch) → Fin n → OnePoint (KunenPt.{u} hch) :=
      fun r i ↦ if h : i ∈ I then (r (eI.symm ⟨i, h⟩) : OnePoint (KunenPt.{u} hch)) else ∞
    have hins_cont : Continuous inv := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i ∈ I
      · simp only [inv, hi, ↓reduceDIte]
        exact OnePoint.continuous_coe.comp (continuous_apply _)
      · simp only [inv, hi, ↓reduceDIte]
        exact continuous_const
    have hcomp : ∀ p : slice I, inv (toFin p) = p.1 := by
      intro p
      funext i
      by_cases hi : i ∈ I
      · simp only [inv, hi, ↓reduceDIte, htoFin_coe, Equiv.apply_symm_apply]
      · simp only [inv, hi, ↓reduceDIte]
        have hnot : ¬ (p.1 i ≠ ∞) := fun h ↦ hi ((p.2 i).mp h)
        exact (not_not.mp hnot).symm
    exact (isEmbedding_of_continuous_retract htoFin_cont Topology.IsEmbedding.subtypeVal
      hins_cont hcomp).isHereditarilySeparable

/-! ### 5. Verification of all `IsKunenCompactum` clauses for `OnePoint (KunenPt hch)` -/

private theorem isScatteredSpace_onePoint (hch : Cardinal.ContinuumHypothesis) :
    TopologicalSpace.IsScatteredSpace (OnePoint (KunenPt.{u} hch)) := by
  intro s hs
  by_cases hfin : ∃ x : KunenPt.{u} hch, (x : OnePoint (KunenPt.{u} hch)) ∈ s
  · let A : Set Omega1.{u} :=
      { α | ((⟨α⟩ : KunenPt.{u} hch) : OnePoint (KunenPt.{u} hch)) ∈ s }
    have hAne : A.Nonempty := by
      obtain ⟨⟨α⟩, hα⟩ := hfin
      exact ⟨α, hα⟩
    let α₀ : Omega1.{u} := wellFounded_lt.min A hAne
    have hα₀_mem : α₀ ∈ A := wellFounded_lt.min_mem A hAne
    have hα₀_min : ∀ α ∈ A, α₀ ≤ α := fun α hα ↦
      le_of_not_gt (wellFounded_lt.not_lt_min A hα)
    let U : Set (OnePoint (KunenPt.{u} hch)) := (↑) '' kunenU'.{u} hch ⟨α₀⟩ 0
    refine ⟨(⟨α₀⟩ : KunenPt.{u} hch), hα₀_mem, U,
      OnePoint.isOpen_image_coe.mpr (isOpen_kunenU' hch ⟨α₀⟩ 0), ?_⟩
    ext y
    constructor
    · rintro ⟨⟨⟨β⟩, hβU, rfl⟩, hβs⟩
      have hle : β ≤ α₀ := kunenU_subset_Iic hch α₀ 0 hβU
      have hge : α₀ ≤ β := hα₀_min β hβs
      have heq : β = α₀ := le_antisymm hle hge
      subst heq
      rfl
    · rintro rfl
      exact ⟨⟨⟨α₀⟩, mem_kunenU'_self hch ⟨α₀⟩ 0, rfl⟩, hα₀_mem⟩
  · push Not at hfin
    obtain ⟨y, hys⟩ := hs
    cases y with
    | infty =>
      refine ⟨∞, hys, Set.univ, isOpen_univ, ?_⟩
      ext z
      constructor
      · rintro ⟨-, hzs⟩
        cases z with
        | infty => rfl
        | coe x => exact (hfin x hzs).elim
      · rintro rfl
        exact ⟨trivial, hys⟩
    | coe x => exact (hfin x hys).elim

private theorem mk_kunenPt (hch : Cardinal.ContinuumHypothesis) :
    #(KunenPt.{u} hch) = Cardinal.aleph 1 := by
  let e : KunenPt.{u} hch ≃ Omega1.{u} :=
    { toFun := KunenPt.val
      invFun := KunenPt.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr e, mk_omega1]

private theorem mk_onePoint (hch : Cardinal.ContinuumHypothesis) :
    #(OnePoint (KunenPt.{u} hch)) = Cardinal.aleph 1 := by
  change #(Option (KunenPt.{u} hch)) = Cardinal.aleph 1
  rw [Cardinal.mk_option, mk_kunenPt.{u}]
  exact Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)

private theorem topologicalWeight_onePoint (hch : Cardinal.ContinuumHypothesis) :
    TopologicalSpace.topologicalWeight (OnePoint (KunenPt.{u} hch)) = Cardinal.aleph 1 := by
  refine le_antisymm ?_ ?_
  · let ℬ₁ : Set (Set (OnePoint (KunenPt.{u} hch))) :=
      Set.range fun p : KunenPt.{u} hch × ℕ ↦
        ((↑) '' kunenU'.{u} hch p.1 p.2 : Set (OnePoint (KunenPt.{u} hch)))
    let ℬ₂ : Set (Set (OnePoint (KunenPt.{u} hch))) :=
      Set.range fun F : Finset (KunenPt.{u} hch × ℕ) ↦
        ((↑) '' (⋃ p ∈ F, kunenU'.{u} hch p.1 p.2) : Set (OnePoint (KunenPt.{u} hch)))ᶜ
    let ℬ : Set (Set (OnePoint (KunenPt.{u} hch))) := ℬ₁ ∪ ℬ₂
    have hBasis : TopologicalSpace.IsTopologicalBasis ℬ := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro U (⟨⟨x, m⟩, rfl⟩ | ⟨F, rfl⟩)
        · exact OnePoint.isOpen_image_coe.mpr (isOpen_kunenU' hch x m)
        · have hcomp : IsCompact (⋃ p ∈ F, kunenU'.{u} hch p.1 p.2) :=
            F.isCompact_biUnion fun p _ ↦ isCompact_kunenU' hch p.1.val p.2
          exact OnePoint.isOpen_compl_image_coe.mpr ⟨hcomp.isClosed, hcomp⟩
      · intro y V hyV hV_open
        cases y with
        | coe x =>
          have hpre_open :
              IsOpen (((↑) : KunenPt.{u} hch → OnePoint (KunenPt.{u} hch)) ⁻¹' V) :=
            (OnePoint.isOpen_def.mp hV_open).2
          obtain ⟨m, hm⟩ := exists_kunenU'_subset_of_isOpen hch hpre_open hyV
          refine ⟨(↑) '' kunenU'.{u} hch x m, Or.inl ⟨(x, m), rfl⟩,
            ⟨x, mem_kunenU'_self hch x m, rfl⟩, ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact hm hz
        | infty =>
          have hC_comp :
              IsCompact (((↑) : KunenPt.{u} hch → OnePoint (KunenPt.{u} hch)) ⁻¹' V)ᶜ :=
            (OnePoint.isOpen_iff_of_mem hyV).mp hV_open |>.2
          have hcov : (((↑) : KunenPt.{u} hch → OnePoint (KunenPt.{u} hch)) ⁻¹' V)ᶜ ⊆
              ⋃ x : KunenPt.{u} hch, kunenU'.{u} hch x 0 :=
            fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_kunenU'_self hch x 0⟩
          obtain ⟨G, hG⟩ := hC_comp.elim_finite_subcover (fun x ↦ kunenU'.{u} hch x 0)
            (fun x ↦ isOpen_kunenU' hch x 0) hcov
          classical
          let F : Finset (KunenPt.{u} hch × ℕ) := G.image fun x ↦ (x, 0)
          refine ⟨((↑) '' (⋃ p ∈ F, kunenU'.{u} hch p.1 p.2))ᶜ, Or.inr ⟨F, rfl⟩,
            OnePoint.infty_notMem_image_coe, fun z hz ↦ ?_⟩
          cases z with
          | infty => exact hyV
          | coe x =>
            by_contra hxV
            have hxC : x ∈ (((↑) : KunenPt.{u} hch → OnePoint (KunenPt.{u} hch)) ⁻¹' V)ᶜ := hxV
            obtain ⟨x₀, hx₀G, hxx₀⟩ := Set.mem_iUnion₂.mp (hG hxC)
            apply hz
            refine ⟨x, Set.mem_iUnion₂.mpr ⟨(x₀, 0), ?_, hxx₀⟩, rfl⟩
            exact Finset.mem_image_of_mem _ hx₀G
    have hprod_card : #(KunenPt.{u} hch × ℕ) = Cardinal.aleph 1 := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, mk_kunenPt.{u}, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
        Cardinal.aleph0_ne_zero
    have hinf : Infinite (KunenPt.{u} hch × ℕ) :=
      Cardinal.infinite_iff.mpr (by rw [hprod_card]; exact Cardinal.aleph0_le_aleph 1)
    have hB1 : #ℬ₁ ≤ Cardinal.aleph 1 :=
      Cardinal.mk_range_le.trans hprod_card.le
    have hB2 : #ℬ₂ ≤ Cardinal.aleph 1 := by
      refine Cardinal.mk_range_le.trans ?_
      rw [Cardinal.mk_finset_of_infinite, hprod_card]
    have hUnion : #ℬ ≤ Cardinal.aleph 1 := by
      calc
        #ℬ ≤ #ℬ₁ + #ℬ₂ := Cardinal.mk_union_le ℬ₁ ℬ₂
        _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hB1 hB2
        _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
    exact (TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hBasis).trans hUnion
  · obtain ⟨B, hB_basis, hB_card⟩ :=
      TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight
        (OnePoint (KunenPt.{u} hch))
    have hpick : ∀ α : Omega1.{u}, ∃ V : B,
        ((⟨α⟩ : KunenPt.{u} hch) : OnePoint (KunenPt.{u} hch)) ∈ V.1 ∧
          V.1 ⊆ (↑) '' kunenU'.{u} hch ⟨α⟩ 0 := by
      intro α
      have hopen : IsOpen (((↑) '' kunenU'.{u} hch ⟨α⟩ 0) : Set (OnePoint (KunenPt.{u} hch))) :=
        OnePoint.isOpen_image_coe.mpr (isOpen_kunenU' hch ⟨α⟩ 0)
      have hmem : ((⟨α⟩ : KunenPt.{u} hch) : OnePoint (KunenPt.{u} hch)) ∈
          ((↑) '' kunenU'.{u} hch ⟨α⟩ 0 : Set (OnePoint (KunenPt.{u} hch))) :=
        ⟨⟨α⟩, mem_kunenU'_self hch ⟨α⟩ 0, rfl⟩
      obtain ⟨V, hVB, hαV, hVsub⟩ := hB_basis.isOpen_iff.mp hopen _ hmem
      exact ⟨⟨V, hVB⟩, hαV, hVsub⟩
    choose φ hφ using hpick
    have hφ_inj : Function.Injective φ := by
      intro α β hαβ
      have hα_in_β : ((⟨α⟩ : KunenPt.{u} hch) : OnePoint (KunenPt.{u} hch)) ∈
          ((↑) '' kunenU'.{u} hch ⟨β⟩ 0 : Set (OnePoint (KunenPt.{u} hch))) :=
        (hφ β).2 (hαβ ▸ (hφ α).1)
      have hβ_in_α : ((⟨β⟩ : KunenPt.{u} hch) : OnePoint (KunenPt.{u} hch)) ∈
          ((↑) '' kunenU'.{u} hch ⟨α⟩ 0 : Set (OnePoint (KunenPt.{u} hch))) :=
        (hφ α).2 (hαβ.symm ▸ (hφ β).1)
      obtain ⟨⟨α'⟩, hα'U, hα'eq⟩ := hα_in_β
      obtain ⟨⟨β'⟩, hβ'U, hβ'eq⟩ := hβ_in_α
      have hα' : α' = α := congrArg KunenPt.val (OnePoint.coe_injective hα'eq)
      have hβ' : β' = β := congrArg KunenPt.val (OnePoint.coe_injective hβ'eq)
      rw [hα'] at hα'U
      rw [hβ'] at hβ'U
      exact le_antisymm (kunenU_subset_Iic hch β 0 hα'U) (kunenU_subset_Iic hch α 0 hβ'U)
    calc
      Cardinal.aleph 1 = #Omega1.{u} := mk_omega1.symm
      _ ≤ #B := Cardinal.mk_le_of_injective hφ_inj
      _ = TopologicalSpace.topologicalWeight (OnePoint (KunenPt.{u} hch)) := hB_card

/-- Under the Continuum Hypothesis (`CH`), there exists a Kunen compactum `K : Type u`, realized as
the one-point compactification of Kunen's locally compact scattered topology on `ω₁`. -/
theorem exists_isKunenCompactum_of_ch (hch : Cardinal.ContinuumHypothesis) :
    ∃ (K : Type u) (hT : TopologicalSpace K), @ContinuousMap.IsKunenCompactum K hT :=
  ⟨OnePoint (KunenPt.{u} hch), inferInstance, inferInstance, inferInstance,
    isScatteredSpace_onePoint.{u} hch, topologicalWeight_onePoint.{u} hch,
    mk_onePoint.{u} hch, isHereditarilySeparable_fin_onePoint.{u} hch⟩

end KunenLine

end ContinuousMap
