module

public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Combinatorics.Domination.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Dominating Set $\mathrm{NP}$-Completeness

Formalizes canonical Dominating Set and Positive Dominating Set
(`Computability.DominatingSetInstance`, `Computability.dominatingSetLanguage`,
`Computability.posDominatingSetLanguage`) over `SimpleGraph.FinGraph × ℕ` with row-major
graph-plus-unary encoding (`Computability.encodeDominatingSet`), proves characterization via
`SimpleGraph.dominationNumber`, establishes $\mathrm{NP}$ membership, constructs the
Garey–Johnson Karp reduction `Computability.threeSATToDominatingSet` from 3-SAT with
variable-guard triangles and an isolated sentinel vertex, and proves unconditional
$\mathrm{NP}$-completeness and $\mathrm{P} = \mathrm{NP}$ collapse criteria for both languages,
strictly under standard Lean axioms.

## Main declarations

- **Carrier, encoding, languages, & witnesses**: `Computability.DominatingSetInstance`,
  `Computability.encodeDominatingSet`, `Computability.encodeDominatingSet_injective`,
  `Computability.length_encodeDominatingSet`, `Computability.dominatingSetLanguage`,
  `Computability.mem_dominatingSetLanguage_iff_dominationNumber_le`,
  `Computability.posDominatingSetLanguage`, `Computability.yesWitnessDominatingSet`,
  `Computability.noWitnessDominatingSet`,
  `Computability.exists_mem_and_not_mem_dominatingSetLanguage`,
  `Computability.exists_mem_and_not_mem_posDominatingSetLanguage`.
- **Token extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_graph_dominatingSet`,
  `Computability.computableInPolyTime_target_dominatingSet`,
  `Computability.computableInPolyTime_numVertices_dominatingSet`,
  `Computability.dominatingSetLanguage_inNP`, `Computability.posDominatingSetLanguage_inNP`.
- **3-SAT Karp reduction & $\mathrm{NP}$-completeness**: `Computability.threeSATToDominatingSet`,
  `Computability.threeSATToDominatingSet_mem_iff`,
  `Computability.threeSATToDominatingSet_pos_mem_iff`,
  `Computability.computableInPolyTime_threeSATToDominatingSet`,
  `Computability.polyTimeManyOneReducible_threeSAT_dominatingSet`,
  `Computability.polyTimeManyOneReducible_threeSAT_posDominatingSet`,
  `Computability.dominatingSetLanguage_isNPHard`,
  `Computability.dominatingSetLanguage_isNPComplete`,
  `Computability.inP_dominatingSetLanguage_iff_eq`,
  `Computability.posDominatingSetLanguage_isNPHard`,
  `Computability.posDominatingSetLanguage_isNPComplete`,
  `Computability.inP_posDominatingSetLanguage_iff_eq`,
  `Computability.threeSATToDominatingSet_satWitness_mem`,
  `Computability.threeSATToDominatingSet_unsatWitness_not_mem`.
-/

@[expose] public section
namespace Computability

/-! ### Section 1: Dominating Set Carrier, Encoding, Languages, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the Dominating Set decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target dominating-set cardinality bound `k : ℕ`. -/
abbrev DominatingSetInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : DominatingSetInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeDominatingSet : DominatingSetInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeDominatingSet_def (I : DominatingSetInstance) :
    encodeDominatingSet I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by
  unfold encodeDominatingSet; rfl

@[simp, grind =] lemma encodeDominatingSet_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeDominatingSet (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr := by
  rw [encodeDominatingSet_def]; exact encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =] lemma length_encodeDominatingSet (I : DominatingSetInstance) :
    (encodeDominatingSet I).length = I.1.1 * I.1.1 + I.2 := by simp [encodeDominatingSet_def]

/-- `encodeDominatingSet` is injective on `DominatingSetInstance`. -/
theorem encodeDominatingSet_injective : Function.Injective encodeDominatingSet := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    simpa [encodeDominatingSet_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hk : k₁ = k₂ := by
    simpa [encodeDominatingSet_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical Dominating Set decision language: pairs `(⟨n, G⟩, k)` such that `G` admits a
dominating vertex finset `D` of cardinality at most `k`. -/
def dominatingSetLanguage : Set DominatingSetInstance :=
  {I | ∃ D : Finset (Fin I.1.1), I.1.2.IsDominatingSet (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2}

lemma dominatingSetLanguage_def :
    dominatingSetLanguage = {I : DominatingSetInstance |
      ∃ D : Finset (Fin I.1.1), I.1.2.IsDominatingSet (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2} := rfl

@[simp, grind =] lemma mem_dominatingSetLanguage_iff {I : DominatingSetInstance} :
    I ∈ dominatingSetLanguage ↔
      ∃ D : Finset (Fin I.1.1), I.1.2.IsDominatingSet (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2 :=
  Iff.rfl

/-- Characterization of `dominatingSetLanguage` via `SimpleGraph.dominationNumber`: `(G, k)`
belongs to `dominatingSetLanguage` if and only if `G.2.dominationNumber ≤ k`. -/
theorem mem_dominatingSetLanguage_iff_dominationNumber_le (I : DominatingSetInstance) :
    I ∈ dominatingSetLanguage ↔ I.1.2.dominationNumber ≤ I.2 :=
  ⟨fun ⟨_, hD, hle⟩ ↦ (I.1.2.dominationNumber_le_of_isDominatingSet hD).trans hle, fun hle ↦
    let ⟨D, hD, hcard⟩ := I.1.2.exists_isDominatingSet_card_eq_dominationNumber
    ⟨D, hD, hcard.le.trans hle⟩⟩

/-- The Positive Dominating Set decision language: instances `I = (G, k)` with `1 ≤ k` that belong
to `dominatingSetLanguage`. -/
def posDominatingSetLanguage : Set DominatingSetInstance :=
  {I | 1 ≤ I.2 ∧ I ∈ dominatingSetLanguage}

lemma posDominatingSetLanguage_def :
    posDominatingSetLanguage = {I : DominatingSetInstance | 1 ≤ I.2 ∧ I ∈ dominatingSetLanguage} :=
  rfl

@[simp, grind =] lemma mem_posDominatingSetLanguage_iff {I : DominatingSetInstance} :
    I ∈ posDominatingSetLanguage ↔ 1 ≤ I.2 ∧ I ∈ dominatingSetLanguage := Iff.rfl

/-- Concrete positive Dominating Set witness ($K_2$ with target `k = 1`). -/
def yesWitnessDominatingSet : DominatingSetInstance := (⟨2, ⊤⟩, 1)

/-- Concrete negative Dominating Set witness ($\overline{K_2}$ with target `k = 1`). -/
def noWitnessDominatingSet : DominatingSetInstance := (⟨2, ⊥⟩, 1)

/-- `yesWitnessDominatingSet` has positive target `1 ≤ I.2`. -/
theorem one_le_target_yesWitnessDominatingSet : 1 ≤ yesWitnessDominatingSet.2 := le_rfl

/-- `noWitnessDominatingSet` has positive target `1 ≤ I.2`. -/
theorem one_le_target_noWitnessDominatingSet : 1 ≤ noWitnessDominatingSet.2 := le_rfl

/-- `yesWitnessDominatingSet` belongs to `posDominatingSetLanguage`. -/
theorem yesWitnessDominatingSet_mem_pos : yesWitnessDominatingSet ∈ posDominatingSetLanguage := by
  rw [mem_posDominatingSetLanguage_iff, mem_dominatingSetLanguage_iff_dominationNumber_le]
  exact ⟨le_rfl, SimpleGraph.dominationNumber_top_fin_two.le⟩

/-- `yesWitnessDominatingSet` belongs to `dominatingSetLanguage`. -/
theorem yesWitnessDominatingSet_mem : yesWitnessDominatingSet ∈ dominatingSetLanguage :=
  yesWitnessDominatingSet_mem_pos.2

/-- `noWitnessDominatingSet` does not belong to `dominatingSetLanguage`. -/
theorem noWitnessDominatingSet_not_mem : noWitnessDominatingSet ∉ dominatingSetLanguage := by
  rw [mem_dominatingSetLanguage_iff_dominationNumber_le]
  change ¬ (⊥ : SimpleGraph (Fin 2)).dominationNumber ≤ 1
  rw [SimpleGraph.dominationNumber_bot_fin_two]; omega

/-- `noWitnessDominatingSet` does not belong to `posDominatingSetLanguage`. -/
theorem noWitnessDominatingSet_not_mem_pos : noWitnessDominatingSet ∉ posDominatingSetLanguage :=
  fun h ↦ noWitnessDominatingSet_not_mem h.2

/-- Non-vacuity: `dominatingSetLanguage` contains both yes- and no-instances with `1 ≤ I.2`. -/
theorem exists_mem_and_not_mem_dominatingSetLanguage :
    ∃ I₁ I₂ : DominatingSetInstance,
      1 ≤ I₁.2 ∧ 1 ≤ I₂.2 ∧ I₁ ∈ dominatingSetLanguage ∧ I₂ ∉ dominatingSetLanguage :=
  ⟨yesWitnessDominatingSet, noWitnessDominatingSet, le_rfl, le_rfl,
    yesWitnessDominatingSet_mem, noWitnessDominatingSet_not_mem⟩

/-- Non-vacuity: `posDominatingSetLanguage` contains both yes- and no-instances with `1 ≤ I.2`. -/
theorem exists_mem_and_not_mem_posDominatingSetLanguage :
    ∃ I₁ I₂ : DominatingSetInstance,
      1 ≤ I₁.2 ∧ 1 ≤ I₂.2 ∧ I₁ ∈ posDominatingSetLanguage ∧ I₂ ∉ posDominatingSetLanguage :=
  ⟨yesWitnessDominatingSet, noWitnessDominatingSet, le_rfl, le_rfl,
    yesWitnessDominatingSet_mem_pos, noWitnessDominatingSet_not_mem_pos⟩

/-! ### Section 2: Polynomial-Time Token Extractors and $\mathrm{NP}$ Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pset {f : α → List Bool} {g : α → ℕ} {h : α → Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g)
    (hh : ComputableInPolyTime ea encodeBool h) :
    ComputableInPolyTime ea id (fun x ↦ (f x).set (g x) (h x)) :=
  ((hf.prodMk hg).prodMk hh).comp computableInPolyTime_list_set

private lemma preplicate {f : α → ℕ} {g : α → Bool}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate
end LocalCombinators

/-- Extracting `I.1 : SimpleGraph.FinGraph` from `I : DominatingSetInstance` is in FP. -/
theorem computableInPolyTime_graph_dominatingSet :
    ComputableInPolyTime encodeDominatingSet SimpleGraph.encodeFinGraph Prod.fst := by
  rw [funext encodeDominatingSet_def]
  exact computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target `I.2 : ℕ` (in unary) from `I : DominatingSetInstance` is in FP. -/
theorem computableInPolyTime_target_dominatingSet :
    ComputableInPolyTime encodeDominatingSet unaryUnit Prod.snd := by
  rw [funext encodeDominatingSet_def]
  exact computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : DominatingSetInstance` is in FP. -/
theorem computableInPolyTime_numVertices_dominatingSet :
    ComputableInPolyTime encodeDominatingSet unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_dominatingSet.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma encodeFinGraph_getD_eq_true_iff (G : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < G.1) (hv : v < G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true ↔
      G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hbit := encodeFinGraph_getD_entry G ⟨u, hu⟩ ⟨v, hv⟩
  change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = _ at hbit
  rw [hbit]
  let _ := Classical.decRel G.2.Adj
  exact decide_eq_true_iff

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hlen, hmap, List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun u _ ↦ by simp [u.2])

/-- `dominatingSetLanguage` belongs to `InNP encodeDominatingSet`. -/
theorem dominatingSetLanguage_inNP : InNP encodeDominatingSet dominatingSetLanguage := by
  let enc := encodeProdList encodeDominatingSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit; let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc id
      (fun p : DominatingSetInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_dominatingSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_dominatingSet
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_dominatingSet
  have hw : ComputableInPolyTime enc id (fun p : DominatingSetInstance × List Bool ↦ p.2) := psnd
  have h0U : ComputableInPolyTime encU enc Prod.fst := pfst
  have h0UV : ComputableInPolyTime encUV encU Prod.fst := pfst
  have hchkCard := ple (hn.count_lt (pgetD (h0U.comp hw) psnd)) hk
  have hadjUV := pgetD ((h0UV.comp h0U).comp hbits)
    (padd (pmul (h0UV.comp psnd) ((h0UV.comp h0U).comp hn)) psnd)
  have hnbrDom := (h0U.comp hn).exists_lt ((pgetD ((h0UV.comp h0U).comp hw) psnd).and hadjUV)
  have hchkDom := hn.forall_lt ((pgetD (h0U.comp hw) psnd).or hnbrDom)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchkCard.and hchkDom, fun I ↦ ?_⟩
  simp only [mem_dominatingSetLanguage_iff, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨D, hD, hcard⟩
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ D)
    have hw_len : w.length ≤ (encodeDominatingSet I).length := by
      rw [length_encodeDominatingSet]; have := Nat.le_mul_self I.1.1
      simp only [w, List.length_map, List.length_finRange]; omega
    have hw_get : ∀ {idx : ℕ} (h : idx < I.1.1), w.getD idx false = decide (⟨idx, h⟩ ∈ D) :=
      fun h ↦ by simp [w, List.getD_eq_getElem?_getD, h]
    refine ⟨w, hw_len, ?_, fun u hu ↦ ?_⟩
    · have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter (fun idx ↦
            if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ D) else false) :=
        List.filter_congr fun idx hidx ↦ by
          have hlt := List.mem_range.mp hidx; rw [hw_get hlt]; simp [hlt]
      rw [hflt, count_range_finset_filter I.1.1 (fun x ↦ decide (x ∈ D))]
      rwa [show ((Finset.univ : Finset (Fin I.1.1)).filter
        (fun x ↦ decide (x ∈ D) = true)) = D by ext x; simp]
    · by_cases huD : (⟨u, hu⟩ : Fin I.1.1) ∈ D
      · left; rw [hw_get hu]; exact decide_eq_true huD
      · right
        obtain ⟨v, hvD, hadj⟩ := (SimpleGraph.isDominatingSet_iff.mp hD ⟨u, hu⟩).resolve_left
          (fun hm ↦ huD (Finset.mem_coe.mp hm))
        exact ⟨v.1, v.2, (hw_get v.2).trans (decide_eq_true hvD),
          (encodeFinGraph_getD_eq_true_iff I.1 hu v.2).mpr hadj⟩
  · rintro ⟨w, _, hcard, hdom⟩
    let D := (Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.1 false = true
    have hD_card : D.card ≤ I.2 := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter (fun idx ↦
            if h : idx < I.1.1 then w.getD (⟨idx, h⟩ : Fin I.1.1).1 false else false) :=
        List.filter_congr fun idx hidx ↦ by simp [List.mem_range.mp hidx]
      rwa [hflt, count_range_finset_filter I.1.1 (fun x ↦ w.getD x.1 false)] at hcard
    refine ⟨D, SimpleGraph.isDominatingSet_iff.mpr fun u ↦ ?_, hD_card⟩
    rcases hdom u.1 u.2 with hself | ⟨v, hv, hwv, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself⟩))
    · exact Or.inr ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩),
        (encodeFinGraph_getD_eq_true_iff I.1 u.2 hv).mp hadj⟩

/-- `posDominatingSetLanguage` belongs to `InNP encodeDominatingSet`. -/
theorem posDominatingSetLanguage_inNP : InNP encodeDominatingSet posDominatingSetLanguage := by
  have hpos : InP encodeDominatingSet {I : DominatingSetInstance | decide (1 ≤ I.2) = true} :=
    InP.of_bool_computableInPolyTime _ (ple (pconst 1) computableInPolyTime_target_dominatingSet)
  have heq : posDominatingSetLanguage =
      dominatingSetLanguage ∩ {I : DominatingSetInstance | decide (1 ≤ I.2) = true} := by
    ext I; simp [and_comm]
  rw [heq]
  exact dominatingSetLanguage_inNP.inter_inP hpos

/-! ### Section 3: 3-SAT to Positive Dominating Set Karp Reduction and $\mathrm{NP}$-Completeness -/

private def domSetClauseLit (var : ℕ) (pol : Bool) : ℕ := 3 * var + if pol then 0 else 1

private def domSetClauseAdj (Φ : ThreeSATInstance) (u v : ℕ) : Prop :=
  3 * Φ.numVars ≤ u ∧ u < 3 * Φ.numVars + Φ.clauses.length ∧
    (v = domSetClauseLit (clauseLit1Var Φ (u - 3 * Φ.numVars))
          (clauseLit1Pol Φ (u - 3 * Φ.numVars)) ∨
     v = domSetClauseLit (clauseLit2Var Φ (u - 3 * Φ.numVars))
          (clauseLit2Pol Φ (u - 3 * Φ.numVars)) ∨
     v = domSetClauseLit (clauseLit3Var Φ (u - 3 * Φ.numVars))
          (clauseLit3Pol Φ (u - 3 * Φ.numVars)))

/-- Garey–Johnson polynomial-time Karp reduction mapping a 3-SAT instance `Φ` with
`n = Φ.numVars` variables and `m = Φ.clauses.length` clauses to a Dominating Set instance on
`3 * n + m + 1` vertices with positive target `n + 1`:
- Variable gadgets `0 .. 3 * n - 1`: for each `i < n`, a triangle `{3 * i, 3 * i + 1, 3 * i + 2}`
  representing positive literal `x_i`, negative literal `¬x_i`, and guard vertex `w_i`.
- Clause vertices `3 * n .. 3 * n + m - 1`: vertex `3 * n + j` (`j < m`) is adjacent to the three
  literal vertices `3 * var + (if pol then 0 else 1)` of clause `j`.
- Isolated sentinel vertex `3 * n + m`, ensuring target `n + 1 ≥ 1` even when `n = 0`. -/
def threeSATToDominatingSet (Φ : ThreeSATInstance) : DominatingSetInstance :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let lit (var : ℕ) (pol : Bool) : ℕ := 3 * var + if pol then 0 else 1
  let clAdj (u v : ℕ) : Prop := 3 * n ≤ u ∧ u < 3 * n + m ∧
    (v = lit (clauseLit1Var Φ (u - 3 * n)) (clauseLit1Pol Φ (u - 3 * n)) ∨
     v = lit (clauseLit2Var Φ (u - 3 * n)) (clauseLit2Pol Φ (u - 3 * n)) ∨
     v = lit (clauseLit3Var Φ (u - 3 * n)) (clauseLit3Pol Φ (u - 3 * n)))
  (⟨3 * n + m + 1,
    { Adj := fun u v ↦ u ≠ v ∧
        ((u.1 < 3 * n ∧ v.1 < 3 * n ∧ u.1 / 3 = v.1 / 3) ∨ clAdj u.1 v.1 ∨ clAdj v.1 u.1)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
        (fun ⟨hu, hv, hd⟩ ↦ Or.inl ⟨hv, hu, hd.symm⟩) (fun h' ↦ h'.elim (Or.inr ∘ Or.inr)
          (Or.inr ∘ Or.inl))⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, n + 1)

lemma threeSATToDominatingSet_def (Φ : ThreeSATInstance) :
    threeSATToDominatingSet Φ =
      (let n := Φ.numVars; let m := Φ.clauses.length
       let lit (var : ℕ) (pol : Bool) : ℕ := 3 * var + if pol then 0 else 1
       let clAdj (u v : ℕ) : Prop := 3 * n ≤ u ∧ u < 3 * n + m ∧
         (v = lit (clauseLit1Var Φ (u - 3 * n)) (clauseLit1Pol Φ (u - 3 * n)) ∨
          v = lit (clauseLit2Var Φ (u - 3 * n)) (clauseLit2Pol Φ (u - 3 * n)) ∨
          v = lit (clauseLit3Var Φ (u - 3 * n)) (clauseLit3Pol Φ (u - 3 * n)))
       (⟨3 * n + m + 1,
         { Adj := fun u v ↦ u ≠ v ∧
             ((u.1 < 3 * n ∧ v.1 < 3 * n ∧ u.1 / 3 = v.1 / 3) ∨ clAdj u.1 v.1 ∨ clAdj v.1 u.1)
           symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
             (fun ⟨hu, hv, hd⟩ ↦ Or.inl ⟨hv, hu, hd.symm⟩) (fun h' ↦ h'.elim (Or.inr ∘ Or.inr)
               (Or.inr ∘ Or.inl))⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, n + 1)) := rfl

@[simp, grind =] lemma threeSATToDominatingSet_numVertices (Φ : ThreeSATInstance) :
    (threeSATToDominatingSet Φ).1.1 = 3 * Φ.numVars + Φ.clauses.length + 1 := rfl

@[simp, grind =] lemma threeSATToDominatingSet_target (Φ : ThreeSATInstance) :
    (threeSATToDominatingSet Φ).2 = Φ.numVars + 1 := rfl

private lemma domSetClauseLit_lt_three_mul {n : ℕ} (var : Fin n) (pol : Bool) :
    domSetClauseLit var.1 pol < 3 * n := by
  dsimp only [domSetClauseLit]; have := var.2; split_ifs <;> omega

private lemma domSetClauseLit_mod_ne_two (var : ℕ) (pol : Bool) :
    domSetClauseLit var pol % 3 ≠ 2 := by dsimp only [domSetClauseLit]; split_ifs <;> omega

private lemma domSetClauseAdj_target_lt {Φ : ThreeSATInstance} {u v : ℕ}
    (h : domSetClauseAdj Φ u v) : v < 3 * Φ.numVars ∧ v % 3 ≠ 2 := by
  rcases h with ⟨hu1, hu2, rfl | rfl | rfl⟩ <;>
    have hj : u - 3 * Φ.numVars < Φ.clauses.length := by omega
  · rw [clauseLit1Var_of_lt hj]
    exact ⟨domSetClauseLit_lt_three_mul (Φ.clauses[u - 3 * Φ.numVars]'hj).1.1 _,
      domSetClauseLit_mod_ne_two _ _⟩
  · rw [clauseLit2Var_of_lt hj]
    exact ⟨domSetClauseLit_lt_three_mul (Φ.clauses[u - 3 * Φ.numVars]'hj).2.1.1 _,
      domSetClauseLit_mod_ne_two _ _⟩
  · rw [clauseLit3Var_of_lt hj]
    exact ⟨domSetClauseLit_lt_three_mul (Φ.clauses[u - 3 * Φ.numVars]'hj).2.2.1 _,
      domSetClauseLit_mod_ne_two _ _⟩

private lemma threeSATToDominatingSet_sound (Φ : ThreeSATInstance)
    (h : threeSATToDominatingSet Φ ∈ dominatingSetLanguage) : Φ ∈ threeSATLanguage := by
  rw [mem_dominatingSetLanguage_iff] at h
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  dsimp only [threeSATToDominatingSet] at h; rcases h with ⟨D, hD, hDcard⟩
  let n := Φ.numVars; let m := Φ.clauses.length; let N := 3 * n + m + 1
  have hDdom := SimpleGraph.isDominatingSet_iff.mp hD
  let block (k : Fin (n + 1)) : Finset (Fin N) :=
    if k.1 < n then D.filter (fun u ↦ u.1 < 3 * n ∧ u.1 / 3 = k.1)
    else D.filter (fun u ↦ u.1 = 3 * n + m)
  have hdisj : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint block :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      have := k₁.2; have := k₂.2; have hkne : k₁.1 ≠ k₂.1 := fun he ↦ hne (Fin.ext he)
      dsimp only [block] at hu1 hu2
      split_ifs at hu1 hu2 <;> simp only [Finset.mem_filter] at hu1 hu2 <;> omega
  have hpos : ∀ k : Fin (n + 1), 1 ≤ (block k).card := fun k ↦ by
    dsimp only [block]; split_ifs with hk
    · let w : Fin N := ⟨3 * k.1 + 2, by dsimp [N]; omega⟩
      by_cases hw : w ∈ D
      · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, by dsimp [w]; omega⟩⟩
      · obtain ⟨v, hvD, _, ⟨_, hv_lt, hdiv⟩ | hcl1 | hcl2⟩ :=
          (hDdom w).resolve_left (fun hm ↦ hw (Finset.mem_coe.mp hm))
        · exact Finset.card_pos.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvD, hv_lt, by dsimp [w] at hdiv; omega⟩⟩
        · exact absurd hcl1.1 (by dsimp [w, n]; omega)
        · exact absurd (by dsimp [w]; omega : w.1 % 3 = 2) (domSetClauseAdj_target_lt hcl2).2
    · let sent : Fin N := ⟨3 * n + m, by dsimp [N]; omega⟩
      have hsent : sent ∈ D := by
        by_contra hns
        obtain ⟨v, _, _, ⟨hs_lt, _⟩ | hcl1 | hcl2⟩ :=
          (hDdom sent).resolve_left (fun hm ↦ hns (Finset.mem_coe.mp hm))
        · dsimp [sent] at hs_lt; omega
        · have hs_lt := hcl1.2.1; dsimp [sent, n, m] at hs_lt; omega
        · have hs_lt := (domSetClauseAdj_target_lt hcl2).1; dsimp [sent, n] at hs_lt; omega
      exact Finset.card_pos.mpr ⟨sent, Finset.mem_filter.mpr ⟨hsent, rfl⟩⟩
  let U := (Finset.univ : Finset (Fin (n + 1))).biUnion block
  have hU_sub : U ⊆ D := fun u hu ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨k, _, huk⟩
    dsimp only [block] at huk; split_ifs at huk <;> exact (Finset.mem_filter.mp huk).1
  have hsum_ge : n + 1 ≤ ∑ k : Fin (n + 1), (block k).card :=
    (by simp : n + 1 = ∑ _ : Fin (n + 1), 1).trans_le (Finset.sum_le_sum fun k _ ↦ hpos k)
  have hU_card : U.card = ∑ k : Fin (n + 1), (block k).card := Finset.card_biUnion hdisj
  have hsum_le : ∑ k : Fin (n + 1), (block k).card ≤ n + 1 :=
    hU_card ▸ (Finset.card_le_card hU_sub).trans hDcard
  have hU_eq : U = D := Finset.eq_of_subset_of_card_le hU_sub (by omega)
  have hcard_one : ∀ i : Fin n, (block ⟨i.1, by omega⟩).card ≤ 1 := fun i ↦ by
    by_contra hgt
    have hlt := Finset.sum_lt_sum (fun k _ ↦ hpos k) ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  let τ : Fin n → Bool := fun i ↦ decide ((⟨3 * i.1, by dsimp [N]; omega⟩ : Fin N) ∈ D)
  have hlit_sat : ∀ (var : Fin n) (pol : Bool) (v : Fin N),
      v ∈ D → v.1 = domSetClauseLit var.1 pol → τ var = pol := fun var pol v hvD hveq ↦ by
    cases pol
    · rw [decide_eq_false_iff_not]; intro hposD
      let uPos : Fin N := ⟨3 * var.1, by dsimp [N]; omega⟩
      have hu_mem : uPos ∈ block ⟨var.1, by omega⟩ := by
        dsimp only [block]; simp only [var.2, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hposD, by dsimp [uPos]; omega⟩
      have hv_mem : v ∈ block ⟨var.1, by omega⟩ := by
        dsimp only [block]; simp only [var.2, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hvD, by dsimp [domSetClauseLit] at hveq; omega⟩
      have hval := congrArg Fin.val (Finset.card_le_one.mp (hcard_one var) uPos hu_mem v hv_mem)
      simp only [uPos, domSetClauseLit, Bool.false_eq_true, ↓reduceIte] at hval hveq; omega
    · rw [decide_eq_true_iff]
      exact (show v = ⟨3 * var.1, by dsimp [N]; omega⟩ by ext; simpa [domSetClauseLit] using hveq)
        ▸ hvD
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  let uCl : Fin N := ⟨3 * n + j, by dsimp [N, m]; omega⟩
  have huCl_not : uCl ∉ D := by
    rw [← hU_eq, Finset.mem_biUnion]; rintro ⟨k, _, huk⟩
    dsimp only [block] at huk; split_ifs at huk
    · have hlt := (Finset.mem_filter.mp huk).2.1; dsimp only [uCl] at hlt; omega
    · have heq := (Finset.mem_filter.mp huk).2; dsimp only [uCl, m] at heq; omega
  obtain ⟨v, hvD, _, ⟨hu_lt, _⟩ | ⟨_, _, hv_or⟩ | hcl2⟩ :=
    (hDdom uCl).resolve_left (fun hm ↦ huCl_not (Finset.mem_coe.mp hm))
  · dsimp only [uCl] at hu_lt; omega
  · have hsub : uCl.1 - 3 * Φ.numVars = j := by dsimp [uCl, n]; omega
    rw [hsub, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] at hv_or
    exact ThreeSATClause.satisfies_iff.mpr (hv_or.imp (hlit_sat _ _ v hvD)
      (Or.imp (hlit_sat _ _ v hvD) (hlit_sat _ _ v hvD)))
  · have hu_lt := (domSetClauseAdj_target_lt hcl2).1; dsimp only [uCl, n] at hu_lt; omega

private lemma threeSATToDominatingSet_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) : threeSATToDominatingSet Φ ∈ dominatingSetLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at h; rcases h with ⟨τ, hτ⟩
  rw [mem_dominatingSetLanguage_iff]; dsimp only [threeSATToDominatingSet]
  let n := Φ.numVars; let m := Φ.clauses.length; let N := 3 * n + m + 1
  let litVert (i : Fin n) : Fin N :=
    ⟨domSetClauseLit i.1 (τ i), by have := domSetClauseLit_lt_three_mul i (τ i); dsimp [N]; omega⟩
  let sent : Fin N := ⟨3 * n + m, by dsimp [N]; omega⟩
  let D : Finset (Fin N) := insert sent (Finset.univ.image litVert)
  have hD_card : D.card ≤ n + 1 := (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by simp [n]))
  refine ⟨D, SimpleGraph.isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun huD ↦ ?_,
    hD_card⟩
  by_cases hu3n : u.1 < 3 * n
  · let i : Fin n := ⟨u.1 / 3, by omega⟩
    have hi_mem : litVert i ∈ D := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp))
    refine ⟨litVert i, hi_mem, fun heq ↦ huD (heq ▸ hi_mem),
      Or.inl ⟨hu3n, domSetClauseLit_lt_three_mul i (τ i), ?_⟩⟩
    dsimp only [litVert, domSetClauseLit, i]; split_ifs <;> omega
  · by_cases hum : u.1 < 3 * n + m
    · let j := u.1 - 3 * n; have hj : j < m := by omega
      have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
      have hadj_of_lit (var : Fin n) (pol : Bool) (hτv : τ var = pol)
          (hor : domSetClauseLit var.1 pol =
              domSetClauseLit (clauseLit1Var Φ j) (clauseLit1Pol Φ j) ∨
            domSetClauseLit var.1 pol =
              domSetClauseLit (clauseLit2Var Φ j) (clauseLit2Pol Φ j) ∨
            domSetClauseLit var.1 pol =
              domSetClauseLit (clauseLit3Var Φ j) (clauseLit3Pol Φ j)) :
          ∃ v ∈ (D : Set (Fin N)), (threeSATToDominatingSet Φ).1.2.Adj u v := by
        have hv_mem : litVert var ∈ D :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp))
        refine ⟨litVert var, hv_mem, fun heq ↦ huD (heq ▸ hv_mem),
          Or.inr (Or.inl ⟨by omega, hum, ?_⟩)⟩
        dsimp only [litVert, domSetClauseLit] at hor ⊢; rwa [hτv]
      rcases hsat with h1 | h2 | h3
      · exact hadj_of_lit (Φ.clauses[j]'hj).1.1 (Φ.clauses[j]'hj).1.2 h1
          (Or.inl (by rw [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj]))
      · exact hadj_of_lit (Φ.clauses[j]'hj).2.1.1 (Φ.clauses[j]'hj).2.1.2 h2
          (Or.inr (Or.inl (by rw [clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj])))
      · exact hadj_of_lit (Φ.clauses[j]'hj).2.2.1 (Φ.clauses[j]'hj).2.2.2 h3
          (Or.inr (Or.inr (by rw [clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj])))
    · have husent : u = sent := by ext; have := u.2; dsimp [sent, N] at *; omega
      exact (huD (husent ▸ Finset.mem_insert_self _ _)).elim

/-- Exact soundness and completeness of the Garey–Johnson reduction:
`threeSATToDominatingSet Φ ∈ dominatingSetLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToDominatingSet_mem_iff (Φ : ThreeSATInstance) :
    threeSATToDominatingSet Φ ∈ dominatingSetLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToDominatingSet_sound Φ, threeSATToDominatingSet_complete Φ⟩

/-- Exact soundness and completeness for Positive Dominating Set:
`threeSATToDominatingSet Φ ∈ posDominatingSetLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToDominatingSet_pos_mem_iff (Φ : ThreeSATInstance) :
    threeSATToDominatingSet Φ ∈ posDominatingSetLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_posDominatingSetLanguage_iff, threeSATToDominatingSet_target,
    threeSATToDominatingSet_mem_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

private def domSetClauseAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let j := u - 3 * n
  decide (3 * n ≤ u) && decide (u < 3 * n + m) &&
    (decide (v = 3 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) ||
     decide (v = 3 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1) ||
     decide (v = 3 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1))

private lemma domSetClauseAdjBool_eq_true_iff (Φ : ThreeSATInstance) (u v : ℕ) :
    domSetClauseAdjBool Φ u v = true ↔ domSetClauseAdj Φ u v := by
  simp only [domSetClauseAdjBool, domSetClauseAdj, domSetClauseLit, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.cond_eq_ite, and_assoc, or_assoc]

private lemma computableInPolyTime_domSetClauseAdjBool :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ domSetClauseAdjBool q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) :=
    pfst
  have hu : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have h3n := pmul (pconst 3) (hΦ.comp computableInPolyTime_numVars_threeSAT)
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hΦj := hΦ.prodMk (psub hu h3n)
  have hlit1 := padd (pmul (pconst 3) (hΦj.comp computableInPolyTime_clauseLit1Var))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit1Pol) (pconst 0) (pconst 1))
  have hlit2 := padd (pmul (pconst 3) (hΦj.comp computableInPolyTime_clauseLit2Var))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit2Pol) (pconst 0) (pconst 1))
  have hlit3 := padd (pmul (pconst 3) (hΦj.comp computableInPolyTime_clauseLit3Var))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit3Pol) (pconst 0) (pconst 1))
  refine (((ple h3n hu).and (plt hu (padd h3n hm))).and
    (((peq hv hlit1).or (peq hv hlit2)).or (peq hv hlit3))).of_eq fun ⟨Φ, u, v⟩ ↦ ?_
  simp only [domSetClauseAdjBool, Function.comp_apply, Bool.cond_eq_ite]

private lemma encodeFinGraph_getElem_local (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I)[i.1 * I.1 + j.1]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  have h := encodeFinGraph_getD_entry I i j
  have hlt : i.1 * I.1 + j.1 < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h

/-- `threeSATToDominatingSet` is computable in polynomial time from `encodeThreeSAT` to
`encodeDominatingSet`. -/
theorem computableInPolyTime_threeSATToDominatingSet :
    ComputableInPolyTime encodeThreeSAT encodeDominatingSet threeSATToDominatingSet := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hN0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ : ThreeSATInstance ↦ 3 * Φ.numVars + Φ.clauses.length + 1) :=
    padd (padd (pmul (pconst 3) computableInPolyTime_numVars_threeSAT)
      computableInPolyTime_numClauses_threeSAT) (pconst 1)
  have hN := hΦ.comp hN0
  have hu := pdiv hk hN
  have hv := pmod hk hN
  have h3n := pmul (pconst 3) (hΦ.comp computableInPolyTime_numVars_threeSAT)
  have htri := ((plt hu h3n).and (plt hv h3n)).and (peq (pdiv hu (pconst 3)) (pdiv hv (pconst 3)))
  have hclUV := (hΦ.prodMk (hu.prodMk hv)).comp computableInPolyTime_domSetClauseAdjBool
  have hclVU := (hΦ.prodMk (hv.prodMk hu)).comp computableInPolyTime_domSetClauseAdjBool
  have hentry := (peq hu hv).not.and (htri.or (hclUV.or hclVU))
  have hgraph : ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph
      (fun Φ ↦ (threeSATToDominatingSet Φ).1) := by
    refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
    let G := (threeSATToDominatingSet Φ).1
    have hG1 : G.1 = 3 * Φ.numVars + Φ.clauses.length + 1 := rfl
    have hpos : 0 < G.1 := by rw [hG1]; omega
    refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun k hk1 _ ↦ ?_
    rw [SimpleGraph.length_encodeFinGraph] at hk1
    let u : Fin G.1 := ⟨k / G.1, Nat.div_lt_of_lt_mul hk1⟩
    let v : Fin G.1 := ⟨k % G.1, Nat.mod_lt k hpos⟩
    have hmul : u.1 * G.1 + v.1 = k := by
      dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k G.1
    have hget := encodeFinGraph_getElem_local G u v
    simp only [hmul] at hget; rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Function.comp_apply, domSetClauseAdjBool_eq_true_iff]
    change (u ≠ v ∧
        ((u.1 < 3 * Φ.numVars ∧ v.1 < 3 * Φ.numVars ∧ u.1 / 3 = v.1 / 3) ∨
          domSetClauseAdj Φ u.1 v.1 ∨ domSetClauseAdj Φ v.1 u.1)) ↔ _
    simp only [ne_eq, Fin.ext_iff, u, v, ← hG1, and_assoc]
  have htarget : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ : ThreeSATInstance ↦ Φ.numVars + 1) :=
    padd computableInPolyTime_numVars_threeSAT (pconst 1)
  rw [funext encodeDominatingSet_def]
  exact (hgraph.prodMk htarget).of_eq fun Φ ↦ Prod.eta (threeSATToDominatingSet Φ)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `dominatingSetLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_dominatingSet :
    PolyTimeManyOneReducible encodeThreeSAT encodeDominatingSet
      threeSATLanguage dominatingSetLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToDominatingSet,
    computableInPolyTime_threeSATToDominatingSet, fun Φ ↦ (threeSATToDominatingSet_mem_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `posDominatingSetLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_posDominatingSet :
    PolyTimeManyOneReducible encodeThreeSAT encodeDominatingSet
      threeSATLanguage posDominatingSetLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToDominatingSet,
    computableInPolyTime_threeSATToDominatingSet,
    fun Φ ↦ (threeSATToDominatingSet_pos_mem_iff Φ).symm⟩

/-- `dominatingSetLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeDominatingSet`. -/
theorem dominatingSetLanguage_isNPHard : IsNPHard encodeDominatingSet dominatingSetLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_dominatingSet

/-- `dominatingSetLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeDominatingSet`. -/
theorem dominatingSetLanguage_isNPComplete :
    IsNPComplete encodeDominatingSet dominatingSetLanguage :=
  IsNPComplete.of_threeSAT_reducible dominatingSetLanguage_inNP
    polyTimeManyOneReducible_threeSAT_dominatingSet

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `dominatingSetLanguage`. -/
theorem inP_dominatingSetLanguage_iff_eq :
    InP encodeDominatingSet dominatingSetLanguage ↔
      {S : Set DominatingSetInstance | InP encodeDominatingSet S} =
        {S : Set DominatingSetInstance | InNP encodeDominatingSet S} :=
  dominatingSetLanguage_isNPComplete.inP_iff_eq

/-- `posDominatingSetLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeDominatingSet`. -/
theorem posDominatingSetLanguage_isNPHard : IsNPHard encodeDominatingSet posDominatingSetLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_posDominatingSet

/-- `posDominatingSetLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeDominatingSet`. -/
theorem posDominatingSetLanguage_isNPComplete :
    IsNPComplete encodeDominatingSet posDominatingSetLanguage :=
  IsNPComplete.of_threeSAT_reducible posDominatingSetLanguage_inNP
    polyTimeManyOneReducible_threeSAT_posDominatingSet

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `posDominatingSetLanguage`. -/
theorem inP_posDominatingSetLanguage_iff_eq :
    InP encodeDominatingSet posDominatingSetLanguage ↔
      {S : Set DominatingSetInstance | InP encodeDominatingSet S} =
        {S : Set DominatingSetInstance | InNP encodeDominatingSet S} :=
  posDominatingSetLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `threeSATToDominatingSet satWitnessThreeSAT` belongs to
`posDominatingSetLanguage`. -/
theorem threeSATToDominatingSet_satWitness_mem :
    threeSATToDominatingSet satWitnessThreeSAT ∈ posDominatingSetLanguage :=
  (threeSATToDominatingSet_pos_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness: `threeSATToDominatingSet unsatWitnessThreeSAT` does not
belong to `dominatingSetLanguage`. -/
theorem threeSATToDominatingSet_unsatWitness_not_mem :
    threeSATToDominatingSet unsatWitnessThreeSAT ∉ dominatingSetLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToDominatingSet_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
