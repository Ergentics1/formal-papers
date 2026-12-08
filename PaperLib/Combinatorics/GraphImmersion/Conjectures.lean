module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Pentagon
public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Open Conjectures in Graph Immersion and Clique Minor Theory

This module defines canonical Layer-3 `Prop` statements for the central open conjectures relating
chromatic number, independence number, clique minors, and clique immersions, following the
`RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md` — strictly (under standard Lean axioms)
`Prop` predicates,
never `megatheorem` or `axiom`), together with their universe-polymorphic characterizations,
(under standard Lean axioms) conditional implications, and unconditional tightness/sharpness
witnesses on $C_5$:

1. **Canonical open conjectures**:
   - `SimpleGraph.HadwigerConjecture`: every finite graph $G$ contains a $K_{\chi(G)}$-minor.
   - `SimpleGraph.LescureMeynielProblem`: every finite graph $G$ contains a strong
     $K_{\chi(G)}$-immersion.
   - `SimpleGraph.AbuKhzamLangstonConjecture`: every finite graph $G$ contains a
     $K_{\chi(G)}$-immersion.
   - `SimpleGraph.VergaraChiConjecture`, `SimpleGraph.StrongVergaraChiConjecture`: every finite
     graph $G$ with $\alpha(G) = 2$ contains a (strong) $K_{\chi(G)}$-immersion.
   - `SimpleGraph.VergaraNConjecture`, `SimpleGraph.StrongVergaraNConjecture`: every finite graph
     $G$ on $n$ vertices with $\alpha(G) = 2$ contains a (strong) $K_{\lceil n/2 \rceil}$-immersion.
   Each conjecture is equipped with `_def`, `@[simp, grind =] _iff_fin`, universe-polymorphic
   `_iff.{u}`, and universe-polymorphic elimination lemmas.
2. **Unmarked (under standard Lean axioms) conditional implications**: the full implication lattice
   among the
   conjectures (`LescureMeynielProblem.abuKhzamLangstonConjecture`,
   `LescureMeynielProblem.strongVergaraChiConjecture`,
   `AbuKhzamLangstonConjecture.vergaraChiConjecture`,
   `StrongVergaraChiConjecture.vergaraChiConjecture`,
   `StrongVergaraNConjecture.vergaraNConjecture`,
   `HadwigerConjecture.hasCliqueMinor_ceilDiv_indepNum`,
   `VergaraChiConjecture.vergaraNConjecture`,
   `StrongVergaraChiConjecture.strongVergaraNConjecture`), together with the equivalence between
   $\alpha(G) = 2$ and $\alpha(G) \le 2$ for Vergara's conjectures.
3. **Unconditional witnesses on $C_5$**: exact computation $\alpha(C_5) = 2$ and $\chi(C_5) = 3$,
   together with an explicit strong totally odd $K_3$-immersion, a $K_3$-minor, and a sharpness
   obstruction showing $C_5$ has no $K_4$-immersion.

## Main declarations

* `SimpleGraph.HadwigerConjecture`, `SimpleGraph.LescureMeynielProblem`,
  `SimpleGraph.AbuKhzamLangstonConjecture`, `SimpleGraph.VergaraChiConjecture`,
  `SimpleGraph.StrongVergaraChiConjecture`, `SimpleGraph.VergaraNConjecture`,
  `SimpleGraph.StrongVergaraNConjecture` with `_def`, `_iff_fin`, `_iff`, and elimination lemmas.
* `SimpleGraph.LescureMeynielProblem.abuKhzamLangstonConjecture`,
  `SimpleGraph.LescureMeynielProblem.strongVergaraChiConjecture`,
  `SimpleGraph.AbuKhzamLangstonConjecture.vergaraChiConjecture`,
  `SimpleGraph.StrongVergaraChiConjecture.vergaraChiConjecture`,
  `SimpleGraph.StrongVergaraNConjecture.vergaraNConjecture`,
  `SimpleGraph.HadwigerConjecture.hasCliqueMinor_ceilDiv_indepNum`,
  `SimpleGraph.VergaraChiConjecture.vergaraNConjecture`,
  `SimpleGraph.StrongVergaraChiConjecture.strongVergaraNConjecture`: proved in Lean with standard
  axioms, conditional
  implications.
* `SimpleGraph.hasStrongTotallyOddCliqueImmersion_cycleGraph_five`,
  `SimpleGraph.hasCliqueMinor_cycleGraph_five`,
  `SimpleGraph.not_hasCliqueImmersion_cycleGraph_five_four`: unconditional $C_5$ tightness and
  sharpness witnesses (alongside `SimpleGraph.indepNum_cycleGraph_five` from `CslibFrontier`).
-/

@[expose] public section

namespace SimpleGraph

section PrivateHelpers

private lemma indepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  have hmem : ∀ n : ℕ, (∃ s : Finset V, G.IsNIndepSet n s) ↔ (∃ t : Finset W, H.IsNIndepSet n t) :=
    fun n ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hs.isIndepSet ha hb (fun hab ↦ hne (congrArg e hab)) (e.map_rel_iff.mp hadj),
       by simpa using hs.card_eq⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ht.isIndepSet ha hb (fun hab ↦ hne (congrArg e.symm hab))
          (e.symm.map_rel_iff.mp hadj),
       by simpa using ht.card_eq⟩⟩⟩
  simp only [indepNum]
  congr 1
  ext n
  exact hmem n

private lemma hasCliqueMinor_anti_le {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact (IsMinor.of_injective_of_adj (Fin.castLEEmb hle).injective
    (fun _ _ huv ↦ (Fin.castLEEmb hle).injective.ne huv)).trans h

private lemma eq_top_of_indepNum_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

end PrivateHelpers

section ConjectureDefs

/-- **Hadwiger's Conjecture (1943)**: every finite simple graph $G$ contains a $K_{\chi(G)}$-minor.
Defined on `Fin n` (with universe-polymorphic equivalence `SimpleGraph.hadwigerConjecture_iff`). -/
def HadwigerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueMinor G.chromaticNumber.toNat

lemma hadwigerConjecture_def :
    HadwigerConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueMinor G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma hadwigerConjecture_iff_fin :
    HadwigerConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueMinor G.chromaticNumber.toNat := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.HadwigerConjecture` over arbitrary
`Fintype` vertex types. -/
theorem hadwigerConjecture_iff.{u} :
    HadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.HasCliqueMinor G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm)
    rw [chromaticNumber_congr iso] at hfin
    exact (iso.isMinor_congr_right).mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
    rw [chromaticNumber_congr iso] at hu
    exact (iso.isMinor_congr_right).mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.HadwigerConjecture`. -/
theorem HadwigerConjecture.hasCliqueMinor.{u} (h : HadwigerConjecture)
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasCliqueMinor G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact hadwigerConjecture_iff.{u}.mp h V G

/-- **Lescure–Meyniel Problem (1985)**: every finite simple graph $G$ contains a strong
$K_{\chi(G)}$-immersion. -/
def LescureMeynielProblem : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasStrongCliqueImmersion G.chromaticNumber.toNat

lemma lescureMeynielProblem_def :
    LescureMeynielProblem =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasStrongCliqueImmersion G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma lescureMeynielProblem_iff_fin :
    LescureMeynielProblem ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasStrongCliqueImmersion G.chromaticNumber.toNat :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.LescureMeynielProblem`. -/
theorem lescureMeynielProblem_iff.{u} :
    LescureMeynielProblem ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.HasStrongCliqueImmersion G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm)
    rw [chromaticNumber_congr iso] at hfin
    exact iso.hasStrongCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
    rw [chromaticNumber_congr iso] at hu
    exact iso.hasStrongCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.LescureMeynielProblem`. -/
theorem LescureMeynielProblem.hasStrongCliqueImmersion.{u} (h : LescureMeynielProblem)
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasStrongCliqueImmersion G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact lescureMeynielProblem_iff.{u}.mp h V G

/-- **Abu-Khzam–Langston Conjecture (2003)**: every finite simple graph $G$ contains a (weak)
$K_{\chi(G)}$-immersion. -/
def AbuKhzamLangstonConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueImmersion G.chromaticNumber.toNat

lemma abuKhzamLangstonConjecture_def :
    AbuKhzamLangstonConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueImmersion G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma abuKhzamLangstonConjecture_iff_fin :
    AbuKhzamLangstonConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasCliqueImmersion G.chromaticNumber.toNat := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.AbuKhzamLangstonConjecture`. -/
theorem abuKhzamLangstonConjecture_iff.{u} :
    AbuKhzamLangstonConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.HasCliqueImmersion G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm)
    rw [chromaticNumber_congr iso] at hfin
    exact iso.hasCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
    rw [chromaticNumber_congr iso] at hu
    exact iso.hasCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.AbuKhzamLangstonConjecture`. -/
theorem AbuKhzamLangstonConjecture.hasCliqueImmersion.{u} (h : AbuKhzamLangstonConjecture)
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasCliqueImmersion G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact abuKhzamLangstonConjecture_iff.{u}.mp h V G

/-- **Vergara's $\chi$-Conjecture (2017)**: every finite simple graph $G$ with independence
number $\alpha(G) = 2$ contains a $K_{\chi(G)}$-immersion. -/
def VergaraChiConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.indepNum = 2 → G.HasCliqueImmersion G.chromaticNumber.toNat

lemma vergaraChiConjecture_def :
    VergaraChiConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasCliqueImmersion G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma vergaraChiConjecture_iff_fin :
    VergaraChiConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasCliqueImmersion G.chromaticNumber.toNat := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.VergaraChiConjecture`. -/
theorem vergaraChiConjecture_iff.{u} :
    VergaraChiConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → G.HasCliqueImmersion G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G hα ↦ ?_, fun h n G hα ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    rw [chromaticNumber_congr iso] at hfin
    exact iso.hasCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ((indepNum_eq_of_iso iso).trans hα)
    rw [chromaticNumber_congr iso] at hu
    exact iso.hasCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.VergaraChiConjecture`. -/
theorem VergaraChiConjecture.hasCliqueImmersion.{u} (h : VergaraChiConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2) :
    G.HasCliqueImmersion G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact vergaraChiConjecture_iff.{u}.mp h V G hα

/-- **Strong Vergara $\chi$-Conjecture**: every finite simple graph $G$ with independence
number $\alpha(G) = 2$ contains a strong $K_{\chi(G)}$-immersion. -/
def StrongVergaraChiConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.indepNum = 2 → G.HasStrongCliqueImmersion G.chromaticNumber.toNat

lemma strongVergaraChiConjecture_def :
    StrongVergaraChiConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasStrongCliqueImmersion G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma strongVergaraChiConjecture_iff_fin :
    StrongVergaraChiConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasStrongCliqueImmersion G.chromaticNumber.toNat := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.StrongVergaraChiConjecture`. -/
theorem strongVergaraChiConjecture_iff.{u} :
    StrongVergaraChiConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → G.HasStrongCliqueImmersion G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G hα ↦ ?_, fun h n G hα ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    rw [chromaticNumber_congr iso] at hfin
    exact iso.hasStrongCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ((indepNum_eq_of_iso iso).trans hα)
    rw [chromaticNumber_congr iso] at hu
    exact iso.hasStrongCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.StrongVergaraChiConjecture`. -/
theorem StrongVergaraChiConjecture.hasStrongCliqueImmersion.{u} (h : StrongVergaraChiConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2) :
    G.HasStrongCliqueImmersion G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact strongVergaraChiConjecture_iff.{u}.mp h V G hα

/-- **Vergara's $n$-Conjecture (2017)**: every finite simple graph $G$ on $n$ vertices with
independence number $\alpha(G) = 2$ contains a $K_{\lceil n/2 \rceil}$-immersion. -/
def VergaraNConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueImmersion ((n + 1) / 2)

lemma vergaraNConjecture_def :
    VergaraNConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueImmersion ((n + 1) / 2) :=
  rfl

@[simp, grind =]
lemma vergaraNConjecture_iff_fin :
    VergaraNConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueImmersion ((n + 1) / 2) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.VergaraNConjecture`. -/
theorem vergaraNConjecture_iff.{u} :
    VergaraNConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → G.HasCliqueImmersion ((Fintype.card V + 1) / 2) := by
  refine ⟨fun h V _ G hα ↦ ?_, fun h n G hα ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    exact iso.hasCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ((indepNum_eq_of_iso iso).trans hα)
    simpa using iso.hasCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.VergaraNConjecture`. -/
theorem VergaraNConjecture.hasCliqueImmersion.{u} (h : VergaraNConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum = 2) :
    G.HasCliqueImmersion ((Fintype.card V + 1) / 2) :=
  vergaraNConjecture_iff.{u}.mp h V G hα

/-- **Strong Vergara $n$-Conjecture**: every finite simple graph $G$ on $n$ vertices with
independence number $\alpha(G) = 2$ contains a strong $K_{\lceil n/2 \rceil}$-immersion. -/
def StrongVergaraNConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.indepNum = 2 → G.HasStrongCliqueImmersion ((n + 1) / 2)

lemma strongVergaraNConjecture_def :
    StrongVergaraNConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasStrongCliqueImmersion ((n + 1) / 2) := rfl

@[simp, grind =]
lemma strongVergaraNConjecture_iff_fin :
    StrongVergaraNConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum = 2 → G.HasStrongCliqueImmersion ((n + 1) / 2) := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.StrongVergaraNConjecture`. -/
theorem strongVergaraNConjecture_iff.{u} :
    StrongVergaraNConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → G.HasStrongCliqueImmersion ((Fintype.card V + 1) / 2) := by
  refine ⟨fun h V _ G hα ↦ ?_, fun h n G hα ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    exact iso.hasStrongCliqueImmersion_iff.mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ((indepNum_eq_of_iso iso).trans hα)
    simpa using iso.hasStrongCliqueImmersion_iff.mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.StrongVergaraNConjecture`. -/
theorem StrongVergaraNConjecture.hasStrongCliqueImmersion.{u} (h : StrongVergaraNConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum = 2) :
    G.HasStrongCliqueImmersion ((Fintype.card V + 1) / 2) :=
  strongVergaraNConjecture_iff.{u}.mp h V G hα

end ConjectureDefs

section ConditionalImplications

/-- The Lescure–Meyniel Problem implies the Abu-Khzam–Langston Conjecture. -/
theorem LescureMeynielProblem.abuKhzamLangstonConjecture (h : LescureMeynielProblem) :
    AbuKhzamLangstonConjecture :=
  fun n G ↦ (h n G).hasCliqueImmersion

/-- The Lescure–Meyniel Problem implies the Strong Vergara $\chi$-Conjecture. -/
theorem LescureMeynielProblem.strongVergaraChiConjecture (h : LescureMeynielProblem) :
    StrongVergaraChiConjecture :=
  fun n G _ ↦ h n G

/-- The Abu-Khzam–Langston Conjecture implies Vergara's $\chi$-Conjecture. -/
theorem AbuKhzamLangstonConjecture.vergaraChiConjecture (h : AbuKhzamLangstonConjecture) :
    VergaraChiConjecture :=
  fun n G _ ↦ h n G

/-- The Strong Vergara $\chi$-Conjecture implies Vergara's $\chi$-Conjecture. -/
theorem StrongVergaraChiConjecture.vergaraChiConjecture (h : StrongVergaraChiConjecture) :
    VergaraChiConjecture :=
  fun n G hα ↦ (h n G hα).hasCliqueImmersion

/-- The Strong Vergara $n$-Conjecture implies Vergara's $n$-Conjecture. -/
theorem StrongVergaraNConjecture.vergaraNConjecture (h : StrongVergaraNConjecture) :
    VergaraNConjecture :=
  fun n G hα ↦ (h n G hα).hasCliqueImmersion

/-- Conditional on Hadwiger's Conjecture, every nonempty finite graph $G$ contains a
$K_{\lceil |V| / \alpha(G) \rceil}$-minor. -/
theorem HadwigerConjecture.hasCliqueMinor_ceilDiv_indepNum.{u} (h : HadwigerConjecture)
    {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.HasCliqueMinor ((Fintype.card V + G.indepNum - 1) / G.indepNum) :=
  hasCliqueMinor_anti_le (ceilDiv_indepNum_le_toNat_chromaticNumber G) (h.hasCliqueMinor G)

/-- Vergara's $\chi$-Conjecture implies Vergara's $n$-Conjecture. -/
theorem VergaraChiConjecture.vergaraNConjecture (h : VergaraChiConjecture) : VergaraNConjecture :=
  fun n G hα ↦
    (h n G hα).anti_le (by
      simpa using half_card_add_one_le_toNat_chromaticNumber_of_indepNum_le_two hα.le)

/-- The Strong Vergara $\chi$-Conjecture implies the Strong Vergara $n$-Conjecture. -/
theorem StrongVergaraChiConjecture.strongVergaraNConjecture (h : StrongVergaraChiConjecture) :
    StrongVergaraNConjecture :=
  fun n G hα ↦
    (h n G hα).anti_le (by
      simpa using half_card_add_one_le_toNat_chromaticNumber_of_indepNum_le_two hα.le)

/-- Extending `SimpleGraph.VergaraChiConjecture` from $\alpha(G) = 2$ to $\alpha(G) \le 2$ (graphs
with $\alpha(G) \le 1$ are complete and trivially satisfy the conclusion). -/
theorem VergaraChiConjecture.hasCliqueImmersion_of_indepNum_le_two.{u} (h : VergaraChiConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasCliqueImmersion G.chromaticNumber.toNat := by
  by_cases h2 : G.indepNum = 2
  · exact h.hasCliqueImmersion h2
  · have htop : G = ⊤ := eq_top_of_indepNum_le_one (by omega)
    subst htop
    obtain ⟨hfin⟩ := nonempty_fintype V
    refine HasCliqueImmersion.of_le_cliqueNum ?_
    simp [chromaticNumber_top, cliqueNum_top]

/-- Extending `SimpleGraph.StrongVergaraChiConjecture` from $\alpha(G) = 2$ to
$\alpha(G) \le 2$. -/
theorem StrongVergaraChiConjecture.hasStrongCliqueImmersion_of_indepNum_le_two.{u}
    (h : StrongVergaraChiConjecture) {V : Type u} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) : G.HasStrongCliqueImmersion G.chromaticNumber.toNat := by
  by_cases h2 : G.indepNum = 2
  · exact h.hasStrongCliqueImmersion h2
  · have htop : G = ⊤ := eq_top_of_indepNum_le_one (by omega)
    subst htop
    obtain ⟨hfin⟩ := nonempty_fintype V
    refine HasStrongCliqueImmersion.of_le_cliqueNum ?_
    simp [chromaticNumber_top, cliqueNum_top]

end ConditionalImplications

section CycleFiveWitnesses

/-- Positive unconditional witness on $C_5$: the $5$-cycle contains a strong totally odd
$K_3$-immersion on branch vertices $\{0, 1, 2\}$, realizing the missing edge $\{0, 2\}$ via the
length-$3$ path `0 - 4 - 3 - 2`. -/
theorem hasStrongTotallyOddCliqueImmersion_cycleGraph_five :
    (cycleGraph 5).HasStrongTotallyOddCliqueImmersion 3 := by
  let B : Finset (Fin 5) := {0, 1, 2}
  have hcard : B.card = 3 := by decide
  rw [← hcard]
  refine HasStrongTotallyOddCliqueImmersionOn.hasStrongTotallyOddCliqueImmersion_card ?_
  have h04 : (cycleGraph 5).Adj 0 4 := by rw [cycleGraph_adj]; decide
  have h43 : (cycleGraph 5).Adj 4 3 := by rw [cycleGraph_adj]; decide
  have h32 : (cycleGraph 5).Adj 3 2 := by rw [cycleGraph_adj]; decide
  let q02 : (cycleGraph 5).Walk 0 2 := Walk.cons h04 (Walk.cons h43 (Walk.cons h32 .nil))
  have hq02_path : q02.IsPath := Walk.IsPath.mk' (by simp [q02])
  have hq02_odd : Odd q02.length := ⟨1, by simp [q02]⟩
  have hmiss : ∀ {u v : Fin 5}, u ∈ (B : Set (Fin 5)) → v ∈ (B : Set (Fin 5)) → u ≠ v →
      ¬ (cycleGraph 5).Adj u v → (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v hu hv hne hna
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact (hna (by rw [cycleGraph_adj]; decide)).elim | decide
  let Q : ∀ ⦃u v : Fin 5⦄, u ∈ (B : Set (Fin 5)) → v ∈ (B : Set (Fin 5)) → u ≠ v →
      ¬ (cycleGraph 5).Adj u v → (cycleGraph 5).Walk u v := fun u v hu hv hne hna ↦
    if h02 : u = 0 ∧ v = 2 then h02.1.symm ▸ h02.2.symm ▸ q02
    else
      have h20 : u = 2 ∧ v = 0 := (hmiss hu hv hne hna).resolve_left h02
      h20.1.symm ▸ h20.2.symm ▸ q02.reverse
  refine hasStrongTotallyOddCliqueImmersionOn_of_missing_edges_unsymmetrized Q ?_ ?_ ?_ ?_
  · intro u v hu hv hne hna
    rcases hmiss hu hv hne hna with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Q] using hq02_path
    · simpa [Q] using hq02_path.reverse
  · intro u v hu hv hne hna w hw hmem
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hmiss hu hv hne hna with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Q, and_self, ↓reduceDIte, q02, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | (simp at hw)
    · have hne02 : ¬ ((2 : Fin 5) = 0 ∧ (0 : Fin 5) = 2) := by decide
      simp only [Q, hne02, ↓reduceDIte, Walk.support_reverse, List.mem_reverse, q02,
        Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | (simp at hw)
  · intro u v hu hv hne hna
    rcases hmiss hu hv hne hna with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Q] using hq02_odd
    · simpa [Q, Walk.length_reverse] using hq02_odd
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hne₁ hna₁ hu₂ hv₂ hne₂ hna₂ hne
    exfalso; apply hne
    rcases hmiss hu₁ hv₁ hne₁ hna₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmiss hu₂ hv₂ hne₂ hna₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Positive unconditional minor witness on $C_5$: the $5$-cycle contains a $K_3$-minor via the
three connected branch sets $\{0\}$, $\{1\}$, and $\{2, 3, 4\}$. -/
theorem hasCliqueMinor_cycleGraph_five : (cycleGraph 5).HasCliqueMinor 3 := by
  let S : Fin 3 → Set (Fin 5) := fun i ↦ match i with
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {2, 3, 4}
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨S, ?_⟩
  rw [isMinorModel_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases u <;> simp [S]
  · fin_cases u
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨0, by simp [S]⟩⟩⟩
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨1, by simp [S]⟩⟩⟩
    · have h23 : ((cycleGraph 5).induce (S 2)).Adj ⟨2, by simp [S]⟩ ⟨3, by simp [S]⟩ := by
        rw [induce_adj, cycleGraph_adj]; decide
      have h34 : ((cycleGraph 5).induce (S 2)).Adj ⟨3, by simp [S]⟩ ⟨4, by simp [S]⟩ := by
        rw [induce_adj, cycleGraph_adj]; decide
      have hreach3 : ∀ x : S 2, ((cycleGraph 5).induce (S 2)).Reachable ⟨3, by simp [S]⟩ x := by
        rintro ⟨x, hx⟩
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact h23.symm.reachable
        · exact .refl _
        · exact h34.reachable
      rw [connected_iff]
      exact ⟨fun x y ↦ (hreach3 x).symm.trans (hreach3 y), ⟨⟨3, by simp [S]⟩⟩⟩
  · fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · simp [S]
    · simp [S]
    · simp [S]
    · exact False.elim (huv rfl)
    · simp [S]
    · simp [S]
    · simp [S]
    · exact False.elim (huv rfl)
  · fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact ⟨0, by simp [S], 1, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact ⟨0, by simp [S], 4, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact ⟨1, by simp [S], 0, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact False.elim (huv rfl)
    · exact ⟨1, by simp [S], 2, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact ⟨4, by simp [S], 0, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact ⟨2, by simp [S], 1, by simp [S], by rw [cycleGraph_adj]; decide⟩
    · exact False.elim (huv rfl)

/-- Sharpness witness on $C_5$: every vertex of $C_5$ has degree $2$, so $C_5$ contains no
$K_4$-immersion. -/
theorem not_hasCliqueImmersion_cycleGraph_five_four : ¬ (cycleGraph 5).HasCliqueImmersion 4 := by
  classical
  rintro ⟨f, hf⟩
  have hdeg := hf.degree_le (0 : Fin 4)
  have hK : (⊤ : SimpleGraph (Fin 4)).degree (0 : Fin 4) = 3 := by
    have hset : (⊤ : SimpleGraph (Fin 4)).neighborFinset 0 = Finset.univ.erase 0 := by
      ext x; simp
    simp [← card_neighborFinset_eq_degree, hset]
  have hC : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := by
    intro v
    fin_cases v <;>
      · rw [← card_neighborFinset_eq_degree]
        decide
  rw [hK, hC (f 0)] at hdeg
  omega

end CycleFiveWitnesses

end SimpleGraph
