module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.MapSurgery
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GraphicalPres

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Disc Diagrams over Graphical Presentations

Defines combinatorial disc diagrams `Group.ThetaDiagram` over a folded graphical presentation
`Group.GraphicalPresentation`, establishes basic properties of boundary words, induced relator
walks, and reducedness predicates, and constructs disc diagrams representing elements of the
normal closure of the relators via polygon bouquets.

## Main declarations

* `Group.IsCyclicallyReducedWord`, `Group.ThetaDiagram`: combinatorial disc diagrams, boundary
  words, induced relator walks, and reducedness predicates (`NoBacktracks`, `IsEdgeMatch`,
  `NoInternalMatch`, `NoSpurs`, `IsReduced`).
* `Group.ThetaDiagram.singleFace`, `Group.ThetaDiagram.singleEdge`, `Group.ThetaDiagram.wedge`,
  `Group.ThetaDiagram.attachEdge`, `Group.ThetaDiagram.conjugate`: elementary diagram builders.
* `Group.exists_thetaDiagram_of_mem_normalClosure`: every nontrivial element of
  `Subgroup.normalClosure P.relatorWords` is represented by the boundary word of a disc diagram.
-/

@[expose] public section

namespace Group

section ThetaDiagramDef

/-- A word `w` is cyclically reduced if no adjacent pair (including wrap-around) cancels. -/
def IsCyclicallyReducedWord {S : Type*} (w : List (S × Bool)) : Prop :=
  IsReducedWord w ∧ ∀ (h : 0 < w.length), w[0] ≠ flipLetter w[w.length - 1]

/-- Combinatorial disc diagram over a folded graphical presentation `P`. -/
structure ThetaDiagram {S : Type} (P : GraphicalPresentation S) where
  /-- Underlying finite combinatorial map. -/
  M : CombMap
  /-- No isolated vertices. -/
  hiso : IsEmpty M.Iso
  /-- Connected underlying map. -/
  hconn : M.numComps = 1
  /-- Planar underlying map (`χ(M) = 2`). -/
  hpl : M.eulerChar = 2
  /-- Distinguished exterior face. -/
  fExt : Quotient (orbitSetoid M.φ)
  /-- Starting dart on the exterior face. -/
  dStart : M.Dart
  /-- `dStart` lies in `fExt`. -/
  dStart_mem : faceOf M dStart = fExt
  /-- Signed-letter labeling of darts. -/
  lbl : M.Dart → S × Bool
  /-- Opposite darts carry opposite letter orientations. -/
  lbl_α : ∀ d, lbl (M.α d) = flipLetter (lbl d)
  /-- Relator graph index assigned to each interior face. -/
  rel : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt → P.Rel
  /-- Relator-graph vertex assigned to the tail of each dart of an interior face. -/
  vMap : ∀ (f : Quotient (orbitSetoid M.φ)) (hf : f ≠ fExt) (d : M.Dart),
    faceOf M d = f → P.V (rel f hf)
  /-- Consecutive darts around an interior face map to adjacent vertices in the relator graph. -/
  vMap_adj : ∀ (f : Quotient (orbitSetoid M.φ)) (hf : f ≠ fExt) (d : M.Dart)
    (hd : faceOf M d = f),
    P.adj (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd))
  /-- Relator-graph edge labels match the dart labels. -/
  vMap_lbl : ∀ (f : Quotient (orbitSetoid M.φ)) (hf : f ≠ fExt) (d : M.Dart)
    (hd : faceOf M d = f),
    P.lbl (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd)) = lbl d

namespace ThetaDiagram

variable {S : Type} {P : GraphicalPresentation S}

/-- Number of darts in a face `f` of `D`. -/
noncomputable def faceLen (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun d : D.M.Dart ↦ faceOf D.M d = f)).card

/-- `faceLen D (faceOf D.M d)` equals `cycleLen D.M.φ d`. -/
theorem faceLen_eq_cycleLen (D : ThetaDiagram P) (d : D.M.Dart) :
    D.faceLen (faceOf D.M d) = cycleLen D.M.φ d := by
  classical
  unfold faceLen
  exact (cycleLen_eq_card_orbit D.M.φ d).symm

/-- Every face has positive length. -/
theorem faceLen_pos (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ)) :
    0 < D.faceLen f := by
  refine Quotient.inductionOn f fun d ↦ ?_
  change 0 < D.faceLen (faceOf D.M d)
  rw [D.faceLen_eq_cycleLen d]
  exact cycleLen_pos D.M.φ d

/-- Boundary word read along `D.fExt` starting at `D.dStart`. -/
noncomputable def boundaryWord (D : ThetaDiagram P) : List (S × Bool) :=
  (List.finRange (cycleLen D.M.φ D.dStart)).map fun i ↦ D.lbl ((D.M.φ ^ i.1) D.dStart)

/-- Length of `boundaryWord D` equals `cycleLen D.M.φ D.dStart`. -/
@[simp] theorem boundaryWord_length (D : ThetaDiagram P) :
    D.boundaryWord.length = cycleLen D.M.φ D.dStart := by
  simp [boundaryWord]

/-- Indexing into `boundaryWord D`. -/
theorem boundaryWord_getElem (D : ThetaDiagram P) {i : ℕ} (hi : i < D.boundaryWord.length) :
    D.boundaryWord[i] = D.lbl ((D.M.φ ^ i) D.dStart) := by
  simp [boundaryWord]

/-- Number of interior faces (`numFaces - 1`) of `D`. -/
noncomputable def numInteriorFaces (D : ThetaDiagram P) : ℕ :=
  D.M.numFaces - 1

/-- `numInteriorFaces` equals the cardinality of the non-exterior faces. -/
theorem numInteriorFaces_eq_card_erase (D : ThetaDiagram P)
    [DecidableEq (Quotient (orbitSetoid D.M.φ))] [Fintype (Quotient (orbitSetoid D.M.φ))] :
    D.numInteriorFaces =
      ((Finset.univ : Finset (Quotient (orbitSetoid D.M.φ))).erase D.fExt).card := by
  have hi0 : Fintype.card D.M.Iso = 0 := by
    have := D.hiso; exact Fintype.card_eq_zero
  have hF : D.M.numFaces = Fintype.card (Quotient (orbitSetoid D.M.φ)) := by
    change numCycles D.M.φ + Fintype.card D.M.Iso = _
    rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]
  rw [Finset.card_erase_of_mem (Finset.mem_univ D.fExt), Finset.card_univ]
  unfold numInteriorFaces
  omega

/-- Walk of length `L` in `P.V (D.rel f hf)` induced by iterating `D.M.φ` from `d₀ ∈ f`. -/
def faceWalk (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt)
    (d₀ : D.M.Dart) (hd₀ : faceOf D.M d₀ = f) (L : ℕ) : Fin (L + 1) → P.V (D.rel f hf) :=
  fun i ↦ D.vMap f hf ((D.M.φ ^ i.1) d₀) ((faceOf_pow_φ D.M i.1 d₀).trans hd₀)

/-- `faceWalk` is a valid graph walk in `P.V (D.rel f hf)`. -/
theorem isGraphWalk_faceWalk (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ))
    (hf : f ≠ D.fExt) (d₀ : D.M.Dart) (hd₀ : faceOf D.M d₀ = f) (L : ℕ) :
    IsGraphWalk (P.adj (D.rel f hf)) (D.faceWalk f hf d₀ hd₀ L) := by
  rw [isGraphWalk_def]
  intro i
  have hstep := D.vMap_adj f hf ((D.M.φ ^ i.1) d₀) ((faceOf_pow_φ D.M i.1 d₀).trans hd₀)
  have hpow : D.M.φ ((D.M.φ ^ i.1) d₀) = (D.M.φ ^ (i.1 + 1)) d₀ := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hnext : D.vMap f hf (D.M.φ ((D.M.φ ^ i.1) d₀))
      ((faceOf_φ D.M _).trans ((faceOf_pow_φ D.M i.1 d₀).trans hd₀)) =
      D.faceWalk f hf d₀ hd₀ L i.succ := by
    dsimp only [faceWalk, Fin.val_succ]; congr 1
  rw [← hnext]; exact hstep

/-- Label word of `faceWalk` reads `D.lbl` along the `φ`-orbit of `d₀`. -/
theorem walkWord_faceWalk (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ))
    (hf : f ≠ D.fExt) (d₀ : D.M.Dart) (hd₀ : faceOf D.M d₀ = f) (L : ℕ) :
    walkWord (P.lbl (D.rel f hf)) (D.faceWalk f hf d₀ hd₀ L) =
      (List.finRange L).map fun i ↦ D.lbl ((D.M.φ ^ i.1) d₀) := by
  rw [walkWord_def]
  congr 1; funext i
  have hlbl := D.vMap_lbl f hf ((D.M.φ ^ i.1) d₀) ((faceOf_pow_φ D.M i.1 d₀).trans hd₀)
  have hpow : D.M.φ ((D.M.φ ^ i.1) d₀) = (D.M.φ ^ (i.1 + 1)) d₀ := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hnext : D.vMap f hf (D.M.φ ((D.M.φ ^ i.1) d₀))
      ((faceOf_φ D.M _).trans ((faceOf_pow_φ D.M i.1 d₀).trans hd₀)) =
      D.faceWalk f hf d₀ hd₀ L i.succ := by
    dsimp only [faceWalk, Fin.val_succ]; congr 1
  rw [← hnext]; exact hlbl

/-- No interior dart backtracks into the inverse letter at the next dart of its face. -/
def NoBacktracks (D : ThetaDiagram P) : Prop :=
  ∀ d : D.M.Dart, faceOf D.M d ≠ D.fExt → D.lbl (D.M.φ d) ≠ flipLetter (D.lbl d)

/-- Interior edge `d` separates two distinct interior faces matched by a deck symmetry. -/
def IsEdgeMatch (D : ThetaDiagram P) (d : D.M.Dart) : Prop :=
  ∃ (hf₁ : faceOf D.M d ≠ D.fExt) (hf₂ : faceOf D.M (D.M.α d) ≠ D.fExt),
    faceOf D.M d ≠ faceOf D.M (D.M.α d) ∧
      ∃ (hr : D.rel _ hf₁ = D.rel _ hf₂) (τ : P.Deck (D.rel _ hf₁)),
        hr ▸ D.vMap _ hf₂ (D.M.α d) rfl =
          P.act (D.rel _ hf₁) τ (D.vMap _ hf₁ (D.M.φ d) (faceOf_φ D.M d))

/-- No interior edge separating distinct interior faces is deck-matched. -/
def NoInternalMatch (D : ThetaDiagram P) : Prop :=
  ∀ d : D.M.Dart, ¬ D.IsEdgeMatch d

/-- No exterior dart is a spur (`M.φ d = M.α d`). -/
def NoSpurs (D : ThetaDiagram P) : Prop :=
  ∀ d : D.M.Dart, faceOf D.M d = D.fExt → D.M.φ d ≠ D.M.α d

/-- A disc diagram is reduced if it has no interior backtracks and no internal deck-matches. -/
def IsReduced (D : ThetaDiagram P) : Prop :=
  D.NoBacktracks ∧ D.NoInternalMatch

/-- Under `NoBacktracks`, every `faceWalk` is a reduced walk in its relator graph. -/
theorem isReducedWalk_faceWalk (D : ThetaDiagram P) (hnb : D.NoBacktracks)
    (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (d₀ : D.M.Dart)
    (hd₀ : faceOf D.M d₀ = f) (L : ℕ) :
    IsReducedWalk (D.faceWalk f hf d₀ hd₀ L) := by
  rw [P.isReducedWalk_iff_isReducedWord (D.isGraphWalk_faceWalk f hf d₀ hd₀ L),
    D.walkWord_faceWalk, isReducedWord_def]
  intro i hi
  have hiL : i + 1 < L := by simpa using hi
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hne : faceOf D.M ((D.M.φ ^ i) d₀) ≠ D.fExt := by
    rw [faceOf_pow_φ, hd₀]; exact hf
  have hnbi := hnb ((D.M.φ ^ i) d₀) hne
  rwa [← Equiv.Perm.mul_apply, ← pow_succ'] at hnbi

/-- Under `NoBacktracks`, every interior face has length at least its relator's girth. -/
theorem girth_le_faceLen (D : ThetaDiagram P) (hnb : D.NoBacktracks)
    (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) :
    P.girth (D.rel f hf) ≤ D.faceLen f := by
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
  change faceOf D.M d₀ = f at hd₀
  let L := cycleLen D.M.φ d₀
  have hL : D.faceLen f = L := by rw [← hd₀, D.faceLen_eq_cycleLen d₀]
  rw [hL]
  refine P.girth_le (D.rel f hf) L (D.faceWalk f hf d₀ hd₀ L) (cycleLen_pos D.M.φ d₀)
    (D.isGraphWalk_faceWalk f hf d₀ hd₀ L) (D.isReducedWalk_faceWalk hnb f hf d₀ hd₀ L) ?_
  dsimp only [faceWalk, Fin.val_zero, Fin.val_last]
  simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
  congr 1; exact (pow_cycleLen D.M.φ d₀).symm

/-- In a folded graphical presentation, if two opposite-labeled edges in `r₁ = r₂` agree at one
endpoint under deck element `τ`, they agree at the other endpoint under `τ`. -/
theorem folded_edge_match {r₁ r₂ : P.Rel} (hr : r₁ = r₂) (τ : P.Deck r₁)
    {u₁ v₁ : P.V r₁} {u₂ v₂ : P.V r₂} {a : S × Bool}
    (ha1 : P.adj r₁ u₁ v₁) (hl1 : P.lbl r₁ u₁ v₁ = a)
    (ha2 : P.adj r₂ v₂ u₂) (hl2 : P.lbl r₂ v₂ u₂ = flipLetter a)
    (hstart : hr ▸ u₂ = P.act r₁ τ u₁) : hr ▸ v₂ = P.act r₁ τ v₁ := by
  cases hr
  dsimp only at hstart ⊢
  have h1 := P.act_adj r₁ τ u₁ v₁ ha1
  have hl1' : P.lbl r₁ (P.act r₁ τ u₁) (P.act r₁ τ v₁) = a := by
    rw [P.act_lbl r₁ τ u₁ v₁ ha1, hl1]
  have h2 : P.adj r₁ u₂ v₂ := P.symm r₁ v₂ u₂ ha2
  have hl2' : P.lbl r₁ u₂ v₂ = a := by
    rw [P.lbl_symm r₁ v₂ u₂ ha2, hl2, flipLetter_flipLetter]
  rw [hstart] at h2 hl2'
  exact P.folded r₁ _ _ _ h2 h1 (hl2'.trans hl1'.symm)

/-- Matching the tail of `d` with the head of `M.α d` implies `IsEdgeMatch D d`. -/
theorem isEdgeMatch_of_start_match (D : ThetaDiagram P) (d : D.M.Dart)
    (hf₁ : faceOf D.M d ≠ D.fExt) (hf₂ : faceOf D.M (D.M.α d) ≠ D.fExt)
    (hne : faceOf D.M d ≠ faceOf D.M (D.M.α d))
    (hr : D.rel _ hf₁ = D.rel _ hf₂) (τ : P.Deck (D.rel _ hf₁))
    (hstart : hr ▸ D.vMap _ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) =
      P.act (D.rel _ hf₁) τ (D.vMap _ hf₁ d rfl)) : D.IsEdgeMatch d :=
  ⟨hf₁, hf₂, hne, hr, τ, folded_edge_match hr τ (D.vMap_adj _ hf₁ d rfl)
    (D.vMap_lbl _ hf₁ d rfl) (D.vMap_adj _ hf₂ (D.M.α d) rfl)
    ((D.vMap_lbl _ hf₂ (D.M.α d) rfl).trans (D.lbl_α d)) hstart⟩

/-- Matching the head of `d` with the tail of `M.α d` also matches the tail of `d` with the head of
`M.α d` under the same deck element `τ`. -/
theorem isEdgeMatch_end_match (D : ThetaDiagram P) (d : D.M.Dart)
    (hf₁ : faceOf D.M d ≠ D.fExt) (hf₂ : faceOf D.M (D.M.α d) ≠ D.fExt)
    (hr : D.rel _ hf₁ = D.rel _ hf₂) (τ : P.Deck (D.rel _ hf₁))
    (hmatch : hr ▸ D.vMap _ hf₂ (D.M.α d) rfl =
      P.act (D.rel _ hf₁) τ (D.vMap _ hf₁ (D.M.φ d) (faceOf_φ D.M d))) :
    hr ▸ D.vMap _ hf₂ (D.M.φ (D.M.α d)) (faceOf_φ D.M (D.M.α d)) =
      P.act (D.rel _ hf₁) τ (D.vMap _ hf₁ d rfl) :=
  folded_edge_match hr τ (P.symm _ _ _ (D.vMap_adj _ hf₁ d rfl))
    (by rw [P.lbl_symm _ _ _ (D.vMap_adj _ hf₁ d rfl), D.vMap_lbl _ hf₁ d rfl])
    (P.symm _ _ _ (D.vMap_adj _ hf₂ (D.M.α d) rfl))
    (by rw [P.lbl_symm _ _ _ (D.vMap_adj _ hf₂ (D.M.α d) rfl), D.vMap_lbl _ hf₂ (D.M.α d) rfl,
      D.lbl_α]) hmatch

/-- A cyclically reduced boundary word automatically implies `NoSpurs`. -/
theorem noSpurs_of_isCyclicallyReducedWord (D : ThetaDiagram P)
    (hcr : IsCyclicallyReducedWord D.boundaryWord) : D.NoSpurs := by
  intro d hd hφ
  have hsc : D.M.φ.SameCycle D.dStart d :=
    (faceOf_eq_iff D.M D.dStart d).mp (D.dStart_mem.trans hd.symm)
  rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart d).mp hsc with ⟨k, hk⟩
  let L := cycleLen D.M.φ D.dStart
  let i := k % L
  have hi : i < L := Nat.mod_lt k (cycleLen_pos D.M.φ D.dStart)
  have hdi : (D.M.φ ^ i) D.dStart = d := by rw [pow_mod_cycleLen, hk]
  have hlbl_eq : D.lbl (D.M.φ d) = flipLetter (D.lbl d) := by rw [hφ, D.lbl_α]
  by_cases hlast : i + 1 < L
  · have hne := hcr.1 i (by rw [D.boundaryWord_length]; exact hlast)
    rw [D.boundaryWord_getElem, D.boundaryWord_getElem, pow_succ', Equiv.Perm.mul_apply, hdi] at hne
    exact hne hlbl_eq
  · have heq : i = L - 1 := by omega
    have hne := hcr.2 (by rw [D.boundaryWord_length]; exact cycleLen_pos D.M.φ D.dStart)
    rw [D.boundaryWord_getElem, D.boundaryWord_getElem] at hne
    have h0 : D.M.φ d = (D.M.φ ^ 0) D.dStart := by
      rw [← hdi, ← Equiv.Perm.mul_apply, ← pow_succ', show i + 1 = L by omega,
        pow_cycleLen, pow_zero, Equiv.Perm.coe_one, id_eq]
    have hL1 : (D.M.φ ^ (D.boundaryWord.length - 1)) D.dStart = d := by
      rw [D.boundaryWord_length, ← heq, hdi]
    rw [← h0, hL1] at hne; exact hne hlbl_eq

/-- Under `NoBacktracks` and `NoSpurs`, `D.M.σ` has no fixed points. -/
theorem σ_ne_self_of_noBacktracks_noSpurs (D : ThetaDiagram P) (hnb : D.NoBacktracks)
    (hns : D.NoSpurs) (d : D.M.Dart) : D.M.σ d ≠ d := by
  intro hfix
  have hφα : D.M.φ (D.M.α d) = D.M.α (D.M.α d) := by
    rw [CombMap.φ_apply, D.M.α_involution, hfix]
  by_cases h : faceOf D.M (D.M.α d) = D.fExt
  · exact hns (D.M.α d) h hφα
  · exact hnb (D.M.α d) h (by rw [hφα, D.lbl_α])

/-- Every disc diagram without exterior spurs has at least one interior face. -/
theorem numInteriorFaces_pos_of_noSpurs (D : ThetaDiagram P) (hns : D.NoSpurs) :
    1 ≤ D.numInteriorFaces := by
  by_contra hlt
  have h0 : D.numInteriorFaces = 0 := by omega
  classical
  have hi0 : Fintype.card D.M.Iso = 0 := by have := D.hiso; exact Fintype.card_eq_zero
  have hF_pos : 1 ≤ D.M.numFaces := by
    change 1 ≤ numCycles D.M.φ + Fintype.card D.M.Iso
    rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨D.fExt⟩
  have hF1 : D.M.numFaces = 1 := by
    have : D.numInteriorFaces = D.M.numFaces - 1 := rfl; omega
  have hV : D.M.numVerts = D.M.numEdges + 1 := by
    have : (D.M.numVerts : ℤ) - (D.M.numEdges : ℤ) + (D.M.numFaces : ℤ) = 2 := D.hpl; omega
  have hall_ext : ∀ d : D.M.Dart, faceOf D.M d = D.fExt := by
    intro d
    have hcard1 : Fintype.card (Quotient (orbitSetoid D.M.φ)) = 1 := by
      have : numCycles D.M.φ + Fintype.card D.M.Iso = 1 := hF1
      rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card] at this; exact this
    have hsub : Subsingleton (Quotient (orbitSetoid D.M.φ)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim (faceOf D.M d) D.fExt
  have hdeg2 : ∀ v : Quotient (orbitSetoid D.M.σ),
      2 ≤ (Finset.univ.filter (fun d : D.M.Dart ↦ vertOf D.M d = v)).card := by
    intro v
    refine Quotient.inductionOn v fun d ↦ ?_
    have hσne : D.M.σ d ≠ d := fun hfix ↦
      hns (D.M.α d) (hall_ext (D.M.α d)) (by rw [CombMap.φ_apply, D.M.α_involution, hfix])
    have hsub : ({d, D.M.σ d} : Finset D.M.Dart) ⊆
        Finset.univ.filter (fun x : D.M.Dart ↦ vertOf D.M x = vertOf D.M d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl
      · rfl
      · exact vertOf_σ D.M d
    calc 2 = ({d, D.M.σ d} : Finset D.M.Dart).card := (Finset.card_pair hσne.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum : Fintype.card D.M.Dart =
      ∑ v : Quotient (orbitSetoid D.M.σ),
        (Finset.univ.filter (fun d : D.M.Dart ↦ vertOf D.M d = v)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := vertOf D.M) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have h2V : 2 * D.M.numVerts ≤ Fintype.card D.M.Dart := by
    have hVcard : Fintype.card (Quotient (orbitSetoid D.M.σ)) = D.M.numVerts := by
      change _ = numCycles D.M.σ + Fintype.card D.M.Iso
      rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]
    calc 2 * D.M.numVerts = ∑ _v : Quotient (orbitSetoid D.M.σ), 2 := by
          rw [Finset.sum_const, Finset.card_univ, hVcard, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : Quotient (orbitSetoid D.M.σ),
            (Finset.univ.filter (fun d : D.M.Dart ↦ vertOf D.M d = v)).card :=
          Finset.sum_le_sum fun v _ ↦ hdeg2 v
      _ = Fintype.card D.M.Dart := hsum.symm
  have h2E := D.M.two_mul_numEdges; omega

/-- Change the starting dart on `D.fExt`. -/
def rotateStart (D : ThetaDiagram P) (d' : D.M.Dart) (hd' : faceOf D.M d' = D.fExt) :
    ThetaDiagram P where
  M := D.M
  hiso := D.hiso
  hconn := D.hconn
  hpl := D.hpl
  fExt := D.fExt
  dStart := d'
  dStart_mem := hd'
  lbl := D.lbl
  lbl_α := D.lbl_α
  rel := D.rel
  vMap := D.vMap
  vMap_adj := D.vMap_adj
  vMap_lbl := D.vMap_lbl

end ThetaDiagram

end ThetaDiagramDef

section DiagramConstructions

variable {S : Type} (P : GraphicalPresentation S)

/-- Single-polygon disc diagram from a nontrivial closed walk `p` in relator graph `P.V r`. -/
def ThetaDiagram.singleFace (r : P.Rel) (m : ℕ) (hm : 0 < m) (p : Fin (m + 1) → P.V r)
    (hp : IsGraphWalk (P.adj r) p) (hclosed : p 0 = p (Fin.last m)) : ThetaDiagram P :=
  let M := CombMap.polygon m hm
  let inv := CombMap.polygon_invariants m hm
  have hp_symm : ∀ i : Fin m, p ((nextFin hm).symm i).succ = p i.castSucc := by
    intro i
    let j : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩
    have hj_next : nextFin hm j = i := by
      apply Fin.ext
      have h1 := nextFin_pow hm 1 j
      rw [pow_one] at h1
      rw [h1]
      dsimp only [j]
      have hmod : ((i.1 + m - 1) % m + 1) % m = (i.1 + m) % m := by
        rw [Nat.mod_add_mod, show i.1 + m - 1 + 1 = i.1 + m by omega]
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hsymm : (nextFin hm).symm i = j := by
      rw [← hj_next, Equiv.symm_apply_apply]
    rw [hsymm]
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · have h1 : j.succ = Fin.last m := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last, j, h0, Nat.zero_add]
        rw [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        omega
      rw [h1, show i.castSucc = 0 from Fin.ext (by simp [h0]), hclosed]
    · congr 1; apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc, j]
      rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.1 - 1 < m by omega)]
      omega
  have hfalse : ∀ (f : Quotient (orbitSetoid M.φ)), f ≠ faceOf M (⟨0, hm⟩, true) →
      ∀ (d : Fin m × Bool), faceOf M d = f → d.2 = false := fun f hf d hd ↦ by
    cases hdb : d.2
    · rfl
    · exfalso; apply hf; rw [← hd]
      exact Quotient.sound ((CombMap.polygon_φ_sameCycle_iff m hm d (⟨0, hm⟩, true)).mpr hdb)
  { M := M
    hiso := CombMap.polygon_isEmpty_iso m hm
    hconn := inv.1
    hpl := inv.2.1
    fExt := faceOf M (⟨0, hm⟩, true)
    dStart := (⟨0, hm⟩, true)
    dStart_mem := rfl
    lbl := fun d ↦ if d.2 then P.lbl r (p d.1.castSucc) (p d.1.succ)
      else flipLetter (P.lbl r (p d.1.castSucc) (p d.1.succ))
    lbl_α := fun ⟨i, b⟩ ↦ by cases b <;> simp [M]
    rel := fun _ _ ↦ r
    vMap := fun _ _ d _ ↦ p d.1.succ
    vMap_adj := fun f hf d hd ↦ by
      have hb := hfalse f hf d hd
      have hφd : M.φ d = ((nextFin hm).symm d.1, false) := by
        rw [CombMap.polygon_φ_apply, hb]; rfl
      change P.adj r (p d.1.succ) (p (M.φ d).1.succ)
      rw [hφd]
      change P.adj r (p d.1.succ) (p ((nextFin hm).symm d.1).succ)
      rw [hp_symm d.1]; exact P.symm r _ _ (hp d.1)
    vMap_lbl := fun f hf d hd ↦ by
      have hb := hfalse f hf d hd
      have hφd : M.φ d = ((nextFin hm).symm d.1, false) := by
        rw [CombMap.polygon_φ_apply, hb]; rfl
      change P.lbl r (p d.1.succ) (p (M.φ d).1.succ) = _
      rw [hφd]
      change P.lbl r (p d.1.succ) (p ((nextFin hm).symm d.1).succ) = _
      rw [hp_symm d.1, P.lbl_symm r _ _ (hp d.1)]; simp [hb] }

/-- `singleFace` has boundary word equal to `walkWord (P.lbl r) p`. -/
theorem ThetaDiagram.singleFace_boundaryWord (r : P.Rel) (m : ℕ) (hm : 0 < m)
    (p : Fin (m + 1) → P.V r) (hp : IsGraphWalk (P.adj r) p)
    (hclosed : p 0 = p (Fin.last m)) :
    (ThetaDiagram.singleFace P r m hm p hp hclosed).boundaryWord = walkWord (P.lbl r) p := by
  let D := ThetaDiagram.singleFace P r m hm p hp hclosed
  have hlen : cycleLen D.M.φ D.dStart = m := (CombMap.polygon_invariants m hm).2.2
  apply List.ext_getElem
  · rw [D.boundaryWord_length, hlen, walkWord_length]
  · intro i h1 h2
    have hi : i < m := by rwa [walkWord_length] at h2
    rw [D.boundaryWord_getElem h1]
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hpow : (D.M.φ ^ i) D.dStart = (⟨i, hi⟩, true) := by
      change ((CombMap.polygon m hm).φ ^ i) (⟨0, hm⟩, true) = _
      rw [CombMap.polygon_φ_pow_true]
      congr 1; apply Fin.ext; rw [nextFin_pow]; simp [Nat.mod_eq_of_lt hi]
    rw [hpow]; rfl

/-- Single-edge disc diagram (with `0` interior faces) reading `[flipLetter a, a]`. -/
def ThetaDiagram.singleEdge (a : S × Bool) : ThetaDiagram P :=
  let M := CombMap.singleEdgeMap
  let inv := CombMap.singleEdgeMap_invariants
  have hallF : ∀ f : Quotient (orbitSetoid M.φ), f = faceOf M true := fun f ↦
    Quotient.inductionOn f fun b ↦ Quotient.sound (inv.2.2.2.2.1 b true)
  { M := M
    hiso := inv.1
    hconn := inv.2.1
    hpl := inv.2.2.1
    fExt := faceOf M true
    dStart := true
    dStart_mem := rfl
    lbl := fun b ↦ if b then flipLetter a else a
    lbl_α := fun b ↦ by
      cases b
      · have hα : M.α false = true := Equiv.swap_apply_left false true
        rw [hα]; simp
      · have hα : M.α true = false := Equiv.swap_apply_right false true
        rw [hα]; simp
    rel := fun f hf ↦ False.elim (hf (hallF f))
    vMap := fun f hf _ _ ↦ False.elim (hf (hallF f))
    vMap_adj := fun f hf _ _ ↦ False.elim (hf (hallF f))
    vMap_lbl := fun f hf _ _ ↦ False.elim (hf (hallF f)) }

/-- Boundary word of `ThetaDiagram.singleEdge P a` is `[flipLetter a, a]`. -/
theorem ThetaDiagram.singleEdge_boundaryWord (a : S × Bool) :
    (ThetaDiagram.singleEdge P a).boundaryWord = [flipLetter a, a] := by
  let D := ThetaDiagram.singleEdge P a
  have inv := CombMap.singleEdgeMap_invariants
  apply List.ext_getElem
  · rw [D.boundaryWord_length]; exact inv.2.2.2.2.2
  · intro i h1 h2
    have hi : i = 0 ∨ i = 1 := by simp at h2; omega
    rcases hi with rfl | rfl
    · rw [D.boundaryWord_getElem h1]; rfl
    · rw [D.boundaryWord_getElem h1]
      have h1' : (D.M.φ ^ 1) D.dStart = false := by
        rw [pow_one]; change CombMap.singleEdgeMap.φ true = false; rw [inv.2.2.2.1]; simp
      rw [h1']; rfl

/-- Wedge of two disc diagrams at their starting vertices, concatenating their boundary words. -/
noncomputable def ThetaDiagram.wedge {P : GraphicalPresentation S}
    (D₁ D₂ : ThetaDiagram P) : ThetaDiagram P := by
  classical
  let M := CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart
  have hinv := CombMap.wedgeMap_invariants D₁.M D₂.M D₁.dStart D₂.dStart
    D₁.hiso D₂.hiso D₁.hconn D₂.hconn D₁.hpl D₂.hpl
  have horb := CombMap.wedgeMap_φ_orbit D₁.M D₂.M D₁.dStart D₂.dStart
  have hφ0 := sameCycle_sumCongr_iff D₁.M.φ D₂.M.φ
  let fExt : Quotient (orbitSetoid M.φ) := faceOf M (Sum.inl D₁.dStart)
  let IntF := {f₁ : Quotient (orbitSetoid D₁.M.φ) // f₁ ≠ D₁.fExt} ⊕
    {f₂ : Quotient (orbitSetoid D₂.M.φ) // f₂ ≠ D₂.fExt}
  let clsDart : D₁.M.Dart ⊕ D₂.M.Dart → Option IntF := fun x ↦
    match x with
    | Sum.inl u => if hu : faceOf D₁.M u = D₁.fExt then none else some (Sum.inl ⟨faceOf D₁.M u, hu⟩)
    | Sum.inr v => if hv : faceOf D₂.M v = D₂.fExt then none else some (Sum.inr ⟨faceOf D₂.M v, hv⟩)
  have hcls_none : ∀ x : D₁.M.Dart ⊕ D₂.M.Dart, clsDart x = none ↔ faceOf M x = fExt := by
    intro x
    rw [faceOf_eq_iff, horb.1]
    cases x with
    | inl u =>
      simp only [clsDart, dite_eq_left_iff, reduceCtorEq, imp_false, not_not]
      constructor
      · intro hu
        left
        exact (hφ0.1 u D₁.dStart).mpr
          ((faceOf_eq_iff D₁.M u D₁.dStart).mp (hu.trans D₁.dStart_mem.symm))
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact (Quotient.sound ((hφ0.1 u D₁.dStart).mp h)).trans D₁.dStart_mem
        · exact False.elim (hφ0.2.2 D₁.dStart D₂.dStart h)
        · exact False.elim (hφ0.2.2 u D₂.dStart h)
    | inr v =>
      simp only [clsDart, dite_eq_left_iff, reduceCtorEq, imp_false, not_not]
      constructor
      · intro hv
        right; right
        exact ⟨(hφ0.2.1 v D₂.dStart).mpr ((faceOf_eq_iff D₂.M v D₂.dStart).mp
          (hv.trans D₂.dStart_mem.symm)), Equiv.Perm.SameCycle.refl _ _⟩
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact False.elim (hφ0.2.2 D₁.dStart v h.symm)
        · exact False.elim (hφ0.2.2 D₁.dStart v h.symm)
        · exact (Quotient.sound ((hφ0.2.1 v D₂.dStart).mp h)).trans D₂.dStart_mem
  have hcls_inv : ∀ x y : D₁.M.Dart ⊕ D₂.M.Dart, M.φ.SameCycle x y → clsDart x = clsDart y := by
    intro x y hxy
    by_cases hx : faceOf M x = fExt
    · have hy : faceOf M y = fExt := (Quotient.sound hxy).symm.trans hx
      rw [(hcls_none x).mpr hx, (hcls_none y).mpr hy]
    · have hy : faceOf M y ≠ fExt := fun h ↦ hx ((Quotient.sound hxy).trans h)
      rcases (horb.1 x y).mp hxy with h | ⟨hx1, _⟩ | ⟨hx2, _⟩
      · cases x with
        | inl u₁ =>
          cases y with
          | inl u₂ =>
            have heq : faceOf D₁.M u₁ = faceOf D₁.M u₂ := Quotient.sound ((hφ0.1 u₁ u₂).mp h)
            simp only [clsDart, heq]
          | inr v₂ => exact False.elim (hφ0.2.2 u₁ v₂ h)
        | inr v₁ =>
          cases y with
          | inl u₂ => exact False.elim (hφ0.2.2 u₂ v₁ h.symm)
          | inr v₂ =>
            have heq : faceOf D₂.M v₁ = faceOf D₂.M v₂ := Quotient.sound ((hφ0.2.1 v₁ v₂).mp h)
            simp only [clsDart, heq]
      · exact False.elim (hx (Quotient.sound ((horb.1 x _).mpr (Or.inl hx1))))
      · exact False.elim (hx (Quotient.sound ((horb.1 x _).mpr
          (Or.inr (Or.inr ⟨hx2, Equiv.Perm.SameCycle.refl _ _⟩)))))
  let clsFace : Quotient (orbitSetoid M.φ) → Option IntF := Quotient.lift clsDart hcls_inv
  let intFace : ∀ (f : Quotient (orbitSetoid M.φ)), f ≠ fExt → IntF := fun f hf ↦
    Option.get (clsFace f) (by
      refine Quotient.inductionOn f (fun x hx ↦ ?_) hf
      exact Option.isSome_iff_ne_none.mpr fun h ↦ hx ((hcls_none x).mp h))
  have hint_eq : ∀ (f : Quotient (orbitSetoid M.φ)) (hf : f ≠ fExt) (d : D₁.M.Dart ⊕ D₂.M.Dart)
      (hd : faceOf M d = f), some (intFace f hf) = clsDart d := fun f hf d hd ↦ by
    change some (Option.get (clsFace f) _) = clsDart d
    rw [Option.some_get, ← hd]; rfl
  let relOf : IntF → P.Rel := fun s ↦
    match s with | Sum.inl g₁ => D₁.rel g₁.1 g₁.2 | Sum.inr g₂ => D₂.rel g₂.1 g₂.2
  have hφ_inl : ∀ u : D₁.M.Dart, faceOf D₁.M u ≠ D₁.fExt →
      M.φ (Sum.inl u) = Sum.inl (D₁.M.φ u) := by
    intro u hu
    rw [CombMap.wedgeMap_φ, Equiv.Perm.mul_apply]
    change Equiv.swap (Sum.inl D₁.dStart) (Sum.inr D₂.dStart) (Sum.inl (D₁.M.φ u)) = _
    have hne : Sum.inl (D₁.M.φ u) ≠ (Sum.inl D₁.dStart : D₁.M.Dart ⊕ D₂.M.Dart) := fun h ↦ hu (by
      rw [← faceOf_φ D₁.M u, Sum.inl.inj h, D₁.dStart_mem])
    exact Equiv.swap_apply_of_ne_of_ne hne Sum.inl_ne_inr
  have hφ_inr : ∀ v : D₂.M.Dart, faceOf D₂.M v ≠ D₂.fExt →
      M.φ (Sum.inr v) = Sum.inr (D₂.M.φ v) := by
    intro v hv
    rw [CombMap.wedgeMap_φ, Equiv.Perm.mul_apply]
    change Equiv.swap (Sum.inl D₁.dStart) (Sum.inr D₂.dStart) (Sum.inr (D₂.M.φ v)) = _
    have hne : Sum.inr (D₂.M.φ v) ≠ (Sum.inr D₂.dStart : D₁.M.Dart ⊕ D₂.M.Dart) := fun h ↦ hv (by
      rw [← faceOf_φ D₂.M v, Sum.inr.inj h, D₂.dStart_mem])
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne
  let vOf : ∀ (s : IntF) (d : D₁.M.Dart ⊕ D₂.M.Dart), some s = clsDart d → P.V (relOf s) :=
    fun s d hs ↦
      match s, d with
      | Sum.inl g₁, Sum.inl u =>
        D₁.vMap g₁.1 g₁.2 u (by
          dsimp only [clsDart] at hs
          by_cases h' : faceOf D₁.M u = D₁.fExt
          · simp [h'] at hs
          · simp only [h', ↓reduceDIte] at hs
            exact congrArg Subtype.val (Sum.inl.inj (Option.some.inj hs)).symm)
      | Sum.inr g₂, Sum.inr v =>
        D₂.vMap g₂.1 g₂.2 v (by
          dsimp only [clsDart] at hs
          by_cases h' : faceOf D₂.M v = D₂.fExt
          · simp [h'] at hs
          · simp only [h', ↓reduceDIte] at hs
            exact congrArg Subtype.val (Sum.inr.inj (Option.some.inj hs)).symm)
      | Sum.inl g₁, Sum.inr v => False.elim (by
          dsimp only [clsDart] at hs; split_ifs at hs; cases hs)
      | Sum.inr g₂, Sum.inl u => False.elim (by
          dsimp only [clsDart] at hs; split_ifs at hs; cases hs)
  let lbl : D₁.M.Dart ⊕ D₂.M.Dart → S × Bool := fun d ↦
    match d with | Sum.inl u => D₁.lbl u | Sum.inr v => D₂.lbl v
  have hstep : ∀ (s : IntF) (d : D₁.M.Dart ⊕ D₂.M.Dart)
      (hs1 : some s = clsDart d) (hs2 : some s = clsDart (M.φ d)),
      P.adj (relOf s) (vOf s d hs1) (vOf s (M.φ d) hs2) ∧
      P.lbl (relOf s) (vOf s d hs1) (vOf s (M.φ d) hs2) = lbl d := by
    intro s d hs1 hs2
    cases s with
    | inl g₁ =>
      cases d with
      | inl u =>
        have hu0 : faceOf D₁.M u ≠ D₁.fExt := fun h' ↦ by simp [clsDart, h'] at hs1
        have hu : faceOf D₁.M u = g₁.1 := by
          dsimp only [clsDart] at hs1; simp only [hu0, ↓reduceDIte] at hs1
          exact congrArg Subtype.val (Sum.inl.inj (Option.some.inj hs1)).symm
        have hφu := hφ_inl u hu0
        have hs2' : some (Sum.inl g₁ : IntF) = clsDart (Sum.inl (D₁.M.φ u)) := hφu ▸ hs2
        have hv2 : vOf (Sum.inl g₁) (M.φ (Sum.inl u)) hs2 =
            vOf (Sum.inl g₁) (Sum.inl (D₁.M.φ u)) hs2' := by
          revert hs2; rw [hφu]; intro _; rfl
        rw [hv2]
        exact ⟨D₁.vMap_adj g₁.1 g₁.2 u hu, D₁.vMap_lbl g₁.1 g₁.2 u hu⟩
      | inr v => exfalso; dsimp only [clsDart] at hs1; split_ifs at hs1; cases hs1
    | inr g₂ =>
      cases d with
      | inl u => exfalso; dsimp only [clsDart] at hs1; split_ifs at hs1; cases hs1
      | inr v =>
        have hv0 : faceOf D₂.M v ≠ D₂.fExt := fun h' ↦ by simp [clsDart, h'] at hs1
        have hv : faceOf D₂.M v = g₂.1 := by
          dsimp only [clsDart] at hs1; simp only [hv0, ↓reduceDIte] at hs1
          exact congrArg Subtype.val (Sum.inr.inj (Option.some.inj hs1)).symm
        have hφv := hφ_inr v hv0
        have hs2' : some (Sum.inr g₂ : IntF) = clsDart (Sum.inr (D₂.M.φ v)) := hφv ▸ hs2
        have hv2 : vOf (Sum.inr g₂) (M.φ (Sum.inr v)) hs2 =
            vOf (Sum.inr g₂) (Sum.inr (D₂.M.φ v)) hs2' := by
          revert hs2; rw [hφv]; intro _; rfl
        rw [hv2]
        exact ⟨D₂.vMap_adj g₂.1 g₂.2 v hv, D₂.vMap_lbl g₂.1 g₂.2 v hv⟩
  exact
    { M := M
      hiso := CombMap.wedgeMap_isEmpty_iso D₁.M D₂.M D₁.dStart D₂.dStart
      hconn := hinv.1
      hpl := hinv.2
      fExt := fExt
      dStart := Sum.inl D₁.dStart
      dStart_mem := rfl
      lbl := lbl
      lbl_α := fun d ↦ by cases d with | inl u => exact D₁.lbl_α u | inr v => exact D₂.lbl_α v
      rel := fun f hf ↦ relOf (intFace f hf)
      vMap := fun f hf d hd ↦ vOf (intFace f hf) d (hint_eq f hf d hd)
      vMap_adj := fun f hf d hd ↦
        (hstep (intFace f hf) d (hint_eq f hf d hd)
          (hint_eq f hf (M.φ d) ((faceOf_φ M d).trans hd))).1
      vMap_lbl := fun f hf d hd ↦
        (hstep (intFace f hf) d (hint_eq f hf d hd)
          (hint_eq f hf (M.φ d) ((faceOf_φ M d).trans hd))).2 }

/-- Boundary word of `D₁.wedge D₂` is `D₁.boundaryWord ++ D₂.boundaryWord`. -/
theorem ThetaDiagram.wedge_boundaryWord {P : GraphicalPresentation S}
    (D₁ D₂ : ThetaDiagram P) :
    (D₁.wedge D₂).boundaryWord = D₁.boundaryWord ++ D₂.boundaryWord := by
  have hw := CombMap.wedgeMap_φ_orbit D₁.M D₂.M D₁.dStart D₂.dStart
  have hM : (D₁.wedge D₂).M = CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart := rfl
  apply List.ext_getElem
  · rw [(D₁.wedge D₂).boundaryWord_length, List.length_append, D₁.boundaryWord_length,
      D₂.boundaryWord_length]
    exact hw.2.2.2
  · intro i h1 h2
    rw [(D₁.wedge D₂).boundaryWord_getElem h1]
    by_cases hlt : i < D₁.boundaryWord.length
    · rw [List.getElem_append_left hlt, D₁.boundaryWord_getElem hlt]
      rw [D₁.boundaryWord_length] at hlt
      change (D₁.wedge D₂).lbl (((CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart).φ ^ i)
        (Sum.inl D₁.dStart)) = _
      rw [hw.2.1 i hlt]; rfl
    · rw [List.getElem_append_right (by omega), D₂.boundaryWord_getElem]
      have hi : i < cycleLen D₁.M.φ D₁.dStart + cycleLen D₂.M.φ D₂.dStart := by
        simpa [ThetaDiagram.boundaryWord_length] using h2
      rw [D₁.boundaryWord_length] at hlt ⊢
      have heq : i = cycleLen D₁.M.φ D₁.dStart + (i - cycleLen D₁.M.φ D₁.dStart) := by omega
      change (D₁.wedge D₂).lbl (((CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart).φ ^ i)
        (Sum.inl D₁.dStart)) = _
      conv_lhs => rw [heq]
      rw [hw.2.2.1 _ (by omega)]; rfl

/-- Attach a single conjugating stem edge labeled `a` at the basepoint of `D`. -/
noncomputable def ThetaDiagram.attachEdge {P : GraphicalPresentation S}
    (D : ThetaDiagram P) (a : S × Bool) : ThetaDiagram P :=
  let W := D.wedge (ThetaDiagram.singleEdge P a)
  let L := cycleLen D.M.φ D.dStart
  have hmem : faceOf W.M (Sum.inr false : D.M.Dart ⊕ Bool) = W.fExt := by
    have hw := CombMap.wedgeMap_φ_orbit D.M CombMap.singleEdgeMap D.dStart true
    have inv := CombMap.singleEdgeMap_invariants
    have hstep : (W.M.φ ^ (L + 1)) W.dStart = (Sum.inr false : D.M.Dart ⊕ Bool) := by
      have h1 : (CombMap.singleEdgeMap.φ ^ 1) true = false := by rw [inv.2.2.2.1]; simp
      have h2 := hw.2.2.1 1 (by rw [inv.2.2.2.2.2]; omega)
      rwa [h1] at h2
    rw [← hstep, faceOf_pow_φ]; exact W.dStart_mem
  W.rotateStart (Sum.inr false : D.M.Dart ⊕ Bool) hmem

/-- Boundary word of `D.attachEdge a` is `[a] ++ D.boundaryWord ++ [flipLetter a]`. -/
theorem ThetaDiagram.attachEdge_boundaryWord {P : GraphicalPresentation S}
    (D : ThetaDiagram P) (a : S × Bool) :
    (D.attachEdge a).boundaryWord = [a] ++ D.boundaryWord ++ [flipLetter a] := by
  let W := D.wedge (ThetaDiagram.singleEdge P a)
  let A := D.attachEdge a
  let L := cycleLen D.M.φ D.dStart
  have hw := CombMap.wedgeMap_φ_orbit D.M CombMap.singleEdgeMap D.dStart true
  have inv := CombMap.singleEdgeMap_invariants
  have hL2 : cycleLen CombMap.singleEdgeMap.φ true = 2 := inv.2.2.2.2.2
  have hφ1 : (CombMap.singleEdgeMap.φ ^ 1) true = false := by rw [inv.2.2.2.1]; simp
  have hlenW : cycleLen W.M.φ W.dStart = L + 2 := by
    change cycleLen (CombMap.wedgeMap D.M CombMap.singleEdgeMap D.dStart true).φ
      (Sum.inl D.dStart) = L + 2
    rw [hw.2.2.2, hL2]
  have hstart : (W.M.φ ^ (L + 1)) W.dStart = A.dStart := by
    have := hw.2.2.1 1 (by rw [hL2]; omega); rwa [hφ1] at this
  have hlenA : cycleLen A.M.φ A.dStart = L + 2 := by
    have hsc : W.M.φ.SameCycle W.dStart A.dStart :=
      (sameCycle_iff_exists_nat_pow W.M.φ W.dStart A.dStart).mpr ⟨L + 1, hstart⟩
    change cycleLen W.M.φ A.dStart = L + 2
    rw [← cycleLen_of_sameCycle W.M.φ hsc, hlenW]
  have hstep : ∀ k : ℕ, (A.M.φ ^ k) A.dStart = (W.M.φ ^ ((L + 1 + k) % (L + 2))) W.dStart := by
    intro k
    change (W.M.φ ^ k) A.dStart = _
    rw [← hstart, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm k (L + 1),
      ← hlenW, pow_mod_cycleLen]
  apply List.ext_getElem
  · change A.boundaryWord.length = _
    rw [A.boundaryWord_length, hlenA]; simp [L]
  · intro i h1 h2
    rw [A.boundaryWord_getElem h1, hstep i]
    have hi : i < L + 2 := by
      have : i < A.boundaryWord.length := h1
      rwa [A.boundaryWord_length, hlenA] at this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), hstart]; rfl
    · by_cases hmid : i ≤ L
      · have hmod : (L + 1 + i) % (L + 2) = i - 1 := by
          rw [show L + 1 + i = (i - 1) + (L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hstep1 : (W.M.φ ^ (i - 1)) W.dStart =
            (Sum.inl ((D.M.φ ^ (i - 1)) D.dStart) : D.M.Dart ⊕ Bool) := hw.2.1 (i - 1) (by omega)
        rw [hstep1]
        have hidx : ([a] ++ D.boundaryWord ++ [flipLetter a])[i]'h2 =
            D.boundaryWord[i - 1]'(by rw [D.boundaryWord_length]; omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]; simp
        rw [hidx, D.boundaryWord_getElem]; rfl
      · have hi_eq : i = L + 1 := by omega
        have hmod : (L + 1 + i) % (L + 2) = L := by
          rw [show L + 1 + i = L + (L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hL0 : (W.M.φ ^ L) W.dStart = (Sum.inr true : D.M.Dart ⊕ Bool) := by
          change ((CombMap.wedgeMap D.M CombMap.singleEdgeMap D.dStart true).φ ^ L)
            (Sum.inl D.dStart) = Sum.inr true
          simpa using hw.2.2.1 0 (by rw [hL2]; omega)
        rw [hL0]
        have hidx : ([a] ++ D.boundaryWord ++ [flipLetter a])[i]'h2 = flipLetter a := by
          rw [List.getElem_append_right (by simp; omega)]; simp [hi_eq, L]
        rw [hidx]; rfl

/-- Conjugate a disc diagram `D` by a word `t`, yielding boundary word
`t ++ D.boundaryWord ++ invWord t`. -/
noncomputable def ThetaDiagram.conjugate {P : GraphicalPresentation S}
    (D : ThetaDiagram P) : List (S × Bool) → ThetaDiagram P
  | [] => D
  | a :: t => (D.conjugate t).attachEdge a

/-- Boundary word of `D.conjugate t` is `t ++ D.boundaryWord ++ invWord t`. -/
theorem ThetaDiagram.conjugate_boundaryWord {P : GraphicalPresentation S}
    (D : ThetaDiagram P) (t : List (S × Bool)) :
    (D.conjugate t).boundaryWord = t ++ D.boundaryWord ++ invWord t := by
  induction t with
  | nil => simp [ThetaDiagram.conjugate, invWord_def]
  | cons a t ih =>
    simp only [ThetaDiagram.conjugate, ThetaDiagram.attachEdge_boundaryWord, ih, invWord_def,
      List.map_cons, List.reverse_cons, List.cons_append, List.nil_append, List.append_assoc]

/-- `evalWord` coincides with `FreeGroup.mk`. -/
theorem evalWord_eq_freeGroup_mk (w : List (S × Bool)) :
    evalWord w = FreeGroup.mk w := by
  induction w with
  | nil => rw [evalWord_nil, FreeGroup.one_eq_mk]
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, evalWord_append, evalWord_singleton, ih,
      ← FreeGroup.mul_mk]
    congr 1
    rcases a with ⟨s, b⟩
    cases b <;> simp [evalLetter_def, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

/-- `IsReducedWord w` implies Mathlib's `FreeGroup.IsReduced w`. -/
theorem freeGroup_isReduced_of_isReducedWord {w : List (S × Bool)} (h : IsReducedWord w) :
    FreeGroup.IsReduced w := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro L₂ hstep
  cases hstep with
  | @not L₁ L₃ x b =>
    have hne := h L₁.length (by simp)
    have h1 : (L₁ ++ (x, b) :: (x, !b) :: L₃)[L₁.length]'(by simp) = (x, b) := by simp
    have h2 : (L₁ ++ (x, b) :: (x, !b) :: L₃)[L₁.length + 1]'(by simp) = (x, !b) := by
      rw [List.getElem_append_right (by omega)]; simp
    rw [h1, h2, flipLetter_def] at hne
    exact hne rfl

/-- Every element of `Subgroup.normalClosure P.relatorWords` is either `1` or represented by the
boundary word of a `ThetaDiagram P`. -/
theorem exists_thetaDiagram_of_mem_normalClosure {x : FreeGroup S}
    (hx : x ∈ Subgroup.normalClosure P.relatorWords) :
    x = 1 ∨ ∃ D : ThetaDiagram P, evalWord D.boundaryWord = x := by
  have hboth : (x = 1 ∨ ∃ D : ThetaDiagram P, evalWord D.boundaryWord = x) ∧
      (x⁻¹ = 1 ∨ ∃ D : ThetaDiagram P, evalWord D.boundaryWord = x⁻¹) := by
    refine Subgroup.closure_induction
      (p := fun y _ ↦
        (y = 1 ∨ ∃ D : ThetaDiagram P, evalWord D.boundaryWord = y) ∧
        (y⁻¹ = 1 ∨ ∃ D : ThetaDiagram P, evalWord D.boundaryWord = y⁻¹))
      ?_ ⟨Or.inl rfl, Or.inl inv_one⟩ ?_ ?_ hx
    · rintro y hy
      rw [mem_conjugatesOfSet_iff] at hy
      rcases hy with ⟨r_w, hr_w, hconj⟩
      rcases isConj_iff.mp hconj with ⟨g, rfl⟩
      rw [P.relatorWords_def] at hr_w
      rcases hr_w with ⟨r, m, p, hp, hclosed, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t : List (S × Bool), evalWord t = g := by
        rcases g with ⟨L⟩; exact ⟨L, evalWord_eq_freeGroup_mk L⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hw0 : walkWord (P.lbl r) p = [] := List.eq_nil_of_length_eq_zero (walkWord_length _ _)
        rw [hw0, evalWord_nil, mul_one, mul_inv_cancel, inv_one]
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      · constructor
        · right
          refine ⟨(ThetaDiagram.singleFace P r m hm p hp hclosed).conjugate t, ?_⟩
          rw [ThetaDiagram.conjugate_boundaryWord, ThetaDiagram.singleFace_boundaryWord,
            evalWord_append, evalWord_append, evalWord_invWord, ht]
        · right
          have hp_rev := isGraphWalk_walkRev (P.symm r) hp
          have hcl_rev : walkRev p 0 = walkRev p (Fin.last m) := by
            simp only [walkRev_apply, Fin.val_zero, Nat.sub_zero, Fin.val_last, Nat.sub_self]
            exact hclosed.symm
          refine ⟨(ThetaDiagram.singleFace P r m hm (walkRev p) hp_rev hcl_rev).conjugate t, ?_⟩
          rw [ThetaDiagram.conjugate_boundaryWord, ThetaDiagram.singleFace_boundaryWord,
            walkWord_walkRev (P.lbl_symm r) hp, evalWord_append, evalWord_append,
            evalWord_invWord, evalWord_invWord, ht]
          simp [mul_assoc]
    · intro a b _ _ ha hb
      constructor
      · rcases ha.1 with rfl | ⟨D₁, hD₁⟩
        · simpa using hb.1
        · rcases hb.1 with rfl | ⟨D₂, hD₂⟩
          · simpa using Or.inr ⟨D₁, hD₁⟩
          · exact Or.inr ⟨D₁.wedge D₂, by
              rw [ThetaDiagram.wedge_boundaryWord, evalWord_append, hD₁, hD₂]⟩
      · rw [mul_inv_rev]
        rcases hb.2 with h1 | ⟨D₂, hD₂⟩
        · rw [h1, one_mul]; exact ha.2
        · rcases ha.2 with h1 | ⟨D₁, hD₁⟩
          · rw [h1, mul_one]; exact Or.inr ⟨D₂, hD₂⟩
          · exact Or.inr ⟨D₂.wedge D₁, by
              rw [ThetaDiagram.wedge_boundaryWord, evalWord_append, hD₂, hD₁]⟩
    · intro a _ ha
      exact ⟨ha.2, by simpa using ha.1⟩
  exact hboth.1

end DiagramConstructions

/-- Two freely reduced words evaluating to the same element of `FreeGroup S` are equal. -/
theorem eq_of_isReducedWord_evalWord_eq {S : Type} {u v : List (S × Bool)}
    (hu : IsReducedWord u) (hv : IsReducedWord v) (heq : evalWord u = evalWord v) : u = v := by
  classical
  have h1 : (FreeGroup.mk u).toWord = u := by
    rw [FreeGroup.toWord_mk]; exact (freeGroup_isReduced_of_isReducedWord hu).reduce_eq
  have h2 : (FreeGroup.mk v).toWord = v := by
    rw [FreeGroup.toWord_mk]; exact (freeGroup_isReduced_of_isReducedWord hv).reduce_eq
  rw [evalWord_eq_freeGroup_mk, evalWord_eq_freeGroup_mk] at heq
  rw [← h1, ← h2, heq]

/-- A nonempty freely reduced word evaluates to a non-identity element of `FreeGroup S`. -/
theorem evalWord_ne_one_of_isReducedWord {S : Type} {w : List (S × Bool)}
    (hne : w ≠ []) (hr : IsReducedWord w) : evalWord w ≠ 1 := by
  classical
  intro h1; apply hne
  have hred : (FreeGroup.mk w).toWord = w := by
    rw [FreeGroup.toWord_mk]; exact (freeGroup_isReduced_of_isReducedWord hr).reduce_eq
  rw [evalWord_eq_freeGroup_mk] at h1
  rw [← hred, h1, FreeGroup.toWord_one]

end Group
