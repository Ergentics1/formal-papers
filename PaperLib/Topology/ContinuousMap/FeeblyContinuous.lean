/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Feebly Continuous Maps

This module defines *feebly continuous* maps between topological spaces and establishes their
fundamental characterizations and invariance properties under standard Lean axioms:

1. **Definition (`Topology.FeeblyContinuous`)**: A function `f : X → Y` between topological spaces
   is feebly continuous if `interior (f ⁻¹' U)` is nonempty for every nonempty open subset `U ⊆ Y`.
   Note that this condition implies `DenseRange f`; it coincides with Gentry and Hoyle's
   *somewhat continuous* maps (which only require `(interior (f ⁻¹' U)).Nonempty` whenever
   `(f ⁻¹' U).Nonempty`) on surjective maps, whereas for general maps a constant map into a
   nontrivial `T₁` space is somewhat continuous without being feebly continuous.
2. **Dense-image characterization and Gentry–Hoyle theorem**:
   - Every feebly continuous map has dense range (`Topology.FeeblyContinuous.denseRange`).
   - A map is feebly continuous if and only if it maps every dense subset of the domain to a dense
     subset of the codomain (`Topology.feeblyContinuous_iff_dense_image`), extending Gentry and
     Hoyle's dense-image characterization from surjections to arbitrary maps.
   - Feeble continuity is closed under composition (`Topology.FeeblyContinuous.comp`).
   - Every continuous map with dense range—and in particular every continuous surjection—is feebly
     continuous (`Topology.feeblyContinuous_of_continuous_denseRange`,
     `Function.Surjective.feeblyContinuous_of_continuous`).
   - Witnessing non-feeble continuity via a dense subset whose image fails to be dense
     (`Topology.not_feeblyContinuous_of_dense_not_dense_image`).
3. **Homeomorphism invariance and witnesses**: pre- and post-composition with homeomorphisms
   preserve feeble continuity (`Homeomorph.feeblyContinuous_comp_iff`,
   `Homeomorph.comp_feeblyContinuous_iff`), illustrated by general identity and constant-map
   results (`Topology.feeblyContinuous_id`, `Topology.not_feeblyContinuous_const`,
   `Topology.not_feeblyContinuous_const_of_t1`) and their specializations to `ℝ`
   (`Topology.feeblyContinuous_id_real`, `Topology.not_feeblyContinuous_const_real`).

## Main definitions

- `Topology.FeeblyContinuous`: feeble continuity of a map between topological spaces.

## Main results

- `Topology.feeblyContinuous_def`, `Topology.feeblyContinuous_iff`: definitional characterizations.
- `Topology.FeeblyContinuous.denseRange`, `Topology.FeeblyContinuous.dense_image`,
  `Topology.FeeblyContinuous.of_dense_image`, `Topology.feeblyContinuous_iff_dense_image`,
  `Topology.not_feeblyContinuous_of_dense_not_dense_image`: dense-image characterization and
  dense-range consequences.
- `Topology.FeeblyContinuous.comp`: closure of feeble continuity under composition.
- `Topology.feeblyContinuous_of_continuous_denseRange`,
  `Function.Surjective.feeblyContinuous_of_continuous`: every continuous map with dense range (in
  particular every continuous surjection) is feebly continuous.
- `Homeomorph.feeblyContinuous_comp_iff`, `Homeomorph.comp_feeblyContinuous_iff`: invariance under
  pre- and post-composition with homeomorphisms.
- `Topology.feeblyContinuous_id`, `Topology.not_feeblyContinuous_const`,
  `Topology.not_feeblyContinuous_const_of_t1`, `Topology.feeblyContinuous_id_real`,
  `Topology.not_feeblyContinuous_const_real`: identity and constant-map witnesses.

## References

- K. R. Gentry and H. B. Hoyle, III, *Somewhat continuous functions*, Czechoslovak Math. J. 21
  (1971), 5–12. `doi:10.21136/cmj.1971.100999`
- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989. `ISBN 3-88538-006-4`
- S. Willard, *General Topology*, Dover Publications, 2004 (orig. 1970). `ISBN 0-486-43479-6`
-/

public section

open Function Set Topology

namespace Topology

section FeeblyContinuous

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is *feebly continuous* if the preimage `f ⁻¹' U`
of every nonempty open subset `U ⊆ Y` has nonempty interior.

This condition implies `DenseRange f`; it coincides with Gentry and Hoyle's *somewhat continuous*
maps (which only require `(interior (f ⁻¹' U)).Nonempty` whenever `(f ⁻¹' U).Nonempty`) on
surjective maps. -/
@[expose]
def FeeblyContinuous (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f ⁻¹' U)).Nonempty

/-- Definitional unfolding of `Topology.FeeblyContinuous`. -/
lemma feeblyContinuous_def (f : X → Y) :
    FeeblyContinuous f = ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f ⁻¹' U)).Nonempty :=
  rfl

/-- Characterization of `Topology.FeeblyContinuous`. -/
lemma feeblyContinuous_iff (f : X → Y) :
    FeeblyContinuous f ↔ ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f ⁻¹' U)).Nonempty :=
  Iff.rfl

/-- Every feebly continuous map has dense range. -/
theorem FeeblyContinuous.denseRange {f : X → Y} (hf : FeeblyContinuous f) : DenseRange f := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hf U hU hUne
  exact ⟨f x, interior_subset (s := f ⁻¹' U) hx, mem_range_self x⟩

/-- A feebly continuous map sends every dense subset of the domain to a dense subset of the
codomain. -/
theorem FeeblyContinuous.dense_image {f : X → Y} (hf : FeeblyContinuous f) {M : Set X}
    (hM : Dense M) : Dense (f '' M) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hM.inter_open_nonempty (interior (f ⁻¹' U)) isOpen_interior (hf U hU hUne)
  exact ⟨f x, interior_subset (s := f ⁻¹' U) hx.1, mem_image_of_mem f hx.2⟩

/-- Converse criterion: if `f` maps every dense subset of `X` to a dense subset of `Y`, then `f`
is feebly continuous. -/
theorem FeeblyContinuous.of_dense_image {f : X → Y}
    (himg : ∀ M : Set X, Dense M → Dense (f '' M)) : FeeblyContinuous f := by
  intro U hU hUne
  by_contra hint
  rw [not_nonempty_iff_eq_empty] at hint
  have hdense : Dense ((f ⁻¹' U)ᶜ) := by
    rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]
  obtain ⟨y, hyU, x, hxM, rfl⟩ := (himg _ hdense).inter_open_nonempty U hU hUne
  exact hxM hyU

/-- A map between topological spaces is feebly continuous if and only if it maps every dense
subset of the domain to a dense subset of the codomain (generalizing Gentry and Hoyle's theorem
from surjections to arbitrary maps). -/
theorem feeblyContinuous_iff_dense_image (f : X → Y) :
    FeeblyContinuous f ↔ ∀ M : Set X, Dense M → Dense (f '' M) :=
  ⟨fun hf _ hM ↦ hf.dense_image hM, FeeblyContinuous.of_dense_image⟩

/-- If `D ⊆ X` is dense in `X` while `f '' D` is not dense in `Y`, then `f` is not feebly
continuous. -/
theorem not_feeblyContinuous_of_dense_not_dense_image {f : X → Y} {D : Set X}
    (hD : Dense D) (hnot : ¬ Dense (f '' D)) : ¬ FeeblyContinuous f :=
  fun hf ↦ hnot (hf.dense_image hD)

/-- Feeble continuity is closed under composition. -/
theorem FeeblyContinuous.comp {g : Y → Z} {f : X → Y}
    (hg : FeeblyContinuous g) (hf : FeeblyContinuous f) : FeeblyContinuous (g ∘ f) := by
  rw [feeblyContinuous_iff_dense_image]
  intro M hM
  rw [image_comp]
  exact hg.dense_image (hf.dense_image hM)

/-- Every continuous map with dense range is feebly continuous. -/
theorem feeblyContinuous_of_continuous_denseRange {f : X → Y}
    (hcont : Continuous f) (hdense : DenseRange f) : FeeblyContinuous f := by
  intro U hU hUne
  obtain ⟨_, hyU, x, rfl⟩ := hdense.inter_open_nonempty U hU hUne
  rw [(hU.preimage hcont).interior_eq]
  exact ⟨x, hyU⟩

end FeeblyContinuous

section Witnesses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The identity map on any topological space is feebly continuous. -/
theorem feeblyContinuous_id : FeeblyContinuous (id : X → X) := by
  intro U hU hUne
  simpa [hU.interior_eq] using hUne

/-- A constant map whose value does not form a dense singleton is not feebly continuous. -/
theorem not_feeblyContinuous_const (c : Y) (hc : ¬ Dense ({c} : Set Y)) :
    ¬ FeeblyContinuous (fun _ : X ↦ c) :=
  fun hf ↦ hc (hf.denseRange.mono range_const_subset)

/-- No constant map into a nontrivial `T₁` topological space is feebly continuous. -/
theorem not_feeblyContinuous_const_of_t1 [T1Space Y] [Nontrivial Y] (c : Y) :
    ¬ FeeblyContinuous (fun _ : X ↦ c) := by
  refine not_feeblyContinuous_const c fun h ↦ ?_
  obtain ⟨y, hy⟩ := exists_ne c
  exact hy (by simpa [isClosed_singleton.closure_eq] using h y)

/-- The identity map on `ℝ` is feebly continuous. -/
theorem feeblyContinuous_id_real : FeeblyContinuous (id : ℝ → ℝ) :=
  feeblyContinuous_id

/-- No constant map `ℝ → ℝ` is feebly continuous. -/
theorem not_feeblyContinuous_const_real (c : ℝ) : ¬ FeeblyContinuous (fun _ : ℝ ↦ c) :=
  not_feeblyContinuous_const_of_t1 c

end Witnesses

end Topology

namespace Function.Surjective

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous surjection is feebly continuous. -/
theorem feeblyContinuous_of_continuous {f : X → Y}
    (hsurj : Surjective f) (hcont : Continuous f) : Topology.FeeblyContinuous f :=
  Topology.feeblyContinuous_of_continuous_denseRange hcont hsurj.denseRange

end Function.Surjective

namespace Homeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pre-composing with a homeomorphism preserves feeble continuity. -/
@[simp]
theorem feeblyContinuous_comp_iff (e : X ≃ₜ Y) (f : Y → Z) :
    Topology.FeeblyContinuous (f ∘ e) ↔ Topology.FeeblyContinuous f := by
  refine ⟨fun hf U hU hUne ↦ ?_, fun hf U hU hUne ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hf U hU hUne
    refine ⟨e x, ?_⟩
    have hmap : interior (f ⁻¹' U) = e '' interior (e ⁻¹' (f ⁻¹' U)) := by
      simpa [e.preimage_interior] using (e.image_preimage (interior (f ⁻¹' U))).symm
    rw [hmap]
    exact ⟨x, hx, rfl⟩
  · obtain ⟨y, hy⟩ := hf U hU hUne
    refine ⟨e.symm y, ?_⟩
    rw [preimage_comp, ← e.preimage_interior]
    simpa using hy

/-- Post-composing with a homeomorphism preserves feeble continuity. -/
@[simp]
theorem comp_feeblyContinuous_iff (e : Y ≃ₜ Z) (f : X → Y) :
    Topology.FeeblyContinuous (e ∘ f) ↔ Topology.FeeblyContinuous f := by
  refine ⟨fun hf U hU ⟨y, hy⟩ ↦ ?_, fun hf V hV ⟨z, hz⟩ ↦ ?_⟩
  · have hopen : IsOpen (e.symm ⁻¹' U) := e.symm.isOpen_preimage.mpr hU
    have hne : (e.symm ⁻¹' U).Nonempty := ⟨e y, by simpa using hy⟩
    have hpre : (e ∘ f) ⁻¹' (e.symm ⁻¹' U) = f ⁻¹' U := by
      ext x
      simp
    simpa [hpre] using hf (e.symm ⁻¹' U) hopen hne
  · rw [preimage_comp]
    exact hf (e ⁻¹' V) (e.isOpen_preimage.mpr hV) ⟨e.symm z, by simpa using hz⟩

end Homeomorph
