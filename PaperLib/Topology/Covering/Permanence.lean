module

public import PaperLib.Topology.Covering.DoubleCover
public import PaperLib.Topology.Covering.Section
public import PaperLib.Topology.Separation.LocallyHausdorff
public import TauCeti.Topology.Covering.Prod
public import TauCeti.Topology.Covering.Sigma

import PaperLib.Topology.Maps.Proper
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Covering.Pullback
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.IsLocalHomeomorph
import TauCeti.Topology.Separation.OpenEmbedding

/-!
# Topological Permanence, Products, Coproducts, and Non-Hausdorff Covering Quotients

Upward and downward permanence of separation, compactness, local connectedness, local
path-connectedness, local compactness, countability, separability, and Urysohn metrizability along
covering maps and finite covers; categorical permanence under Cartesian products and binary/indexed
coproducts; and the hyperbolic $\mathbb{Z}$-quotient of $\mathbb{R}^2 \setminus \{(0, 0)\}$ with
non-Hausdorff base.

## Main declarations

* Separation, compactness, local properties, countability, and metrizability:
  `IsCoveringMap.t0Space`, `IsCoveringMap.t0Space_of_surjective`,
  `IsCoveringMap.t0Space_iff_of_surjective`, `IsCoveringMap.t1Space`,
  `IsCoveringMap.t1Space_of_surjective`, `IsCoveringMap.t1Space_iff_of_surjective`,
  `IsCoveringMap.isLocallyHausdorff`, `IsCoveringMap.isLocallyHausdorff_of_surjective`,
  `IsCoveringMap.isLocallyHausdorff_iff_of_surjective`, `IsCoveringMap.regularSpace`,
  `IsCoveringMap.t3Space`, `TauCeti.IsFiniteCover.t2Space_of_domain`,
  `TauCeti.IsFiniteCover.t2Space_iff`, `TauCeti.IsFiniteCover.regularSpace_of_domain`,
  `TauCeti.IsFiniteCover.regularSpace_iff`, `TauCeti.IsFiniteCover.t3Space_of_domain`,
  `TauCeti.IsFiniteCover.t3Space_iff`, `TauCeti.IsFiniteCover.normalSpace_of_domain`,
  `TauCeti.IsFiniteCover.t4Space_of_domain`, `TauCeti.IsFiniteCover.compactSpace_of_base`,
  `TauCeti.IsFiniteCover.compactSpace_of_domain`, `TauCeti.IsFiniteCover.compactSpace_iff`,
  `IsCoveringMap.locallyConnectedSpace`, `IsCoveringMap.locallyConnectedSpace_of_surjective`,
  `IsCoveringMap.locallyConnectedSpace_iff_of_surjective`,
  `IsCoveringMap.locallyPathConnectedSpace_of_surjective`,
  `IsCoveringMap.locallyPathConnectedSpace_iff_of_surjective`, `IsCoveringMap.locallyCompactSpace`,
  `IsCoveringMap.locallyCompactSpace_of_surjective`,
  `IsCoveringMap.locallyCompactSpace_iff_of_surjective`,
  `IsCoveringMap.weaklyLocallyCompactSpace_of_surjective`, `IsCoveringMap.firstCountableTopology`,
  `IsCoveringMap.firstCountableTopology_of_surjective`,
  `IsCoveringMap.firstCountableTopology_iff_of_surjective`,
  `IsCoveringMap.secondCountableTopology_of_countable_fiber`,
  `IsCoveringMap.secondCountableTopology_of_surjective`,
  `IsCoveringMap.countable_fiber_of_secondCountableTopology`,
  `IsCoveringMap.secondCountableTopology_iff_of_surjective`,
  `TauCeti.IsFiniteCover.secondCountableTopology_iff`,
  `IsCoveringMap.metrizableSpace_of_secondCountable`,
  `IsCoveringMap.metrizableSpace_of_separableSpace`,
  `TauCeti.IsFiniteCover.secondCountable_and_metrizableSpace_iff`,
  `TauCeti.IsFiniteCover.separable_and_metrizableSpace_iff`.
* Products, coproducts, and the hyperbolic punctured-plane quotient: `prodMapFiberEquiv`,
  `IsCoveringMap.degree_prodMap`, `TauCeti.IsFiniteCover.prodMap`,
  `TauCeti.IsFiniteCover.of_prodMap_left`, `TauCeti.IsFiniteCover.of_prodMap_right`,
  `TauCeti.IsFiniteCover.prodMap_iff`, `IsGloballyTrivial.prodMap`, `deckProdMapHom`,
  `deckProdMapHom_injective`, `IsCoveringMap.sumMap`, `IsCoveringMap.sumMap_iff`,
  `sumMapInlFiberEquiv`, `sumMapInrFiberEquiv`, `IsCoveringMap.degree_sumMap_inl`,
  `IsCoveringMap.degree_sumMap_inr`, `TauCeti.IsFiniteCover.sumMap_iff`,
  `IsDoubleCover.sumMap_iff`, `TauCeti.isCoveringMap_sigmaMap_iff`,
  `IsCoveringMap.degree_sigmaMap`, `TauCeti.isFiniteCover_sigmaMap_iff`,
  `IsDoubleCover.sigmaMap_iff`, `PuncturedPlane`, `PuncturedPlaneQuotient`,
  `puncturedPlaneQuotientMk`, `puncturedPlaneQuotientMk_smul`,
  `isQuotientCoveringMap_puncturedPlaneQuotient`, `puncturedPlaneQuotientFiberEquivInt`,
  `nonempty_puncturedPlaneQuotientFiberEquivInt`, `isCoveringMap_puncturedPlaneQuotient`,
  `surjective_puncturedPlaneQuotientMk`, `t1Space_puncturedPlaneQuotient`,
  `isLocallyHausdorff_puncturedPlaneQuotient`, `locallyCompactSpace_puncturedPlaneQuotient`,
  `secondCountableTopology_puncturedPlaneQuotient`, `puncturedPlaneQuotientMk_one_zero_ne_zero_one`,
  `not_exists_isOpen_disjoint_puncturedPlaneQuotientMk`, `not_t2Space_puncturedPlaneQuotient`,
  `exists_surjective_isCoveringMap_t2Space_not_t2Space`.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace

section SeparationPermanence

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

private lemma exists_localChart (hp : IsCoveringMap p) (e : E) :
    ∃ (U : Set E) (V : Set X) (h : U ≃ₜ V), IsOpen U ∧ IsOpen V ∧ e ∈ U ∧
      ∀ u : U, (h u : X) = p u := by
  obtain ⟨φ, he, rfl⟩ := hp.isLocalHomeomorph e
  exact ⟨φ.source, φ.target, φ.toHomeomorphSourceTarget, φ.open_source, φ.open_target, he,
    fun _ ↦ rfl⟩

/-- Every covering map `p : E → X` into a $T_0$-space has a $T_0$ total space. -/
theorem IsCoveringMap.t0Space [T0Space X] (hp : IsCoveringMap p) : T0Space E :=
  (t0Space_iff_inseparable E).mpr fun e₁ _ hins ↦
    let ⟨φ, he₁, hφ⟩ := hp.isLocalHomeomorph e₁
    φ.injOn he₁ ((hins.mem_open_iff φ.open_source).mp he₁) (hφ ▸ (hins.map hp.continuous).eq)

/-- Any surjective covering map `p : E → X` out of a $T_0$-space has a $T_0$ base space. -/
theorem IsCoveringMap.t0Space_of_surjective [T0Space E] (hp : IsCoveringMap p)
    (hsurj : Surjective p) : T0Space X := by
  refine (t0Space_iff_inseparable X).mpr fun x₁ x₂ hins ↦ ?_
  obtain ⟨e₁, rfl⟩ := hsurj x₁
  obtain ⟨U, V, h, _, hVo, he₁, hcomm⟩ := exists_localChart hp e₁
  have hx₁ : p e₁ ∈ V := hcomm ⟨e₁, he₁⟩ ▸ (h ⟨e₁, he₁⟩).2
  have hins_sub : Inseparable (⟨p e₁, hx₁⟩ : V) ⟨x₂, (hins.mem_open_iff hVo).mp hx₁⟩ :=
    IsInducing.subtypeVal.inseparable_iff.mp hins
  exact congrArg Subtype.val (h.symm.injective (hins_sub.map h.symm.continuous).eq)

/-- For a surjective covering map `p : E → X`, `E` is $T_0$ iff `X` is $T_0$. -/
theorem IsCoveringMap.t0Space_iff_of_surjective (hp : IsCoveringMap p) (hsurj : Surjective p) :
    T0Space E ↔ T0Space X := ⟨fun _ ↦ hp.t0Space_of_surjective hsurj, fun _ ↦ hp.t0Space⟩

/-- Every covering map `p : E → X` into a $T_1$-space has a $T_1$ total space. -/
theorem IsCoveringMap.t1Space [T1Space X] (hp : IsCoveringMap p) : T1Space E where
  t1 e := by
    have _ := (hp (p e)).discreteTopology_fiber
    simpa using (isClosed_singleton.preimage hp.continuous).isClosedEmbedding_subtypeVal.isClosedMap
      _ (isClosed_discrete ({⟨e, rfl⟩} : Set (p ⁻¹' {p e})))

/-- Any surjective covering map `p : E → X` out of a $T_1$-space has a $T_1$ base space. -/
theorem IsCoveringMap.t1Space_of_surjective [T1Space E] (hp : IsCoveringMap p)
    (hsurj : Surjective p) : T1Space X := by
  refine t1Space_iff_exists_open.mpr fun x₁ x₂ hne ↦ ?_
  obtain ⟨e₁, rfl⟩ := hsurj x₁
  obtain ⟨U, V, h, _, hVo, he₁, hcomm⟩ := exists_localChart hp e₁
  have hx₂ : x₂ ≠ ((Subtype.val : V → X) ∘ h) ⟨e₁, he₁⟩ := by
    rw [Function.comp_apply, hcomm ⟨e₁, he₁⟩]; exact hne.symm
  obtain ⟨W, hWo, hx₁W, hx₂W⟩ :=
    (hVo.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding).exists_isOpen_mem_notMem hx₂
  exact ⟨W, hWo, by simpa only [Function.comp_apply, hcomm ⟨e₁, he₁⟩] using hx₁W, hx₂W⟩

/-- For a surjective covering map `p : E → X`, `E` is $T_1$ iff `X` is $T_1$. -/
theorem IsCoveringMap.t1Space_iff_of_surjective (hp : IsCoveringMap p) (hsurj : Surjective p) :
    T1Space E ↔ T1Space X := ⟨fun _ ↦ hp.t1Space_of_surjective hsurj, fun _ ↦ hp.t1Space⟩

/-- Every covering map into a locally Hausdorff space has a locally Hausdorff total space. -/
theorem IsCoveringMap.isLocallyHausdorff [IsLocallyHausdorff X] (hp : IsCoveringMap p) :
    IsLocallyHausdorff E := by
  rw [isLocallyHausdorff_iff]; intro e
  obtain ⟨U, _, h, hUo, _, he, _⟩ := exists_localChart hp e
  obtain ⟨W, hWo, heW, _⟩ := (isLocallyHausdorff_iff U).mp
    (IsLocallyHausdorff.of_isEmbedding h.isEmbedding) ⟨e, he⟩
  exact ⟨Subtype.val '' W, hUo.isOpenMap_subtype_val W hWo, ⟨⟨e, he⟩, heW, rfl⟩,
    (IsEmbedding.subtypeVal.homeomorphImage W).symm.isEmbedding.t2Space⟩

/-- Any surjective covering map from a locally Hausdorff space has a locally Hausdorff base. -/
theorem IsCoveringMap.isLocallyHausdorff_of_surjective [IsLocallyHausdorff E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : IsLocallyHausdorff X := by
  rw [isLocallyHausdorff_iff]; intro x; obtain ⟨e, rfl⟩ := hsurj x
  obtain ⟨_, V, h, _, hVo, he, hcomm⟩ := exists_localChart hp e
  obtain ⟨W, hWo, hxW, _⟩ := (isLocallyHausdorff_iff V).mp
    (IsLocallyHausdorff.of_isEmbedding h.symm.isEmbedding) (h ⟨e, he⟩)
  exact ⟨Subtype.val '' W, hVo.isOpenMap_subtype_val W hWo, ⟨h ⟨e, he⟩, hxW, hcomm ⟨e, he⟩⟩,
    (IsEmbedding.subtypeVal.homeomorphImage W).symm.isEmbedding.t2Space⟩

/-- For a surjective covering map `p : E → X`, `E` is locally Hausdorff iff `X` is. -/
theorem IsCoveringMap.isLocallyHausdorff_iff_of_surjective (hp : IsCoveringMap p)
    (hsurj : Surjective p) : IsLocallyHausdorff E ↔ IsLocallyHausdorff X :=
  ⟨fun _ ↦ hp.isLocallyHausdorff_of_surjective hsurj, fun _ ↦ hp.isLocallyHausdorff⟩

/-- Every covering map `p : E → X` into a regular space has a regular total space, with zero $T_1$,
surjectivity, or finiteness hypotheses: over an evenly covered open `U`, `p ⁻¹' C` intersected with
the closed complement `Oᶜ` of the union of all other sheets is closed in `E` and lies in `W`. -/
theorem IsCoveringMap.regularSpace [RegularSpace X] (hp : IsCoveringMap p) : RegularSpace E := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun e W hW ↦ ?_
  obtain ⟨hd, U, hxU, hUo, hpUo, H, hH⟩ := hp (p e); let _ := hd
  let i₀ : p ⁻¹' {p e} := (H ⟨e, hxU⟩).2
  let S : Set E := Subtype.val '' (Prod.snd ∘ H ⁻¹' {i₀})
  let O : Set E := Subtype.val '' (Prod.snd ∘ H ⁻¹' ({i₀}ᶜ))
  have hSo : IsOpen S := hpUo.isOpenMap_subtype_val _
    ((isOpen_discrete {i₀}).preimage (continuous_snd.comp H.continuous))
  have hOo : IsOpen O := hpUo.isOpenMap_subtype_val _
    ((isOpen_discrete ({i₀}ᶜ)).preimage (continuous_snd.comp H.continuous))
  obtain ⟨W₀, hW₀sub, hW₀o, heW₀⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hW (hSo.mem_nhds ⟨⟨e, hxU⟩, rfl, rfl⟩))
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ :=
    (closed_nhds_basis (p e)).mem_iff.mp
      (Filter.inter_mem ((hp.isOpenMap W₀ hW₀o).mem_nhds ⟨e, heW₀, rfl⟩) (hUo.mem_nhds hxU))
  refine ⟨p ⁻¹' C ∩ Oᶜ, ?_, (hC_closed.preimage hp.continuous).inter hOo.isClosed_compl, ?_⟩
  · refine Filter.inter_mem (hp.continuous.continuousAt.preimage_mem_nhds hC_nhds) ?_
    refine Filter.mem_of_superset (hSo.mem_nhds ⟨⟨e, hxU⟩, rfl, rfl⟩) ?_
    rintro z ⟨⟨z', hz'U⟩, hz'_eq, rfl⟩ ⟨⟨z'', hz''U⟩, hz''_ne, hz_eq⟩
    cases Subtype.ext hz_eq; exact hz''_ne hz'_eq
  · rintro z ⟨hzC, hzO⟩
    have hzU : p z ∈ U := (hC_sub hzC).2
    have hzi₀ : (H ⟨z, hzU⟩).2 = i₀ := by by_contra hne; exact hzO ⟨⟨z, hzU⟩, hne, rfl⟩
    obtain ⟨w, hwW₀, hpw⟩ := (hC_sub hzC).1
    obtain ⟨⟨w', hw'U⟩, hw'_i₀, rfl⟩ := (hW₀sub hwW₀).2
    have hH_eq : H ⟨z, hzU⟩ = H ⟨w', hw'U⟩ :=
      Prod.ext (Subtype.ext (by rw [hH, hH, hpw])) (hzi₀.trans hw'_i₀.symm)
    have hzw : z = w' := congrArg Subtype.val (H.injective hH_eq)
    rw [hzw]; exact (hW₀sub hwW₀).1

/-- Every covering map `p : E → X` into a $T_3$-space has a $T_3$ total space. -/
theorem IsCoveringMap.t3Space [T3Space X] (hp : IsCoveringMap p) : T3Space E :=
  have := hp.t0Space; have := hp.regularSpace; inferInstance

/-- Every finite cover `p : E → X` out of a Hausdorff space has a Hausdorff base space. -/
theorem TauCeti.IsFiniteCover.t2Space_of_domain [T2Space E] (hp : TauCeti.IsFiniteCover p) :
    T2Space X := (hp.isCoveringMap.isProperMap hp.finite_fiber).t2Space hp.surjective

/-- For a finite cover `p : E → X`, `E` is Hausdorff iff `X` is Hausdorff. -/
theorem TauCeti.IsFiniteCover.t2Space_iff (hp : TauCeti.IsFiniteCover p) :
    T2Space E ↔ T2Space X := ⟨fun _ ↦ hp.t2Space_of_domain, fun _ ↦ hp.isCoveringMap.t2Space⟩

/-- Every finite cover `p : E → X` out of a regular space has a regular base space. -/
theorem TauCeti.IsFiniteCover.regularSpace_of_domain [RegularSpace E]
    (hp : TauCeti.IsFiniteCover p) : RegularSpace X := (hp.1.isProperMap hp.3).regularSpace hp.2

/-- For a finite cover `p : E → X`, `E` is regular iff `X` is regular. -/
theorem TauCeti.IsFiniteCover.regularSpace_iff (hp : TauCeti.IsFiniteCover p) :
    RegularSpace E ↔ RegularSpace X :=
  ⟨fun _ ↦ hp.regularSpace_of_domain, fun _ ↦ hp.1.regularSpace⟩

/-- Every finite cover `p : E → X` out of a $T_3$-space has a $T_3$ base space. -/
theorem TauCeti.IsFiniteCover.t3Space_of_domain [T3Space E] (hp : TauCeti.IsFiniteCover p) :
    T3Space X := (hp.isCoveringMap.isProperMap hp.finite_fiber).t3Space hp.surjective

/-- For a finite cover `p : E → X`, `E` is $T_3$ iff `X` is $T_3$. -/
theorem TauCeti.IsFiniteCover.t3Space_iff (hp : TauCeti.IsFiniteCover p) :
    T3Space E ↔ T3Space X := ⟨fun _ ↦ hp.t3Space_of_domain, fun _ ↦ hp.isCoveringMap.t3Space⟩

/-- Every finite cover `p : E → X` out of a normal space has a normal base space. -/
theorem TauCeti.IsFiniteCover.normalSpace_of_domain [NormalSpace E]
    (hp : TauCeti.IsFiniteCover p) : NormalSpace X := (hp.1.isProperMap hp.3).normalSpace hp.2

/-- Every finite cover `p : E → X` out of a $T_4$-space has a $T_4$ base space. -/
theorem TauCeti.IsFiniteCover.t4Space_of_domain [T4Space E] (hp : TauCeti.IsFiniteCover p) :
    T4Space X := (hp.isCoveringMap.isProperMap hp.finite_fiber).t4Space hp.surjective

end SeparationPermanence

section CompactnessCountabilityMetrizability

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The total space of a finite cover over a compact base space is compact. -/
theorem TauCeti.IsFiniteCover.compactSpace_of_base [CompactSpace X] (hp : TauCeti.IsFiniteCover p) :
    CompactSpace E := ⟨by simpa using (hp.1.isProperMap hp.3).isCompact_preimage isCompact_univ⟩

/-- The base space of a finite cover out of a compact total space is compact. -/
theorem TauCeti.IsFiniteCover.compactSpace_of_domain [CompactSpace E]
    (hp : TauCeti.IsFiniteCover p) : CompactSpace X :=
  ⟨hp.2.range_eq ▸ isCompact_range hp.1.continuous⟩

/-- For a finite cover `p : E → X`, `E` is compact iff `X` is compact. -/
theorem TauCeti.IsFiniteCover.compactSpace_iff (hp : TauCeti.IsFiniteCover p) :
    CompactSpace E ↔ CompactSpace X :=
  ⟨fun _ ↦ hp.compactSpace_of_domain, fun _ ↦ hp.compactSpace_of_base⟩

/-- Every covering map into a locally connected space has a locally connected total space. -/
theorem IsCoveringMap.locallyConnectedSpace [LocallyConnectedSpace X] (hp : IsCoveringMap p) :
    LocallyConnectedSpace E := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun e U hU ↦ ?_
  obtain ⟨φ, he, rfl⟩ := hp.isLocalHomeomorph e
  have hlc := (φ.open_target.isOpenEmbedding_subtypeVal.comp
    φ.toHomeomorphSourceTarget.isOpenEmbedding).locallyConnectedSpace
  obtain ⟨W, hWU, hWo, heW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hlc ⟨e, he⟩ _
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  exact ⟨Subtype.val '' W, image_subset_iff.mpr hWU, φ.open_source.isOpenMap_subtype_val W hWo,
    ⟨⟨e, he⟩, heW, rfl⟩, hWc.image _ continuous_subtype_val.continuousOn⟩

/-- Any surjective covering map from a locally connected space has a locally connected base. -/
theorem IsCoveringMap.locallyConnectedSpace_of_surjective [LocallyConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : LocallyConnectedSpace X :=
  (hp.isQuotientMap hsurj).isCoinducing.locallyConnectedSpace

/-- For a surjective covering map `p : E → X`, `E` is locally connected iff `X` is. -/
theorem IsCoveringMap.locallyConnectedSpace_iff_of_surjective (hp : IsCoveringMap p)
    (h : Surjective p) : LocallyConnectedSpace E ↔ LocallyConnectedSpace X :=
  ⟨fun _ ↦ hp.locallyConnectedSpace_of_surjective h, fun _ ↦ hp.locallyConnectedSpace⟩

/-- Surjective covering maps descend `LocallyPathConnectedSpace` to the base. -/
theorem IsCoveringMap.locallyPathConnectedSpace_of_surjective [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : LocallyPathConnectedSpace X :=
  (hp.isQuotientMap hsurj).locallyPathConnectedSpace

/-- For a surjective covering map `p : E → X`, `E` is locally path-connected iff `X` is. -/
theorem IsCoveringMap.locallyPathConnectedSpace_iff_of_surjective (hp : IsCoveringMap p)
    (hsurj : Surjective p) : LocallyPathConnectedSpace E ↔ LocallyPathConnectedSpace X :=
  ⟨fun _ ↦ hp.locallyPathConnectedSpace_of_surjective hsurj,
    fun _ ↦ hp.isLocalHomeomorph.locallyPathConnectedSpace⟩

/-- Every covering map `p : E → X` into a locally compact space has a locally compact total space,
with zero separation, surjectivity, or finiteness hypotheses. -/
theorem IsCoveringMap.locallyCompactSpace [LocallyCompactSpace X] (hp : IsCoveringMap p) :
    LocallyCompactSpace E where
  local_compact_nhds e n hn := by
    obtain ⟨φ, he, rfl⟩ := hp.isLocalHomeomorph e
    obtain ⟨W, hWsub, hWo, heW⟩ := mem_nhds_iff.mp (Filter.inter_mem hn (φ.open_source.mem_nhds he))
    obtain ⟨hWn, hWsrc⟩ := subset_inter_iff.mp hWsub
    obtain ⟨K, hK_nhds, hKW, hKc⟩ :=
      local_compact_nhds ((φ.isOpen_image_of_subset_source hWo hWsrc).mem_nhds ⟨e, heW, rfl⟩)
    have hK_tgt : K ⊆ φ.target := hKW.trans (φ.image_source_eq_target ▸ image_mono hWsrc)
    refine ⟨φ.symm '' K, Filter.mem_of_superset
      (Filter.inter_mem (φ.open_source.mem_nhds he)
        ((φ.continuousAt he).preimage_mem_nhds hK_nhds))
      (fun z ⟨hz_src, hzK⟩ ↦ ⟨φ z, hzK, φ.left_inv hz_src⟩), ?_,
      hKc.image_of_continuousOn (φ.continuousOn_symm.mono hK_tgt)⟩
    rintro _ ⟨y, hyK, rfl⟩; obtain ⟨z, hzW, rfl⟩ := hKW hyK
    rw [φ.left_inv (hWsrc hzW)]; exact hWn hzW

/-- Surjective covering maps descend `LocallyCompactSpace` with zero separation hypotheses. -/
theorem IsCoveringMap.locallyCompactSpace_of_surjective [LocallyCompactSpace E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨e, rfl⟩ := hsurj x
    obtain ⟨K, hK_nhds, hKn, hKc⟩ :=
      local_compact_nhds (hp.continuous.continuousAt.preimage_mem_nhds hn)
    exact ⟨p '' K, hp.isLocalHomeomorph.map_nhds_eq e ▸ Filter.image_mem_map hK_nhds,
      image_subset_iff.mpr hKn, hKc.image hp.continuous⟩

/-- For a surjective covering map `p : E → X`, `E` is locally compact iff `X` is. -/
theorem IsCoveringMap.locallyCompactSpace_iff_of_surjective (hp : IsCoveringMap p)
    (hsurj : Surjective p) : LocallyCompactSpace E ↔ LocallyCompactSpace X :=
  ⟨fun _ ↦ hp.locallyCompactSpace_of_surjective hsurj, fun _ ↦ hp.locallyCompactSpace⟩

/-- Surjective covering maps descend `WeaklyLocallyCompactSpace` without separation axioms. -/
theorem IsCoveringMap.weaklyLocallyCompactSpace_of_surjective [WeaklyLocallyCompactSpace E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨e, rfl⟩ := hsurj x; obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds e
    exact ⟨p '' K, hKc.image hp.continuous,
      hp.isLocalHomeomorph.map_nhds_eq e ▸ Filter.image_mem_map hK_nhds⟩

/-- Every covering map into a first-countable space has a first-countable total space. -/
theorem IsCoveringMap.firstCountableTopology [FirstCountableTopology X] (hp : IsCoveringMap p) :
    FirstCountableTopology E where
  nhds_generated_countable e := by
    obtain ⟨φ, he, rfl⟩ := hp.isLocalHomeomorph e
    have hemb : IsOpenEmbedding ((Subtype.val : φ.target → X) ∘ φ.toHomeomorphSourceTarget) :=
      φ.open_target.isOpenEmbedding_subtypeVal.comp φ.toHomeomorphSourceTarget.isOpenEmbedding
    have := hemb.isInducing.firstCountableTopology
    rw [← φ.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨e, he⟩]; infer_instance

/-- Surjective covering maps descend `FirstCountableTopology` to the base. -/
theorem IsCoveringMap.firstCountableTopology_of_surjective [FirstCountableTopology E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : FirstCountableTopology X where
  nhds_generated_countable x := by
    obtain ⟨e, rfl⟩ := hsurj x; rw [← hp.isLocalHomeomorph.map_nhds_eq e]; infer_instance

/-- For a surjective covering map `p : E → X`, `E` is first-countable iff `X` is. -/
theorem IsCoveringMap.firstCountableTopology_iff_of_surjective (hp : IsCoveringMap p)
    (hsurj : Surjective p) : FirstCountableTopology E ↔ FirstCountableTopology X :=
  ⟨fun _ ↦ hp.firstCountableTopology_of_surjective hsurj, fun _ ↦ hp.firstCountableTopology⟩

/-- Every fiber of a covering map with second-countable total space is countable. -/
theorem IsCoveringMap.countable_fiber_of_secondCountableTopology [SecondCountableTopology E]
    (hp : IsCoveringMap p) (x : X) : Countable (p ⁻¹' {x}) :=
  have _ := (hp x).discreteTopology_fiber; separableSpace_iff_countable.mp inferInstance

/-- A covering map over a second-countable base with countable fibers is second-countable. -/
theorem IsCoveringMap.secondCountableTopology_of_countable_fiber [SecondCountableTopology X]
    (hp : IsCoveringMap p) (hcnt : ∀ x, Countable (p ⁻¹' {x})) : SecondCountableTopology E := by
  choose hd U hxU hUo hpUo H _ using hp
  obtain ⟨S, hSc, hScov⟩ :=
    TopologicalSpace.countable_cover_nhds fun x ↦ (hUo x).mem_nhds (hxU x)
  have : Countable S := hSc.to_subtype
  have hcov : (⋃ s : S, p ⁻¹' U s.1) = univ := by
    ext e; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, Subtype.exists]
    simpa only [mem_iUnion, exists_prop] using (hScov.symm ▸ mem_univ (p e) : p e ∈ ⋃ x ∈ S, U x)
  have (s : S) : SecondCountableTopology (p ⁻¹' U s.1) := by
    let _ := hd s.1; have := hcnt s.1; exact (H s.1).isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun s : S ↦ hpUo s.1) hcov

/-- Surjective covering maps descend `SecondCountableTopology` to the base. -/
theorem IsCoveringMap.secondCountableTopology_of_surjective [SecondCountableTopology E]
    (hp : IsCoveringMap p) (hsurj : Surjective p) : SecondCountableTopology X :=
  (hp.isOpenQuotientMap hsurj).secondCountableTopology

/-- For a surjective covering map, `E` is second-countable iff `X` is and fibers are countable. -/
theorem IsCoveringMap.secondCountableTopology_iff_of_surjective (hp : IsCoveringMap p)
    (hsurj : Surjective p) :
    SecondCountableTopology E ↔ SecondCountableTopology X ∧ ∀ x, Countable (p ⁻¹' {x}) :=
  ⟨fun _ ↦ ⟨hp.secondCountableTopology_of_surjective hsurj,
      hp.countable_fiber_of_secondCountableTopology⟩,
    fun ⟨_, hcnt⟩ ↦ hp.secondCountableTopology_of_countable_fiber hcnt⟩

/-- For a finite cover `p : E → X`, `E` is second-countable iff `X` is. -/
theorem TauCeti.IsFiniteCover.secondCountableTopology_iff (hp : TauCeti.IsFiniteCover p) :
    SecondCountableTopology E ↔ SecondCountableTopology X := by
  rw [hp.isCoveringMap.secondCountableTopology_iff_of_surjective hp.surjective]
  exact and_iff_left fun x ↦ have := hp.finite_fiber x; inferInstance

/-- Urysohn metrizability lifting for covering maps with countable fibers. -/
theorem IsCoveringMap.metrizableSpace_of_secondCountable [SecondCountableTopology X] [T3Space X]
    (hp : IsCoveringMap p) (hcnt : ∀ x, Countable (p ⁻¹' {x})) : MetrizableSpace E :=
  have := hp.secondCountableTopology_of_countable_fiber hcnt; have := hp.t3Space
  metrizableSpace_of_t3_secondCountable E

/-- Separable-metrizable lifting for covering maps with countable fibers. -/
theorem IsCoveringMap.metrizableSpace_of_separableSpace [SeparableSpace X] [MetrizableSpace X]
    (hp : IsCoveringMap p) (hcnt : ∀ x, Countable (p ⁻¹' {x})) :
    SeparableSpace E ∧ MetrizableSpace E := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SecondCountableTopology E := hp.secondCountableTopology_of_countable_fiber hcnt
  exact ⟨inferInstance, hp.metrizableSpace_of_secondCountable hcnt⟩

/-- For a finite cover `p : E → X`, `E` is second-countable and metrizable iff `X` is. -/
theorem TauCeti.IsFiniteCover.secondCountable_and_metrizableSpace_iff
    (hp : TauCeti.IsFiniteCover p) :
    SecondCountableTopology E ∧ MetrizableSpace E ↔ SecondCountableTopology X ∧ MetrizableSpace X :=
  ⟨fun ⟨_, _⟩ ↦ ⟨hp.1.secondCountableTopology_of_surjective hp.2,
      (hp.1.isProperMap hp.3).metrizableSpace hp.2⟩,
    fun ⟨_, _⟩ ↦ ⟨hp.secondCountableTopology_iff.mpr ‹_›,
      hp.1.metrizableSpace_of_secondCountable fun x ↦ have := hp.3 x; inferInstance⟩⟩

/-- For a finite cover `p : E → X`, `E` is separable and metrizable iff `X` is. -/
theorem TauCeti.IsFiniteCover.separable_and_metrizableSpace_iff (hp : TauCeti.IsFiniteCover p) :
    SeparableSpace E ∧ MetrizableSpace E ↔ SeparableSpace X ∧ MetrizableSpace X :=
  ⟨fun ⟨_, _⟩ ↦ ⟨(hp.1.isQuotientMap hp.2).separableSpace,
      (hp.1.isProperMap hp.3).metrizableSpace_of_separableSpace hp.2⟩,
    fun ⟨_, _⟩ ↦ hp.1.metrizableSpace_of_separableSpace fun x ↦ have := hp.3 x; inferInstance⟩

end CompactnessCountabilityMetrizability

section Products

variable {E X F Y : Type*}

/-- Canonical equivalence between `Prod.map f g ⁻¹' {(x, y)}` and `f ⁻¹' {x} × g ⁻¹' {y}`. -/
def prodMapFiberEquiv (f : E → X) (g : F → Y) (x : X) (y : Y) :
    Prod.map f g ⁻¹' {(x, y)} ≃ f ⁻¹' {x} × g ⁻¹' {y} where
  toFun ef := (⟨ef.1.1, (Prod.mk.inj ef.2).1⟩, ⟨ef.1.2, (Prod.mk.inj ef.2).2⟩)
  invFun ef := ⟨(ef.1.1, ef.2.1), Prod.ext ef.1.2 ef.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Definitional formula for `prodMapFiberEquiv`. -/
lemma prodMapFiberEquiv_def (f : E → X) (g : F → Y) (x : X) (y : Y) :
    prodMapFiberEquiv f g x y =
      { toFun := fun ef ↦ (⟨ef.1.1, (Prod.mk.inj ef.2).1⟩, ⟨ef.1.2, (Prod.mk.inj ef.2).2⟩)
        invFun := fun ef ↦ ⟨(ef.1.1, ef.2.1), Prod.ext ef.1.2 ef.2.2⟩
        left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) } := rfl

/-- Forward evaluation of `prodMapFiberEquiv`. -/
@[simp, grind =] lemma prodMapFiberEquiv_apply (f : E → X) (g : F → Y) (x : X) (y : Y)
    (ef : Prod.map f g ⁻¹' {(x, y)}) : prodMapFiberEquiv f g x y ef =
      (⟨ef.1.1, (Prod.mk.inj ef.2).1⟩, ⟨ef.1.2, (Prod.mk.inj ef.2).2⟩) := rfl

/-- Inverse evaluation of `prodMapFiberEquiv`. -/
@[simp, grind =] lemma prodMapFiberEquiv_symm_apply (f : E → X) (g : F → Y) (x : X) (y : Y)
    (ef : f ⁻¹' {x} × g ⁻¹' {y}) :
    ((prodMapFiberEquiv f g x y).symm ef : E × F) = (ef.1.1, ef.2.1) := rfl

variable [TopologicalSpace E] [TopologicalSpace F]

/-- Canonical group homomorphism `deck f × deck g →* deck (Prod.map f g)` acting componentwise. -/
def deckProdMapHom (f : E → X) (g : F → Y) : deck f × deck g →* deck (Prod.map f g) where
  toFun φ := ⟨(φ.1 : E ≃ₜ E).prodCongr (φ.2 : F ≃ₜ F), by
    ext ⟨e, z⟩ <;> [exact congrFun φ.1.2 e; exact congrFun φ.2.2 z]⟩
  map_one' := by ext ⟨_, _⟩ <;> rfl
  map_mul' _ _ := by ext ⟨_, _⟩ <;> rfl

/-- Definitional formula for `deckProdMapHom`. -/
lemma deckProdMapHom_def (f : E → X) (g : F → Y) :
    deckProdMapHom f g =
      { toFun := fun φ ↦ ⟨(φ.1 : E ≃ₜ E).prodCongr (φ.2 : F ≃ₜ F), by
          ext ⟨e, z⟩ <;> [exact congrFun φ.1.2 e; exact congrFun φ.2.2 z]⟩
        map_one' := by ext ⟨_, _⟩ <;> rfl
        map_mul' := fun _ _ ↦ by ext ⟨_, _⟩ <;> rfl } := rfl

/-- Coercion of `deckProdMapHom f g φ` to a self-homeomorphism of `E × F`. -/
@[simp, grind =] lemma coe_deckProdMapHom_apply (f : E → X) (g : F → Y) (φ : deck f × deck g) :
    (deckProdMapHom f g φ : E × F ≃ₜ E × F) = (φ.1 : E ≃ₜ E).prodCongr (φ.2 : F ≃ₜ F) := rfl

/-- Pointwise evaluation of `deckProdMapHom f g φ` on `E × F`. -/
@[grind =] lemma deckProdMapHom_apply_apply (f : E → X) (g : F → Y) (φ : deck f × deck g)
    (ez : E × F) :
    (deckProdMapHom f g φ : E × F ≃ₜ E × F) ez = ((φ.1 : E ≃ₜ E) ez.1, (φ.2 : F ≃ₜ F) ez.2) := rfl

/-- When both total spaces `E` and `F` are nonempty, `deckProdMapHom f g` is injective. -/
theorem deckProdMapHom_injective [Nonempty E] [Nonempty F] (f : E → X) (g : F → Y) :
    Injective (deckProdMapHom f g) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›; obtain ⟨z₀⟩ := ‹Nonempty F›; rintro ⟨φ₁, ψ₁⟩ ⟨φ₂, ψ₂⟩ heq
  exact Prod.ext
    (by ext e; exact congrArg Prod.fst (DFunLike.congr_fun (congrArg Subtype.val heq) (e, z₀)))
    (by ext z; exact congrArg Prod.snd (DFunLike.congr_fun (congrArg Subtype.val heq) (e₀, z)))

variable [TopologicalSpace X] [TopologicalSpace Y] {f : E → X} {g : F → Y}

/-- At every `(x, y)`, the covering degree of `Prod.map f g` is `hf.degree x * hg.degree y`. -/
@[grind =]
theorem IsCoveringMap.degree_prodMap (hf : IsCoveringMap f) (hg : IsCoveringMap g) (x : X) (y : Y) :
    (hf.prodMap hg).degree (x, y) = hf.degree x * hg.degree y := by
  rw [IsCoveringMap.degree_apply, hf.degree_apply, hg.degree_apply,
    Nat.card_congr (prodMapFiberEquiv f g x y), Nat.card_prod]

/-- The Cartesian product `Prod.map f g` of two finite covers is a finite cover. -/
theorem TauCeti.IsFiniteCover.prodMap (hf : TauCeti.IsFiniteCover f)
    (hg : TauCeti.IsFiniteCover g) : TauCeti.IsFiniteCover (Prod.map f g) :=
  ⟨hf.1.prodMap hg.1, hf.2.prodMap hg.2, fun xy ↦ by
    have := hf.3 xy.1; have := hg.3 xy.2
    exact Finite.of_equiv _ (prodMapFiberEquiv f g xy.1 xy.2).symm⟩

/-- Left factor converse: if `Prod.map f g` is a finite cover and `F` is nonempty, so is `f`. -/
theorem TauCeti.IsFiniteCover.of_prodMap_left [Nonempty F]
    (hfg : TauCeti.IsFiniteCover (Prod.map f g)) : TauCeti.IsFiniteCover f := by
  obtain ⟨z₀⟩ := ‹Nonempty F›
  have hsurj : Surjective f := fun x ↦
    let ⟨⟨e, _⟩, he⟩ := hfg.surjective (x, g z₀); ⟨e, (Prod.mk.inj he).1⟩
  have hfin (x : X) : Finite (f ⁻¹' {x}) := by
    have := hfg.finite_fiber (x, g z₀)
    exact Finite.of_injective
      (fun e : f ⁻¹' {x} ↦ (⟨(e.1, z₀), Prod.ext e.2 rfl⟩ : Prod.map f g ⁻¹' {(x, g z₀)}))
      fun _ _ hab ↦ Subtype.ext (Prod.mk.inj (congrArg Subtype.val hab)).1
  by_cases hE : IsEmpty E
  · exact ⟨IsCoveringMap.of_isEmpty f, hsurj, hfin⟩
  · obtain ⟨e₀⟩ := not_isEmpty_iff.mp hE
    let j : X → X × Y := fun x ↦ (x, g z₀)
    have hpb : IsCoveringMap (Pullback.fst : j.Pullback (Prod.map f g) → X) :=
      hfg.isCoveringMap.pullback_fst (continuous_id.prodMk continuous_const)
    have hpb_fin (x : X) :
        (Pullback.fst ⁻¹' ({x} : Set X) : Set (j.Pullback (Prod.map f g))).Finite := by
      have := hfg.finite_fiber (x, g z₀)
      exact Set.finite_coe_iff.mp <| Finite.of_injective
        (fun w : (Pullback.fst ⁻¹' ({x} : Set X) : Set (j.Pullback (Prod.map f g))) ↦
          (⟨w.1.snd, w.1.2.symm.trans (Prod.ext w.2 rfl)⟩ : Prod.map f g ⁻¹' {(x, g z₀)}))
        fun a b hab ↦ Subtype.ext <| Subtype.ext <| Prod.ext
          (a.2.trans b.2.symm) (congrArg Subtype.val hab)
    have _ : DiscreteTopology (g ⁻¹' {g z₀}) := by
      let _ := (hfg.isCoveringMap (f e₀, g z₀)).discreteTopology_fiber
      exact (IsEmbedding.of_comp
        (((continuous_const (y := e₀)).prodMk continuous_subtype_val).subtype_mk
          (p := (· ∈ Prod.map f g ⁻¹' {(f e₀, g z₀)})) fun z : g ⁻¹' {g z₀} ↦ Prod.ext rfl z.2)
        (continuous_snd.comp continuous_subtype_val) IsEmbedding.subtypeVal).discreteTopology
    let φ : j.Pullback (Prod.map f g) → g ⁻¹' {g z₀} :=
      fun w ↦ ⟨w.snd.2, (Prod.mk.inj w.2).2.symm⟩
    let T : Set (j.Pullback (Prod.map f g)) := φ ⁻¹' {⟨z₀, rfl⟩}
    have hT : IsClopen T := (isClopen_discrete ({⟨z₀, rfl⟩} : Set (g ⁻¹' {g z₀}))).preimage
      ((continuous_snd.comp Pullback.continuous_snd).subtype_mk _)
    have hf_cont : Continuous f := continuous_fst.comp
      (hfg.1.continuous.comp (continuous_id.prodMk (continuous_const (y := z₀))))
    let hE_iso : E ≃ₜ T :=
      { toFun := fun e ↦ ⟨⟨(f e, (e, z₀)), rfl⟩, rfl⟩, invFun := fun w ↦ w.1.snd.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩, hw⟩, hT⟩ ↦ Subtype.ext <| Subtype.ext <|
          Prod.ext (Prod.mk.inj hw).1.symm (Prod.ext rfl (congrArg Subtype.val hT).symm)
        continuous_toFun := ((hf_cont.prodMk
          (continuous_id.prodMk (continuous_const (y := z₀)))).subtype_mk _).subtype_mk _
        continuous_invFun := continuous_fst.comp
          (Pullback.continuous_snd.comp continuous_subtype_val) }
    have hf_eq : f = T.domRestrict Pullback.fst ∘ hE_iso := rfl
    exact ⟨hf_eq ▸ (hpb.domRestrict_of_isClopen hpb_fin hT).comp_homeomorph hE_iso, hsurj, hfin⟩

/-- Right factor converse: if `Prod.map f g` is a finite cover and `E` is nonempty, so is `g`. -/
theorem TauCeti.IsFiniteCover.of_prodMap_right [Nonempty E]
    (hfg : TauCeti.IsFiniteCover (Prod.map f g)) : TauCeti.IsFiniteCover g := by
  have heq : Prod.map g f = (Homeomorph.prodComm X Y) ∘ Prod.map f g ∘ (Homeomorph.prodComm F E) :=
    funext fun ⟨_, _⟩ ↦ rfl
  exact (heq ▸ ((Homeomorph.prodComm X Y).isFiniteCover.comp hfg).comp
    (Homeomorph.prodComm F E).isFiniteCover).of_prodMap_left

/-- When `E` and `F` are nonempty, `Prod.map f g` is a finite cover iff both `f` and `g` are. -/
theorem TauCeti.IsFiniteCover.prodMap_iff [Nonempty E] [Nonempty F] :
    TauCeti.IsFiniteCover (Prod.map f g) ↔ TauCeti.IsFiniteCover f ∧ TauCeti.IsFiniteCover g :=
  ⟨fun h ↦ ⟨h.of_prodMap_left, h.of_prodMap_right⟩, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩

end Products

/-- Products of globally trivial covering maps are globally trivial. -/
theorem IsGloballyTrivial.prodMap {E F : Type*} {X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y]
    {f : E → X} {g : F → Y} (hf : IsGloballyTrivial f) (hg : IsGloballyTrivial g) :
    IsGloballyTrivial (Prod.map f g) := by
  obtain ⟨A, tA, hdA, HA, hHA⟩ := isGloballyTrivial_iff.mp hf
  obtain ⟨B, tB, hdB, HB, hHB⟩ := isGloballyTrivial_iff.mp hg
  let _ := tA; let _ := tB; have _ := hdA; have _ := hdB
  rw [isGloballyTrivial_iff]
  refine ⟨A × B, inferInstance, inferInstance,
    (HA.prodCongr HB).trans (Homeomorph.prodProdProdComm X A Y B), ?_⟩
  ext ⟨e, z⟩ <;> [exact congrFun hHA e; exact congrFun hHB z]

section BinaryCoproducts

variable {E₁ E₂ X₁ X₂ : Type*}

/-- Canonical equivalence between `Sum.map f₁ f₂ ⁻¹' {Sum.inl x₁}` and `f₁ ⁻¹' {x₁}`. -/
def sumMapInlFiberEquiv (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₁ : X₁) :
    Sum.map f₁ f₂ ⁻¹' {Sum.inl x₁} ≃ f₁ ⁻¹' {x₁} where
  toFun s := match s.1, s.2 with
    | Sum.inl e₁, hs => ⟨e₁, Sum.inl.inj hs⟩ | Sum.inr _, hs => False.elim (by cases hs)
  invFun e₁ := ⟨Sum.inl e₁.1, congrArg Sum.inl e₁.2⟩
  left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ <;> [exact Subtype.ext rfl; cases hs]
  right_inv _ := Subtype.ext rfl

/-- Definitional formula for `sumMapInlFiberEquiv`. -/
lemma sumMapInlFiberEquiv_def (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₁ : X₁) :
    sumMapInlFiberEquiv f₁ f₂ x₁ =
      { toFun := fun s ↦ match s.1, s.2 with
          | Sum.inl e₁, hs => ⟨e₁, Sum.inl.inj hs⟩ | Sum.inr _, hs => False.elim (by cases hs)
        invFun := fun e₁ ↦ ⟨Sum.inl e₁.1, congrArg Sum.inl e₁.2⟩
        left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ <;> [exact Subtype.ext rfl; cases hs]
        right_inv := fun _ ↦ Subtype.ext rfl } := rfl

/-- Forward evaluation of `sumMapInlFiberEquiv`. -/
@[simp, grind =] lemma sumMapInlFiberEquiv_apply (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₁ : X₁) (e₁ : E₁)
    (he₁ : Sum.map f₁ f₂ (Sum.inl e₁) = Sum.inl x₁) :
    (sumMapInlFiberEquiv f₁ f₂ x₁ ⟨Sum.inl e₁, he₁⟩ : E₁) = e₁ := rfl

/-- Inverse evaluation of `sumMapInlFiberEquiv`. -/
@[simp, grind =] lemma sumMapInlFiberEquiv_symm_apply (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₁ : X₁)
    (e₁ : f₁ ⁻¹' {x₁}) : ((sumMapInlFiberEquiv f₁ f₂ x₁).symm e₁ : E₁ ⊕ E₂) = Sum.inl e₁.1 := rfl

/-- Canonical equivalence between `Sum.map f₁ f₂ ⁻¹' {Sum.inr x₂}` and `f₂ ⁻¹' {x₂}`. -/
def sumMapInrFiberEquiv (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₂ : X₂) :
    Sum.map f₁ f₂ ⁻¹' {Sum.inr x₂} ≃ f₂ ⁻¹' {x₂} where
  toFun s := match s.1, s.2 with
    | Sum.inl _, hs => False.elim (by cases hs) | Sum.inr e₂, hs => ⟨e₂, Sum.inr.inj hs⟩
  invFun e₂ := ⟨Sum.inr e₂.1, congrArg Sum.inr e₂.2⟩
  left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ <;> [cases hs; exact Subtype.ext rfl]
  right_inv _ := Subtype.ext rfl

/-- Definitional formula for `sumMapInrFiberEquiv`. -/
lemma sumMapInrFiberEquiv_def (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₂ : X₂) :
    sumMapInrFiberEquiv f₁ f₂ x₂ =
      { toFun := fun s ↦ match s.1, s.2 with
          | Sum.inl _, hs => False.elim (by cases hs) | Sum.inr e₂, hs => ⟨e₂, Sum.inr.inj hs⟩
        invFun := fun e₂ ↦ ⟨Sum.inr e₂.1, congrArg Sum.inr e₂.2⟩
        left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ <;> [cases hs; exact Subtype.ext rfl]
        right_inv := fun _ ↦ Subtype.ext rfl } := rfl

/-- Forward evaluation of `sumMapInrFiberEquiv`. -/
@[simp, grind =] lemma sumMapInrFiberEquiv_apply (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₂ : X₂) (e₂ : E₂)
    (he₂ : Sum.map f₁ f₂ (Sum.inr e₂) = Sum.inr x₂) :
    (sumMapInrFiberEquiv f₁ f₂ x₂ ⟨Sum.inr e₂, he₂⟩ : E₂) = e₂ := rfl

/-- Inverse evaluation of `sumMapInrFiberEquiv`. -/
@[simp, grind =] lemma sumMapInrFiberEquiv_symm_apply (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) (x₂ : X₂)
    (e₂ : f₂ ⁻¹' {x₂}) : ((sumMapInrFiberEquiv f₁ f₂ x₂).symm e₂ : E₁ ⊕ E₂) = Sum.inr e₂.1 := rfl

private lemma sumMap_preimage_range_inl (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) :
    Sum.map f₁ f₂ ⁻¹' range (Sum.inl : X₁ → X₁ ⊕ X₂) = range Sum.inl := by ext (_ | _) <;> simp

variable [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X₁] [TopologicalSpace X₂]
  {f₁ : E₁ → X₁} {f₂ : E₂ → X₂}

private noncomputable def sumPreimageInlHomeomorph (f₁ : E₁ → X₁) (f₂ : E₂ → X₂) :
    E₁ ≃ₜ (Sum.map f₁ f₂ ⁻¹' range (Sum.inl : X₁ → X₁ ⊕ X₂)) :=
  (IsOpenEmbedding.inl (X := E₁) (Y := E₂)).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (sumMap_preimage_range_inl f₁ f₂).symm)

private theorem isCoveringMapOn_sumMap_range_inl (hf₁ : IsCoveringMap f₁) (f₂ : E₂ → X₂) :
    IsCoveringMapOn (Sum.map f₁ f₂) (range (Sum.inl : X₁ → X₁ ⊕ X₂)) := by
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ isOpen_range_inl
    (sumMap_preimage_range_inl f₁ f₂ ▸ isOpen_range_inl) ?_
  let eX := (IsOpenEmbedding.inl (X := X₁) (Y := X₂)).toIsEmbedding.toHomeomorph
  have heq : (range (Sum.inl : X₁ → X₁ ⊕ X₂)).restrictPreimage (Sum.map f₁ f₂) =
      eX ∘ f₁ ∘ (sumPreimageInlHomeomorph f₁ f₂).symm := funext fun ⟨s, hs⟩ ↦ Subtype.ext <| by
    rcases s with e₁ | _
    · exact congrArg (fun a ↦ Sum.inl (f₁ a))
        ((IsOpenEmbedding.inl (X := E₁) (Y := E₂)).toIsEmbedding.toHomeomorph_symm_apply e₁).symm
    · simp at hs
  exact heq ▸ (hf₁.comp_homeomorph (sumPreimageInlHomeomorph f₁ f₂).symm).homeomorph_comp eX

/-- Binary coproducts `Sum.map f₁ f₂` of covering maps are covering maps. -/
theorem IsCoveringMap.sumMap (hf₁ : IsCoveringMap f₁) (hf₂ : IsCoveringMap f₂) :
    IsCoveringMap (Sum.map f₁ f₂) := by
  rintro (x₁ | x₂)
  · exact isCoveringMapOn_sumMap_range_inl hf₁ f₂ _ ⟨x₁, rfl⟩
  · have hswap : Sum.map f₁ f₂ =
        (Homeomorph.sumComm X₂ X₁) ∘ Sum.map f₂ f₁ ∘ (Homeomorph.sumComm E₁ E₂) := by
      funext s; cases s <;> rfl
    exact hswap ▸ (((isCoveringMapOn_sumMap_range_inl hf₂ f₁).comp_homeomorph
      (Homeomorph.sumComm E₁ E₂)).homeomorph_comp (Homeomorph.sumComm X₂ X₁)) _ ⟨x₂, rfl⟩

private theorem isCoveringMap_of_sumMap_left (h : IsCoveringMap (Sum.map f₁ f₂)) :
    IsCoveringMap f₁ := by
  let eX := (IsOpenEmbedding.inl (X := X₁) (Y := X₂)).toIsEmbedding.toHomeomorph.symm
  have hcomp : f₁ = eX ∘ (range (Sum.inl : X₁ → X₁ ⊕ X₂)).restrictPreimage (Sum.map f₁ f₂) ∘
      sumPreimageInlHomeomorph f₁ f₂ := funext fun e₁ ↦
    ((IsOpenEmbedding.inl (X := X₁) (Y := X₂)).toIsEmbedding.toHomeomorph_symm_apply (f₁ e₁)).symm
  exact hcomp ▸ ((h.restrictPreimage (range (Sum.inl : X₁ → X₁ ⊕ X₂))).comp_homeomorph
    (sumPreimageInlHomeomorph f₁ f₂)).homeomorph_comp eX

private theorem isCoveringMap_of_sumMap_right (h : IsCoveringMap (Sum.map f₁ f₂)) :
    IsCoveringMap f₂ := by
  have heq : Sum.map f₂ f₁ =
      (Homeomorph.sumComm X₁ X₂) ∘ Sum.map f₁ f₂ ∘ (Homeomorph.sumComm E₂ E₁) := by
    funext s; cases s <;> rfl
  exact isCoveringMap_of_sumMap_left <|
    heq ▸ (h.comp_homeomorph (Homeomorph.sumComm E₂ E₁)).homeomorph_comp (Homeomorph.sumComm X₁ X₂)

/-- `Sum.map f₁ f₂` is a covering map iff both `f₁` and `f₂` are covering maps. -/
theorem IsCoveringMap.sumMap_iff :
    IsCoveringMap (Sum.map f₁ f₂) ↔ IsCoveringMap f₁ ∧ IsCoveringMap f₂ :=
  ⟨fun h ↦ ⟨isCoveringMap_of_sumMap_left h, isCoveringMap_of_sumMap_right h⟩,
    fun ⟨hf₁, hf₂⟩ ↦ hf₁.sumMap hf₂⟩

/-- Over `Sum.inl x₁`, the sheet count of `Sum.map f₁ f₂` equals `hf₁.degree x₁`. -/
@[grind =]
theorem IsCoveringMap.degree_sumMap_inl (hf₁ : IsCoveringMap f₁) (hf₂ : IsCoveringMap f₂)
    (x₁ : X₁) : (hf₁.sumMap hf₂).degree (Sum.inl x₁) = hf₁.degree x₁ := by
  rw [IsCoveringMap.degree_apply, hf₁.degree_apply, Nat.card_congr (sumMapInlFiberEquiv f₁ f₂ x₁)]

/-- Over `Sum.inr x₂`, the sheet count of `Sum.map f₁ f₂` equals `hf₂.degree x₂`. -/
@[grind =]
theorem IsCoveringMap.degree_sumMap_inr (hf₁ : IsCoveringMap f₁) (hf₂ : IsCoveringMap f₂)
    (x₂ : X₂) : (hf₁.sumMap hf₂).degree (Sum.inr x₂) = hf₂.degree x₂ := by
  rw [IsCoveringMap.degree_apply, hf₂.degree_apply, Nat.card_congr (sumMapInrFiberEquiv f₁ f₂ x₂)]

/-- `Sum.map f₁ f₂` is a finite cover iff both `f₁` and `f₂` are finite covers. -/
theorem TauCeti.IsFiniteCover.sumMap_iff :
    TauCeti.IsFiniteCover (Sum.map f₁ f₂) ↔
      TauCeti.IsFiniteCover f₁ ∧ TauCeti.IsFiniteCover f₂ := by
  refine ⟨fun h ↦ ⟨⟨isCoveringMap_of_sumMap_left h.isCoveringMap, fun x₁ ↦ ?_, fun x₁ ↦ ?_⟩,
      ⟨isCoveringMap_of_sumMap_right h.isCoveringMap, fun x₂ ↦ ?_, fun x₂ ↦ ?_⟩⟩,
    fun ⟨hf₁, hf₂⟩ ↦ ⟨hf₁.isCoveringMap.sumMap hf₂.isCoveringMap,
      hf₁.surjective.sumMap hf₂.surjective, ?_⟩⟩
  · obtain ⟨e₁ | _, hs⟩ := h.surjective (Sum.inl x₁) <;> [exact ⟨e₁, Sum.inl.inj hs⟩; cases hs]
  · have := h.finite_fiber (Sum.inl x₁); exact Finite.of_equiv _ (sumMapInlFiberEquiv f₁ f₂ x₁)
  · obtain ⟨_ | e₂, hs⟩ := h.surjective (Sum.inr x₂) <;> [cases hs; exact ⟨e₂, Sum.inr.inj hs⟩]
  · have := h.finite_fiber (Sum.inr x₂); exact Finite.of_equiv _ (sumMapInrFiberEquiv f₁ f₂ x₂)
  · rintro (x₁ | x₂) <;> [have := hf₁.3 x₁; have := hf₂.3 x₂]
    · exact Finite.of_equiv _ (sumMapInlFiberEquiv f₁ f₂ x₁).symm
    · exact Finite.of_equiv _ (sumMapInrFiberEquiv f₁ f₂ x₂).symm

/-- `Sum.map f₁ f₂` is a double cover iff both `f₁` and `f₂` are double covers. -/
theorem IsDoubleCover.sumMap_iff :
    IsDoubleCover (Sum.map f₁ f₂) ↔ IsDoubleCover f₁ ∧ IsDoubleCover f₂ := by
  simp only [isDoubleCover_iff]
  refine ⟨fun ⟨hcov, hcard⟩ ↦ ⟨⟨isCoveringMap_of_sumMap_left hcov, fun x₁ ↦
      (Nat.card_congr (sumMapInlFiberEquiv f₁ f₂ x₁).symm).trans (hcard (Sum.inl x₁))⟩,
    ⟨isCoveringMap_of_sumMap_right hcov, fun x₂ ↦
      (Nat.card_congr (sumMapInrFiberEquiv f₁ f₂ x₂).symm).trans (hcard (Sum.inr x₂))⟩⟩,
    fun ⟨⟨hf₁, hc₁⟩, ⟨hf₂, hc₂⟩⟩ ↦ ⟨hf₁.sumMap hf₂, ?_⟩⟩
  rintro (x₁ | x₂)
  · exact (Nat.card_congr (sumMapInlFiberEquiv f₁ f₂ x₁)).trans (hc₁ x₁)
  · exact (Nat.card_congr (sumMapInrFiberEquiv f₁ f₂ x₂)).trans (hc₂ x₂)

end BinaryCoproducts

section SigmaCovering

variable {ι : Type*} {E X : ι → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (X i)]

private theorem isCoveringMap_of_sigmaMap {f : ∀ i, E i → X i}
    (hf : IsCoveringMap (Sigma.map id f)) (i : ι) : IsCoveringMap (f i) := by
  have hpre : Sigma.map id f ⁻¹' range (Sigma.mk i) = range (Sigma.mk i) := by
    simpa using (Set.image_sigmaMk_preimage_sigmaMap injective_id f i univ).symm
  let hE := (IsEmbedding.sigmaMk (σ := E)).toHomeomorph.trans (Homeomorph.setCongr hpre.symm)
  let hX := (IsEmbedding.sigmaMk (σ := X) (i := i)).toHomeomorph.symm
  have heq : f i = hX ∘ (range (Sigma.mk i)).restrictPreimage (Sigma.map id f) ∘ hE :=
    funext fun e ↦ ((IsEmbedding.sigmaMk (σ := X) (i := i)).toHomeomorph_symm_apply (f i e)).symm
  exact heq ▸ ((hf.restrictPreimage (range (Sigma.mk i))).comp_homeomorph hE).homeomorph_comp hX

/-- `Sigma.map id f` is a covering map iff every summand `f i` is a covering map. -/
theorem TauCeti.isCoveringMap_sigmaMap_iff {f : ∀ i, E i → X i} :
    IsCoveringMap (Sigma.map id f) ↔ ∀ i, IsCoveringMap (f i) :=
  ⟨fun h i ↦ isCoveringMap_of_sigmaMap h i, TauCeti.isCoveringMap_sigmaMap f⟩

/-- Over `⟨i, x⟩`, the sheet count of `Sigma.map id f` equals `(hf i).degree x`. -/
@[grind =]
theorem IsCoveringMap.degree_sigmaMap (f : ∀ i, E i → X i) (hf : ∀ i, IsCoveringMap (f i)) (i : ι)
    (x : X i) : (TauCeti.isCoveringMap_sigmaMap f hf).degree ⟨i, x⟩ = (hf i).degree x := by
  rw [IsCoveringMap.degree_apply, (hf i).degree_apply,
    Nat.card_congr (TauCeti.sigmaMapFiberEquiv f i x).symm]

/-- `Sigma.map id f` is a finite cover iff every summand `f i` is a finite cover. -/
theorem TauCeti.isFiniteCover_sigmaMap_iff {f : ∀ i, E i → X i} :
    TauCeti.IsFiniteCover (Sigma.map id f) ↔ ∀ i, TauCeti.IsFiniteCover (f i) := by
  refine ⟨fun h i ↦ ⟨isCoveringMap_of_sigmaMap h.isCoveringMap i, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun hf ↦ ⟨TauCeti.isCoveringMap_sigmaMap f fun i ↦ (hf i).isCoveringMap, ?_, ?_⟩⟩
  · obtain ⟨⟨j, e⟩, hje⟩ := h.surjective ⟨i, x⟩; obtain rfl : j = i := congrArg Sigma.fst hje
    exact ⟨e, eq_of_heq (Sigma.ext_iff.mp hje).2⟩
  · have := h.finite_fiber ⟨i, x⟩; exact Finite.of_equiv _ (TauCeti.sigmaMapFiberEquiv f i x).symm
  · rintro ⟨i, x⟩; obtain ⟨e, rfl⟩ := (hf i).surjective x; exact ⟨⟨i, e⟩, rfl⟩
  · exact fun ⟨i, x⟩ ↦ have := (hf i).3 x; Finite.of_equiv _ (TauCeti.sigmaMapFiberEquiv f i x)

/-- `Sigma.map id f` is a double cover iff every summand `f i` is a double cover. -/
theorem IsDoubleCover.sigmaMap_iff {f : ∀ i, E i → X i} :
    IsDoubleCover (Sigma.map id f) ↔ ∀ i, IsDoubleCover (f i) := by
  simp only [isDoubleCover_iff]
  exact ⟨fun ⟨hcov, hcard⟩ i ↦ ⟨isCoveringMap_of_sigmaMap hcov i,
      fun x ↦ (Nat.card_congr (TauCeti.sigmaMapFiberEquiv f i x)).trans (hcard ⟨i, x⟩)⟩,
    fun hf ↦ ⟨TauCeti.isCoveringMap_sigmaMap f fun i ↦ (hf i).1,
      fun ⟨i, x⟩ ↦ (Nat.card_congr (TauCeti.sigmaMapFiberEquiv f i x).symm).trans ((hf i).2 x)⟩⟩

end SigmaCovering

section HyperbolicPuncturedPlane

/-- The punctured Euclidean plane $\mathbb{R}^2 \setminus \{(0, 0)\}$ with the subspace topology. -/
abbrev PuncturedPlane : Type := {v : ℝ × ℝ // v ≠ (0, 0)}

namespace PuncturedPlane

/-- `PuncturedPlane` is locally compact as the open complement of `(0, 0)` in `ℝ × ℝ`. -/
instance instLocallyCompactSpace : LocallyCompactSpace PuncturedPlane :=
  isClosed_singleton (x := ((0, 0) : ℝ × ℝ)).isOpen_compl.locallyCompactSpace

/-- `PuncturedPlane` is nontrivial, witnessed by `(1, 0)` and `(0, 1)`. -/
instance instNontrivial : Nontrivial PuncturedPlane :=
  ⟨⟨⟨(1, 0), by simp⟩, ⟨(0, 1), by simp⟩,
    fun h ↦ by linarith [(Prod.mk.inj (Subtype.ext_iff.mp h)).1]⟩⟩

/-- Scalar action `n • v = ((2 : ℝ) ^ n * v.1.1, (2 : ℝ) ^ (-n) * v.1.2)` on `PuncturedPlane`. -/
noncomputable instance instSMulInt : SMul ℤ PuncturedPlane where
  smul n v := ⟨((2 : ℝ) ^ n * v.1.1, (2 : ℝ) ^ (-n) * v.1.2), fun h ↦
    v.2 (Prod.ext ((mul_eq_zero.mp (Prod.mk.inj h).1).resolve_left (zpow_ne_zero n two_ne_zero))
      ((mul_eq_zero.mp (Prod.mk.inj h).2).resolve_left (zpow_ne_zero (-n) two_ne_zero)))⟩

/-- Additive action of `ℤ` on `PuncturedPlane` via `n +ᵥ v = n • v`. -/
noncomputable instance instAddActionInt : AddAction ℤ PuncturedPlane where
  vadd n v := n • v
  zero_vadd v := Subtype.ext <| Prod.ext (by change (2 : ℝ) ^ (0 : ℤ) * v.1.1 = v.1.1; simp)
    (by change (2 : ℝ) ^ (-(0 : ℤ)) * v.1.2 = v.1.2; simp)
  add_vadd m n v := Subtype.ext <| Prod.ext
    (by change (2 : ℝ) ^ (m + n) * v.1.1 = (2 : ℝ) ^ m * ((2 : ℝ) ^ n * v.1.1)
        rw [zpow_add₀ two_ne_zero, mul_assoc])
    (by change (2 : ℝ) ^ (-(m + n)) * v.1.2 = (2 : ℝ) ^ (-m) * ((2 : ℝ) ^ (-n) * v.1.2)
        rw [neg_add_rev, add_comm, zpow_add₀ two_ne_zero, mul_assoc])

/-- Multiplicative group action of `Multiplicative ℤ` on `PuncturedPlane`. -/
noncomputable instance instMulActionMultiplicativeInt :
    MulAction (Multiplicative ℤ) PuncturedPlane where
  smul g v := Multiplicative.toAdd g • v
  one_smul v := Subtype.ext <| Prod.ext (by change (2 : ℝ) ^ (0 : ℤ) * v.1.1 = v.1.1; simp)
    (by change (2 : ℝ) ^ (-(0 : ℤ)) * v.1.2 = v.1.2; simp)
  mul_smul g₁ g₂ v := Subtype.ext <| Prod.ext
    (by change (2 : ℝ) ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) * v.1.1 =
          (2 : ℝ) ^ Multiplicative.toAdd g₁ * ((2 : ℝ) ^ Multiplicative.toAdd g₂ * v.1.1)
        rw [zpow_add₀ two_ne_zero, mul_assoc])
    (by change (2 : ℝ) ^ (-(Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) * v.1.2 =
          (2 : ℝ) ^ (-Multiplicative.toAdd g₁) * ((2 : ℝ) ^ (-Multiplicative.toAdd g₂) * v.1.2)
        rw [neg_add_rev, add_comm, zpow_add₀ two_ne_zero, mul_assoc])

/-- Continuous scalar action of `ℤ` on `PuncturedPlane`. -/
instance instContinuousConstSMulInt : ContinuousConstSMul ℤ PuncturedPlane where
  continuous_const_smul _ := Continuous.subtype_mk
    ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))) _

/-- Continuous `Multiplicative ℤ` action on `PuncturedPlane`. -/
instance instContinuousConstSMulMultiplicativeInt :
    ContinuousConstSMul (Multiplicative ℤ) PuncturedPlane where
  continuous_const_smul g :=
    instContinuousConstSMulInt.continuous_const_smul (Multiplicative.toAdd g)

end PuncturedPlane

/-- First coordinate of the hyperbolic `ℤ`-action on `PuncturedPlane`. -/
@[simp, grind =] lemma puncturedPlane_smul_fst (n : ℤ) (v : PuncturedPlane) :
    (n • v).1.1 = (2 : ℝ) ^ n * v.1.1 := rfl

/-- Second coordinate of the hyperbolic `ℤ`-action on `PuncturedPlane`. -/
@[simp, grind =] lemma puncturedPlane_smul_snd (n : ℤ) (v : PuncturedPlane) :
    (n • v).1.2 = (2 : ℝ) ^ (-n) * v.1.2 := rfl

private lemma strip_disjoint_zpow {c x : ℝ} {n : ℤ} (hc : 0 < c)
    (hx : |x| ∈ Ioo (3 / 4 * c) (4 / 3 * c))
    (hnx : |(2 : ℝ) ^ n * x| ∈ Ioo (3 / 4 * c) (4 / 3 * c)) : n = 0 := by
  rw [abs_mul, abs_of_pos (zpow_pos two_pos n)] at hnx
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hle : (2 : ℝ) ^ n ≤ 1 / 2 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n ≤ -1 by omega)
    linarith [hnx.1, show (2 : ℝ) ^ n * |x| ≤ 1 / 2 * (4 / 3 * c) by nlinarith [hx.1, hx.2]]
  · rfl
  · have hge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ n by omega)
    linarith [hnx.2, show 2 * (3 / 4 * c) ≤ (2 : ℝ) ^ n * |x| by nlinarith [hx.1]]

/-- Orbit quotient of `PuncturedPlane` by the hyperbolic `ℤ`-action. -/
abbrev PuncturedPlaneQuotient : Type :=
  Quotient (MulAction.orbitRel (Multiplicative ℤ) PuncturedPlane)

/-- Canonical orbit quotient projection `PuncturedPlane → PuncturedPlaneQuotient`. -/
noncomputable def puncturedPlaneQuotientMk : PuncturedPlane → PuncturedPlaneQuotient :=
  Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) PuncturedPlane)

/-- Definitional formula for `puncturedPlaneQuotientMk`. -/
lemma puncturedPlaneQuotientMk_def : puncturedPlaneQuotientMk =
    Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) PuncturedPlane) := rfl

/-- `puncturedPlaneQuotientMk` is invariant under the hyperbolic `ℤ`-action. -/
@[simp, grind =] lemma puncturedPlaneQuotientMk_smul (n : ℤ) (v : PuncturedPlane) :
    puncturedPlaneQuotientMk (n • v) = puncturedPlaneQuotientMk v :=
  Quotient.sound ⟨Multiplicative.ofAdd n, rfl⟩

/-- The orbit projection onto `PuncturedPlaneQuotient` is a quotient covering map: rational open
coordinate strips $|v_i| \in (\tfrac{3}{4} |v_{0,i}|, \tfrac{4}{3} |v_{0,i}|)$ are disjoint from all
nonzero $\mathbb{Z}$-translates because $\tfrac{4}{3} < 2 \cdot \tfrac{3}{4}$. -/
theorem isQuotientCoveringMap_puncturedPlaneQuotient :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) PuncturedPlane))
      (Multiplicative ℤ) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint v := by
    by_cases hx : v.1.1 ≠ 0
    · have hc : 0 < |v.1.1| := abs_pos.mpr hx
      let U : Set PuncturedPlane := {w | |w.1.1| ∈ Ioo (3 / 4 * |v.1.1|) (4 / 3 * |v.1.1|)}
      exact ⟨U, (isOpen_Ioo.preimage
          (continuous_abs.comp (continuous_fst.comp continuous_subtype_val))).mem_nhds
          (show v ∈ U from ⟨by linarith, by linarith⟩),
        fun g ⟨_, ⟨w, hwU, rfl⟩, hgwU⟩ ↦
          Multiplicative.toAdd.injective (strip_disjoint_zpow hc hwU hgwU)⟩
    · push Not at hx
      have hc : 0 < |v.1.2| := abs_pos.mpr fun hy0 ↦ v.2 (Prod.ext hx hy0)
      let U : Set PuncturedPlane := {w | |w.1.2| ∈ Ioo (3 / 4 * |v.1.2|) (4 / 3 * |v.1.2|)}
      exact ⟨U, (isOpen_Ioo.preimage
          (continuous_abs.comp (continuous_snd.comp continuous_subtype_val))).mem_nhds
          (show v ∈ U from ⟨by linarith, by linarith⟩),
        fun g ⟨_, ⟨w, hwU, rfl⟩, hgwU⟩ ↦
          Multiplicative.toAdd.injective (neg_eq_zero.mp (strip_disjoint_zpow hc hwU hgwU))⟩

/-- `puncturedPlaneQuotientMk : PuncturedPlane → PuncturedPlaneQuotient` is a covering map. -/
theorem isCoveringMap_puncturedPlaneQuotient : IsCoveringMap puncturedPlaneQuotientMk :=
  isQuotientCoveringMap_puncturedPlaneQuotient.isCoveringMap

/-- `puncturedPlaneQuotientMk` is surjective. -/
theorem surjective_puncturedPlaneQuotientMk :
    Surjective puncturedPlaneQuotientMk := Quotient.mk_surjective

/-- Explicit bijection `puncturedPlaneQuotientMk ⁻¹' {puncturedPlaneQuotientMk v} ≃ ℤ` sending
`n • v` to `n`. -/
noncomputable def puncturedPlaneQuotientFiberEquivInt (v : PuncturedPlane) :
    puncturedPlaneQuotientMk ⁻¹' {puncturedPlaneQuotientMk v} ≃ ℤ :=
  (isQuotientCoveringMap_puncturedPlaneQuotient.fiberEquivGroup ⟨v, rfl⟩).trans Multiplicative.toAdd

/-- Definitional formula for `puncturedPlaneQuotientFiberEquivInt`. -/
lemma puncturedPlaneQuotientFiberEquivInt_def (v : PuncturedPlane) :
    puncturedPlaneQuotientFiberEquivInt v =
      (isQuotientCoveringMap_puncturedPlaneQuotient.fiberEquivGroup ⟨v, rfl⟩).trans
        Multiplicative.toAdd := rfl

/-- Forward evaluation of `puncturedPlaneQuotientFiberEquivInt` on `n • v`. -/
@[simp, grind =] lemma puncturedPlaneQuotientFiberEquivInt_apply_smul (v : PuncturedPlane) (n : ℤ) :
    puncturedPlaneQuotientFiberEquivInt v ⟨n • v, puncturedPlaneQuotientMk_smul n v⟩ = n :=
  Multiplicative.ofAdd.injective <|
    (isQuotientCoveringMap_puncturedPlaneQuotient.fiberEquivGroup_eq_iff ⟨v, rfl⟩ _
      (Multiplicative.ofAdd n)).mpr rfl

/-- Inverse evaluation of `puncturedPlaneQuotientFiberEquivInt` sends `n` to `n • v`. -/
@[simp, grind =] lemma coe_puncturedPlaneQuotientFiberEquivInt_symm_apply (v : PuncturedPlane)
    (n : ℤ) : ((puncturedPlaneQuotientFiberEquivInt v).symm n : PuncturedPlane) = n • v :=
  congrArg Subtype.val <| ((puncturedPlaneQuotientFiberEquivInt v).symm_apply_eq.mpr
    (puncturedPlaneQuotientFiberEquivInt_apply_smul v n).symm)

/-- Every fiber of `puncturedPlaneQuotientMk` is in bijection with `ℤ`, hence countably infinite. -/
theorem nonempty_puncturedPlaneQuotientFiberEquivInt (z : PuncturedPlaneQuotient) :
    Nonempty (puncturedPlaneQuotientMk ⁻¹' {z} ≃ ℤ) :=
  let ⟨v, hv⟩ := surjective_puncturedPlaneQuotientMk z
  hv ▸ ⟨puncturedPlaneQuotientFiberEquivInt v⟩

/-- `PuncturedPlaneQuotient` is a $T_1$-space. -/
theorem t1Space_puncturedPlaneQuotient : T1Space PuncturedPlaneQuotient :=
  isCoveringMap_puncturedPlaneQuotient.t1Space_of_surjective Quotient.mk_surjective

/-- `PuncturedPlaneQuotient` is locally Hausdorff. -/
theorem isLocallyHausdorff_puncturedPlaneQuotient : IsLocallyHausdorff PuncturedPlaneQuotient :=
  isCoveringMap_puncturedPlaneQuotient.isLocallyHausdorff_of_surjective Quotient.mk_surjective

/-- `PuncturedPlaneQuotient` is locally compact. -/
theorem locallyCompactSpace_puncturedPlaneQuotient : LocallyCompactSpace PuncturedPlaneQuotient :=
  isCoveringMap_puncturedPlaneQuotient.locallyCompactSpace_of_surjective Quotient.mk_surjective

/-- `PuncturedPlaneQuotient` is second-countable. -/
theorem secondCountableTopology_puncturedPlaneQuotient :
    SecondCountableTopology PuncturedPlaneQuotient :=
  isCoveringMap_puncturedPlaneQuotient.secondCountableTopology_of_surjective
    Quotient.mk_surjective

/-- The orbits of `(1, 0)` and `(0, 1)` are distinct in `PuncturedPlaneQuotient`. -/
theorem puncturedPlaneQuotientMk_one_zero_ne_zero_one :
    puncturedPlaneQuotientMk ⟨(1, 0), by simp⟩ ≠ puncturedPlaneQuotientMk ⟨(0, 1), by simp⟩ := by
  intro heq
  obtain ⟨g, hg⟩ :=
    (Quotient.eq (r := MulAction.orbitRel (Multiplicative ℤ) PuncturedPlane)).mp heq.symm
  have hfst : (2 : ℝ) ^ Multiplicative.toAdd g * 1 = 0 :=
    congrArg (fun w : PuncturedPlane ↦ w.1.1) hg
  rw [mul_one] at hfst; exact zpow_ne_zero (Multiplicative.toAdd g) two_ne_zero hfst

namespace PuncturedPlaneQuotient

/-- `PuncturedPlaneQuotient` is nontrivial, witnessed by the orbits of `(1, 0)` and `(0, 1)`. -/
instance instNontrivial : Nontrivial PuncturedPlaneQuotient :=
  ⟨⟨puncturedPlaneQuotientMk ⟨(1, 0), by simp⟩, puncturedPlaneQuotientMk ⟨(0, 1), by simp⟩,
    puncturedPlaneQuotientMk_one_zero_ne_zero_one⟩⟩

end PuncturedPlaneQuotient

/-- The distinct orbits of `(0, 1)` and `(1, 0)` in `PuncturedPlaneQuotient` admit no disjoint open
neighborhoods, since $u_n = (2^{-n}, 1) \to (0, 1)$ while $n \cdot u_n = (1, 2^{-n}) \to (1, 0)$. -/
theorem not_exists_isOpen_disjoint_puncturedPlaneQuotientMk :
    ¬ ∃ U V : Set PuncturedPlaneQuotient, IsOpen U ∧ IsOpen V ∧
      puncturedPlaneQuotientMk ⟨(0, 1), by simp⟩ ∈ U ∧
      puncturedPlaneQuotientMk ⟨(1, 0), by simp⟩ ∈ V ∧ Disjoint U V := by
  rintro ⟨U, V, hUo, hVo, hU, hV, hdisj⟩
  let p₁ : PuncturedPlane := ⟨(1, 0), by simp⟩; let p₂ : PuncturedPlane := ⟨(0, 1), by simp⟩
  let u (n : ℕ) : PuncturedPlane := ⟨((1 / 2 : ℝ) ^ n, 1), fun h ↦ by linarith [(Prod.mk.inj h).2]⟩
  let w (n : ℕ) : PuncturedPlane := ⟨(1, (1 / 2 : ℝ) ^ n), fun h ↦ by linarith [(Prod.mk.inj h).1]⟩
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto u atTop (𝓝 p₂) := tendsto_subtype_rng.mpr (hhalf.prodMk_nhds tendsto_const_nhds)
  have hw : Tendsto w atTop (𝓝 p₁) := tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds hhalf)
  have hqw_eq (n : ℕ) : puncturedPlaneQuotientMk (w n) = puncturedPlaneQuotientMk (u n) := by
    have hp : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [← puncturedPlaneQuotientMk_smul (n : ℤ) (u n)]
    refine congrArg puncturedPlaneQuotientMk (Subtype.ext (Prod.ext ?_ ?_))
    · change 1 = (2 : ℝ) ^ (n : ℤ) * (1 / 2 : ℝ) ^ n
      rw [← hp, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
    · change (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) * 1; rw [mul_one, hp]
  have hc := isCoveringMap_puncturedPlaneQuotient.continuous
  obtain ⟨N, hNU, hNV⟩ := (((hc.tendsto p₂).comp hu).eventually (hUo.mem_nhds hU)).and
    (((hc.tendsto p₁).comp hw).eventually (hVo.mem_nhds hV)) |>.exists
  exact hdisj.le_bot ⟨hNU, by change puncturedPlaneQuotientMk (u N) ∈ V; rwa [← hqw_eq N]⟩

/-- `PuncturedPlaneQuotient` is not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_puncturedPlaneQuotient : ¬ T2Space PuncturedPlaneQuotient := fun _ ↦
  let ⟨U, V, hUo, hVo, hU, hV, hd⟩ :=
    t2_separation puncturedPlaneQuotientMk_one_zero_ne_zero_one.symm
  not_exists_isOpen_disjoint_puncturedPlaneQuotientMk ⟨U, V, hUo, hVo, hU, hV, hd⟩

/-- Downward Hausdorffness fails for infinite-sheeted covering maps: there exist nontrivial
topological spaces `E` and `X` and a surjective covering map `p : E → X` with `E` Hausdorff,
locally compact, and second-countable, `X` $T_1$, locally Hausdorff, locally compact, and
second-countable, yet `¬ T2Space X`. -/
theorem exists_surjective_isCoveringMap_t2Space_not_t2Space :
    ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : Nontrivial E)
      (_ : Nontrivial X) (p : E → X),
      IsCoveringMap p ∧ Surjective p ∧ (∀ x : X, Nonempty (p ⁻¹' {x} ≃ ℤ)) ∧
        T2Space E ∧ MetrizableSpace E ∧ LocallyCompactSpace E ∧ SecondCountableTopology E ∧
        T1Space X ∧ IsLocallyHausdorff X ∧ LocallyCompactSpace X ∧ SecondCountableTopology X ∧
        ¬ T2Space X :=
  ⟨PuncturedPlane, PuncturedPlaneQuotient, inferInstance, inferInstance, inferInstance,
    inferInstance, puncturedPlaneQuotientMk, isCoveringMap_puncturedPlaneQuotient,
    surjective_puncturedPlaneQuotientMk, nonempty_puncturedPlaneQuotientFiberEquivInt,
    inferInstance, inferInstance, inferInstance, inferInstance,
    t1Space_puncturedPlaneQuotient, isLocallyHausdorff_puncturedPlaneQuotient,
    locallyCompactSpace_puncturedPlaneQuotient, secondCountableTopology_puncturedPlaneQuotient,
    not_t2Space_puncturedPlaneQuotient⟩

end HyperbolicPuncturedPlane

end
