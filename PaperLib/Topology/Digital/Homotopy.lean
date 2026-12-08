module

public import PaperLib.Topology.Digital.BoxerHomotopy

/-!
# Digital Homotopy, Path-Space Currying, Contractibility, and Fibrations

Homotopy theory of Rosenfeld–Kong–Boxer digital images on `SimpleGraph` carriers: endpoints and
base inclusions on $[0, z]_{\mathbb{Z}}$, $z$-step digital homotopies (`DigitalHomotopyIn`,
`DigitalHomotopic`), slice continuity, step padding, equivalence-relation and whiskering calculus,
product and dominance functoriality, Lupton–Oprea–Scoville path-space currying
(`digitalPathEndpoints`, `digitalMapPathEndpoints`, `digitalHomotopyIn_iff_exists_pathMap`),
nullhomotopy (`DigitalNullhomotopic`), contractibility (`DigitalContractible`), bundled homotopy and
fiber homotopy equivalences (`DigitalHomotopyEquiv`, `DigitalFiberHomotopyEquiv`), and
universe-independent Ege–Karaca digital fibrations (`HasDigitalHLP`, `IsDigitalFibration`).

## Main declarations

- **Interval endpoints & base inclusion**: `SimpleGraph.Digital.digitalIntervalZero`,
  `SimpleGraph.Digital.digitalIntervalEnd`, `SimpleGraph.Digital.digitalIntervalBaseIncl`,
  `digitalContinuous_digitalIntervalBaseIncl`.
- **Digital homotopy & calculus**: `SimpleGraph.Digital.DigitalHomotopyIn`,
  `SimpleGraph.Digital.DigitalHomotopic`, `digitalContinuous_slice_left`,
  `digitalContinuous_slice_right`, `DigitalHomotopyIn.mono_steps`,
  `DigitalHomotopyIn.zero_of_eq`, `DigitalHomotopic.refl`, `DigitalHomotopic.of_eq`,
  `DigitalHomotopyIn.symm`, `DigitalHomotopic.symm`, `digitalHomotopic_comm`,
  `DigitalHomotopyIn.trans`, `DigitalHomotopic.trans`, `DigitalHomotopic.comp_left`,
  `DigitalHomotopic.comp_right`, `DigitalHomotopic.comp`, `DigitalHomotopic.restrict`,
  `DigitalHomotopic.prodMk`, `DigitalHomotopic.prodMap`, `DigitalHomotopic.piMk`,
  `DigitalHomotopic.piMap`, `DigitalHomotopic.of_digitalDominates_right`,
  `DigitalHomotopic.of_digitalDominates_left`, `digitalHomotopic_const_of_reachable`,
  `digitalHomotopic_const_of_preconnected`, `DigitalHomotopic.reachable_of_const`,
  `digitalHomotopic_of_isEmpty`.
- **Path-space currying bridge**: `SimpleGraph.Digital.digitalPathEndpoints`,
  `digitalContinuous_digitalPathEndpoints`, `SimpleGraph.Digital.digitalMapPathEndpoints`,
  `digitalContinuous_digitalMapPathEndpoints`, `digitalHomotopyIn_iff_exists_pathMap`,
  `digitalHomotopic_endpoints_of_pathMap`, `SimpleGraph.Digital.digitalConstPathZero`,
  `digitalContinuous_digitalConstPathZero`, `digitalPathEndpoints_digitalConstPathZero`.
- **Nullhomotopy, contractibility & homotopy equivalences**:
  `SimpleGraph.Digital.DigitalNullhomotopic`, `digitalNullhomotopic_const`,
  `DigitalNullhomotopic.digitalHomotopic_of_preconnected`,
  `SimpleGraph.Digital.DigitalContractible`, `DigitalContractible.preconnected`,
  `DigitalContractible.connected`, `DigitalContractible.digitalNullhomotopic_of_domain`,
  `DigitalContractible.digitalNullhomotopic_of_codomain`,
  `SimpleGraph.Digital.DigitalHomotopyEquiv`, `DigitalHomotopyEquiv.digitalContractible_iff`,
  `SimpleGraph.Digital.DigitalFiberHomotopyIn`, `SimpleGraph.Digital.DigitalFiberHomotopic`,
  `SimpleGraph.Digital.DigitalFiberHomotopyEquiv`, `DigitalFiberHomotopyEquiv.fiberEquiv`.
- **Digital homotopy lifting & fibrations**: `SimpleGraph.Digital.HasDigitalHLP`,
  `SimpleGraph.Digital.IsDigitalFibration`, `IsDigitalFibration.hasDigitalHLP`,
  `isDigitalFibration_id`, `DigitalIso.isDigitalFibration`, `isDigitalFibration_fst`,
  `isDigitalFibration_snd`, `IsDigitalFibration.comp`.
-/

@[expose] public section

namespace SimpleGraph.Digital

open PaperLib.SimpleGraph.Digital
open PaperLib.GrundyDomination (strongProd_adj)

/-! ### 1. Digital Interval Endpoints and Base-Slice Inclusion -/

section IntervalEndpoints


/-- Base-slice inclusion `a ↦ (a, 0)` of `A` into $A \times [0, z]_{\mathbb{Z}}$. -/
def digitalIntervalBaseIncl {A : Type*} (z : ℕ) (a : A) : A × Set.Icc (0 : ℤ) (z : ℤ) :=
  (a, digitalIntervalZero z)

/-- Definitional unfolding of `SimpleGraph.digitalIntervalBaseIncl`. -/
theorem digitalIntervalBaseIncl_def {A : Type*} (z : ℕ) :
    (digitalIntervalBaseIncl z : A → A × Set.Icc (0 : ℤ) (z : ℤ)) =
      fun a ↦ (a, digitalIntervalZero z) := rfl

@[simp, grind =] theorem digitalIntervalBaseIncl_apply {A : Type*} (z : ℕ) (a : A) :
    digitalIntervalBaseIncl z a = (a, digitalIntervalZero z) := rfl

/-- The base inclusion `digitalIntervalBaseIncl z` is digitally continuous from `κ` into
`κ ⊠ digitalIntervalGraph 0 (z : ℤ)`. -/
theorem digitalContinuous_digitalIntervalBaseIncl {A : Type*} (κ : SimpleGraph A) (z : ℕ) :
    DigitalContinuous κ (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) (digitalIntervalBaseIncl z) :=
  (digitalContinuous_id κ).prodMk
    (digitalContinuous_const κ (digitalIntervalGraph 0 (z : ℤ)) (digitalIntervalZero z))

end IntervalEndpoints

/-! ### 2. Digital Homotopy and Calculus -/

section DigitalHomotopyDefs

/-- Digital $(\kappa, \mu)$-homotopy from `h` to `k` in `z` steps: existence of a digitally
continuous map `K : A × [0, z]_ℤ → B` with initial slice `h` and terminal slice `k`. -/
def DigitalHomotopyIn {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) (z : ℕ) : Prop :=
  ∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
    DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K ∧
      (∀ a, K (a, digitalIntervalZero z) = h a) ∧ (∀ a, K (a, digitalIntervalEnd z) = k a)

/-- Definitional unfolding of `SimpleGraph.DigitalHomotopyIn`. -/
theorem digitalHomotopyIn_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) (z : ℕ) : DigitalHomotopyIn κ μ h k z =
      (∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
        DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K ∧
          (∀ a, K (a, digitalIntervalZero z) = h a) ∧
          (∀ a, K (a, digitalIntervalEnd z) = k a)) := rfl

@[simp, grind =] theorem digitalHomotopyIn_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} {z : ℕ} : DigitalHomotopyIn κ μ h k z ↔
      ∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
        DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K ∧
          (∀ a, K (a, digitalIntervalZero z) = h a) ∧
          (∀ a, K (a, digitalIntervalEnd z) = k a) := Iff.rfl

/-- Two maps `h, k : A → B` are digitally $(\kappa, \mu)$-homotopic if there exists a digital
$(\kappa, \mu)$-homotopy from `h` to `k` in `z` steps for some `z : ℕ`. -/
def DigitalHomotopic {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : Prop :=
  ∃ z : ℕ, DigitalHomotopyIn κ μ h k z

/-- Definitional unfolding of `SimpleGraph.DigitalHomotopic`. -/
theorem digitalHomotopic_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : DigitalHomotopic κ μ h k = (∃ z : ℕ, DigitalHomotopyIn κ μ h k z) := rfl

@[simp, grind =] theorem digitalHomotopic_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} :
    DigitalHomotopic κ μ h k ↔ ∃ z : ℕ, DigitalHomotopyIn κ μ h k z := Iff.rfl

end DigitalHomotopyDefs

section DigitalHomotopyCalculus

variable {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C}

/-- Every spatial slice `a ↦ K (a, t)` of a digitally continuous map on
`κ ⊠ digitalIntervalGraph 0 (z : ℤ)` is digitally $(\kappa, \mu)$-continuous. -/
theorem digitalContinuous_slice_left {z : ℕ} {K : A × Set.Icc (0 : ℤ) (z : ℤ) → B}
    (hK : DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K)
    (t : Set.Icc (0 : ℤ) (z : ℤ)) : DigitalContinuous κ μ (fun a ↦ K (a, t)) :=
  hK.comp ((digitalContinuous_id κ).prodMk
    (digitalContinuous_const κ (digitalIntervalGraph 0 (z : ℤ)) t))

/-- Every temporal track `t ↦ K (a, t)` of a digitally continuous map on
`κ ⊠ digitalIntervalGraph 0 (z : ℤ)` is digitally continuous on `digitalIntervalGraph 0 (z : ℤ)`. -/
theorem digitalContinuous_slice_right {z : ℕ} {K : A × Set.Icc (0 : ℤ) (z : ℤ) → B}
    (hK : DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K) (a : A) :
    DigitalContinuous (digitalIntervalGraph 0 (z : ℤ)) μ (fun t ↦ K (a, t)) :=
  hK.comp ((digitalContinuous_const (digitalIntervalGraph 0 (z : ℤ)) κ a).prodMk
    (digitalContinuous_id (digitalIntervalGraph 0 (z : ℤ))))

/-- The initial map `h` of a `z`-step digital $(\kappa, \mu)$-homotopy is digitally continuous. -/
theorem DigitalHomotopyIn.digitalContinuous_left {h k : A → B} {z : ℕ}
    (H : DigitalHomotopyIn κ μ h k z) : DigitalContinuous κ μ h :=
  let ⟨_, hK, h0, _⟩ := H; funext h0 ▸ digitalContinuous_slice_left hK (digitalIntervalZero z)

/-- The terminal map `k` of a `z`-step digital $(\kappa, \mu)$-homotopy is digitally continuous. -/
theorem DigitalHomotopyIn.digitalContinuous_right {h k : A → B} {z : ℕ}
    (H : DigitalHomotopyIn κ μ h k z) : DigitalContinuous κ μ k :=
  let ⟨_, hK, _, hz⟩ := H; funext hz ▸ digitalContinuous_slice_left hK (digitalIntervalEnd z)

/-- The left map of `DigitalHomotopic κ μ h k` is digitally $(\kappa, \mu)$-continuous. -/
theorem DigitalHomotopic.digitalContinuous_left {h k : A → B}
    (H : DigitalHomotopic κ μ h k) : DigitalContinuous κ μ h :=
  let ⟨_, Hz⟩ := H; Hz.digitalContinuous_left

/-- The right map of `DigitalHomotopic κ μ h k` is digitally $(\kappa, \mu)$-continuous. -/
theorem DigitalHomotopic.digitalContinuous_right {h k : A → B}
    (H : DigitalHomotopic κ μ h k) : DigitalContinuous κ μ k :=
  let ⟨_, Hz⟩ := H; Hz.digitalContinuous_right

private def clampDigitalInterval (z₁ z₂ : ℕ) (t : Set.Icc (0 : ℤ) (z₂ : ℤ)) :
    Set.Icc (0 : ℤ) (z₁ : ℤ) :=
  ⟨min t.1 (z₁ : ℤ), ⟨le_min t.2.1 (Nat.cast_nonneg z₁), min_le_right t.1 (z₁ : ℤ)⟩⟩

private lemma digitalContinuous_clampDigitalInterval (z₁ z₂ : ℕ) :
    DigitalContinuous (digitalIntervalGraph 0 (z₂ : ℤ)) (digitalIntervalGraph 0 (z₁ : ℤ))
      (clampDigitalInterval z₁ z₂) := by
  refine digitalContinuous_iff_adjOrEq.mpr fun t t' hadj ↦ ?_
  rw [digitalIntervalGraph_adj_iff_natAbs] at hadj
  rw [digitalIntervalGraph_adjOrEq_iff, abs_le]
  change -1 ≤ min t.1 (z₁ : ℤ) - min t'.1 (z₁ : ℤ) ∧ min t.1 (z₁ : ℤ) - min t'.1 (z₁ : ℤ) ≤ 1
  simp only [min_def]; split_ifs <;> omega

/-- Stationary step padding: any `z₁`-step digital homotopy extends via clamping `min t z₁` to a
`z₂`-step digital homotopy whenever `z₁ ≤ z₂`. -/
theorem DigitalHomotopyIn.mono_steps {f g : A → B} {z₁ z₂ : ℕ}
    (h : DigitalHomotopyIn κ μ f g z₁) (hz : z₁ ≤ z₂) : DigitalHomotopyIn κ μ f g z₂ := by
  rcases h with ⟨K, hK, h0, h1⟩
  refine ⟨fun p ↦ K (p.1, clampDigitalInterval z₁ z₂ p.2),
    hK.comp ((digitalContinuous_id κ).prodMap (digitalContinuous_clampDigitalInterval z₁ z₂)),
    fun a ↦ ?_, fun a ↦ ?_⟩
  · have heq : clampDigitalInterval z₁ z₂ (digitalIntervalZero z₂) = digitalIntervalZero z₁ :=
      Subtype.ext (min_eq_left (Nat.cast_nonneg z₁))
    dsimp only; rw [heq, h0]
  · have heq : clampDigitalInterval z₁ z₂ (digitalIntervalEnd z₂) = digitalIntervalEnd z₁ :=
      Subtype.ext (min_eq_right (Nat.cast_le.mpr hz))
    dsimp only; rw [heq, h1]

/-- Equal digitally continuous maps are digitally homotopic in `0` steps. -/
theorem DigitalHomotopyIn.zero_of_eq {h k : A → B} (hh : DigitalContinuous κ μ h) (heq : h = k) :
    DigitalHomotopyIn κ μ h k 0 := by
  subst heq; exact ⟨h ∘ Prod.fst, hh.comp (digitalContinuous_fst κ _), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Reflexivity of `DigitalHomotopic` on digitally $(\kappa, \mu)$-continuous maps. -/
theorem DigitalHomotopic.refl {h : A → B} (hh : DigitalContinuous κ μ h) :
    DigitalHomotopic κ μ h h := ⟨0, DigitalHomotopyIn.zero_of_eq hh rfl⟩

/-- Equal digitally $(\kappa, \mu)$-continuous maps are digitally homotopic. -/
theorem DigitalHomotopic.of_eq {h k : A → B} (hh : DigitalContinuous κ μ h) (heq : h = k) :
    DigitalHomotopic κ μ h k := ⟨0, DigitalHomotopyIn.zero_of_eq hh heq⟩

private def revDigitalInterval (z : ℕ) (t : Set.Icc (0 : ℤ) (z : ℤ)) : Set.Icc (0 : ℤ) (z : ℤ) :=
  ⟨(z : ℤ) - t.1, ⟨by have := t.2.2; omega, by have := t.2.1; omega⟩⟩

private lemma digitalContinuous_revDigitalInterval (z : ℕ) :
    DigitalContinuous (digitalIntervalGraph 0 (z : ℤ)) (digitalIntervalGraph 0 (z : ℤ))
      (revDigitalInterval z) := by
  refine digitalContinuous_iff_adjOrEq.mpr fun t t' hadj ↦ ?_
  rw [digitalIntervalGraph_adj_iff_natAbs] at hadj
  rw [digitalIntervalGraph_adjOrEq_iff, abs_le]
  change -1 ≤ ((z : ℤ) - t.1) - ((z : ℤ) - t'.1) ∧ ((z : ℤ) - t.1) - ((z : ℤ) - t'.1) ≤ 1; omega

/-- Time reversal `t ↦ z - t` turns a `z`-step digital homotopy from `h` to `k` into a `z`-step
digital homotopy from `k` to `h`. -/
theorem DigitalHomotopyIn.symm {h k : A → B} {z : ℕ}
    (H : DigitalHomotopyIn κ μ h k z) : DigitalHomotopyIn κ μ k h z := by
  rcases H with ⟨K, hK, h0, hz⟩
  refine ⟨fun p ↦ K (p.1, revDigitalInterval z p.2),
    hK.comp ((digitalContinuous_id κ).prodMap (digitalContinuous_revDigitalInterval z)),
    fun a ↦ ?_, fun a ↦ ?_⟩
  · have heq : revDigitalInterval z (digitalIntervalZero z) = digitalIntervalEnd z :=
      Subtype.ext (sub_zero (z : ℤ))
    dsimp only; rw [heq, hz]
  · have heq : revDigitalInterval z (digitalIntervalEnd z) = digitalIntervalZero z :=
      Subtype.ext (sub_self (z : ℤ))
    dsimp only; rw [heq, h0]

/-- Symmetry of `DigitalHomotopic`. -/
theorem DigitalHomotopic.symm {h k : A → B} (H : DigitalHomotopic κ μ h k) :
    DigitalHomotopic κ μ k h := let ⟨z, Hz⟩ := H; ⟨z, Hz.symm⟩

/-- Symmetry equivalence `DigitalHomotopic κ μ h k ↔ DigitalHomotopic κ μ k h`. -/
theorem digitalHomotopic_comm {h k : A → B} :
    DigitalHomotopic κ μ h k ↔ DigitalHomotopic κ μ k h :=
  ⟨DigitalHomotopic.symm, DigitalHomotopic.symm⟩

private def concatDigitalHomotopy {A B : Type*} {z₁ z₂ : ℕ}
    (K₁ : A × Set.Icc (0 : ℤ) (z₁ : ℤ) → B) (K₂ : A × Set.Icc (0 : ℤ) (z₂ : ℤ) → B)
    (p : A × Set.Icc (0 : ℤ) ((z₁ + z₂ : ℕ) : ℤ)) : B :=
  if ht : p.2.1 ≤ (z₁ : ℤ) then K₁ (p.1, ⟨p.2.1, ⟨p.2.2.1, ht⟩⟩)
  else K₂ (p.1, ⟨p.2.1 - (z₁ : ℤ),
    ⟨by omega, by have := p.2.2.2; push_cast at this; omega⟩⟩)

private lemma concatDigitalHomotopy_of_ge {A B : Type*} {z₁ z₂ : ℕ}
    {K₁ : A × Set.Icc (0 : ℤ) (z₁ : ℤ) → B} {K₂ : A × Set.Icc (0 : ℤ) (z₂ : ℤ) → B}
    (hmatch : ∀ a, K₁ (a, digitalIntervalEnd z₁) = K₂ (a, digitalIntervalZero z₂))
    (a : A) (t : Set.Icc (0 : ℤ) ((z₁ + z₂ : ℕ) : ℤ)) (ht : (z₁ : ℤ) ≤ t.1) :
    concatDigitalHomotopy K₁ K₂ (a, t) = K₂ (a, ⟨t.1 - (z₁ : ℤ),
      ⟨by omega, by have := t.2.2; push_cast at this; omega⟩⟩) := by
  by_cases hle : t.1 ≤ (z₁ : ℤ)
  · have heq : t.1 = (z₁ : ℤ) := le_antisymm hle ht
    simp only [concatDigitalHomotopy, hle, ↓reduceDIte]
    have ht₁ : (⟨t.1, ⟨t.2.1, hle⟩⟩ : Set.Icc (0 : ℤ) (z₁ : ℤ)) = digitalIntervalEnd z₁ :=
      Subtype.ext heq
    have ht₂ : (⟨t.1 - (z₁ : ℤ),
        ⟨by omega, by have := t.2.2; push_cast at this; omega⟩⟩ :
          Set.Icc (0 : ℤ) (z₂ : ℤ)) = digitalIntervalZero z₂ := Subtype.ext (by simp [heq])
    rw [ht₁, ht₂, hmatch]
  · simp only [concatDigitalHomotopy, hle, ↓reduceDIte]

private lemma digitalContinuous_concatDigitalHomotopy {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {z₁ z₂ : ℕ}
    {K₁ : A × Set.Icc (0 : ℤ) (z₁ : ℤ) → B} {K₂ : A × Set.Icc (0 : ℤ) (z₂ : ℤ) → B}
    (hK₁ : DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z₁ : ℤ)) μ K₁)
    (hK₂ : DigitalContinuous (κ ⊠ digitalIntervalGraph 0 (z₂ : ℤ)) μ K₂)
    (hmatch : ∀ a, K₁ (a, digitalIntervalEnd z₁) = K₂ (a, digitalIntervalZero z₂)) :
    DigitalContinuous (κ ⊠ digitalIntervalGraph 0 ((z₁ + z₂ : ℕ) : ℤ)) μ
      (concatDigitalHomotopy K₁ K₂) := by
  intro p q hpq
  obtain ⟨ha, ht⟩ := strongProd_adjOrEq_iff.mp (Or.inl hpq)
  rw [digitalIntervalGraph_adjOrEq_iff] at ht
  have ht' : -1 ≤ p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 ≤ 1 := abs_le.mp ht
  have hcases : (p.2.1 ≤ (z₁ : ℤ) ∧ q.2.1 ≤ (z₁ : ℤ)) ∨
      ((z₁ : ℤ) ≤ p.2.1 ∧ (z₁ : ℤ) ≤ q.2.1) := by omega
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · simp only [concatDigitalHomotopy, hp, hq, ↓reduceDIte]
    refine (adjOrEq_iff.mp (hK₁.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨ha, ?_⟩))).symm
    rwa [digitalIntervalGraph_adjOrEq_iff]
  · rw [concatDigitalHomotopy_of_ge hmatch p.1 p.2 hp,
        concatDigitalHomotopy_of_ge hmatch q.1 q.2 hq]
    refine (adjOrEq_iff.mp (hK₂.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨ha, ?_⟩))).symm
    rw [digitalIntervalGraph_adjOrEq_iff]
    change |(p.2.1 - (z₁ : ℤ)) - (q.2.1 - (z₁ : ℤ))| ≤ 1
    rwa [sub_sub_sub_cancel_right]

private lemma concatDigitalHomotopy_zero {A B : Type*} {z₁ z₂ : ℕ}
    (K₁ : A × Set.Icc (0 : ℤ) (z₁ : ℤ) → B) (K₂ : A × Set.Icc (0 : ℤ) (z₂ : ℤ) → B) (a : A) :
    concatDigitalHomotopy K₁ K₂ (a, digitalIntervalZero (z₁ + z₂)) =
      K₁ (a, digitalIntervalZero z₁) := by
  have h0 : (digitalIntervalZero (z₁ + z₂) : ℤ) ≤ (z₁ : ℤ) := Nat.cast_nonneg z₁
  simp only [concatDigitalHomotopy, h0, ↓reduceDIte]; rfl

private lemma concatDigitalHomotopy_end {A B : Type*} {z₁ z₂ : ℕ}
    {K₁ : A × Set.Icc (0 : ℤ) (z₁ : ℤ) → B} {K₂ : A × Set.Icc (0 : ℤ) (z₂ : ℤ) → B}
    (hmatch : ∀ a, K₁ (a, digitalIntervalEnd z₁) = K₂ (a, digitalIntervalZero z₂)) (a : A) :
    concatDigitalHomotopy K₁ K₂ (a, digitalIntervalEnd (z₁ + z₂)) =
      K₂ (a, digitalIntervalEnd z₂) := by
  have hz : (z₁ : ℤ) ≤ (digitalIntervalEnd (z₁ + z₂) : ℤ) := by
    simp only [coe_digitalIntervalEnd, Nat.cast_add, le_add_iff_nonneg_right, Nat.cast_nonneg]
  rw [concatDigitalHomotopy_of_ge hmatch a (digitalIntervalEnd (z₁ + z₂)) hz]
  have hend : (⟨(digitalIntervalEnd (z₁ + z₂) : ℤ) - (z₁ : ℤ),
      ⟨by omega, by have := (digitalIntervalEnd (z₁ + z₂)).2.2; push_cast at this; omega⟩⟩ :
        Set.Icc (0 : ℤ) (z₂ : ℤ)) = digitalIntervalEnd z₂ := Subtype.ext (by simp)
  rw [hend]

/-- Interval concatenation of a `z₁`-step digital homotopy from `f` to `g` and a `z₂`-step digital
homotopy from `g` to `h` into a `(z₁ + z₂)`-step digital homotopy from `f` to `h`. -/
theorem DigitalHomotopyIn.trans {f g h : A → B} {z₁ z₂ : ℕ}
    (H₁ : DigitalHomotopyIn κ μ f g z₁) (H₂ : DigitalHomotopyIn κ μ g h z₂) :
    DigitalHomotopyIn κ μ f h (z₁ + z₂) := by
  rcases H₁ with ⟨K₁, hK₁, hK₁0, hK₁z⟩; rcases H₂ with ⟨K₂, hK₂, hK₂0, hK₂z⟩
  have hmatch : ∀ a, K₁ (a, digitalIntervalEnd z₁) = K₂ (a, digitalIntervalZero z₂) := fun a ↦
    (hK₁z a).trans (hK₂0 a).symm
  exact ⟨concatDigitalHomotopy K₁ K₂, digitalContinuous_concatDigitalHomotopy hK₁ hK₂ hmatch,
    fun a ↦ (concatDigitalHomotopy_zero K₁ K₂ a).trans (hK₁0 a),
    fun a ↦ (concatDigitalHomotopy_end hmatch a).trans (hK₂z a)⟩

/-- Transitivity of `DigitalHomotopic`. -/
theorem DigitalHomotopic.trans {f g h : A → B}
    (H₁ : DigitalHomotopic κ μ f g) (H₂ : DigitalHomotopic κ μ g h) :
    DigitalHomotopic κ μ f h :=
  let ⟨z₁, Hz₁⟩ := H₁; let ⟨z₂, Hz₂⟩ := H₂; ⟨z₁ + z₂, Hz₁.trans Hz₂⟩

/-- Left whiskering: post-composition with a digitally continuous map preserves
`DigitalHomotopic`. -/
theorem DigitalHomotopic.comp_left {α : B → C} {h k : A → B}
    (hα : DigitalContinuous μ ν α) (H : DigitalHomotopic κ μ h k) :
    DigitalHomotopic κ ν (α ∘ h) (α ∘ k) :=
  let ⟨z, K, hK, h0, hz⟩ := H
  ⟨z, α ∘ K, hα.comp hK, fun a ↦ congrArg α (h0 a), fun a ↦ congrArg α (hz a)⟩

/-- Right whiskering: pre-composition with a digitally continuous map preserves
`DigitalHomotopic`. -/
theorem DigitalHomotopic.comp_right {h k : A → B} {β : C → A}
    (H : DigitalHomotopic κ μ h k) (hβ : DigitalContinuous ν κ β) :
    DigitalHomotopic ν μ (h ∘ β) (k ∘ β) :=
  let ⟨z, K, hK, h0, hz⟩ := H
  ⟨z, K ∘ Prod.map β id, hK.comp (hβ.prodMap (digitalContinuous_id _)),
    fun c ↦ h0 (β c), fun c ↦ hz (β c)⟩

/-- Horizontal composition of digital homotopies: `α₁ ≃ α₂` and `h₁ ≃ h₂` imply
`α₁ ∘ h₁ ≃ α₂ ∘ h₂`. -/
theorem DigitalHomotopic.comp {α₁ α₂ : B → C} {h₁ h₂ : A → B}
    (Hα : DigitalHomotopic μ ν α₁ α₂) (Hh : DigitalHomotopic κ μ h₁ h₂) :
    DigitalHomotopic κ ν (α₁ ∘ h₁) (α₂ ∘ h₂) :=
  (DigitalHomotopic.comp_left Hα.digitalContinuous_left Hh).trans
    (Hα.comp_right Hh.digitalContinuous_right)

/-- Restriction of `DigitalHomotopic κ μ h k` to an induced subimage `κ.induce S`. -/
theorem DigitalHomotopic.restrict {h k : A → B} (H : DigitalHomotopic κ μ h k) (S : Set A) :
    DigitalHomotopic (κ.induce S) μ (fun x : S ↦ h x.1) (fun x : S ↦ k x.1) :=
  H.comp_right (digitalContinuous_subtypeVal κ S)

/-- Constant maps `Function.const A b₁` and `Function.const A b₂` are digitally
$(\kappa, \mu)$-homotopic whenever `b₁` and `b₂` are reachable in `μ`. -/
theorem digitalHomotopic_const_of_reachable {b₁ b₂ : B} (h : μ.Reachable b₁ b₂) :
    DigitalHomotopic κ μ (Function.const A b₁) (Function.const A b₂) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact DigitalHomotopic.refl (digitalContinuous_const κ μ _)
  | @cons u v _ hadj _ ih =>
    have hstep : DigitalHomotopic κ μ (Function.const A u) (Function.const A v) :=
      ⟨1, fun q ↦ if q.2.1 = 0 then u else v,
        fun _ _ _ ↦ by dsimp only; split_ifs <;> simp [hadj, hadj.symm],
        fun _ ↦ rfl, fun _ ↦ by simp⟩
    exact hstep.trans ih

/-- Into a preconnected target graph `μ`, any two constant maps `Function.const A b₁` and
`Function.const A b₂` are digitally $(\kappa, \mu)$-homotopic. -/
theorem digitalHomotopic_const_of_preconnected {b₁ b₂ : B} (h : μ.Preconnected) :
    DigitalHomotopic κ μ (Function.const A b₁) (Function.const A b₂) :=
  digitalHomotopic_const_of_reachable (h b₁ b₂)

/-- Converse on a nonempty domain: if `Function.const A b₁` and `Function.const A b₂` are
digitally $(\kappa, \mu)$-homotopic and `Nonempty A`, then `μ.Reachable b₁ b₂`. -/
theorem DigitalHomotopic.reachable_of_const [Nonempty A] {b₁ b₂ : B}
    (H : DigitalHomotopic κ μ (Function.const A b₁) (Function.const A b₂)) :
    μ.Reachable b₁ b₂ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; rcases H with ⟨z, K, hK, h0, hz⟩
  simpa only [h0 a₀, hz a₀, Function.const_apply] using
    (digitalContinuous_slice_right hK a₀).reachable
      (preconnected_digitalIntervalGraph 0 (z : ℤ) (digitalIntervalZero z) (digitalIntervalEnd z))

/-- On an empty domain `A`, any two functions `h, k : A → B` are digitally
$(\kappa, \mu)$-homotopic in `0` steps. -/
theorem digitalHomotopic_of_isEmpty [IsEmpty A] {h k : A → B} : DigitalHomotopic κ μ h k :=
  ⟨0, isEmptyElim ∘ Prod.fst, fun p ↦ isEmptyElim p.1, isEmptyElim, isEmptyElim⟩

end DigitalHomotopyCalculus

section DigitalHomotopyProductsAndDominance

/-- Pairing `(f₁, f₂) ≃ (g₁, g₂)` into `μ₁ ⊠ μ₂` from componentwise digital homotopies. -/
theorem DigitalHomotopic.prodMk {A B₁ B₂ : Type*} {κ : SimpleGraph A} {μ₁ : SimpleGraph B₁}
    {μ₂ : SimpleGraph B₂} {f₁ g₁ : A → B₁} {f₂ g₂ : A → B₂}
    (H₁ : DigitalHomotopic κ μ₁ f₁ g₁) (H₂ : DigitalHomotopic κ μ₂ f₂ g₂) :
    DigitalHomotopic κ (μ₁ ⊠ μ₂) (fun a ↦ (f₁ a, f₂ a)) (fun a ↦ (g₁ a, g₂ a)) := by
  rcases H₁ with ⟨z₁, Hz₁⟩; rcases H₂ with ⟨z₂, Hz₂⟩
  obtain ⟨K₁, hK₁, hK₁0, hK₁z⟩ := Hz₁.mono_steps (le_max_left z₁ z₂)
  obtain ⟨K₂, hK₂, hK₂0, hK₂z⟩ := Hz₂.mono_steps (le_max_right z₁ z₂)
  exact ⟨max z₁ z₂, fun p ↦ (K₁ p, K₂ p), hK₁.prodMk hK₂,
    fun a ↦ Prod.ext (hK₁0 a) (hK₂0 a), fun a ↦ Prod.ext (hK₁z a) (hK₂z a)⟩

/-- Strong-product functoriality `Prod.map f₁ f₂ ≃ Prod.map g₁ g₂` of digital homotopy. -/
theorem DigitalHomotopic.prodMap {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    {f₁ g₁ : A₁ → B₁} {f₂ g₂ : A₂ → B₂}
    (H₁ : DigitalHomotopic κ₁ μ₁ f₁ g₁) (H₂ : DigitalHomotopic κ₂ μ₂ f₂ g₂) :
    DigitalHomotopic (κ₁ ⊠ κ₂) (μ₁ ⊠ μ₂) (Prod.map f₁ f₂) (Prod.map g₁ g₂) :=
  (H₁.comp_right (digitalContinuous_fst κ₁ κ₂)).prodMk
    (H₂.comp_right (digitalContinuous_snd κ₁ κ₂))

/-- Indexed tuple digital homotopy into `strongPi G` over a finite index type `ι`. -/
theorem DigitalHomotopic.piMk {A ι : Type*} [Finite ι] {V : ι → Type*} {κ : SimpleGraph A}
    {G : (i : ι) → SimpleGraph (V i)} {f g : (i : ι) → A → V i}
    (H : ∀ i, DigitalHomotopic κ (G i) (f i) (g i)) :
    DigitalHomotopic κ (strongPi G) (fun a i ↦ f i a) (fun a i ↦ g i a) := by
  cases nonempty_fintype ι; choose z hz using H
  let Z : ℕ := Finset.univ.sup z
  have hzZ (i : ι) : DigitalHomotopyIn κ (G i) (f i) (g i) Z :=
    (hz i).mono_steps (Finset.le_sup (Finset.mem_univ i))
  choose K hK hK0 hKZ using hzZ
  exact ⟨Z, fun p i ↦ K i p, digitalContinuous_piMk hK,
    fun a ↦ funext fun i ↦ hK0 i a, fun a ↦ funext fun i ↦ hKZ i a⟩

/-- Coordinatewise digital homotopy between indexed strong products `strongPi G₁` and
`strongPi G₂` over a finite index type `ι`. -/
theorem DigitalHomotopic.piMap {ι : Type*} [Finite ι] {V₁ V₂ : ι → Type*}
    {G₁ : (i : ι) → SimpleGraph (V₁ i)} {G₂ : (i : ι) → SimpleGraph (V₂ i)}
    {f g : (i : ι) → V₁ i → V₂ i}
    (H : ∀ i, DigitalHomotopic (G₁ i) (G₂ i) (f i) (g i)) :
    DigitalHomotopic (strongPi G₁) (strongPi G₂)
      (fun x i ↦ f i (x i)) (fun x i ↦ g i (x i)) :=
  DigitalHomotopic.piMk fun i ↦ (H i).comp_right (digitalContinuous_piEval G₁ i)

/-- Post-weakening of codomain adjacency in `DigitalHomotopic` under `DigitalDominates μ₁ μ₂`. -/
theorem DigitalHomotopic.of_digitalDominates_right {A B : Type*} {κ : SimpleGraph A}
    {μ₁ μ₂ : SimpleGraph B} {h k : A → B}
    (H : DigitalHomotopic κ μ₁ h k) (hdom : DigitalDominates μ₁ μ₂) :
    DigitalHomotopic κ μ₂ h k :=
  let ⟨z, K, hK, h0, hz⟩ := H; ⟨z, K, digitalContinuous_of_digitalDominates_right hdom hK, h0, hz⟩

/-- Pre-strengthening of domain adjacency in `DigitalHomotopic` under `DigitalDominates κ₂ κ₁`. -/
theorem DigitalHomotopic.of_digitalDominates_left {A B : Type*} {κ₁ κ₂ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B}
    (H : DigitalHomotopic κ₁ μ h k) (hdom : DigitalDominates κ₂ κ₁) :
    DigitalHomotopic κ₂ μ h k :=
  let ⟨z, K, hK, h0, hz⟩ := H
  ⟨z, K, hK.mono_dom fun _ _ h ↦ strongProd_adj.mpr
    ⟨(strongProd_adj.mp h).1, (strongProd_adj.mp h).2.1.imp_right fun ha ↦ hdom ha,
      (strongProd_adj.mp h).2.2⟩, h0, hz⟩

end DigitalHomotopyProductsAndDominance

/-! ### 3. Path-Space Currying Bridge -/

section PathSpaceBridge

/-- Endpoint evaluation `ϑ ↦ (ϑ(0), ϑ(z))` on `DigitalContinuousMap (digitalIntervalGraph 0 (z :
ℤ)) μ`. -/
def digitalPathEndpoints {B : Type*} (μ : SimpleGraph B) (z : ℕ)
    (ϑ : DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ) : B × B :=
  (ϑ (digitalIntervalZero z), ϑ (digitalIntervalEnd z))

/-- Definitional unfolding of `SimpleGraph.digitalPathEndpoints`. -/
theorem digitalPathEndpoints_def {B : Type*} (μ : SimpleGraph B) (z : ℕ) :
    digitalPathEndpoints μ z =
      fun ϑ ↦ (ϑ (digitalIntervalZero z), ϑ (digitalIntervalEnd z)) := rfl

@[simp, grind =] theorem digitalPathEndpoints_apply {B : Type*} (μ : SimpleGraph B) (z : ℕ)
    (ϑ : DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ) :
    digitalPathEndpoints μ z ϑ = (ϑ (digitalIntervalZero z), ϑ (digitalIntervalEnd z)) := rfl

/-- Endpoint evaluation `digitalPathEndpoints μ z` is digitally continuous from
`digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) μ` to `μ ⊠ μ`. -/
theorem digitalContinuous_digitalPathEndpoints {B : Type*} (μ : SimpleGraph B) (z : ℕ) :
    DigitalContinuous (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) μ) (μ ⊠ μ)
      (digitalPathEndpoints μ z) :=
  (digitalContinuous_fnEvalAt _ μ (digitalIntervalZero z)).prodMk
    (digitalContinuous_fnEvalAt _ μ (digitalIntervalEnd z))

/-- Mixed map-path endpoint evaluation `ϑ ↦ (ϑ(0), h(ϑ(z)))` associated to `h : E → B` on
`DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ`. -/
def digitalMapPathEndpoints {E B : Type*} (κ : SimpleGraph E) (h : E → B) (z : ℕ)
    (ϑ : DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ) : E × B :=
  (ϑ (digitalIntervalZero z), h (ϑ (digitalIntervalEnd z)))

/-- Definitional unfolding of `SimpleGraph.digitalMapPathEndpoints`. -/
theorem digitalMapPathEndpoints_def {E B : Type*} (κ : SimpleGraph E) (h : E → B) (z : ℕ) :
    digitalMapPathEndpoints κ h z =
      fun ϑ ↦ (ϑ (digitalIntervalZero z), h (ϑ (digitalIntervalEnd z))) := rfl

@[simp, grind =] theorem digitalMapPathEndpoints_apply {E B : Type*} (κ : SimpleGraph E)
    (h : E → B) (z : ℕ) (ϑ : DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ) :
    digitalMapPathEndpoints κ h z ϑ =
      (ϑ (digitalIntervalZero z), h (ϑ (digitalIntervalEnd z))) := rfl

/-- When `h : E → B` is digitally $(\kappa, \mu)$-continuous, `digitalMapPathEndpoints κ h z` is
digitally continuous from `digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ` to `κ ⊠ μ`. -/
theorem digitalContinuous_digitalMapPathEndpoints {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hh : DigitalContinuous κ μ h) (z : ℕ) :
    DigitalContinuous (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) (κ ⊠ μ)
      (digitalMapPathEndpoints κ h z) :=
  ((digitalContinuous_id κ).prodMap hh).comp (digitalContinuous_digitalPathEndpoints κ z)

/-- **Path-space currying characterization of `z`-step digital homotopy**: a `z`-step digital
$(\kappa, \mu)$-homotopy from `h` to `k` is equivalent to a digitally continuous map
`s : A → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ` with endpoints `(h a,
k a)` for all `a`. -/
theorem digitalHomotopyIn_iff_exists_pathMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} {z : ℕ} :
    DigitalHomotopyIn κ μ h k z ↔
      ∃ s : A → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ,
        DigitalContinuous κ (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) μ) s ∧
          ∀ a, digitalPathEndpoints μ z (s a) = (h a, k a) :=
  ⟨fun ⟨K, hK, h0, hz⟩ ↦
    let Km : DigitalContinuousMap (κ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ := ⟨K, hK⟩
    ⟨DigitalContinuousMap.curry Km, (DigitalContinuousMap.curry Km).digitalContinuous,
      fun a ↦ Prod.ext (h0 a) (hz a)⟩,
   fun ⟨s, hs, hend⟩ ↦
    let sm : DigitalContinuousMap κ (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) μ) := ⟨s, hs⟩
    ⟨DigitalContinuousMap.uncurry sm, (DigitalContinuousMap.uncurry sm).digitalContinuous,
      fun a ↦ congrArg Prod.fst (hend a), fun a ↦ congrArg Prod.snd (hend a)⟩⟩

/-- Any digitally continuous path-space map `s : A → DigitalContinuousMap (digitalIntervalGraph 0
(z : ℤ)) μ`
witnesses a digital $(\kappa, \mu)$-homotopy between its `0`- and `z`-endpoint evaluations. -/
theorem digitalHomotopic_endpoints_of_pathMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {z : ℕ} {s : A → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ}
    (hs : DigitalContinuous κ (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) μ) s) :
    DigitalHomotopic κ μ
      (fun a ↦ (s a) (digitalIntervalZero z)) (fun a ↦ (s a) (digitalIntervalEnd z)) :=
  ⟨z, digitalHomotopyIn_iff_exists_pathMap.mpr ⟨s, hs, fun _ ↦ rfl⟩⟩

/-- The constant `0`-step path `t ↦ b` in `(B, μ)` on `[0, 0]_ℤ`. -/
def digitalConstPathZero {B : Type*} (μ : SimpleGraph B) (b : B) :
    DigitalContinuousMap (digitalIntervalGraph 0 0) μ :=
  DigitalContinuousMap.const (digitalIntervalGraph 0 0) μ b

/-- Definitional unfolding of `SimpleGraph.digitalConstPathZero`. -/
theorem digitalConstPathZero_def {B : Type*} (μ : SimpleGraph B) (b : B) :
    digitalConstPathZero μ b = DigitalContinuousMap.const (digitalIntervalGraph 0 0) μ b := rfl

@[simp, grind =] theorem digitalConstPathZero_apply {B : Type*} (μ : SimpleGraph B) (b : B)
    (t : Set.Icc (0 : ℤ) 0) : digitalConstPathZero μ b t = b := rfl

/-- The constant-path embedding `digitalConstPathZero μ` is digitally continuous from `μ` into
`digitalFnGraph (digitalIntervalGraph 0 0) μ`. -/
theorem digitalContinuous_digitalConstPathZero {B : Type*} (μ : SimpleGraph B) :
    DigitalContinuous μ (digitalFnGraph (digitalIntervalGraph 0 0) μ) (digitalConstPathZero μ) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ hadj ↦
    digitalFnGraph_adjOrEq_iff.mpr fun _ _ _ ↦ Or.inl hadj

@[simp high, grind =] theorem digitalPathEndpoints_digitalConstPathZero {B : Type*}
    (μ : SimpleGraph B) (b : B) :
    digitalPathEndpoints μ 0 (digitalConstPathZero μ b) = (b, b) := rfl

end PathSpaceBridge

/-! ### 4. Nullhomotopy, Contractibility, and Digital Homotopy Equivalences -/

section NullhomotopyAndContractibleDefs

/-- A map `h : A → B` is digitally $(\kappa, \mu)$-nullhomotopic if it is digitally
$(\kappa, \mu)$-homotopic to `Function.const A c` for some `c : B`. -/
def DigitalNullhomotopic {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : Prop :=
  ∃ c : B, DigitalHomotopic κ μ h (Function.const A c)

/-- Definitional unfolding of `SimpleGraph.DigitalNullhomotopic`. -/
theorem digitalNullhomotopic_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) :
    DigitalNullhomotopic κ μ h = (∃ c : B, DigitalHomotopic κ μ h (Function.const A c)) := rfl

@[simp, grind =] theorem digitalNullhomotopic_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} :
    DigitalNullhomotopic κ μ h ↔ ∃ c : B, DigitalHomotopic κ μ h (Function.const A c) := Iff.rfl

/-- Every constant map `Function.const A c` is digitally $(\kappa, \mu)$-nullhomotopic. -/
theorem digitalNullhomotopic_const {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (c : B) : DigitalNullhomotopic κ μ (Function.const A c) :=
  ⟨c, DigitalHomotopic.refl (digitalContinuous_const κ μ c)⟩

/-- A digital image `(A, κ)` is digitally contractible if its identity map `id : A → A` is
digitally $(\kappa, \kappa)$-nullhomotopic. -/
def DigitalContractible {A : Type*} (κ : SimpleGraph A) : Prop := DigitalNullhomotopic κ κ id

/-- Definitional unfolding of `SimpleGraph.DigitalContractible`. -/
theorem digitalContractible_def {A : Type*} (κ : SimpleGraph A) :
    DigitalContractible κ = DigitalNullhomotopic κ κ id := rfl

@[simp, grind =] theorem digitalContractible_iff {A : Type*} {κ : SimpleGraph A} :
    DigitalContractible κ ↔ DigitalNullhomotopic κ κ id := Iff.rfl

end NullhomotopyAndContractibleDefs

section NullhomotopyAndContractibleCalculus

variable {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C}

/-- Every digitally $(\kappa, \mu)$-nullhomotopic map is digitally $(\kappa, \mu)$-continuous. -/
theorem DigitalNullhomotopic.digitalContinuous {h : A → B} (H : DigitalNullhomotopic κ μ h) :
    DigitalContinuous κ μ h := let ⟨_, Hc⟩ := H; Hc.digitalContinuous_left

/-- Post-composition with a digitally continuous map preserves `DigitalNullhomotopic`. -/
theorem DigitalNullhomotopic.comp_left {α : B → C} {h : A → B}
    (hα : DigitalContinuous μ ν α) (H : DigitalNullhomotopic κ μ h) :
    DigitalNullhomotopic κ ν (α ∘ h) :=
  let ⟨c, Hc⟩ := H; ⟨α c, DigitalHomotopic.comp_left hα Hc⟩

/-- Pre-composition with a digitally continuous map preserves `DigitalNullhomotopic`. -/
theorem DigitalNullhomotopic.comp_right {h : A → B} {β : C → A}
    (H : DigitalNullhomotopic κ μ h) (hβ : DigitalContinuous ν κ β) :
    DigitalNullhomotopic ν μ (h ∘ β) :=
  let ⟨c, Hc⟩ := H; ⟨c, Hc.comp_right hβ⟩

/-- Any two digitally $(\kappa, \mu)$-nullhomotopic maps into a preconnected target `μ` are
digitally $(\kappa, \mu)$-homotopic. -/
theorem DigitalNullhomotopic.digitalHomotopic_of_preconnected {h k : A → B}
    (hconn : μ.Preconnected) (hh : DigitalNullhomotopic κ μ h)
    (hk : DigitalNullhomotopic κ μ k) : DigitalHomotopic κ μ h k :=
  let ⟨_, hc₁⟩ := hh; let ⟨_, hc₂⟩ := hk
  (hc₁.trans (digitalHomotopic_const_of_preconnected hconn)).trans hc₂.symm

/-- Every digitally contractible digital image has a nonempty underlying vertex type. -/
theorem DigitalContractible.nonempty (h : DigitalContractible κ) : Nonempty A :=
  let ⟨c, _⟩ := h; ⟨c⟩

/-- Every digitally contractible digital image `(A, κ)` is preconnected: a contraction
`K : id ≃ const c` joins `a₁ = K(a₁, 0)` to `c = K(a₁, z) = K(a₂, z)` and back to
`a₂ = K(a₂, 0)`. -/
theorem DigitalContractible.preconnected (h : DigitalContractible κ) : κ.Preconnected := by
  rcases h with ⟨c, z, K, hK, h0, hz⟩
  intro a₁ a₂
  have htrack (a : A) : κ.Reachable a c := by
    simpa only [h0 a, hz a, id_eq, Function.const_apply] using
      (digitalContinuous_slice_right hK a).reachable
        (preconnected_digitalIntervalGraph 0 (z : ℤ) (digitalIntervalZero z) (digitalIntervalEnd z))
  exact (htrack a₁).trans (htrack a₂).symm

/-- Every digitally contractible digital image `(A, κ)` is connected. -/
theorem DigitalContractible.connected (h : DigitalContractible κ) : κ.Connected where
  preconnected := h.preconnected
  nonempty := h.nonempty

/-- Every digitally continuous map out of a digitally contractible domain `(A, κ)` is digitally
nullhomotopic. -/
theorem DigitalContractible.digitalNullhomotopic_of_domain {h : A → B}
    (hcontr : DigitalContractible κ) (hh : DigitalContinuous κ μ h) :
    DigitalNullhomotopic κ μ h := DigitalNullhomotopic.comp_left hh hcontr

/-- Every digitally continuous map into a digitally contractible codomain `(B, μ)` is digitally
nullhomotopic. -/
theorem DigitalContractible.digitalNullhomotopic_of_codomain {h : A → B}
    (hcontr : DigitalContractible μ) (hh : DigitalContinuous κ μ h) :
    DigitalNullhomotopic κ μ h := hcontr.comp_right hh

end NullhomotopyAndContractibleCalculus

section HomotopyEquivalences

/-- Bundled digital $(\kappa, \mu)$-homotopy equivalence between `(A, κ)` and `(B, μ)`. -/
@[ext] structure DigitalHomotopyEquiv {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) where
  /-- Forward digitally continuous map. -/
  toFun : A → B
  /-- Homotopy-inverse digitally continuous map. -/
  invFun : B → A
  /-- Digital continuity of `toFun` from `κ` to `μ`. -/
  digitalContinuous_toFun : DigitalContinuous κ μ toFun
  /-- Digital continuity of `invFun` from `μ` to `κ`. -/
  digitalContinuous_invFun : DigitalContinuous μ κ invFun
  /-- `invFun ∘ toFun` is digitally $(\kappa, \kappa)$-homotopic to `id`. -/
  left_inv : DigitalHomotopic κ κ (invFun ∘ toFun) id
  /-- `toFun ∘ invFun` is digitally $(\mu, \mu)$-homotopic to `id`. -/
  right_inv : DigitalHomotopic μ μ (toFun ∘ invFun) id

/-- Identity digital homotopy equivalence on `(A, κ)`. -/
@[simps] def DigitalHomotopyEquiv.refl {A : Type*} (κ : SimpleGraph A) :
    DigitalHomotopyEquiv κ κ :=
  ⟨id, id, digitalContinuous_id κ, digitalContinuous_id κ,
    DigitalHomotopic.refl (digitalContinuous_id κ), DigitalHomotopic.refl (digitalContinuous_id κ)⟩

/-- Symmetry (homotopy inverse) of a `DigitalHomotopyEquiv`. -/
@[simps] def DigitalHomotopyEquiv.symm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : DigitalHomotopyEquiv κ μ) : DigitalHomotopyEquiv μ κ :=
  ⟨e.invFun, e.toFun, e.digitalContinuous_invFun, e.digitalContinuous_toFun,
    e.right_inv, e.left_inv⟩

/-- Composition of digital homotopy equivalences. -/
@[simps] def DigitalHomotopyEquiv.trans {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} (e₁ : DigitalHomotopyEquiv κ μ) (e₂ : DigitalHomotopyEquiv μ ν) :
    DigitalHomotopyEquiv κ ν where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  digitalContinuous_toFun := e₂.digitalContinuous_toFun.comp e₁.digitalContinuous_toFun
  digitalContinuous_invFun := e₁.digitalContinuous_invFun.comp e₂.digitalContinuous_invFun
  left_inv := (DigitalHomotopic.comp_left e₁.digitalContinuous_invFun
    (e₂.left_inv.comp_right e₁.digitalContinuous_toFun)).trans e₁.left_inv
  right_inv := (DigitalHomotopic.comp_left e₂.digitalContinuous_toFun
    (e₁.right_inv.comp_right e₂.digitalContinuous_invFun)).trans e₂.right_inv

/-- Every digital isomorphism `DigitalIso κ μ` induces a `DigitalHomotopyEquiv κ μ`. -/
@[simps] def DigitalHomotopyEquiv.ofDigitalIso {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) : DigitalHomotopyEquiv κ μ :=
  ⟨e, e.symm, e.digitalContinuous_toFun, e.digitalContinuous_invFun,
    DigitalHomotopic.of_eq (e.digitalContinuous_invFun.comp e.digitalContinuous_toFun)
      (funext e.symm_apply_apply),
    DigitalHomotopic.of_eq (e.digitalContinuous_toFun.comp e.digitalContinuous_invFun)
      (funext e.apply_symm_apply)⟩

/-- Every graph isomorphism `κ ≃g μ` induces a `DigitalHomotopyEquiv κ μ`. -/
@[simps!] def DigitalHomotopyEquiv.ofIso {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : κ ≃g μ) : DigitalHomotopyEquiv κ μ :=
  DigitalHomotopyEquiv.ofDigitalIso ((DigitalIso.equivIso κ μ).symm e)

/-- Strong-product congruence for `DigitalHomotopyEquiv`. -/
@[simps] def DigitalHomotopyEquiv.prodCongr {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (e₁ : DigitalHomotopyEquiv κ₁ μ₁) (e₂ : DigitalHomotopyEquiv κ₂ μ₂) :
    DigitalHomotopyEquiv (κ₁ ⊠ κ₂) (μ₁ ⊠ μ₂) where
  toFun := Prod.map e₁.toFun e₂.toFun
  invFun := Prod.map e₁.invFun e₂.invFun
  digitalContinuous_toFun := e₁.digitalContinuous_toFun.prodMap e₂.digitalContinuous_toFun
  digitalContinuous_invFun := e₁.digitalContinuous_invFun.prodMap e₂.digitalContinuous_invFun
  left_inv := by simpa only [Prod.map_comp_map, Prod.map_id] using e₁.left_inv.prodMap e₂.left_inv
  right_inv := by
    simpa only [Prod.map_comp_map, Prod.map_id] using e₁.right_inv.prodMap e₂.right_inv

/-- Indexed strong-product congruence for `DigitalHomotopyEquiv` over a finite index type `ι`. -/
@[simps] def DigitalHomotopyEquiv.piCongr {ι : Type*} [Finite ι] {V W : ι → Type*}
    {G : (i : ι) → SimpleGraph (V i)} {H : (i : ι) → SimpleGraph (W i)}
    (e : ∀ i, DigitalHomotopyEquiv (G i) (H i)) :
    DigitalHomotopyEquiv (strongPi G) (strongPi H) :=
  ⟨fun x i ↦ (e i).toFun (x i), fun y i ↦ (e i).invFun (y i),
    digitalContinuous_piMap fun i ↦ (e i).digitalContinuous_toFun,
    digitalContinuous_piMap fun i ↦ (e i).digitalContinuous_invFun,
    DigitalHomotopic.piMap fun i ↦ (e i).left_inv,
    DigitalHomotopic.piMap fun i ↦ (e i).right_inv⟩

private lemma digitalContractible_of_digitalHomotopyEquiv {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) (h : DigitalContractible κ) :
    DigitalContractible μ :=
  let ⟨c, hc⟩ := h
  ⟨e.toFun c, e.right_inv.symm.trans <|
    (DigitalHomotopic.comp_left e.digitalContinuous_toFun hc).comp_right e.digitalContinuous_invFun⟩

/-- Digital contractibility is invariant under digital homotopy equivalence. -/
theorem DigitalHomotopyEquiv.digitalContractible_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) :
    DigitalContractible κ ↔ DigitalContractible μ :=
  ⟨digitalContractible_of_digitalHomotopyEquiv e,
    digitalContractible_of_digitalHomotopyEquiv e.symm⟩

/-- Digital fiber homotopy in `z` steps from `f` to `g` over projections `h : A → C` and
`k : B → C`: existence of a digitally continuous map `K : A × [0, z]_ℤ → B` with initial slice
`f`, terminal slice `g`, and `k (K (a, t)) = h a` for all `a` and `t`. -/
def DigitalFiberHomotopyIn {A B C : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B)
    (h : A → C) (k : B → C) (f g : A → B) (z : ℕ) : Prop :=
  ∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
    DigitalContinuous (κ₁ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ₂ K ∧
      (∀ a, K (a, digitalIntervalZero z) = f a) ∧
      (∀ a, K (a, digitalIntervalEnd z) = g a) ∧
      (∀ a t, k (K (a, t)) = h a)

/-- Definitional unfolding of `SimpleGraph.Digital.DigitalFiberHomotopyIn`. -/
theorem digitalFiberHomotopyIn_def {A B C : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B)
    (h : A → C) (k : B → C) (f g : A → B) (z : ℕ) :
    DigitalFiberHomotopyIn κ₁ κ₂ h k f g z =
      (∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
        DigitalContinuous (κ₁ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ₂ K ∧
          (∀ a, K (a, digitalIntervalZero z) = f a) ∧
          (∀ a, K (a, digitalIntervalEnd z) = g a) ∧
          (∀ a t, k (K (a, t)) = h a)) := rfl

@[simp, grind =] theorem digitalFiberHomotopyIn_iff {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B} {z : ℕ} :
    DigitalFiberHomotopyIn κ₁ κ₂ h k f g z ↔
      ∃ K : A × Set.Icc (0 : ℤ) (z : ℤ) → B,
        DigitalContinuous (κ₁ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ₂ K ∧
          (∀ a, K (a, digitalIntervalZero z) = f a) ∧
          (∀ a, K (a, digitalIntervalEnd z) = g a) ∧
          (∀ a t, k (K (a, t)) = h a) := Iff.rfl

/-- Two fiberwise maps `f, g : A → B` over `h : A → C` and `k : B → C` are digitally fiber
homotopic if there exists a `z`-step digital fiber homotopy from `f` to `g` for some `z : ℕ`. -/
def DigitalFiberHomotopic {A B C : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B)
    (h : A → C) (k : B → C) (f g : A → B) : Prop :=
  ∃ z : ℕ, DigitalFiberHomotopyIn κ₁ κ₂ h k f g z

/-- Definitional unfolding of `SimpleGraph.Digital.DigitalFiberHomotopic`. -/
theorem digitalFiberHomotopic_def {A B C : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B)
    (h : A → C) (k : B → C) (f g : A → B) :
    DigitalFiberHomotopic κ₁ κ₂ h k f g =
      (∃ z : ℕ, DigitalFiberHomotopyIn κ₁ κ₂ h k f g z) := rfl

@[simp, grind =] theorem digitalFiberHomotopic_iff {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B} :
    DigitalFiberHomotopic κ₁ κ₂ h k f g ↔
      ∃ z : ℕ, DigitalFiberHomotopyIn κ₁ κ₂ h k f g z := Iff.rfl

/-- Forgetting the fiber condition turns a `z`-step digital fiber homotopy into a `z`-step
`DigitalHomotopyIn`. -/
theorem DigitalFiberHomotopyIn.toDigitalHomotopyIn {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B} {z : ℕ}
    (H : DigitalFiberHomotopyIn κ₁ κ₂ h k f g z) : DigitalHomotopyIn κ₁ κ₂ f g z :=
  let ⟨K, hK, h0, hz, _⟩ := H; ⟨K, hK, h0, hz⟩

/-- Forgetting the fiber condition turns `DigitalFiberHomotopic` into `DigitalHomotopic`. -/
theorem DigitalFiberHomotopic.toDigitalHomotopic {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) : DigitalHomotopic κ₁ κ₂ f g :=
  let ⟨z, Hz⟩ := H; ⟨z, Hz.toDigitalHomotopyIn⟩

/-- The initial map of a digital fiber homotopy is digitally continuous. -/
theorem DigitalFiberHomotopic.digitalContinuous_left {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) : DigitalContinuous κ₁ κ₂ f :=
  H.toDigitalHomotopic.digitalContinuous_left

/-- The terminal map of a digital fiber homotopy is digitally continuous. -/
theorem DigitalFiberHomotopic.digitalContinuous_right {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) : DigitalContinuous κ₁ κ₂ g :=
  H.toDigitalHomotopic.digitalContinuous_right

/-- The initial map of a digital fiber homotopy over `h` and `k` satisfies `k ∘ f = h`. -/
theorem DigitalFiberHomotopic.comp_left_eq {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) : k ∘ f = h := by
  rcases H with ⟨z, K, _, h0, _, hfib⟩
  funext a; simpa only [Function.comp_apply, ← h0 a] using hfib a (digitalIntervalZero z)

/-- The terminal map of a digital fiber homotopy over `h` and `k` satisfies `k ∘ g = h`. -/
theorem DigitalFiberHomotopic.comp_right_eq {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) : k ∘ g = h := by
  rcases H with ⟨z, K, _, _, hz, hfib⟩
  funext a; simpa only [Function.comp_apply, ← hz a] using hfib a (digitalIntervalEnd z)

/-- Stationary step padding for `DigitalFiberHomotopyIn`. -/
theorem DigitalFiberHomotopyIn.mono_steps {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B} {z₁ z₂ : ℕ}
    (H : DigitalFiberHomotopyIn κ₁ κ₂ h k f g z₁) (hz : z₁ ≤ z₂) :
    DigitalFiberHomotopyIn κ₁ κ₂ h k f g z₂ := by
  rcases H with ⟨K, hK, h0, h1, hfib⟩
  refine ⟨fun p ↦ K (p.1, clampDigitalInterval z₁ z₂ p.2),
    hK.comp ((digitalContinuous_id κ₁).prodMap (digitalContinuous_clampDigitalInterval z₁ z₂)),
    fun a ↦ ?_, fun a ↦ ?_, fun a t ↦ hfib a (clampDigitalInterval z₁ z₂ t)⟩
  · have heq : clampDigitalInterval z₁ z₂ (digitalIntervalZero z₂) = digitalIntervalZero z₁ :=
      Subtype.ext (min_eq_left (Nat.cast_nonneg z₁))
    dsimp only; rw [heq, h0]
  · have heq : clampDigitalInterval z₁ z₂ (digitalIntervalEnd z₂) = digitalIntervalEnd z₁ :=
      Subtype.ext (min_eq_right (Nat.cast_le.mpr hz))
    dsimp only; rw [heq, h1]

/-- Equal digitally continuous fiberwise maps are digitally fiber homotopic in `0` steps. -/
theorem DigitalFiberHomotopyIn.zero_of_eq {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (hf : DigitalContinuous κ₁ κ₂ f) (hcomm : k ∘ f = h) (heq : f = g) :
    DigitalFiberHomotopyIn κ₁ κ₂ h k f g 0 := by
  subst heq
  exact ⟨f ∘ Prod.fst, hf.comp (digitalContinuous_fst κ₁ _), fun _ ↦ rfl, fun _ ↦ rfl,
    fun a _ ↦ congrFun hcomm a⟩

/-- Reflexivity of `DigitalFiberHomotopic` on digitally continuous fiberwise maps. -/
theorem DigitalFiberHomotopic.refl {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f : A → B} (hf : DigitalContinuous κ₁ κ₂ f) (hcomm : k ∘ f = h) :
    DigitalFiberHomotopic κ₁ κ₂ h k f f :=
  ⟨0, DigitalFiberHomotopyIn.zero_of_eq hf hcomm rfl⟩

/-- Equal digitally continuous fiberwise maps are digitally fiber homotopic. -/
theorem DigitalFiberHomotopic.of_eq {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f g : A → B} (hf : DigitalContinuous κ₁ κ₂ f)
    (hcomm : k ∘ f = h) (heq : f = g) : DigitalFiberHomotopic κ₁ κ₂ h k f g :=
  ⟨0, DigitalFiberHomotopyIn.zero_of_eq hf hcomm heq⟩

/-- Time reversal turns a `z`-step digital fiber homotopy from `f` to `g` into one from `g` to
`f`. -/
theorem DigitalFiberHomotopyIn.symm {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f g : A → B} {z : ℕ}
    (H : DigitalFiberHomotopyIn κ₁ κ₂ h k f g z) :
    DigitalFiberHomotopyIn κ₁ κ₂ h k g f z := by
  rcases H with ⟨K, hK, h0, hz, hfib⟩
  refine ⟨fun p ↦ K (p.1, revDigitalInterval z p.2),
    hK.comp ((digitalContinuous_id κ₁).prodMap (digitalContinuous_revDigitalInterval z)),
    fun a ↦ ?_, fun a ↦ ?_, fun a t ↦ hfib a (revDigitalInterval z t)⟩
  · have heq : revDigitalInterval z (digitalIntervalZero z) = digitalIntervalEnd z :=
      Subtype.ext (sub_zero (z : ℤ))
    dsimp only; rw [heq, hz]
  · have heq : revDigitalInterval z (digitalIntervalEnd z) = digitalIntervalZero z :=
      Subtype.ext (sub_self (z : ℤ))
    dsimp only; rw [heq, h0]

/-- Symmetry of `DigitalFiberHomotopic`. -/
theorem DigitalFiberHomotopic.symm {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f g : A → B} (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) :
    DigitalFiberHomotopic κ₁ κ₂ h k g f :=
  let ⟨z, Hz⟩ := H; ⟨z, Hz.symm⟩

/-- Symmetry equivalence for `DigitalFiberHomotopic`. -/
theorem digitalFiberHomotopic_comm {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f g : A → B} :
    DigitalFiberHomotopic κ₁ κ₂ h k f g ↔ DigitalFiberHomotopic κ₁ κ₂ h k g f :=
  ⟨DigitalFiberHomotopic.symm, DigitalFiberHomotopic.symm⟩

/-- Interval concatenation for `DigitalFiberHomotopyIn`. -/
theorem DigitalFiberHomotopyIn.trans {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f₁ f₂ f₃ : A → B} {z₁ z₂ : ℕ}
    (H₁ : DigitalFiberHomotopyIn κ₁ κ₂ h k f₁ f₂ z₁)
    (H₂ : DigitalFiberHomotopyIn κ₁ κ₂ h k f₂ f₃ z₂) :
    DigitalFiberHomotopyIn κ₁ κ₂ h k f₁ f₃ (z₁ + z₂) := by
  rcases H₁ with ⟨K₁, hK₁, hK₁0, hK₁z, hK₁f⟩
  rcases H₂ with ⟨K₂, hK₂, hK₂0, hK₂z, hK₂f⟩
  have hmatch : ∀ a, K₁ (a, digitalIntervalEnd z₁) = K₂ (a, digitalIntervalZero z₂) := fun a ↦
    (hK₁z a).trans (hK₂0 a).symm
  refine ⟨concatDigitalHomotopy K₁ K₂, digitalContinuous_concatDigitalHomotopy hK₁ hK₂ hmatch,
    fun a ↦ (concatDigitalHomotopy_zero K₁ K₂ a).trans (hK₁0 a),
    fun a ↦ (concatDigitalHomotopy_end hmatch a).trans (hK₂z a), fun a t ↦ ?_⟩
  dsimp only [concatDigitalHomotopy]
  split_ifs
  · exact hK₁f a _
  · exact hK₂f a _

/-- Transitivity of `DigitalFiberHomotopic`. -/
theorem DigitalFiberHomotopic.trans {A B C : Type*} {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B}
    {h : A → C} {k : B → C} {f₁ f₂ f₃ : A → B}
    (H₁ : DigitalFiberHomotopic κ₁ κ₂ h k f₁ f₂)
    (H₂ : DigitalFiberHomotopic κ₁ κ₂ h k f₂ f₃) :
    DigitalFiberHomotopic κ₁ κ₂ h k f₁ f₃ :=
  let ⟨z₁, Hz₁⟩ := H₁; let ⟨z₂, Hz₂⟩ := H₂; ⟨z₁ + z₂, Hz₁.trans Hz₂⟩

/-- Left whiskering of `DigitalFiberHomotopic` by a digitally continuous fiberwise map `α`. -/
theorem DigitalFiberHomotopic.comp_left {A B D C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {κ₃ : SimpleGraph D} {h : A → C} {k : B → C} {l : D → C}
    {α : B → D} {f g : A → B} (hα : DigitalContinuous κ₂ κ₃ α) (hαc : l ∘ α = k)
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) :
    DigitalFiberHomotopic κ₁ κ₃ h l (α ∘ f) (α ∘ g) :=
  let ⟨z, K, hK, h0, hz, hfib⟩ := H
  ⟨z, α ∘ K, hα.comp hK, fun a ↦ congrArg α (h0 a), fun a ↦ congrArg α (hz a),
    fun a t ↦ (congrFun hαc (K (a, t))).trans (hfib a t)⟩

/-- Right whiskering of `DigitalFiberHomotopic` by a digitally continuous fiberwise map `β`. -/
theorem DigitalFiberHomotopic.comp_right {A B D C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {κ₃ : SimpleGraph D} {h : A → C} {k : B → C} {l : D → C}
    {f g : A → B} {β : D → A} (H : DigitalFiberHomotopic κ₁ κ₂ h k f g)
    (hβ : DigitalContinuous κ₃ κ₁ β) (hβc : h ∘ β = l) :
    DigitalFiberHomotopic κ₃ κ₂ l k (f ∘ β) (g ∘ β) :=
  let ⟨z, K, hK, h0, hz, hfib⟩ := H
  ⟨z, K ∘ Prod.map β id, hK.comp (hβ.prodMap (digitalContinuous_id _)),
    fun d ↦ h0 (β d), fun d ↦ hz (β d),
    fun d t ↦ (hfib (β d) t).trans (congrFun hβc d)⟩

/-- Horizontal composition of digital fiber homotopies over `C`. -/
theorem DigitalFiberHomotopic.comp {A B D C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {κ₃ : SimpleGraph D} {h : A → C} {k : B → C} {l : D → C}
    {α₁ α₂ : B → D} {f₁ f₂ : A → B}
    (Hα : DigitalFiberHomotopic κ₂ κ₃ k l α₁ α₂)
    (Hf : DigitalFiberHomotopic κ₁ κ₂ h k f₁ f₂) :
    DigitalFiberHomotopic κ₁ κ₃ h l (α₁ ∘ f₁) (α₂ ∘ f₂) :=
  (DigitalFiberHomotopic.comp_left Hα.digitalContinuous_left Hα.comp_left_eq Hf).trans
    (Hα.comp_right Hf.digitalContinuous_right Hf.comp_right_eq)

/-- Restriction of a digital fiber homotopy `DigitalFiberHomotopic κ₁ κ₂ h k f g` to the induced
fibers `h ⁻¹' {c}` and `k ⁻¹' {c}` over `c : C`. -/
theorem DigitalFiberHomotopic.restrict_fiber {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {h : A → C} {k : B → C} {f g : A → B}
    (H : DigitalFiberHomotopic κ₁ κ₂ h k f g) (c : C) :
    DigitalHomotopic (κ₁.induce (h ⁻¹' {c})) (κ₂.induce (k ⁻¹' {c}))
      (fun x : h ⁻¹' {c} ↦ ⟨f x.1, (congrFun H.comp_left_eq x.1).trans x.2⟩)
      (fun x : h ⁻¹' {c} ↦ ⟨g x.1, (congrFun H.comp_right_eq x.1).trans x.2⟩) :=
  let ⟨z, K, hK, h0, hz, hfib⟩ := H
  ⟨z,
    fun p ↦ ⟨K (p.1.1, p.2), (hfib p.1.1 p.2).trans p.1.2⟩,
    (hK.comp ((digitalContinuous_subtypeVal κ₁ (h ⁻¹' {c})).prodMap
      (digitalContinuous_id _))).subtypeMk fun p ↦ (hfib p.1.1 p.2).trans p.1.2,
    fun x ↦ Subtype.ext (h0 x.1), fun x ↦ Subtype.ext (hz x.1)⟩

/-- Bundled digital fiber homotopy equivalence over `(C, μ)` between digitally continuous maps
`h : (A, κ₁) → (C, μ)` and `k : (B, κ₂) → (C, μ)`. -/
@[ext] structure DigitalFiberHomotopyEquiv {A B C : Type*}
    (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B) (μ : SimpleGraph C)
    (h : A → C) (k : B → C) where
  /-- Forward fiberwise map `A → B`. -/
  toFun : A → B
  /-- Inverse fiberwise map `B → A`. -/
  invFun : B → A
  /-- Digital continuity of the left projection `h : A → C`. -/
  digitalContinuous_left : DigitalContinuous κ₁ μ h
  /-- Digital continuity of the right projection `k : B → C`. -/
  digitalContinuous_right : DigitalContinuous κ₂ μ k
  /-- Digital continuity of `toFun` from `κ₁` to `κ₂`. -/
  digitalContinuous_toFun : DigitalContinuous κ₁ κ₂ toFun
  /-- Digital continuity of `invFun` from `κ₂` to `κ₁`. -/
  digitalContinuous_invFun : DigitalContinuous κ₂ κ₁ invFun
  /-- Strict triangle identity `k ∘ toFun = h`. -/
  comp_toFun : k ∘ toFun = h
  /-- Strict triangle identity `h ∘ invFun = k`. -/
  comp_invFun : h ∘ invFun = k
  /-- `invFun ∘ toFun` is digitally fiber homotopic to `id` over `h`. -/
  left_inv : DigitalFiberHomotopic κ₁ κ₁ h h (invFun ∘ toFun) id
  /-- `toFun ∘ invFun` is digitally fiber homotopic to `id` over `k`. -/
  right_inv : DigitalFiberHomotopic κ₂ κ₂ k k (toFun ∘ invFun) id

/-- Underlying `DigitalHomotopyEquiv κ₁ κ₂` of a `DigitalFiberHomotopyEquiv`. -/
@[simps] def DigitalFiberHomotopyEquiv.toDigitalHomotopyEquiv {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C} {h : A → C} {k : B → C}
    (e : DigitalFiberHomotopyEquiv κ₁ κ₂ μ h k) : DigitalHomotopyEquiv κ₁ κ₂ :=
  ⟨e.toFun, e.invFun, e.digitalContinuous_toFun, e.digitalContinuous_invFun,
    e.left_inv.toDigitalHomotopic, e.right_inv.toDigitalHomotopic⟩

/-- Identity digital fiber homotopy equivalence on a digitally $(\kappa_1, \mu)$-continuous map
`h : A → C`. -/
@[simps] def DigitalFiberHomotopyEquiv.refl {A C : Type*} {κ₁ : SimpleGraph A}
    {μ : SimpleGraph C} {h : A → C} (hh : DigitalContinuous κ₁ μ h) :
    DigitalFiberHomotopyEquiv κ₁ κ₁ μ h h :=
  ⟨id, id, hh, hh, digitalContinuous_id κ₁, digitalContinuous_id κ₁, rfl, rfl,
    DigitalFiberHomotopic.refl (digitalContinuous_id κ₁) rfl,
    DigitalFiberHomotopic.refl (digitalContinuous_id κ₁) rfl⟩

/-- Symmetry of `DigitalFiberHomotopyEquiv`. -/
@[simps] def DigitalFiberHomotopyEquiv.symm {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {μ : SimpleGraph C} {h : A → C} {k : B → C}
    (e : DigitalFiberHomotopyEquiv κ₁ κ₂ μ h k) : DigitalFiberHomotopyEquiv κ₂ κ₁ μ k h :=
  ⟨e.invFun, e.toFun, e.digitalContinuous_right, e.digitalContinuous_left,
    e.digitalContinuous_invFun, e.digitalContinuous_toFun, e.comp_invFun, e.comp_toFun,
    e.right_inv, e.left_inv⟩

/-- Composition of digital fiber homotopy equivalences over `(C, μ)`. -/
@[simps] def DigitalFiberHomotopyEquiv.trans {A₁ A₂ A₃ C : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {κ₃ : SimpleGraph A₃} {μ : SimpleGraph C}
    {h₁ : A₁ → C} {h₂ : A₂ → C} {h₃ : A₃ → C}
    (e₁ : DigitalFiberHomotopyEquiv κ₁ κ₂ μ h₁ h₂)
    (e₂ : DigitalFiberHomotopyEquiv κ₂ κ₃ μ h₂ h₃) :
    DigitalFiberHomotopyEquiv κ₁ κ₃ μ h₁ h₃ where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  digitalContinuous_left := e₁.digitalContinuous_left
  digitalContinuous_right := e₂.digitalContinuous_right
  digitalContinuous_toFun := e₂.digitalContinuous_toFun.comp e₁.digitalContinuous_toFun
  digitalContinuous_invFun := e₁.digitalContinuous_invFun.comp e₂.digitalContinuous_invFun
  comp_toFun := by rw [← Function.comp_assoc, e₂.comp_toFun, e₁.comp_toFun]
  comp_invFun := by rw [← Function.comp_assoc, e₁.comp_invFun, e₂.comp_invFun]
  left_inv := (DigitalFiberHomotopic.comp_left e₁.digitalContinuous_invFun e₁.comp_invFun
    (e₂.left_inv.comp_right e₁.digitalContinuous_toFun e₁.comp_toFun)).trans e₁.left_inv
  right_inv := (DigitalFiberHomotopic.comp_left e₂.digitalContinuous_toFun e₂.comp_toFun
    (e₁.right_inv.comp_right e₂.digitalContinuous_invFun e₂.comp_invFun)).trans e₂.right_inv

/-- Every digital fiber homotopy equivalence restricts to a `DigitalHomotopyEquiv` between the
induced fibers `h ⁻¹' {c}` and `k ⁻¹' {c}` over each base point `c : C`. -/
@[simps] def DigitalFiberHomotopyEquiv.fiberEquiv {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C}
    {h : A → C} {k : B → C} (e : DigitalFiberHomotopyEquiv κ₁ κ₂ μ h k) (c : C) :
    DigitalHomotopyEquiv (κ₁.induce (h ⁻¹' {c})) (κ₂.induce (k ⁻¹' {c})) where
  toFun x := ⟨e.toFun x.1, (congrFun e.comp_toFun x.1).trans x.2⟩
  invFun y := ⟨e.invFun y.1, (congrFun e.comp_invFun y.1).trans y.2⟩
  digitalContinuous_toFun :=
    (e.digitalContinuous_toFun.comp (digitalContinuous_subtypeVal κ₁ _)).subtypeMk fun x ↦
      (congrFun e.comp_toFun x.1).trans x.2
  digitalContinuous_invFun :=
    (e.digitalContinuous_invFun.comp (digitalContinuous_subtypeVal κ₂ _)).subtypeMk fun y ↦
      (congrFun e.comp_invFun y.1).trans y.2
  left_inv := e.left_inv.restrict_fiber c
  right_inv := e.right_inv.restrict_fiber c

end HomotopyEquivalences

/-! ### 5. Digital Homotopy Lifting Property and Digital Fibrations -/

section DigitalFibrations

universe u v w

/-- The digital homotopy lifting property for `h : A → A'` from `(A, κ)` to `(A', μ)` with respect
to a test digital image `(B, δ)`: every `z`-step homotopy `K : B × [0, z]_ℤ → A'` whose initial
slice lifts along `h` to `k : B → A` lifts to a `z`-step homotopy `K' : B × [0, z]_ℤ → A`
extending `k`. -/
def HasDigitalHLP {A : Type u} {A' : Type v} {B : Type w}
    (κ : SimpleGraph A) (μ : SimpleGraph A') (δ : SimpleGraph B) (h : A → A') : Prop :=
  ∀ (z : ℕ) (k : B → A) (K : B × Set.Icc (0 : ℤ) (z : ℤ) → A'),
    DigitalContinuous δ κ k →
    DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K →
    (∀ b, h (k b) = K (b, digitalIntervalZero z)) →
    ∃ K' : B × Set.Icc (0 : ℤ) (z : ℤ) → A,
      DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ K' ∧
        (∀ x, h (K' x) = K x) ∧ (∀ b, K' (b, digitalIntervalZero z) = k b)

/-- Definitional unfolding of `SimpleGraph.HasDigitalHLP`. -/
theorem hasDigitalHLP_def {A : Type u} {A' : Type v} {B : Type w}
    (κ : SimpleGraph A) (μ : SimpleGraph A') (δ : SimpleGraph B) (h : A → A') :
    HasDigitalHLP κ μ δ h =
      (∀ (z : ℕ) (k : B → A) (K : B × Set.Icc (0 : ℤ) (z : ℤ) → A'),
        DigitalContinuous δ κ k → DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K →
        (∀ b, h (k b) = K (b, digitalIntervalZero z)) → ∃ K' : B × Set.Icc (0 : ℤ) (z : ℤ) → A,
          DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ K' ∧
            (∀ x, h (K' x) = K x) ∧ (∀ b, K' (b, digitalIntervalZero z) = k b)) := rfl

@[simp, grind =] theorem hasDigitalHLP_iff {A : Type u} {A' : Type v} {B : Type w}
    {κ : SimpleGraph A} {μ : SimpleGraph A'} {δ : SimpleGraph B} {h : A → A'} :
    HasDigitalHLP κ μ δ h ↔
      ∀ (z : ℕ) (k : B → A) (K : B × Set.Icc (0 : ℤ) (z : ℤ) → A'),
        DigitalContinuous δ κ k → DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) μ K →
        (∀ b, h (k b) = K (b, digitalIntervalZero z)) → ∃ K' : B × Set.Icc (0 : ℤ) (z : ℤ) → A,
          DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) κ K' ∧
            (∀ x, h (K' x) = K x) ∧ (∀ b, K' (b, digitalIntervalZero z) = k b) := Iff.rfl

/-- An Ege–Karaca digital fibration from `(A, κ)` to `(A', μ)` is a digitally
$(\kappa, \mu)$-continuous map `h : A → A'` satisfying `HasDigitalHLP` against every digital image
in `Type (max u v)` (entailing lifting across all universes `Type w` via
`IsDigitalFibration.hasDigitalHLP`). -/
def IsDigitalFibration {A : Type u} {A' : Type v}
    (κ : SimpleGraph A) (μ : SimpleGraph A') (h : A → A') : Prop :=
  DigitalContinuous κ μ h ∧ ∀ ⦃B : Type (max u v)⦄ (δ : SimpleGraph B), HasDigitalHLP κ μ δ h

/-- Definitional unfolding of `SimpleGraph.IsDigitalFibration`. -/
theorem isDigitalFibration_def {A : Type u} {A' : Type v}
    (κ : SimpleGraph A) (μ : SimpleGraph A') (h : A → A') : IsDigitalFibration κ μ h =
      (DigitalContinuous κ μ h ∧
        ∀ ⦃B : Type (max u v)⦄ (δ : SimpleGraph B), HasDigitalHLP κ μ δ h) := rfl

@[simp, grind =] theorem isDigitalFibration_iff {A : Type u} {A' : Type v}
    {κ : SimpleGraph A} {μ : SimpleGraph A'} {h : A → A'} : IsDigitalFibration κ μ h ↔
      DigitalContinuous κ μ h ∧
        ∀ ⦃B : Type (max u v)⦄ (δ : SimpleGraph B), HasDigitalHLP κ μ δ h := Iff.rfl

/-- Every digital fibration `IsDigitalFibration κ μ h` is digitally $(\kappa, \mu)$-continuous. -/
theorem IsDigitalFibration.digitalContinuous {A : Type u} {A' : Type v}
    {κ : SimpleGraph A} {μ : SimpleGraph A'} {h : A → A'}
    (hf : IsDigitalFibration κ μ h) : DigitalContinuous κ μ h := hf.1

/-- **Universe-polymorphic homotopy lifting**: a digital fibration `IsDigitalFibration κ μ h`
satisfies `HasDigitalHLP κ μ δ h` against test digital images `(B, δ)` in **any** universe `w`,
obtained by lifting the universal mapping-path pullback
`{ p : A × DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) μ | h p.1 = p.2 0 }` in `Type
(max u v)`
and pulling back along `b ↦ (k b, curry K b)`. -/
theorem IsDigitalFibration.hasDigitalHLP {A : Type u} {A' : Type v} {B : Type w}
    {κ : SimpleGraph A} {μ : SimpleGraph A'} {h : A → A'}
    (hf : IsDigitalFibration κ μ h) (δ : SimpleGraph B) : HasDigitalHLP κ μ δ h := by
  intro z k K hk hK hcomm
  let Iz := digitalIntervalGraph 0 (z : ℤ)
  let P := κ ⊠ digitalFnGraph Iz μ
  let U : Set (A × DigitalContinuousMap Iz μ) := {p | h p.1 = p.2 (digitalIntervalZero z)}
  let δU : SimpleGraph U := P.induce U
  have hkU : DigitalContinuous δU κ (fun u : U ↦ u.1.1) :=
    (digitalContinuous_fst κ _).comp (digitalContinuous_subtypeVal P U)
  have hKU : DigitalContinuous (δU ⊠ Iz) μ (fun q : U × Set.Icc (0 : ℤ) (z : ℤ) ↦ q.1.1.2 q.2) :=
    (digitalContinuous_eval_digitalFnGraph Iz μ).comp
      (((digitalContinuous_snd κ _).comp (digitalContinuous_subtypeVal P U)).prodMap
        (digitalContinuous_id Iz))
  obtain ⟨K'U, hK'U, hprojU, hinitU⟩ :=
    hf.2 δU z (fun u : U ↦ u.1.1) (fun q ↦ q.1.1.2 q.2) hkU hKU (fun u ↦ u.2)
  let Km : DigitalContinuousMap (δ ⊠ Iz) μ := ⟨K, hK⟩
  let φ : B → U := fun b ↦ ⟨(k b, DigitalContinuousMap.curry Km b), hcomm b⟩
  have hφ : DigitalContinuous δ δU φ :=
    (hk.prodMk (DigitalContinuousMap.curry Km).digitalContinuous).subtypeMk hcomm
  exact ⟨fun x ↦ K'U (φ x.1, x.2), hK'U.comp (hφ.prodMap (digitalContinuous_id Iz)),
    fun x ↦ hprojU (φ x.1, x.2), fun b ↦ hinitU (φ b)⟩

/-- The identity map on `(A, κ)` is a digital fibration. -/
theorem isDigitalFibration_id {A : Type u} (κ : SimpleGraph A) : IsDigitalFibration κ κ id :=
  ⟨digitalContinuous_id κ, fun _ _ _ _ K _ hK hcomm ↦
    ⟨K, hK, fun _ ↦ rfl, fun b ↦ (hcomm b).symm⟩⟩

/-- Every digital isomorphism `e : DigitalIso κ μ` is a digital fibration. -/
theorem DigitalIso.isDigitalFibration {A : Type u} {A' : Type v}
    {κ : SimpleGraph A} {μ : SimpleGraph A'} (e : DigitalIso κ μ) : IsDigitalFibration κ μ e :=
  ⟨e.digitalContinuous_toFun, fun _ _ _ _ K _ hK hcomm ↦
    ⟨fun x ↦ e.symm (K x), e.digitalContinuous_invFun.comp hK, fun x ↦ e.apply_symm_apply (K x),
      fun b ↦ by dsimp only; rw [← hcomm b, e.symm_apply_apply]⟩⟩

/-- The first projection `Prod.fst : A × F → A` out of `κ ⊠ ν` is a digital fibration. -/
theorem isDigitalFibration_fst {A : Type u} {F : Type v}
    (κ : SimpleGraph A) (ν : SimpleGraph F) : IsDigitalFibration (κ ⊠ ν) κ Prod.fst :=
  ⟨digitalContinuous_fst κ ν, fun _ δ _ k K hk hK hcomm ↦
    ⟨fun x ↦ (K x, (k x.1).2),
      hK.prodMk (((digitalContinuous_snd κ ν).comp hk).comp (digitalContinuous_fst δ _)),
      fun _ ↦ rfl, fun b ↦ Prod.ext (hcomm b).symm rfl⟩⟩

/-- The second projection `Prod.snd : F × A → A` out of `ν ⊠ κ` is a digital fibration. -/
theorem isDigitalFibration_snd {F : Type u} {A : Type v}
    (ν : SimpleGraph F) (κ : SimpleGraph A) : IsDigitalFibration (ν ⊠ κ) κ Prod.snd :=
  ⟨digitalContinuous_snd ν κ, fun _ δ _ k K hk hK hcomm ↦
    ⟨fun x ↦ ((k x.1).1, K x),
      (((digitalContinuous_fst ν κ).comp hk).comp (digitalContinuous_fst δ _)).prodMk hK,
      fun _ ↦ rfl, fun b ↦ Prod.ext rfl (hcomm b).symm⟩⟩

/-- Composition of digital fibrations is a digital fibration. -/
theorem IsDigitalFibration.comp {A : Type u} {D : Type w} {A' : Type v}
    {κ : SimpleGraph A} {ν : SimpleGraph D} {μ : SimpleGraph A'} {g : D → A'} {f : A → D}
    (hg : IsDigitalFibration ν μ g) (hf : IsDigitalFibration κ ν f) :
    IsDigitalFibration κ μ (g ∘ f) := by
  refine ⟨hg.digitalContinuous.comp hf.digitalContinuous, fun _ δ z k K hk hK hcomm ↦ ?_⟩
  obtain ⟨K₁, hK₁, hproj₁, hinit₁⟩ :=
    hg.hasDigitalHLP δ z (f ∘ k) K (hf.digitalContinuous.comp hk) hK hcomm
  obtain ⟨K₂, hK₂, hproj₂, hinit₂⟩ :=
    hf.hasDigitalHLP δ z k K₁ hk hK₁ fun b ↦ (hinit₁ b).symm
  exact ⟨K₂, hK₂, fun x ↦ by simp only [Function.comp_apply, hproj₂ x, hproj₁ x], hinit₂⟩

end DigitalFibrations


/-! ### 6. Bridge to Boxer Digital Homotopy and Interval Contractibility -/

section BoxerBridge

/-- Explicit witness predicate for a strong (`κ ⊠ digitalIntervalGraph 0 m`) digital homotopy
`G : A × [0, m]_ℤ → B` from `g` to `h`. -/
def IsStrongDigitalHomotopy {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) (m : ℕ)
    (g h : A → B) (G : A × Set.Icc (0 : ℤ) m → B) : Prop :=
  (κ ⊠ digitalIntervalGraph 0 m).DigitalContinuous μ G ∧
    (∀ a, G (a, digitalIntervalZero m) = g a) ∧ (∀ a, G (a, digitalIntervalEnd m) = h a)

/-- `DigitalHomotopyIn κ μ g h m` holds iff there exists `G` satisfying
`IsStrongDigitalHomotopy κ μ m g h G`. -/
theorem digitalHomotopyIn_iff_exists_isStrongDigitalHomotopy {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {g h : A → B} {m : ℕ} :
    DigitalHomotopyIn κ μ g h m ↔
      ∃ G : A × Set.Icc (0 : ℤ) m → B, IsStrongDigitalHomotopy κ μ m g h G := Iff.rfl

/-- Every strong digital homotopy `G` is a Boxer (Cartesian-product) digital homotopy. -/
theorem IsStrongDigitalHomotopy.isBoxerHomotopy {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {m : ℕ} {g h : A → B} {G : A × Set.Icc (0 : ℤ) m → B}
    (hG : IsStrongDigitalHomotopy κ μ m g h G) : κ.IsBoxerHomotopy μ m g h G :=
  isBoxerHomotopy_iff_boxProd.mpr ⟨hG.2.1, hG.2.2, hG.1.mono_dom (boxProd_le_strongProd _ _)⟩

/-- Currying a strong digital homotopy `G` yields a bundled digitally continuous map into
`pathSpaceGraph μ m`. -/
def IsStrongDigitalHomotopy.toPathSpaceMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {m : ℕ} {g h : A → B} {G : A × Set.Icc (0 : ℤ) m → B}
    (hG : IsStrongDigitalHomotopy κ μ m g h G) : DigitalContinuousMap κ (pathSpaceGraph μ m) :=
  DigitalContinuousMap.curry ⟨G, hG.1⟩

/-- Evaluation of `IsStrongDigitalHomotopy.toPathSpaceMap`. -/
@[simp] theorem IsStrongDigitalHomotopy.toPathSpaceMap_apply {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {m : ℕ} {g h : A → B} {G : A × Set.Icc (0 : ℤ) m → B}
    (hG : IsStrongDigitalHomotopy κ μ m g h G) (a : A) (t : Set.Icc (0 : ℤ) m) :
    hG.toPathSpaceMap a t = G (a, t) := rfl

/-- Characterization of `IsStrongDigitalHomotopy` via path-space maps `A → pathSpaceGraph μ m`. -/
theorem isStrongDigitalHomotopy_iff_exists_pathSpaceMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {m : ℕ} {g h : A → B} {G : A × Set.Icc (0 : ℤ) m → B} :
    IsStrongDigitalHomotopy κ μ m g h G ↔
      ∃ Φ : DigitalContinuousMap κ (pathSpaceGraph μ m),
        (∀ a t, Φ a t = G (a, t)) ∧ (∀ a, Φ a (digitalIntervalZero m) = g a) ∧
          (∀ a, Φ a (digitalIntervalEnd m) = h a) := by
  refine ⟨fun hG ↦ ⟨hG.toPathSpaceMap, fun _ _ ↦ rfl, hG.2.1, hG.2.2⟩,
    fun ⟨Φ, hΦ, h0, hm⟩ ↦ ⟨?_, fun a ↦ (hΦ a _).symm.trans (h0 a),
      fun a ↦ (hΦ a _).symm.trans (hm a)⟩⟩
  exact digitalContinuous_strongProd_iff_exists_curry.mpr ⟨Φ, hΦ⟩

/-- Strong digital homotopy `DigitalHomotopic` implies Boxer digital homotopy `IsBoxerHomotopic`. -/
theorem DigitalHomotopic.isBoxerHomotopic {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {g h : A → B} (H : DigitalHomotopic κ μ g h) : κ.IsBoxerHomotopic μ g h := by
  obtain ⟨m, G, hG⟩ := H
  exact isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
    ⟨m, G, IsStrongDigitalHomotopy.isBoxerHomotopy hG⟩

/-- Every nonempty strongly contractible digital graph is Boxer-contractible. -/
theorem DigitalContractible.isBoxerContractible {A : Type*} [Nonempty A] {κ : SimpleGraph A}
    (h : DigitalContractible κ) : κ.IsBoxerContractible := by
  obtain ⟨a₀, ha₀⟩ := h
  exact ⟨‹Nonempty A›, a₀, ha₀.isBoxerHomotopic⟩

/-- Every nonempty digital interval `digitalIntervalGraph c d` (`c ≤ d`) is strongly digitally
contractible (and hence Boxer-contractible). -/
theorem digitalContractible_digitalIntervalGraph {c d : ℤ} (h : c ≤ d) :
    DigitalContractible (digitalIntervalGraph c d) := by
  let m : ℕ := (d - c).toNat
  have hm : (m : ℤ) = d - c := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  let c₀ : Set.Icc c d := ⟨c, Set.left_mem_Icc.mpr h⟩
  refine ⟨c₀, m, fun p ↦ ⟨min p.1.1 (d - p.2.1),
    le_min p.1.2.1 (by have := p.2.2.2; omega), (min_le_left _ _).trans p.1.2.2⟩, ?_,
    fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · refine digitalContinuous_iff_adjOrEq.mpr fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ hadj ↦ ?_
    obtain ⟨_, hx, ht⟩ := strongProd_adj.mp hadj
    have hx' : (x₁.1 - x₂.1).natAbs ≤ 1 :=
      digitalIntervalGraph_adjOrEq_iff_natAbs.mp (adjOrEq_iff.mpr hx.symm)
    have ht' : (t₁.1 - t₂.1).natAbs ≤ 1 :=
      digitalIntervalGraph_adjOrEq_iff_natAbs.mp (adjOrEq_iff.mpr ht.symm)
    rw [digitalIntervalGraph_adjOrEq_iff_natAbs]
    change (min x₁.1 (d - t₁.1) - min x₂.1 (d - t₂.1)).natAbs ≤ 1
    simp only [min_def]; split_ifs <;> omega
  · change min x.1 (d - 0) = x.1; rw [sub_zero]; exact min_eq_left x.2.2
  · change min x.1 (d - (m : ℤ)) = c
    have := x.2.1; simp only [min_def]; split_ifs <;> omega

/-- Every nonempty digital interval `digitalIntervalGraph c d` (`c ≤ d`) is Boxer-contractible. -/
theorem isBoxerContractible_digitalIntervalGraph {c d : ℤ} (h : c ≤ d) :
    (digitalIntervalGraph c d).IsBoxerContractible := by
  have : Nonempty (Set.Icc c d) := ⟨⟨c, Set.left_mem_Icc.mpr h⟩⟩
  exact (digitalContractible_digitalIntervalGraph h).isBoxerContractible

end BoxerBridge

end SimpleGraph.Digital
