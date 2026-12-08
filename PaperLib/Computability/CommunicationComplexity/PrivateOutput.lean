/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One-Party-Output Protocols, Deterministic Complexity, and Protocol Reductions

This module develops Yao's adaptive one-party-output two-player deterministic communication
model and deterministic communication complexity on top of
`PaperLib.Computability.CommunicationComplexity.InteractiveProtocol`, proved unconditionally
under standard Lean axioms:

1. **Adaptive one-party-output protocols**: `PrivateOutputProtocol X Y Z c` models a $c$-bit
   adaptive binary protocol tree where `aliceSpeaks t hist` chooses the round-$t$ speaker from
   the prior $t$-bit transcript `hist`, and at each leaf transcript $\tau$, `aliceOutputs τ`
   selects whether Alice evaluates `outAlice x τ` or Bob evaluates `outBob y τ`.
2. **Rectangle partitions and fooling-set bounds**: every transcript fiber
   `P.transcriptFiber τ` is cross-closed and hence a combinatorial rectangle, partitioning
   $X \times Y$. Although fibers are only row- or column-monochromatic, each meets any fooling set
   for $f$ in at most one point, yielding $|F| \le 2^c$, $\lceil \log_2 |F| \rceil \le c$, and
   $\log_2 |F| \le c$.
3. **Deterministic complexity, guarded bounds, and reductions**: `HasPrivateOutputComplexity`,
   `privateOutputComplexity`, guarded lower bounds assuming `∃ c, HasPrivateOutputComplexity f c`,
   bridges from `InteractiveProtocol` and `OneWayProtocol`, finite-alphabet encodings via
   `Nat.clog 2 (Fintype.card M)`, adaptive composition (`prependBobBits`, `prependBobFintype`),
   and equivalence invariance.
4. **Sharp benchmarks and witnesses**: `privateOutputComplexity_eqBitString` ($D(\mathsf{EQ}_n)
   = n$) and `privateOutputComplexity_eqFun_bool` ($D(\mathsf{EQ}_{\mathrm{Bool}}) = 1$), plus
   `[Nontrivial]` separation witnesses.

## Main definitions

* `CommunicationComplexity.PrivateOutputProtocol`: $c$-bit adaptive one-party-output deterministic
  communication protocol.
* `CommunicationComplexity.PrivateOutputProtocol.stepBit`,
  `CommunicationComplexity.PrivateOutputProtocol.partialTranscript`,
  `CommunicationComplexity.PrivateOutputProtocol.transcript`,
  `CommunicationComplexity.PrivateOutputProtocol.run`,
  `CommunicationComplexity.PrivateOutputProtocol.Computes`,
  `CommunicationComplexity.PrivateOutputProtocol.transcriptFiber`: protocol execution, correctness,
  and transcript fibers.
* `CommunicationComplexity.HasPrivateOutputComplexity`,
  `CommunicationComplexity.privateOutputComplexity`: bounded-bit computability and deterministic
  communication complexity $D(f)$.
* `CommunicationComplexity.InteractiveProtocol.toPrivateOutputProtocol`,
  `CommunicationComplexity.PrivateOutputProtocol.ofFinBitsAlice`,
  `CommunicationComplexity.PrivateOutputProtocol.ofFinBitsBob`,
  `CommunicationComplexity.PrivateOutputProtocol.ofFintypeAlice`,
  `CommunicationComplexity.PrivateOutputProtocol.ofFintypeBob`,
  `CommunicationComplexity.PrivateOutputProtocol.ofOneWayAlice`,
  `CommunicationComplexity.PrivateOutputProtocol.prependBobBits`,
  `CommunicationComplexity.PrivateOutputProtocol.prependBobFintype`,
  `CommunicationComplexity.PrivateOutputProtocol.comap`: protocol embeddings, finite-alphabet
  encodings, adaptive composition, and local pullbacks.

## Main results

* `CommunicationComplexity.PrivateOutputProtocol.isCombRectangle_transcriptFiber`,
  `CommunicationComplexity.PrivateOutputProtocol.iUnion_transcriptFiber`,
  `CommunicationComplexity.PrivateOutputProtocol.pairwise_disjoint_transcriptFiber`: transcript
  fibers form a partition of $X \times Y$ into combinatorial rectangles.
* `CommunicationComplexity.PrivateOutputProtocol.card_foolingSet_le_two_pow`,
  `PrivateOutputProtocol.subsingleton_inter_transcriptFiber_of_isFoolingSet`,
  `CommunicationComplexity.PrivateOutputProtocol.clog_card_le_of_computes`,
  `CommunicationComplexity.PrivateOutputProtocol.logb_card_le_of_computes`,
  `CommunicationComplexity.card_foolingSet_le_two_pow_complexity`,
  `CommunicationComplexity.clog_card_le_privateOutputComplexity`,
  `CommunicationComplexity.logb_card_le_privateOutputComplexity`: fooling-set lower bounds for
  one-party-output protocols and deterministic communication complexity.
* `CommunicationComplexity.privateOutputComplexity_le_clog_of_fintype_left`,
  `CommunicationComplexity.privateOutputComplexity_le_clog_of_fintype_right`,
  `CommunicationComplexity.privateOutputComplexity_le_clog_of_factor_right`,
  `CommunicationComplexity.privateOutputComplexity_le_add_of_prependBobFintype`,
  `CommunicationComplexity.privateOutputComplexity_eq_of_equiv`: finite-domain upper bounds,
  message-prepending composition bound, and bijection invariance.
* `CommunicationComplexity.privateOutputComplexity_eqBitString`,
  `CommunicationComplexity.privateOutputComplexity_eqFun_bool`,
  `CommunicationComplexity.exists_hasPrivateOutputComplexity_and_not`: exact communication
  complexity of equality ($D(\mathsf{EQ}_n) = n$, $D(\mathsf{EQ}_{\mathrm{Bool}}) = 1$) and
  $0$-bit separation witnesses.

## References

* A. C.-C. Yao, *Some complexity questions related to distributive computing*, Proceedings of the
  11th Annual ACM Symposium on Theory of Computing (STOC 1979), pp. 209–213,
  doi:10.1145/800135.804414.
* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  ISBN 0-521-56067-5.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, ISBN 978-0-521-42426-4.

## Tags

communication complexity, deterministic protocol, one-party output, combinatorial rectangle,
fooling set, equality function
-/

public section

namespace CommunicationComplexity

/-! ### Adaptive One-Party-Output Protocols and Execution API -/

section PrivateOutputProtocols

/-- A $c$-bit adaptive two-player deterministic protocol on input domains $X, Y$ and output
codomain $Z$ in Yao's one-party-output model. -/
@[ext] structure PrivateOutputProtocol (X Y Z : Type*) (c : ℕ) where
  /-- Adaptive speaker indicator at round $t$: `Bool.true` if Alice speaks, `Bool.false` if Bob
  speaks, given the prior $t$-bit transcript. -/
  aliceSpeaks : ∀ t : Fin c, (Fin t.1 → Bool) → Bool
  /-- Alice's next-bit function at round $t$ given her input in $X$ and prior transcript. -/
  aliceBit : ∀ t : Fin c, X → (Fin t.1 → Bool) → Bool
  /-- Bob's next-bit function at round $t$ given his input in $Y$ and prior transcript. -/
  bobBit : ∀ t : Fin c, Y → (Fin t.1 → Bool) → Bool
  /-- Leaf ownership indicator given the complete $c$-bit transcript: `Bool.true` when Alice
  outputs and `Bool.false` when Bob outputs. -/
  aliceOutputs : (Fin c → Bool) → Bool
  /-- Alice's output map given her private input in $X$ and the complete $c$-bit transcript. -/
  outAlice : X → (Fin c → Bool) → Z
  /-- Bob's output map given his private input in $Y$ and the complete $c$-bit transcript. -/
  outBob : Y → (Fin c → Bool) → Z

variable {X Y Z : Type*} {c : ℕ}

/-- Single-round bit generated by $P$ at round $t < c$ on $(x, y)$ and prior history `hist`. -/
@[expose] def PrivateOutputProtocol.stepBit (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y)
    (t : Fin c) (hist : Fin t.1 → Bool) : Bool :=
  if P.aliceSpeaks t hist then P.aliceBit t x hist else P.bobBit t y hist

/-- Unfolding formula for `PrivateOutputProtocol.stepBit`. -/
@[simp, grind =] lemma PrivateOutputProtocol.stepBit_eq (P : PrivateOutputProtocol X Y Z c)
    (x : X) (y : Y) (t : Fin c) (hist : Fin t.1 → Bool) :
    P.stepBit x y t hist =
      if P.aliceSpeaks t hist then P.aliceBit t x hist else P.bobBit t y hist := rfl

/-- Partial transcript of length $m \le c$ produced recursively by $P$ on $(x, y)$. -/
@[expose] def PrivateOutputProtocol.partialTranscript (P : PrivateOutputProtocol X Y Z c)
    (x : X) (y : Y) : ∀ (m : ℕ), m ≤ c → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := P.partialTranscript x y m (Nat.le_of_succ_le hm)
    let nextBit := P.stepBit x y ⟨m, hm⟩ prev
    fun i ↦ if hi : i.1 < m then prev ⟨i.1, hi⟩ else nextBit

/-- The length-$0$ partial transcript is the unique empty tuple `Fin.elim0`. -/
@[simp] lemma PrivateOutputProtocol.partialTranscript_zero (P : PrivateOutputProtocol X Y Z c)
    (x : X) (y : Y) (h0 : 0 ≤ c) : P.partialTranscript x y 0 h0 = Fin.elim0 := rfl

/-- Recursive step equation for `PrivateOutputProtocol.partialTranscript` at $m + 1 \le c$. -/
lemma PrivateOutputProtocol.partialTranscript_succ (P : PrivateOutputProtocol X Y Z c)
    (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c) (i : Fin (m + 1)) :
    P.partialTranscript x y (m + 1) hm i =
      if hi : i.1 < m then P.partialTranscript x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
      else P.stepBit x y ⟨m, hm⟩ (P.partialTranscript x y m (Nat.le_of_succ_le hm)) := rfl

/-- Entries at $i < m$ of the length-$(m + 1)$ partial transcript agree with length $m$. -/
@[simp] lemma PrivateOutputProtocol.partialTranscript_succ_lt
    (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c)
    {i : Fin (m + 1)} (hi : i.1 < m) :
    P.partialTranscript x y (m + 1) hm i =
      P.partialTranscript x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩ := by
  simp [PrivateOutputProtocol.partialTranscript_succ, hi]

/-- The last bit (at index $m$) of the length-$(m + 1)$ partial transcript is the round-$m$ step
bit applied to the length-$m$ partial transcript. -/
@[simp] lemma PrivateOutputProtocol.partialTranscript_succ_self
    (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c) :
    P.partialTranscript x y (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      P.stepBit x y ⟨m, hm⟩ (P.partialTranscript x y m (Nat.le_of_succ_le hm)) := by
  simp [PrivateOutputProtocol.partialTranscript_succ]

/-- Complete $c$-bit transcript $\tau_P(x, y)$ generated by $P$ on inputs $(x, y)$. -/
@[expose] def PrivateOutputProtocol.transcript (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y) :
    Fin c → Bool :=
  P.partialTranscript x y c le_rfl

/-- Definitional equality relating `PrivateOutputProtocol.transcript` to `partialTranscript`. -/
lemma PrivateOutputProtocol.transcript_eq (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y) :
    P.transcript x y = P.partialTranscript x y c le_rfl := rfl

/-- Output value produced by a one-party-output protocol $P$ on $(x, y) \in X \times Y$. -/
@[expose] def PrivateOutputProtocol.run (P : PrivateOutputProtocol X Y Z c) (x : X) (y : Y) : Z :=
  if P.aliceOutputs (P.transcript x y) then P.outAlice x (P.transcript x y)
  else P.outBob y (P.transcript x y)

/-- Evaluation formula for `PrivateOutputProtocol.run`. -/
@[simp, grind =] lemma PrivateOutputProtocol.run_eq (P : PrivateOutputProtocol X Y Z c)
    (x : X) (y : Y) :
    P.run x y =
      if P.aliceOutputs (P.transcript x y) then P.outAlice x (P.transcript x y)
      else P.outBob y (P.transcript x y) := rfl

/-- A one-party-output protocol $P$ computes $f : X \times Y \to Z$ if $P(x, y) = f(x, y)$ for all
$(x, y) \in X \times Y$. -/
@[expose] def PrivateOutputProtocol.Computes (P : PrivateOutputProtocol X Y Z c)
    (f : X × Y → Z) : Prop :=
  ∀ x y, P.run x y = f (x, y)

/-- Definitional equality unfolding `PrivateOutputProtocol.Computes`. -/
lemma PrivateOutputProtocol.computes_def (P : PrivateOutputProtocol X Y Z c) (f : X × Y → Z) :
    P.Computes f = ∀ x y, P.run x y = f (x, y) := rfl

/-- Pointwise characterization of `PrivateOutputProtocol.Computes`. -/
@[simp, grind =] lemma PrivateOutputProtocol.computes_iff
    {P : PrivateOutputProtocol X Y Z c} {f : X × Y → Z} :
    P.Computes f ↔ ∀ x y, P.run x y = f (x, y) := Iff.rfl

/-- The transcript fiber $R_\tau := \{(x, y) \in X \times Y \mid \tau_P(x, y) = \tau\}$. -/
@[expose] def PrivateOutputProtocol.transcriptFiber (P : PrivateOutputProtocol X Y Z c)
    (τ : Fin c → Bool) : Set (X × Y) :=
  {p : X × Y | P.transcript p.1 p.2 = τ}

/-- Definitional equality unfolding `PrivateOutputProtocol.transcriptFiber`. -/
lemma PrivateOutputProtocol.transcriptFiber_def (P : PrivateOutputProtocol X Y Z c)
    (τ : Fin c → Bool) :
    P.transcriptFiber τ = {p : X × Y | P.transcript p.1 p.2 = τ} := rfl

/-- Membership characterization of `PrivateOutputProtocol.transcriptFiber`. -/
@[simp, grind =] lemma PrivateOutputProtocol.mem_transcriptFiber
    {P : PrivateOutputProtocol X Y Z c} {τ : Fin c → Bool} {p : X × Y} :
    p ∈ P.transcriptFiber τ ↔ P.transcript p.1 p.2 = τ := Iff.rfl

end PrivateOutputProtocols

/-! ### Cross-Closure, Transcript Rectangle Partition, and Fooling-Set Lower Bounds -/

section RectangleAndFoolingBounds

variable {X Y Z : Type*} {c : ℕ}

private lemma PrivateOutputProtocol.partialTranscript_prefix_of_succ_eq
    (P : PrivateOutputProtocol X Y Z c) {x : X} {y : Y} {m : ℕ} {hm : m + 1 ≤ c}
    {σ : Fin (m + 1) → Bool} (h : P.partialTranscript x y (m + 1) hm = σ) :
    P.partialTranscript x y m (Nat.le_of_succ_le hm) =
      fun j ↦ σ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
  ext j
  have hj := congr_fun h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  rwa [P.partialTranscript_succ_lt x y m hm (i := ⟨j.1, Nat.lt_succ_of_lt j.2⟩) j.2] at hj

/-- Every length-$m$ partial-transcript fiber of an adaptive one-party-output protocol $P$ is
cross-closed. -/
theorem PrivateOutputProtocol.isCrossClosed_partialTranscript_eq
    (P : PrivateOutputProtocol X Y Z c) (m : ℕ) (hm : m ≤ c) (σ : Fin m → Bool) :
    IsCrossClosed {p : X × Y | P.partialTranscript p.1 p.2 m hm = σ} := by
  induction m with
  | zero =>
    intro x₁ _ _ y₂ h₁ _
    change P.partialTranscript x₁ y₂ 0 hm = σ
    simpa using h₁
  | succ m ih =>
    intro x₁ x₂ y₁ y₂ h₁ h₂
    change P.partialTranscript x₁ y₁ (m + 1) hm = σ at h₁
    change P.partialTranscript x₂ y₂ (m + 1) hm = σ at h₂
    change P.partialTranscript x₁ y₂ (m + 1) hm = σ
    let hm' : m ≤ c := Nat.le_of_succ_le hm
    let σPrev : Fin m → Bool := fun j ↦ σ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    -- Step: match the length-m prefix via the induction hypothesis.
    have h₁Prev : P.partialTranscript x₁ y₁ m hm' = σPrev :=
      P.partialTranscript_prefix_of_succ_eq h₁
    have h₂Prev : P.partialTranscript x₂ y₂ m hm' = σPrev :=
      P.partialTranscript_prefix_of_succ_eq h₂
    have h₁₂Prev : P.partialTranscript x₁ y₂ m hm' = σPrev := ih hm' σPrev h₁Prev h₂Prev
    -- Step: verify entry i < m by prefix agreement and entry m by the active speaker's bit.
    ext i
    by_cases hi : i.1 < m
    · rw [P.partialTranscript_succ_lt x₁ y₂ m hm hi, h₁₂Prev]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [P.partialTranscript_succ_self x₁ y₂ m hm, h₁₂Prev]
      cases hspeak : P.aliceSpeaks ⟨m, hm⟩ σPrev
      · have hb := congr_fun h₂ ⟨m, Nat.lt_succ_self m⟩
        rw [P.partialTranscript_succ_self x₂ y₂ m hm, h₂Prev] at hb
        simpa [PrivateOutputProtocol.stepBit_eq, hspeak] using hb
      · have ha := congr_fun h₁ ⟨m, Nat.lt_succ_self m⟩
        rw [P.partialTranscript_succ_self x₁ y₁ m hm, h₁Prev] at ha
        simpa [PrivateOutputProtocol.stepBit_eq, hspeak] using ha

/-- Every complete transcript fiber of a one-party-output protocol is cross-closed. -/
theorem PrivateOutputProtocol.isCrossClosed_transcriptFiber
    (P : PrivateOutputProtocol X Y Z c) (τ : Fin c → Bool) :
    IsCrossClosed (P.transcriptFiber τ) := P.isCrossClosed_partialTranscript_eq c le_rfl τ

/-- **One-Party-Output Transcript Rectangle Theorem**: every complete transcript fiber of a
one-party-output protocol is a combinatorial rectangle in $X \times Y$. -/
theorem PrivateOutputProtocol.isCombRectangle_transcriptFiber
    (P : PrivateOutputProtocol X Y Z c) (τ : Fin c → Bool) :
    IsCombRectangle (P.transcriptFiber τ) :=
  isCombRectangle_iff_isCrossClosed.mpr (P.isCrossClosed_transcriptFiber τ)

/-- Complete transcript fibers of $P$ cover the full product space $X \times Y$. -/
theorem PrivateOutputProtocol.iUnion_transcriptFiber (P : PrivateOutputProtocol X Y Z c) :
    (⋃ τ : Fin c → Bool, P.transcriptFiber τ) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ⟨P.transcript p.1 p.2, rfl⟩

/-- Distinct complete transcript fibers of $P$ are pairwise disjoint. -/
theorem PrivateOutputProtocol.pairwise_disjoint_transcriptFiber
    (P : PrivateOutputProtocol X Y Z c) :
    Pairwise (Function.onFun Disjoint P.transcriptFiber) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- On a transcript fiber where Alice outputs (`P.aliceOutputs τ = true`), $P(x, y)$ evaluates
via `P.outAlice x τ`. -/
theorem PrivateOutputProtocol.run_eq_outAlice_of_mem_transcriptFiber
    {P : PrivateOutputProtocol X Y Z c} {τ : Fin c → Bool} {p : X × Y}
    (hp : p ∈ P.transcriptFiber τ) (hA : P.aliceOutputs τ = true) :
    P.run p.1 p.2 = P.outAlice p.1 τ := by rw [run_eq, mem_transcriptFiber.mp hp, hA]; rfl

/-- On a transcript fiber where Bob outputs (`P.aliceOutputs τ = false`), $P(x, y)$ evaluates
via `P.outBob y τ`. -/
theorem PrivateOutputProtocol.run_eq_outBob_of_mem_transcriptFiber
    {P : PrivateOutputProtocol X Y Z c} {τ : Fin c → Bool} {p : X × Y}
    (hp : p ∈ P.transcriptFiber τ) (hB : P.aliceOutputs τ = false) :
    P.run p.1 p.2 = P.outBob p.2 τ := by rw [run_eq, mem_transcriptFiber.mp hp, hB]; rfl

/-- Every transcript fiber of a one-party-output protocol computing $f$ meets any fooling set for
$f$ in at most one point. -/
theorem PrivateOutputProtocol.subsingleton_inter_transcriptFiber_of_isFoolingSet
    {P : PrivateOutputProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f)
    (τ : Fin c → Bool) {F : Set (X × Y)} (hF : IsFoolingSet f F) :
    (P.transcriptFiber τ ∩ F).Subsingleton := by
  have hcc : IsCrossClosed (P.transcriptFiber τ) := P.isCrossClosed_transcriptFiber τ
  rcases hF with ⟨z₀, hval, hsep⟩; intro p₁ hp₁ p₂ hp₂; by_contra hne
  have h12 : (p₁.1, p₂.2) ∈ P.transcriptFiber τ := hcc hp₁.1 hp₂.1
  have h21 : (p₂.1, p₁.2) ∈ P.transcriptFiber τ := hcc hp₂.1 hp₁.1
  cases hA : P.aliceOutputs τ
  · have hf₁ : f (p₁.1, p₂.2) = z₀ := by
      rw [← hP p₁.1 p₂.2, P.run_eq_outBob_of_mem_transcriptFiber h12 hA,
        ← P.run_eq_outBob_of_mem_transcriptFiber hp₂.1 hA, hP p₂.1 p₂.2, hval p₂ hp₂.2]
    have hf₂ : f (p₂.1, p₁.2) = z₀ := by
      rw [← hP p₂.1 p₁.2, P.run_eq_outBob_of_mem_transcriptFiber h21 hA,
        ← P.run_eq_outBob_of_mem_transcriptFiber hp₁.1 hA, hP p₁.1 p₁.2, hval p₁ hp₁.2]
    exact (hsep p₁ hp₁.2 p₂ hp₂.2 hne).elim (· hf₁) (· hf₂)
  · have hf₁ : f (p₁.1, p₂.2) = z₀ := by
      rw [← hP p₁.1 p₂.2, P.run_eq_outAlice_of_mem_transcriptFiber h12 hA,
        ← P.run_eq_outAlice_of_mem_transcriptFiber hp₁.1 hA, hP p₁.1 p₁.2, hval p₁ hp₁.2]
    have hf₂ : f (p₂.1, p₁.2) = z₀ := by
      rw [← hP p₂.1 p₁.2, P.run_eq_outAlice_of_mem_transcriptFiber h21 hA,
        ← P.run_eq_outAlice_of_mem_transcriptFiber hp₂.1 hA, hP p₂.1 p₂.2, hval p₂ hp₂.2]
    exact (hsep p₁ hp₁.2 p₂ hp₂.2 hne).elim (· hf₁) (· hf₂)

/-- **Fooling-Set Cardinality Bound for One-Party-Output Protocols**: if a $c$-bit protocol $P$
computes $f$ and $F \subseteq X \times Y$ is a finite fooling set for $f$, then $|F| \le 2^c$. -/
theorem PrivateOutputProtocol.card_foolingSet_le_two_pow
    {P : PrivateOutputProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) : F.card ≤ 2 ^ c := by
  classical
  have hinj : Set.InjOn (fun p : X × Y ↦ P.transcript p.1 p.2) (F : Set (X × Y)) := by
    intro _ hp₁ _ hp₂ heq
    exact P.subsingleton_inter_transcriptFiber_of_isFoolingSet hP (P.transcript _ _) hF
      ⟨rfl, hp₁⟩ ⟨heq.symm, hp₂⟩
  calc F.card = (F.image (fun p : X × Y ↦ P.transcript p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin c → Bool) := Finset.card_le_univ _
    _ = 2 ^ c := by simp

/-- **Fooling-Set Ceiling-Logarithm Lower Bound**: if a $c$-bit one-party-output protocol $P$
computes $f$ and $F$ is a finite fooling set for $f$, then `Nat.clog 2 F.card ≤ c`. -/
theorem PrivateOutputProtocol.clog_card_le_of_computes
    {P : PrivateOutputProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) : Nat.clog 2 F.card ≤ c :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (P.card_foolingSet_le_two_pow hP hF)

/-- **Fooling-Set Real-Logarithm Lower Bound**: if a $c$-bit one-party-output protocol $P$
computes $f$ and $F$ is a finite fooling set for $f$, then `Real.logb 2 (F.card : ℝ) ≤ c`. -/
theorem PrivateOutputProtocol.logb_card_le_of_computes
    {P : PrivateOutputProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) :
    Real.logb 2 (F.card : ℝ) ≤ c := by
  by_cases hcard : F.card = 0
  · simp [hcard]
  · refine (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))).mpr ?_
    rw [Real.rpow_natCast]; exact_mod_cast P.card_foolingSet_le_two_pow hP hF

end RectangleAndFoolingBounds

/-! ### Deterministic Communication Complexity and Guarded Bounds -/

section ComplexityDefinitions

variable {X Y Z : Type*} {c : ℕ}

/-- Predicate asserting that $f : X \times Y \to Z$ admits a $c$-bit deterministic one-party-output
communication protocol. -/
@[expose] def HasPrivateOutputComplexity (f : X × Y → Z) (c : ℕ) : Prop :=
  ∃ P : PrivateOutputProtocol X Y Z c, P.Computes f

/-- Definitional equality unfolding `HasPrivateOutputComplexity`. -/
lemma hasPrivateOutputComplexity_def (f : X × Y → Z) (c : ℕ) :
    HasPrivateOutputComplexity f c = ∃ P : PrivateOutputProtocol X Y Z c, P.Computes f := rfl

/-- Characterization of `HasPrivateOutputComplexity`. -/
@[simp, grind =] lemma hasPrivateOutputComplexity_iff {f : X × Y → Z} {c : ℕ} :
    HasPrivateOutputComplexity f c ↔ ∃ P : PrivateOutputProtocol X Y Z c, P.Computes f := Iff.rfl

/-- Deterministic two-player communication complexity $D(f)$ in the one-party-output model. -/
@[expose] noncomputable def privateOutputComplexity (f : X × Y → Z) : ℕ :=
  sInf {c : ℕ | HasPrivateOutputComplexity f c}

/-- Definitional equality unfolding `privateOutputComplexity`. -/
lemma privateOutputComplexity_def (f : X × Y → Z) :
    privateOutputComplexity f = sInf {c : ℕ | HasPrivateOutputComplexity f c} := rfl

/-- Any $c$-bit one-party-output protocol computing $f$ yields `privateOutputComplexity f ≤ c`. -/
lemma privateOutputComplexity_le_of_computes {P : PrivateOutputProtocol X Y Z c}
    {f : X × Y → Z} (hP : P.Computes f) : privateOutputComplexity f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- Whenever $f$ admits some finite-bit protocol, `privateOutputComplexity f` is achieved by a
protocol computing $f$. -/
lemma exists_computes_privateOutputComplexity {f : X × Y → Z}
    (hf : ∃ c, HasPrivateOutputComplexity f c) :
    HasPrivateOutputComplexity f (privateOutputComplexity f) :=
  Nat.sInf_mem (show Set.Nonempty {c : ℕ | HasPrivateOutputComplexity f c} from hf)

/-- If $f$ admits a finite-bit protocol and no protocol of cost $< b$ computes $f$, then
`b ≤ privateOutputComplexity f`. -/
lemma le_privateOutputComplexity_of_forall_not_computes {f : X × Y → Z} {b : ℕ}
    (hEx : ∃ c, HasPrivateOutputComplexity f c)
    (hLow : ∀ c < b, ¬ HasPrivateOutputComplexity f c) :
    b ≤ privateOutputComplexity f := by
  refine le_csInf hEx fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- **Fooling-Set Bound on Deterministic Complexity**: if $f$ admits a finite-bit protocol and $F$
is a finite fooling set for $f$, then $|F| \le 2^{D(f)}$. -/
theorem card_foolingSet_le_two_pow_complexity {f : X × Y → Z}
    (hEx : ∃ c, HasPrivateOutputComplexity f c) {F : Finset (X × Y)}
    (hF : IsFoolingSet f (F : Set (X × Y))) :
    F.card ≤ 2 ^ privateOutputComplexity f := by
  obtain ⟨P, hP⟩ := exists_computes_privateOutputComplexity hEx
  exact P.card_foolingSet_le_two_pow hP hF

/-- **Fooling-Set Ceiling-Logarithm Complexity Lower Bound**: if $f$ admits a finite-bit protocol
and $F$ is a finite fooling set for $f$, then `Nat.clog 2 F.card ≤ privateOutputComplexity f`. -/
theorem clog_card_le_privateOutputComplexity {f : X × Y → Z}
    (hEx : ∃ c, HasPrivateOutputComplexity f c) {F : Finset (X × Y)}
    (hF : IsFoolingSet f (F : Set (X × Y))) :
    Nat.clog 2 F.card ≤ privateOutputComplexity f := by
  obtain ⟨P, hP⟩ := exists_computes_privateOutputComplexity hEx
  exact P.clog_card_le_of_computes hP hF

/-- **Fooling-Set Real-Logarithm Complexity Lower Bound**: if $f$ admits a finite-bit protocol and
$F$ is a finite fooling set for $f$, then `Real.logb 2 (F.card : ℝ) ≤ privateOutputComplexity f`.
-/
theorem logb_card_le_privateOutputComplexity {f : X × Y → Z}
    (hEx : ∃ c, HasPrivateOutputComplexity f c) {F : Finset (X × Y)}
    (hF : IsFoolingSet f (F : Set (X × Y))) :
    Real.logb 2 (F.card : ℝ) ≤ privateOutputComplexity f := by
  obtain ⟨P, hP⟩ := exists_computes_privateOutputComplexity hEx
  exact P.logb_card_le_of_computes hP hF

end ComplexityDefinitions

/-! ### Protocol Bridges, Finite Encodings, and Protocol Composition -/

section BridgesAndReductions

variable {X Y Z : Type*} {c k : ℕ}

/-- Canonical embedding of a public-output interactive blackboard protocol into a one-party-output
protocol where Alice outputs the public transcript value `P.out τ`. -/
@[expose] def InteractiveProtocol.toPrivateOutputProtocol (P : InteractiveProtocol X Y Z c) :
    PrivateOutputProtocol X Y Z c where
  aliceSpeaks := P.aliceSpeaks
  aliceBit := P.aliceBit
  bobBit := P.bobBit
  aliceOutputs _ := true
  outAlice _ τ := P.out τ
  outBob _ τ := P.out τ

/-- Definitional equality unfolding `InteractiveProtocol.toPrivateOutputProtocol`. -/
lemma InteractiveProtocol.toPrivateOutputProtocol_def (P : InteractiveProtocol X Y Z c) :
    P.toPrivateOutputProtocol =
      { aliceSpeaks := P.aliceSpeaks, aliceBit := P.aliceBit, bobBit := P.bobBit,
        aliceOutputs := fun _ ↦ true, outAlice := fun _ τ ↦ P.out τ,
        outBob := fun _ τ ↦ P.out τ } := rfl

private lemma InteractiveProtocol.partialTranscript_toPrivateOutputProtocol
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ c),
      P.toPrivateOutputProtocol.partialTranscript x y m hm = P.partialTranscript x y m hm := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    ext i
    by_cases hi : i.1 < m
    · rw [PrivateOutputProtocol.partialTranscript_succ_lt _ x y m hm hi,
        InteractiveProtocol.partialTranscript_succ_lt _ x y m hm hi, ih]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [PrivateOutputProtocol.partialTranscript_succ_self,
        InteractiveProtocol.partialTranscript_succ_self, PrivateOutputProtocol.stepBit_eq,
        InteractiveProtocol.stepBit_eq, ih]
      rfl

/-- The canonical embedding `InteractiveProtocol.toPrivateOutputProtocol` preserves outputs. -/
@[grind =] lemma InteractiveProtocol.run_toPrivateOutputProtocol
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    P.toPrivateOutputProtocol.run x y = P.run x y := by
  have htr : P.toPrivateOutputProtocol.transcript x y = P.transcript x y :=
    P.partialTranscript_toPrivateOutputProtocol x y c le_rfl
  rw [PrivateOutputProtocol.run_eq, InteractiveProtocol.run_eq, htr]
  rfl

/-- An interactive blackboard protocol computes $f$ iff its one-party-output embedding computes
$f$. -/
@[grind =] lemma InteractiveProtocol.computes_toPrivateOutputProtocol_iff
    {P : InteractiveProtocol X Y Z c} {f : X × Y → Z} :
    P.toPrivateOutputProtocol.Computes f ↔ P.Computes f := by
  simp_rw [PrivateOutputProtocol.computes_iff, InteractiveProtocol.computes_iff,
    InteractiveProtocol.run_toPrivateOutputProtocol]

/-- Any $c$-bit interactive blackboard protocol computing $f$ witnesses
`HasPrivateOutputComplexity f c`. -/
lemma hasPrivateOutputComplexity_of_computes {P : InteractiveProtocol X Y Z c}
    {f : X × Y → Z} (hP : P.Computes f) : HasPrivateOutputComplexity f c :=
  ⟨P.toPrivateOutputProtocol, P.computes_toPrivateOutputProtocol_iff.mpr hP⟩

/-- Deterministic $k$-bit one-way protocol in which Alice transmits `enc x : Fin k → Bool` and Bob
computes `dec (enc x, y)`. -/
@[expose] noncomputable def PrivateOutputProtocol.ofFinBitsAlice [Nonempty Z]
    (enc : X → (Fin k → Bool)) (dec : (Fin k → Bool) × Y → Z) :
    PrivateOutputProtocol X Y Z k where
  aliceSpeaks _ _ := true
  aliceBit t x _ := enc x t
  bobBit _ _ _ := false
  aliceOutputs _ := false
  outAlice _ _ := Classical.arbitrary Z
  outBob y τ := dec (τ, y)

private lemma PrivateOutputProtocol.partialTranscript_ofFinBitsAlice [Nonempty Z]
    (enc : X → (Fin k → Bool)) (dec : (Fin k → Bool) × Y → Z) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ k) (i : Fin m),
      (PrivateOutputProtocol.ofFinBitsAlice enc dec).partialTranscript x y m hm i =
        enc x ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    by_cases hi : i.1 < m
    · rw [partialTranscript_succ_lt _ x y m hm hi]
      exact ih (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [partialTranscript_succ_self, stepBit_eq]
      rfl

/-- Executing `PrivateOutputProtocol.ofFinBitsAlice enc dec` on $(x, y)$ yields `dec (enc x, y)`. -/
@[grind =] theorem PrivateOutputProtocol.run_ofFinBitsAlice [Nonempty Z]
    (enc : X → (Fin k → Bool)) (dec : (Fin k → Bool) × Y → Z) (x : X) (y : Y) :
    (PrivateOutputProtocol.ofFinBitsAlice enc dec).run x y = dec (enc x, y) := by
  have htr : (PrivateOutputProtocol.ofFinBitsAlice enc dec).transcript x y = enc x := by
    ext i
    exact PrivateOutputProtocol.partialTranscript_ofFinBitsAlice enc dec x y k le_rfl i
  rw [run_eq, htr]
  rfl

/-- Deterministic $k$-bit one-way protocol in which Bob transmits `enc y : Fin k → Bool` and Alice
computes `dec (x, enc y)`. -/
@[expose] noncomputable def PrivateOutputProtocol.ofFinBitsBob [Nonempty Z]
    (enc : Y → (Fin k → Bool)) (dec : X × (Fin k → Bool) → Z) :
    PrivateOutputProtocol X Y Z k where
  aliceSpeaks _ _ := false
  aliceBit _ _ _ := false
  bobBit t y _ := enc y t
  aliceOutputs _ := true
  outAlice x τ := dec (x, τ)
  outBob _ _ := Classical.arbitrary Z

private lemma PrivateOutputProtocol.partialTranscript_ofFinBitsBob [Nonempty Z]
    (enc : Y → (Fin k → Bool)) (dec : X × (Fin k → Bool) → Z) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ k) (i : Fin m),
      (PrivateOutputProtocol.ofFinBitsBob enc dec).partialTranscript x y m hm i =
        enc y ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    by_cases hi : i.1 < m
    · rw [partialTranscript_succ_lt _ x y m hm hi]
      exact ih (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [partialTranscript_succ_self, stepBit_eq]
      rfl

/-- Executing `PrivateOutputProtocol.ofFinBitsBob enc dec` on $(x, y)$ yields `dec (x, enc y)`. -/
@[grind =] theorem PrivateOutputProtocol.run_ofFinBitsBob [Nonempty Z]
    (enc : Y → (Fin k → Bool)) (dec : X × (Fin k → Bool) → Z) (x : X) (y : Y) :
    (PrivateOutputProtocol.ofFinBitsBob enc dec).run x y = dec (x, enc y) := by
  have htr : (PrivateOutputProtocol.ofFinBitsBob enc dec).transcript x y = enc y := by
    ext i
    exact PrivateOutputProtocol.partialTranscript_ofFinBitsBob enc dec x y k le_rfl i
  rw [run_eq, htr]
  rfl

/-- Canonical bit-string encoding of a finite type `M` into `Fin (Nat.clog 2 (Fintype.card M))
→ Bool`. -/
@[expose] noncomputable def PrivateOutputProtocol.finBitsOfFintype {M : Type*} [Fintype M]
    (m : M) : Fin (Nat.clog 2 (Fintype.card M)) → Bool :=
  fun i ↦ finTwoEquiv
    (finFunctionFinEquiv.symm
      (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card M))
        (Fintype.equivFin M m)) i)

/-- The canonical bit-string encoding `PrivateOutputProtocol.finBitsOfFintype` is injective. -/
lemma PrivateOutputProtocol.finBitsOfFintype_injective {M : Type*} [Fintype M] :
    Function.Injective (PrivateOutputProtocol.finBitsOfFintype (M := M)) := by
  intro m₁ m₂ h
  have h1 : finFunctionFinEquiv.symm
      (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card M))
        (Fintype.equivFin M m₁)) =
      finFunctionFinEquiv.symm
        (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card M))
          (Fintype.equivFin M m₂)) := by
    ext i
    exact congrArg Fin.val (finTwoEquiv.injective (congr_fun h i))
  have h2 := finFunctionFinEquiv.symm.injective h1
  exact (Fintype.equivFin M).injective
    (Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val h2))

/-- Left-inverse decoder from `Fin (Nat.clog 2 (Fintype.card M)) → Bool` back to a nonempty
finite type `M`. -/
@[expose] noncomputable def PrivateOutputProtocol.fintypeOfFinBits {M : Type*} [Fintype M]
    [Nonempty M] : (Fin (Nat.clog 2 (Fintype.card M)) → Bool) → M :=
  Function.invFun PrivateOutputProtocol.finBitsOfFintype

/-- Decoding `PrivateOutputProtocol.finBitsOfFintype m` recovers `m : M`. -/
lemma PrivateOutputProtocol.fintypeOfFinBits_finBitsOfFintype
    {M : Type*} [Fintype M] [Nonempty M] (m : M) :
    PrivateOutputProtocol.fintypeOfFinBits (PrivateOutputProtocol.finBitsOfFintype m) = m :=
  Function.leftInverse_invFun PrivateOutputProtocol.finBitsOfFintype_injective m

/-- Deterministic one-way protocol of cost `Nat.clog 2 (Fintype.card M)` in which Bob sends an
encoding of `msg y : M` and Alice evaluates `dec (x, msg y)`. -/
@[expose] noncomputable def PrivateOutputProtocol.ofFintypeBob {M : Type*} [Fintype M] [Nonempty Z]
    (msg : Y → M) (dec : X × M → Z) :
    PrivateOutputProtocol X Y Z (Nat.clog 2 (Fintype.card M)) :=
  ofFinBitsBob (fun y ↦ PrivateOutputProtocol.finBitsOfFintype (msg y)) fun p ↦
    @dite _ (Nonempty M) (Classical.propDecidable _)
      (fun hM ↦ dec (p.1, @PrivateOutputProtocol.fintypeOfFinBits M _ hM p.2))
      (fun _ ↦ Classical.arbitrary Z)

/-- Executing `PrivateOutputProtocol.ofFintypeBob msg dec` on $(x, y)$ yields `dec (x, msg y)`. -/
@[grind =] theorem PrivateOutputProtocol.run_ofFintypeBob {M : Type*} [Fintype M] [Nonempty Z]
    (msg : Y → M) (dec : X × M → Z) (x : X) (y : Y) :
    (PrivateOutputProtocol.ofFintypeBob msg dec).run x y = dec (x, msg y) := by
  rw [ofFintypeBob, run_ofFinBitsBob]
  have hM : Nonempty M := ⟨msg y⟩
  simp [dite_eq_left_of_eq_true (eq_true hM), @fintypeOfFinBits_finBitsOfFintype M _ hM (msg y)]

/-- Deterministic one-way protocol of cost `Nat.clog 2 (Fintype.card M)` in which Alice sends an
encoding of `msg x : M` and Bob evaluates `dec (msg x, y)`. -/
@[expose] noncomputable def PrivateOutputProtocol.ofFintypeAlice {M : Type*} [Fintype M]
    [Nonempty Z] (msg : X → M) (dec : M × Y → Z) :
    PrivateOutputProtocol X Y Z (Nat.clog 2 (Fintype.card M)) :=
  ofFinBitsAlice (fun x ↦ PrivateOutputProtocol.finBitsOfFintype (msg x)) fun p ↦
    @dite _ (Nonempty M) (Classical.propDecidable _)
      (fun hM ↦ dec (@PrivateOutputProtocol.fintypeOfFinBits M _ hM p.1, p.2))
      (fun _ ↦ Classical.arbitrary Z)

/-- Executing `PrivateOutputProtocol.ofFintypeAlice msg dec` on $(x, y)$ yields
`dec (msg x, y)`. -/
@[grind =] theorem PrivateOutputProtocol.run_ofFintypeAlice {M : Type*} [Fintype M] [Nonempty Z]
    (msg : X → M) (dec : M × Y → Z) (x : X) (y : Y) :
    (PrivateOutputProtocol.ofFintypeAlice msg dec).run x y = dec (msg x, y) := by
  rw [ofFintypeAlice, run_ofFinBitsAlice]
  have hM : Nonempty M := ⟨msg x⟩
  simp [dite_eq_left_of_eq_true (eq_true hM), @fintypeOfFinBits_finBitsOfFintype M _ hM (msg x)]

/-- Conversion of a one-way protocol `OneWayProtocol X Y Z M` with finite message space $M$ into a
`PrivateOutputProtocol` of bit cost `Nat.clog 2 (Fintype.card M)`. -/
@[expose] noncomputable def PrivateOutputProtocol.ofOneWayAlice {M : Type*} [Fintype M] [Nonempty Z]
    (P : OneWayProtocol X Y Z M) :
    PrivateOutputProtocol X Y Z (Nat.clog 2 (Fintype.card M)) :=
  ofFintypeAlice P.enc P.dec

/-- `PrivateOutputProtocol.ofOneWayAlice P` evaluates identically to `P.run`. -/
@[grind =] lemma PrivateOutputProtocol.run_ofOneWayAlice {M : Type*} [Fintype M] [Nonempty Z]
    (P : OneWayProtocol X Y Z M) (x : X) (y : Y) :
    (PrivateOutputProtocol.ofOneWayAlice P).run x y = P.run x y :=
  run_ofFintypeAlice P.enc P.dec x y

/-- A one-way protocol $P$ computes $f$ iff `PrivateOutputProtocol.ofOneWayAlice P` computes $f$. -/
@[grind =] lemma PrivateOutputProtocol.computes_ofOneWayAlice_iff {M : Type*} [Fintype M]
    [Nonempty Z] {P : OneWayProtocol X Y Z M} {f : X × Y → Z} :
    (PrivateOutputProtocol.ofOneWayAlice P).Computes f ↔ P.Computes f := by
  simp_rw [PrivateOutputProtocol.computes_iff, OneWayProtocol.computes_iff,
    PrivateOutputProtocol.run_ofOneWayAlice]

/-- Any function $f : X \times Y \to Z$ on finite left domain $X$ and nonempty codomain $Z$ has
a protocol of cost `Nat.clog 2 (Fintype.card X)`. -/
theorem hasPrivateOutputComplexity_clog_of_fintype_left [Fintype X] [Nonempty Z]
    (f : X × Y → Z) : HasPrivateOutputComplexity f (Nat.clog 2 (Fintype.card X)) :=
  ⟨PrivateOutputProtocol.ofFintypeAlice id f,
    fun x y ↦ PrivateOutputProtocol.run_ofFintypeAlice id f x y⟩

/-- Any function $f : X \times Y \to Z$ on finite right domain $Y$ and nonempty codomain $Z$ has
a protocol of cost `Nat.clog 2 (Fintype.card Y)`. -/
theorem hasPrivateOutputComplexity_clog_of_fintype_right [Fintype Y] [Nonempty Z]
    (f : X × Y → Z) : HasPrivateOutputComplexity f (Nat.clog 2 (Fintype.card Y)) :=
  ⟨PrivateOutputProtocol.ofFintypeBob id f,
    fun x y ↦ PrivateOutputProtocol.run_ofFintypeBob id f x y⟩

private lemma privateOutputComplexity_eq_zero_of_isEmpty_codomain
    (hZ : IsEmpty Z) (f : X × Y → Z) : privateOutputComplexity f = 0 := by
  by_cases hX : Nonempty X
  · have hEmpty : {c : ℕ | HasPrivateOutputComplexity f c} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, _⟩
      exact hZ.false (P.outAlice hX.some (fun _ ↦ false))
    rw [privateOutputComplexity_def, hEmpty, Nat.sInf_empty]
  · by_cases hY : Nonempty Y
    · have hEmpty : {c : ℕ | HasPrivateOutputComplexity f c} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨P, _⟩
        exact hZ.false (P.outBob hY.some (fun _ ↦ false))
      rw [privateOutputComplexity_def, hEmpty, Nat.sInf_empty]
    · have h0 : HasPrivateOutputComplexity f 0 :=
        ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ true,
          fun x _ ↦ False.elim (hX ⟨x⟩), fun y _ ↦ False.elim (hY ⟨y⟩)⟩,
          fun x _ ↦ False.elim (hX ⟨x⟩)⟩
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Trivial right-input upper bound `privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card Y)`. -/
theorem privateOutputComplexity_le_clog_of_fintype_right [Fintype Y] (f : X × Y → Z) :
    privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card Y) := by
  by_cases hZ : Nonempty Z
  · exact Nat.sInf_le (hasPrivateOutputComplexity_clog_of_fintype_right f)
  · rw [privateOutputComplexity_eq_zero_of_isEmpty_codomain ⟨fun z ↦ hZ ⟨z⟩⟩ f]
    exact Nat.zero_le _

/-- Trivial left-input upper bound `privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card X)`. -/
theorem privateOutputComplexity_le_clog_of_fintype_left [Fintype X] (f : X × Y → Z) :
    privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card X) := by
  by_cases hZ : Nonempty Z
  · exact Nat.sInf_le (hasPrivateOutputComplexity_clog_of_fintype_left f)
  · rw [privateOutputComplexity_eq_zero_of_isEmpty_codomain ⟨fun z ↦ hZ ⟨z⟩⟩ f]
    exact Nat.zero_le _

/-- Factoring bound: if $f(x, y) = \mathrm{dec}(x, \mathrm{msg}(y))$ through a finite message type
$M$, then `privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card M)`. -/
theorem privateOutputComplexity_le_clog_of_factor_right {M : Type*} [Fintype M]
    {f : X × Y → Z} (msg : Y → M) (dec : X × M → Z)
    (hdec : ∀ x y, f (x, y) = dec (x, msg y)) :
    privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card M) := by
  by_cases hZ : Nonempty Z
  · refine privateOutputComplexity_le_of_computes
      (P := PrivateOutputProtocol.ofFintypeBob msg dec) fun x y ↦ ?_
    rw [PrivateOutputProtocol.run_ofFintypeBob, hdec]
  · rw [privateOutputComplexity_eq_zero_of_isEmpty_codomain ⟨fun z ↦ hZ ⟨z⟩⟩ f]
    exact Nat.zero_le _

/-- Adaptive protocol composition by prepending a $k$-bit message from Bob: Bob transmits
`msg y : Fin k → Bool`, and both players then execute $P$ on `(mapA x (msg y), mapB y)`. -/
@[expose] def PrivateOutputProtocol.prependBobBits {X' Y' : Type*}
    (msg : Y → (Fin k → Bool)) (mapA : X → (Fin k → Bool) → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) : PrivateOutputProtocol X Y Z (k + c) where
  aliceSpeaks t hist :=
    if ht : t.1 < k then false
    else P.aliceSpeaks ⟨t.1 - k, by omega⟩
      (fun j ↦ hist ⟨k + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 k)
        (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le⟩)
  aliceBit t x hist :=
    if ht : t.1 < k then false
    else P.aliceBit ⟨t.1 - k, by omega⟩
      (mapA x (fun j ↦ hist ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)⟩))
      (fun j ↦ hist ⟨k + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 k)
        (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le⟩)
  bobBit t y hist :=
    if ht : t.1 < k then msg y ⟨t.1, ht⟩
    else P.bobBit ⟨t.1 - k, by omega⟩ (mapB y)
      (fun j ↦ hist ⟨k + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 k)
        (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le⟩)
  aliceOutputs τ := P.aliceOutputs (fun j ↦ τ ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)
  outAlice x τ :=
    P.outAlice (mapA x (fun i ↦ τ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k c)⟩))
      (fun j ↦ τ ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)
  outBob y τ := P.outBob (mapB y) (fun j ↦ τ ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)

private lemma add_lt_of_lt_sub_le {k m u : ℕ} (hkm : k ≤ m) (hu : u < m - k) : k + u < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu k) (Nat.add_sub_of_le hkm).le

private lemma heq_fin_fun_apply {c : ℕ} {β : Type*}
    (f : ∀ s : Fin c, (Fin s.1 → Bool) → β) {s₁ s₂ : Fin c} (hs : s₁ = s₂)
    {g₁ : Fin s₁.1 → Bool} {g₂ : Fin s₂.1 → Bool}
    (hg : ∀ j : Fin s₂.1, g₁ ⟨j.1, hs ▸ j.2⟩ = g₂ j) : f s₁ g₁ = f s₂ g₂ := by
  subst hs; congr 1; ext j; exact hg j

private lemma prependBobBits_partialTranscript_prefix {X' Y' : Type*}
    (msg : Y → (Fin k → Bool)) (mapA : X → (Fin k → Bool) → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ k) (i : Fin m),
      (P.prependBobBits msg mapA mapB).partialTranscript x y m
        (hm.trans (Nat.le_add_right k c)) i = msg y ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  intro m; induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i; by_cases hi : i.1 < m
    · rw [PrivateOutputProtocol.partialTranscript_succ_lt _ x y m
        (hm.trans (Nat.le_add_right k c)) hi]
      exact ih (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [PrivateOutputProtocol.partialTranscript_succ_self, PrivateOutputProtocol.stepBit_eq]
      have hmk : (⟨m, hm.trans (Nat.le_add_right k c)⟩ : Fin (k + c)).1 < k := hm
      change (if (dite _ _ _ : Bool) = true then _ else _) = msg y ⟨m, hm⟩
      simp [PrivateOutputProtocol.prependBobBits, dite_eq_left_of_eq_true (eq_true hmk)]

private lemma prependBobBits_partialTranscript_prefix_stay {X' Y' : Type*}
    (msg : Y → (Fin k → Bool)) (mapA : X → (Fin k → Bool) → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    ∀ (r : ℕ) (hr : r ≤ c) (i : Fin k),
      (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r)
        (Nat.add_le_add_left hr k) ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k r)⟩ =
        msg y i := by
  intro r; induction r with
  | zero => intro _ i; exact prependBobBits_partialTranscript_prefix msg mapA mapB P x y k le_rfl i
  | succ r ih =>
    intro hr i; have hlt : i.1 < k + r := Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k r)
    change (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r + 1)
      (Nat.add_le_add_left hr k) ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k (r + 1))⟩ =
      msg y i
    rw [PrivateOutputProtocol.partialTranscript_succ_lt _ x y (k + r)
      (Nat.add_le_add_left hr k) hlt]
    exact ih (Nat.le_of_succ_le hr) i

private lemma prependBobBits_partialTranscript_suffix {X' Y' : Type*}
    (msg : Y → (Fin k → Bool)) (mapA : X → (Fin k → Bool) → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    ∀ (r : ℕ) (hr : r ≤ c) (j : Fin r),
      (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r)
        (Nat.add_le_add_left hr k) ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩ =
        P.partialTranscript (mapA x (msg y)) (mapB y) r hr j := by
  intro r
  induction r with
  | zero => intro _ j; exact Fin.elim0 j
  | succ r ih =>
    intro hr j
    by_cases hj : j.1 < r
    · -- Step: strictly earlier suffix indices agree by the induction hypothesis.
      have hlt : k + j.1 < k + r := Nat.add_lt_add_left hj k
      change (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r + 1)
        (Nat.add_le_add_left hr k) ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩ =
        P.partialTranscript (mapA x (msg y)) (mapB y) (r + 1) hr j
      rw [PrivateOutputProtocol.partialTranscript_succ_lt _ x y (k + r)
        (Nat.add_le_add_left hr k) hlt,
        PrivateOutputProtocol.partialTranscript_succ_lt _ (mapA x (msg y)) (mapB y) r hr hj]
      exact ih (Nat.le_of_succ_le hr) ⟨j.1, hj⟩
    · -- Step: round k + r simulates round r of P using prefix msg y and suffix prevP.
      have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.2 hj)
      subst hjr
      change (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r + 1)
        (Nat.add_le_add_left hr k) ⟨k + r, Nat.lt_succ_self (k + r)⟩ =
        P.partialTranscript (mapA x (msg y)) (mapB y) (r + 1) hr ⟨r, Nat.lt_succ_self r⟩
      rw [PrivateOutputProtocol.partialTranscript_succ_self,
        PrivateOutputProtocol.partialTranscript_succ_self,
        PrivateOutputProtocol.stepBit_eq, PrivateOutputProtocol.stepBit_eq]
      have hnot : ¬ (k + r < k) := by omega
      have hs : (⟨(k + r) - k, by omega⟩ : Fin c) = ⟨r, hr⟩ :=
        Fin.ext (Nat.add_sub_cancel_left k r)
      let prevQ := (P.prependBobBits msg mapA mapB).partialTranscript x y (k + r)
        (Nat.le_of_succ_le (Nat.add_le_add_left hr k))
      let prevP := P.partialTranscript (mapA x (msg y)) (mapB y) r (Nat.le_of_succ_le hr)
      have hPref : (fun i : Fin k ↦ prevQ ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_not_lt hnot)⟩) =
          msg y := by
        ext i
        exact prependBobBits_partialTranscript_prefix_stay msg mapA mapB P x y r
          (Nat.le_of_succ_le hr) i
      have hSuf : ∀ u : Fin r, prevQ ⟨k + u.1, add_lt_of_lt_sub_le (Nat.le_of_not_lt hnot)
          ((Nat.add_sub_cancel_left k r).symm ▸ u.2)⟩ = prevP u :=
        fun u ↦ ih (Nat.le_of_succ_le hr) u
      -- Step: match speaker, Alice's bit, and Bob's bit at round k + r.
      have hSpk : (P.prependBobBits msg mapA mapB).aliceSpeaks ⟨k + r, Nat.add_le_add_left hr k⟩
          prevQ = P.aliceSpeaks ⟨r, hr⟩ prevP := by
        change (if ht : k + r < k then false else P.aliceSpeaks ⟨(k + r) - k, _⟩ _) = _
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        exact heq_fin_fun_apply P.aliceSpeaks hs hSuf
      have hA : (P.prependBobBits msg mapA mapB).aliceBit ⟨k + r, Nat.add_le_add_left hr k⟩ x
          prevQ = P.aliceBit ⟨r, hr⟩ (mapA x (msg y)) prevP := by
        change (if ht : k + r < k then false else P.aliceBit ⟨(k + r) - k, _⟩ (mapA x _) _) = _
        rw [dite_eq_right_of_eq_false (eq_false hnot), hPref]
        exact heq_fin_fun_apply (fun s h ↦ P.aliceBit s (mapA x (msg y)) h) hs hSuf
      have hB : (P.prependBobBits msg mapA mapB).bobBit ⟨k + r, Nat.add_le_add_left hr k⟩ y
          prevQ = P.bobBit ⟨r, hr⟩ (mapB y) prevP := by
        change (if ht : k + r < k then msg y _ else P.bobBit ⟨(k + r) - k, _⟩ (mapB y) _) = _
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        exact heq_fin_fun_apply (fun s h ↦ P.bobBit s (mapB y) h) hs hSuf
      rw [hSpk, hA, hB]

/-- Evaluation identity for `PrivateOutputProtocol.prependBobBits`. -/
@[grind =] theorem PrivateOutputProtocol.run_prependBobBits {X' Y' : Type*}
    (msg : Y → (Fin k → Bool)) (mapA : X → (Fin k → Bool) → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    (P.prependBobBits msg mapA mapB).run x y = P.run (mapA x (msg y)) (mapB y) := by
  let Q := P.prependBobBits msg mapA mapB
  have hPref : (fun i : Fin k ↦ Q.transcript x y
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k c)⟩) = msg y := by
    ext i
    exact prependBobBits_partialTranscript_prefix_stay msg mapA mapB P x y c le_rfl i
  have hSuf : (fun j : Fin c ↦ Q.transcript x y ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩) =
      P.transcript (mapA x (msg y)) (mapB y) := by
    ext j
    exact prependBobBits_partialTranscript_suffix msg mapA mapB P x y c le_rfl j
  rw [run_eq, run_eq]
  change (if P.aliceOutputs (fun j ↦ Q.transcript x y ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)
      then P.outAlice (mapA x (fun i ↦ Q.transcript x y
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k c)⟩))
        (fun j ↦ Q.transcript x y ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)
      else P.outBob (mapB y) (fun j ↦ Q.transcript x y ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩)) = _
  rw [hSuf, hPref]

/-- Adaptive protocol composition by prepending a message `msg y` in a finite nonempty alphabet
$M$, paying `Nat.clog 2 (Fintype.card M)` bits before simulating $P$. -/
@[expose] noncomputable def PrivateOutputProtocol.prependBobFintype {X' Y' M : Type*}
    [Fintype M] [Nonempty M] (msg : Y → M) (mapA : X → M → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) :
    PrivateOutputProtocol X Y Z (Nat.clog 2 (Fintype.card M) + c) :=
  P.prependBobBits (fun y ↦ PrivateOutputProtocol.finBitsOfFintype (msg y))
    (fun x bs ↦ mapA x (PrivateOutputProtocol.fintypeOfFinBits bs)) mapB

/-- Evaluation identity for `PrivateOutputProtocol.prependBobFintype`. -/
@[grind =] theorem PrivateOutputProtocol.run_prependBobFintype {X' Y' M : Type*}
    [Fintype M] [Nonempty M] (msg : Y → M) (mapA : X → M → X') (mapB : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    (P.prependBobFintype msg mapA mapB).run x y = P.run (mapA x (msg y)) (mapB y) := by
  rw [prependBobFintype, run_prependBobBits, fintypeOfFinBits_finBitsOfFintype]

/-- **Message-Prepending Composition Bound**: if $f(x, y) = g(\mathrm{mapA}(x, \mathrm{msg}(y)),
\mathrm{mapB}(y))$ through a finite type $M$ and $g$ admits a finite-bit protocol, then
`privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card M) + privateOutputComplexity g`. -/
theorem privateOutputComplexity_le_add_of_prependBobFintype {X' Y' M : Type*} [Fintype M]
    {f : X × Y → Z} {g : X' × Y' → Z} (msg : Y → M) (mapA : X → M → X') (mapB : Y → Y')
    (hfg : ∀ x y, f (x, y) = g (mapA x (msg y), mapB y))
    (hg : ∃ c, HasPrivateOutputComplexity g c) :
    privateOutputComplexity f ≤ Nat.clog 2 (Fintype.card M) + privateOutputComplexity g := by
  by_cases hM : Nonempty M
  · obtain ⟨P, hP⟩ := exists_computes_privateOutputComplexity hg
    refine privateOutputComplexity_le_of_computes
      (P := P.prependBobFintype msg mapA mapB) fun x y ↦ ?_
    rw [PrivateOutputProtocol.run_prependBobFintype, hP, hfg]
  · have hY : IsEmpty Y := ⟨fun y ↦ hM ⟨msg y⟩⟩
    by_cases hZ : Nonempty Z
    · refine le_trans (privateOutputComplexity_le_of_computes
        (P := ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ true,
          fun _ _ ↦ Classical.arbitrary Z, fun y _ ↦ False.elim (hY.false y)⟩)
        fun _ y ↦ False.elim (hY.false y)) (Nat.zero_le _)
    · rw [privateOutputComplexity_eq_zero_of_isEmpty_codomain ⟨fun z ↦ hZ ⟨z⟩⟩ f]
      exact Nat.zero_le _

/-- Pullback of a one-party-output protocol along local maps `gX : X → X'` and `gY : Y → Y'`. -/
@[expose] def PrivateOutputProtocol.comap {X' Y' : Type*} (gX : X → X') (gY : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) : PrivateOutputProtocol X Y Z c where
  aliceSpeaks := P.aliceSpeaks
  aliceBit t x hist := P.aliceBit t (gX x) hist
  bobBit t y hist := P.bobBit t (gY y) hist
  aliceOutputs := P.aliceOutputs
  outAlice x τ := P.outAlice (gX x) τ
  outBob y τ := P.outBob (gY y) τ

private lemma PrivateOutputProtocol.partialTranscript_comap {X' Y' : Type*}
    (gX : X → X') (gY : Y → Y') (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ c),
      (P.comap gX gY).partialTranscript x y m hm = P.partialTranscript (gX x) (gY y) m hm := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    ext i
    by_cases hi : i.1 < m
    · rw [partialTranscript_succ_lt _ x y m hm hi,
        partialTranscript_succ_lt _ (gX x) (gY y) m hm hi, ih]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [partialTranscript_succ_self, partialTranscript_succ_self, stepBit_eq, stepBit_eq, ih]
      rfl

/-- Executing `P.comap gX gY` on $(x, y)$ agrees with `P.run (gX x) (gY y)`. -/
@[grind =] lemma PrivateOutputProtocol.run_comap {X' Y' : Type*} (gX : X → X') (gY : Y → Y')
    (P : PrivateOutputProtocol X' Y' Z c) (x : X) (y : Y) :
    (P.comap gX gY).run x y = P.run (gX x) (gY y) := by
  have htr : (P.comap gX gY).transcript x y = P.transcript (gX x) (gY y) :=
    P.partialTranscript_comap gX gY x y c le_rfl
  rw [run_eq, run_eq, htr]
  rfl

/-- Deterministic communication complexity is invariant under bijections `eX : X ≃ X'` and
`eY : Y ≃ Y'` of Alice's and Bob's local input domains. -/
theorem privateOutputComplexity_eq_of_equiv {X' Y' : Type*} (eX : X ≃ X') (eY : Y ≃ Y')
    {f : X × Y → Z} {f' : X' × Y' → Z} (h : ∀ x y, f (x, y) = f' (eX x, eY y)) :
    privateOutputComplexity f = privateOutputComplexity f' := by
  have hset : {c : ℕ | HasPrivateOutputComplexity f c} =
      {c : ℕ | HasPrivateOutputComplexity f' c} := by
    ext c
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P.comap eX.symm eY.symm, fun x' y' ↦ ?_⟩
      rw [PrivateOutputProtocol.run_comap, hP, h, eX.apply_symm_apply, eY.apply_symm_apply]
    · rintro ⟨P, hP⟩
      refine ⟨P.comap eX eY, fun x y ↦ ?_⟩
      rw [PrivateOutputProtocol.run_comap, hP, h]
  rw [privateOutputComplexity_def, privateOutputComplexity_def, hset]

end BridgesAndReductions

/-! ### Sharp Equality Benchmarks and Separation Witnesses -/

section BenchmarksAndWitnesses

/-- **Exact Communication Complexity of $n$-Bit Equality**: in the one-party-output model,
`privateOutputComplexity (eqBitString n) = n` for every $n \in \mathbb{N}$. -/
theorem privateOutputComplexity_eqBitString (n : ℕ) :
    privateOutputComplexity (eqBitString n) = n := by
  let P : PrivateOutputProtocol (Fin n → Bool) (Fin n → Bool) Bool n :=
    PrivateOutputProtocol.ofFinBitsAlice id fun p ↦ decide (p.1 = p.2)
  have hP : P.Computes (eqBitString n) := fun x y ↦ by
    rw [PrivateOutputProtocol.run_ofFinBitsAlice, id_eq, eqBitString_apply]
  have hF : IsFoolingSet (eqBitString n) (diagFinset (Fin n → Bool) : Set _) := by
    rw [coe_diagFinset, eqBitString_def]
    exact isFoolingSet_diagSet (Fin n → Bool)
  refine le_antisymm (privateOutputComplexity_le_of_computes hP) ?_
  have hpow : 2 ^ n ≤ 2 ^ privateOutputComplexity (eqBitString n) := by
    simpa [card_diagFinset_fin_bool] using card_foolingSet_le_two_pow_complexity ⟨n, ⟨P, hP⟩⟩ hF
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- A $0$-bit one-party-output protocol computing $f : X \times Y \to Z$ depends on at most one
player's private input. -/
lemma PrivateOutputProtocol.eq_of_computes_zero {X Y Z : Type*}
    (P : PrivateOutputProtocol X Y Z 0) {f : X × Y → Z} (hP : P.Computes f) :
    (∀ x y₁ y₂, f (x, y₁) = f (x, y₂)) ∨ (∀ x₁ x₂ y, f (x₁, y) = f (x₂, y)) := by
  have htr (x : X) (y : Y) : P.transcript x y = Fin.elim0 := Subsingleton.elim _ _
  cases hOut : P.aliceOutputs Fin.elim0
  · right
    intro x₁ x₂ y
    rw [← hP x₁ y, ← hP x₂ y, run_eq, run_eq, htr x₁ y, htr x₂ y, hOut]
    rfl
  · left
    intro x y₁ y₂
    rw [← hP x y₁, ← hP x y₂, run_eq, run_eq, htr x y₁, htr x y₂, hOut]
    rfl

/-- Positive and negative `[Nontrivial]` witnesses for `HasPrivateOutputComplexity`: on any
nontrivial type $\alpha$, `Prod.fst` admits a $0$-bit protocol, whereas the indicator of a fixed
diagonal point $(u, u)$ admits no $0$-bit protocol. -/
lemma exists_hasPrivateOutputComplexity_and_not {α : Type*} [Nontrivial α] :
    (∃ f : α × α → α, HasPrivateOutputComplexity f 0) ∧
      (∃ f : α × α → α, ¬ HasPrivateOutputComplexity f 0) := by
  classical
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨⟨Prod.fst, ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
    fun _ ↦ true, fun x _ ↦ x, fun y _ ↦ y⟩, fun x y ↦ rfl⟩⟩,
    ⟨fun p ↦ if p.1 = u ∧ p.2 = u then u else v, ?_⟩⟩
  rintro ⟨P, hP⟩
  rcases P.eq_of_computes_zero hP with hL | hR
  · have h := hL u u v; simp [hne, hne.symm] at h
  · have h := hR u v u; simp [hne, hne.symm] at h

/-- **Exact Communication Complexity of Single-Bit Equality**:
`privateOutputComplexity (eqFun Bool) = 1`. -/
theorem privateOutputComplexity_eqFun_bool : privateOutputComplexity (eqFun Bool) = 1 := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ by ext i; exact congrArg f (Subsingleton.elim 0 i) }
  have heq : ∀ x y : Bool, eqFun Bool (x, y) = eqBitString 1 (e x, e y) := fun x y ↦ by
    simp [e, funext_iff]
  rw [privateOutputComplexity_eq_of_equiv e e heq, privateOutputComplexity_eqBitString]

end BenchmarksAndWitnesses

end CommunicationComplexity
