module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol
public import PaperLib.Computability.CommunicationComplexity.ProtocolTree
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic and Distributional Two-Player Communication Complexity

This module develops deterministic and distributional two-player blackboard communication
complexity on finite product domains $X \times Y$:

1. **Protocol padding lemmas and finite-domain binary encoding protocols**: output and computation
   lemmas `InteractiveProtocol.pad_out` and `InteractiveProtocol.computes_pad_iff` for padded
   protocols (`InteractiveProtocol.pad` from `ProtocolTree`), and canonical binary-expansion
   protocols `InteractiveProtocol.ofAliceFun` ($\lceil \log_2 |X| \rceil$ bits for functions of
   Alice's input), `InteractiveProtocol.ofFiniteFun`
   ($\lceil \log_2 |X| \rceil + \lceil \log_2 |Y| \rceil$ bits for arbitrary two-argument
   functions), and `InteractiveProtocol.ofAliceBobFun`
   ($\lceil \log_2 |X| \rceil + \lceil \log_2 |Z| \rceil$ bits when the output codomain $Z$ is
   finite).
2. **Deterministic communication complexity**: `commComplexity f` defined as the minimum round
   count $c \in \mathbb{N}$ of an interactive protocol computing $f : X \times Y \to Z$, with
   threshold characterization `commComplexity_le_iff`, communication-tree upper bound
   `commComplexity_le_of_commTree`, unconditional complexity bridges
   `classicalComplexity_le_commComplexity` and `commComplexity_le_two_mul_classicalComplexity`,
   logarithmic upper bounds `commComplexity_le_clog`,
   `commComplexity_le_clog_of_fintype_codomain`, and `commComplexity_le_clog_of_fst`,
   constant-function evaluation `commComplexity_eq_zero_of_const`, and the fooling-set lower bound
   `card_foolingSet_le_two_pow_commComplexity`.
3. **Distributional error and distributional communication complexity**: error probability
   `distError μ P f` (and tree error `distTreeError μ T f`) under a joint distribution
   $\mu \in \mathrm{PMF}(X \times Y)$, distributional complexity `distCommComplexity μ ε f` at
   error tolerance $\varepsilon \in \mathbb{R}$, threshold characterization
   `distCommComplexity_le_iff`, communication-tree bridge `distError_toInteractiveProtocol` and
   `distCommComplexity_le_of_commTree`, comparison with deterministic complexity
   `distCommComplexity_le_commComplexity`, logarithmic upper bounds, and antitonicity in
   $\varepsilon \ge 0$.
4. **Strong distributional communication complexity**: worst-case product-distribution
   complexity `strongDistCommComplexity ε f` taking the supremum of
   `distCommComplexity (μA.prod μB) ε f` over independent product distributions
   $\mu_A \otimes \mu_B$, upper-bounded by `commComplexity f` and antitone in $\varepsilon \ge 0$.
5. **Set disjointness benchmark**: `disjFn n` on $\mathcal{P}([n]) \times \mathcal{P}([n])$,
   explicit $(n + 1)$-bit protocol `disjProtocol n`, exact complexity
   `commComplexity (disjFn 0) = 0` and `commComplexity (disjFn n) = n + 1` for $n \ge 1$, and
   distributional upper bounds.
6. **Separation witnesses on $\mathrm{Bool} \times \mathrm{Bool}$**: exact deterministic and
   distributional complexity separations for `eqFun Bool` and `Prod.fst` under uniform and
   non-uniform distributions (`exists_distCommComplexity_witness` and
   `exists_distCommComplexity_eqFun_bool_three_values`).

## Main declarations

- `CommunicationComplexity.InteractiveProtocol.pad_out`,
  `CommunicationComplexity.InteractiveProtocol.computes_pad_iff`,
  `CommunicationComplexity.InteractiveProtocol.ofAliceFun`,
  `CommunicationComplexity.InteractiveProtocol.ofAliceFun_run`,
  `CommunicationComplexity.InteractiveProtocol.ofFiniteFun`,
  `CommunicationComplexity.InteractiveProtocol.ofFiniteFun_run`,
  `CommunicationComplexity.InteractiveProtocol.ofAliceBobFun`,
  `CommunicationComplexity.InteractiveProtocol.ofAliceBobFun_run`.
- `CommunicationComplexity.commComplexity`, `CommunicationComplexity.commComplexity_le_iff`,
  `CommunicationComplexity.commComplexity_le_of_computes`,
  `CommunicationComplexity.commComplexity_le_of_commTree`,
  `CommunicationComplexity.classicalComplexity_le_commComplexity`,
  `CommunicationComplexity.commComplexity_le_two_mul_classicalComplexity`,
  `CommunicationComplexity.commComplexity_le_clog`,
  `CommunicationComplexity.commComplexity_eq_zero_of_const`,
  `CommunicationComplexity.card_foolingSet_le_two_pow_commComplexity`.
- `CommunicationComplexity.distError`, `CommunicationComplexity.distError_nonneg`,
  `CommunicationComplexity.distError_le_one`, `CommunicationComplexity.distError_pad`,
  `CommunicationComplexity.distError_eq_zero_of_computes`,
  `CommunicationComplexity.distError_eq_sum_filter`,
  `CommunicationComplexity.distTreeError`, `CommunicationComplexity.distTreeError_def`,
  `CommunicationComplexity.distError_toInteractiveProtocol`,
  `CommunicationComplexity.distCommComplexity`,
  `CommunicationComplexity.distCommComplexity_le_iff`,
  `CommunicationComplexity.distCommComplexity_le_of_distError_le`,
  `CommunicationComplexity.distCommComplexity_le_of_commTree`,
  `CommunicationComplexity.distCommComplexity_le_commComplexity`,
  `CommunicationComplexity.distCommComplexity_le_clog`,
  `CommunicationComplexity.distCommComplexity_anti`.
- `CommunicationComplexity.strongDistCommComplexity`,
  `CommunicationComplexity.strongDistCommComplexity_le_of_forall`,
  `CommunicationComplexity.distCommComplexity_prod_le_strongDistCommComplexity`,
  `CommunicationComplexity.strongDistCommComplexity_le_commComplexity`,
  `CommunicationComplexity.strongDistCommComplexity_anti`.
- `CommunicationComplexity.disjFn`, `CommunicationComplexity.disjFn_apply`,
  `CommunicationComplexity.disjFn_eq_true_iff`, `CommunicationComplexity.disjFn_symm`,
  `CommunicationComplexity.disjProtocol`, `CommunicationComplexity.computes_disjProtocol`,
  `CommunicationComplexity.commComplexity_disjFn_le`,
  `CommunicationComplexity.commComplexity_disjFn_zero`,
  `CommunicationComplexity.commComplexity_disjFn_of_one_le`,
  `CommunicationComplexity.distCommComplexity_disjFn_le`,
  `CommunicationComplexity.strongDistCommComplexity_disjFn_le_self`.
- `CommunicationComplexity.commComplexity_eqFun_bool`,
  `CommunicationComplexity.commComplexity_fst_bool`,
  `CommunicationComplexity.exists_distCommComplexity_witness`,
  `CommunicationComplexity.exists_distCommComplexity_eqFun_bool_three_values`.
-/

public section

open scoped ENNReal

namespace CommunicationComplexity

/-! ### Protocol Padding and Finite-Domain Binary Encoding Protocols -/

section ProtocolPaddingAndEncoding

variable {X Y Z : Type*}

/-- Output decoding of a padded protocol `P.pad h` evaluates `P.out` on the length-$c$ prefix. -/
@[simp, grind =] lemma InteractiveProtocol.pad_out {c c' : ℕ} (h : c ≤ c')
    (P : InteractiveProtocol X Y Z c) (τ : Fin c' → Bool) :
    (P.pad h).out τ = P.out (prefixTranscript h τ) := by
  rw [InteractiveProtocol.pad_def]

/-- A padded protocol `P.pad h` computes $f$ if and only if $P$ computes $f$. -/
@[grind =] lemma InteractiveProtocol.computes_pad_iff {c c' : ℕ} (h : c ≤ c')
    (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    (P.pad h).Computes f ↔ P.Computes f := by
  simp only [InteractiveProtocol.computes_iff, InteractiveProtocol.pad_run]

private lemma sum_testBit_two_pow : ∀ {k m : ℕ} (_hm : m < 2 ^ k) {τ : Fin k → Bool},
    (∀ t : Fin k, τ t = m.testBit t.1) →
      (∑ t : Fin k, if τ t then 2 ^ t.1 else 0) = m
  | 0, m, hm, _, _ => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hm
    simp [hm]
  | k + 1, m, hm, τ, hτ => by
    have hm2 : m / 2 < 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hm
      exact Nat.div_lt_of_lt_mul hm
    have ih := sum_testBit_two_pow hm2 (τ := fun i : Fin k ↦ τ i.succ) fun i ↦ by
      rw [hτ i.succ, Fin.val_succ, Nat.testBit_succ]
    rw [Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin k, if τ i.succ then 2 ^ i.succ.1 else 0) =
          2 * ∑ i : Fin k, if τ i.succ then 2 ^ i.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, Nat.pow_succ, Nat.mul_comm]
      split_ifs <;> rfl
    rw [htail, ih, hτ 0, Fin.val_zero, Nat.testBit_zero, Nat.pow_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]
      omega
    · simp [h1]
      omega

private lemma decodeFin_eq_helper {α : Type*} [Fintype α] (a : α) :
    (Fintype.equivFin α a).1 < 2 ^ Nat.clog 2 (Fintype.card α) :=
  lt_of_lt_of_le (Fintype.equivFin α a).2 (Nat.le_pow_clog Nat.one_lt_two (Fintype.card α))

/-- Canonical $\lceil \log_2 |X| \rceil$-bit interactive protocol evaluating a function
$g : X \to Z$ of Alice's input alone by transmitting the binary expansion of
`Fintype.equivFin X x`. -/
noncomputable def InteractiveProtocol.ofAliceFun [Fintype X] [Nonempty Z] (g : X → Z) :
    InteractiveProtocol X Y Z (Nat.clog 2 (Fintype.card X)) where
  aliceSpeaks _ _ := true
  aliceBit t x _ := (Fintype.equivFin X x).1.testBit t.1
  bobBit _ _ _ := false
  out τ :=
    let m := ∑ t : Fin (Nat.clog 2 (Fintype.card X)), if τ t then 2 ^ t.1 else 0
    if hm : m < Fintype.card X then g ((Fintype.equivFin X).symm ⟨m, hm⟩)
    else Classical.arbitrary Z

/-- Definitional equality unfolding `InteractiveProtocol.ofAliceFun`. -/
lemma InteractiveProtocol.ofAliceFun_def [Fintype X] [Nonempty Z] (g : X → Z) :
    InteractiveProtocol.ofAliceFun (Y := Y) g =
      { aliceSpeaks := fun _ _ ↦ true
        aliceBit := fun t x _ ↦ (Fintype.equivFin X x).1.testBit t.1
        bobBit := fun _ _ _ ↦ false
        out := fun τ ↦
          let m := ∑ t : Fin (Nat.clog 2 (Fintype.card X)), if τ t then 2 ^ t.1 else 0
          if hm : m < Fintype.card X then g ((Fintype.equivFin X).symm ⟨m, hm⟩)
          else Classical.arbitrary Z } := by rfl

private lemma partialTranscript_ofAliceFun [Fintype X] [Nonempty Z] (g : X → Z) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ Nat.clog 2 (Fintype.card X)) (i : Fin m),
      (InteractiveProtocol.ofAliceFun (Y := Y) g).partialTranscript x y m hm i =
        (Fintype.equivFin X x).1.testBit i.1
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | heq
    · rw [(InteractiveProtocol.ofAliceFun (Y := Y) g).partialTranscript_succ_lt x y m hm hi]
      exact partialTranscript_ofAliceFun g x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
      subst him
      rw [(InteractiveProtocol.ofAliceFun (Y := Y) g).partialTranscript_succ_self x y m hm]
      simp [InteractiveProtocol.ofAliceFun]

/-- Running `InteractiveProtocol.ofAliceFun g` on $(x, y)$ returns $g(x)$. -/
@[grind =] lemma InteractiveProtocol.ofAliceFun_run [Fintype X] [Nonempty Z]
    (g : X → Z) (x : X) (y : Y) :
    (InteractiveProtocol.ofAliceFun g).run x y = g x := by
  have hm :
      (∑ t : Fin (Nat.clog 2 (Fintype.card X)),
        if (InteractiveProtocol.ofAliceFun (Y := Y) g).transcript x y t then 2 ^ t.1 else 0) =
        (Fintype.equivFin X x).1 :=
    sum_testBit_two_pow (decodeFin_eq_helper x) fun t ↦
      partialTranscript_ofAliceFun g x y (Nat.clog 2 (Fintype.card X)) le_rfl t
  have hout :
      ∀ τ, (InteractiveProtocol.ofAliceFun (Y := Y) g).out τ =
        let m := ∑ t : Fin (Nat.clog 2 (Fintype.card X)), if τ t then 2 ^ t.1 else 0
        if hm : m < Fintype.card X then g ((Fintype.equivFin X).symm ⟨m, hm⟩)
        else Classical.arbitrary Z := fun _ ↦ rfl
  rw [InteractiveProtocol.run_eq, hout]
  simp only [hm, (Fintype.equivFin X x).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private lemma twoPhase_partial_lt {c₁ c₂ : ℕ}
    (P : InteractiveProtocol X Y Z (c₁ + c₂))
    (aBit : X → Fin c₁ → Bool)
    (haSpeak : ∀ (t : Fin (c₁ + c₂)) hist, P.aliceSpeaks t hist = decide (t.1 < c₁))
    (haBit : ∀ (t : Fin (c₁ + c₂)) (ht : t.1 < c₁) x hist,
      P.aliceBit t x hist = aBit x ⟨t.1, ht⟩)
    (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ c₁ + c₂) (i : Fin m) (hi : i.1 < c₁),
      P.partialTranscript x y m hm i = aBit x ⟨i.1, hi⟩
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, hm, i, hi => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with him | heq
    · rw [P.partialTranscript_succ_lt x y m hm him]
      exact twoPhase_partial_lt P aBit haSpeak haBit x y m (Nat.le_of_succ_le hm) ⟨i.1, him⟩ hi
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
      subst him
      rw [P.partialTranscript_succ_self x y m hm]
      simp only [InteractiveProtocol.stepBit_eq, haSpeak, decide_eq_true hi, ↓reduceIte,
        haBit ⟨m, hm⟩ hi]

private lemma twoPhase_partial_ge {c₁ c₂ : ℕ}
    (P : InteractiveProtocol X Y Z (c₁ + c₂))
    (aBit : X → Fin c₁ → Bool) (bBit : Y → (Fin c₁ → Bool) → Fin c₂ → Bool)
    (haSpeak : ∀ (t : Fin (c₁ + c₂)) hist, P.aliceSpeaks t hist = decide (t.1 < c₁))
    (haBit : ∀ (t : Fin (c₁ + c₂)) (ht : t.1 < c₁) x hist,
      P.aliceBit t x hist = aBit x ⟨t.1, ht⟩)
    (hbBit : ∀ (t : Fin (c₁ + c₂)) (ht : c₁ ≤ t.1) y hist,
      P.bobBit t y hist = bBit y (prefixTranscript ht hist) ⟨t.1 - c₁, by omega⟩)
    (x : X) (y : Y) :
    ∀ (k : ℕ) (hk : k ≤ c₂) (j : Fin k),
      P.partialTranscript x y (c₁ + k) (Nat.add_le_add_left hk c₁)
        ⟨c₁ + j.1, Nat.add_lt_add_left j.2 c₁⟩ = bBit y (aBit x) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    change P.partialTranscript x y ((c₁ + k) + 1) (Nat.add_le_add_left hk c₁)
      ⟨c₁ + j.1, Nat.add_lt_add_left j.2 c₁⟩ = _
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjk | heq
    · have hlt : c₁ + j.1 < c₁ + k := Nat.add_lt_add_left hjk c₁
      rw [P.partialTranscript_succ_lt x y (c₁ + k) (Nat.add_le_add_left hk c₁)
        (i := ⟨c₁ + j.1, Nat.add_lt_add_left j.2 c₁⟩) hlt]
      exact twoPhase_partial_ge P aBit bBit haSpeak haBit hbBit x y k
        (Nat.le_of_succ_le hk) ⟨j.1, hjk⟩
    · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      subst hjeq
      rw [P.partialTranscript_succ_self x y (c₁ + k) (Nat.add_le_add_left hk c₁)]
      have hprefix :
          prefixTranscript (Nat.le_add_right c₁ k)
            (P.partialTranscript x y (c₁ + k)
              (Nat.le_of_succ_le (Nat.add_le_add_left hk c₁))) = aBit x := by
        ext i
        rw [prefixTranscript_apply]
        exact twoPhase_partial_lt P aBit haSpeak haBit x y (c₁ + k) _ _ i.2
      have hnotlt : ¬ c₁ + k < c₁ := Nat.not_lt.mpr (Nat.le_add_right c₁ k)
      have hsub : (c₁ + k) - c₁ = k := Nat.add_sub_cancel_left c₁ k
      simp only [InteractiveProtocol.stepBit_eq, haSpeak, decide_eq_false hnotlt,
        Bool.false_eq_true, ↓reduceIte, hbBit ⟨c₁ + k, Nat.add_le_add_left hk c₁⟩
          (Nat.le_add_right c₁ k), hprefix]
      congr 1
      exact Fin.ext hsub

private lemma twoPhase_run (c₁ c₂ : ℕ)
    (P : InteractiveProtocol X Y Z (c₁ + c₂))
    (aBit : X → Fin c₁ → Bool) (bBit : Y → (Fin c₁ → Bool) → Fin c₂ → Bool)
    (haSpeak : ∀ (t : Fin (c₁ + c₂)) hist, P.aliceSpeaks t hist = decide (t.1 < c₁))
    (haBit : ∀ (t : Fin (c₁ + c₂)) (ht : t.1 < c₁) x hist,
      P.aliceBit t x hist = aBit x ⟨t.1, ht⟩)
    (hbBit : ∀ (t : Fin (c₁ + c₂)) (ht : c₁ ≤ t.1) y hist,
      P.bobBit t y hist = bBit y (prefixTranscript ht hist) ⟨t.1 - c₁, by omega⟩)
    (x : X) (y : Y) :
    P.run x y = P.out (fun t : Fin (c₁ + c₂) ↦
      if ht : t.1 < c₁ then aBit x ⟨t.1, ht⟩
      else bBit y (aBit x) ⟨t.1 - c₁, by omega⟩) := by
  rw [InteractiveProtocol.run_eq]
  congr 1
  ext t
  by_cases ht : t.1 < c₁
  · simp only [ht, ↓reduceDIte]
    rw [InteractiveProtocol.transcript_eq]
    exact twoPhase_partial_lt P aBit haSpeak haBit x y (c₁ + c₂) le_rfl t ht
  · simp only [ht, ↓reduceDIte]
    rw [InteractiveProtocol.transcript_eq]
    have hge : c₁ ≤ t.1 := Nat.le_of_not_lt ht
    have hteq : t = ⟨c₁ + (t.1 - c₁), Nat.add_lt_add_left (by omega : t.1 - c₁ < c₂) c₁⟩ :=
      Fin.ext (Nat.add_sub_of_le hge).symm
    conv_lhs => rw [hteq]
    exact twoPhase_partial_ge P aBit bBit haSpeak haBit hbBit x y c₂ le_rfl
      ⟨t.1 - c₁, by omega⟩

/-- Canonical $(\lceil \log_2 |X| \rceil + \lceil \log_2 |Y| \rceil)$-bit interactive protocol
evaluating an arbitrary function $g : X \to Y \to Z$ on finite domains $X, Y$: Alice transmits
the binary encoding of $x \in X$ in the first $\lceil \log_2 |X| \rceil$ rounds, Bob transmits the
binary encoding of $y \in Y$ in the remaining $\lceil \log_2 |Y| \rceil$ rounds, and the output
decoder reconstructs $(x, y)$ and evaluates $g(x, y)$. -/
noncomputable def InteractiveProtocol.ofFiniteFun [Fintype X] [Fintype Y] [Nonempty Z]
    (g : X → Y → Z) :
    InteractiveProtocol X Y Z (Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y)) where
  aliceSpeaks t _ := decide (t.1 < Nat.clog 2 (Fintype.card X))
  aliceBit t x _ :=
    if _ : t.1 < Nat.clog 2 (Fintype.card X) then (Fintype.equivFin X x).1.testBit t.1
    else false
  bobBit t y _ :=
    if _ : Nat.clog 2 (Fintype.card X) ≤ t.1 then
      (Fintype.equivFin Y y).1.testBit (t.1 - Nat.clog 2 (Fintype.card X))
    else false
  out τ :=
    let mX := ∑ i : Fin (Nat.clog 2 (Fintype.card X)),
      if τ ⟨i.1, Nat.lt_add_right _ i.2⟩ then 2 ^ i.1 else 0
    let mY := ∑ j : Fin (Nat.clog 2 (Fintype.card Y)),
      if τ ⟨Nat.clog 2 (Fintype.card X) + j.1, Nat.add_lt_add_left j.2 _⟩ then 2 ^ j.1 else 0
    if hmX : mX < Fintype.card X then
      if hmY : mY < Fintype.card Y then
        g ((Fintype.equivFin X).symm ⟨mX, hmX⟩) ((Fintype.equivFin Y).symm ⟨mY, hmY⟩)
      else Classical.arbitrary Z
    else Classical.arbitrary Z

/-- Definitional equality unfolding `InteractiveProtocol.ofFiniteFun`. -/
lemma InteractiveProtocol.ofFiniteFun_def [Fintype X] [Fintype Y] [Nonempty Z] (g : X → Y → Z) :
    InteractiveProtocol.ofFiniteFun g =
      { aliceSpeaks := fun t _ ↦ decide (t.1 < Nat.clog 2 (Fintype.card X))
        aliceBit := fun t x _ ↦
          if _ : t.1 < Nat.clog 2 (Fintype.card X) then (Fintype.equivFin X x).1.testBit t.1
          else false
        bobBit := fun t y _ ↦
          if _ : Nat.clog 2 (Fintype.card X) ≤ t.1 then
            (Fintype.equivFin Y y).1.testBit (t.1 - Nat.clog 2 (Fintype.card X))
          else false
        out := fun τ ↦
          let mX := ∑ i : Fin (Nat.clog 2 (Fintype.card X)),
            if τ ⟨i.1, Nat.lt_add_right _ i.2⟩ then 2 ^ i.1 else 0
          let mY := ∑ j : Fin (Nat.clog 2 (Fintype.card Y)),
            if τ ⟨Nat.clog 2 (Fintype.card X) + j.1, Nat.add_lt_add_left j.2 _⟩
            then 2 ^ j.1 else 0
          if hmX : mX < Fintype.card X then
            if hmY : mY < Fintype.card Y then
              g ((Fintype.equivFin X).symm ⟨mX, hmX⟩) ((Fintype.equivFin Y).symm ⟨mY, hmY⟩)
            else Classical.arbitrary Z
          else Classical.arbitrary Z } := by rfl

/-- Running `InteractiveProtocol.ofFiniteFun g` on $(x, y)$ returns $g(x, y)$. -/
@[grind =] lemma InteractiveProtocol.ofFiniteFun_run [Fintype X] [Fintype Y] [Nonempty Z]
    (g : X → Y → Z) (x : X) (y : Y) :
    (InteractiveProtocol.ofFiniteFun g).run x y = g x y := by
  rw [twoPhase_run (Nat.clog 2 (Fintype.card X)) (Nat.clog 2 (Fintype.card Y))
    (InteractiveProtocol.ofFiniteFun g)
    (fun x i ↦ (Fintype.equivFin X x).1.testBit i.1)
    (fun y _ j ↦ (Fintype.equivFin Y y).1.testBit j.1)
    (fun _ _ ↦ rfl)
    (fun t ht x _ ↦ by simp [InteractiveProtocol.ofFiniteFun, ht])
    (fun t ht y _ ↦ by simp [InteractiveProtocol.ofFiniteFun, ht])]
  dsimp only [InteractiveProtocol.ofFiniteFun]
  have hmX :
      (∑ i : Fin (Nat.clog 2 (Fintype.card X)),
        if (if ht : i.1 < Nat.clog 2 (Fintype.card X) then
            (Fintype.equivFin X x).1.testBit i.1
          else (Fintype.equivFin Y y).1.testBit (i.1 - Nat.clog 2 (Fintype.card X)))
        then 2 ^ i.1 else 0) = (Fintype.equivFin X x).1 :=
    sum_testBit_two_pow (decodeFin_eq_helper x) fun i ↦ by simp [i.2]
  have hmY :
      (∑ j : Fin (Nat.clog 2 (Fintype.card Y)),
        if (if ht : Nat.clog 2 (Fintype.card X) + j.1 < Nat.clog 2 (Fintype.card X) then
            (Fintype.equivFin X x).1.testBit (Nat.clog 2 (Fintype.card X) + j.1)
          else (Fintype.equivFin Y y).1.testBit
            (Nat.clog 2 (Fintype.card X) + j.1 - Nat.clog 2 (Fintype.card X)))
        then 2 ^ j.1 else 0) = (Fintype.equivFin Y y).1 :=
    sum_testBit_two_pow (decodeFin_eq_helper y) fun j ↦ by
      have hnot : ¬ Nat.clog 2 (Fintype.card X) + j.1 < Nat.clog 2 (Fintype.card X) :=
        Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp [hnot]
  simp only [hmX, hmY, (Fintype.equivFin X x).2, (Fintype.equivFin Y y).2, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply]

/-- Canonical $(\lceil \log_2 |X| \rceil + \lceil \log_2 |Z| \rceil)$-bit interactive protocol
evaluating $g : X \to Y \to Z$ when $X$ and $Z$ are finite: Alice transmits $x \in X$ in the first
$\lceil \log_2 |X| \rceil$ rounds, Bob reconstructs $x$ and transmits $g(x, y) \in Z$ in the
remaining $\lceil \log_2 |Z| \rceil$ rounds, and the decoder recovers $g(x, y)$. -/
noncomputable def InteractiveProtocol.ofAliceBobFun [Fintype X] [Fintype Z] [Nonempty Z]
    (g : X → Y → Z) :
    InteractiveProtocol X Y Z (Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Z)) where
  aliceSpeaks t _ := decide (t.1 < Nat.clog 2 (Fintype.card X))
  aliceBit t x _ :=
    if _ : t.1 < Nat.clog 2 (Fintype.card X) then (Fintype.equivFin X x).1.testBit t.1
    else false
  bobBit t y hist :=
    if ht : Nat.clog 2 (Fintype.card X) ≤ t.1 then
      if hx : 0 < Fintype.card X then
        let τ₁ := prefixTranscript ht hist
        let mX := ∑ i : Fin (Nat.clog 2 (Fintype.card X)), if τ₁ i then 2 ^ i.1 else 0
        let x₀ := if hmX : mX < Fintype.card X then (Fintype.equivFin X).symm ⟨mX, hmX⟩
          else @Classical.arbitrary X (Fintype.card_pos_iff.mp hx)
        (Fintype.equivFin Z (g x₀ y)).1.testBit (t.1 - Nat.clog 2 (Fintype.card X))
      else false
    else false
  out τ :=
    let mZ := ∑ j : Fin (Nat.clog 2 (Fintype.card Z)),
      if τ ⟨Nat.clog 2 (Fintype.card X) + j.1, Nat.add_lt_add_left j.2 _⟩ then 2 ^ j.1 else 0
    if hmZ : mZ < Fintype.card Z then (Fintype.equivFin Z).symm ⟨mZ, hmZ⟩
    else Classical.arbitrary Z

/-- Definitional equality unfolding `InteractiveProtocol.ofAliceBobFun`. -/
lemma InteractiveProtocol.ofAliceBobFun_def [Fintype X] [Fintype Z] [Nonempty Z] (g : X → Y → Z) :
    InteractiveProtocol.ofAliceBobFun g =
      { aliceSpeaks := fun t _ ↦ decide (t.1 < Nat.clog 2 (Fintype.card X))
        aliceBit := fun t x _ ↦
          if _ : t.1 < Nat.clog 2 (Fintype.card X) then (Fintype.equivFin X x).1.testBit t.1
          else false
        bobBit := fun t y hist ↦
          if ht : Nat.clog 2 (Fintype.card X) ≤ t.1 then
            if hx : 0 < Fintype.card X then
              let τ₁ := prefixTranscript ht hist
              let mX := ∑ i : Fin (Nat.clog 2 (Fintype.card X)), if τ₁ i then 2 ^ i.1 else 0
              let x₀ := if hmX : mX < Fintype.card X then (Fintype.equivFin X).symm ⟨mX, hmX⟩
                else @Classical.arbitrary X (Fintype.card_pos_iff.mp hx)
              (Fintype.equivFin Z (g x₀ y)).1.testBit (t.1 - Nat.clog 2 (Fintype.card X))
            else false
          else false
        out := fun τ ↦
          let mZ := ∑ j : Fin (Nat.clog 2 (Fintype.card Z)),
            if τ ⟨Nat.clog 2 (Fintype.card X) + j.1, Nat.add_lt_add_left j.2 _⟩
            then 2 ^ j.1 else 0
          if hmZ : mZ < Fintype.card Z then (Fintype.equivFin Z).symm ⟨mZ, hmZ⟩
          else Classical.arbitrary Z } := by rfl

/-- Running `InteractiveProtocol.ofAliceBobFun g` on $(x, y)$ returns $g(x, y)$. -/
@[grind =] lemma InteractiveProtocol.ofAliceBobFun_run [Fintype X] [Fintype Z] [Nonempty Z]
    (g : X → Y → Z) (x : X) (y : Y) :
    (InteractiveProtocol.ofAliceBobFun g).run x y = g x y := by
  have hcx : 0 < Fintype.card X := @Fintype.card_pos X _ ⟨x⟩
  let bFn : Y → (Fin (Nat.clog 2 (Fintype.card X)) → Bool) →
      Fin (Nat.clog 2 (Fintype.card Z)) → Bool :=
    fun y τ₁ j ↦
      let mX := ∑ i : Fin (Nat.clog 2 (Fintype.card X)), if τ₁ i then 2 ^ i.1 else 0
      let x₀ := if hmX : mX < Fintype.card X then (Fintype.equivFin X).symm ⟨mX, hmX⟩
        else @Classical.arbitrary X ⟨x⟩
      (Fintype.equivFin Z (g x₀ y)).1.testBit j.1
  rw [twoPhase_run (Nat.clog 2 (Fintype.card X)) (Nat.clog 2 (Fintype.card Z))
    (InteractiveProtocol.ofAliceBobFun g)
    (fun x i ↦ (Fintype.equivFin X x).1.testBit i.1) bFn
    (fun _ _ ↦ rfl)
    (fun t ht x _ ↦ by simp [InteractiveProtocol.ofAliceBobFun, ht])
    (fun t ht y hist ↦ by simp [InteractiveProtocol.ofAliceBobFun, ht, hcx, bFn])]
  have hmX :
      (∑ i : Fin (Nat.clog 2 (Fintype.card X)),
        if (Fintype.equivFin X x).1.testBit i.1 then 2 ^ i.1 else 0) =
        (Fintype.equivFin X x).1 :=
    sum_testBit_two_pow (decodeFin_eq_helper x) fun _ ↦ rfl
  have hmZ :
      (∑ j : Fin (Nat.clog 2 (Fintype.card Z)),
        if (if ht : Nat.clog 2 (Fintype.card X) + j.1 < Nat.clog 2 (Fintype.card X) then
            (Fintype.equivFin X x).1.testBit (Nat.clog 2 (Fintype.card X) + j.1)
          else bFn y (fun i ↦ (Fintype.equivFin X x).1.testBit i.1)
            ⟨Nat.clog 2 (Fintype.card X) + j.1 - Nat.clog 2 (Fintype.card X), by omega⟩)
        then 2 ^ j.1 else 0) = (Fintype.equivFin Z (g x y)).1 :=
    sum_testBit_two_pow (decodeFin_eq_helper (g x y)) fun j ↦ by
      have hnot : ¬ Nat.clog 2 (Fintype.card X) + j.1 < Nat.clog 2 (Fintype.card X) :=
        Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hnot, ↓reduceDIte, bFn, hmX, (Fintype.equivFin X x).2, Fin.eta,
        Equiv.symm_apply_apply, Nat.add_sub_cancel_left]
  dsimp only [InteractiveProtocol.ofAliceBobFun]
  simp only [hmZ, (Fintype.equivFin Z (g x y)).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

end ProtocolPaddingAndEncoding

/-! ### Deterministic Communication Complexity -/

section DeterministicComplexity

variable {X Y Z : Type*}

/-- Deterministic two-player blackboard communication complexity $CC(f)$ of $f : X \times Y \to Z$,
defined as the infimum of round counts $c \in \mathbb{N}$ admitting a $c$-bit interactive protocol
that computes $f$. -/
noncomputable def commComplexity (f : X × Y → Z) : ℕ :=
  sInf { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f }

/-- Definitional equality unfolding `commComplexity`. -/
lemma commComplexity_def (f : X × Y → Z) :
    commComplexity f = sInf { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } := by rfl

/-- Any $c$-bit interactive protocol computing $f$ witnesses `commComplexity f ≤ c`. -/
theorem commComplexity_le_of_computes {f : X × Y → Z} {c : ℕ}
    {P : InteractiveProtocol X Y Z c} (hP : P.Computes f) :
    commComplexity f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- Any binary communication tree $T$ computing $f$ on all inputs witnesses
$CC(f) \le 2 \cdot \mathrm{depth}(T)$. -/
theorem commComplexity_le_of_commTree {f : X × Y → Z}
    (T : CommTree X Y Z) (hT : ∀ x y, T.reachLabel x y = f (x, y)) :
    commComplexity f ≤ 2 * T.depth :=
  commComplexity_le_of_computes (P := T.toInteractiveProtocol) fun x y ↦
    (T.toInteractiveProtocol_run x y).trans (hT x y)

/-- Deterministic tree communication complexity $D_{\mathrm{tree}}(f)$ never exceeds interactive
blackboard communication complexity $CC(f)$. -/
theorem classicalComplexity_le_commComplexity (f : X × Y → Z) :
    classicalComplexity (some ∘ f) ≤ commComplexity f := by
  by_cases hne : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f }.Nonempty
  · obtain ⟨P, hP⟩ := Nat.sInf_mem hne
    exact classicalComplexity_le_of_exists (HasClassicalComplexity.of_interactiveProtocol hP)
  · have hemp_cc : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hemp_cl : { d : ℕ | HasClassicalComplexity (some ∘ f) d } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hd ↦ by
        obtain ⟨T, _, hT⟩ := hasClassicalComplexity_iff.mp hd
        exact hne ⟨2 * T.depth, T.toInteractiveProtocol, fun x y ↦
          (T.toInteractiveProtocol_run x y).trans
            ((T.runGlobal_eq x y).symm.trans
              ((CommTree.computes_iff_computesPartial.mpr hT) x y))⟩
    rw [classicalComplexity_def, commComplexity_def, hemp_cl, hemp_cc]

/-- Deterministic interactive blackboard communication complexity $CC(f)$ is at most twice the
deterministic tree communication complexity $D_{\mathrm{tree}}(f)$. -/
theorem commComplexity_le_two_mul_classicalComplexity (f : X × Y → Z) :
    commComplexity f ≤ 2 * classicalComplexity (some ∘ f) := by
  by_cases hne : { d : ℕ | HasClassicalComplexity (some ∘ f) d }.Nonempty
  · obtain ⟨T, hTd, hT⟩ := hasClassicalComplexity_iff.mp (Nat.sInf_mem hne)
    have hcomp : ∀ x y, T.reachLabel x y = f (x, y) := fun x y ↦
      (T.runGlobal_eq x y).symm.trans ((CommTree.computes_iff_computesPartial.mpr hT) x y)
    exact (commComplexity_le_of_commTree T hcomp).trans (Nat.mul_le_mul_left 2 hTd)
  · have hemp_cl : { d : ℕ | HasClassicalComplexity (some ∘ f) d } = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hemp_cc : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨P, hP⟩ ↦
        hne ⟨_, HasClassicalComplexity.of_interactiveProtocol hP⟩
    rw [commComplexity_def, classicalComplexity_def, hemp_cc, hemp_cl, Nat.sInf_empty]

/-- For nonempty output codomain $Z$, `commComplexity f ≤ c` holds if and only if some $c$-bit
interactive protocol computes $f$. -/
theorem commComplexity_le_iff [Finite X] [Finite Y] [Nonempty Z] (f : X × Y → Z) (c : ℕ) :
    commComplexity f ≤ c ↔ ∃ P : InteractiveProtocol X Y Z c, P.Computes f := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  refine ⟨fun hc ↦ ?_, fun ⟨P, hP⟩ ↦ commComplexity_le_of_computes hP⟩
  have hne : { c' : ℕ | ∃ P : InteractiveProtocol X Y Z c', P.Computes f }.Nonempty :=
    ⟨Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y),
      InteractiveProtocol.ofFiniteFun (Function.curry f),
      fun x y ↦ InteractiveProtocol.ofFiniteFun_run (Function.curry f) x y⟩
  obtain ⟨P₀, hP₀⟩ := Nat.sInf_mem hne
  exact ⟨P₀.pad hc, (P₀.computes_pad_iff hc f).mpr hP₀⟩

/-- Universal logarithmic upper bound
$CC(f) \le \lceil \log_2 |X| \rceil + \lceil \log_2 |Y| \rceil$ for any function
$f : X \times Y \to Z$ on finite domains $X, Y$. -/
theorem commComplexity_le_clog [Fintype X] [Fintype Y] (f : X × Y → Z) :
    commComplexity f ≤ Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y) := by
  by_cases hZ : Nonempty Z
  · exact commComplexity_le_of_computes
      (P := @InteractiveProtocol.ofFiniteFun X Y Z _ _ hZ (Function.curry f))
      fun x y ↦ @InteractiveProtocol.ofFiniteFun_run X Y Z _ _ hZ (Function.curry f) x y
  · have hemp : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro P _
      exact hZ ⟨P.out (fun _ ↦ false)⟩
    rw [commComplexity_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Logarithmic upper bound $CC(f) \le \lceil \log_2 |X| \rceil + \lceil \log_2 |Z| \rceil$ when
both the first domain $X$ and output codomain $Z$ are finite. -/
theorem commComplexity_le_clog_of_fintype_codomain [Fintype X] [Fintype Z]
    (f : X × Y → Z) :
    commComplexity f ≤ Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Z) := by
  by_cases hZ : Nonempty Z
  · exact commComplexity_le_of_computes
      (P := @InteractiveProtocol.ofAliceBobFun X Y Z _ _ hZ (Function.curry f))
      fun x y ↦ @InteractiveProtocol.ofAliceBobFun_run X Y Z _ _ hZ (Function.curry f) x y
  · have hemp : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro P _
      exact hZ ⟨P.out (fun _ ↦ false)⟩
    rw [commComplexity_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- One-sided logarithmic upper bound $CC(f) \le \lceil \log_2 |X| \rceil$ when $f(x, y) = g(x)$
depends only on Alice's input $x \in X$. -/
theorem commComplexity_le_clog_of_fst [Fintype X] (f : X × Y → Z) {g : X → Z}
    (hf : ∀ x y, f (x, y) = g x) :
    commComplexity f ≤ Nat.clog 2 (Fintype.card X) := by
  by_cases hZ : Nonempty Z
  · exact commComplexity_le_of_computes
      (P := @InteractiveProtocol.ofAliceFun X Y Z _ hZ g)
      fun x y ↦ (@InteractiveProtocol.ofAliceFun_run X Y Z _ hZ g x y).trans (hf x y).symm
  · have hemp : { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, P.Computes f } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro P _
      exact hZ ⟨P.out (fun _ ↦ false)⟩
    rw [commComplexity_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Every constant function $f(p) = z_0$ has deterministic communication complexity $0$. -/
theorem commComplexity_eq_zero_of_const {f : X × Y → Z} (z₀ : Z)
    (hf : ∀ p, f p = z₀) :
    commComplexity f = 0 := by
  let P₀ : InteractiveProtocol X Y Z 0 :=
    ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ z₀⟩
  have hP₀ : P₀.Computes f := fun x y ↦ (hf (x, y)).symm
  exact Nat.eq_zero_of_le_zero (commComplexity_le_of_computes hP₀)

/-- Fooling-set lower bound for deterministic communication complexity: any finite fooling set $F$
for $f$ satisfies $|F| \le 2^{CC(f)}$. -/
theorem card_foolingSet_le_two_pow_commComplexity [Finite X] [Finite Y] {f : X × Y → Z}
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) :
    F.card ≤ 2 ^ commComplexity f := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, _⟩
  · simp
  · have hZ : Nonempty Z := ⟨f p₀⟩
    obtain ⟨P, hP⟩ := (@commComplexity_le_iff X Y Z _ _ hZ f (commComplexity f)).mp le_rfl
    exact P.card_foolingSet_le_two_pow hP hF

end DeterministicComplexity

/-! ### Distributional Error and Distributional Communication Complexity -/

section DistributionalComplexity

variable {X Y Z : Type*}

/-- Distributional error $\mathrm{err}_\mu(P, f) := \Pr_{(x, y) \sim \mu}[P(x, y) \ne f(x, y)]$ of
an interactive protocol $P$ with respect to target function $f$ under
$\mu \in \mathrm{PMF}(X \times Y)$. -/
noncomputable def distError [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) : ℝ :=
  ∑ p : X × Y, if P.run p.1 p.2 = f p then 0 else (μ p).toReal

/-- Definitional equality unfolding `distError`. -/
lemma distError_def [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    distError μ P f = ∑ p : X × Y, if P.run p.1 p.2 = f p then 0 else (μ p).toReal := by rfl

/-- Distributional error is always non-negative. -/
theorem distError_nonneg [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    0 ≤ distError μ P f := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Distributional error is bounded above by $1$. -/
theorem distError_le_one [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    distError μ P f ≤ 1 := by
  calc
    distError μ P f ≤ ∑ p : X × Y, (μ p).toReal := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    _ = 1 := PMF.sum_toReal_eq_one μ

/-- Padding a protocol preserves its distributional error under any
$\mu \in \mathrm{PMF}(X \times Y)$. -/
@[simp, grind =] theorem distError_pad [Fintype X] [Fintype Y] [DecidableEq Z]
    {c c' : ℕ} (h : c ≤ c') (μ : PMF (X × Y)) (P : InteractiveProtocol X Y Z c)
    (f : X × Y → Z) :
    distError μ (P.pad h) f = distError μ P f := by
  simp only [distError_def, InteractiveProtocol.pad_run]

/-- Any protocol that computes $f$ everywhere has zero distributional error under every $\mu$. -/
theorem distError_eq_zero_of_computes [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} {P : InteractiveProtocol X Y Z c} {f : X × Y → Z}
    (hP : P.Computes f) :
    distError μ P f = 0 := by
  simp only [distError_def]
  exact Finset.sum_eq_zero fun p _ ↦ by simp only [hP p.1 p.2, ↓reduceIte]

/-- Filtered-sum representation of `distError` over the disagreement set
$\{p \mid P(p) \ne f(p)\}$. -/
theorem distError_eq_sum_filter [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {c : ℕ} (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    distError μ P f = ∑ p ∈ Finset.univ.filter (fun p ↦ P.run p.1 p.2 ≠ f p), (μ p).toReal := by
  rw [distError_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : P.run p.1 p.2 = f p
  · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]

/-- Distributional error $\mathrm{err}_\mu(T, f) := \Pr_{(x, y) \sim \mu}[T(x, y) \ne f(x, y)]$ of
a binary communication tree $T$ with respect to target function $f$ under
$\mu \in \mathrm{PMF}(X \times Y)$. -/
noncomputable def distTreeError [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (T : CommTree X Y Z) (f : X × Y → Z) : ℝ :=
  ∑ p : X × Y, if T.reachLabel p.1 p.2 = f p then 0 else (μ p).toReal

/-- Definitional equality unfolding `distTreeError`. -/
lemma distTreeError_def [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (T : CommTree X Y Z) (f : X × Y → Z) :
    distTreeError μ T f =
      ∑ p : X × Y, if T.reachLabel p.1 p.2 = f p then 0 else (μ p).toReal := by rfl

/-- Distributional error of the $2 \cdot \mathrm{depth}(T)$-round interactive protocol
`T.toInteractiveProtocol` coincides with `distTreeError μ T f`. -/
@[simp, grind =] theorem distError_toInteractiveProtocol [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (T : CommTree X Y Z) (f : X × Y → Z) :
    distError μ T.toInteractiveProtocol f = distTreeError μ T f := by
  simp only [distError_def, distTreeError_def, CommTree.toInteractiveProtocol_run]

/-- Distributional communication complexity $D^\mu_\varepsilon(f)$ of $f : X \times Y \to Z$ under
distribution $\mu \in \mathrm{PMF}(X \times Y)$ at error tolerance $\varepsilon \in \mathbb{R}$,
defined as the minimum round count $c \in \mathbb{N}$ of an interactive protocol with
$\mathrm{err}_\mu(P, f) \le \varepsilon$. -/
noncomputable def distCommComplexity [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (ε : ℝ) (f : X × Y → Z) : ℕ :=
  sInf { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, distError μ P f ≤ ε }

/-- Definitional equality unfolding `distCommComplexity`. -/
lemma distCommComplexity_def [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (ε : ℝ) (f : X × Y → Z) :
    distCommComplexity μ ε f =
      sInf { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, distError μ P f ≤ ε } := by rfl

/-- Any $c$-bit protocol with distributional error at most $\varepsilon$ witnesses
$D^\mu_\varepsilon(f) \le c$. -/
theorem distCommComplexity_le_of_distError_le [Fintype X] [Fintype Y] [DecidableEq Z]
    {μ : PMF (X × Y)} {ε : ℝ} {f : X × Y → Z} {c : ℕ}
    {P : InteractiveProtocol X Y Z c} (h : distError μ P f ≤ ε) :
    distCommComplexity μ ε f ≤ c :=
  Nat.sInf_le ⟨P, h⟩

/-- For $\varepsilon \ge 0$, $D^\mu_\varepsilon(f) \le c$ holds if and only if some $c$-bit
interactive protocol achieves distributional error at most $\varepsilon$ under $\mu$. -/
theorem distCommComplexity_le_iff [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) (ε : ℝ) (hε : 0 ≤ ε) (f : X × Y → Z) (c : ℕ) :
    distCommComplexity μ ε f ≤ c ↔ ∃ P : InteractiveProtocol X Y Z c, distError μ P f ≤ ε := by
  refine ⟨fun hc ↦ ?_, fun ⟨P, hP⟩ ↦ distCommComplexity_le_of_distError_le hP⟩
  obtain ⟨p₀, _⟩ := μ.support_nonempty
  have hZ : Nonempty Z := ⟨f p₀⟩
  let P_full := @InteractiveProtocol.ofFiniteFun X Y Z _ _ hZ (Function.curry f)
  have hfull : distError μ P_full f ≤ ε :=
    (distError_eq_zero_of_computes μ
      (fun x y ↦ @InteractiveProtocol.ofFiniteFun_run X Y Z _ _ hZ
        (Function.curry f) x y)).le.trans hε
  have hne : { c' : ℕ | ∃ P : InteractiveProtocol X Y Z c', distError μ P f ≤ ε }.Nonempty :=
    ⟨Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y), P_full, hfull⟩
  obtain ⟨P₀, hP₀⟩ := Nat.sInf_mem hne
  exact ⟨P₀.pad hc, (distError_pad hc μ P₀ f).trans_le hP₀⟩

/-- Any binary communication tree $T$ with distributional error at most $\varepsilon \ge 0$ under
$\mu$ witnesses $D^\mu_\varepsilon(f) \le 2 \cdot \mathrm{depth}(T)$. -/
theorem distCommComplexity_le_of_commTree [Fintype X] [Fintype Y] [DecidableEq Z]
    {μ : PMF (X × Y)} {ε : ℝ} {f : X × Y → Z} (hε : 0 ≤ ε)
    (T : CommTree X Y Z) (hT : distTreeError μ T f ≤ ε) :
    distCommComplexity μ ε f ≤ 2 * T.depth := by
  rw [distCommComplexity_le_iff μ ε hε f (2 * T.depth)]
  exact ⟨T.toInteractiveProtocol, (distError_toInteractiveProtocol μ T f).trans_le hT⟩

/-- For $\varepsilon \ge 0$, distributional communication complexity is bounded above by
deterministic communication complexity: $D^\mu_\varepsilon(f) \le CC(f)$. -/
theorem distCommComplexity_le_commComplexity [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) (f : X × Y → Z) :
    distCommComplexity μ ε f ≤ commComplexity f := by
  obtain ⟨p₀, _⟩ := μ.support_nonempty
  have hZ : Nonempty Z := ⟨f p₀⟩
  obtain ⟨P, hP⟩ := (@commComplexity_le_iff X Y Z _ _ hZ f (commComplexity f)).mp le_rfl
  exact distCommComplexity_le_of_distError_le ((distError_eq_zero_of_computes μ hP).le.trans hε)

/-- Universal logarithmic upper bound
$D^\mu_\varepsilon(f) \le \lceil \log_2 |X| \rceil + \lceil \log_2 |Y| \rceil$ for
$\varepsilon \ge 0$. -/
theorem distCommComplexity_le_clog [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) (f : X × Y → Z) :
    distCommComplexity μ ε f ≤ Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y) :=
  (distCommComplexity_le_commComplexity μ hε f).trans (commComplexity_le_clog f)

/-- Logarithmic upper bound
$D^\mu_\varepsilon(f) \le \lceil \log_2 |X| \rceil + \lceil \log_2 |Z| \rceil$ for
$\varepsilon \ge 0$ when the output codomain $Z$ is finite. -/
theorem distCommComplexity_le_clog_of_fintype_codomain [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (μ : PMF (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) (f : X × Y → Z) :
    distCommComplexity μ ε f ≤ Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Z) :=
  (distCommComplexity_le_commComplexity μ hε f).trans
    (commComplexity_le_clog_of_fintype_codomain f)

/-- One-sided logarithmic upper bound $D^\mu_\varepsilon(f) \le \lceil \log_2 |X| \rceil$ for
$\varepsilon \ge 0$ when $f(x, y) = g(x)$ depends only on Alice's input. -/
theorem distCommComplexity_le_clog_of_fst [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) (f : X × Y → Z) {g : X → Z}
    (hf : ∀ x y, f (x, y) = g x) :
    distCommComplexity μ ε f ≤ Nat.clog 2 (Fintype.card X) :=
  (distCommComplexity_le_commComplexity μ hε f).trans (commComplexity_le_clog_of_fst f hf)

/-- Distributional communication complexity $D^\mu_\varepsilon(f)$ is antitone in the error
tolerance $\varepsilon \ge 0$: if $0 \le \varepsilon_1 \le \varepsilon_2$, then
$D^\mu_{\varepsilon_2}(f) \le D^\mu_{\varepsilon_1}(f)$. -/
theorem distCommComplexity_anti [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (f : X × Y → Z) :
    distCommComplexity μ ε₂ f ≤ distCommComplexity μ ε₁ f := by
  rw [distCommComplexity_le_iff μ ε₂ (hε₁.trans hε) f]
  obtain ⟨P, hP⟩ := (distCommComplexity_le_iff μ ε₁ hε₁ f (distCommComplexity μ ε₁ f)).mp le_rfl
  exact ⟨P, hP.trans hε⟩

/-- At error tolerance $\varepsilon \ge 1$, every function has $D^\mu_\varepsilon(f) = 0$. -/
theorem distCommComplexity_eq_zero_of_one_le [Fintype X] [Fintype Y] [DecidableEq Z]
    (μ : PMF (X × Y)) {ε : ℝ} (hε : 1 ≤ ε) (f : X × Y → Z) :
    distCommComplexity μ ε f = 0 := by
  obtain ⟨p₀, _⟩ := μ.support_nonempty
  let P₀ : InteractiveProtocol X Y Z 0 :=
    ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ f p₀⟩
  exact Nat.eq_zero_of_le_zero
    (distCommComplexity_le_of_distError_le ((distError_le_one μ P₀ f).trans hε))

end DistributionalComplexity

/-! ### Strong Distributional Communication Complexity -/

section StrongDistributionalComplexity

variable {X Y Z : Type*}

/-- Strong (worst-product-distribution) distributional communication complexity $SD_\varepsilon(f)$
of $f : X \times Y \to Z$ at error tolerance $\varepsilon \in \mathbb{R}$, defined as the supremum
of $D^{\mu_A \otimes \mu_B}_\varepsilon(f)$ over all independent product distributions
$\mu_A \in \mathrm{PMF}(X)$ and $\mu_B \in \mathrm{PMF}(Y)$. -/
noncomputable def strongDistCommComplexity [Fintype X] [Fintype Y] [DecidableEq Z]
    (ε : ℝ) (f : X × Y → Z) : ℕ :=
  sSup { d : ℕ | ∃ (μA : PMF X) (μB : PMF Y), d = distCommComplexity (μA.prod μB) ε f }

/-- Definitional equality unfolding `strongDistCommComplexity`. -/
lemma strongDistCommComplexity_def [Fintype X] [Fintype Y] [DecidableEq Z]
    (ε : ℝ) (f : X × Y → Z) :
    strongDistCommComplexity ε f =
      sSup { d : ℕ | ∃ (μA : PMF X) (μB : PMF Y), d = distCommComplexity (μA.prod μB) ε f } := by
  rfl

private lemma bddAbove_strongDistCommComplexity_set [Fintype X] [Fintype Y] [DecidableEq Z]
    (ε : ℝ) (f : X × Y → Z) :
    BddAbove { d : ℕ | ∃ (μA : PMF X) (μB : PMF Y), d = distCommComplexity (μA.prod μB) ε f } := by
  refine ⟨Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y), ?_⟩
  rintro d ⟨μA, μB, rfl⟩
  by_cases hε : 0 ≤ ε
  · exact distCommComplexity_le_clog (μA.prod μB) hε f
  · push Not at hε
    have hemp :
        { c : ℕ | ∃ P : InteractiveProtocol X Y Z c, distError (μA.prod μB) P f ≤ ε } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro P hP
      linarith [distError_nonneg (μA.prod μB) P f]
    rw [distCommComplexity_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- If $D^{\mu_A \otimes \mu_B}_\varepsilon(f) \le c$ for every pair of independent distributions
$(\mu_A, \mu_B)$, then $SD_\varepsilon(f) \le c$. -/
theorem strongDistCommComplexity_le_of_forall [Fintype X] [Fintype Y] [DecidableEq Z]
    {ε : ℝ} {f : X × Y → Z} {c : ℕ}
    (hc : ∀ (μA : PMF X) (μB : PMF Y), distCommComplexity (μA.prod μB) ε f ≤ c) :
    strongDistCommComplexity ε f ≤ c := by
  rw [strongDistCommComplexity_def]
  by_cases hne :
      { d : ℕ | ∃ (μA : PMF X) (μB : PMF Y), d = distCommComplexity (μA.prod μB) ε f }.Nonempty
  · refine csSup_le hne ?_
    rintro d ⟨μA, μB, rfl⟩
    exact hc μA μB
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- For every product distribution $\mu_A \otimes \mu_B$,
$D^{\mu_A \otimes \mu_B}_\varepsilon(f) \le SD_\varepsilon(f)$. -/
theorem distCommComplexity_prod_le_strongDistCommComplexity [Fintype X] [Fintype Y] [DecidableEq Z]
    (ε : ℝ) (f : X × Y → Z) (μA : PMF X) (μB : PMF Y) :
    distCommComplexity (μA.prod μB) ε f ≤ strongDistCommComplexity ε f :=
  le_csSup (bddAbove_strongDistCommComplexity_set ε f) ⟨μA, μB, rfl⟩

/-- For $\varepsilon \ge 0$, strong distributional communication complexity is bounded above by
deterministic communication complexity: $SD_\varepsilon(f) \le CC(f)$. -/
theorem strongDistCommComplexity_le_commComplexity [Fintype X] [Fintype Y] [DecidableEq Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X × Y → Z) :
    strongDistCommComplexity ε f ≤ commComplexity f :=
  strongDistCommComplexity_le_of_forall fun μA μB ↦
    distCommComplexity_le_commComplexity (μA.prod μB) hε f

/-- Strong distributional communication complexity $SD_\varepsilon(f)$ is antitone in
$\varepsilon \ge 0$: if $0 \le \varepsilon_1 \le \varepsilon_2$, then
$SD_{\varepsilon_2}(f) \le SD_{\varepsilon_1}(f)$. -/
theorem strongDistCommComplexity_anti [Fintype X] [Fintype Y] [DecidableEq Z]
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (f : X × Y → Z) :
    strongDistCommComplexity ε₂ f ≤ strongDistCommComplexity ε₁ f :=
  strongDistCommComplexity_le_of_forall fun μA μB ↦
    (distCommComplexity_anti (μA.prod μB) hε₁ hε f).trans
      (distCommComplexity_prod_le_strongDistCommComplexity ε₁ f μA μB)

end StrongDistributionalComplexity

/-! ### Set Disjointness Benchmark -/

section SetDisjointness

/-- The $n$-element set disjointness predicate
$\mathsf{DISJ}_n : \mathcal{P}([n]) \times \mathcal{P}([n]) \to \mathrm{Bool}$, mapping $(A, B)$ to
`true` iff $A \cap B = \emptyset$. -/
def disjFn (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : Bool :=
  decide (Disjoint p.1 p.2)

/-- Definitional equality unfolding `disjFn`. -/
lemma disjFn_def (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    disjFn n p = decide (Disjoint p.1 p.2) := by rfl

/-- Evaluation of `disjFn n` on a pair of subsets $(A, B)$ of $\mathrm{Fin}\,n$. -/
@[simp, grind =] lemma disjFn_apply (n : ℕ) (A B : Finset (Fin n)) :
    disjFn n (A, B) = decide (Disjoint A B) := by rfl

/-- Characterization of when `disjFn n (A, B)` evaluates to `true`. -/
@[grind =] lemma disjFn_eq_true_iff (n : ℕ) (A B : Finset (Fin n)) :
    disjFn n (A, B) = true ↔ Disjoint A B := by
  simp [disjFn_apply]

/-- Symmetry of set disjointness: $\mathsf{DISJ}_n(A, B) = \mathsf{DISJ}_n(B, A)$. -/
lemma disjFn_symm (n : ℕ) (A B : Finset (Fin n)) :
    disjFn n (A, B) = disjFn n (B, A) := by
  simp [disjFn_apply, disjoint_comm]

/-- Canonical $(n + 1)$-bit interactive protocol computing $\mathsf{DISJ}_n$: Alice sends the $n$
indicator bits $\mathbf{1}_{i \in A}$ for $i \in [n]$, Bob reconstructs $A$ and sends the single
answer bit $\mathbf{1}_{A \cap B = \emptyset}$ at round $n$, and the decoder outputs that bit. -/
def disjProtocol (n : ℕ) :
    InteractiveProtocol (Finset (Fin n)) (Finset (Fin n)) Bool (n + 1) where
  aliceSpeaks t _ := decide (t.1 < n)
  aliceBit t A _ := if ht : t.1 < n then decide (⟨t.1, ht⟩ ∈ A) else false
  bobBit t B hist :=
    if ht : n ≤ t.1 then
      let τ₁ := prefixTranscript ht hist
      decide (Disjoint (Finset.univ.filter fun i : Fin n ↦ τ₁ i = true) B)
    else false
  out τ := τ ⟨n, Nat.lt_succ_self n⟩

/-- Definitional equality unfolding `disjProtocol`. -/
lemma disjProtocol_def (n : ℕ) :
    disjProtocol n =
      { aliceSpeaks := fun t _ ↦ decide (t.1 < n)
        aliceBit := fun t A _ ↦ if ht : t.1 < n then decide (⟨t.1, ht⟩ ∈ A) else false
        bobBit := fun t B hist ↦
          if ht : n ≤ t.1 then
            let τ₁ := prefixTranscript ht hist
            decide (Disjoint (Finset.univ.filter fun i : Fin n ↦ τ₁ i = true) B)
          else false
        out := fun τ ↦ τ ⟨n, Nat.lt_succ_self n⟩ } := by rfl

/-- The $(n + 1)$-bit indicator protocol `disjProtocol n` computes `disjFn n`. -/
theorem computes_disjProtocol (n : ℕ) : (disjProtocol n).Computes (disjFn n) := by
  intro A B
  rw [twoPhase_run n 1 (disjProtocol n)
    (fun A i ↦ decide (i ∈ A))
    (fun B τ₁ _ ↦ decide (Disjoint (Finset.univ.filter fun i : Fin n ↦ τ₁ i = true) B))
    (fun _ _ ↦ rfl)
    (fun t ht A _ ↦ by simp [disjProtocol, ht])
    (fun t ht B hist ↦ by simp [disjProtocol, ht])]
  dsimp only [disjProtocol]
  simp [disjFn_apply]

/-- Deterministic blackboard communication complexity upper bound
$CC(\mathsf{DISJ}_n) \le n + 1$. -/
theorem commComplexity_disjFn_le (n : ℕ) : commComplexity (disjFn n) ≤ n + 1 :=
  commComplexity_le_of_computes (computes_disjProtocol n)

/-- At $n = 0$, $\mathsf{DISJ}_0$ is constantly `true` and has deterministic communication
complexity $0$. -/
theorem commComplexity_disjFn_zero : commComplexity (disjFn 0) = 0 := by
  refine commComplexity_eq_zero_of_const true fun ⟨A, B⟩ ↦ ?_
  have hA : A = ∅ := Subsingleton.elim A ∅
  have hB : B = ∅ := Subsingleton.elim B ∅
  simp [hA, hB]

/-- For every $n \ge 1$, any deterministic blackboard protocol computing $\mathsf{DISJ}_n$ requires
at least $n + 1$ bits: $n + 1 \le CC(\mathsf{DISJ}_n)$. -/
theorem le_commComplexity_disjFn {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ commComplexity (disjFn n) := by
  classical
  let F : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.image (fun A : Finset (Fin n) ↦ (A, Aᶜ))
  have hinjF : Function.Injective (fun A : Finset (Fin n) ↦ (A, Aᶜ)) := fun A₁ A₂ h ↦
    (Prod.mk.inj h).1
  have hcardF : F.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hfool : IsFoolingSet (disjFn n) (F : Set (Finset (Fin n) × Finset (Fin n))) := by
    refine ⟨true, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨A, _, rfl⟩
      simp [disjoint_compl_right]
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨A₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨A₂, _, rfl⟩
      have hAne : A₁ ≠ A₂ := fun h ↦ hne (by subst h; rfl)
      by_cases hsub : A₁ ⊆ A₂
      · have hnot : ¬ A₂ ⊆ A₁ := fun h21 ↦ hAne (Finset.Subset.antisymm hsub h21)
        obtain ⟨i, hi₂, hi₁⟩ := Finset.not_subset.mp hnot
        refine Or.inr ?_
        have hnd : ¬ Disjoint A₂ A₁ᶜ :=
          Finset.not_disjoint_iff.mpr ⟨i, hi₂, Finset.mem_compl.mpr hi₁⟩
        rw [disjFn_apply, decide_eq_false hnd]
        exact Bool.false_ne_true
      · obtain ⟨i, hi₁, hi₂⟩ := Finset.not_subset.mp hsub
        refine Or.inl ?_
        have hnd : ¬ Disjoint A₁ A₂ᶜ :=
          Finset.not_disjoint_iff.mpr ⟨i, hi₁, Finset.mem_compl.mpr hi₂⟩
        rw [disjFn_apply, decide_eq_false hnd]
        exact Bool.false_ne_true
  obtain ⟨P, hP⟩ := (commComplexity_le_iff (disjFn n) (commComplexity (disjFn n))).mp le_rfl
  have hpow : 2 ^ n ≤ 2 ^ commComplexity (disjFn n) :=
    hcardF ▸ P.card_foolingSet_le_two_pow hP hfool
  have hle : n ≤ commComplexity (disjFn n) :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow
  by_contra hlt
  have heq : commComplexity (disjFn n) = n := by omega
  have hinjT : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) ↦ P.transcript p.1 p.2)
      (F : Set (Finset (Fin n) × Finset (Fin n))) := fun p₁ hp₁ p₂ hp₂ heqT ↦
    subsingleton_inter_of_isCombRectangle_of_isFoolingSet
      (P.isCombRectangle_transcriptFiber (P.transcript p₁.1 p₁.2))
      (P.isMonochromatic_transcriptFiber hP (P.transcript p₁.1 p₁.2))
      hfool ⟨rfl, hp₁⟩ ⟨heqT.symm, hp₂⟩
  have hcardImg : (F.image (fun p ↦ P.transcript p.1 p.2)).card =
      Fintype.card (Fin (commComplexity (disjFn n)) → Bool) := by
    rw [Finset.card_image_of_injOn hinjT, hcardF, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, heq]
  have himgUniv : F.image (fun p ↦ P.transcript p.1 p.2) = Finset.univ :=
    Finset.eq_univ_of_card _ hcardImg
  have hmem : P.transcript Finset.univ Finset.univ ∈
      F.image (fun p ↦ P.transcript p.1 p.2) := by
    rw [himgUniv]
    exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨p, hpF, hpT⟩
  rcases Finset.mem_image.mp hpF with ⟨A, _, rfl⟩
  have htrue : P.run A Aᶜ = true :=
    (hP A Aᶜ).trans (by simp [disjoint_compl_right])
  have hfalse : P.run Finset.univ Finset.univ = false := by
    rw [hP Finset.univ Finset.univ]
    have hnd : ¬ Disjoint (Finset.univ : Finset (Fin n)) Finset.univ :=
      Finset.not_disjoint_iff.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, Finset.mem_univ _⟩
    rw [disjFn_apply, decide_eq_false hnd]
  have hsame : P.run A Aᶜ = P.run Finset.univ Finset.univ := by
    rw [InteractiveProtocol.run_eq, InteractiveProtocol.run_eq, hpT]
  rw [htrue, hfalse] at hsame
  exact Bool.noConfusion hsame

/-- Exact deterministic blackboard communication complexity $CC(\mathsf{DISJ}_n) = n + 1$ for
every $n \ge 1$. -/
theorem commComplexity_disjFn_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    commComplexity (disjFn n) = n + 1 :=
  le_antisymm (commComplexity_disjFn_le n) (le_commComplexity_disjFn hn)

/-- Distributional communication complexity upper bound
$D^\mu_\varepsilon(\mathsf{DISJ}_n) \le n + 1$ for every $\mu$ and $\varepsilon \ge 0$. -/
theorem distCommComplexity_disjFn_le (n : ℕ) (μ : PMF (Finset (Fin n) × Finset (Fin n)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    distCommComplexity μ ε (disjFn n) ≤ n + 1 :=
  (distCommComplexity_le_commComplexity μ hε (disjFn n)).trans (commComplexity_disjFn_le n)

/-- Strong distributional communication complexity upper bound
$SD_\varepsilon(\mathsf{DISJ}_n) \le n + 1$ for every $\varepsilon \ge 0$. -/
theorem strongDistCommComplexity_disjFn_le_self (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    strongDistCommComplexity ε (disjFn n) ≤ n + 1 :=
  strongDistCommComplexity_le_of_forall fun μA μB ↦
    distCommComplexity_disjFn_le n (μA.prod μB) hε

end SetDisjointness

/-! ### Non-Vacuity and Sharpness Witnesses on Bool × Bool -/

section BoolWitnesses

private noncomputable def unifBoolProd : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma unifBoolProd_toReal (p : Bool × Bool) : (unifBoolProd p).toReal = 1 / 4 := by
  simp only [unifBoolProd, PMF.ofFintype_apply]
  norm_num

private lemma sum_bool_prod (g : Bool × Bool → ℝ) :
    (∑ p : Bool × Bool, g p) =
      g (false, false) + g (false, true) + g (true, false) + g (true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma zero_bit_protocol_const {X Y Z : Type*} (P : InteractiveProtocol X Y Z 0)
    (x : X) (y : Y) :
    P.run x y = P.out Fin.elim0 := by
  rw [InteractiveProtocol.run_eq]
  congr 1

private lemma one_bit_protocol_const_row_or_col (P : InteractiveProtocol Bool Bool Bool 1) :
    (∀ x : Bool, P.run x false = P.run x true) ∨
      (∀ y : Bool, P.run false y = P.run true y) := by
  cases hspeak : P.aliceSpeaks 0 Fin.elim0
  · refine Or.inr fun y ↦ ?_
    rw [InteractiveProtocol.run_eq, InteractiveProtocol.run_eq]
    congr 1
    ext i
    fin_cases i
    rw [InteractiveProtocol.transcript_eq, InteractiveProtocol.transcript_eq]
    change P.partialTranscript false y (0 + 1) le_rfl ⟨0, Nat.zero_lt_one⟩ =
      P.partialTranscript true y (0 + 1) le_rfl ⟨0, Nat.zero_lt_one⟩
    rw [P.partialTranscript_succ_self false y 0 le_rfl,
      P.partialTranscript_succ_self true y 0 le_rfl]
    simp [InteractiveProtocol.stepBit_eq, hspeak]
  · refine Or.inl fun x ↦ ?_
    rw [InteractiveProtocol.run_eq, InteractiveProtocol.run_eq]
    congr 1
    ext i
    fin_cases i
    rw [InteractiveProtocol.transcript_eq, InteractiveProtocol.transcript_eq]
    change P.partialTranscript x false (0 + 1) le_rfl ⟨0, Nat.zero_lt_one⟩ =
      P.partialTranscript x true (0 + 1) le_rfl ⟨0, Nat.zero_lt_one⟩
    rw [P.partialTranscript_succ_self x false 0 le_rfl,
      P.partialTranscript_succ_self x true 0 le_rfl]
    simp [InteractiveProtocol.stepBit_eq, hspeak]

private lemma distError_unifBoolProd_eqFun_zero (P : InteractiveProtocol Bool Bool Bool 0) :
    distError unifBoolProd P (eqFun Bool) = 1 / 2 := by
  rw [distError_def, sum_bool_prod]
  simp only [zero_bit_protocol_const P, unifBoolProd_toReal, eqFun_apply]
  cases P.out Fin.elim0 <;> norm_num

private lemma half_le_distError_unifBoolProd_eqFun_one (P : InteractiveProtocol Bool Bool Bool 1) :
    1 / 2 ≤ distError unifBoolProd P (eqFun Bool) := by
  rw [distError_def, sum_bool_prod]
  simp only [unifBoolProd_toReal, eqFun_apply]
  rcases one_bit_protocol_const_row_or_col P with hrow | hcol
  · rw [← hrow false, ← hrow true]
    cases h0 : P.run false false <;> cases h1 : P.run true false <;>
      simp only [decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte] <;> norm_num
  · rw [← hcol false, ← hcol true]
    cases h0 : P.run false false <;> cases h1 : P.run false true <;>
      simp only [decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte] <;> norm_num

private def eqBoolTwoBitProtocol : InteractiveProtocol Bool Bool Bool 2 where
  aliceSpeaks t _ := decide (t.1 < 1)
  aliceBit _ x _ := x
  bobBit _ y _ := y
  out τ := decide (τ 0 = τ 1)

private lemma computes_eqBoolTwoBitProtocol : eqBoolTwoBitProtocol.Computes (eqFun Bool) := by
  intro x y
  rw [twoPhase_run 1 1 eqBoolTwoBitProtocol (fun x _ ↦ x) (fun y _ _ ↦ y)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
  simp [eqBoolTwoBitProtocol, eqFun_apply]

/-- Deterministic blackboard communication complexity of Boolean equality `eqFun Bool` is $2$. -/
theorem commComplexity_eqFun_bool : commComplexity (eqFun Bool) = 2 := by
  refine le_antisymm (commComplexity_le_of_computes computes_eqBoolTwoBitProtocol) ?_
  by_contra hlt
  have hle1 : commComplexity (eqFun Bool) ≤ 1 := by omega
  obtain ⟨P, hP⟩ := (commComplexity_le_iff (eqFun Bool) 1).mp hle1
  have herr0 : distError unifBoolProd P (eqFun Bool) = 0 :=
    distError_eq_zero_of_computes unifBoolProd hP
  have herr_ge := half_le_distError_unifBoolProd_eqFun_one P
  linarith

private def fstBoolOneBitProtocol : InteractiveProtocol Bool Bool Bool 1 where
  aliceSpeaks _ _ := true
  aliceBit _ x _ := x
  bobBit _ _ _ := false
  out τ := τ 0

private lemma computes_fstBoolOneBitProtocol :
    fstBoolOneBitProtocol.Computes (Prod.fst : Bool × Bool → Bool) := by
  intro x y
  rw [twoPhase_run 1 0 fstBoolOneBitProtocol (fun x _ ↦ x) (fun _ _ j ↦ Fin.elim0 j)
    (fun _ _ ↦ by simp [fstBoolOneBitProtocol])
    (fun _ _ _ _ ↦ rfl) (fun t ht _ _ ↦ by omega)]
  simp [fstBoolOneBitProtocol]

/-- Deterministic blackboard communication complexity of first projection on `Bool × Bool`
is $1$. -/
theorem commComplexity_fst_bool : commComplexity (Prod.fst : Bool × Bool → Bool) = 1 := by
  refine le_antisymm (commComplexity_le_of_computes computes_fstBoolOneBitProtocol) ?_
  by_contra hlt
  have hle0 : commComplexity (Prod.fst : Bool × Bool → Bool) ≤ 0 := by omega
  obtain ⟨P, hP⟩ := (commComplexity_le_iff (Prod.fst : Bool × Bool → Bool) 0).mp hle0
  have h0 := hP false false
  have h1 := hP true false
  have hsame : P.run false false = P.run true false := by
    rw [zero_bit_protocol_const P false false, zero_bit_protocol_const P true false]
  rw [h0, h1] at hsame
  exact Bool.noConfusion hsame

/-- Non-vacuity and sharpness witness on `Bool × Bool` under the uniform distribution $\mu$:
- for `eqFun Bool`, $CC(\mathsf{EQ}_{\mathrm{Bool}}) = 2$,
  $D^\mu_{1/2}(\mathsf{EQ}_{\mathrm{Bool}}) = 0$, and
  $D^\mu_{1/4}(\mathsf{EQ}_{\mathrm{Bool}}) = 2$;
- for `Prod.fst`, $CC(\pi_1) = 1$, $D^\mu_{1/2}(\pi_1) = 0$, and $D^\mu_{1/4}(\pi_1) = 1$. -/
theorem exists_distCommComplexity_witness :
    ∃ μ : PMF (Bool × Bool),
      commComplexity (eqFun Bool) = 2 ∧
      distCommComplexity μ (1 / 2) (eqFun Bool) = 0 ∧
      distCommComplexity μ (1 / 4) (eqFun Bool) = 2 ∧
      commComplexity (Prod.fst : Bool × Bool → Bool) = 1 ∧
      distCommComplexity μ (1 / 2) (Prod.fst : Bool × Bool → Bool) = 0 ∧
      distCommComplexity μ (1 / 4) (Prod.fst : Bool × Bool → Bool) = 1 := by
  refine ⟨unifBoolProd, commComplexity_eqFun_bool, ?_, ?_, commComplexity_fst_bool, ?_, ?_⟩
  · let P₀ : InteractiveProtocol Bool Bool Bool 0 :=
      ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ true⟩
    exact Nat.eq_zero_of_le_zero
      (distCommComplexity_le_of_distError_le (distError_unifBoolProd_eqFun_zero P₀).le)
  · refine le_antisymm ?_ ?_
    · exact (distCommComplexity_le_commComplexity unifBoolProd (by norm_num) (eqFun Bool)).trans
        commComplexity_eqFun_bool.le
    · by_contra hlt
      have hle1 : distCommComplexity unifBoolProd (1 / 4) (eqFun Bool) ≤ 1 := by omega
      obtain ⟨P, hP⟩ :=
        (distCommComplexity_le_iff unifBoolProd (1 / 4) (by norm_num) (eqFun Bool) 1).mp hle1
      have hge := half_le_distError_unifBoolProd_eqFun_one P
      linarith
  · let P₀ : InteractiveProtocol Bool Bool Bool 0 :=
      ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ true⟩
    have herr : distError unifBoolProd P₀ (Prod.fst : Bool × Bool → Bool) = 1 / 2 := by
      rw [distError_def, sum_bool_prod]
      have hrun : ∀ x y : Bool, P₀.run x y = true := fun _ _ ↦ rfl
      simp only [hrun, unifBoolProd_toReal]
      norm_num
    exact Nat.eq_zero_of_le_zero (distCommComplexity_le_of_distError_le herr.le)
  · refine le_antisymm ?_ ?_
    · exact (distCommComplexity_le_commComplexity unifBoolProd (by norm_num)
        (Prod.fst : Bool × Bool → Bool)).trans commComplexity_fst_bool.le
    · by_contra hlt
      have hle0 :
          distCommComplexity unifBoolProd (1 / 4) (Prod.fst : Bool × Bool → Bool) ≤ 0 := by
        omega
      obtain ⟨P, hP⟩ := (distCommComplexity_le_iff unifBoolProd (1 / 4) (by norm_num)
        (Prod.fst : Bool × Bool → Bool) 0).mp hle0
      have herr : distError unifBoolProd P (Prod.fst : Bool × Bool → Bool) = 1 / 2 := by
        rw [distError_def, sum_bool_prod]
        simp only [zero_bit_protocol_const P, unifBoolProd_toReal]
        cases P.out Fin.elim0 <;> norm_num
      linarith

private noncomputable def weightedBoolWeight (p : Bool × Bool) : ℝ≥0∞ :=
  match p with
  | (false, false) => 2⁻¹
  | (false, true) => 8⁻¹
  | (true, false) => 4⁻¹
  | (true, true) => 8⁻¹

private noncomputable def weightedBoolProd : PMF (Bool × Bool) :=
  PMF.ofFintype weightedBoolWeight (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, weightedBoolWeight]
    have h4 : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ = 4⁻¹ := by
      rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
        ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have h2 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc
      ((8 : ℝ≥0∞)⁻¹ + 4⁻¹) + (8⁻¹ + 2⁻¹) = (8⁻¹ + 8⁻¹) + 4⁻¹ + 2⁻¹ := by ac_rfl
      _ = 4⁻¹ + 4⁻¹ + 2⁻¹ := by rw [h4]
      _ = 2⁻¹ + 2⁻¹ := by rw [h2]
      _ = 1 := ENNReal.inv_two_add_inv_two)

private lemma weightedBoolProd_toReal :
    (weightedBoolProd (false, false)).toReal = 1 / 2 ∧
      (weightedBoolProd (false, true)).toReal = 1 / 8 ∧
      (weightedBoolProd (true, false)).toReal = 1 / 4 ∧
      (weightedBoolProd (true, true)).toReal = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp [weightedBoolProd, weightedBoolWeight]
      simp

/-- Three-level distributional complexity separation on `Bool × Bool` for `eqFun Bool`: under a
non-uniform distribution $\mu$, $D^\mu_{3/8}(\mathsf{EQ}_{\mathrm{Bool}}) = 0$,
$D^\mu_{1/4}(\mathsf{EQ}_{\mathrm{Bool}}) = 1$, and $D^\mu_0(\mathsf{EQ}_{\mathrm{Bool}}) = 2$. -/
theorem exists_distCommComplexity_eqFun_bool_three_values :
    ∃ μ : PMF (Bool × Bool),
      distCommComplexity μ (3 / 8) (eqFun Bool) = 0 ∧
      distCommComplexity μ (1 / 4) (eqFun Bool) = 1 ∧
      distCommComplexity μ 0 (eqFun Bool) = 2 := by
  obtain ⟨hw00, hw01, hw10, hw11⟩ := weightedBoolProd_toReal
  refine ⟨weightedBoolProd, ?_, ?_, ?_⟩
  · let P₀ : InteractiveProtocol Bool Bool Bool 0 :=
      ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ true⟩
    have herr : distError weightedBoolProd P₀ (eqFun Bool) = 3 / 8 := by
      rw [distError_def, sum_bool_prod]
      have hrun : ∀ x y : Bool, P₀.run x y = true := fun _ _ ↦ rfl
      simp only [hrun, hw00, hw01, hw10, hw11, eqFun_apply]
      norm_num
    exact Nat.eq_zero_of_le_zero (distCommComplexity_le_of_distError_le herr.le)
  · refine le_antisymm ?_ ?_
    · let P₁ : InteractiveProtocol Bool Bool Bool 1 :=
        ⟨fun _ _ ↦ true, fun _ x _ ↦ x, fun _ _ _ ↦ false, fun τ ↦ !(τ 0)⟩
      have herr : distError weightedBoolProd P₁ (eqFun Bool) = 1 / 4 := by
        rw [distError_def, sum_bool_prod]
        have hrun : ∀ x y : Bool, P₁.run x y = !x := fun x y ↦ by
          rw [twoPhase_run 1 0 P₁ (fun x _ ↦ x) (fun _ _ j ↦ Fin.elim0 j)
            (fun _ _ ↦ by simp [P₁])
            (fun _ _ _ _ ↦ rfl) (fun t ht _ _ ↦ by omega)]
          simp [P₁]
        simp only [hrun, hw00, hw01, hw10, hw11, eqFun_apply]
        norm_num
      exact distCommComplexity_le_of_distError_le herr.le
    · by_contra hlt
      have hle0 : distCommComplexity weightedBoolProd (1 / 4) (eqFun Bool) ≤ 0 := by omega
      obtain ⟨P, hP⟩ := (distCommComplexity_le_iff weightedBoolProd (1 / 4) (by norm_num)
        (eqFun Bool) 0).mp hle0
      have herr_ge : 3 / 8 ≤ distError weightedBoolProd P (eqFun Bool) := by
        rw [distError_def, sum_bool_prod]
        simp only [zero_bit_protocol_const P, hw00, hw01, hw10, hw11, eqFun_apply]
        cases P.out Fin.elim0 <;> norm_num
      linarith
  · refine le_antisymm ?_ ?_
    · exact (distCommComplexity_le_commComplexity weightedBoolProd le_rfl (eqFun Bool)).trans
        commComplexity_eqFun_bool.le
    · by_contra hlt
      have hle1 : distCommComplexity weightedBoolProd 0 (eqFun Bool) ≤ 1 := by omega
      obtain ⟨P, hP⟩ :=
        (distCommComplexity_le_iff weightedBoolProd 0 le_rfl (eqFun Bool) 1).mp hle1
      have herr_ge : 1 / 4 ≤ distError weightedBoolProd P (eqFun Bool) := by
        rw [distError_def, sum_bool_prod]
        simp only [hw00, hw01, hw10, hw11, eqFun_apply]
        rcases one_bit_protocol_const_row_or_col P with hrow | hcol
        · rw [← hrow false, ← hrow true]
          cases h0 : P.run false false <;> cases h1 : P.run true false <;>
            simp only [decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
              ↓reduceIte] <;> norm_num
        · rw [← hcol false, ← hcol true]
          cases h0 : P.run false false <;> cases h1 : P.run false true <;>
            simp only [decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
              ↓reduceIte] <;> norm_num
      linarith

end BoolWitnesses

end CommunicationComplexity
