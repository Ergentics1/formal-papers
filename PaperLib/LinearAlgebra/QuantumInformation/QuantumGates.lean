module

public import PaperLib.LinearAlgebra.QuantumInformation.CommutingTorsionUnitary
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Data.ZMod.Pow

/-!
# Multi-Qubit Controlled-X Gates, Qudit SUM/DFT Operators, and Ripple-Carry Adders

This module formalizes multi-qubit controlled-$X$ gates on `QubitSpace n`, qudit Hilbert spaces,
modular SUM gates, and the discrete Fourier transform (DFT) on `ZModQuditSpace d`, and a typed
quantum gate circuit representation with gate-counting and functional verification of an $n$-bit
quantum ripple-carry adder (`rcaCircuit`):
1. Multi-qubit positive/negative controlled-$X$ bitstring involutions (`ctrlCond`,
   `ctrlFlipEquiv`) and unitary operators (`multiControlledX`), with specializations `cnotOp`
   ($\mathrm{CX}$), `zeroCnotOp` ($0$-controlled $\mathrm{CX}$), `toffoliOp` ($\mathrm{CCX}$), and
   `ckxOp` ($\mathrm{C}^k X$).
2. Qudit Hilbert spaces `ZModQuditSpace d = EuclideanSpace ℂ (ZMod d)`, computational basis kets
   `zmodQuditKet`, modular addition gates `quditSumEquiv` and `quditSumOp`, and the discrete
   Fourier transform `quditDFTOp` with inner-product preservation and basis ket evaluation.
3. Concrete gate syntax `QuantumGateOp n`, unitary semantics `gateOpUnitary` and
   `circuitUnitary`, gate counters `countCX`, `countToffoli`, and `countMCX`, and the $3k$-qubit
   quantum ripple-carry adder `rcaCircuit k` with exact Toffoli, $\mathrm{CX}$, and decomposed
   $\mathrm{CX}$ counts ($3k - 2$, $2k - 1$, and $20k - 13$) and basis-state addition correctness.

## Main declarations

- `QuantumInformation.ctrlCond`, `QuantumInformation.ctrlFlipEquiv`,
  `QuantumInformation.multiControlledX`, `QuantumInformation.cnotOp`,
  `QuantumInformation.zeroCnotOp`, `QuantumInformation.toffoliOp`, `QuantumInformation.ckxOp`.
- `QuantumInformation.ZModQuditSpace`, `QuantumInformation.zmodQuditKet`,
  `QuantumInformation.quditSumEquiv`, `QuantumInformation.quditSumOp`,
  `QuantumInformation.quditDFTOp`, `QuantumInformation.quditDFTOp_quditKet`,
  `QuantumInformation.quditDFTOp_quditKet_zero`.
- `QuantumInformation.QuantumGateOp`, `QuantumInformation.gateOpUnitary`,
  `QuantumInformation.circuitUnitary`, `QuantumInformation.countCX`,
  `QuantumInformation.countToffoli`, `QuantumInformation.countMCX`.
- `QuantumInformation.rcaCircuit`, `QuantumInformation.rcaInitBits`,
  `QuantumInformation.rcaOutBits`, `QuantumInformation.rcaCircuit_countToffoli`,
  `QuantumInformation.rcaCircuit_countCX`, `QuantumInformation.rcaCircuit_decomposedCX`,
  `QuantumInformation.rcaCircuit_ket`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section MultiControlledX

/-- Control predicate on $n$-bit strings requiring every qubit in `pos` to be `true` and every
qubit in `neg` to be `false`. -/
def ctrlCond {n : ℕ} (pos neg : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide ((∀ c ∈ pos, x c = true) ∧ (∀ c ∈ neg, x c = false))

/-- Definitional expansion of `ctrlCond`. -/
lemma ctrlCond_def {n : ℕ} (pos neg : Finset (Fin n)) (x : Fin n → Bool) :
    ctrlCond pos neg x = decide ((∀ c ∈ pos, x c = true) ∧ (∀ c ∈ neg, x c = false)) := rfl

/-- Boolean truth characterization of `ctrlCond pos neg x`. -/
@[simp, grind =] lemma ctrlCond_eq_true {n : ℕ} (pos neg : Finset (Fin n)) (x : Fin n → Bool) :
    ctrlCond pos neg x = true ↔ (∀ c ∈ pos, x c = true) ∧ (∀ c ∈ neg, x c = false) := by
  simp [ctrlCond_def]

/-- Flipping a target qubit outside both `pos` and `neg` preserves `ctrlCond pos neg`. -/
lemma ctrlCond_bitFlip {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) (x : Fin n → Bool) :
    ctrlCond pos neg (bitFlip target x) = ctrlCond pos neg x := by
  rw [ctrlCond_def, ctrlCond_def]; congr 1; refine propext (and_congr ?_ ?_)
  · refine forall₂_congr fun c hc ↦ ?_; rw [bitFlip_ne x (fun hct ↦ hp (by subst hct; exact hc))]
  · refine forall₂_congr fun c hc ↦ ?_; rw [bitFlip_ne x (fun hct ↦ hn (by subst hct; exact hc))]

/-- Bitstring permutation flipping `target` whenever `ctrlCond pos neg x` holds, for
`target ∉ pos` and `target ∉ neg`. -/
def ctrlFlipEquiv {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := if ctrlCond pos neg x then bitFlip target x else x
  invFun x := if ctrlCond pos neg x then bitFlip target x else x
  left_inv x := by by_cases hc : ctrlCond pos neg x = true <;> simp [hc, ctrlCond_bitFlip hp hn x]
  right_inv x := by by_cases hc : ctrlCond pos neg x = true <;> simp [hc, ctrlCond_bitFlip hp hn x]

/-- Definitional expansion of `ctrlFlipEquiv`. -/
lemma ctrlFlipEquiv_def {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) :
    ctrlFlipEquiv hp hn =
      { toFun := fun x ↦ if ctrlCond pos neg x then bitFlip target x else x
        invFun := fun x ↦ if ctrlCond pos neg x then bitFlip target x else x
        left_inv := (ctrlFlipEquiv hp hn).left_inv
        right_inv := (ctrlFlipEquiv hp hn).right_inv } := rfl

/-- Pointwise evaluation of `ctrlFlipEquiv hp hn`. -/
@[simp, grind =] lemma ctrlFlipEquiv_apply {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) (x : Fin n → Bool) :
    ctrlFlipEquiv hp hn x = if ctrlCond pos neg x then bitFlip target x else x := rfl

/-- `ctrlFlipEquiv hp hn` is self-inverse. -/
@[simp, grind =] lemma ctrlFlipEquiv_symm {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) :
    (ctrlFlipEquiv hp hn).symm = ctrlFlipEquiv hp hn := rfl

/-- Multi-qubit controlled-$X$ unitary on `QubitSpace n` flipping `target` conditioned on all qubits
in `pos` being `true` and all qubits in `neg` being `false`. -/
noncomputable def multiControlledX {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlFlipEquiv hp hn).symm

/-- Definitional expansion of `multiControlledX`. -/
lemma multiControlledX_def {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) : multiControlledX hp hn =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlFlipEquiv hp hn).symm := rfl

/-- Coordinate evaluation of `multiControlledX hp hn`. -/
@[simp, grind =] lemma multiControlledX_apply {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) (ψ : QubitSpace n) (y : Fin n → Bool) :
    (multiControlledX hp hn ψ).ofLp y = ψ.ofLp (ctrlFlipEquiv hp hn y) := rfl

/-- `multiControlledX hp hn` is self-inverse as a linear isometry equivalence. -/
@[simp] lemma multiControlledX_symm {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) :
    (multiControlledX hp hn).symm = multiControlledX hp hn := by
  rw [multiControlledX_def, LinearIsometryEquiv.piLpCongrLeft_symm]; simp only [ctrlFlipEquiv_symm]

/-- Action of `multiControlledX hp hn` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma multiControlledX_ket {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) (x : Fin n → Bool) :
    multiControlledX hp hn (ket x) = ket (ctrlFlipEquiv hp hn x) := by
  rw [multiControlledX_def, ket_def, EuclideanSpace.piLpCongrLeft_single, ctrlFlipEquiv_symm]; rfl

/-- Applying `multiControlledX hp hn` twice to any state $\psi \in \mathrm{QubitSpace}(n)$
returns $\psi$. -/
@[simp] lemma multiControlledX_apply_self {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) (ψ : QubitSpace n) :
    multiControlledX hp hn (multiControlledX hp hn ψ) = ψ := by
  have h := (multiControlledX hp hn).apply_symm_apply ψ; rwa [multiControlledX_symm] at h

/-- `multiControlledX hp hn` is an involution under `LinearIsometryEquiv.trans`. -/
@[simp] lemma multiControlledX_comp_self {n : ℕ} {pos neg : Finset (Fin n)} {target : Fin n}
    (hp : target ∉ pos) (hn : target ∉ neg) : (multiControlledX hp hn).trans
      (multiControlledX hp hn) = LinearIsometryEquiv.refl ℂ (QubitSpace n) := by ext ψ; simp

/-- Two-qubit controlled-NOT ($\mathrm{CX}$) gate with positive control $c$ and target $t \ne c$. -/
noncomputable def cnotOp {n : ℕ} {c t : Fin n} (h : c ≠ t) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  multiControlledX (Finset.notMem_singleton.mpr h.symm) (Finset.notMem_empty t)

/-- Definitional expansion of `cnotOp`. -/
lemma cnotOp_def {n : ℕ} {c t : Fin n} (h : c ≠ t) : cnotOp h =
    multiControlledX (Finset.notMem_singleton.mpr h.symm) (Finset.notMem_empty t) := rfl

/-- Action of `cnotOp h` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma cnotOp_ket {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    cnotOp h (ket x) = ket (if x c then bitFlip t x else x) := by
  rw [cnotOp_def, multiControlledX_ket, ctrlFlipEquiv_apply]
  have hc : ctrlCond ({c} : Finset (Fin n)) ∅ x = x c := by
    cases hx : x c <;> simp [ctrlCond_def, hx]
  rw [hc]

/-- `cnotOp h` is self-inverse under `LinearIsometryEquiv.trans`. -/
@[simp] lemma cnotOp_comp_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (cnotOp h).trans (cnotOp h) = LinearIsometryEquiv.refl ℂ (QubitSpace n) :=
  multiControlledX_comp_self _ _

/-- Zero-controlled NOT gate flipping target $t$ when control $c \ne t$ is `false`. -/
noncomputable def zeroCnotOp {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  multiControlledX (Finset.notMem_empty t) (Finset.notMem_singleton.mpr h.symm)

/-- Definitional expansion of `zeroCnotOp`. -/
lemma zeroCnotOp_def {n : ℕ} {c t : Fin n} (h : c ≠ t) : zeroCnotOp h =
    multiControlledX (Finset.notMem_empty t) (Finset.notMem_singleton.mpr h.symm) := rfl

/-- Action of `zeroCnotOp h` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma zeroCnotOp_ket {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    zeroCnotOp h (ket x) = ket (if !x c then bitFlip t x else x) := by
  rw [zeroCnotOp_def, multiControlledX_ket, ctrlFlipEquiv_apply]
  have hc : ctrlCond (∅ : Finset (Fin n)) {c} x = !x c := by
    cases hx : x c <;> simp [ctrlCond_def, hx]
  rw [hc]

/-- `zeroCnotOp h` is self-inverse under `LinearIsometryEquiv.trans`. -/
@[simp] lemma zeroCnotOp_comp_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (zeroCnotOp h).trans (zeroCnotOp h) = LinearIsometryEquiv.refl ℂ (QubitSpace n) :=
  multiControlledX_comp_self _ _

private lemma notMem_pair_of_ne {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    t ∉ ({c₁, c₂} : Finset (Fin n)) := by
  simp [Finset.mem_insert, Finset.mem_singleton, h₁.symm, h₂.symm]

/-- Three-qubit Toffoli ($\mathrm{CCX}$) gate with positive controls $c_1, c_2$ and target
$t \notin \{c_1, c_2\}$. -/
noncomputable def toffoliOp {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  multiControlledX (pos := {c₁, c₂}) (neg := ∅)
    (by exact notMem_pair_of_ne h₁ h₂) (Finset.notMem_empty t)

/-- Definitional expansion of `toffoliOp`. -/
lemma toffoliOp_def {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    toffoliOp h₁ h₂ = multiControlledX (pos := {c₁, c₂}) (neg := ∅)
      (by exact notMem_pair_of_ne h₁ h₂) (Finset.notMem_empty t) := rfl

/-- Action of `toffoliOp h₁ h₂` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma toffoliOp_ket {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (x : Fin n → Bool) :
    toffoliOp h₁ h₂ (ket x) = ket (if x c₁ && x c₂ then bitFlip t x else x) := by
  rw [toffoliOp_def, multiControlledX_ket, ctrlFlipEquiv_apply]
  have hc : ctrlCond ({c₁, c₂} : Finset (Fin n)) ∅ x = (x c₁ && x c₂) := by
    cases hx₁ : x c₁ <;> cases hx₂ : x c₂ <;> simp [ctrlCond_def, hx₁, hx₂]
  rw [hc]

/-- `toffoliOp h₁ h₂` is self-inverse under `LinearIsometryEquiv.trans`. -/
@[simp] lemma toffoliOp_comp_self {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (toffoliOp h₁ h₂).trans (toffoliOp h₁ h₂) = LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  rw [toffoliOp_def, multiControlledX_comp_self]

private lemma last_notMem_image_castSucc (k : ℕ) :
    Fin.last k ∉ (Finset.univ.image Fin.castSucc : Finset (Fin (k + 1))) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i hi; have hval := congrArg Fin.val hi
  rw [Fin.val_castSucc, Fin.val_last] at hval; exact Nat.ne_of_lt i.isLt hval

/-- $(k + 1)$-qubit controlled-$X$ gate $\mathrm{C}^k X$ flipping the last qubit `Fin.last k` when
all $k$ prefix qubits `Fin.castSucc i` are `true`. -/
noncomputable def ckxOp (k : ℕ) : QubitSpace (k + 1) ≃ₗᵢ[ℂ] QubitSpace (k + 1) :=
  multiControlledX (pos := Finset.univ.image Fin.castSucc) (neg := ∅)
    (by exact last_notMem_image_castSucc k) (Finset.notMem_empty (Fin.last k))

/-- Definitional expansion of `ckxOp`. -/
lemma ckxOp_def (k : ℕ) : ckxOp k = multiControlledX (pos := Finset.univ.image Fin.castSucc)
    (neg := ∅) (by exact last_notMem_image_castSucc k) (Finset.notMem_empty (Fin.last k)) := rfl

/-- Action of `ckxOp k` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma ckxOp_ket (k : ℕ) (x : Fin (k + 1) → Bool) :
    ckxOp k (ket x) =
      ket (if decide (∀ i : Fin k, x i.castSucc = true) then bitFlip (Fin.last k) x else x) := by
  rw [ckxOp_def, multiControlledX_ket, ctrlFlipEquiv_apply]
  have hc : ctrlCond (Finset.univ.image Fin.castSucc) ∅ x =
      decide (∀ i : Fin k, x i.castSucc = true) := by
    simp only [ctrlCond_def, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  rw [hc]

/-- `ckxOp k` is self-inverse under `LinearIsometryEquiv.trans`. -/
@[simp] lemma ckxOp_comp_self (k : ℕ) :
    (ckxOp k).trans (ckxOp k) = LinearIsometryEquiv.refl ℂ (QubitSpace (k + 1)) := by
  rw [ckxOp_def, multiControlledX_comp_self]

end MultiControlledX

section QuditSpaceAndDFT

/-- The $d$-dimensional qudit Hilbert space $\ell^2(\mathrm{ZMod}\,d, \mathbb{C})$. -/
abbrev ZModQuditSpace (d : ℕ) : Type := EuclideanSpace ℂ (ZMod d)

/-- Computational basis ket $|x\rangle \in \mathrm{ZModQuditSpace}(d)$ for
$x \in \mathrm{ZMod}\,d$. -/
noncomputable def zmodQuditKet {d : ℕ} (x : ZMod d) : ZModQuditSpace d :=
  EuclideanSpace.single x 1

/-- Definitional expansion of `zmodQuditKet`. -/
lemma zmodQuditKet_def {d : ℕ} (x : ZMod d) : zmodQuditKet x = EuclideanSpace.single x 1 := rfl

/-- Coordinate evaluation of `zmodQuditKet x`. -/
@[simp, grind =] lemma zmodQuditKet_apply {d : ℕ} (x y : ZMod d) :
    (zmodQuditKet x).ofLp y = if y = x then 1 else 0 := by simp [zmodQuditKet_def]

/-- Norm of a computational basis ket `zmodQuditKet x`. -/
@[simp] lemma norm_quditKet {d : ℕ} [NeZero d] (x : ZMod d) : ‖zmodQuditKet x‖ = 1 := by
  simp [zmodQuditKet_def]

/-- Every computational basis ket `zmodQuditKet x` is a normalized state. -/
lemma isNormalizedState_quditKet {d : ℕ} [NeZero d] (x : ZMod d) :
    IsNormalizedState (zmodQuditKet x) := by rw [isNormalizedState_iff, norm_quditKet]

/-- Modular addition bijection $(a, b) \mapsto (a, a + b)$ on
$\mathrm{ZMod}\,d \times \mathrm{ZMod}\,d$ with inverse $(a, b) \mapsto (a, b - a)$. -/
def quditSumEquiv (d : ℕ) : (ZMod d × ZMod d) ≃ (ZMod d × ZMod d) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Definitional expansion of `quditSumEquiv`. -/
lemma quditSumEquiv_def (d : ℕ) :
    quditSumEquiv d =
      { toFun := fun p ↦ (p.1, p.1 + p.2)
        invFun := fun p ↦ (p.1, p.2 - p.1)
        left_inv := (quditSumEquiv d).left_inv
        right_inv := (quditSumEquiv d).right_inv } := rfl

/-- Pointwise evaluation of `quditSumEquiv d`. -/
@[simp, grind =] lemma quditSumEquiv_apply (d : ℕ) (p : ZMod d × ZMod d) :
    quditSumEquiv d p = (p.1, p.1 + p.2) := rfl

/-- Pointwise evaluation of `(quditSumEquiv d).symm`. -/
@[simp, grind =] lemma quditSumEquiv_symm_apply (d : ℕ) (p : ZMod d × ZMod d) :
    (quditSumEquiv d).symm p = (p.1, p.2 - p.1) := rfl

/-- Two-qudit $\mathrm{SUM}$ unitary gate $|a, b\rangle \mapsto |a, a + b\rangle$ on
`EuclideanSpace ℂ (ZMod d × ZMod d)` ($d \ne 0$). -/
noncomputable def quditSumOp (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d × ZMod d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod d × ZMod d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (quditSumEquiv d)

/-- Definitional expansion of `quditSumOp`. -/
lemma quditSumOp_def (d : ℕ) [NeZero d] :
    quditSumOp d = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (quditSumEquiv d) := rfl

/-- Action of `quditSumOp d` on a two-qudit computational basis vector $|a, b\rangle$. -/
@[simp, grind =] lemma quditSumOp_ket (d : ℕ) [NeZero d] (a b : ZMod d) :
    quditSumOp d (EuclideanSpace.single (a, b) (1 : ℂ)) =
      EuclideanSpace.single (a, a + b) (1 : ℂ) := by
  rw [quditSumOp_def, EuclideanSpace.piLpCongrLeft_single, quditSumEquiv_apply]

/-- Action of `(quditSumOp d).symm` on a two-qudit computational basis vector $|a, b\rangle$. -/
@[simp, grind =] lemma quditSumOp_symm_ket (d : ℕ) [NeZero d] (a b : ZMod d) :
    (quditSumOp d).symm (EuclideanSpace.single (a, b) (1 : ℂ)) =
      EuclideanSpace.single (a, b - a) (1 : ℂ) := by
  rw [quditSumOp_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    EuclideanSpace.piLpCongrLeft_single, quditSumEquiv_symm_apply]

private lemma inv_sqrt_mul_inv_sqrt (d : ℕ) :
    ((1 : ℂ) / (√(d : ℝ) : ℂ)) * ((1 : ℂ) / (√(d : ℝ) : ℂ)) = (1 : ℂ) / (d : ℂ) := by
  rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_natCast]

private lemma sum_stdPrimitiveRoot_mul_star (d : ℕ) [NeZero d] (a b : ZMod d) :
    ∑ k : ZMod d, stdPrimitiveRoot d ^ (a.val * k.val) *
      star (stdPrimitiveRoot d ^ (b.val * k.val)) = if a = b then (d : ℂ) else 0 := by
  classical
  have hω : IsPrimitiveRoot (stdPrimitiveRoot d) d := isPrimitiveRoot_stdPrimitiveRoot d
  have hstar : star (stdPrimitiveRoot d) = (stdPrimitiveRoot d)⁻¹ :=
    (Complex.inv_eq_conj (norm_stdPrimitiveRoot d)).symm
  have hterm (k : ZMod d) :
      stdPrimitiveRoot d ^ (a.val * k.val) * star (stdPrimitiveRoot d ^ (b.val * k.val)) =
        stdPrimitiveRoot d ^ (k * (a - b)).val := by
    rw [star_pow, hstar, inv_pow]
    have ha : stdPrimitiveRoot d ^ (a.val * k.val) = stdPrimitiveRoot d ^ (k * a).val := by
      rw [mul_comm a.val k.val, pow_mul, ← TauCeti.pow_val_mul hω.pow_eq_one k a]
    have hb : (stdPrimitiveRoot d ^ (b.val * k.val))⁻¹ = stdPrimitiveRoot d ^ (-(k * b)).val := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [mul_comm b.val k.val, pow_mul, ← TauCeti.pow_val_mul hω.pow_eq_one k b,
        ← TauCeti.pow_val_add hω.pow_eq_one, neg_add_cancel, ZMod.val_zero, pow_zero]
    rw [ha, hb, ← TauCeti.pow_val_add hω.pow_eq_one]; congr 2; ring
  simp_rw [hterm]
  have hsum : ∑ k : ZMod d, stdPrimitiveRoot d ^ (k * (a - b)).val =
      if a - b = 0 then (d : ℂ) else 0 := by
    simpa [AddChar.zmodChar_apply, ZMod.card] using
      AddChar.sum_mulShift (a - b) (AddChar.zmodChar_primitive_of_primitive_root d hω)
  simp only [sub_eq_zero] at hsum; exact hsum

private lemma sum_dft_orthog (d : ℕ) [NeZero d] (f g : ZMod d → ℂ) :
    ∑ y : ZMod d,
      (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y.val)) * f x) *
      (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x' : ZMod d, stdPrimitiveRoot d ^ (x'.val * y.val) * g x') =
    ∑ x : ZMod d, f x * g x := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm (y : ZMod d) :
      (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y.val)) * f x) *
      (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x' : ZMod d, stdPrimitiveRoot d ^ (x'.val * y.val) * g x') =
      ((1 : ℂ) / (d : ℂ)) * ∑ x : ZMod d, ∑ x' : ZMod d, f x * g x' *
        (stdPrimitiveRoot d ^ (x'.val * y.val) * star (stdPrimitiveRoot d ^ (x.val * y.val))) := by
    rw [mul_mul_mul_comm, inv_sqrt_mul_inv_sqrt d, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner (x : ZMod d) :
      (∑ y : ZMod d, ∑ x' : ZMod d, f x * g x' *
        (stdPrimitiveRoot d ^ (x'.val * y.val) * star (stdPrimitiveRoot d ^ (x.val * y.val)))) =
      f x * g x * (d : ℂ) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_stdPrimitiveRoot_mul_star d]; simp
  simp_rw [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_comm (f x * g x) (d : ℂ), ← mul_assoc, one_div_mul_cancel hd_ne, one_mul]

private lemma dft_left_inv (d : ℕ) [NeZero d] (ψ : ZModQuditSpace d) :
    (WithLp.toLp 2 fun x : ZMod d ↦ ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ y : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y.val)) *
        (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
          ∑ x' : ZMod d, stdPrimitiveRoot d ^ (x'.val * y.val) * ψ.ofLp x')) = ψ := by
  ext x₀; have h := sum_dft_orthog d (fun x ↦ if x = x₀ then 1 else 0) ψ.ofLp
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  change ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ y : ZMod d, star (stdPrimitiveRoot d ^ (x₀.val * y.val)) *
        (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
          ∑ x' : ZMod d, stdPrimitiveRoot d ^ (x'.val * y.val) * ψ.ofLp x') = ψ.ofLp x₀
  rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm

private lemma dft_right_inv (d : ℕ) [NeZero d] (ψ : ZModQuditSpace d) :
    (WithLp.toLp 2 fun y : ZMod d ↦ ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) *
        (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
          ∑ y' : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y'.val)) * ψ.ofLp y')) = ψ := by
  ext y₀; have h := sum_dft_orthog d ψ.ofLp (fun y' ↦ if y' = y₀ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  change ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y₀.val) *
        (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
          ∑ y' : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y'.val)) * ψ.ofLp y') = ψ.ofLp y₀
  rw [← h, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm x.val y₀.val]; simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma dft_inner_eq (d : ℕ) [NeZero d] (φ ψ : ZModQuditSpace d) :
    ⟪WithLp.toLp 2 fun y : ZMod d ↦ ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * φ.ofLp x,
      WithLp.toLp 2 fun y : ZMod d ↦ ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * ψ.ofLp x⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change ∑ y : ZMod d, (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * ψ.ofLp x) *
      star (((1 : ℂ) / (√(d : ℝ) : ℂ)) *
        ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * φ.ofLp x) =
    ∑ x : ZMod d, ψ.ofLp x * star (φ.ofLp x)
  simp_rw [mul_comm (ψ.ofLp _) (star (φ.ofLp _))]
  rw [← sum_dft_orthog d (fun x ↦ star (φ.ofLp x)) ψ.ofLp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [mul_comm]; congr 1; simp

/-- The discrete Fourier transform ($\mathrm{DFT}_d$) on `ZModQuditSpace d` ($d \ne 0$), mapping
$\psi \mapsto \frac{1}{\sqrt{d}} \sum_{x \in \mathrm{ZMod}\,d} \omega_d^{x y} \psi(x)$ as a
$\mathbb{C}$-linear isometric equivalence. -/
noncomputable def quditDFTOp (d : ℕ) [NeZero d] :
    ZModQuditSpace d ≃ₗᵢ[ℂ] ZModQuditSpace d where
  toFun ψ := WithLp.toLp 2 fun y : ZMod d ↦
    ((1 : ℂ) / (√(d : ℝ) : ℂ)) * ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * ψ.ofLp x
  invFun ψ := WithLp.toLp 2 fun x : ZMod d ↦
    ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ y : ZMod d, star (stdPrimitiveRoot d ^ (x.val * y.val)) * ψ.ofLp y
  map_add' ψ φ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  left_inv := by exact dft_left_inv d
  right_inv := by exact dft_right_inv d
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun y : ZMod d ↦ ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * ψ.ofLp x‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), dft_inner_eq d ψ ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Coordinate evaluation of `quditDFTOp d`. -/
@[simp, grind =] lemma quditDFTOp_apply (d : ℕ) [NeZero d] (ψ : ZModQuditSpace d) (y : ZMod d) :
    (quditDFTOp d ψ).ofLp y = ((1 : ℂ) / (√(d : ℝ) : ℂ)) *
      ∑ x : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) * ψ.ofLp x := rfl

/-- `quditDFTOp d` preserves complex inner products. -/
lemma inner_quditDFTOp (d : ℕ) [NeZero d] (φ ψ : ZModQuditSpace d) :
    ⟪quditDFTOp d φ, quditDFTOp d ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := (quditDFTOp d).inner_map_map φ ψ

/-- `quditDFTOp d` preserves the $\ell^2$ norm. -/
lemma norm_quditDFTOp (d : ℕ) [NeZero d] (ψ : ZModQuditSpace d) :
    ‖quditDFTOp d ψ‖ = ‖ψ‖ := (quditDFTOp d).norm_map ψ

/-- `quditDFTOp d` preserves and reflects normalized states. -/
lemma isNormalizedState_quditDFTOp_iff (d : ℕ) [NeZero d] (ψ : ZModQuditSpace d) :
    IsNormalizedState (quditDFTOp d ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_quditDFTOp]

/-- Action of `quditDFTOp d` on a computational basis ket $|x\rangle$:
$\mathrm{DFT}_d |x\rangle = \frac{1}{\sqrt{d}} \sum_{y \in \mathrm{ZMod}\,d}
\omega_d^{x y} |y\rangle$. -/
@[simp, grind =] lemma quditDFTOp_quditKet (d : ℕ) [NeZero d] (x : ZMod d) :
    quditDFTOp d (zmodQuditKet x) = ((1 : ℂ) / (√(d : ℝ) : ℂ)) •
      ∑ y : ZMod d, stdPrimitiveRoot d ^ (x.val * y.val) • zmodQuditKet y := by
  ext z; simp [quditDFTOp_apply, zmodQuditKet_apply]

/-- Action of `quditDFTOp d` on the zero ket $|0\rangle$:
$\mathrm{DFT}_d |0\rangle = \frac{1}{\sqrt{d}} \sum_{y \in \mathrm{ZMod}\,d} |y\rangle$. -/
theorem quditDFTOp_quditKet_zero (d : ℕ) [NeZero d] :
    quditDFTOp d (zmodQuditKet 0) =
      ((1 : ℂ) / (√(d : ℝ) : ℂ)) • ∑ y : ZMod d, zmodQuditKet y := by
  simp [quditDFTOp_quditKet]

end QuditSpaceAndDFT

section QuantumCircuits

/-- Elementary multi-qubit controlled-$X$ gate operations on $n$ qubits. -/
inductive QuantumGateOp (n : ℕ) : Type
  /-- Two-qubit controlled-NOT gate ($\mathrm{CX}$) with positive control $c$ and
  target $t \ne c$. -/
  | cx (c t : Fin n) (h : c ≠ t) : QuantumGateOp n
  /-- Zero-controlled NOT gate flipping target $t$ when control $c \ne t$ is `false`. -/
  | zeroCx (c t : Fin n) (h : c ≠ t) : QuantumGateOp n
  /-- Three-qubit Toffoli ($\mathrm{CCX}$) gate with controls $c_1, c_2$ and target
  $t \notin \{c_1, c_2\}$. -/
  | toffoli (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) : QuantumGateOp n
  /-- General multi-controlled-$X$ gate flipping target $t$ conditioned on `pos` and `neg`. -/
  | mcx (pos neg : Finset (Fin n)) (t : Fin n) (hp : t ∉ pos) (hn : t ∉ neg) :
      QuantumGateOp n

/-- Unitary operator on `QubitSpace n` associated with a single `QuantumGateOp n`. -/
noncomputable def gateOpUnitary {n : ℕ} : QuantumGateOp n → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | .cx _ _ h => cnotOp h
  | .zeroCx _ _ h => zeroCnotOp h
  | .toffoli _ _ _ h₁ h₂ => toffoliOp h₁ h₂
  | .mcx _ _ _ hp hn => multiControlledX hp hn

/-- Classical bitstring permutation on `Fin n → Bool` induced by a `QuantumGateOp n`. -/
def gateOpEquiv {n : ℕ} : QuantumGateOp n → Equiv.Perm (Fin n → Bool)
  | .cx c t h => ctrlFlipEquiv (Finset.notMem_singleton.mpr h.symm) (Finset.notMem_empty t)
  | .zeroCx c t h => ctrlFlipEquiv (Finset.notMem_empty t) (Finset.notMem_singleton.mpr h.symm)
  | .toffoli c₁ c₂ t h₁ h₂ =>
    ctrlFlipEquiv (pos := {c₁, c₂}) (neg := ∅)
      (by exact notMem_pair_of_ne h₁ h₂) (Finset.notMem_empty t)
  | .mcx pos neg t hp hn => ctrlFlipEquiv hp hn

/-- Evaluation of `gateOpUnitary` on `QuantumGateOp.cx`. -/
@[simp, grind =] lemma gateOpUnitary_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    gateOpUnitary (QuantumGateOp.cx c t h) = cnotOp h := rfl

/-- Evaluation of `gateOpUnitary` on `QuantumGateOp.zeroCx`. -/
@[simp, grind =] lemma gateOpUnitary_zeroCx {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    gateOpUnitary (QuantumGateOp.zeroCx c t h) = zeroCnotOp h := rfl

/-- Evaluation of `gateOpUnitary` on `QuantumGateOp.toffoli`. -/
@[simp, grind =] lemma gateOpUnitary_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    gateOpUnitary (QuantumGateOp.toffoli c₁ c₂ t h₁ h₂) = toffoliOp h₁ h₂ := rfl

/-- Evaluation of `gateOpUnitary` on `QuantumGateOp.mcx`. -/
@[simp, grind =] lemma gateOpUnitary_mcx {n : ℕ} (pos neg : Finset (Fin n)) (t : Fin n)
    (hp : t ∉ pos) (hn : t ∉ neg) :
    gateOpUnitary (QuantumGateOp.mcx pos neg t hp hn) = multiControlledX hp hn := rfl

/-- Action of `gateOpUnitary g` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma gateOpUnitary_ket {n : ℕ} (g : QuantumGateOp n) (x : Fin n → Bool) :
    gateOpUnitary g (ket x) = ket (gateOpEquiv g x) := by cases g <;> simp [gateOpEquiv]

/-- Left-to-right unitary composition of a gate list `List (QuantumGateOp n)` on `QubitSpace n`. -/
noncomputable def circuitUnitary {n : ℕ} :
    List (QuantumGateOp n) → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | [] => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | g :: gs => (gateOpUnitary g).trans (circuitUnitary gs)

/-- Classical bitstring permutation on `Fin n → Bool` induced by left-to-right execution of
`List (QuantumGateOp n)`. -/
def circuitEquiv {n : ℕ} : List (QuantumGateOp n) → Equiv.Perm (Fin n → Bool)
  | [] => Equiv.refl (Fin n → Bool)
  | g :: gs => (gateOpEquiv g).trans (circuitEquiv gs)

/-- `circuitUnitary` on the empty gate list is the identity isometry. -/
@[simp] lemma circuitUnitary_nil (n : ℕ) :
    circuitUnitary ([] : List (QuantumGateOp n)) = LinearIsometryEquiv.refl ℂ (QubitSpace n) := rfl

/-- `circuitUnitary` on `g :: gs` applies `gateOpUnitary g` followed by `circuitUnitary gs`. -/
@[simp] lemma circuitUnitary_cons {n : ℕ} (g : QuantumGateOp n) (gs : List (QuantumGateOp n)) :
    circuitUnitary (g :: gs) = (gateOpUnitary g).trans (circuitUnitary gs) := rfl

/-- `circuitUnitary` distributes over list concatenation via `LinearIsometryEquiv.trans`. -/
@[simp] lemma circuitUnitary_append {n : ℕ} (gs₁ gs₂ : List (QuantumGateOp n)) :
    circuitUnitary (gs₁ ++ gs₂) = (circuitUnitary gs₁).trans (circuitUnitary gs₂) := by
  induction gs₁ with | nil => ext ψ; simp | cons g gs₁ ih => simp [ih]; rfl

/-- `circuitEquiv` on the empty gate list is the identity permutation. -/
@[simp] lemma circuitEquiv_nil (n : ℕ) :
    circuitEquiv ([] : List (QuantumGateOp n)) = Equiv.refl (Fin n → Bool) := rfl

/-- `circuitEquiv` on `g :: gs` composes `gateOpEquiv g` followed by `circuitEquiv gs`. -/
@[simp] lemma circuitEquiv_cons {n : ℕ} (g : QuantumGateOp n) (gs : List (QuantumGateOp n)) :
    circuitEquiv (g :: gs) = (gateOpEquiv g).trans (circuitEquiv gs) := rfl

/-- `circuitEquiv` distributes over list concatenation via `Equiv.trans`. -/
@[simp] lemma circuitEquiv_append {n : ℕ} (gs₁ gs₂ : List (QuantumGateOp n)) :
    circuitEquiv (gs₁ ++ gs₂) = (circuitEquiv gs₁).trans (circuitEquiv gs₂) := by
  induction gs₁ with | nil => ext x; simp | cons g gs₁ ih => simp [ih]; rfl

/-- Action of `circuitUnitary gs` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] lemma circuitUnitary_ket {n : ℕ} (gs : List (QuantumGateOp n)) (x : Fin n → Bool) :
    circuitUnitary gs (ket x) = ket (circuitEquiv gs x) := by
  induction gs generalizing x with | nil => simp | cons g gs ih => simp [ih]

/-- Number of positive `QuantumGateOp.cx` gates in a circuit. -/
def countCX {n : ℕ} : List (QuantumGateOp n) → ℕ
  | [] => 0
  | .cx _ _ _ :: gs => countCX gs + 1
  | _ :: gs => countCX gs

/-- `countCX` on the empty list is $0$. -/
@[simp] lemma countCX_nil (n : ℕ) : countCX ([] : List (QuantumGateOp n)) = 0 := rfl

/-- `countCX` increments on `QuantumGateOp.cx`. -/
@[simp] lemma countCX_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (gs : List (QuantumGateOp n)) :
    countCX (.cx c t h :: gs) = countCX gs + 1 := rfl

/-- `countCX` ignores `QuantumGateOp.zeroCx`. -/
@[simp] lemma countCX_cons_zeroCx {n : ℕ} (c t : Fin n) (h : c ≠ t) (gs : List (QuantumGateOp n)) :
    countCX (.zeroCx c t h :: gs) = countCX gs := rfl

/-- `countCX` ignores `QuantumGateOp.toffoli`. -/
@[simp] lemma countCX_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (QuantumGateOp n)) : countCX (.toffoli c₁ c₂ t h₁ h₂ :: gs) = countCX gs := rfl

/-- `countCX` ignores `QuantumGateOp.mcx`. -/
@[simp] lemma countCX_cons_mcx {n : ℕ} (pos neg : Finset (Fin n)) (t : Fin n)
    (hp : t ∉ pos) (hn : t ∉ neg) (gs : List (QuantumGateOp n)) :
    countCX (.mcx pos neg t hp hn :: gs) = countCX gs := rfl

/-- `countCX` is additive under list concatenation. -/
@[simp] lemma countCX_append {n : ℕ} (gs₁ gs₂ : List (QuantumGateOp n)) :
    countCX (gs₁ ++ gs₂) = countCX gs₁ + countCX gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

/-- Number of `QuantumGateOp.toffoli` gates in a circuit. -/
def countToffoli {n : ℕ} : List (QuantumGateOp n) → ℕ
  | [] => 0
  | .toffoli _ _ _ _ _ :: gs => countToffoli gs + 1
  | _ :: gs => countToffoli gs

/-- `countToffoli` on the empty list is $0$. -/
@[simp] lemma countToffoli_nil (n : ℕ) : countToffoli ([] : List (QuantumGateOp n)) = 0 := rfl

/-- `countToffoli` ignores `QuantumGateOp.cx`. -/
@[simp] lemma countToffoli_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (gs : List (QuantumGateOp n)) :
    countToffoli (.cx c t h :: gs) = countToffoli gs := rfl

/-- `countToffoli` ignores `QuantumGateOp.zeroCx`. -/
@[simp] lemma countToffoli_cons_zeroCx {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (gs : List (QuantumGateOp n)) : countToffoli (.zeroCx c t h :: gs) = countToffoli gs := rfl

/-- `countToffoli` increments on `QuantumGateOp.toffoli`. -/
@[simp] lemma countToffoli_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (QuantumGateOp n)) :
    countToffoli (.toffoli c₁ c₂ t h₁ h₂ :: gs) = countToffoli gs + 1 := rfl

/-- `countToffoli` ignores `QuantumGateOp.mcx`. -/
@[simp] lemma countToffoli_cons_mcx {n : ℕ} (pos neg : Finset (Fin n)) (t : Fin n)
    (hp : t ∉ pos) (hn : t ∉ neg) (gs : List (QuantumGateOp n)) :
    countToffoli (.mcx pos neg t hp hn :: gs) = countToffoli gs := rfl

/-- `countToffoli` is additive under list concatenation. -/
@[simp] lemma countToffoli_append {n : ℕ} (gs₁ gs₂ : List (QuantumGateOp n)) :
    countToffoli (gs₁ ++ gs₂) = countToffoli gs₁ + countToffoli gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

/-- Number of general `QuantumGateOp.mcx` gates in a circuit. -/
def countMCX {n : ℕ} : List (QuantumGateOp n) → ℕ
  | [] => 0
  | .mcx _ _ _ _ _ :: gs => countMCX gs + 1
  | _ :: gs => countMCX gs

/-- `countMCX` on the empty list is $0$. -/
@[simp] lemma countMCX_nil (n : ℕ) : countMCX ([] : List (QuantumGateOp n)) = 0 := rfl

/-- `countMCX` ignores `QuantumGateOp.cx`. -/
@[simp] lemma countMCX_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (gs : List (QuantumGateOp n)) :
    countMCX (.cx c t h :: gs) = countMCX gs := rfl

/-- `countMCX` ignores `QuantumGateOp.zeroCx`. -/
@[simp] lemma countMCX_cons_zeroCx {n : ℕ} (c t : Fin n) (h : c ≠ t) (gs : List (QuantumGateOp n)) :
    countMCX (.zeroCx c t h :: gs) = countMCX gs := rfl

/-- `countMCX` ignores `QuantumGateOp.toffoli`. -/
@[simp] lemma countMCX_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (QuantumGateOp n)) : countMCX (.toffoli c₁ c₂ t h₁ h₂ :: gs) = countMCX gs := rfl

/-- `countMCX` increments on `QuantumGateOp.mcx`. -/
@[simp] lemma countMCX_cons_mcx {n : ℕ} (pos neg : Finset (Fin n)) (t : Fin n)
    (hp : t ∉ pos) (hn : t ∉ neg) (gs : List (QuantumGateOp n)) :
    countMCX (.mcx pos neg t hp hn :: gs) = countMCX gs + 1 := rfl

/-- `countMCX` is additive under list concatenation. -/
@[simp] lemma countMCX_append {n : ℕ} (gs₁ gs₂ : List (QuantumGateOp n)) :
    countMCX (gs₁ ++ gs₂) = countMCX gs₁ + countMCX gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

end QuantumCircuits

section RippleCarryAdder

/-- Qubit index $A_j = j$ in the $3k$-qubit ripple-carry adder register ($j < k$). -/
def rcaA (k j : ℕ) (hj : j < k) : Fin (3 * k) := ⟨j, by omega⟩

/-- Definitional expansion of `rcaA`. -/
lemma rcaA_def (k j : ℕ) (hj : j < k) : rcaA k j hj = ⟨j, by omega⟩ := rfl

/-- Qubit index $B_j = k + j$ in the $3k$-qubit ripple-carry adder register ($j < k$). -/
def rcaB (k j : ℕ) (hj : j < k) : Fin (3 * k) := ⟨k + j, by omega⟩

/-- Definitional expansion of `rcaB`. -/
lemma rcaB_def (k j : ℕ) (hj : j < k) : rcaB k j hj = ⟨k + j, by omega⟩ := rfl

/-- Qubit index $\mathrm{Carry}_{j+1} = 2k + j$ in the $3k$-qubit ripple-carry adder register
($j < k$). -/
def rcaCarry (k j : ℕ) (hj : j < k) : Fin (3 * k) := ⟨2 * k + j, by omega⟩

/-- Definitional expansion of `rcaCarry`. -/
lemma rcaCarry_def (k j : ℕ) (hj : j < k) : rcaCarry k j hj = ⟨2 * k + j, by omega⟩ := rfl

/-- Initial $3k$-qubit computational basis bitstring for adding $a$ and $b$: sets $A_j = a_j$,
$B_j = b_j$, and $\mathrm{Carry}_{j+1} = \mathrm{false}$. -/
def rcaInitBits (k a b : ℕ) (q : Fin (3 * k)) : Bool :=
  if q.val < k then a.testBit q.val else if q.val < 2 * k then b.testBit (q.val - k) else false

/-- Definitional expansion of `rcaInitBits`. -/
lemma rcaInitBits_def (k a b : ℕ) (q : Fin (3 * k)) :
    rcaInitBits k a b q = if q.val < k then a.testBit q.val
      else if q.val < 2 * k then b.testBit (q.val - k) else false := rfl

/-- Evaluation of `rcaInitBits` on $A_j$. -/
@[simp] lemma rcaInitBits_rcaA (k a b j : ℕ) (hj : j < k) :
    rcaInitBits k a b (rcaA k j hj) = a.testBit j := by simp [rcaInitBits_def, rcaA, hj]

/-- Evaluation of `rcaInitBits` on $B_j$. -/
@[simp] lemma rcaInitBits_rcaB (k a b j : ℕ) (hj : j < k) :
    rcaInitBits k a b (rcaB k j hj) = b.testBit j := by
  obtain ⟨h1, h2⟩ : ¬ (k + j < k) ∧ k + j < 2 * k := by omega
  simp [rcaInitBits_def, rcaB, h1, h2]

/-- Evaluation of `rcaInitBits` on $\mathrm{Carry}_{j+1}$. -/
@[simp] lemma rcaInitBits_rcaCarry (k a b j : ℕ) (hj : j < k) :
    rcaInitBits k a b (rcaCarry k j hj) = false := by
  obtain ⟨h1, h2⟩ : ¬ (2 * k + j < k) ∧ ¬ (2 * k + j < 2 * k) := by omega
  simp [rcaInitBits_def, rcaCarry, h1, h2]

/-- Output $3k$-qubit computational basis bitstring for adding $a$ and $b$: sets $A_j = a_j$,
$B_j = (a + b)_j$, and $\mathrm{Carry}_{j+1} = \mathrm{decide}(2^{j+1} \le a \bmod 2^{j+1} +
b \bmod 2^{j+1})$. -/
def rcaOutBits (k a b : ℕ) (q : Fin (3 * k)) : Bool :=
  if q.val < k then a.testBit q.val
  else if q.val < 2 * k then (a + b).testBit (q.val - k)
  else let j := q.val - 2 * k; decide (2 ^ (j + 1) ≤ a % 2 ^ (j + 1) + b % 2 ^ (j + 1))

/-- Definitional expansion of `rcaOutBits`. -/
lemma rcaOutBits_def (k a b : ℕ) (q : Fin (3 * k)) :
    rcaOutBits k a b q = if q.val < k then a.testBit q.val
      else if q.val < 2 * k then (a + b).testBit (q.val - k)
      else let j := q.val - 2 * k; decide (2 ^ (j + 1) ≤ a % 2 ^ (j + 1) + b % 2 ^ (j + 1)) := rfl

/-- Evaluation of `rcaOutBits` on $A_j$. -/
@[simp] lemma rcaOutBits_rcaA (k a b j : ℕ) (hj : j < k) :
    rcaOutBits k a b (rcaA k j hj) = a.testBit j := by simp [rcaOutBits_def, rcaA, hj]

/-- Evaluation of `rcaOutBits` on $B_j$. -/
@[simp] lemma rcaOutBits_rcaB (k a b j : ℕ) (hj : j < k) :
    rcaOutBits k a b (rcaB k j hj) = (a + b).testBit j := by
  obtain ⟨h1, h2⟩ : ¬ (k + j < k) ∧ k + j < 2 * k := by omega
  simp [rcaOutBits_def, rcaB, h1, h2]

/-- Evaluation of `rcaOutBits` on $\mathrm{Carry}_{j+1}$. -/
@[simp] lemma rcaOutBits_rcaCarry (k a b j : ℕ) (hj : j < k) :
    rcaOutBits k a b (rcaCarry k j hj) =
      decide (2 ^ (j + 1) ≤ a % 2 ^ (j + 1) + b % 2 ^ (j + 1)) := by
  obtain ⟨h1, h2⟩ : ¬ (2 * k + j < k) ∧ ¬ (2 * k + j < 2 * k) := by omega
  simp [rcaOutBits_def, rcaCarry, h1, h2]

/-- Highest carry qubit evaluation for `rcaOutBits`: $\mathrm{Carry}_k =
\mathrm{decide}(2^k \le a \bmod 2^k + b \bmod 2^k)$ for $k \ge 1$. -/
lemma rcaOutBits_highestCarry (k a b : ℕ) (hk : 1 ≤ k) :
    rcaOutBits k a b (rcaCarry k (k - 1) (by omega)) =
      decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k) := by
  have hk1 : k - 1 + 1 = k := by omega
  simp only [rcaOutBits_rcaCarry, hk1]

/-- Bit-$0$ half-adder gate block on $3k$ qubits ($k \ge 1$). -/
def rcaHalfAdder (k : ℕ) (hk : 1 ≤ k) : List (QuantumGateOp (3 * k)) :=
  [ .toffoli (rcaA k 0 hk) (rcaB k 0 hk) (rcaCarry k 0 hk)
      (by simp [rcaA, rcaCarry, Fin.ext_iff]; omega)
      (by simp [rcaB, rcaCarry, Fin.ext_iff]; omega),
    .cx (rcaA k 0 hk) (rcaB k 0 hk) (by simp [rcaA, rcaB, Fin.ext_iff]; omega) ]

/-- Full-adder gate block at bit position $j$ ($1 \le j < k$) on $3k$ qubits. -/
def rcaFullAdder (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k) : List (QuantumGateOp (3 * k)) :=
  [ .toffoli (rcaB k j hjk) (rcaCarry k (j - 1) (by omega)) (rcaCarry k j hjk)
      (by simp [rcaB, rcaCarry, Fin.ext_iff]; omega) (by simp [rcaCarry, Fin.ext_iff]; omega),
    .toffoli (rcaA k j hjk) (rcaB k j hjk) (rcaCarry k j hjk)
      (by simp [rcaA, rcaCarry, Fin.ext_iff]; omega) (by simp [rcaB, rcaCarry, Fin.ext_iff]; omega),
    .toffoli (rcaA k j hjk) (rcaCarry k (j - 1) (by omega)) (rcaCarry k j hjk)
      (by simp [rcaA, rcaCarry, Fin.ext_iff]; omega) (by simp [rcaCarry, Fin.ext_iff]; omega),
    .cx (rcaA k j hjk) (rcaB k j hjk) (by simp [rcaA, rcaB, Fin.ext_iff]; omega),
    .cx (rcaCarry k (j - 1) (by omega)) (rcaB k j hjk)
      (by simp [rcaCarry, rcaB, Fin.ext_iff]; omega) ]

/-- $3k$-qubit quantum ripple-carry adder circuit: empty for $k = 0$, and for $k \ge 1$ consisting
of the bit-$0$ half-adder followed by full-adder blocks for bits $j \in \{1, \dots, k - 1\}$. -/
def rcaCircuit : (k : ℕ) → List (QuantumGateOp (3 * k))
  | 0 => []
  | k + 1 =>
    rcaHalfAdder (k + 1) (Nat.succ_pos k) ++
      (List.finRange k).flatMap fun i : Fin k ↦
        rcaFullAdder (k + 1) (i.val + 1) (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)

private def rcaStepPrefix (k m : ℕ) : List (QuantumGateOp (3 * (k + 1))) :=
  rcaHalfAdder (k + 1) (Nat.succ_pos k) ++
    ((List.finRange k).take m).flatMap fun i : Fin k ↦
      rcaFullAdder (k + 1) (i.val + 1) (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)

private lemma rcaStepPrefix_zero (k : ℕ) :
    rcaStepPrefix k 0 = rcaHalfAdder (k + 1) (Nat.succ_pos k) := by simp [rcaStepPrefix]

private lemma rcaStepPrefix_succ (k m : ℕ) (hm : m < k) :
    rcaStepPrefix k (m + 1) = rcaStepPrefix k m ++
      rcaFullAdder (k + 1) (m + 1) (Nat.succ_pos m) (Nat.succ_lt_succ hm) := by
  have hlen : m < (List.finRange k).length := by simp [hm]
  rw [rcaStepPrefix, List.take_succ_eq_append_getElem hlen]
  simp [rcaStepPrefix, List.flatMap_append, List.append_assoc]

private lemma rcaStepPrefix_self (k : ℕ) : rcaStepPrefix k k = rcaCircuit (k + 1) := by
  rw [rcaStepPrefix, List.take_of_length_le (by simp), rcaCircuit]

private lemma countToffoli_rcaStepPrefix (k m : ℕ) (hm : m ≤ k) :
    countToffoli (rcaStepPrefix k m) = 3 * m + 1 := by
  induction m with
  | zero => rw [rcaStepPrefix_zero]; simp [rcaHalfAdder]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    rw [rcaStepPrefix_succ k m hm_lt, countToffoli_append, ih (Nat.le_of_lt hm_lt)]
    have hfull : countToffoli
        (rcaFullAdder (k + 1) (m + 1) (Nat.succ_pos m) (Nat.succ_lt_succ hm_lt)) = 3 := by
      simp [rcaFullAdder]
    omega

private lemma countCX_rcaStepPrefix (k m : ℕ) (hm : m ≤ k) :
    countCX (rcaStepPrefix k m) = 2 * m + 1 := by
  induction m with
  | zero => rw [rcaStepPrefix_zero]; simp [rcaHalfAdder]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    rw [rcaStepPrefix_succ k m hm_lt, countCX_append, ih (Nat.le_of_lt hm_lt)]
    have hfull : countCX
        (rcaFullAdder (k + 1) (m + 1) (Nat.succ_pos m) (Nat.succ_lt_succ hm_lt)) = 2 := by
      simp [rcaFullAdder]
    omega

/-- Exact Toffoli gate count of the $k$-bit ripple-carry adder for $k \ge 1$: $3k - 2$. -/
theorem rcaCircuit_countToffoli (k : ℕ) (hk : 1 ≤ k) :
    countToffoli (rcaCircuit k) = 3 * k - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [← rcaStepPrefix_self m, countToffoli_rcaStepPrefix m m le_rfl]
  simp only [Nat.succ_eq_add_one]; omega

/-- Exact $\mathrm{CX}$ gate count of the $k$-bit ripple-carry adder for $k \ge 1$: $2k - 1$. -/
theorem rcaCircuit_countCX (k : ℕ) (hk : 1 ≤ k) :
    countCX (rcaCircuit k) = 2 * k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [← rcaStepPrefix_self m, countCX_rcaStepPrefix m m le_rfl]
  simp only [Nat.succ_eq_add_one]; omega

/-- Total decomposed $\mathrm{CX}$ gate count $6 \cdot \#\mathrm{CCX} + \#\mathrm{CX} = 20k - 13$
for the $k$-bit ripple-carry adder ($k \ge 1$). -/
theorem rcaCircuit_decomposedCX (k : ℕ) (hk : 1 ≤ k) :
    6 * countToffoli (rcaCircuit k) + countCX (rcaCircuit k) = 20 * k - 13 := by
  rw [rcaCircuit_countToffoli k hk, rcaCircuit_countCX k hk]; omega

private lemma nat_mod_two_pow_succ (n m : ℕ) :
    n % 2 ^ (m + 1) = 2 ^ m * ((n / 2 ^ m) % 2) + n % 2 ^ m := by
  have hdiv : n / 2 ^ m = 2 * (n / 2 ^ (m + 1)) + (n / 2 ^ m) % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod (n / 2 ^ m) 2).symm
  have hn : n = 2 ^ (m + 1) * (n / 2 ^ (m + 1)) + (2 ^ m * ((n / 2 ^ m) % 2) + n % 2 ^ m) := by
    calc n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := (Nat.div_add_mod n (2 ^ m)).symm
      _ = 2 ^ m * (2 * (n / 2 ^ (m + 1)) + (n / 2 ^ m) % 2) + n % 2 ^ m := by
        conv_lhs => rw [hdiv]
      _ = 2 ^ (m + 1) * (n / 2 ^ (m + 1)) + (2 ^ m * ((n / 2 ^ m) % 2) + n % 2 ^ m) := by
        rw [pow_succ]; ring
  have hlt : 2 ^ m * ((n / 2 ^ m) % 2) + n % 2 ^ m < 2 ^ (m + 1) := by
    have h1 : (n / 2 ^ m) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have h2 : n % 2 ^ m < 2 ^ m := Nat.mod_lt n (by positivity)
    have h3 : 2 ^ m * ((n / 2 ^ m) % 2) ≤ 2 ^ m := by simpa using Nat.mul_le_mul_left (2 ^ m) h1
    rw [pow_succ]; omega
  conv_lhs => rw [hn]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma testBit_eq_decide_div_mod (n m : ℕ) :
    n.testBit m = decide ((n / 2 ^ m) % 2 = 1) := by
  induction m generalizing n with
  | zero => simp only [pow_zero, Nat.div_one, Nat.testBit_zero]
  | succ m ih => rw [Nat.testBit_succ, ih (n / 2), Nat.div_div_eq_div_mul, pow_succ']

private lemma carry_bit_eq (a b m : ℕ) :
    ((b.testBit m && decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m)) ^^
      (a.testBit m && b.testBit m) ^^
      (a.testBit m && decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m))) =
    decide (2 ^ (m + 1) ≤ a % 2 ^ (m + 1) + b % 2 ^ (m + 1)) := by
  rw [nat_mod_two_pow_succ a m, nat_mod_two_pow_succ b m,
    testBit_eq_decide_div_mod a m, testBit_eq_decide_div_mod b m]
  have ha_lt : a % 2 ^ m < 2 ^ m := Nat.mod_lt a (by positivity)
  have hb_lt : b % 2 ^ m < 2 ^ m := Nat.mod_lt b (by positivity)
  have ha_mod : (a / 2 ^ m) % 2 = 0 ∨ (a / 2 ^ m) % 2 = 1 := by omega
  have hb_mod : (b / 2 ^ m) % 2 = 0 ∨ (b / 2 ^ m) % 2 = 1 := by omega
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  rcases ha_mod with ha | ha <;> rcases hb_mod with hb | hb <;>
    by_cases hc : 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m <;> simp [ha, hb, hc, hpow] <;> omega

private lemma sum_bit_eq (a b m : ℕ) :
    xor (xor (b.testBit m) (a.testBit m)) (decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m)) =
      (a + b).testBit m := by
  rw [testBit_eq_decide_div_mod a m, testBit_eq_decide_div_mod b m,
    testBit_eq_decide_div_mod (a + b) m]
  have hp_pos : 0 < 2 ^ m := by positivity
  have ha_lt : a % 2 ^ m < 2 ^ m := Nat.mod_lt a hp_pos
  have hb_lt : b % 2 ^ m < 2 ^ m := Nat.mod_lt b hp_pos
  have hdiv : (a + b) / 2 ^ m =
      a / 2 ^ m + b / 2 ^ m + (if 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m then 1 else 0) := by
    have ha := (Nat.div_add_mod a (2 ^ m)).symm; have hb := (Nat.div_add_mod b (2 ^ m)).symm
    split_ifs with hc
    · have hab : a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m + 1) +
          (a % 2 ^ m + b % 2 ^ m - 2 ^ m) := by rw [Nat.mul_add, Nat.mul_add, mul_one]; omega
      have hrem : a % 2 ^ m + b % 2 ^ m - 2 ^ m < 2 ^ m := by omega
      rw [hab, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrem, add_zero]
    · have hab : a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m) + (a % 2 ^ m + b % 2 ^ m) := by
        rw [Nat.mul_add]; omega
      have hrem : a % 2 ^ m + b % 2 ^ m < 2 ^ m := by omega
      rw [hab, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrem, add_zero]
  rw [hdiv, Nat.add_mod, Nat.add_mod (a / 2 ^ m)]
  have ha_mod : (a / 2 ^ m) % 2 = 0 ∨ (a / 2 ^ m) % 2 = 1 := by omega
  have hb_mod : (b / 2 ^ m) % 2 = 0 ∨ (b / 2 ^ m) % 2 = 1 := by omega
  rcases ha_mod with ha | ha <;> rcases hb_mod with hb | hb <;>
    by_cases hc : 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m <;> simp [ha, hb, hc]

private lemma gateOpEquiv_cx_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    gateOpEquiv (QuantumGateOp.cx c t h) x = Function.update x t (xor (x t) (x c)) := by
  ext q; by_cases hqt : q = t
  · subst hqt; cases hc : x c <;> cases ht : x q <;> simp [gateOpEquiv, hc, ht]
  · cases hc : x c <;> simp [gateOpEquiv, hc, hqt, bitFlip_ne x hqt]

private lemma gateOpEquiv_toffoli_apply {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (x : Fin n → Bool) :
    gateOpEquiv (QuantumGateOp.toffoli c₁ c₂ t h₁ h₂) x =
      Function.update x t (xor (x t) (x c₁ && x c₂)) := by
  ext q; by_cases hqt : q = t
  · subst hqt; cases hc₁ : x c₁ <;> cases hc₂ : x c₂ <;> cases ht : x q <;>
      simp [gateOpEquiv, hc₁, hc₂, ht]
  · cases hc₁ : x c₁ <;> cases hc₂ : x c₂ <;> simp [gateOpEquiv, hc₁, hc₂, hqt, bitFlip_ne x hqt]

private def halfAdderBitStep {α : Type*} [DecidableEq α] (a b c : α) (x : α → Bool) : α → Bool :=
  let x₁ := Function.update x c (xor (x c) (x a && x b))
  Function.update x₁ b (xor (x₁ b) (x₁ a))

private lemma halfAdderBitStep_apply {α : Type*} [DecidableEq α]
    (a b c : α) (hac : a ≠ c) (hbc : b ≠ c) (x : α → Bool) (hc : x c = false) :
    halfAdderBitStep a b c x =
      Function.update (Function.update x c (x a && x b)) b (xor (x b) (x a)) := by
  ext q; simp only [halfAdderBitStep, Function.update_apply, hc, Bool.false_xor]
  by_cases hqb : q = b <;> by_cases hqc : q = c <;> simp [hqb, hqc, hac, hbc, hbc.symm]

private def fullAdderBitStep {α : Type*} [DecidableEq α]
    (a b c cp : α) (x : α → Bool) : α → Bool :=
  let x₁ := Function.update x cp (xor (x cp) (x b && x c))
  let x₂ := Function.update x₁ cp (xor (x₁ cp) (x₁ a && x₁ b))
  let x₃ := Function.update x₂ cp (xor (x₂ cp) (x₂ a && x₂ c))
  let x₄ := Function.update x₃ b (xor (x₃ b) (x₃ a))
  Function.update x₄ b (xor (x₄ b) (x₄ c))

private lemma fullAdderBitStep_apply {α : Type*} [DecidableEq α]
    (a b c cp : α) (hac : a ≠ cp) (hbc : b ≠ cp) (hcc : c ≠ cp) (hcb : c ≠ b)
    (x : α → Bool) (hcp : x cp = false) :
    fullAdderBitStep a b c cp x =
      Function.update
        (Function.update x cp (((x b && x c) ^^ (x a && x b)) ^^ (x a && x c)))
        b (xor (xor (x b) (x a)) (x c)) := by
  ext q; simp only [fullAdderBitStep, Function.update_apply, hcp, Bool.false_xor]
  by_cases hqb : q = b <;> by_cases hqcp : q = cp <;>
    simp [hqb, hqcp, hac, hbc, hcc, hcb, hbc.symm]

private def rcaMidBits (k m a b : ℕ) (q : Fin (3 * k)) : Bool :=
  if q.val < k then a.testBit q.val
  else if q.val < 2 * k then
    let j := q.val - k; if j < m then (a + b).testBit j else b.testBit j
  else
    let j := q.val - 2 * k
    if j < m then decide (2 ^ (j + 1) ≤ a % 2 ^ (j + 1) + b % 2 ^ (j + 1)) else false

private lemma rcaMidBits_self (k a b : ℕ) : rcaMidBits k k a b = rcaOutBits k a b := by
  ext q; by_cases h1 : q.val < k
  · simp [rcaMidBits, rcaOutBits, h1]
  · by_cases h2 : q.val < 2 * k
    · have hj : q.val - k < k := by omega
      simp [rcaMidBits, rcaOutBits, h1, h2, hj]
    · have hj : q.val - 2 * k < k := by omega
      simp [rcaMidBits, rcaOutBits, h1, h2, hj]

private lemma rcaMidBits_rcaA (k m a b j : ℕ) (hj : j < k) :
    rcaMidBits k m a b (rcaA k j hj) = a.testBit j := by simp [rcaMidBits, rcaA, hj]

private lemma rcaMidBits_rcaB_lt (k m a b j : ℕ) (hj : j < k) (hjm : j < m) :
    rcaMidBits k m a b (rcaB k j hj) = (a + b).testBit j := by
  obtain ⟨h1, h2⟩ : ¬ (k + j < k) ∧ k + j < 2 * k := by omega
  simp [rcaMidBits, rcaB, h1, h2, hjm]

private lemma rcaMidBits_rcaB_ge (k m a b j : ℕ) (hj : j < k) (hjm : ¬ j < m) :
    rcaMidBits k m a b (rcaB k j hj) = b.testBit j := by
  obtain ⟨h1, h2⟩ : ¬ (k + j < k) ∧ k + j < 2 * k := by omega
  simp [rcaMidBits, rcaB, h1, h2, hjm]

private lemma rcaMidBits_rcaCarry_lt (k m a b j : ℕ) (hj : j < k) (hjm : j < m) :
    rcaMidBits k m a b (rcaCarry k j hj) =
      decide (2 ^ (j + 1) ≤ a % 2 ^ (j + 1) + b % 2 ^ (j + 1)) := by
  obtain ⟨h1, h2⟩ : ¬ (2 * k + j < k) ∧ ¬ (2 * k + j < 2 * k) := by omega
  simp [rcaMidBits, rcaCarry, h1, h2, hjm]

private lemma rcaMidBits_rcaCarry_ge (k m a b j : ℕ) (hj : j < k) (hjm : ¬ j < m) :
    rcaMidBits k m a b (rcaCarry k j hj) = false := by
  obtain ⟨h1, h2⟩ : ¬ (2 * k + j < k) ∧ ¬ (2 * k + j < 2 * k) := by omega
  simp [rcaMidBits, rcaCarry, h1, h2, hjm]

private lemma rcaMidBits_one_eq_rcaInitBits_of_ne (k a b : ℕ) (hk : 1 ≤ k) (q : Fin (3 * k))
    (hqB : q ≠ rcaB k 0 hk) (hqC : q ≠ rcaCarry k 0 hk) :
    rcaMidBits k 1 a b q = rcaInitBits k a b q := by
  by_cases h1 : q.val < k
  · simp [rcaMidBits, rcaInitBits, h1]
  · by_cases h2 : q.val < 2 * k
    · have hnot : ¬ (q.val - k < 1) := by intro h; apply hqB; ext; simp [rcaB]; omega
      simp [rcaMidBits, rcaInitBits, h1, h2, hnot]
    · have hnot : ¬ (q.val - 2 * k < 1) := by intro h; apply hqC; ext; simp [rcaCarry]; omega
      simp [rcaMidBits, rcaInitBits, h1, h2, hnot]

private lemma rcaMidBits_succ_eq_of_ne (k m a b : ℕ) (hm : m < k) (q : Fin (3 * k))
    (hqB : q ≠ rcaB k m hm) (hqC : q ≠ rcaCarry k m hm) :
    rcaMidBits k (m + 1) a b q = rcaMidBits k m a b q := by
  by_cases h1 : q.val < k
  · simp [rcaMidBits, h1]
  · by_cases h2 : q.val < 2 * k
    · have hne : q.val - k ≠ m := fun h ↦ hqB (Fin.ext (by simp [rcaB]; omega))
      have hiff : (q.val - k < m + 1) ↔ (q.val - k < m) := by omega
      simp [rcaMidBits, h1, h2, hiff]
    · have hne : q.val - 2 * k ≠ m := fun h ↦ hqC (Fin.ext (by simp [rcaCarry]; omega))
      have hiff : (q.val - 2 * k < m + 1) ↔ (q.val - 2 * k < m) := by omega
      simp [rcaMidBits, h1, h2, hiff]

private lemma circuitEquiv_rcaHalfAdder (k a b : ℕ) (hk : 1 ≤ k) :
    circuitEquiv (rcaHalfAdder k hk) (rcaInitBits k a b) = rcaMidBits k 1 a b := by
  have hstep : circuitEquiv (rcaHalfAdder k hk) (rcaInitBits k a b) =
      halfAdderBitStep (rcaA k 0 hk) (rcaB k 0 hk) (rcaCarry k 0 hk) (rcaInitBits k a b) := by
    simp [rcaHalfAdder, gateOpEquiv_toffoli_apply, gateOpEquiv_cx_apply, halfAdderBitStep]
  have hAC : rcaA k 0 hk ≠ rcaCarry k 0 hk := by simp [rcaA, rcaCarry, Fin.ext_iff]; omega
  have hBC : rcaB k 0 hk ≠ rcaCarry k 0 hk := by simp [rcaB, rcaCarry, Fin.ext_iff]; omega
  rw [hstep, halfAdderBitStep_apply _ _ _ hAC hBC _ (rcaInitBits_rcaCarry k a b 0 hk)]
  ext q; by_cases hqB : q = rcaB k 0 hk
  · subst hqB; simp only [Function.update_self, rcaInitBits_rcaB, rcaInitBits_rcaA,
      rcaMidBits_rcaB_lt k 1 a b 0 hk (by omega)]
    simpa [Nat.mod_one] using sum_bit_eq a b 0
  · by_cases hqC : q = rcaCarry k 0 hk
    · subst hqC; simp only [Function.update_of_ne hBC.symm, Function.update_self, rcaInitBits_rcaA,
        rcaInitBits_rcaB, rcaMidBits_rcaCarry_lt k 1 a b 0 hk (by omega)]
      simpa [Nat.mod_one] using carry_bit_eq a b 0
    · rw [Function.update_of_ne hqB, Function.update_of_ne hqC]
      exact (rcaMidBits_one_eq_rcaInitBits_of_ne k a b hk q hqB hqC).symm

private lemma circuitEquiv_rcaFullAdder (k m a b : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) :
    circuitEquiv (rcaFullAdder k m hm1 hmk) (rcaMidBits k m a b) =
      rcaMidBits k (m + 1) a b := by
  have hm1_lt : m - 1 < k := by omega
  have hstep : circuitEquiv (rcaFullAdder k m hm1 hmk) (rcaMidBits k m a b) =
      fullAdderBitStep (rcaA k m hmk) (rcaB k m hmk) (rcaCarry k (m - 1) hm1_lt)
        (rcaCarry k m hmk) (rcaMidBits k m a b) := by
    simp [rcaFullAdder, gateOpEquiv_toffoli_apply, gateOpEquiv_cx_apply, fullAdderBitStep]
  have hAC : rcaA k m hmk ≠ rcaCarry k m hmk := by simp [rcaA, rcaCarry, Fin.ext_iff]; omega
  have hBC : rcaB k m hmk ≠ rcaCarry k m hmk := by simp [rcaB, rcaCarry, Fin.ext_iff]; omega
  have hCCp : rcaCarry k (m - 1) hm1_lt ≠ rcaCarry k m hmk := by simp [rcaCarry, Fin.ext_iff]; omega
  have hCB : rcaCarry k (m - 1) hm1_lt ≠ rcaB k m hmk := by
    simp [rcaCarry, rcaB, Fin.ext_iff]; omega
  have hcp : rcaMidBits k m a b (rcaCarry k m hmk) = false :=
    rcaMidBits_rcaCarry_ge k m a b m hmk (by omega)
  have hcin : rcaMidBits k m a b (rcaCarry k (m - 1) hm1_lt) =
      decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m) := by
    have h := rcaMidBits_rcaCarry_lt k m a b (m - 1) hm1_lt (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rwa [hm_eq] at h
  rw [hstep, fullAdderBitStep_apply _ _ _ _ hAC hBC hCCp hCB _ hcp]
  ext q; by_cases hqB : q = rcaB k m hmk
  · subst hqB; simp only [Function.update_self, rcaMidBits_rcaB_ge k m a b m hmk (by omega),
      rcaMidBits_rcaA, hcin, rcaMidBits_rcaB_lt k (m + 1) a b m hmk (by omega)]
    exact sum_bit_eq a b m
  · by_cases hqCp : q = rcaCarry k m hmk
    · subst hqCp; simp only [Function.update_of_ne hBC.symm, Function.update_self, rcaMidBits_rcaA,
        rcaMidBits_rcaB_ge k m a b m hmk (by omega), hcin,
        rcaMidBits_rcaCarry_lt k (m + 1) a b m hmk (by omega)]
      exact carry_bit_eq a b m
    · rw [Function.update_of_ne hqB, Function.update_of_ne hqCp]
      exact (rcaMidBits_succ_eq_of_ne k m a b hmk q hqB hqCp).symm

private lemma circuitEquiv_rcaStepPrefix (k m a b : ℕ) (hm : m ≤ k) :
    circuitEquiv (rcaStepPrefix k m) (rcaInitBits (k + 1) a b) =
      rcaMidBits (k + 1) (m + 1) a b := by
  induction m with
  | zero => rw [rcaStepPrefix_zero]; exact circuitEquiv_rcaHalfAdder (k + 1) a b (Nat.succ_pos k)
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    rw [rcaStepPrefix_succ k m hm_lt, circuitEquiv_append, Equiv.coe_trans,
      Function.comp_apply, ih (Nat.le_of_lt hm_lt)]
    exact circuitEquiv_rcaFullAdder (k + 1) (m + 1) a b (Nat.succ_pos m) (Nat.succ_lt_succ hm_lt)

/-- **Computational-Basis Correctness of the Quantum Ripple-Carry Adder**: for every $k \ge 1$ and
$a, b \in \mathbb{N}$, executing `rcaCircuit k` on $| \mathrm{rcaInitBits}(k, a, b) \rangle$
produces $| \mathrm{rcaOutBits}(k, a, b) \rangle$, storing $a$ in register $A$, $(a + b) \bmod 2^k$
in register $B$, and all prefix carry-out bits $\mathrm{decide}(2^{j+1} \le a \bmod 2^{j+1} +
b \bmod 2^{j+1})$ in register $\mathrm{Carry}$. -/
theorem rcaCircuit_ket (k : ℕ) (hk : 1 ≤ k) (a b : ℕ) :
    circuitUnitary (rcaCircuit k) (ket (rcaInitBits k a b)) = ket (rcaOutBits k a b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [circuitUnitary_ket, ← rcaStepPrefix_self m,
    circuitEquiv_rcaStepPrefix m m a b le_rfl, rcaMidBits_self]

/-- Concrete $2$-qubit $\mathrm{CX}$ gate witness: flipping target $1$ conditioned on control $0$
maps $|10\rangle \mapsto |11\rangle$ while fixing $|00\rangle$. -/
theorem cnotOp_ket_witness :
    cnotOp (by decide : (0 : Fin 2) ≠ 1) (ket ![true, false]) = ket ![true, true] ∧
      cnotOp (by decide : (0 : Fin 2) ≠ 1) (ket ![false, false]) = ket ![false, false] := by
  constructor
  · rw [cnotOp_ket]; congr 1; decide
  · rw [cnotOp_ket]; congr 1

/-- Concrete $2$-bit ripple-carry adder witness ($k = 2, a = 3, b = 2$, $3 + 2 = 5 = 1 + 2^2$):
output register $B$ encodes $1 = (3 + 2) \bmod 4$ and the highest carry qubit $\mathrm{Carry}_2$
is `true` ($2^2 \le 3 + 2$). -/
theorem rcaCircuit_witness_two_bit :
    rcaOutBits 2 3 2 (rcaB 2 0 (by decide)) = true ∧
      rcaOutBits 2 3 2 (rcaB 2 1 (by decide)) = false ∧
      rcaOutBits 2 3 2 (rcaCarry 2 1 (by decide)) = true := by
  simp only [rcaOutBits_rcaB, rcaOutBits_rcaCarry]; decide

end RippleCarryAdder

end QuantumInformation
