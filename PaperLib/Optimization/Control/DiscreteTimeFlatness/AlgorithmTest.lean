module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Basic
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Distributions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

import PaperLib.Optimization.Control.DiscreteTimeFlatness.Decomposition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Geometric Forward-Flatness Criterion and State-Only Flat Outputs

Formalization of the peer-reviewed published geometric test for forward-flatness of smooth
nonlinear discrete-time control systems `x^+ = f(x, u)` and the existence of state-only
forward-flat outputs under constant-rank regularity of Algorithm 1, together with unconditional
(standard-Lean-axioms) verification on canonical delay systems and hypothesis-sharpness
counterexamples.

## Main results

- `Dynamics.DiscreteTime.dimE_eq_of_isForwardFlatAt`: necessity of `dim(E_{kbar - 1}) = n + m`
  for forward-flatness around an equilibrium (`Kolar, Diwold, and Schöberl 2023`, Theorem 1),
  proved under standard Lean axioms.
- `Dynamics.DiscreteTime.exists_state_forwardFlatRepresentation_of_algorithmSequence`: sufficiency
  of `dim(E_{kbar - 1}) = n + m` together with constant-rank regularity of `ker(df) ⊓ E_k` for
  `k < kbar` and existence of a state-only forward-flat output `y = \varphi(x)`
  (`Kolar, Schöberl, and Diwold 2021`, Theorem 12; `Kolar, Diwold, and Schöberl 2023`, Theorem 1),
  proved under standard Lean axioms.
- `Dynamics.DiscreteTime.isForwardFlatAt_iff_dimE_eq`: equivalence
  `IsForwardFlatAt E x₀ u₀ ↔ seq.dimE (kbar - 1) = n + m` under constant-rank regularity of
  `ker(df) ⊓ E_k`, proved under standard Lean axioms.

## Standard-Lean-axioms base cases and sharpness counterexamples

- `Dynamics.DiscreteTime.delayExtendedPlant`, `Dynamics.DiscreteTime.delaySeq`,
  `Dynamics.DiscreteTime.delaySeq_valid`, `Dynamics.DiscreteTime.delayForwardFlatRep`,
  `Dynamics.DiscreteTime.delayExtendedPlant_base_case`: unconditional verification of both the
  Algorithm 1 criterion and state-only forward-flatness on the pure 1-step delay plant `x^+ = u`.
- `Dynamics.DiscreteTime.not_isForwardFlatAt_of_not_isEquilibrium`,
  `Dynamics.DiscreteTime.delayExtendedPlant_nonEq_not_isForwardFlatAt`: sharpness when the
  equilibrium hypothesis is dropped.
- `Dynamics.DiscreteTime.decoupledExtendedPlant`, `Dynamics.DiscreteTime.decoupledSeq`,
  `Dynamics.DiscreteTime.decoupledSeq_valid`,
  `Dynamics.DiscreteTime.decoupledExtendedPlant_not_isFlatAt`: sharpness when `dimE = n + m`
  fails (`x¹^+ = x¹, x²^+ = u` has `dimE = 2 < 3` and is not flat at `(0, 0)`).
-/

public section

namespace Dynamics.DiscreteTime

open Filter Function Matrix Set Topology
open scoped ContDiff

/-! ### 1. Necessity of the Geometric Forward-Flatness Rank Criterion -/

private theorem flatRep_f_Fx_Fu_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂)
    (w : ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (hw : w ∈ F.flatNbhd)
    (hstep :
      (shiftJetStep (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
        (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w) ∈ F.fxNbhd) :
    (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w), F.Fu w) ∈ E.domain ∧
    F.Fx ((shiftJetStep (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w)) =
      E.f (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w)) (F.Fu w) := by
  let y : ℤ → Fin m → ℝ := fun t j ↦
    if h : -((0 : Fin m → ℕ) j : ℤ) ≤ t ∧ t ≤ (R₂ j : ℤ) then w ⟨j, t, h⟩ else 0
  have hy0 :
      trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 = w := by
    ext ⟨j, s, hs⟩; have h1 : 0 ≤ s := by simpa using hs.1
    simp [trajJet_apply, y, h1, hs.2]
  have hres := F.flat_to_step 0 y (by rwa [hy0]) (by rwa [hy0])
  dsimp only at hres ⊢
  rw [show trajJet y _ (fun j ↦ (R₂ j : ℤ) - 1) 0 =
        shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w by
        rw [← hy0, shiftJetProj_trajJet],
      show trajJet y _ (fun j ↦ (R₂ j : ℤ) - 1) (0 + 1) =
        (shiftJetStep _ (fun j ↦ (R₂ j : ℤ) - 1))
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w) by
        rw [← hy0, shiftJetProj_trajJet, shiftJetStep_trajJet], hy0] at hres
  exact ⟨hres.1, hres.2.1⟩

private def uWindow {m N : ℕ} (u₀ : Fin m → ℝ)
    (useq : Fin N → Fin m → ℝ) (t : ℤ) : Fin m → ℝ :=
  if h : 0 ≤ t ∧ t < (N : ℤ) then useq ⟨t.toNat, by omega⟩ else u₀

private theorem contDiff_uWindow {m N : ℕ} (u₀ : Fin m → ℝ) (t : ℤ) :
    ContDiff ℝ ∞ (fun useq : Fin N → Fin m → ℝ ↦ uWindow u₀ useq t) := by
  by_cases h : 0 ≤ t ∧ t < (N : ℤ)
  · rw [show (fun useq : Fin N → Fin m → ℝ ↦ uWindow u₀ useq t) =
        fun useq ↦ useq ⟨t.toNat, by omega⟩ from funext fun _ ↦ by simp [uWindow, h]]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin m → ℝ)
      ⟨t.toNat, by omega⟩).contDiff
  · rw [show (fun useq : Fin N → Fin m → ℝ ↦ uWindow u₀ useq t) = fun _ ↦ u₀ from
      funext fun _ ↦ by simp [uWindow, h]]
    exact contDiff_const

private def iterPlantState {n m N : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (u₀ : Fin m → ℝ)
    (z : Fin n → ℝ) (useq : Fin N → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => z
  | t + 1 => f (iterPlantState f u₀ z useq t) (uWindow u₀ useq t)

private theorem iterPlantState_eq {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (hf0 : f x₀ u₀ = x₀) (t : ℕ) :
    iterPlantState f u₀ x₀ (fun _ : Fin N ↦ u₀) t = x₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hu : uWindow u₀ (fun _ : Fin N ↦ u₀) (t : ℤ) = u₀ := by
      dsimp only [uWindow]; split_ifs <;> rfl
    simp only [iterPlantState]; rw [ih, hu, hf0]

private theorem contDiffAt_iterPlantState {n m N : ℕ} (E : ExtendedPlant n m)
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀) (t : ℕ) :
    ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦ iterPlantState E.f u₀ p.1 p.2 t)
      (x₀, fun _ ↦ u₀) := by
  obtain ⟨h0_dom, hf0⟩ := (isEquilibrium_iff _ _ _).mp heq
  induction t with
  | zero => exact contDiff_fst.contDiffAt
  | succ t ih =>
    have hval : (iterPlantState E.f u₀ x₀ (fun _ : Fin N ↦ u₀) t,
        uWindow u₀ (fun _ : Fin N ↦ u₀) (t : ℤ)) = (x₀, u₀) :=
      Prod.ext (iterPlantState_eq hf0 t) (by dsimp only [uWindow]; split_ifs <;> rfl)
    exact ContDiffAt.comp (g := E.f.uncurry) (x₀, fun _ ↦ u₀)
      (by dsimp only [Function.comp_def]; rw [hval]
          exact E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds h0_dom))
      (ih.prodMk ((contDiff_uWindow u₀ (t : ℤ)).comp contDiff_snd).contDiffAt)

private theorem contDiffOn_iterPlantState {n m N : ℕ} (E : ExtendedPlant n m)
    {u₀ : Fin m → ℝ} {S : Set ((Fin n → ℝ) × (Fin N → Fin m → ℝ))} (t : ℕ)
    (hdom : ∀ k < t, ∀ p ∈ S,
      (iterPlantState E.f u₀ p.1 p.2 k, uWindow u₀ p.2 k) ∈ E.domain) :
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
      iterPlantState E.f u₀ p.1 p.2 t) S := by
  induction t with
  | zero => exact contDiffOn_fst
  | succ t ih =>
    exact E.contDiffOn_f.comp
      ((ih fun k hk p hp ↦ hdom k (Nat.lt_succ_of_lt hk) p hp).prodMk
        (((contDiff_uWindow u₀ (t : ℤ)).comp contDiff_snd).contDiffOn))
      (fun p hp ↦ hdom t (Nat.lt_succ_self t) p hp)

private theorem eventually_left_inv_of_right_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H G : E → E} {a : E} (hH : ContDiffAt ℝ ∞ H a) (hG : ContDiffAt ℝ ∞ G (H a))
    (hGH : G ∘ H =ᶠ[𝓝 a] id) : H ∘ G =ᶠ[𝓝 (H a)] id := by
  have hHd := hH.differentiableAt (by simp)
  have hcomp_deriv : (fderiv ℝ G (H a)).comp (fderiv ℝ H a) = ContinuousLinearMap.id ℝ E :=
    ((hG.differentiableAt (by simp)).hasFDerivAt.comp a hHd.hasFDerivAt).unique
      ((hasFDerivAt_id a).congr_of_eventuallyEq hGH)
  have hH_inj : Function.Injective (fderiv ℝ H a : E →ₗ[ℝ] E) := fun v₁ v₂ hv ↦ by
    have h1 := DFunLike.congr_fun hcomp_deriv v₁
    have h2 := DFunLike.congr_fun hcomp_deriv v₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2]; exact congrArg (fderiv ℝ G (H a)) hv
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective _
    ⟨hH_inj, LinearMap.injective_iff_surjective.mp hH_inj⟩).toContinuousLinearEquiv
  let hHd' : HasFDerivAt H (e : E →L[ℝ] E) a := hHd.hasFDerivAt
  let φ := hH.toOpenPartialHomeomorph H hHd' (by simp)
  have ha_src : a ∈ φ.source := hH.mem_toOpenPartialHomeomorph_source hHd' (by simp)
  have hHa_tgt : H a ∈ φ.target := φ.map_source ha_src
  have hsymm_cont : ContinuousAt φ.symm (H a) :=
    φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hHa_tgt)
  filter_upwards [Filter.Eventually.and (φ.open_target.mem_nhds hHa_tgt)
    (hsymm_cont.eventually (by
      rw [show φ.symm (H a) = a from φ.left_inv ha_src]; exact hGH))] with y ⟨hy_tgt, hy_GH⟩
  have hHy : H (φ.symm y) = y := φ.right_inv hy_tgt
  change H (G y) = y; rw [← hHy]; exact congrArg H hy_GH

/-- Necessity of the geometric rank criterion for forward-flatness around an equilibrium
`(x₀, u₀)`: under constant-rank regularity of the Algorithm 1 sequence `seq` on open
neighborhoods `(U, V)` with `(x₀, u₀) ∈ U ⊆ E.domain` and `V ⊆ E.f '' U` stabilizing at
`kbar ≥ 1` (`seq.dimE kbar = seq.dimE (kbar - 1)`), forward-flatness of `E` at `(x₀, u₀)`
implies `seq.dimE (kbar - 1) = n + m`.

Citation: B. Kolar, J. Diwold, and M. Schöberl, "Necessary and Sufficient Conditions for
Difference Flatness", *IEEE Transactions on Automatic Control* 68(3), 1715–1721, 2023,
Theorem 1. -/
theorem dimE_eq_of_isForwardFlatAt
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hfwd : IsForwardFlatAt E x₀ u₀) :
    seq.dimE (kbar - 1) = n + m := by
  obtain ⟨h0_dom, hf0⟩ := (isEquilibrium_iff _ _ _).mp heq
  obtain ⟨hU_open, hV_open, hUV, hdim0, hE0, hstep_seq⟩ :=
    (algorithmSequenceOn_iff _ _ _ _).mp hseq
  by_cases hn0 : n = 0
  · subst hn0
    have hle := hseq.dimE_le_add h0_U (kbar - 1)
    have hge : seq.dimE 0 ≤ seq.dimE (kbar - 1) := hseq.dimE_mono h0_U hVf (Nat.zero_le _)
    omega
  obtain ⟨Q₂, R₂, ⟨F⟩⟩ := (isForwardFlatAt_iff _ _ _).mp hfwd
  have hempty : IsEmpty (ShiftIndex m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1)) :=
    ⟨fun idx ↦ by
      have h1 : (0 : ℤ) ≤ idx.2.1 := idx.2.2.1
      have h2 : idx.2.1 ≤ -1 := idx.2.2.2; omega⟩
  let A0 : Fin m → ℤ := fun j ↦ -((0 : Fin m → ℕ) j : ℤ)
  let B0 : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  let Bfx : Fin m → ℤ := fun j ↦ (R₂ j : ℤ) - 1
  let projFx : ShiftJet m A0 B0 →L[ℝ] ShiftJet m A0 Bfx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B0, Bfx]; omega)
  let stepFx : ShiftJet m A0 B0 →L[ℝ] ShiftJet m A0 Bfx :=
    (shiftJetStep A0 Bfx).comp
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B0, Bfx]; omega))
  let y₀ : Fin m → ℝ :=
    F.φ (trajJet (fun _ ↦ E.g x₀ u₀) A0 (fun _ ↦ -1) 0) x₀ u₀
      (trajJet (fun _ ↦ u₀) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0)
  let y₀_jet : ShiftJet m A0 B0 := trajJet (fun _ ↦ y₀) A0 B0 0
  let y₀_fx : ShiftJet m A0 Bfx := trajJet (fun _ ↦ y₀) A0 Bfx 0
  have hy₀_proj : projFx y₀_jet = y₀_fx := shiftJetProj_trajJet _ _ _ 0
  have hy₀_mem : y₀_jet ∈ F.flatNbhd := F.eq_consistent.1
  have hy₀_Fx : F.Fx y₀_fx = x₀ := by rw [← hy₀_proj]; exact F.eq_consistent.2.1
  have hy₀_Fu : F.Fu y₀_jet = u₀ := F.eq_consistent.2.2
  have hy₀_fx_mem : y₀_fx ∈ F.fxNbhd := by
    rw [← hy₀_proj]; exact (F.flatNbhd_compat y₀_jet hy₀_mem).1
  let Rmax : ℕ := Finset.univ.sup R₂
  let Qmax : ℕ := Finset.univ.sup Q₂
  let N : ℕ := Rmax + 2 * Qmax + 2
  let u₀_seq : Fin N → Fin m → ℝ := fun _ ↦ u₀
  let iterY (z : Fin n → ℝ) (useq : Fin N → Fin m → ℝ) (t : ℤ) : Fin m → ℝ :=
    F.φ 0 (iterPlantState E.f u₀ z useq t.toNat) (uWindow u₀ useq t)
      (trajJet (uWindow u₀ useq) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) t)
  let trajSection (z : Fin n → ℝ) (useq : Fin N → Fin m → ℝ) : ShiftJet m A0 Bfx :=
    trajJet (iterY z useq) A0 Bfx 0
  have hu₀_win : ∀ s : ℤ, uWindow u₀ u₀_seq s = u₀ := fun s ↦ by
    dsimp only [uWindow, u₀_seq]; split_ifs <;> rfl
  have hiterY0 : ∀ t : ℤ, iterY x₀ u₀_seq t = y₀ := fun t ↦ by
    have hζ : (0 : ShiftJet m A0 (fun _ ↦ -1)) =
        trajJet (fun _ ↦ E.g x₀ u₀) A0 (fun _ ↦ -1) 0 := by ext idx; exact hempty.elim idx
    have hujet : trajJet (uWindow u₀ u₀_seq) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) t =
        trajJet (fun _ ↦ u₀) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 := by
      ext ⟨j, s, hs⟩; simp [trajJet_apply, hu₀_win]
    dsimp only [iterY, y₀]; rw [iterPlantState_eq hf0 t.toNat, hu₀_win t, hζ, hujet]
  have hsec0 : trajSection x₀ u₀_seq = y₀_fx := by
    ext ⟨j, s, hs⟩; simp [trajSection, y₀_fx, trajJet_apply, hiterY0]
  have hgood_all : ∀ᶠ p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) in 𝓝 (x₀, u₀_seq),
      ∀ t : Fin N, iterPlantState E.f u₀ p.1 p.2 t.1 ∈ F.stateNbhd ∧
        uWindow u₀ p.2 (t.1 : ℤ) ∈ F.inputNbhd ∧
        E.g (iterPlantState E.f u₀ p.1 p.2 t.1) (uWindow u₀ p.2 (t.1 : ℤ)) ∈ F.extNbhd :=
    eventually_all.mpr fun t ↦ by
      have hst_cont := (contDiffAt_iterPlantState (N := N) E heq t.1).continuousAt
      have hu_cont : ContinuousAt (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
          uWindow u₀ p.2 (t.1 : ℤ)) (x₀, u₀_seq) :=
        ((contDiff_uWindow u₀ (t.1 : ℤ)).comp contDiff_snd).continuous.continuousAt
      have hst0 : iterPlantState E.f u₀ x₀ u₀_seq t.1 = x₀ := iterPlantState_eq hf0 t.1
      have hval : (iterPlantState E.f u₀ x₀ u₀_seq t.1, uWindow u₀ u₀_seq (t.1 : ℤ)) =
          (x₀, u₀) := Prod.ext hst0 (hu₀_win _)
      have hg_cont : ContinuousAt E.g.uncurry (x₀, u₀) :=
        E.contDiffOn_g.continuousOn.continuousAt (E.isOpen_domain.mem_nhds h0_dom)
      exact (hst_cont.eventually
          (by dsimp only; rw [hst0]; exact F.isOpen_stateNbhd.mem_nhds F.x₀_mem_stateNbhd)).and
        ((hu_cont.eventually (by
            dsimp only; rw [hu₀_win]; exact F.isOpen_inputNbhd.mem_nhds F.u₀_mem_inputNbhd)).and
        ((ContinuousAt.comp (by rw [hval]; exact hg_cont) (hst_cont.prodMk hu_cont)).eventually
          (by dsimp only [Function.comp_def, Function.uncurry]; rw [hst0, hu₀_win]
              exact F.isOpen_extNbhd.mem_nhds F.g_mem_extNbhd)))
  obtain ⟨V₁, W_u, hV₁_open, hx₀_V₁, hWu_open, hu₀_Wu, hV₁Wu_sub⟩ :=
    mem_nhds_prod_iff'.mp (((continuousAt_fst (p := (x₀, u₀_seq))).eventually
      (hV_open.mem_nhds (hUV (x₀, u₀) h0_U).2)).and hgood_all)
  have hV₁_sub_V : V₁ ⊆ V := fun z hz ↦ (hV₁Wu_sub (Set.mk_mem_prod hz hu₀_Wu)).1
  have hdom_iter : ∀ t < N, ∀ p ∈ V₁ ×ˢ W_u,
      iterPlantState E.f u₀ p.1 p.2 t ∈ F.stateNbhd ∧
      uWindow u₀ p.2 (t : ℤ) ∈ F.inputNbhd ∧
      E.g (iterPlantState E.f u₀ p.1 p.2 t) (uWindow u₀ p.2 (t : ℤ)) ∈ F.extNbhd :=
    fun t ht p hp ↦ (hV₁Wu_sub hp).2 ⟨t, ht⟩
  have hiterY_cd : ∀ t : ℤ, 0 ≤ t → t + Qmax < N →
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦ iterY p.1 p.2 t)
        (V₁ ×ˢ W_u) := by
    intro t ht1 ht2
    have hst_cd := contDiffOn_iterPlantState E t.toNat (S := V₁ ×ˢ W_u) fun k hk p hp ↦
      F.nbhd_subset_domain ⟨(hdom_iter k (by omega) p hp).1, (hdom_iter k (by omega) p hp).2.1⟩
    have hujet_cd : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
        trajJet (uWindow u₀ p.2) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) t) (V₁ ×ˢ W_u) :=
      contDiffOn_pi.mpr fun idx ↦ by
        rw [show (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
            trajJet (uWindow u₀ p.2) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) t idx) =
            fun p ↦ uWindow u₀ p.2 (t + idx.2.1) idx.1 from
          funext fun p ↦ trajJet_apply _ _ _ _ _]
        exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m)
          (φ := fun _ ↦ ℝ) idx.1).contDiff.comp
            ((contDiff_uWindow u₀ (t + idx.2.1)).comp contDiff_snd)).contDiffOn
    refine F.contDiffOn_φ.comp (contDiffOn_const.prodMk
      ((hst_cd.prodMk (((contDiff_uWindow u₀ t).comp contDiff_snd).contDiffOn)).prodMk hujet_cd))
      fun p hp ↦ ⟨(mem_jetCylinder_iff _ _).mpr fun idx ↦ hempty.elim idx,
        ⟨(hdom_iter t.toNat (by omega) p hp).1,
          by simpa [Int.toNat_of_nonneg ht1] using (hdom_iter t.toNat (by omega) p hp).2.1⟩,
        (mem_jetCylinder_iff _ _).mpr fun idx ↦ ?_⟩
    have hleQ : Q₂ idx.1 ≤ Qmax := Finset.le_sup (f := Q₂) (Finset.mem_univ idx.1)
    have h1 : (1 : ℤ) ≤ idx.2.1 := idx.2.2.1
    have h2 : idx.2.1 ≤ (Q₂ idx.1 : ℤ) := idx.2.2.2
    have hnn : 0 ≤ t + idx.2.1 := by omega
    exact ⟨uWindow u₀ p.2 (t + idx.2.1),
      by simpa [Int.toNat_of_nonneg hnn] using
        (hdom_iter (t + idx.2.1).toNat (by omega) p hp).2.1,
      (trajJet_apply _ _ _ _ _).symm⟩
  have hsec_cd : ContDiffOn ℝ ∞ (Function.uncurry trajSection) (V₁ ×ˢ W_u) :=
    contDiffOn_pi.mpr fun ⟨j, s, hs⟩ ↦ by
      have hleR : R₂ j ≤ Rmax := Finset.le_sup (f := R₂) (Finset.mem_univ j)
      have hs2 : s ≤ (R₂ j : ℤ) - 1 := hs.2
      rw [show (fun p : (Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
          Function.uncurry trajSection p ⟨j, s, hs⟩) = fun p ↦ iterY p.1 p.2 s j from
        funext fun p ↦ by simp [Function.uncurry, trajSection, trajJet_apply]]
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m)
        (φ := fun _ ↦ ℝ) j).contDiff.comp_contDiffOn
          (hiterY_cd s (by simpa [A0] using hs.1) (by dsimp only [N]; omega))
  have hsup0 : Finset.univ.sup (0 : Fin m → ℕ) = 0 := by simp
  have hsec_prop : ∀ z ∈ V₁, ∀ useq ∈ W_u, trajSection z useq ∈ F.fxNbhd ∧
      F.Fx (trajSection z useq) = z ∧ ∀ s : ℤ, 0 ≤ s → s ≤ Qmax →
        trajJet (iterY z useq) A0 B0 s ∈ F.flatNbhd ∧
        F.Fu (trajJet (iterY z useq) A0 B0 s) = uWindow u₀ useq s := by
    intro z hz useq huseq
    let x_tr : ℤ → Fin n → ℝ := fun t ↦ iterPlantState E.f u₀ z useq t.toNat
    let u_tr : ℤ → Fin m → ℝ := fun t ↦ uWindow u₀ useq t
    let ζ_tr : ℤ → Fin m → ℝ := fun t ↦ E.g (x_tr t) (u_tr t)
    have htr : ∀ t : ℤ, 0 ≤ t → t < N →
        (x_tr t ∈ F.stateNbhd ∧ u_tr t ∈ F.inputNbhd ∧ ζ_tr t ∈ F.extNbhd) ∧
        (x_tr t, u_tr t) ∈ E.domain ∧ x_tr (t + 1) = E.f (x_tr t) (u_tr t) ∧
        ζ_tr t = E.g (x_tr t) (u_tr t) := fun t ht1 ht2 ↦ by
      have hnb : x_tr t ∈ F.stateNbhd ∧ u_tr t ∈ F.inputNbhd ∧ ζ_tr t ∈ F.extNbhd := by
        simpa [x_tr, u_tr, ζ_tr, Int.toNat_of_nonneg ht1] using
          hdom_iter t.toNat (by omega) (z, useq) ⟨hz, huseq⟩
      exact ⟨hnb, F.nbhd_subset_domain ⟨hnb.1, hnb.2.1⟩, by
        simp only [x_tr, u_tr, show (t + 1).toNat = t.toNat + 1 by omega, iterPlantState,
          Int.toNat_of_nonneg ht1], rfl⟩
    have hy_eq : (fun t ↦ F.φ (trajJet ζ_tr A0 (fun _ ↦ -1) t) (x_tr t) (u_tr t)
        (trajJet u_tr (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) t)) = iterY z useq :=
      funext fun t ↦ by
        rw [show trajJet ζ_tr A0 (fun _ ↦ -1) t = 0 by ext i; exact hempty.elim i]
    have hfx := F.traj_to_flat_Fx 0 x_tr u_tr ζ_tr
      ((isExtendedTrajectoryOn_iff _ _ _ _ _ _).mpr fun t h1 h2 ↦
        (htr t (by omega) (by dsimp only [N, Rmax, Qmax]; omega)).2)
      (by simpa [x_tr] using (hdom_iter 0 (by omega) (z, useq) ⟨hz, huseq⟩).1)
      (fun t h1 h2 ↦ (htr t (by omega) (by dsimp only [N, Rmax, Qmax]; omega)).1)
    dsimp only at hfx; rw [hy_eq] at hfx
    refine ⟨hfx.1, hfx.2, fun s hs1 hs2 ↦ ?_⟩
    have hfu := F.traj_to_flat s x_tr u_tr ζ_tr
      ((isExtendedTrajectoryOn_iff _ _ _ _ _ _).mpr fun t h1 h2 ↦
        (htr t (by omega) (by dsimp only [N, Rmax, Qmax] at hs2 ⊢; omega)).2)
      (fun t h1 h2 ↦ (htr t (by omega) (by dsimp only [N, Rmax, Qmax] at hs2 ⊢; omega)).1)
    dsimp only at hfu; rw [hy_eq] at hfu; exact ⟨hfu.1, hfu.2.2⟩
  have hFx_surj : Function.Surjective (fderiv ℝ F.Fx y₀_fx) := by
    have hsec_z : ContDiffAt ℝ ∞ (fun z ↦ trajSection z u₀_seq) x₀ :=
      (hsec_cd.contDiffAt ((hV₁_open.prod hWu_open).mem_nhds
        (Set.mk_mem_prod hx₀_V₁ hu₀_Wu))).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hFx_d : HasFDerivAt F.Fx (fderiv ℝ F.Fx y₀_fx) (trajSection x₀ u₀_seq) := by
      rw [hsec0]
      exact ((F.contDiffOn_Fx.contDiffAt
        (F.isOpen_fxNbhd.mem_nhds hy₀_fx_mem)).differentiableAt (by simp)).hasFDerivAt
    have heq_clm := (hFx_d.comp x₀ (hsec_z.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id x₀).congr_of_eventuallyEq (by
        filter_upwards [hV₁_open.mem_nhds hx₀_V₁] with z hz
        exact (hsec_prop z hz u₀_seq hu₀_Wu).2.1))
    exact fun v ↦ ⟨fderiv ℝ (fun z ↦ trajSection z u₀_seq) x₀ v,
      DFunLike.congr_fun heq_clm v⟩
  have hRmax_pos : 1 ≤ Rmax := by
    by_contra hlt
    have hm0 : m = 0 := by
      by_contra hm_ne
      have h1 := F.one_le_R2_of_forward ⟨0, Nat.pos_of_ne_zero hm_ne⟩
      have h2 : R₂ ⟨0, Nat.pos_of_ne_zero hm_ne⟩ ≤ Rmax :=
        Finset.le_sup (f := R₂) (Finset.mem_univ _)
      omega
    obtain ⟨w, hw⟩ := hFx_surj (Pi.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1)
    rw [show w = 0 by ext idx; subst hm0; exact idx.1.elim0, map_zero] at hw
    have h01 : (0 : ℝ) = 1 := by simpa using congrFun hw ⟨0, Nat.pos_of_ne_zero hn0⟩
    norm_num at h01
  let combY (useq : Fin N → Fin m → ℝ) (z : Fin n → ℝ) (y₀' : Fin m → ℝ)
      (t : ℤ) : Fin m → ℝ :=
    if t ≤ 0 then y₀' else iterY z useq (t - 1)
  let combJet (useq : Fin N → Fin m → ℝ) (z : Fin n → ℝ) (y₀' : Fin m → ℝ) :
      ShiftJet m A0 B0 := trajJet (combY useq z y₀') A0 B0 0
  have hcomb_step : ∀ useq z y₀',
      stepFx (combJet useq z y₀') = trajSection z useq := fun useq z y₀' ↦ by
    ext ⟨j, s, hs⟩; have hs0 : 0 ≤ s := by simpa [A0] using hs.1
    have hnot : ¬ (s + 1 ≤ 0) := by omega
    simp only [stepFx, combJet, trajSection, ContinuousLinearMap.comp_apply, shiftJetStep_apply,
      shiftJetProj_apply, trajJet_apply, combY, zero_add, hnot, ↓reduceIte, add_sub_cancel_right]
  have hcomb_shift : ∀ useq z y₀' (s : ℤ), 1 ≤ s →
      trajJet (combY useq z y₀') A0 B0 s = trajJet (iterY z useq) A0 B0 (s - 1) :=
    fun useq z y₀' s hs1 ↦ by
      ext ⟨j, r, hr⟩; have hr0 : 0 ≤ r := by simpa [A0] using hr.1
      have hnot : ¬ (s + r ≤ 0) := by omega
      simp only [trajJet_apply, combY, hnot, ↓reduceIte]; congr 1; omega
  have hcomb0 : combJet u₀_seq x₀ y₀ = y₀_jet := by
    ext ⟨j, s, hs⟩; simp only [combJet, y₀_jet, trajJet_apply, combY, zero_add]
    split_ifs
    · rfl
    · exact congrFun (hiterY0 (s - 1)) j
  have hcomb_cd : ContDiffOn ℝ ∞
      (fun p : (Fin N → Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
        combJet p.1 p.2.1 p.2.2) (W_u ×ˢ (V₁ ×ˢ Set.univ)) :=
    contDiffOn_pi.mpr fun ⟨j, s, hs⟩ ↦ by
    by_cases hs0 : s ≤ 0
    · rw [show (fun p : (Fin N → Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
          combJet p.1 p.2.1 p.2.2 ⟨j, s, hs⟩) = fun p ↦ p.2.2 j from
        funext fun p ↦ by simp [combJet, trajJet_apply, combY, hs0]]
      exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin N → Fin m → ℝ) _))).contDiff.contDiffOn
    · have hleR : R₂ j ≤ Rmax := Finset.le_sup (f := R₂) (Finset.mem_univ j)
      have hs2 : s ≤ (R₂ j : ℤ) := hs.2
      rw [show (fun p : (Fin N → Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
          combJet p.1 p.2.1 p.2.2 ⟨j, s, hs⟩) = fun p ↦ iterY p.2.1 p.1 (s - 1) j from
        funext fun p ↦ by simp [combJet, trajJet_apply, combY, hs0]]
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m)
        (φ := fun _ ↦ ℝ) j).contDiff.comp_contDiffOn
          ((hiterY_cd (s - 1) (by omega) (by dsimp only [N]; omega)).comp
            ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).contDiffOn
            fun p hp ↦ ⟨hp.2.1, hp.1⟩)
  have hopen_comb : IsOpen (W_u ×ˢ (V₁ ×ˢ (Set.univ : Set (Fin m → ℝ)))) :=
    hWu_open.prod (hV₁_open.prod isOpen_univ)
  have hcomb_at0 : ContinuousAt
      (fun p : (Fin N → Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
        combJet p.1 p.2.1 p.2.2) (u₀_seq, (x₀, y₀)) :=
    hcomb_cd.continuousOn.continuousAt
      (hopen_comb.mem_nhds (Set.mk_mem_prod hu₀_Wu (Set.mk_mem_prod hx₀_V₁ trivial)))
  obtain ⟨W_u', ZY', hWu'_open, hu₀_Wu', hZY'_open, h0_ZY', hWZ_sub⟩ :=
    mem_nhds_prod_iff'.mp (Filter.inter_mem
      (hopen_comb.mem_nhds (Set.mk_mem_prod hu₀_Wu (Set.mk_mem_prod hx₀_V₁ trivial)))
      (hcomb_at0.preimage_mem_nhds (by rw [hcomb0]; exact F.isOpen_flatNbhd.mem_nhds hy₀_mem)))
  obtain ⟨V', Y', hV'_open, hx₀_V', hY'_open, hy₀_Y', hVY_sub⟩ :=
    mem_nhds_prod_iff'.mp (hZY'_open.mem_nhds h0_ZY')
  have hWu'_sub : W_u' ⊆ W_u := fun u hu ↦
    (hWZ_sub (Set.mk_mem_prod hu (hVY_sub (Set.mk_mem_prod hx₀_V' hy₀_Y')))).1.1
  have hV'_sub : V' ⊆ V₁ := fun z hz ↦
    (hWZ_sub (Set.mk_mem_prod hu₀_Wu' (hVY_sub (Set.mk_mem_prod hz hy₀_Y')))).1.2.1
  have hcomb_mem : ∀ useq ∈ W_u', ∀ z ∈ V', ∀ y₀' ∈ Y',
      combJet useq z y₀' ∈ F.flatNbhd := fun useq hu z hz y₀' hy ↦
    (hWZ_sub (Set.mk_mem_prod hu (hVY_sub (Set.mk_mem_prod hz hy)))).2
  let H (useq : Fin N → Fin m → ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
      (Fin n → ℝ) × (Fin m → ℝ) :=
    (F.Fx (projFx (combJet useq p.1 p.2)), F.Fu (combJet useq p.1 p.2))
  let G (useq : Fin N → Fin m → ℝ) (q : (Fin n → ℝ) × (Fin m → ℝ)) :
      (Fin n → ℝ) × (Fin m → ℝ) :=
    (E.f q.1 q.2, F.φ 0 q.1 q.2
      (trajJet (fun t ↦ uWindow u₀ useq (t - 1)) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0))
  have hGH : ∀ useq ∈ W_u', ∀ z ∈ V', ∀ y₀' ∈ Y',
      G useq (H useq (z, y₀')) = (z, y₀') ∧
      (H useq (z, y₀')).1 ∈ F.stateNbhd ∧ (H useq (z, y₀')).2 ∈ F.inputNbhd := by
    intro useq hu z hz y₀' hy
    have hw_mem := hcomb_mem useq hu z hz y₀' hy
    have hsp := hsec_prop z (hV'_sub hz) useq (hWu'_sub hu)
    have hfs := flatRep_f_Fx_Fu_eq F (combJet useq z y₀') hw_mem
      (by change stepFx (combJet useq z y₀') ∈ F.fxNbhd; rw [hcomb_step]; exact hsp.1)
    have hf_eq : E.f (H useq (z, y₀')).1 (H useq (z, y₀')).2 = z := by
      have hfs2 : F.Fx (stepFx (combJet useq z y₀')) =
          E.f (H useq (z, y₀')).1 (H useq (z, y₀')).2 := hfs.2
      rw [← hfs2, hcomb_step, hsp.2.1]
    have hcompat := F.flatNbhd_compat (combJet useq z y₀') hw_mem
    have hout := F.flat_to_output 0 (combY useq z y₀') fun s hs1 hs2 ↦ by
      simp only [hsup0, CharP.cast_eq_zero, sub_zero] at hs1
      by_cases hs0 : s = 0
      · subst hs0; exact hw_mem
      · rw [hcomb_shift useq z y₀' s (by omega)]
        exact (hsp.2.2 (s - 1) (by omega) (by dsimp only [Qmax]; omega)).1
    dsimp only at hout
    have hζ0 : trajJet (fun t ↦ E.g (F.Fx (trajJet (combY useq z y₀') A0 Bfx t))
        (F.Fu (trajJet (combY useq z y₀') A0 B0 t))) A0 (fun _ ↦ -1) 0 = 0 := by
      ext i; exact hempty.elim i
    have hx0 : F.Fx (trajJet (combY useq z y₀') A0 Bfx 0) = (H useq (z, y₀')).1 := by
      change F.Fx (trajJet (combY useq z y₀') A0 Bfx 0) = F.Fx (projFx (combJet useq z y₀'))
      rw [show projFx (combJet useq z y₀') = trajJet (combY useq z y₀') A0 Bfx 0 from
        shiftJetProj_trajJet _ _ _ 0]
    have hu_jet_eq : trajJet (fun t ↦ F.Fu (trajJet (combY useq z y₀') A0 B0 t))
        (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 =
        trajJet (fun t ↦ uWindow u₀ useq (t - 1))
          (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 := by
      ext ⟨j, s, hs⟩
      have hleQ : Q₂ j ≤ Qmax := Finset.le_sup (f := Q₂) (Finset.mem_univ j)
      have hs1' : (1 : ℤ) ≤ s := hs.1; have hs2' : s ≤ (Q₂ j : ℤ) := hs.2
      simp only [trajJet_apply, zero_add]
      rw [hcomb_shift useq z y₀' s hs1', (hsp.2.2 (s - 1) (by omega) (by omega)).2]
    rw [hζ0, hx0, hu_jet_eq] at hout
    have hG2 : (G useq (H useq (z, y₀'))).2 = y₀' := by
      dsimp only [G, H, combJet]; simpa only [combY, le_refl, ↓reduceIte] using hout
    exact ⟨Prod.ext hf_eq hG2, F.Fx_mem_stateNbhd _ hcompat.1, hcompat.2⟩
  have hH_cd : ∀ useq ∈ W_u', ContDiffOn ℝ ∞ (H useq) (V' ×ˢ Y') := fun useq hu ↦ by
    have hslice := hcomb_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun p (hp : p ∈ V' ×ˢ Y') ↦ ⟨hWu'_sub hu, hV'_sub hp.1, trivial⟩
    exact (F.contDiffOn_Fx.comp (projFx.contDiff.comp_contDiffOn hslice) fun p hp ↦
      (F.flatNbhd_compat _ (hcomb_mem useq hu p.1 hp.1 p.2 hp.2)).1).prodMk
      (F.contDiffOn_Fu.comp hslice fun p hp ↦ hcomb_mem useq hu p.1 hp.1 p.2 hp.2)
  have hG_cd : ∀ useq ∈ W_u', ContDiffOn ℝ ∞ (G useq) (F.stateNbhd ×ˢ F.inputNbhd) :=
    fun useq hu ↦ (E.contDiffOn_f.mono F.nbhd_subset_domain).prodMk
      (F.contDiffOn_φ.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
        fun q hq ↦ ⟨(mem_jetCylinder_iff _ _).mpr fun idx ↦ hempty.elim idx, hq,
          (mem_jetCylinder_iff _ _).mpr fun ⟨j, s, hs⟩ ↦ by
            have hleQ : Q₂ j ≤ Qmax := Finset.le_sup (f := Q₂) (Finset.mem_univ j)
            have hs1' : (1 : ℤ) ≤ s := hs.1; have hs2' : s ≤ (Q₂ j : ℤ) := hs.2
            have hs1 : 0 ≤ s - 1 := by omega
            refine ⟨uWindow u₀ useq (s - 1), ?_, by simp [trajJet_apply]⟩
            simpa only [Int.toNat_of_nonneg hs1] using
              (hdom_iter (s - 1).toNat (by dsimp only [N]; omega) (x₀, useq)
                ⟨hx₀_V₁, hWu'_sub hu⟩).2.1⟩)
  let extY (w' : ShiftJet m A0 Bfx) (t : ℤ) (j : Fin m) : ℝ :=
    if h : A0 j ≤ t ∧ t ≤ Bfx j then w' ⟨j, t, h⟩ else y₀ j
  let extU (w' : ShiftJet m A0 Bfx) (t : Fin N) : Fin m → ℝ :=
    F.Fu (trajJet (extY w') A0 B0 (t.1 : ℤ))
  have hextY0 : ∀ t, extY y₀_fx t = y₀ := fun t ↦ by
    ext j; dsimp only [extY, y₀_fx]; split_ifs <;> simp [trajJet_apply]
  have hext_jet0 : ∀ t : ℤ, trajJet (extY y₀_fx) A0 B0 t = y₀_jet := fun t ↦ by
    ext ⟨j, s, hs⟩; simp [trajJet_apply, hextY0, y₀_jet]
  have hextU0 : extU y₀_fx = u₀_seq := by
    ext t j; simp [extU, hext_jet0, hy₀_Fu, u₀_seq]
  have hext_jet_cont : ∀ t : ℤ,
      Continuous (fun w' : ShiftJet m A0 Bfx ↦ trajJet (extY w') A0 B0 t) := fun t ↦
    continuous_pi fun ⟨j, s, _⟩ ↦ by
      rw [show (fun w' : ShiftJet m A0 Bfx ↦ trajJet (extY w') A0 B0 t ⟨j, s, _⟩) =
          fun w' ↦ extY w' (t + s) j from funext fun _ ↦ trajJet_apply _ _ _ _ _]
      dsimp only [extY]
      by_cases h : A0 j ≤ t + s ∧ t + s ≤ Bfx j
      · simpa [h] using continuous_apply (⟨j, t + s, h⟩ : ShiftIndex m A0 Bfx)
      · simpa [h] using continuous_const
  have hFu_cont0 : ContinuousAt F.Fu y₀_jet :=
    F.contDiffOn_Fu.continuousOn.continuousAt (F.isOpen_flatNbhd.mem_nhds hy₀_mem)
  have hextU_cont : ContinuousAt extU y₀_fx := continuousAt_pi.mpr fun t ↦
    ContinuousAt.comp (by rw [hext_jet0]; exact hFu_cont0) (hext_jet_cont (t.1 : ℤ)).continuousAt
  have hFx_cont0 : ContinuousAt F.Fx y₀_fx :=
    F.contDiffOn_Fx.continuousOn.continuousAt (F.isOpen_fxNbhd.mem_nhds hy₀_fx_mem)
  have hcomb_arg : ContinuousAt
      (fun w' : ShiftJet m A0 Bfx ↦ combJet (extU w') (F.Fx w') y₀) y₀_fx :=
    ContinuousAt.comp (g := fun p : (Fin N → Fin m → ℝ) × (Fin n → ℝ) × _ ↦
      combJet p.1 p.2.1 p.2.2) (by
        rw [show (extU y₀_fx, (F.Fx y₀_fx, y₀)) = (u₀_seq, (x₀, y₀)) by
          rw [hextU0, hy₀_Fx]]
        exact hcomb_at0) (hextU_cont.prodMk (hFx_cont0.prodMk continuousAt_const))
  have hH0 : H u₀_seq (x₀, y₀) = (x₀, u₀) := by
    change (F.Fx (projFx (combJet u₀_seq x₀ y₀)), F.Fu (combJet u₀_seq x₀ y₀)) = _
    rw [hcomb0, hy₀_proj, hy₀_Fx, hy₀_Fu]
  have hH_cont : ContinuousAt (fun w' ↦ H (extU w') (F.Fx w', y₀)) y₀_fx :=
    (ContinuousAt.comp (by
        dsimp only [Function.comp_def]; rw [hextU0, hy₀_Fx, hcomb0, hy₀_proj]; exact hFx_cont0)
      (projFx.continuous.continuousAt.comp hcomb_arg)).prodMk
    (ContinuousAt.comp (by rw [hextU0, hy₀_Fx, hcomb0]; exact hFu_cont0) hcomb_arg)
  have hext_mem_all : ∀ᶠ w' in 𝓝 y₀_fx,
      ∀ t : Fin (N + 2), trajJet (extY w') A0 B0 (t.1 : ℤ) ∈ F.flatNbhd :=
    eventually_all.mpr fun t ↦ (hext_jet_cont (t.1 : ℤ)).continuousAt.preimage_mem_nhds
      (by rw [hext_jet0]; exact F.isOpen_flatNbhd.mem_nhds hy₀_mem)
  obtain ⟨W_ext, hW_ext_sub, hW_ext_open, hy₀_Wext⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (F.isOpen_fxNbhd.mem_nhds hy₀_fx_mem)
      (Filter.inter_mem
        (hFx_cont0.preimage_mem_nhds (by rw [hy₀_Fx]; exact hV'_open.mem_nhds hx₀_V'))
        (Filter.inter_mem
          (hextU_cont.preimage_mem_nhds (by rw [hextU0]; exact hWu'_open.mem_nhds hu₀_Wu'))
          (Filter.inter_mem hext_mem_all (hH_cont.preimage_mem_nhds
            (by rw [hextU0, hy₀_Fx, hH0]; exact hU_open.mem_nhds h0_U))))))
  have hsec_ext : ∀ w' ∈ W_ext, trajSection (F.Fx w') (extU w') = w' := by
    intro w' hw'
    have hmem_all := (hW_ext_sub hw').2.2.2.1
    have hiter_eq : ∀ t : ℕ, t ≤ N →
        iterPlantState E.f u₀ (F.Fx w') (extU w') t =
          F.Fx (trajJet (extY w') A0 Bfx (t : ℤ)) := by
      intro t ht
      induction t with
      | zero =>
        simp [iterPlantState, show trajJet (extY w') A0 Bfx 0 = w' by
          ext ⟨j, s, hs⟩; simp [trajJet_apply, extY, hs.1, hs.2]]
      | succ t ih =>
        have hstep_mem : stepFx (trajJet (extY w') A0 B0 (t : ℤ)) ∈ F.fxNbhd := by
          rw [show stepFx (trajJet (extY w') A0 B0 (t : ℤ)) =
              projFx (trajJet (extY w') A0 B0 ((t : ℤ) + 1)) by
            simp only [stepFx, projFx, ContinuousLinearMap.comp_apply, shiftJetProj_trajJet,
              shiftJetStep_trajJet]]
          exact (F.flatNbhd_compat _
            (by simpa [Nat.cast_add, Nat.cast_one] using hmem_all ⟨t + 1, by omega⟩)).1
        have hfs := F.flat_to_step (t : ℤ) (extY w') (hmem_all ⟨t, by omega⟩) hstep_mem
        have hu_t : uWindow u₀ (extU w') (t : ℤ) = extU w' ⟨t, by omega⟩ := by
          have hc : 0 ≤ (t : ℤ) ∧ (t : ℤ) < (N : ℤ) :=
            ⟨Int.natCast_nonneg _, by omega⟩
          simp [uWindow, hc]
        simp only [iterPlantState, ih (by omega), hu_t, extU]
        simpa only [Nat.cast_add, Nat.cast_one] using hfs.2.1.symm
    ext ⟨j, s, hs⟩
    have hs1 : 0 ≤ s := by simpa [A0] using hs.1
    have hleR : R₂ j ≤ Rmax := Finset.le_sup (f := R₂) (Finset.mem_univ j)
    have hs2' : s ≤ (R₂ j : ℤ) - 1 := hs.2
    have hout := F.flat_to_output s (extY w') fun r hr1 hr2 ↦ by
      simp only [hsup0, CharP.cast_eq_zero, sub_zero] at hr1
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ r)] using
        hmem_all ⟨r.toNat, by dsimp only [N, Qmax] at hr2 ⊢; omega⟩
    dsimp only at hout
    have hζ0 : trajJet (fun r ↦ E.g (F.Fx (trajJet (extY w') A0 Bfx r))
        (F.Fu (trajJet (extY w') A0 B0 r))) A0 (fun _ ↦ -1) s = 0 := by
      ext i; exact hempty.elim i
    have hst_s : F.Fx (trajJet (extY w') A0 Bfx s) =
        iterPlantState E.f u₀ (F.Fx w') (extU w') s.toNat := by
      rw [hiter_eq s.toNat (by dsimp only [N]; omega), Int.toNat_of_nonneg hs1]
    have hu_s : F.Fu (trajJet (extY w') A0 B0 s) = uWindow u₀ (extU w') s := by
      have hc : 0 ≤ s ∧ s < (N : ℤ) := ⟨hs1, by dsimp only [N]; omega⟩
      simp [uWindow, hc, extU, Int.toNat_of_nonneg hs1]
    have hujet_s : trajJet (fun r ↦ F.Fu (trajJet (extY w') A0 B0 r))
        (fun _ ↦ 1) (fun i ↦ (Q₂ i : ℤ)) s =
        trajJet (uWindow u₀ (extU w')) (fun _ ↦ 1) (fun i ↦ (Q₂ i : ℤ)) s := by
      ext ⟨i, r, hr⟩
      have hleQ : Q₂ i ≤ Qmax := Finset.le_sup (f := Q₂) (Finset.mem_univ i)
      have hr1 : (1 : ℤ) ≤ r := hr.1; have hr2 : r ≤ (Q₂ i : ℤ) := hr.2
      have hc : 0 ≤ s + r ∧ s + r < (N : ℤ) := by dsimp only [N]; omega
      simp [trajJet_apply, uWindow, hc, extU, Int.toNat_of_nonneg hc.1]
    rw [hζ0, hst_s, hu_s, hujet_s] at hout
    simpa [trajSection, trajJet_apply, iterY, extY, hs.1, hs.2] using congrFun hout j
  have hInd : ∀ k : ℕ, ∃ W : Set (ShiftJet m A0 Bfx), IsOpen W ∧ y₀_fx ∈ W ∧
      ∀ w' ∈ W, F.Fx w' ∈ V ∧
        ∀ idx : ShiftIndex m A0 Bfx,
          (R₂ idx.1 : ℤ) - (k : ℤ) ≤ idx.2.1 →
            fderiv ℝ F.Fx w' (Pi.single idx 1) ∈ seq.Δ k (F.Fx w') := by
    intro k
    induction k with
    | zero =>
      refine ⟨W_ext, hW_ext_open, hy₀_Wext, fun w' hw' ↦
        ⟨hV₁_sub_V (hV'_sub (hW_ext_sub hw').2.1), fun idx hge ↦ ?_⟩⟩
      have hle : idx.2.1 ≤ (R₂ idx.1 : ℤ) - 1 := idx.2.2.2; omega
    | succ k ih =>
      obtain ⟨W_k, hWk_open, hy₀_Wk, hWk_prop⟩ := ih
      obtain ⟨W_k1, hWk1_sub, hWk1_open, hy₀_Wk1⟩ := mem_nhds_iff.mp
        (Filter.inter_mem (hWk_open.mem_nhds hy₀_Wk)
          (Filter.inter_mem (hW_ext_open.mem_nhds hy₀_Wext)
            ((projFx.continuous.continuousAt.comp hcomb_arg).preimage_mem_nhds (by
              dsimp only [Function.comp_def]; rw [hextU0, hy₀_Fx, hcomb0, hy₀_proj]
              exact hWk_open.mem_nhds hy₀_Wk))))
      refine ⟨W_k1, hWk1_open, hy₀_Wk1, fun w' hw' ↦ ?_⟩
      obtain ⟨hw'_Wk, hw'_Wext, hproj_Wk⟩ := hWk1_sub hw'
      have hz_V' : F.Fx w' ∈ V' := (hW_ext_sub hw'_Wext).2.1
      have hz_V : F.Fx w' ∈ V := hV₁_sub_V (hV'_sub hz_V')
      refine ⟨hz_V, fun ⟨j, s, hs⟩ hge ↦ ?_⟩
      by_cases hprev : (R₂ j : ℤ) - (k : ℤ) ≤ s
      · cases k with
        | zero => have hle : s ≤ (R₂ j : ℤ) - 1 := hs.2; omega
        | succ k' =>
          exact hseq.Δ_mono hVf k' (F.Fx w') hz_V ((hWk_prop w' hw'_Wk).2 ⟨j, s, hs⟩ hprev)
      · have hge' : (R₂ j : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ s := hge
        have hs_eq : s = (R₂ j : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
        have hs_nn : 0 ≤ s := by simpa [A0] using hs.1
        have hs2' : s ≤ (R₂ j : ℤ) - 1 := hs.2
        let idxB : ShiftIndex m A0 B0 :=
          ⟨j, s + 1, ⟨by dsimp only [A0]; omega, by dsimp only [B0]; omega⟩⟩
        let useq := extU w'; let zstar := F.Fx w'; let pstar := H useq (zstar, y₀)
        have huseq_mem : useq ∈ W_u' := (hW_ext_sub hw'_Wext).2.2.1
        have hpstar_U : pstar ∈ U := (hW_ext_sub hw'_Wext).2.2.2.2
        have hGH_star := hGH useq huseq_mem zstar hz_V' y₀ hy₀_Y'
        have hH_at := (hH_cd useq huseq_mem).contDiffAt
          ((hV'_open.prod hY'_open).mem_nhds (Set.mk_mem_prod hz_V' hy₀_Y'))
        have hG_at := (hG_cd useq huseq_mem).contDiffAt
          ((F.isOpen_stateNbhd.prod F.isOpen_inputNbhd).mem_nhds
            (Set.mk_mem_prod hGH_star.2.1 hGH_star.2.2))
        have hHG_ev : (H useq) ∘ (G useq) =ᶠ[𝓝 pstar] id :=
          eventually_left_inv_of_right_inv hH_at hG_at (by
            filter_upwards [(hV'_open.prod hY'_open).mem_nhds (Set.mk_mem_prod hz_V' hy₀_Y')]
              with q hq
            exact (hGH useq huseq_mem q.1 hq.1 q.2 hq.2).1)
        let wMap (p : (Fin n → ℝ) × (Fin m → ℝ)) : ShiftJet m A0 B0 :=
          combJet useq (G useq p).1 (G useq p).2
        have hGpstar : G useq pstar = (zstar, y₀) := hGH_star.1
        have hwMap_at : ContDiffAt ℝ ∞ wMap pstar :=
          ContDiffAt.comp (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ combJet useq q.1 q.2)
            pstar (by
              rw [hGpstar]
              exact (hcomb_cd.contDiffAt (hopen_comb.mem_nhds (Set.mk_mem_prod
                (hWu'_sub huseq_mem) (Set.mk_mem_prod (hV'_sub hz_V') trivial)))).comp
                (zstar, y₀) (contDiffAt_const.prodMk contDiffAt_id)) hG_at
        obtain ⟨U', hU'_sub_cond, hU'_open, hpstar_U'⟩ := mem_nhds_iff.mp
          (Filter.inter_mem (hU_open.mem_nhds hpstar_U)
            (Filter.inter_mem
              ((F.isOpen_stateNbhd.prod F.isOpen_inputNbhd).mem_nhds
                (Set.mk_mem_prod hGH_star.2.1 hGH_star.2.2))
              (Filter.inter_mem (hG_at.continuousAt.preimage_mem_nhds (by
                  rw [hGpstar]
                  exact (hV'_open.prod hY'_open).mem_nhds (Set.mk_mem_prod hz_V' hy₀_Y')))
                (Filter.inter_mem hHG_ev
                  ((projFx.continuous.continuousAt.comp hwMap_at.continuousAt).preimage_mem_nhds
                    (by simpa [wMap, hGpstar] using hWk_open.mem_nhds hproj_Wk))))))
        have hwMap_cd : ContDiffOn ℝ ∞ wMap U' :=
          (hcomb_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun q (hq : q ∈ V' ×ˢ Y') ↦
            ⟨hWu'_sub huseq_mem, hV'_sub hq.1, trivial⟩).comp
            ((hG_cd useq huseq_mem).mono fun p hp ↦ (hU'_sub_cond hp).2.1)
            fun p hp ↦ (hU'_sub_cond hp).2.2.1
        let v (p : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
          (fderiv ℝ F.Fx (projFx (wMap p)) (projFx (Pi.single idxB 1)),
            fderiv ℝ F.Fu (wMap p) (Pi.single idxB 1))
        let wvf (z : Fin n → ℝ) : Fin n → ℝ :=
          fderiv ℝ F.Fx (trajSection z useq) (Pi.single ⟨j, s, hs⟩ 1)
        have hFx_fd : ContDiffOn ℝ ∞ (fderiv ℝ F.Fx) F.fxNbhd :=
          F.contDiffOn_Fx.fderiv_of_isOpen F.isOpen_fxNbhd (by simp)
        have hFu_fd : ContDiffOn ℝ ∞ (fderiv ℝ F.Fu) F.flatNbhd :=
          F.contDiffOn_Fu.fderiv_of_isOpen F.isOpen_flatNbhd (by simp)
        have hwMap_flat : MapsTo wMap U' F.flatNbhd := fun p hp ↦
          hcomb_mem useq huseq_mem _ (hU'_sub_cond hp).2.2.1.1 _ (hU'_sub_cond hp).2.2.1.2
        have hv_cd : ContDiffOn ℝ ∞ v U' :=
          ((ContinuousLinearMap.apply ℝ (Fin n → ℝ)
            (projFx (Pi.single idxB (1 : ℝ)))).contDiff.comp_contDiffOn
              (hFx_fd.comp (projFx.contDiff.comp_contDiffOn hwMap_cd) fun p hp ↦
                (F.flatNbhd_compat _ (hwMap_flat hp)).1)).prodMk
            ((ContinuousLinearMap.apply ℝ (Fin m → ℝ)
              (Pi.single idxB (1 : ℝ) : ShiftJet m A0 B0)).contDiff.comp_contDiffOn
              (hFu_fd.comp hwMap_cd hwMap_flat))
        have hwvf_cd : ContDiffOn ℝ ∞ wvf V' :=
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ)
            (Pi.single ⟨j, s, hs⟩ (1 : ℝ) : ShiftJet m A0 Bfx)).contDiff.comp_contDiffOn
              (hFx_fd.comp (hsec_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦
                ⟨hV'_sub hz, hWu'_sub huseq_mem⟩) fun z hz ↦
                  (hsec_prop z (hV'_sub hz) useq (hWu'_sub huseq_mem)).1)
        have hstep_single :
            stepFx (Pi.single idxB (1 : ℝ)) = Pi.single ⟨j, s, hs⟩ (1 : ℝ) := by
          ext ⟨i, r, hr⟩
          simp only [stepFx, ContinuousLinearMap.comp_apply, shiftJetStep_apply,
            shiftJetProj_apply, Pi.single_apply, idxB]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2
            have hi : i = j := congrArg Sigma.fst h1; subst hi
            have hrs : r = s := by
              have h2 : r + 1 = s + 1 := congrArg (fun x : ShiftIndex m A0 B0 ↦ x.2.1) h1; omega
            subst hrs; rfl
          · exfalso; apply h1
            have hi : i = j := congrArg Sigma.fst h2; subst hi
            have hrs : r = s := congrArg (fun x : ShiftIndex m A0 Bfx ↦ x.2.1) h2
            subst hrs; rfl
          · rfl
        have hv_fderiv : ∀ p ∈ U', fderiv ℝ E.f.uncurry p (v p) = wvf (E.f p.1 p.2) := by
          intro p hp
          have hp_cond := hU'_sub_cond hp; have hw_flat := hwMap_flat hp
          have hw_step : stepFx (wMap p) ∈ F.fxNbhd := by
            dsimp only [wMap]; rw [hcomb_step]
            exact (hsec_prop (E.f p.1 p.2) (hV'_sub hp_cond.2.2.1.1) useq (hWu'_sub huseq_mem)).1
          have hev_eq : (fun w ↦ E.f.uncurry (F.Fx (projFx w), F.Fu w)) =ᶠ[𝓝 (wMap p)]
              (fun w ↦ F.Fx (stepFx w)) := by
            filter_upwards [(F.isOpen_flatNbhd.inter
              (F.isOpen_fxNbhd.preimage stepFx.continuous)).mem_nhds ⟨hw_flat, hw_step⟩]
              with w ⟨hw1, hw2⟩
            exact (flatRep_f_Fx_Fu_eq F w hw1 hw2).2.symm
          have hHp : (F.Fx (projFx (wMap p)), F.Fu (wMap p)) = p := hp_cond.2.2.2.1
          have hf_d : DifferentiableAt ℝ E.f.uncurry (F.Fx (projFx (wMap p)), F.Fu (wMap p)) := by
            rw [hHp]; exact (E.contDiffOn_f.contDiffAt
              (E.isOpen_domain.mem_nhds (hU_sub hp_cond.1))).differentiableAt (by simp)
          have hFu_d := (F.contDiffOn_Fu.contDiffAt
            (F.isOpen_flatNbhd.mem_nhds hw_flat)).differentiableAt (by simp)
          have hclm := ((hf_d.hasFDerivAt.comp (wMap p)
            ((((F.contDiffOn_Fx.contDiffAt (F.isOpen_fxNbhd.mem_nhds
                (F.flatNbhd_compat _ hw_flat).1)).differentiableAt (by simp)).hasFDerivAt.comp
                (wMap p) projFx.hasFDerivAt).prodMk
              hFu_d.hasFDerivAt)).congr_of_eventuallyEq hev_eq.symm).unique
            (((F.contDiffOn_Fx.contDiffAt
              (F.isOpen_fxNbhd.mem_nhds hw_step)).differentiableAt (by simp)).hasFDerivAt.comp
              (wMap p) stepFx.hasFDerivAt)
          have happ := DFunLike.congr_fun hclm (Pi.single idxB 1)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hHp,
            hstep_single] at happ
          rwa [show stepFx (wMap p) = trajSection (E.f p.1 p.2) useq from
            hcomb_step useq _ _] at happ
        have hv_proj : ProjectableVectorFieldOn U' V' E.f v :=
          (projectableVectorFieldOn_iff _ _ _ _).mpr
            ⟨hv_cd, wvf, hwvf_cd, fun p hp ↦ ⟨(hU'_sub_cond hp).2.2.1.1, hv_fderiv p hp⟩⟩
        have hv_mem : ∀ p ∈ U', v p ∈ seq.E k p := by
          intro p hp
          have hp_cond := hU'_sub_cond hp
          have hHp : (F.Fx (projFx (wMap p)), F.Fu (wMap p)) = p := hp_cond.2.2.2.1
          cases k with
          | zero =>
            have hproj0 : projFx (Pi.single idxB (1 : ℝ)) = 0 := by
              ext ⟨i, r, hr⟩
              simp only [projFx, shiftJetProj_apply, Pi.single_apply, Pi.zero_apply, idxB]
              split_ifs with heq_idx
              · exfalso
                have hi : i = j := congrArg Sigma.fst heq_idx; subst hi
                have hr_eq : r = s + 1 := congrArg (fun x : ShiftIndex m A0 B0 ↦ x.2.1) heq_idx
                have hle : r ≤ (R₂ i : ℤ) - 1 := hr.2; omega
              · rfl
            rw [hE0 p hp_cond.1, Submodule.mem_span_range_iff_exists_fun]
            exact ⟨(v p).2, Prod.ext (by simp [Prod.fst_sum, v, hproj0])
              (by ext i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])⟩
          | succ k' =>
            let idx' : ShiftIndex m A0 Bfx :=
              ⟨j, s + 1, ⟨by dsimp only [A0]; omega, by dsimp only [Bfx]; omega⟩⟩
            have hproj_single : projFx (Pi.single idxB (1 : ℝ)) = Pi.single idx' (1 : ℝ) := by
              ext ⟨i, r, hr⟩
              simp only [projFx, shiftJetProj_apply, Pi.single_apply, idxB, idx']
              split_ifs with h1 h2 h2
              · rfl
              · exfalso; apply h2
                have hi : i = j := congrArg Sigma.fst h1; subst hi
                have hr_eq : r = s + 1 := congrArg (fun x : ShiftIndex m A0 B0 ↦ x.2.1) h1
                subst hr_eq; rfl
              · exfalso; apply h1
                have hi : i = j := congrArg Sigma.fst h2; subst hi
                have hr_eq : r = s + 1 := congrArg (fun x : ShiftIndex m A0 Bfx ↦ x.2.1) h2
                subst hr_eq; rfl
              · rfl
            rw [(hstep_seq k').2.2.2.2 p hp_cond.1]
            have hmemΔ := (hWk_prop (projFx (wMap p)) hp_cond.2.2.2.2).2 idx'
              (by dsimp only [idx']; omega)
            have hHp1 : F.Fx (projFx (wMap p)) = p.1 := congrArg Prod.fst hHp
            rw [hHp1] at hmemΔ
            change fderiv ℝ F.Fx (projFx (wMap p)) (projFx (Pi.single idxB 1)) ∈
              seq.Δ (k' + 1) p.1
            rwa [hproj_single]
        have hv_D := (hstep_seq k).1.mem_of_projectable (fun p hp ↦ (hU'_sub_cond hp).1) hU'_open
          (fun z hz ↦ hV₁_sub_V (hV'_sub hz)) hV'_open hv_proj hv_mem hpstar_U'
        have hf_pstar : E.f pstar.1 pstar.2 = zstar := congrArg Prod.fst hGpstar
        have hpush : fderiv ℝ E.f.uncurry pstar (v pstar) ∈ seq.Δ (k + 1) zstar := by
          rw [← hf_pstar, (hstep_seq k).2.2.1 pstar hpstar_U]; exact Submodule.mem_map_of_mem hv_D
        rw [hv_fderiv pstar hpstar_U', hf_pstar] at hpush
        simpa [wvf, zstar, useq, hsec_ext w' hw'_Wext] using hpush
  obtain ⟨W_R, _, hy₀_WR, hWR_prop⟩ := hInd Rmax
  have hΔ_top : seq.Δ Rmax x₀ = ⊤ := le_antisymm le_top fun v _ ↦ by
    obtain ⟨w, hw⟩ := hFx_surj v
    rw [← hw, show w = ∑ idx : ShiftIndex m A0 Bfx, w idx • Pi.single idx (1 : ℝ) by
      ext idx; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    have hleR : R₂ idx.1 ≤ Rmax := Finset.le_sup (f := R₂) (Finset.mem_univ idx.1)
    have hidx0 : 0 ≤ idx.2.1 := by simpa [A0] using idx.2.2.1
    have hmem := (hWR_prop y₀_fx hy₀_WR).2 idx (by omega)
    rwa [hy₀_Fx] at hmem
  have hRmax_eq : Rmax = (Rmax - 1) + 1 := by omega
  have hdimΔ : seq.dimΔ Rmax = n := by
    have hsm := (hstep_seq (Rmax - 1)).2.1; rw [← hRmax_eq] at hsm
    have hfr := hsm.finrank_eq (hUV (x₀, u₀) h0_U).2
    rw [hΔ_top, finrank_top, Module.finrank_fin_fun] at hfr; exact hfr.symm
  have hdimE_Rmax : seq.dimE Rmax = n + m := by
    have hstep := (hstep_seq (Rmax - 1)).2.2.2.1; rw [← hRmax_eq] at hstep; rw [hstep, hdimΔ]
  have hle1 := hseq.dimE_le_of_stop h0_U hVf hkbar hstop Rmax
  have hle2 := hseq.dimE_le_add h0_U (kbar - 1)
  omega

/-- Sufficiency of the geometric rank criterion together with existence of a state-only
forward-flat output `y = \varphi(x)`: under constant-rank regularity of the Algorithm 1 sequence
`seq` around an equilibrium `(x₀, u₀)` stabilizing at `kbar ≥ 1` with `seq.dimE (kbar - 1) = n + m`
and constant rank of `ker(df_p) ⊓ E_k(p)` (equivalently `df_p(E_k(p))`) on `U` for all `k < kbar`,
the extended plant `E` admits a forward-flat representation (`Q₁ = 0, Q₂ = 0, R₁ = 0`) whose
flat-output map depends solely on the state `x`.

Citations:
- B. Kolar, M. Schöberl, and J. Diwold, "Differential–geometric decomposition of flat nonlinear
  discrete-time systems", *Automatica* 132, 109828, 2021, Theorem 12.
- B. Kolar, J. Diwold, and M. Schöberl, "Necessary and Sufficient Conditions for Difference
  Flatness", *IEEE Transactions on Automatic Control* 68(3), 1715–1721, 2023, Theorem 1. -/
theorem exists_state_forwardFlatRepresentation_of_algorithmSequence
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d)
    (hflat : seq.dimE (kbar - 1) = n + m) :
    ∃ (R₂ : Fin m → ℕ) (F : FlatRepresentation E x₀ u₀ 0 0 0 R₂)
      (φ_state : (Fin n → ℝ) → (Fin m → ℝ)),
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_state x :=
  PaperLib.Dynamics.DiscreteTime.exists_state_forwardFlatRepresentation_of_algorithmSequence_proved
    E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hker hflat

/-- Necessary and sufficient geometric criterion for forward-flatness: under constant-rank
regularity of the Algorithm 1 distribution sequence and of `ker(df_p) ⊓ E_k(p)` (`k < kbar`) around
an equilibrium `(x₀, u₀)`, `E` is forward-flat around `(x₀, u₀)` if and only if
`seq.dimE (kbar - 1) = n + m`. -/
theorem isForwardFlatAt_iff_dimE_eq
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d) :
    IsForwardFlatAt E x₀ u₀ ↔ seq.dimE (kbar - 1) = n + m := by
  refine ⟨dimE_eq_of_isForwardFlatAt E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop,
    fun hflat ↦ ?_⟩
  obtain ⟨R₂, F, _⟩ :=
    exists_state_forwardFlatRepresentation_of_algorithmSequence
      E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hker hflat
  rw [isForwardFlatAt_iff]
  exact ⟨0, R₂, ⟨F⟩⟩

/-! ### 2. Standard-Lean-Axioms Base Case: One-Step Pure Delay System -/

/-- `m`-dimensional one-step pure delay extended plant `x^+ = u`, `\zeta = x`, `y = x`. -/
@[expose]
noncomputable def delayExtendedPlant (m : ℕ) : ExtendedPlant m m where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  f _ u := u
  contDiffOn_f := contDiff_snd.contDiffOn
  rank_jacU x u _ := by
    have hmat : jacU (fun (_ : Fin m → ℝ) (u' : Fin m → ℝ) ↦ u') x u = 1 := by
      ext i j
      rw [jacU_apply_of_hasFDerivAt (hasFDerivAt_id u) i j]
      simp [Matrix.one_apply, Pi.single_apply]
    rw [hmat, Matrix.rank_one, Fintype.card_fin]
  rank_jacXU x u _ := by
    rw [rank_jacXU_eq_n_iff_surjective (differentiableAt_snd (𝕜 := ℝ))]
    intro v
    refine ⟨(0, v), ?_⟩
    change fderiv ℝ (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2) (x, u) (0, v) = v
    rw [hasFDerivAt_snd.fderiv]
    rfl
  codomain := Set.univ
  isOpen_codomain := isOpen_univ
  g x _ := x
  ψx _ v := v
  ψu z _ := z
  contDiffOn_g := contDiff_fst.contDiffOn
  contDiffOn_ψx := contDiff_snd.contDiffOn
  contDiffOn_ψu := contDiff_fst.contDiffOn
  maps_into _ _ _ := trivial
  inv_maps_into _ _ _ := trivial
  left_inv _ _ _ := ⟨rfl, rfl⟩
  right_inv _ _ _ := ⟨rfl, rfl⟩

/-- Continuous linear map extracting the `0`-th jet slice `w \mapsto (j \mapsto w_{j, 0})`. -/
@[expose]
def delayFxCLM (m : ℕ) :
    ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
      (fun _ ↦ ((1 : ℕ) : ℤ) - 1) →L[ℝ] (Fin m → ℝ) where
  toFun w j := w ⟨j, 0, by simp, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦
    continuous_apply (⟨j, 0, by simp, by simp⟩ :
      ShiftIndex m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1))

/-- Continuous linear map extracting the `1`-st jet slice `w \mapsto (j \mapsto w_{j, 1})`. -/
@[expose]
def delayFuCLM (m : ℕ) :
    ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
      (fun _ ↦ ((1 : ℕ) : ℤ)) →L[ℝ] (Fin m → ℝ) where
  toFun w j := w ⟨j, 1, by simp, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦
    continuous_apply (⟨j, 1, by simp, by simp⟩ :
      ShiftIndex m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ)))

/-- Canonical state-only forward-flat representation (`Q₁ = 0, Q₂ = 0, R₁ = 0`,
`R₂ = (1, ..., 1)`) of `delayExtendedPlant m` around any equilibrium `(c, c)` with `y = x`. -/
@[expose]
noncomputable def delayForwardFlatRep (m : ℕ) (c : Fin m → ℝ) :
    FlatRepresentation (delayExtendedPlant m) c c 0 0 0 (fun _ ↦ 1) where
  stateNbhd := Set.univ
  inputNbhd := Set.univ
  extNbhd := Set.univ
  fxNbhd := Set.univ
  flatNbhd := Set.univ
  isOpen_stateNbhd := isOpen_univ
  isOpen_inputNbhd := isOpen_univ
  isOpen_extNbhd := isOpen_univ
  isOpen_fxNbhd := isOpen_univ
  isOpen_flatNbhd := isOpen_univ
  x₀_mem_stateNbhd := trivial
  u₀_mem_inputNbhd := trivial
  g_mem_extNbhd := trivial
  nbhd_subset_domain _ _ := trivial
  φ _ x _ _ := x
  Fx := delayFxCLM m
  Fu := delayFuCLM m
  contDiffOn_φ :=
    ((contDiff_fst (𝕜 := ℝ)).comp ((contDiff_fst (𝕜 := ℝ)).comp contDiff_snd)).contDiffOn
  contDiffOn_Fx := (delayFxCLM m).contDiff.contDiffOn
  contDiffOn_Fu := (delayFuCLM m).contDiff.contDiffOn
  flatNbhd_compat _ _ := ⟨trivial, trivial⟩
  Fx_mem_stateNbhd _ _ := trivial
  eq_consistent := by
    dsimp only
    rw [shiftJetProj_trajJet]
    exact ⟨trivial, by ext j; simp [delayFxCLM], by ext j; simp [delayFuCLM]⟩
  traj_to_flat_Fx t₀ x u ζ htraj hx₀ _ := by
    refine ⟨trivial, ?_⟩
    ext j
    simp [delayFxCLM]
  traj_to_flat t₀ x u ζ htraj _ := by
    rw [isExtendedTrajectoryOn_iff] at htraj
    refine ⟨trivial, by ext j; simp [delayFxCLM], ?_⟩
    have hstep := (htraj t₀ (by omega) (by omega)).2.1
    ext j
    simpa [delayExtendedPlant, delayFuCLM] using congrFun hstep j
  flat_to_step t₀ y _ _ := by
    refine ⟨trivial, ?_, trivial, trivial, trivial⟩
    ext j
    simp [delayExtendedPlant, delayFxCLM, delayFuCLM]
  flat_to_output t₀ y _ := by
    ext j
    simp [delayFxCLM]

@[simp]
theorem delayExtendedPlant_f (m : ℕ) (x u : Fin m → ℝ) : (delayExtendedPlant m).f x u = u := rfl

@[simp]
theorem delayExtendedPlant_g (m : ℕ) (x u : Fin m → ℝ) : (delayExtendedPlant m).g x u = x := rfl

@[simp]
theorem delayExtendedPlant_ψx (m : ℕ) (z v : Fin m → ℝ) : (delayExtendedPlant m).ψx z v = v := rfl

@[simp]
theorem delayExtendedPlant_ψu (m : ℕ) (z v : Fin m → ℝ) : (delayExtendedPlant m).ψu z v = z := rfl

@[simp]
theorem delayExtendedPlant_domain (m : ℕ) : (delayExtendedPlant m).domain = Set.univ := rfl

@[simp]
theorem delayExtendedPlant_codomain (m : ℕ) : (delayExtendedPlant m).codomain = Set.univ := rfl

@[simp]
theorem delayFxCLM_apply (m : ℕ)
    (w : ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1)) (j : Fin m) :
    delayFxCLM m w j = w ⟨j, 0, by simp, by simp⟩ := rfl

@[simp]
theorem delayFuCLM_apply (m : ℕ)
    (w : ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ))) (j : Fin m) :
    delayFuCLM m w j = w ⟨j, 1, by simp, by simp⟩ := rfl

@[simp]
theorem delayForwardFlatRep_Fx (m : ℕ) (c : Fin m → ℝ) :
    (delayForwardFlatRep m c).Fx = delayFxCLM m := rfl

@[simp]
theorem delayForwardFlatRep_Fu (m : ℕ) (c : Fin m → ℝ) :
    (delayForwardFlatRep m c).Fu = delayFuCLM m := rfl

@[simp]
theorem delayForwardFlatRep_φ (m : ℕ) (c : Fin m → ℝ) :
    (delayForwardFlatRep m c).φ = fun _ x _ _ ↦ x := rfl

@[simp]
theorem delayForwardFlatRep_fxNbhd (m : ℕ) (c : Fin m → ℝ) :
    (delayForwardFlatRep m c).fxNbhd = Set.univ := rfl

@[simp]
theorem delayForwardFlatRep_flatNbhd (m : ℕ) (c : Fin m → ℝ) :
    (delayForwardFlatRep m c).flatNbhd = Set.univ := rfl

private def delayE0 (m : ℕ) : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)) :=
  Submodule.span ℝ (Set.range (fun j : Fin m ↦ ((0 : Fin m → ℝ), Pi.single j 1)))

/-- Algorithm 1 distribution sequence for the pure delay plant `x^+ = u`. -/
def delaySeq (m : ℕ) : AlgorithmStep m m where
  E k _ := match k with | 0 => delayE0 m | _ + 1 => ⊤
  D k _ := match k with | 0 => delayE0 m | _ + 1 => ⊤
  Δ k _ := match k with | 0 => ⊥ | _ + 1 => ⊤
  dimE k := match k with | 0 => m | _ + 1 => m + m
  dimD k := match k with | 0 => m | _ + 1 => m + m
  dimΔ k := match k with | 0 => 0 | _ + 1 => m

/-- Unconditional verification of `AlgorithmSequenceOn` for `delaySeq m`. -/
theorem delaySeq_valid (m : ℕ) :
    AlgorithmSequenceOn Set.univ Set.univ (delayExtendedPlant m).f (delaySeq m) := by
  rw [algorithmSequenceOn_iff]
  refine ⟨isOpen_univ, isOpen_univ, fun _ _ ↦ ⟨trivial, trivial⟩, rfl,
    fun _ _ ↦ rfl, ?_⟩
  have hsmoothTop :
      IsSmoothDistributionOn Set.univ (fun _ ↦ (⊤ : Submodule ℝ (Fin m → ℝ))) m := by
    rw [isSmoothDistributionOn_iff]
    refine ⟨isOpen_univ, fun j _ ↦ Pi.single j 1, fun _ ↦ contDiffOn_const, fun _ _ ↦
      ⟨Pi.linearIndependent_single_one (Fin m) ℝ, le_antisymm (fun x _ ↦ ?_) le_top⟩⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, by ext i; simp [Finset.sum_apply, Pi.single_apply]⟩
  have hf_fderiv : ∀ p : (Fin m → ℝ) × (Fin m → ℝ),
      fderiv ℝ (delayExtendedPlant m).f.uncurry p =
        ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ) :=
    fun _ ↦ hasFDerivAt_snd.fderiv
  intro k; cases k with
  | zero =>
    rw [isLargestProjectableSubdistOn_iff, projectableDistributionOn_iff]
    refine ⟨⟨⟨isOpen_univ, isOpen_univ, fun j _ ↦ ((0 : Fin m → ℝ), Pi.single j 1),
        fun j ↦ (projectableVectorFieldOn_iff _ _ _ _).mpr ⟨contDiffOn_const,
          fun _ ↦ Pi.single j 1, contDiffOn_const,
          fun p _ ↦ ⟨trivial, by rw [hf_fderiv]; rfl⟩⟩,
        fun _ _ ↦ ⟨(Pi.linearIndependent_single_one (Fin m) ℝ).map'
          (LinearMap.inr ℝ (Fin m → ℝ) (Fin m → ℝ)) (by ext p; simp), rfl⟩⟩,
        fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothTop, fun p _ ↦ ?_, rfl, fun _ _ ↦ le_antisymm le_top (fun _ _ ↦ trivial)⟩
    rw [hf_fderiv]; change (⊤ : Submodule ℝ (Fin m → ℝ)) = Submodule.map _ (delayE0 m)
    refine le_antisymm (fun w _ ↦ ?_) le_top
    rw [delayE0, Submodule.map_span]
    have hrange : (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ) :
        ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ)) ''
          (Set.range (fun j : Fin m ↦ ((0 : Fin m → ℝ), Pi.single j (1 : ℝ)))) =
        Set.range (fun j : Fin m ↦ Pi.single j (1 : ℝ)) := by ext v; simp
    rw [hrange, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨w, by ext i; simp [Finset.sum_apply, Pi.single_apply]⟩
  | succ k =>
    have hprojTop : ProjectableDistributionOn Set.univ Set.univ (delayExtendedPlant m).f
        (fun _ ↦ (⊤ : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))) (m + m) := by
      rw [projectableDistributionOn_iff]
      let v : Fin (m + m) → (Fin m → ℝ) × (Fin m → ℝ) →
          (Fin m → ℝ) × (Fin m → ℝ) :=
        Fin.addCases (fun i _ ↦ (Pi.single i 1, 0)) (fun j _ ↦ (0, Pi.single j 1))
      refine ⟨isOpen_univ, isOpen_univ, v, fun idx ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · rw [projectableVectorFieldOn_iff, show v (Fin.castAdd m i) =
              fun _ ↦ (Pi.single i (1 : ℝ), (0 : Fin m → ℝ)) by ext p r <;> simp [v]]
          exact ⟨contDiffOn_const, fun _ ↦ 0, contDiffOn_const,
            fun p _ ↦ ⟨trivial, by rw [hf_fderiv]; rfl⟩⟩
        · rw [projectableVectorFieldOn_iff, show v (Fin.natAdd m j) =
              fun _ ↦ ((0 : Fin m → ℝ), Pi.single j (1 : ℝ)) from @Fin.addCases_right m m
                (fun _ ↦ (Fin m → ℝ) × (Fin m → ℝ) → _)
                (fun i _ ↦ (Pi.single i (1 : ℝ), (0 : Fin m → ℝ)))
                (fun j _ ↦ ((0 : Fin m → ℝ), Pi.single j (1 : ℝ))) j]
          exact ⟨contDiffOn_const, fun _ ↦ Pi.single j 1, contDiffOn_const,
            fun p _ ↦ ⟨trivial, by rw [hf_fderiv]; rfl⟩⟩
      · rw [Fintype.linearIndependent_iff]; intro c hc
        have hfst : ∑ i : Fin m, c (Fin.castAdd m i) • Pi.single i (1 : ℝ) = 0 := by
          ext r; simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.fst_sum] using
            congrFun (congrArg Prod.fst hc) r
        have hsnd : ∑ j : Fin m, c (Fin.natAdd m j) • Pi.single j (1 : ℝ) = 0 := by
          ext r; simpa [v, Fin.sum_univ_add, Fin.addCases, Prod.snd_sum] using
            congrFun (congrArg Prod.snd hc) r
        exact Fin.addCases
          (Fintype.linearIndependent_iff.mp (Pi.linearIndependent_single_one (Fin m) ℝ) _ hfst)
          (Fintype.linearIndependent_iff.mp (Pi.linearIndependent_single_one (Fin m) ℝ) _ hsnd)
      · refine le_antisymm (fun ⟨dx, du⟩ _ ↦ ?_) le_top
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨Fin.addCases dx du, Prod.ext
          (by ext r; simp [v, Fin.sum_univ_add, Fin.addCases, Prod.fst_sum, Finset.sum_apply,
                Pi.single_apply])
          (by ext r; simp [v, Fin.sum_univ_add, Fin.addCases, Prod.snd_sum, Finset.sum_apply,
                Pi.single_apply])⟩
    rw [isLargestProjectableSubdistOn_iff]
    refine ⟨⟨hprojTop, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothTop, fun p _ ↦ ?_, rfl, fun _ _ ↦ by simp [delaySeq]⟩
    rw [hf_fderiv]
    exact le_antisymm (fun w _ ↦ Submodule.mem_map.mpr ⟨(0, w), trivial, rfl⟩) le_top

/-- **Base case (unconditional, standard Lean axioms)**: for any `m` and equilibrium `(c, c)`,
`delayExtendedPlant m` satisfies `AlgorithmSequenceOn` stabilizing at `kbar = 2` with
`dimE 1 = m + m`, and is unconditionally forward-flat with a state-only flat output `y = x`. -/
theorem delayExtendedPlant_base_case (m : ℕ) (c : Fin m → ℝ) :
    IsEquilibrium (delayExtendedPlant m).toDiscretePlant c c ∧
    AlgorithmSequenceOn Set.univ Set.univ (delayExtendedPlant m).f (delaySeq m) ∧
    (delaySeq m).dimE 2 = (delaySeq m).dimE 1 ∧
    (delaySeq m).dimE 1 = m + m ∧
    (∀ z : Fin m → ℝ, ∃ p ∈ (Set.univ : Set ((Fin m → ℝ) × (Fin m → ℝ))),
      (delayExtendedPlant m).f p.1 p.2 = z) ∧
    IsForwardFlatAt (delayExtendedPlant m) c c := by
  rw [isEquilibrium_iff, isForwardFlatAt_iff]
  exact ⟨⟨trivial, rfl⟩, delaySeq_valid m, rfl, rfl, fun z ↦ ⟨(0, z), trivial, rfl⟩,
    ⟨0, fun _ ↦ 1, ⟨delayForwardFlatRep m c⟩⟩⟩

/-! ### 3. Unconditional Sharpness Counterexamples (Standard Lean Axioms) -/

/-- Any non-equilibrium point cannot admit a forward-flat representation (`FlatRepresentation`
forces equilibrium). -/
theorem not_isForwardFlatAt_of_not_isEquilibrium {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (hne : ¬ IsEquilibrium E.toDiscretePlant x₀ u₀) :
    ¬ IsForwardFlatAt E x₀ u₀ := by
  rw [isForwardFlatAt_iff]
  rintro ⟨Q₂, R₂, ⟨F⟩⟩
  exact hne F.isEquilibrium

/-- **Hypothesis-sharpness counterexample (dropping `IsEquilibrium`)**: at the non-equilibrium
point `(0, 1)` of `delayExtendedPlant 1`, `AlgorithmSequenceOn` holds with `dimE 1 = 1 + 1`,
yet `¬ IsForwardFlatAt (delayExtendedPlant 1) 0 1`. -/
theorem delayExtendedPlant_nonEq_not_isForwardFlatAt :
    AlgorithmSequenceOn Set.univ Set.univ (delayExtendedPlant 1).f (delaySeq 1) ∧
    (delaySeq 1).dimE 2 = (delaySeq 1).dimE 1 ∧
    (delaySeq 1).dimE 1 = 1 + 1 ∧
    ¬ IsForwardFlatAt (delayExtendedPlant 1) 0 (fun _ ↦ 1) :=
  ⟨delaySeq_valid 1, rfl, rfl,
    not_isForwardFlatAt_of_not_isEquilibrium fun heq ↦ by
      rw [isEquilibrium_iff] at heq
      have h0 : ((0 : Fin 1 → ℝ)) 0 = ((fun _ : Fin 1 ↦ (1 : ℝ)) 0) :=
        congrFun heq.2.symm 0
      norm_num at h0⟩

/-- Decoupled `2`-state `1`-input extended plant `x¹^+ = x¹, x²^+ = u`, `\zeta = x²`. -/
noncomputable def decoupledExtendedPlant : ExtendedPlant 2 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  f x u := ![x 0, u 0]
  contDiffOn_f := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
    · exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
  rank_jacU x u _ := by
    let p := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
    have hf : HasFDerivAt (fun u' : Fin 1 → ℝ ↦ ![x 0, u' 0])
        (ContinuousLinearMap.pi ![0, p]) u := hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact hasFDerivAt_const (𝕜 := ℝ) (x 0) u; exact p.hasFDerivAt]
    rw [rank_jacU_eq_m_iff_injective hf.differentiableAt, hf.fderiv]
    intro u₁ u₂ h; ext j; fin_cases j; simpa [p] using congrFun h 1
  rank_jacXU x u _ := by
    let p0 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
    let p1 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
    have hf : HasFDerivAt
        (Function.uncurry (fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![x 0, u 0]))
        (ContinuousLinearMap.pi ![p0, p1]) (x, u) := hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact p0.hasFDerivAt; exact p1.hasFDerivAt]
    rw [rank_jacXU_eq_n_iff_surjective hf.differentiableAt, hf.fderiv]
    exact fun w ↦ ⟨(![w 0, 0], ![w 1]), by ext i; fin_cases i <;> simp [p0, p1]⟩
  codomain := Set.univ
  isOpen_codomain := isOpen_univ
  g x _ := ![x 1]
  ψx z v := ![z 0, v 0]
  ψu z _ := ![z 1]
  contDiffOn_g := contDiffOn_pi.mpr fun j ↦ by
    fin_cases j
    exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
  contDiffOn_ψx := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
    · exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
  contDiffOn_ψu := contDiffOn_pi.mpr fun j ↦ by
    fin_cases j
    exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff.contDiffOn
  maps_into _ _ _ := trivial
  inv_maps_into _ _ _ := trivial
  left_inv _ _ _ := ⟨by ext i; fin_cases i <;> rfl, by ext j; fin_cases j; rfl⟩
  right_inv _ _ _ := ⟨by ext i; fin_cases i <;> rfl, by ext j; fin_cases j; rfl⟩

private def decoupledE0 : Submodule ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  Submodule.span ℝ (Set.range (fun j : Fin 1 ↦ ((0 : Fin 2 → ℝ), Pi.single j 1)))

private def decoupledE1 : Submodule ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  Submodule.span ℝ (Set.range
    ![((0 : Fin 2 → ℝ), Pi.single 0 1), (Pi.single (1 : Fin 2) 1, (0 : Fin 1 → ℝ))])

private def decoupledΔ1 : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ {Pi.single (1 : Fin 2) 1}

/-- Algorithm 1 distribution sequence for `decoupledExtendedPlant`, stabilizing at `dimE = 2`. -/
def decoupledSeq : AlgorithmStep 2 1 where
  E k _ := match k with | 0 => decoupledE0 | _ + 1 => decoupledE1
  D k _ := match k with | 0 => decoupledE0 | _ + 1 => decoupledE1
  Δ k _ := match k with | 0 => ⊥ | _ + 1 => decoupledΔ1
  dimE k := match k with | 0 => 1 | _ + 1 => 2
  dimD k := match k with | 0 => 1 | _ + 1 => 2
  dimΔ k := match k with | 0 => 0 | _ + 1 => 1

/-- Unconditional verification of `AlgorithmSequenceOn` for `decoupledSeq`. -/
theorem decoupledSeq_valid :
    AlgorithmSequenceOn Set.univ Set.univ decoupledExtendedPlant.f decoupledSeq := by
  rw [algorithmSequenceOn_iff]
  let p0 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  let p1 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  have hf_fderiv : ∀ p : (Fin 2 → ℝ) × (Fin 1 → ℝ),
      fderiv ℝ decoupledExtendedPlant.f.uncurry p = ContinuousLinearMap.pi ![p0, p1] := fun p ↦
    (hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact p0.hasFDerivAt; exact p1.hasFDerivAt]).fderiv
  have hsmoothΔ : IsSmoothDistributionOn Set.univ (fun _ ↦ decoupledΔ1) 1 := by
    rw [isSmoothDistributionOn_iff]
    refine ⟨isOpen_univ, fun _ _ ↦ Pi.single 1 1, fun _ ↦ contDiffOn_const, fun _ _ ↦
      ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_, by simp [decoupledΔ1]⟩⟩
    have h1 := congrFun hc 1
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h1
    exact Subsingleton.elim i 0 ▸ h1
  have hcomap : ∀ _ : (Fin 2 → ℝ) × (Fin 1 → ℝ), decoupledE1 = Submodule.comap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ) : _ →ₗ[ℝ] _)
        decoupledΔ1 := by
    intro _
    refine le_antisymm (by
      rw [decoupledE1, Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      fin_cases idx <;> simp [decoupledΔ1]) ?_
    rintro ⟨dx, du⟩ hmem
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_fst'] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [decoupledE1, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨![du 0, c], Prod.ext (by ext i; fin_cases i <;> simp [Fin.sum_univ_two, ← hc])
      (by ext j; fin_cases j; simp [Fin.sum_univ_two])⟩
  refine ⟨isOpen_univ, isOpen_univ, fun _ _ ↦ ⟨trivial, trivial⟩, rfl,
    fun _ _ ↦ rfl, ?_⟩
  intro k; cases k with
  | zero =>
    dsimp only [decoupledSeq]
    rw [isLargestProjectableSubdistOn_iff, projectableDistributionOn_iff]
    refine ⟨⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ ((0 : Fin 2 → ℝ), Pi.single 0 1),
        fun _ ↦ (projectableVectorFieldOn_iff _ _ _ _).mpr ⟨contDiffOn_const,
          fun _ ↦ Pi.single 1 1, contDiffOn_const, fun p _ ↦ ⟨trivial, by
            rw [hf_fderiv]; ext i; fin_cases i <;> simp [p0, p1]⟩⟩,
        fun _ _ ↦ ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
          have hsnd := congrFun (congrArg Prod.snd hc) 0
          rw [Finset.sum_eq_single i (fun b _ hb ↦ absurd (Subsingleton.elim b i) hb)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hsnd; simpa using hsnd,
          by rw [decoupledE0]; simp [Set.range_unique]⟩⟩,
        fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothΔ, fun p _ ↦ ?_, rfl, fun p _ ↦ hcomap p⟩
    rw [hf_fderiv, decoupledΔ1, decoupledE0, Submodule.map_span, Set.range_unique,
      Set.image_singleton]
    congr 2; symm; ext i; fin_cases i <;> simp [p0, p1]
  | succ k =>
    have hprojE1 : ProjectableDistributionOn Set.univ Set.univ decoupledExtendedPlant.f
        (fun _ ↦ decoupledE1) 2 := by
      rw [projectableDistributionOn_iff]
      let v : Fin 2 → (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
        ![fun _ ↦ ((0 : Fin 2 → ℝ), Pi.single 0 1),
          fun _ ↦ (Pi.single (1 : Fin 2) 1, (0 : Fin 1 → ℝ))]
      refine ⟨isOpen_univ, isOpen_univ, v, fun idx ↦ ?_,
        fun _ _ ↦ ⟨?_, by simp [decoupledE1, v]⟩⟩
      · fin_cases idx
        · exact (projectableVectorFieldOn_iff _ _ _ _).mpr ⟨contDiffOn_const,
            fun _ ↦ Pi.single 1 1, contDiffOn_const, fun p _ ↦ ⟨trivial, by
              rw [hf_fderiv]; ext i; fin_cases i <;> simp [v, p0, p1]⟩⟩
        · exact (projectableVectorFieldOn_iff _ _ _ _).mpr ⟨contDiffOn_const, fun _ ↦ 0,
            contDiffOn_const, fun p _ ↦ ⟨trivial, by
              rw [hf_fderiv]; ext i; fin_cases i <;> simp [v, p0, p1]⟩⟩
      · rw [Fintype.linearIndependent_iff]; intro c hc
        have hdu : c 0 = 0 := by simpa [v, Fin.sum_univ_two] using congrFun (congrArg Prod.snd hc) 0
        have hdx : c 1 = 0 := by simpa [v, Fin.sum_univ_two] using congrFun (congrArg Prod.fst hc) 1
        intro i; fin_cases i <;> assumption
    rw [isLargestProjectableSubdistOn_iff]
    refine ⟨⟨hprojE1, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothΔ, fun p _ ↦ ?_, rfl, fun p _ ↦ hcomap p⟩
    rw [hf_fderiv]; change decoupledΔ1 = Submodule.map _ decoupledE1
    rw [decoupledΔ1, decoupledE1]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_map]
      exact ⟨((0 : Fin 2 → ℝ), Pi.single 0 1), Submodule.subset_span ⟨0, rfl⟩,
        by ext i; fin_cases i <;> simp [p0, p1]⟩
    · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
      fin_cases idx
      · exact Submodule.mem_span_singleton.mpr ⟨1, by ext i; fin_cases i <;> simp [p0, p1]⟩
      · exact Submodule.mem_span_singleton.mpr ⟨0, by ext i; fin_cases i <;> simp [p0, p1]⟩

private theorem decoupledExtendedPlant_not_isFlatAt_aux :
    ¬ IsFlatAt decoupledExtendedPlant 0 0 := by
  rw [isFlatAt_iff]; rintro ⟨Q₁, Q₂, R₁, R₂, ⟨F⟩⟩
  let A : Fin 1 → ℤ := fun j ↦ -(R₁ j : ℤ)
  let B : Fin 1 → ℤ := fun j ↦ (R₂ j : ℤ)
  let Bfx : Fin 1 → ℤ := fun j ↦ (R₂ j : ℤ) - 1
  let y₀ := F.eqOutput; let y₀_jet := trajJet (fun _ ↦ y₀) A B 0
  have hg0 : decoupledExtendedPlant.g 0 0 = 0 := by ext j; fin_cases j; rfl
  have hy₀_mem : y₀_jet ∈ F.flatNbhd := by
    simpa [y₀_jet, y₀, FlatRepresentation.eqOutput_def, hg0] using F.eq_consistent.1
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp F.isOpen_flatNbhd y₀_jet hy₀_mem
  let x_pt (c : ℝ) (i : Fin 2) : ℝ := if i = 0 then c else 0
  have hx_pt_zero : x_pt 0 = 0 := by ext i; fin_cases i <;> rfl
  have hx_pt_cont : Continuous x_pt :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
  let ζ₀_jet :=
    trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0
  let u₀_jet := trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0
  let Φ (c : ℝ) : Fin 1 → ℝ := F.φ ζ₀_jet (x_pt c) 0 u₀_jet
  have hΦ0 : Φ 0 = y₀ := by
    change F.φ ζ₀_jet (x_pt 0) 0 u₀_jet = F.eqOutput
    rw [FlatRepresentation.eqOutput_def, hx_pt_zero, hg0]
  have hpt0 : (ζ₀_jet, ((0 : Fin 2 → ℝ), (0 : Fin 1 → ℝ)), u₀_jet) ∈
      (jetCylinder F.extNbhd) ×ˢ (F.stateNbhd ×ˢ F.inputNbhd) ×ˢ (jetCylinder F.inputNbhd) :=
    ⟨trajJet_mem_jetCylinder (fun _ ↦ by simpa [hg0] using F.g_mem_extNbhd) 0,
     ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩,
     trajJet_mem_jetCylinder (fun _ ↦ F.u₀_mem_inputNbhd) 0⟩
  have hopen_prod : IsOpen
      ((jetCylinder (A := fun j ↦ -(Q₁ j : ℤ)) (B := fun _ ↦ -1) F.extNbhd) ×ˢ
        (F.stateNbhd ×ˢ F.inputNbhd) ×ˢ
        (jetCylinder (A := fun _ ↦ 1) (B := fun j ↦ (Q₂ j : ℤ)) F.inputNbhd)) :=
    (isOpen_jetCylinder F.isOpen_extNbhd).prod
      ((F.isOpen_stateNbhd.prod F.isOpen_inputNbhd).prod (isOpen_jetCylinder F.isOpen_inputNbhd))
  let ψ : ShiftJet 1 (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) ×
      ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ×
      ShiftJet 1 (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) → Fin 1 → ℝ :=
    fun p ↦ F.φ p.1 p.2.1.1 p.2.1.2 p.2.2
  have hψ_cont : ContinuousAt ψ
      (ζ₀_jet, ((0 : Fin 2 → ℝ), (0 : Fin 1 → ℝ)), u₀_jet) :=
    F.contDiffOn_φ.continuousOn.continuousAt (hopen_prod.mem_nhds hpt0)
  let g_arg : ℝ → ShiftJet 1 (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) ×
      ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ×
      ShiftJet 1 (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) :=
    fun c ↦ (ζ₀_jet, (x_pt c, (0 : Fin 1 → ℝ)), u₀_jet)
  have hΦ_cont : ContinuousAt Φ 0 := by
    change ContinuousAt (ψ ∘ g_arg) 0
    exact ContinuousAt.comp
      (by rw [show g_arg 0 = (ζ₀_jet, ((0 : Fin 2 → ℝ), (0 : Fin 1 → ℝ)), u₀_jet) by
            simp [g_arg, hx_pt_zero]]; exact hψ_cont)
      (continuous_const.prodMk ((hx_pt_cont.prodMk continuous_const).prodMk
        continuous_const)).continuousAt
  have hx_nhds : ∀ᶠ c : ℝ in 𝓝 0, x_pt c ∈ F.stateNbhd :=
    hx_pt_cont.continuousAt.preimage_mem_nhds
      (by simpa [hx_pt_zero] using F.isOpen_stateNbhd.mem_nhds F.x₀_mem_stateNbhd)
  have hΦ_nhds : ∀ᶠ c : ℝ in 𝓝 0, Φ c ∈ Metric.ball y₀ δ :=
    hΦ_cont.preimage_mem_nhds
      (by simpa [hΦ0] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hx_nhds.and hΦ_nhds)
  let c : ℝ := ε / 2
  have hc_pos : 0 < c := half_pos hε_pos
  obtain ⟨hc_state, hc_flat⟩ := hε (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; exact half_lt_self hε_pos)
  have htraj_c : IsExtendedTrajectory decoupledExtendedPlant
      (fun _ ↦ x_pt c) (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isExtendedTrajectory_iff _ _ _ _).mpr fun _ ↦ ⟨trivial,
      by ext i; fin_cases i <;> simp [decoupledExtendedPlant, x_pt],
      by ext j; fin_cases j; simp [decoupledExtendedPlant, x_pt]⟩
  have hflat_c := F.traj_to_flat_biinfinite (fun _ ↦ x_pt c) (fun _ ↦ 0) (fun _ ↦ 0) htraj_c
    fun _ ↦ ⟨hc_state, F.u₀_mem_inputNbhd, by simpa [hg0] using F.g_mem_extNbhd⟩
  have hyc_eq : (fun t : ℤ ↦ F.φ (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t)
      (x_pt c) 0 (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t)) = fun _ ↦ Φ c := by
    ext t j; change F.φ (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t) (x_pt c) 0
      (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t) j = F.φ ζ₀_jet (x_pt c) 0 u₀_jet j
    rw [trajJet_const_eq _ _ _ t 0, trajJet_const_eq _ _ _ t 0]
  have hFx_c : F.Fx (trajJet (fun _ ↦ Φ c) A Bfx 0) = x_pt c := by
    have h0 := (hflat_c 0).2.1; change F.Fx (trajJet (fun t ↦ F.φ
      (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t) (x_pt c) 0
      (trajJet (fun _ ↦ (0 : Fin 1 → ℝ)) _ _ t)) A Bfx 0) = x_pt c at h0
    rwa [hyc_eq] at h0
  have hFx_0 : F.Fx (trajJet (fun _ ↦ y₀) A Bfx 0) = 0 := by
    rw [← shiftJetProj_trajJet (fun _ ↦ y₀) (A := A) (B := B) (A' := A) (B' := Bfx)
      (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B, Bfx]; omega) 0]
    simpa [y₀, FlatRepresentation.eqOutput_def, hg0] using F.eq_consistent.2.1
  let y (t : ℤ) : Fin 1 → ℝ := if t ≤ 0 then Φ c else y₀
  have hy_all : ∀ t : ℤ, trajJet y A B t ∈ F.flatNbhd := fun t ↦ hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro idx
    simp only [trajJet_apply, y₀_jet, y]; split_ifs
    · exact (dist_pi_lt_iff hδ_pos).mp hc_flat idx.1
    · simpa using hδ_pos
  have hinv := (isExtendedTrajectory_iff _ _ _ _).mp (F.flat_to_traj_biinfinite y hy_all).1
  let x_traj (t : ℤ) : Fin 2 → ℝ := F.Fx (trajJet y A Bfx t)
  have hstep0 : ∀ t : ℤ, x_traj (t + 1) 0 = x_traj t 0 := fun t ↦ by
    simpa [x_traj, decoupledExtendedPlant] using congrFun (hinv t).2.1 0
  have hconst_n : ∀ (t : ℤ) (k : ℕ), x_traj (t + k) 0 = x_traj t 0 := fun t k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [show t + ((k + 1 : ℕ) : ℤ) = (t + (k : ℤ)) + 1 by omega, hstep0, ih]
  let M : ℕ := R₁ 0 + R₂ 0 + 2
  have hneg : trajJet y A Bfx (-(M : ℤ)) = trajJet (fun _ ↦ Φ c) A Bfx 0 := by
    ext ⟨j, s, hs⟩; obtain rfl := Subsingleton.elim j 0
    have hle : (-(M : ℤ)) + s ≤ 0 := by
      have h1 := hs.1; have h2 := hs.2; dsimp only [A, Bfx, M] at h1 h2 ⊢; omega
    simp [trajJet_apply, y, hle]
  have hpos : trajJet y A Bfx (M : ℤ) = trajJet (fun _ ↦ y₀) A Bfx 0 := by
    ext ⟨j, s, hs⟩; obtain rfl := Subsingleton.elim j 0
    have hgt : ¬ ((M : ℤ) + s ≤ 0) := by
      have h1 := hs.1; have h2 := hs.2; dsimp only [A, Bfx, M] at h1 h2 ⊢; omega
    simp [trajJet_apply, y, hgt]
  have hM_eq : x_traj (M : ℤ) 0 = x_traj (-(M : ℤ)) 0 := by
    have h := hconst_n (-(M : ℤ)) (2 * M)
    rwa [show (-(M : ℤ)) + ((2 * M : ℕ) : ℤ) = (M : ℤ) by omega] at h
  have hxM : x_traj (M : ℤ) 0 = 0 := by change F.Fx _ 0 = 0; rw [hpos, hFx_0]; rfl
  have hxNeg : x_traj (-(M : ℤ)) 0 = c := by change F.Fx _ 0 = c; rw [hneg, hFx_c]; rfl
  rw [hxM, hxNeg] at hM_eq; linarith

/-- **Hypothesis-sharpness counterexample (dropping `dimE = n + m`)**: the decoupled system
`x¹^+ = x¹, x²^+ = u` has equilibrium `(0, 0)` and valid Algorithm 1 sequence stabilizing at
`dimE 2 = dimE 1 = 2 < 3 =
  n + m`, and is unconditionally NOT flat (nor forward-flat) at `(0, 0)`. -/
theorem decoupledExtendedPlant_not_isFlatAt :
    IsEquilibrium decoupledExtendedPlant.toDiscretePlant 0 0 ∧
    AlgorithmSequenceOn Set.univ Set.univ decoupledExtendedPlant.f decoupledSeq ∧
    decoupledSeq.dimE 2 = decoupledSeq.dimE 1 ∧
    decoupledSeq.dimE 1 < 2 + 1 ∧
    ¬ IsFlatAt decoupledExtendedPlant 0 0 ∧
    ¬ IsForwardFlatAt decoupledExtendedPlant 0 0 := by
  rw [isEquilibrium_iff]
  exact ⟨⟨trivial, by ext i; fin_cases i <;> rfl⟩, decoupledSeq_valid, rfl, by decide,
    decoupledExtendedPlant_not_isFlatAt_aux,
    fun h ↦ decoupledExtendedPlant_not_isFlatAt_aux h.isFlatAt⟩

end Dynamics.DiscreteTime
