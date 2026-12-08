module

public import PaperLib.Logic.ReverseMathematics.FullSecondOrder
public import PaperLib.Logic.ReverseMathematics.HenkinHierarchyBase

/-!
# Relativized Henkin Type Hierarchies, Higher-Order Subsystems, and Leftmost-Branch $\mathsf{WKL}_0$

This module formalizes modular higher-order reverse-mathematics subsystems on seven-sorted
relativized Henkin type hierarchies ($\mathcal{L}_\omega$) from $\mathsf{RCA}_0^\omega$ through
$\mathsf{Z}_2^\Omega$, leftmost-branch $\mathsf{WKL}_0$ in $\mathsf{ACA}_0^\omega$, the
analytical Suslin hierarchy $(\mathcal{S}_k^2)_{k \ge 1}$ in $\mathsf{Z}_2^\omega$ and
$\mathsf{Z}_2^\Omega$, Downward Löwenheim–Skolem countable models of $\mathsf{Z}_2^\Omega$,
genuine $\Sigma$-induction versus bounded choice $\mathsf{QF\text{-}AC}^{0, 1}_{\mathrm{fin}}$,
and separating counterhierarchies. Base definitions (`HenkinHierarchy`, combinators, coded binary
trees, set codes) are publicly re-exported from `HenkinHierarchyBase`, and full second-order
arithmetic `FullArithFormula` / `IsZ2Model` / `SuslinPredK` from `FullSecondOrder`.

## Main declarations

- `HenkinHierarchy.IsRCA0Omega`, `HenkinHierarchy.ModelsExists2`, `HenkinHierarchy.HasArithClosure`,
  `HenkinHierarchy.IsACA0Omega`, `HenkinHierarchy.ModelsWKL0`, `HenkinHierarchy.ModelsSuslin2`,
  `HenkinHierarchy.HasBaireSectionClosure`, `HenkinHierarchy.IsSuslinFunctionalKOn`,
  `HenkinHierarchy.ModelsSuslinK`, `HenkinHierarchy.IsZ2Omega`,
  `HenkinHierarchy.IsKleeneExists3On`, `HenkinHierarchy.HasType3Closure`,
  `HenkinHierarchy.IsZ2BigOmega`, `HenkinHierarchy.ModelsQFAC01`,
  `HenkinHierarchy.ModelsBddQFAC01`, `HenkinHierarchy.ModelsSigmaInd`.
- `HenkinHierarchy.IsACA0Omega.modelsWKL0`, `HenkinHierarchy.encodeNatPrefix_mem`,
  `HenkinHierarchy.IsZ2Omega.modelsSuslin2`, `HenkinHierarchy.IsZ2BigOmega.modelsSuslinK`,
  `HenkinHierarchy.IsZ2BigOmega.isZ2Omega`, `HenkinHierarchy.exists_countable_isZ2BigOmega`,
  `HenkinHierarchy.exists_isZ2BigOmega_seqs_ne_univ`,
  `HenkinHierarchy.exists_isZ2BigOmega_omegaModel_ne_univ`,
  `HenkinHierarchy.exists_isZ2BigOmega_reals_ne_univ`,
  `HenkinHierarchy.exists_isACA0Omega_modelsSuslin2_not_isZ2Omega`,
  `HenkinHierarchy.exists_isZ2Omega_not_isZ2BigOmega`,
  `HenkinHierarchy.not_modelsWKL0_allZeroTreeHierarchy`,
  `HenkinHierarchy.not_modelsBddQFAC01_spikeHierarchy`,
  `HenkinHierarchy.not_modelsQFAC01_spikeHierarchy`.
-/

@[expose] public section

section SubsystemsAndClosures

namespace HenkinHierarchy

/-- Clause (i) of $\mathsf{RCA}_0^\omega$: natural and real constant sequences. -/
def HasConstClosure (M : HenkinHierarchy) : Prop :=
  (∀ c : ℕ, (fun _ : ℕ ↦ c) ∈ M.seqs) ∧ ∀ r ∈ M.reals, (fun _ : ℕ ↦ r) ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasConstClosure`. -/
@[simp, grind =] theorem hasConstClosure_iff {M : HenkinHierarchy} : M.HasConstClosure ↔
    (∀ c : ℕ, (fun _ : ℕ ↦ c) ∈ M.seqs) ∧ ∀ r ∈ M.reals, (fun _ : ℕ ↦ r) ∈ M.realSeqs := Iff.rfl

/-- Clause (ii) of $\mathsf{RCA}_0^\omega$: basic arithmetic and pairing on $\mathcal{S}$. -/
def HasSeqArithClosure (M : HenkinHierarchy) : Prop :=
  (id : ℕ → ℕ) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.1) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.2) ∈ M.seqs ∧
    ∀ f ∈ M.seqs, ∀ g ∈ M.seqs, (fun n ↦ f n + g n) ∈ M.seqs ∧ (fun n ↦ f n - g n) ∈ M.seqs ∧
      (fun n ↦ f n * g n) ∈ M.seqs ∧ (fun n ↦ min (f n) (g n)) ∈ M.seqs ∧ (f ∘ g) ∈ M.seqs ∧
      (fun n ↦ Nat.pair (f n) (g n)) ∈ M.seqs ∧ (fun n ↦ if f n = g n then 1 else 0) ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasSeqArithClosure`. -/
@[simp, grind =] theorem hasSeqArithClosure_iff {M : HenkinHierarchy} : M.HasSeqArithClosure ↔
    (id : ℕ → ℕ) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.1) ∈ M.seqs ∧
      (fun n : ℕ ↦ n.unpair.2) ∈ M.seqs ∧ ∀ f ∈ M.seqs, ∀ g ∈ M.seqs,
        (fun n ↦ f n + g n) ∈ M.seqs ∧ (fun n ↦ f n - g n) ∈ M.seqs ∧
          (fun n ↦ f n * g n) ∈ M.seqs ∧ (fun n ↦ min (f n) (g n)) ∈ M.seqs ∧ (f ∘ g) ∈ M.seqs ∧
          (fun n ↦ Nat.pair (f n) (g n)) ∈ M.seqs ∧
          (fun n ↦ if f n = g n then 1 else 0) ∈ M.seqs := Iff.rfl

/-- Clause (iii) of $\mathsf{RCA}_0^\omega$: projections and section evaluation. -/
def HasBaireEvalClosure (M : HenkinHierarchy) : Prop :=
  (∀ k : ℕ, (fun f : ℕ → ℕ ↦ f k) ∈ M.baireFuns1) ∧
    (fun (f : ℕ → ℕ) (n : ℕ) ↦ f n) ∈ M.baireFuns2 ∧ ∀ Y ∈ M.baireFuns2, ∀ f ∈ M.seqs, Y f ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasBaireEvalClosure`. -/
@[simp, grind =] theorem hasBaireEvalClosure_iff {M : HenkinHierarchy} : M.HasBaireEvalClosure ↔
    (∀ k : ℕ, (fun f : ℕ → ℕ ↦ f k) ∈ M.baireFuns1) ∧
      (fun (f : ℕ → ℕ) (n : ℕ) ↦ f n) ∈ M.baireFuns2 ∧
      ∀ Y ∈ M.baireFuns2, ∀ f ∈ M.seqs, Y f ∈ M.seqs := Iff.rfl

/-- Clause (iv) of $\mathsf{RCA}_0^\omega$: rationals and ring operations on $\mathcal{R}$. -/
def HasRealRingClosure (M : HenkinHierarchy) : Prop := (∀ q : ℚ, (q : ℝ) ∈ M.reals) ∧
    ∀ a ∈ M.reals, ∀ b ∈ M.reals, a + b ∈ M.reals ∧ a - b ∈ M.reals ∧ a * b ∈ M.reals

/-- Equivalence characterization of `HenkinHierarchy.HasRealRingClosure`. -/
@[simp, grind =] theorem hasRealRingClosure_iff {M : HenkinHierarchy} : M.HasRealRingClosure ↔
    (∀ q : ℚ, (q : ℝ) ∈ M.reals) ∧
      ∀ a ∈ M.reals, ∀ b ∈ M.reals, a + b ∈ M.reals ∧ a - b ∈ M.reals ∧ a * b ∈ M.reals := Iff.rfl

/-- Clause (v) of $\mathsf{RCA}_0^\omega$: real-sequence evaluation and reindexing. -/
def HasRealSeqEvalClosure (M : HenkinHierarchy) : Prop :=
  (∀ u ∈ M.realSeqs, ∀ n : ℕ, u n ∈ M.reals) ∧ ∀ u ∈ M.realSeqs, ∀ i ∈ M.seqs, (u ∘ i) ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasRealSeqEvalClosure`. -/
@[simp, grind =] theorem hasRealSeqEvalClosure_iff {M : HenkinHierarchy} :
    M.HasRealSeqEvalClosure ↔ (∀ u ∈ M.realSeqs, ∀ n : ℕ, u n ∈ M.reals) ∧
      ∀ u ∈ M.realSeqs, ∀ i ∈ M.seqs, (u ∘ i) ∈ M.realSeqs := Iff.rfl

/-- Clause (vi) of $\mathsf{RCA}_0^\omega$: evaluation, composition, tents, and distances. -/
def HasRealFunClosure (M : HenkinHierarchy) : Prop :=
  (∀ F ∈ M.realFuns, ∀ x ∈ M.reals, F x ∈ M.reals) ∧
    (∀ F ∈ M.realFuns, ∀ u ∈ M.realSeqs, (F ∘ u) ∈ M.realSeqs) ∧
    (∀ a ∈ M.reals, ∀ b ∈ M.reals, (fun x : ℝ ↦ max 0 (min (x - a) (b - x))) ∈ M.realFuns) ∧
    ∀ c ∈ M.reals, (fun x : ℝ ↦ |x - c|) ∈ M.realFuns

/-- Equivalence characterization of `HenkinHierarchy.HasRealFunClosure`. -/
@[simp, grind =] theorem hasRealFunClosure_iff {M : HenkinHierarchy} : M.HasRealFunClosure ↔
    (∀ F ∈ M.realFuns, ∀ x ∈ M.reals, F x ∈ M.reals) ∧
      (∀ F ∈ M.realFuns, ∀ u ∈ M.realSeqs, (F ∘ u) ∈ M.realSeqs) ∧
      (∀ a ∈ M.reals, ∀ b ∈ M.reals, (fun x : ℝ ↦ max 0 (min (x - a) (b - x))) ∈ M.realFuns) ∧
      ∀ c ∈ M.reals, (fun x : ℝ ↦ |x - c|) ∈ M.realFuns := Iff.rfl

/-- Clause (vii) of $\mathsf{RCA}_0^\omega$: Cantor evaluations and binary-digit extraction. -/
def HasCantorBinaryClosure (M : HenkinHierarchy) : Prop := (∀ f ∈ M.seqs,
      MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ M.reals ∧
        cantorToIcc (seqToCantor f) ∈ M.reals) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals, cantorToSeq (MeasureTheory.realToCantor x) ∈ M.seqs) ∧
    ∀ u ∈ M.realSeqs,
      (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasCantorBinaryClosure`. -/
@[simp, grind =] theorem hasCantorBinaryClosure_iff {M : HenkinHierarchy} :
    M.HasCantorBinaryClosure ↔ (∀ f ∈ M.seqs,
          MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ M.reals ∧
            cantorToIcc (seqToCantor f) ∈ M.reals) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals,
          cantorToSeq (MeasureTheory.realToCantor x) ∈ M.seqs) ∧
        ∀ u ∈ M.realSeqs,
          (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈
            M.seqs := Iff.rfl

/-- Clause (viii) of $\mathsf{RCA}_0^\omega$: updates, paired primitive recursion, and `bddMin`. -/
def HasPrimRecMuClosure (M : HenkinHierarchy) : Prop :=
  (∀ f ∈ M.seqs, ∀ k v : ℕ, Function.update f k v ∈ M.seqs) ∧ (∀ a : ℕ, ∀ step ∈ M.seqs,
      (fun n : ℕ ↦ Nat.rec a (fun k y ↦ step (Nat.pair k y)) n) ∈ M.seqs) ∧
    (∀ b ∈ M.seqs, ∀ h ∈ M.seqs, bddMin b h ∈ M.seqs) ∧
    (∀ f ∈ M.seqs, (fun n : ℕ ↦ (f n : ℝ)) ∈ M.realSeqs) ∧
    ∀ u ∈ M.realSeqs, ∀ k : ℕ, ∀ r ∈ M.reals, Function.update u k r ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasPrimRecMuClosure`. -/
@[simp, grind =] theorem hasPrimRecMuClosure_iff {M : HenkinHierarchy} : M.HasPrimRecMuClosure ↔
    (∀ f ∈ M.seqs, ∀ k v : ℕ, Function.update f k v ∈ M.seqs) ∧ (∀ a : ℕ, ∀ step ∈ M.seqs,
        (fun n : ℕ ↦ Nat.rec a (fun k y ↦ step (Nat.pair k y)) n) ∈ M.seqs) ∧
      (∀ b ∈ M.seqs, ∀ h ∈ M.seqs, bddMin b h ∈ M.seqs) ∧
      (∀ f ∈ M.seqs, (fun n : ℕ ↦ (f n : ℝ)) ∈ M.realSeqs) ∧
      ∀ u ∈ M.realSeqs, ∀ k : ℕ, ∀ r ∈ M.reals, Function.update u k r ∈ M.realSeqs := Iff.rfl

/-- Higher-order base subsystem $\mathsf{RCA}_0^\omega$ on $\mathcal{M}$. -/
def IsRCA0Omega (M : HenkinHierarchy) : Prop :=
  M.HasConstClosure ∧ M.HasSeqArithClosure ∧ M.HasBaireEvalClosure ∧ M.HasRealRingClosure ∧
    M.HasRealSeqEvalClosure ∧ M.HasRealFunClosure ∧ M.HasCantorBinaryClosure ∧ M.HasPrimRecMuClosure

/-- Equivalence characterization of `HenkinHierarchy.IsRCA0Omega`. -/
@[simp, grind =] theorem isRCA0Omega_iff {M : HenkinHierarchy} : M.IsRCA0Omega ↔
    M.HasConstClosure ∧ M.HasSeqArithClosure ∧ M.HasBaireEvalClosure ∧ M.HasRealRingClosure ∧
      M.HasRealSeqEvalClosure ∧ M.HasRealFunClosure ∧ M.HasCantorBinaryClosure ∧
      M.HasPrimRecMuClosure := Iff.rfl

namespace IsRCA0Omega

/-- Extracts `HasConstClosure` from `IsRCA0Omega`. -/
theorem hasConstClosure {M} (h : IsRCA0Omega M) : M.HasConstClosure := h.1

/-- Extracts `HasSeqArithClosure` from `IsRCA0Omega`. -/
theorem hasSeqArithClosure {M} (h : IsRCA0Omega M) : M.HasSeqArithClosure := h.2.1

/-- Extracts `HasBaireEvalClosure` from `IsRCA0Omega`. -/
theorem hasBaireEvalClosure {M} (h : IsRCA0Omega M) : M.HasBaireEvalClosure := h.2.2.1

/-- Extracts `HasRealRingClosure` from `IsRCA0Omega`. -/
theorem hasRealRingClosure {M} (h : IsRCA0Omega M) : M.HasRealRingClosure := h.2.2.2.1

/-- Extracts `HasRealSeqEvalClosure` from `IsRCA0Omega`. -/
theorem hasRealSeqEvalClosure {M} (h : IsRCA0Omega M) : M.HasRealSeqEvalClosure := h.2.2.2.2.1

/-- Extracts `HasRealFunClosure` from `IsRCA0Omega`. -/
theorem hasRealFunClosure {M} (h : IsRCA0Omega M) : M.HasRealFunClosure := h.2.2.2.2.2.1

/-- Extracts `HasCantorBinaryClosure` from `IsRCA0Omega`. -/
theorem hasCantorBinaryClosure {M} (h : IsRCA0Omega M) : M.HasCantorBinaryClosure := h.2.2.2.2.2.2.1

/-- Extracts `HasPrimRecMuClosure` from `IsRCA0Omega`. -/
theorem hasPrimRecMuClosure {M} (h : IsRCA0Omega M) : M.HasPrimRecMuClosure := h.2.2.2.2.2.2.2

/-- Over $\mathsf{RCA}_0^\omega$, `encodeSeqNatPair f n ∈ M.seqs` for `f ∈ M.seqs`. -/
theorem encodeSeqNatPair_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {f : ℕ → ℕ}
    (hf : f ∈ M.seqs) (n : ℕ) : encodeSeqNatPair f n ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩; have hc := hM.hasConstClosure.1
  have hz := (harith _ hu1 _ (hc 0)).2.2.2.2.2.2
  have hfk := (harith _ hf _ ((harith _ hu1 _ (hc 1)).2.1)).2.2.2.2.1
  have heqFk := (harith _ hu2 _ hfk).2.2.2.2.2.2
  have hsum := (harith _ ((harith _ hz _ ((harith _ hu2 _ (hc n)).2.2.2.2.2.2)).2.2.1) _
    ((harith _ ((harith _ (hc 1) _ hz).2.1) _ heqFk).2.2.1)).1
  have heq : (fun p ↦ (if p.unpair.1 = 0 then 1 else 0) * (if p.unpair.2 = n then 1 else 0) +
      (1 - if p.unpair.1 = 0 then 1 else 0) * (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0)) =
      encodeSeqNatPair f n := by
    ext p; rw [encodeSeqNatPair_def]; by_cases hp : p.unpair.1 = 0 <;> simp [hp]
  exact heq ▸ hsum

private lemma divModPair_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ Nat.pair (m / (d + 1)) (m % (d + 1))) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩; have hc := hM.hasConstClosure.1
  have hq := (harith _ hu1 _ hu2).2.2.2.2.1; have hr := (harith _ hu2 _ hu2).2.2.2.2.1
  have heqD := (harith _ hr _ (hc d)).2.2.2.2.2.2
  have hstep := (harith _ ((harith _ hq _ heqD).1) _
    ((harith _ ((harith _ (hc 1) _ heqD).2.1) _ ((harith _ hr _ (hc 1)).1)).2.2.1)).2.2.2.2.2.1
  have hrec := hM.hasPrimRecMuClosure.2.1 0 _ hstep
  have hrec_eq : (fun m : ℕ ↦ Nat.rec 0
      (fun k y ↦ Nat.pair ((Nat.pair k y).unpair.2.unpair.1 +
          if (Nat.pair k y).unpair.2.unpair.2 = d then 1 else 0)
        ((1 - if (Nat.pair k y).unpair.2.unpair.2 = d then 1 else 0) *
          ((Nat.pair k y).unpair.2.unpair.2 + 1))) m) =
      fun m : ℕ ↦ Nat.pair (m / (d + 1)) (m % (d + 1)) := by
    ext m; induction m with
    | zero => simp [Nat.pair]
    | succ m ih =>
      dsimp only; rw [ih]; simp only [Nat.unpair_pair]
      have hmod_lt : m % (d + 1) < d + 1 := Nat.mod_lt m (Nat.succ_pos d)
      have hdiv_mod := Nat.div_add_mod m (d + 1)
      by_cases hmd : m % (d + 1) = d
      · simp only [hmd, ↓reduceIte, Nat.sub_self, zero_mul]
        have hm1 : m + 1 = (d + 1) * (m / (d + 1) + 1) := by
          calc m + 1 = (d + 1) * (m / (d + 1)) + m % (d + 1) + 1 := by rw [hdiv_mod]
            _ = (d + 1) * (m / (d + 1) + 1) := by rw [hmd]; ring
        rw [hm1, Nat.mul_div_right _ (Nat.succ_pos d), Nat.mul_mod_right]
      · have hlt : m % (d + 1) + 1 < d + 1 := by omega
        simp only [hmd, ↓reduceIte, Nat.sub_zero, one_mul, Nat.add_zero]
        have hm1 : m + 1 = (m % (d + 1) + 1) + (d + 1) * (m / (d + 1)) := by omega
        rw [hm1, Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.div_eq_of_lt hlt, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact hrec_eq ▸ hrec

/-- Over $\mathsf{RCA}_0^\omega$, $(m \mapsto \lfloor m / (d + 1) \rfloor) \in \mathcal{S}$. -/
theorem div_const_succ_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ m / (d + 1)) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, _, harith⟩
  simpa [Function.comp_def] using (harith _ hu1 _ (hM.divModPair_mem d)).2.2.2.2.1

/-- Over $\mathsf{RCA}_0^\omega$, $(m \mapsto m \bmod (d + 1)) \in \mathcal{S}$. -/
theorem mod_const_succ_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ m % (d + 1)) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, _, hu2, harith⟩
  simpa [Function.comp_def] using (harith _ hu2 _ (hM.divModPair_mem d)).2.2.2.2.1

end IsRCA0Omega

/-- Under `HasRealRingClosure`, every integer cast lies in $\mathcal{R}$. -/
theorem HasRealRingClosure.intCast_mem {M : HenkinHierarchy} (hR : M.HasRealRingClosure) (z : ℤ) :
    (z : ℝ) ∈ M.reals := by simpa using hR.1 (z : ℚ)

/-- Under `HasRealRingClosure`, $x \in \mathcal{R}$ implies $\{x\} \in [0, 1] \cap \mathcal{R}$. -/
theorem HasRealRingClosure.fract_mem {M : HenkinHierarchy} (hR : M.HasRealRingClosure) {x : ℝ}
    (hx : x ∈ M.reals) : Int.fract x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals :=
  ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
    (Int.self_sub_floor x) ▸ (hR.2 x hx (⌊x⌋ : ℝ) (hR.intCast_mem ⌊x⌋)).2.1⟩

/-- Under `HasRealRingClosure`, $[0, 1] \subseteq \mathcal{R}$ yields $\mathcal{R} = \mathbb{R}$. -/
theorem HasRealRingClosure.reals_eq_univ_of_Icc_subset {M : HenkinHierarchy}
    (hR : M.HasRealRingClosure) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ M.reals) : M.reals = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hfr : Int.fract x ∈ M.reals := hIcc ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  simpa [Int.floor_add_fract] using (hR.2 (⌊x⌋ : ℝ) (hR.intCast_mem ⌊x⌋) (Int.fract x) hfr).1

/-- Under `HasCantorBinaryClosure`, $x \in [0, 1] \cap \mathcal{R}$ has a code in $\mathcal{S}$. -/
theorem HasCantorBinaryClosure.exists_seq_mem_binaryCantorToReal_eq {M : HenkinHierarchy}
    (hC : M.HasCantorBinaryClosure) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals) :
    ∃ f ∈ M.seqs, MeasureTheory.binaryCantorToReal (seqToCantor f) = x :=
  ⟨cantorToSeq (MeasureTheory.realToCantor x), hC.2.1 x hx,
    by rw [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor hx.1]⟩

/-- Over `HasCantorBinaryClosure`, `M.seqs = Set.univ` implies `Set.Icc 0 1 ⊆ M.reals`. -/
theorem HasCantorBinaryClosure.Icc_subset_reals_of_seqs_eq_univ {M : HenkinHierarchy}
    (hC : M.HasCantorBinaryClosure) (hS : M.seqs = Set.univ) : Set.Icc (0 : ℝ) 1 ⊆ M.reals := by
  intro x hx
  have hmem := (hC.1 (cantorToSeq (MeasureTheory.realToCantor x)) (hS ▸ Set.mem_univ _)).1
  rwa [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor hx] at hmem

namespace IsRCA0Omega

/-- Over $\mathsf{RCA}_0^\omega$, $(a, b)$ is represented for $a, b \in \mathcal{R}$. -/
theorem representsRealSet_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.RepresentsRealSet (Set.Ioo a b) :=
  ⟨fun x ↦ max 0 (min (x - a) (b - x)), hM.hasRealFunClosure.2.2.1 a ha b hb, fun _ ↦
    ⟨le_max_left 0 _, by simp [lt_max_iff, lt_min_iff, sub_pos]⟩⟩

/-- Over $\mathsf{RCA}_0^\omega$, $(0, 1)$ is represented in $\mathcal{M}$. -/
theorem representsRealSet_Ioo_zero_one {M : HenkinHierarchy} (hM : M.IsRCA0Omega) :
    M.RepresentsRealSet (Set.Ioo (0 : ℝ) 1) :=
  hM.representsRealSet_Ioo (by simpa using hM.hasRealRingClosure.1 0)
    (by simpa using hM.hasRealRingClosure.1 1)

/-- Over $\mathsf{RCA}_0^\omega$, $\{c\}^{\mathrm{c}}$ is represented for $c \in \mathcal{R}$. -/
theorem representsRealSet_compl_singleton {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {c : ℝ}
    (hc : c ∈ M.reals) : M.RepresentsRealSet ({c} : Set ℝ)ᶜ :=
  ⟨fun x ↦ |x - c|, hM.hasRealFunClosure.2.2.2 c hc,
    fun _ ↦ ⟨abs_nonneg _, by simp [abs_pos, sub_ne_zero]⟩⟩

/-- Over $\mathsf{RCA}_0^\omega$, $(a, b)$ has an open-set code for $a, b \in \mathcal{R}$. -/
theorem hasOpenSetCode_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.HasOpenSetCode (Set.Ioo a b) :=
  ⟨fun _ ↦ a, hM.hasConstClosure.2 a ha, fun _ ↦ b, hM.hasConstClosure.2 b hb,
    (Set.iUnion_const _).symm⟩

/-- Over `IsRCA0Omega`, `(Set.Ioo a b)ᶜ` has a closed-set code for `a, b ∈ M.reals`. -/
theorem hasClosedSetCode_compl_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.HasClosedSetCode (Set.Ioo a b)ᶜ :=
  hasClosedSetCode_compl_iff.mpr (hM.hasOpenSetCode_Ioo ha hb)

end IsRCA0Omega

/-- $\mathcal{M}$ models $(\exists^2)$ if $\mathcal{B}_1$ contains an `IsKleeneExists2` witness. -/
def ModelsExists2 (M : HenkinHierarchy) : Prop := ∃ E ∈ M.baireFuns1, IsKleeneExists2 E

/-- Equivalence characterization of `HenkinHierarchy.ModelsExists2`. -/
@[simp, grind =] theorem modelsExists2_iff {M : HenkinHierarchy} :
    M.ModelsExists2 ↔ ∃ E ∈ M.baireFuns1, IsKleeneExists2 E := Iff.rfl

/-- Arithmetical closure: `IsACA0Model M.omegaModel`, `ModelsExists2`, and total `unbddMin`. -/
def HasArithClosure (M : HenkinHierarchy) : Prop := IsACA0Model M.omegaModel ∧ M.ModelsExists2 ∧
    ∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasArithClosure`. -/
@[simp, grind =] theorem hasArithClosure_iff {M : HenkinHierarchy} : M.HasArithClosure ↔
    IsACA0Model M.omegaModel ∧ M.ModelsExists2 ∧
      ∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs := Iff.rfl

/-- Higher-order arithmetical comprehension subsystem $\mathsf{ACA}_0^\omega$. -/
def IsACA0Omega (M : HenkinHierarchy) : Prop := M.IsRCA0Omega ∧ M.HasArithClosure

/-- Equivalence characterization of `HenkinHierarchy.IsACA0Omega`. -/
@[simp, grind =] theorem isACA0Omega_iff {M : HenkinHierarchy} :
    M.IsACA0Omega ↔ M.IsRCA0Omega ∧ M.HasArithClosure := Iff.rfl

/-- Weak König's Lemma $\mathsf{WKL}_0$ on $\mathcal{M}$. -/
def ModelsWKL0 (M : HenkinHierarchy) : Prop :=
  ∀ T ∈ M.seqs, IsCodedBinaryTree T → IsInfiniteCodedTree T → ∃ f ∈ M.seqs, IsBinaryBranch T f

/-- Equivalence characterization of `HenkinHierarchy.ModelsWKL0`. -/
@[simp, grind =] theorem modelsWKL0_iff {M : HenkinHierarchy} : M.ModelsWKL0 ↔
    ∀ T ∈ M.seqs, IsCodedBinaryTree T → IsInfiniteCodedTree T →
      ∃ f ∈ M.seqs, IsBinaryBranch T f := Iff.rfl

/-- $\mathcal{M}$ models $(\mathcal{S}^2)$ if $\mathcal{B}_1$ contains a Suslin functional. -/
def ModelsSuslin2 (M : HenkinHierarchy) : Prop := ∃ S ∈ M.baireFuns1, IsSuslinFunctional S

/-- Equivalence characterization of `HenkinHierarchy.ModelsSuslin2`. -/
@[simp, grind =] theorem modelsSuslin2_iff {M : HenkinHierarchy} :
    M.ModelsSuslin2 ↔ ∃ S ∈ M.baireFuns1, IsSuslinFunctional S := Iff.rfl

/-- Parameterized-section closure: every $F \in \mathcal{B}_1$ induces the parameterized type-2
functional $(h, n) \mapsto F(k \mapsto h(\langle n, k \rangle))$ in $\mathcal{B}_2$. -/
def HasBaireSectionClosure (M : HenkinHierarchy) : Prop :=
  ∀ F ∈ M.baireFuns1, (fun (h : ℕ → ℕ) (n : ℕ) ↦ F (fun k ↦ h (Nat.pair n k))) ∈ M.baireFuns2

/-- Equivalence characterization of `HenkinHierarchy.HasBaireSectionClosure`. -/
@[simp, grind =] theorem hasBaireSectionClosure_iff {M : HenkinHierarchy} :
    M.HasBaireSectionClosure ↔
      ∀ F ∈ M.baireFuns1,
        (fun (h : ℕ → ℕ) (n : ℕ) ↦ F (fun k ↦ h (Nat.pair n k))) ∈ M.baireFuns2 := Iff.rfl

/-- Applying a functional $F \in \mathcal{B}_1$ fiberwise to a coded family $h \in \mathcal{S}$
yields a sequence in $\mathcal{S}$ under `HasBaireEvalClosure` and `HasBaireSectionClosure`. -/
theorem HasBaireSectionClosure.apply_pair_mem {M : HenkinHierarchy}
    (hEval : M.HasBaireEvalClosure) (hSec : M.HasBaireSectionClosure)
    {F : (ℕ → ℕ) → ℕ} (hF : F ∈ M.baireFuns1) {h : ℕ → ℕ} (hh : h ∈ M.seqs) :
    (fun n : ℕ ↦ F (fun k ↦ h (Nat.pair n k))) ∈ M.seqs :=
  hEval.2.2 _ (hSec F hF) h hh

/-- Internal level-$k$ Suslin functional specification on $\mathcal{M}$: $F$ is $\{0, 1\}$-valued
on $\mathcal{S}$ and decides `SuslinPredK M.seqs k` on $\mathcal{S}$. -/
def IsSuslinFunctionalKOn (M : HenkinHierarchy) (k : ℕ) (F : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ f ∈ M.seqs, F f ≤ 1) ∧ ∀ f ∈ M.seqs, (F f = 0 ↔ SuslinPredK M.seqs k f)

/-- Equivalence characterization of `HenkinHierarchy.IsSuslinFunctionalKOn`. -/
@[simp, grind =] theorem isSuslinFunctionalKOn_iff {M : HenkinHierarchy} {k : ℕ}
    {F : (ℕ → ℕ) → ℕ} : M.IsSuslinFunctionalKOn k F ↔
      (∀ f ∈ M.seqs, F f ≤ 1) ∧ ∀ f ∈ M.seqs, (F f = 0 ↔ SuslinPredK M.seqs k f) := Iff.rfl

/-- $\mathcal{M}$ models the level-$k$ analytical comprehension functional $(\mathcal{S}_k^2)$ if
$\mathcal{B}_1$ contains a functional satisfying both `IsSuslinFunctionalK k` and
`M.IsSuslinFunctionalKOn k`. -/
def ModelsSuslinK (M : HenkinHierarchy) (k : ℕ) : Prop :=
  ∃ F ∈ M.baireFuns1, IsSuslinFunctionalK k F ∧ M.IsSuslinFunctionalKOn k F

/-- Equivalence characterization of `HenkinHierarchy.ModelsSuslinK`. -/
@[simp, grind =] theorem modelsSuslinK_iff {M : HenkinHierarchy} {k : ℕ} :
    M.ModelsSuslinK k ↔
      ∃ F ∈ M.baireFuns1, IsSuslinFunctionalK k F ∧ M.IsSuslinFunctionalKOn k F := Iff.rfl

/-- Higher-order subsystem $\mathsf{Z}_2^\omega$: $\mathsf{ACA}_0^\omega$ together with full
second-order comprehension `IsZ2Model M.omegaModel`, parameterized section closure
`HasBaireSectionClosure`, and the entire analytical functional hierarchy $(\mathcal{S}_k^2)$ for
all $k \ge 1$. -/
def IsZ2Omega (M : HenkinHierarchy) : Prop :=
  M.IsACA0Omega ∧ IsZ2Model M.omegaModel ∧ M.HasBaireSectionClosure ∧
    ∀ k : ℕ, 1 ≤ k → M.ModelsSuslinK k

/-- Equivalence characterization of `HenkinHierarchy.IsZ2Omega`. -/
@[simp, grind =] theorem isZ2Omega_iff {M : HenkinHierarchy} : M.IsZ2Omega ↔
    M.IsACA0Omega ∧ IsZ2Model M.omegaModel ∧ M.HasBaireSectionClosure ∧
      ∀ k : ℕ, 1 ≤ k → M.ModelsSuslinK k := Iff.rfl

/-- Internal faithfulness of a type-3 quantifier $E_3$ on $\mathcal{M}$: for every
$Y \in \mathcal{B}_1$, $E_3(Y) \le 1$ and $E_3(Y) = 0 \iff \exists f \in \mathcal{S},\; Y(f) = 0$.
-/
def IsKleeneExists3On (M : HenkinHierarchy) (E₃ : ((ℕ → ℕ) → ℕ) → ℕ) : Prop :=
  (∀ Y ∈ M.baireFuns1, E₃ Y ≤ 1) ∧ ∀ Y ∈ M.baireFuns1, (E₃ Y = 0 ↔ ∃ f ∈ M.seqs, Y f = 0)

/-- Equivalence characterization of `HenkinHierarchy.IsKleeneExists3On`. -/
@[simp, grind =] theorem isKleeneExists3On_iff {M : HenkinHierarchy} {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} :
    M.IsKleeneExists3On E₃ ↔
      (∀ Y ∈ M.baireFuns1, E₃ Y ≤ 1) ∧
        ∀ Y ∈ M.baireFuns1, (E₃ Y = 0 ↔ ∃ f ∈ M.seqs, Y f = 0) := Iff.rfl

/-- Internal type-2/type-3 combinator closure for $\mathsf{Z}_2^\Omega$, closing $\mathcal{B}_1$
and $\mathcal{B}_2$ under sectioning, Kleene-$(\exists^2)$ contraction, Suslin base and step
combinators, and their parameterized slices for $f \in \mathcal{S}$. -/
def HasType3Closure (M : HenkinHierarchy) : Prop :=
  M.HasBaireSectionClosure ∧
    (∀ E₃ ∈ M.type3Funs, (fun f ↦ E₃ (fun g ↦ f (g 0))) ∈ M.baireFuns1) ∧
    (∀ E₃ ∈ M.type3Funs,
      (fun f ↦ E₃ (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1))) ∈
        M.baireFuns1) ∧
    (∀ E₃ ∈ M.type3Funs, ∀ f ∈ M.seqs,
      (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)) ∈ M.baireFuns1) ∧
    (∀ E₃ ∈ M.type3Funs, ∀ F ∈ M.baireFuns1, suslinStep E₃ F ∈ M.baireFuns1) ∧
    ∀ F ∈ M.baireFuns1, ∀ f ∈ M.seqs,
      (fun g ↦ 1 - F (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))) ∈ M.baireFuns1

/-- Equivalence characterization of `HenkinHierarchy.HasType3Closure`. -/
@[simp, grind =] theorem hasType3Closure_iff {M : HenkinHierarchy} : M.HasType3Closure ↔
    M.HasBaireSectionClosure ∧
      (∀ E₃ ∈ M.type3Funs, (fun f ↦ E₃ (fun g ↦ f (g 0))) ∈ M.baireFuns1) ∧
      (∀ E₃ ∈ M.type3Funs,
        (fun f ↦ E₃ (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1))) ∈
          M.baireFuns1) ∧
      (∀ E₃ ∈ M.type3Funs, ∀ f ∈ M.seqs,
        (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)) ∈ M.baireFuns1) ∧
      (∀ E₃ ∈ M.type3Funs, ∀ F ∈ M.baireFuns1, suslinStep E₃ F ∈ M.baireFuns1) ∧
      ∀ F ∈ M.baireFuns1, ∀ f ∈ M.seqs,
        (fun g ↦ 1 - F (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))) ∈ M.baireFuns1 := Iff.rfl

/-- Full third-order comprehension subsystem $\mathsf{Z}_2^\Omega$ with Kleene's $(\exists^3)$:
$\mathsf{RCA}_0^\omega$, total unbounded minimization, full second-order comprehension
`IsZ2Model M.omegaModel`, an internally faithful witness for $(\exists^3)$, and internal
`HasType3Closure`. -/
def IsZ2BigOmega (M : HenkinHierarchy) : Prop :=
  M.IsRCA0Omega ∧
    (∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs) ∧
    IsZ2Model M.omegaModel ∧
    (∃ E₃ ∈ M.type3Funs, IsKleeneExists3 E₃ ∧ M.IsKleeneExists3On E₃) ∧
    M.HasType3Closure

/-- Equivalence characterization of `HenkinHierarchy.IsZ2BigOmega`. -/
@[simp, grind =] theorem isZ2BigOmega_iff {M : HenkinHierarchy} : M.IsZ2BigOmega ↔
    M.IsRCA0Omega ∧
      (∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs) ∧
      IsZ2Model M.omegaModel ∧
      (∃ E₃ ∈ M.type3Funs, IsKleeneExists3 E₃ ∧ M.IsKleeneExists3On E₃) ∧
      M.HasType3Closure := Iff.rfl

/-- Quantifier-free axiom of choice $\mathsf{QF\text{-}AC}^{0, 1}$ on $\mathcal{M}$. -/
def ModelsQFAC01 (M : HenkinHierarchy) : Prop :=
  ∀ Y ∈ M.baireFuns2, (∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0) →
    ∃ Φ : ℕ → (ℕ → ℕ), (∀ n : ℕ, Φ n ∈ M.seqs) ∧
      (fun p : ℕ ↦ Φ p.unpair.1 p.unpair.2) ∈ M.seqs ∧ ∀ n : ℕ, Y (Φ n) n = 0

/-- Equivalence characterization of `HenkinHierarchy.ModelsQFAC01`. -/
@[simp, grind =] theorem modelsQFAC01_iff {M : HenkinHierarchy} : M.ModelsQFAC01 ↔
    ∀ Y ∈ M.baireFuns2, (∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0) →
      ∃ Φ : ℕ → (ℕ → ℕ), (∀ n : ℕ, Φ n ∈ M.seqs) ∧
        (fun p : ℕ ↦ Φ p.unpair.1 p.unpair.2) ∈ M.seqs ∧ ∀ n : ℕ, Y (Φ n) n = 0 := Iff.rfl

/-- Bounded (finite) quantifier-free choice $\mathsf{QF\text{-}AC}^{0, 1}_{\mathrm{fin}}$ on
$\mathcal{M}$: for every $Y \in \mathcal{B}_2$ with a witness at each $n \le N$, there exists a
single sequence in $\mathcal{S}$ coding choices $\Phi_0, \dots, \Phi_N \in \mathcal{S}$. -/
def ModelsBddQFAC01 (M : HenkinHierarchy) : Prop :=
  ∀ Y ∈ M.baireFuns2, ∀ N : ℕ, (∀ n ≤ N, ∃ f ∈ M.seqs, Y f n = 0) →
    ∃ Φ : ℕ → (ℕ → ℕ), (∀ n ≤ N, Φ n ∈ M.seqs) ∧
      (fun p : ℕ ↦ if p.unpair.1 ≤ N then Φ p.unpair.1 p.unpair.2 else 0) ∈ M.seqs ∧
      ∀ n ≤ N, Y (Φ n) n = 0

/-- Equivalence characterization of `HenkinHierarchy.ModelsBddQFAC01`. -/
@[simp, grind =] theorem modelsBddQFAC01_iff {M : HenkinHierarchy} : M.ModelsBddQFAC01 ↔
    ∀ Y ∈ M.baireFuns2, ∀ N : ℕ, (∀ n ≤ N, ∃ f ∈ M.seqs, Y f n = 0) →
      ∃ Φ : ℕ → (ℕ → ℕ), (∀ n ≤ N, Φ n ∈ M.seqs) ∧
        (fun p : ℕ ↦ if p.unpair.1 ≤ N then Φ p.unpair.1 p.unpair.2 else 0) ∈ M.seqs ∧
        ∀ n ≤ N, Y (Φ n) n = 0 := Iff.rfl

/-- Existential sequence-induction principle $\Sigma\text{-}\mathsf{IND}$ on $\mathcal{M}$: for
every $Y \in \mathcal{B}_2$, if $\exists f \in \mathcal{S},\; Y(f, n) = 0$ holds at $n = 0$ and is
preserved from $n$ to $n + 1$, then it holds for all $n \in \mathbb{N}$. -/
def ModelsSigmaInd (M : HenkinHierarchy) : Prop :=
  ∀ Y ∈ M.baireFuns2, (∃ f₀ ∈ M.seqs, Y f₀ 0 = 0) →
    (∀ n : ℕ, (∃ f ∈ M.seqs, Y f n = 0) → ∃ g ∈ M.seqs, Y g (n + 1) = 0) →
    ∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0

/-- Equivalence characterization of `HenkinHierarchy.ModelsSigmaInd`. -/
@[simp, grind =] theorem modelsSigmaInd_iff {M : HenkinHierarchy} : M.ModelsSigmaInd ↔
    ∀ Y ∈ M.baireFuns2, (∃ f₀ ∈ M.seqs, Y f₀ 0 = 0) →
      (∀ n : ℕ, (∃ f ∈ M.seqs, Y f n = 0) → ∃ g ∈ M.seqs, Y g (n + 1) = 0) →
      ∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0 := Iff.rfl

end HenkinHierarchy

end SubsystemsAndClosures

section SubsystemImplicationsAndCountermodels

namespace HenkinHierarchy

/-- Kohlenbach discontinuity bridge at $x \in \mathbb{R}$ to `ModelsExists2`. -/
theorem modelsExists2_of_not_continuousAt {M : HenkinHierarchy} {F : ℝ → ℝ} {x : ℝ}
    (hF : ¬ ContinuousAt F x)
    (hmem : ∀ (u : ℕ → ℝ) (ε : ℝ), Filter.Tendsto u Filter.atTop (nhds x) → 0 < ε →
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) →
      kohlenbachExists2FromDiscontinuous F x u ε ∈ M.baireFuns1) : M.ModelsExists2 := by
  obtain ⟨u, ε, hu, hε, hj, hE⟩ := exists_kohlenbachExists2FromDiscontinuous_of_not_continuousAt hF
  exact ⟨kohlenbachExists2FromDiscontinuous F x u ε, hmem u ε hu hε hj, hE⟩

/-- Global Kohlenbach discontinuity bridge from `¬ Continuous F` to `ModelsExists2`. -/
theorem modelsExists2_of_not_continuous {M : HenkinHierarchy} {F : ℝ → ℝ} (hF : ¬ Continuous F)
    (hmem : ∀ (x : ℝ) (u : ℕ → ℝ) (ε : ℝ), Filter.Tendsto u Filter.atTop (nhds x) → 0 < ε →
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) →
      kohlenbachExists2FromDiscontinuous F x u ε ∈ M.baireFuns1) : M.ModelsExists2 := by
  obtain ⟨x, u, ε, hu, hε, hj, hE⟩ := exists_kohlenbachExists2FromDiscontinuous_of_not_continuous hF
  exact ⟨kohlenbachExists2FromDiscontinuous F x u ε, hmem x u ε hu hε hj, hE⟩

/-- **Leftmost-branch $\mathsf{WKL}_0$**: `IsACA0Omega` implies `ModelsWKL0`. -/
theorem IsACA0Omega.modelsWKL0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega) : M.ModelsWKL0 := by
  intro T hTM hT_bin hT_inf
  rcases hACA.1.hasSeqArithClosure with ⟨hid, hu1, hu2, harith⟩; have hc := hACA.1.hasConstClosure.1
  let T_ones : Set ℕ := {u : ℕ | T u = 1}
  have hT_ones_mem : T_ones ∈ M.omegaModel :=
    ⟨fun u ↦ if T u = 1 then 1 else 0, (harith _ hTM _ (hc 1)).2.2.2.2.2.2, fun u ↦ by
      simp only [T_ones, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]⟩
  let W_rev : Set ℕ := {r : ℕ | ∀ m : ℕ, ∃ u : ℕ,
    m ≤ seqLength u ∧ u ∈ T_ones ∧ (decodeSeq r).reverse <+: decodeSeq u}
  let φ : ArithFormula 1 1 :=
    .all (.ex (.and (.le (.var 1) (.seqLength (.var 0))) (.and (.mem 0 (.var 0))
      (.and (.le (.seqLength (.var 2)) (.seqLength (.var 0)))
        (.ball (.seqLength (.var 2)) (.eq (.seqGet (.var 1) (.var 0))
          (.seqGet (.var 3) (.sub (.sub (.seqLength (.var 3)) (.const 1)) (.var 0)))))))))
  have hW_mem : W_rev ∈ M.omegaModel := by
    refine hACA.2.1.mem_of_arith1 hT_ones_mem φ fun r ↦ ?_
    simp only [W_rev, φ, Set.mem_ofPred_eq, ArithFormula.holds_all, ArithFormula.holds_ex,
      ArithFormula.holds_and, ArithFormula.holds_le, ArithFormula.holds_mem,
      ArithFormula.holds_ball, ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_seqLength,
      ArithTerm.eval_seqGet, ArithTerm.eval_sub, ArithTerm.eval_const, Fin.cons_zero,
      Matrix.cons_val_zero]
    exact forall_congr' fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ reverse_isPrefix_iff_seqGet
  obtain ⟨χ, hχM, hχ_spec⟩ := hW_mem
  have h0_W : 0 ∈ W_rev := fun m ↦ by
    obtain ⟨σ, hlen, hTσ⟩ := hT_inf m; exact ⟨encodeSeq σ, by simp [hlen], hTσ, by simp⟩
  have hext_W : ∀ r ∈ W_rev, seqCons 0 r ∈ W_rev ∨ seqCons 1 r ∈ W_rev := by
    intro r hr; by_contra! hnot; rcases hnot with ⟨h0, h1⟩
    simp only [W_rev, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at h0 h1
    obtain ⟨m₀, hm₀⟩ := h0; obtain ⟨m₁, hm₁⟩ := h1
    let L := max m₀ (max m₁ ((decodeSeq r).length + 1)); obtain ⟨u, hLu, huT, ⟨w, hw⟩⟩ := hr L
    have hlen_u : (decodeSeq r).length + 1 ≤ (decodeSeq u).length :=
      le_trans (le_trans (le_max_right m₁ _) (le_max_right m₀ _)) hLu
    cases w with
    | nil => have hlen_eq := congrArg List.length hw; simp at hlen_eq; omega
    | cons b w' =>
      have hu_enc : T (encodeSeq (decodeSeq u)) = 1 := by rwa [encodeSeq_decodeSeq]
      have hb_le : b ≤ 1 := (hT_bin (decodeSeq u) hu_enc).1 b (by rw [← hw]; simp)
      have hcons_pref : (decodeSeq (seqCons b r)).reverse <+: decodeSeq u := by
        rw [decodeSeq_seqCons, List.reverse_cons, ← hw]; exact ⟨w', by simp⟩
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact hm₀ u (le_trans (le_max_left _ _) hLu) huT hcons_pref
      · exact hm₁ u (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLu) huT hcons_pref
  have hr0 := (harith _ ((harith _ (hc 0) _ hu2).2.2.2.2.2.1) _ (hc 1)).1
  have hr1 := (harith _ ((harith _ (hc 1) _ hu2).2.2.2.2.2.1) _ (hc 1)).1
  have hc0 := (harith _ ((harith _ hχM _ hr0).2.2.2.2.1) _ (hc 1)).2.2.2.2.2.2
  let stepFn : ℕ → ℕ := fun p ↦
    (if (χ ∘ fun n ↦ Nat.pair 0 n.unpair.2 + 1) p = 1 then 1 else 0) * (Nat.pair 0 p.unpair.2 + 1) +
      (1 - if (χ ∘ fun n ↦ Nat.pair 0 n.unpair.2 + 1) p = 1 then 1 else 0) *
        (Nat.pair 1 p.unpair.2 + 1)
  have hstep : stepFn ∈ M.seqs := (harith _ ((harith _ hc0 _ hr0).2.2.1) _
    ((harith _ ((harith _ (hc 1) _ hc0).2.1) _ hr1).2.2.1)).1
  let bitOf : ℕ → ℕ := fun r ↦ if χ (seqCons 0 r) = 1 then 0 else 1
  let revSeq : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ r ↦ seqCons (bitOf r) r) n
  have hrev_mem : revSeq ∈ M.seqs := by
    have hrec := hACA.1.hasPrimRecMuClosure.2.1 0 stepFn hstep
    have heq : (fun n : ℕ ↦ Nat.rec 0 (fun k y ↦ stepFn (Nat.pair k y)) n) = revSeq := by
      ext n; induction n with
      | zero => rfl
      | succ n ih =>
        change stepFn (Nat.pair n _) = seqCons (bitOf (revSeq n)) (revSeq n)
        rw [ih]; dsimp only [stepFn, bitOf, Function.comp_def]
        simp only [Nat.unpair_pair, seqCons_def]
        by_cases h : χ (Nat.pair 0 (revSeq n) + 1) = 1 <;> simp [h]
    exact heq ▸ hrec
  let f : ℕ → ℕ := fun n ↦ (revSeq (n + 1) - 1).unpair.1
  have hf_mem : f ∈ M.seqs :=
    (harith _ hu1 _ ((harith _ ((harith _ hrev_mem _ ((harith _ hid _ (hc 1)).1)).2.2.2.2.1) _
      (hc 1)).2.1)).2.2.2.2.1
  have hf_eq : ∀ n : ℕ, f n = bitOf (revSeq n) := fun n ↦ by simp [f, revSeq, seqCons_def]
  have hrev_W : ∀ n : ℕ, revSeq n ∈ W_rev := fun n ↦ by
    induction n with
    | zero => exact h0_W
    | succ n ih =>
      dsimp [revSeq, bitOf]; split_ifs with h0
      · exact (hχ_spec _).mpr h0
      · exact (hext_W _ ih).resolve_left fun h0W ↦ h0 ((hχ_spec _).mp h0W)
  have hrev_dec : ∀ n : ℕ, (decodeSeq (revSeq n)).reverse = List.ofFn (fun i : Fin n ↦ f i) := by
    intro n; induction n with
    | zero => simp [revSeq]
    | succ n ih =>
      rw [List.ofFn_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, hf_eq]; simp [revSeq]
  refine ⟨f, hf_mem, fun n ↦ by rw [hf_eq]; dsimp [bitOf]; split_ifs <;> omega, fun n ↦ ?_⟩
  obtain ⟨u, _, huT, hpref⟩ := hrev_W n n; rw [hrev_dec] at hpref
  have hu_enc : T (encodeSeq (decodeSeq u)) = 1 := by rwa [encodeSeq_decodeSeq]
  have hpref_T := (hT_bin (decodeSeq u) hu_enc).2 _ hpref
  rwa [encodeSeq_ofFn_eq_encodeNatPrefix] at hpref_T

/-- Over $\mathsf{RCA}_0^\omega$ with `IsACA0Model M.omegaModel` and total unbounded minimization,
the prefix-encoding map $c \mapsto \overline{g}c$ lies in $\mathcal{S}$ whenever
$g \in \mathcal{S}$. -/
theorem encodeNatPrefix_mem {M : HenkinHierarchy} (hRCA : M.IsRCA0Omega)
    (hACA : IsACA0Model M.omegaModel)
    (hMu : ∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs)
    {g : ℕ → ℕ} (hg : g ∈ M.seqs) : (fun c : ℕ ↦ encodeNatPrefix g c) ∈ M.seqs := by
  rcases hRCA.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩
  have hc := hRCA.hasConstClosure.1
  let G : Set ℕ := {p : ℕ | p.unpair.2 = g p.unpair.1}
  have hG_mem : G ∈ M.omegaModel := by
    have hcomp := (harith _ hg _ hu1).2.2.2.2.1
    refine ⟨_, (harith _ hu2 _ hcomp).2.2.2.2.2.2, fun p ↦ ?_⟩
    simp only [G, Set.mem_ofPred_eq, Function.comp_def]
    split_ifs with h <;> simp [h]
  let E : Set ℕ := {p : ℕ | p.unpair.2 = encodeNatPrefix g p.unpair.1}
  let φ : ArithFormula 1 1 :=
    .and (.eq (.seqLength (.unpair2 (.var 0))) (.unpair1 (.var 0)))
      (.ball (.unpair1 (.var 0))
        (.mem 0 (.pair (.var 0) (.seqGet (.unpair2 (.var 1)) (.var 0)))))
  have hE_mem : E ∈ M.omegaModel := by
    refine hACA.mem_of_arith1 hG_mem φ fun p ↦ ?_
    simp only [E, G, φ, Set.mem_ofPred_eq, ArithFormula.holds_and, ArithFormula.holds_eq,
      ArithFormula.holds_ball, ArithFormula.holds_mem, ArithTerm.eval_seqLength,
      ArithTerm.eval_unpair1, ArithTerm.eval_unpair2, ArithTerm.eval_var, ArithTerm.eval_pair,
      ArithTerm.eval_seqGet, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Nat.unpair_pair]
    constructor
    · intro hp
      refine ⟨by rw [hp, seqLength_encodeNatPrefix], fun i hi ↦ ?_⟩
      simp [hp, seqGet_def, decodeSeq_encodeNatPrefix, List.getD_eq_getElem?_getD, hi]
    · rintro ⟨hlen, hget⟩
      apply decodeSeq_injective
      rw [decodeSeq_encodeNatPrefix]
      refine List.ext_getElem (by simpa [seqLength_def] using hlen) fun i hi₁ hi₂ ↦ ?_
      have hi : i < p.unpair.1 := by simpa using hi₂
      have hgi := hget i hi
      rw [seqGet_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁] at hgi
      simpa using hgi
  obtain ⟨χ, hχM, hχ⟩ := hE_mem
  let h : ℕ → ℕ := fun p ↦ 1 - if χ p = 1 then 1 else 0
  have hh : h ∈ M.seqs :=
    (harith _ (hc 1) _ ((harith _ hχM _ (hc 1)).2.2.2.2.2.2)).2.1
  have htot : ∀ c : ℕ, ∃ s : ℕ, h (Nat.pair c s) = 0 := fun c ↦ by
    refine ⟨encodeNatPrefix g c, ?_⟩
    have h1 : χ (Nat.pair c (encodeNatPrefix g c)) = 1 :=
      (hχ (Nat.pair c (encodeNatPrefix g c))).mp (by simp [E])
    simp [h, h1]
  have heq : unbddMin h = fun c : ℕ ↦ encodeNatPrefix g c := by
    ext c
    have hspec := unbddMin_spec (htot c)
    have h1 : χ (Nat.pair c (unbddMin h c)) = 1 := by
      by_cases hχ1 : χ (Nat.pair c (unbddMin h c)) = 1
      · exact hχ1
      · simp [h, hχ1] at hspec
    simpa [E] using (hχ (Nat.pair c (unbddMin h c))).mpr h1
  exact heq ▸ hMu h hh htot

/-- Every hierarchy modeling `IsZ2Omega` models $(\mathcal{S}^2)$. -/
theorem IsZ2Omega.modelsSuslin2 {M : HenkinHierarchy} (hZ : M.IsZ2Omega) : M.ModelsSuslin2 := by
  obtain ⟨S, hSM, hS1, _⟩ := hZ.2.2.2 1 le_rfl
  exact ⟨S, hSM, isSuslinFunctionalK_one_iff.mp hS1⟩

namespace IsZ2BigOmega

/-- Every hierarchy modeling `IsZ2BigOmega` models $(\exists^2)$. -/
theorem modelsExists2 {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.ModelsExists2 := by
  obtain ⟨E₃, hE₃M, hE₃, _⟩ := hZ.2.2.2.1
  exact ⟨_, hZ.2.2.2.2.2.1 E₃ hE₃M, hE₃.isKleeneExists2_comp⟩

/-- Every hierarchy modeling `IsZ2BigOmega` models $(\mathcal{S}^2)$. -/
theorem modelsSuslin2 {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.ModelsSuslin2 := by
  obtain ⟨E₃, hE₃M, hE₃, _⟩ := hZ.2.2.2.1
  exact ⟨_, hZ.2.2.2.2.2.2.1 E₃ hE₃M, hE₃.isSuslinFunctional_comp⟩

/-- Every hierarchy modeling `IsZ2BigOmega` satisfies `HasArithClosure`. -/
theorem hasArithClosure {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.HasArithClosure :=
  ⟨hZ.2.2.1.isACA0Model, hZ.modelsExists2, hZ.2.1⟩

/-- `IsZ2BigOmega` implies `IsACA0Omega`. -/
theorem isACA0Omega {M} (hZ : IsZ2BigOmega M) : M.IsACA0Omega := ⟨hZ.1, hZ.hasArithClosure⟩

/-- Every hierarchy modeling `IsZ2BigOmega` models every analytical functional
$(\mathcal{S}_k^2)$ ($k \ge 1$) both externally and internally on $\mathcal{M}$. -/
theorem modelsSuslinK {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) {k : ℕ} (hk : 1 ≤ k) :
    M.ModelsSuslinK k := by
  obtain ⟨E₃, hE₃M, hE₃, hE₃On⟩ := hZ.2.2.2.1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    refine ⟨fun f ↦ E₃ (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)),
      hZ.2.2.2.2.2.2.1 E₃ hE₃M, isSuslinFunctionalK_one_iff.mpr hE₃.isSuslinFunctional_comp,
      fun f _ ↦ hE₃.apply_le_one _, fun f hf ↦ ?_⟩
    have hYf := hZ.2.2.2.2.2.2.2.1 E₃ hE₃M f hf
    rw [hE₃On.2 _ hYf]
    simp only [SuslinPredK]
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
    have hle := hE₃.apply_le_one (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)
    have h1 := hE₃.apply_eq_one_iff (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)
    constructor
    · intro hsub n
      have hne := h1.mp (by omega) (fun _ ↦ n)
      omega
    · intro hall
      have heq1 : E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1) = 1 :=
        h1.mpr fun h ↦ by have := hall (h 0); omega
      omega
  | succ j ih =>
    obtain ⟨F, hFM, hF, hFOn⟩ := ih
    refine ⟨suslinStep E₃ F, hZ.2.2.2.2.2.2.2.2.1 E₃ hE₃M F hFM,
      hE₃.isSuslinFunctionalK_suslinStep (Nat.succ_pos j) hF,
      fun f _ ↦ hE₃.apply_le_one _, fun f hf ↦ ?_⟩
    have hYf := hZ.2.2.2.2.2.2.2.2.2 F hFM f hf
    rw [suslinStep_def, hE₃On.2 _ hYf]
    simp only [SuslinPredK]
    refine exists_congr fun g ↦ and_congr_right fun hg ↦ ?_
    have hpref : (fun c : ℕ ↦ encodeNatPrefix g c) ∈ M.seqs :=
      encodeNatPrefix_mem hZ.1 hZ.2.2.1.isACA0Model hZ.2.1 hg
    rcases hZ.1.hasSeqArithClosure with ⟨hid, _, _, harith⟩
    have hq : (fun c : ℕ ↦ f (Nat.pair (encodeNatPrefix g c) c)) ∈ M.seqs :=
      (harith _ hf _ ((harith _ hpref _ hid).2.2.2.2.2.1)).2.2.2.2.1
    have hle := hFOn.1 _ hq
    have h0 := hFOn.2 _ hq
    rw [← h0]; omega

/-- `IsZ2BigOmega` implies `IsZ2Omega`. -/
theorem isZ2Omega {M} (hZ : IsZ2BigOmega M) : M.IsZ2Omega :=
  ⟨hZ.isACA0Omega, hZ.2.2.1, hZ.2.2.2.2.1, fun _ hk ↦ hZ.modelsSuslinK hk⟩

/-- `IsZ2BigOmega` implies `ModelsWKL0`. -/
theorem modelsWKL0 {M} (hZ : IsZ2BigOmega M) : M.ModelsWKL0 := hZ.isACA0Omega.modelsWKL0

end IsZ2BigOmega

/-- If `M.realFuns = Set.univ`, every $A \subseteq \mathbb{R}$ is represented in $\mathcal{M}$. -/
theorem representsRealSet_of_realFuns_eq_univ {M : HenkinHierarchy} (hF : M.realFuns = Set.univ)
    (A : Set ℝ) : M.RepresentsRealSet A := by
  classical
  refine ⟨fun x ↦ if x ∈ A then 1 else 0, hF ▸ Set.mem_univ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

/-- If `M.seqs = Set.univ`, then `M.omegaModel = Set.univ`. -/
theorem omegaModel_eq_univ_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.omegaModel = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun X ↦ ⟨fun n ↦ if n ∈ X then 1 else 0, hS ▸ Set.mem_univ _,
    fun n ↦ by by_cases hn : n ∈ X <;> simp [hn]⟩

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsQFAC01`. -/
theorem modelsQFAC01_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsQFAC01 := by
  classical
  intro Y _ hall; choose Φ _ hΦ using hall
  exact ⟨Φ, fun _ ↦ hS ▸ Set.mem_univ _, hS ▸ Set.mem_univ _, hΦ⟩

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsBddQFAC01`. -/
theorem modelsBddQFAC01_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsBddQFAC01 := by
  classical
  have hmem : ∀ f : ℕ → ℕ, f ∈ M.seqs := fun f ↦ hS.symm ▸ Set.mem_univ f
  intro Y _ N hall
  refine ⟨fun n ↦ if hn : n ≤ N then (hall n hn).choose else fun _ ↦ 0,
    fun _ _ ↦ hmem _, hmem _, fun n hn ↦ ?_⟩
  simp only [dite_eq_left, hn]; exact (hall n hn).choose_spec.2

/-- Every $\omega$-hierarchy over standard $\mathbb{N}$ satisfies $\Sigma$-induction
`ModelsSigmaInd`. -/
theorem modelsSigmaInd (M : HenkinHierarchy) : M.ModelsSigmaInd :=
  fun _ _ h0 hstep n ↦ Nat.rec h0 hstep n

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsSigmaInd`. -/
theorem modelsSigmaInd_of_seqs_eq_univ {M : HenkinHierarchy} (_hS : M.seqs = Set.univ) :
    M.ModelsSigmaInd := modelsSigmaInd M

/-- If `M.seqs = Set.univ` and `M.baireFuns1 = Set.univ`, then `M.HasArithClosure`. -/
theorem hasArithClosure_of_seqs_baireFuns1_eq_univ {M : HenkinHierarchy}
    (hS : M.seqs = Set.univ) (hB₁ : M.baireFuns1 = Set.univ) : M.HasArithClosure :=
  ⟨omegaModel_eq_univ_of_seqs_eq_univ hS ▸ isACA0Model_univ,
    ⟨kleeneExists2, hB₁ ▸ Set.mem_univ _, isKleeneExists2_kleeneExists2⟩,
    fun _ _ _ ↦ hS ▸ Set.mem_univ _⟩

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsRCA0Omega`. -/
theorem isRCA0Omega_top : (⊤ : HenkinHierarchy).IsRCA0Omega := by simp

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsZ2BigOmega`. -/
theorem isZ2BigOmega_top : (⊤ : HenkinHierarchy).IsZ2BigOmega := by
  refine ⟨isRCA0Omega_top, fun _ _ _ ↦ trivial,
    omegaModel_eq_univ_of_seqs_eq_univ (M := ⊤) rfl ▸ isZ2Model_univ,
    ⟨kleeneExists3, trivial, isKleeneExists3_kleeneExists3,
      fun Y _ ↦ kleeneExists3_le_one Y, fun Y _ ↦ by simp⟩,
    fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsACA0Omega`. -/
theorem isACA0Omega_top : (⊤ : HenkinHierarchy).IsACA0Omega := isZ2BigOmega_top.isACA0Omega

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsZ2Omega`. -/
theorem isZ2Omega_top : (⊤ : HenkinHierarchy).IsZ2Omega := isZ2BigOmega_top.isZ2Omega

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsWKL0`. -/
theorem modelsWKL0_top : (⊤ : HenkinHierarchy).ModelsWKL0 := isZ2BigOmega_top.modelsWKL0

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsWKL0`. -/
theorem modelsWKL0_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsWKL0 := by rw [modelsWKL0_iff, hS]; exact modelsWKL0_top

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsQFAC01`. -/
theorem modelsQFAC01_top : (⊤ : HenkinHierarchy).ModelsQFAC01 := modelsQFAC01_of_seqs_eq_univ rfl

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsBddQFAC01`. -/
theorem modelsBddQFAC01_top : (⊤ : HenkinHierarchy).ModelsBddQFAC01 :=
  modelsBddQFAC01_of_seqs_eq_univ rfl

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsSigmaInd`. -/
theorem modelsSigmaInd_top : (⊤ : HenkinHierarchy).ModelsSigmaInd := modelsSigmaInd ⊤

/-- `⊥` refutes `HasConstClosure`. -/
theorem not_hasConstClosure_bot : ¬ (⊥ : HenkinHierarchy).HasConstClosure := fun h ↦ h.1 0

/-- `⊥` refutes `HasSeqArithClosure`. -/
theorem not_hasSeqArithClosure_bot : ¬ (⊥ : HenkinHierarchy).HasSeqArithClosure := fun h ↦ h.1

/-- `⊥` refutes `HasBaireEvalClosure`. -/
theorem not_hasBaireEvalClosure_bot : ¬ (⊥ : HenkinHierarchy).HasBaireEvalClosure := fun h ↦ h.1 0

/-- `⊥` refutes `HasRealRingClosure`. -/
theorem not_hasRealRingClosure_bot : ¬ (⊥ : HenkinHierarchy).HasRealRingClosure := fun h ↦ h.1 0

/-- `⊥` ($\mathcal{M}_\emptyset$) refutes `IsRCA0Omega` and all comprehension subsystems. -/
theorem not_isRCA0Omega_bot : ¬ (⊥ : HenkinHierarchy).IsRCA0Omega := fun h ↦ h.1.1 0

/-- `⊥` refutes `ModelsExists2`. -/
theorem not_modelsExists2_bot : ¬ (⊥ : HenkinHierarchy).ModelsExists2 := fun ⟨_, h, _⟩ ↦ h

/-- `⊥` refutes `HasArithClosure`. -/
theorem not_hasArithClosure_bot : ¬ (⊥ : HenkinHierarchy).HasArithClosure :=
  fun h ↦ not_modelsExists2_bot h.2.1

/-- `⊥` refutes `IsACA0Omega`. -/
theorem not_isACA0Omega_bot : ¬ (⊥ : HenkinHierarchy).IsACA0Omega := fun h ↦ not_isRCA0Omega_bot h.1

/-- `⊥` refutes `ModelsSuslin2`. -/
theorem not_modelsSuslin2_bot : ¬ (⊥ : HenkinHierarchy).ModelsSuslin2 := fun ⟨_, h, _⟩ ↦ h

/-- `⊥` refutes `IsZ2Omega`. -/
theorem not_isZ2Omega_bot : ¬ (⊥ : HenkinHierarchy).IsZ2Omega := fun h ↦ not_isACA0Omega_bot h.1

/-- `⊥` refutes `IsZ2BigOmega`. -/
theorem not_isZ2BigOmega_bot : ¬ (⊥ : HenkinHierarchy).IsZ2BigOmega := fun h ↦ h.1.1.1 0

/-- Single-carrier modification of `⊥` refuting `HasRealSeqEvalClosure`. -/
theorem exists_not_hasRealSeqEvalClosure : ∃ M : HenkinHierarchy, ¬ M.HasRealSeqEvalClosure :=
  ⟨⟨∅, ∅, {fun _ ↦ 0}, ∅, ∅, ∅, ∅⟩, fun h ↦ h.1 (fun _ ↦ 0) (Set.mem_singleton _) 0⟩

/-- Single-carrier modification of `⊥` refuting `HasRealFunClosure`. -/
theorem exists_not_hasRealFunClosure : ∃ M : HenkinHierarchy, ¬ M.HasRealFunClosure :=
  ⟨⟨∅, {0}, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ h.2.2.2 0 (Set.mem_singleton 0)⟩

/-- Single-carrier modification of `⊥` refuting `HasCantorBinaryClosure`. -/
theorem exists_not_hasCantorBinaryClosure : ∃ M : HenkinHierarchy, ¬ M.HasCantorBinaryClosure :=
  ⟨⟨{fun _ ↦ 0}, ∅, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ (h.1 (fun _ ↦ 0) (Set.mem_singleton _)).1⟩

/-- Single-carrier modification of `⊥` refuting `HasPrimRecMuClosure`. -/
theorem exists_not_hasPrimRecMuClosure : ∃ M : HenkinHierarchy, ¬ M.HasPrimRecMuClosure :=
  ⟨⟨{fun _ ↦ 0}, ∅, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ h.2.2.2.1 (fun _ ↦ 0) (Set.mem_singleton _)⟩

/-- Counterhierarchy with singleton sequence carrier `{allZeroTree}` refuting `ModelsWKL0`. -/
def allZeroTreeHierarchy : HenkinHierarchy := ⟨{allZeroTree}, ∅, ∅, ∅, ∅, ∅, ∅⟩

/-- `allZeroTreeHierarchy` refutes `ModelsWKL0`. -/
theorem not_modelsWKL0_allZeroTreeHierarchy : ¬ allZeroTreeHierarchy.ModelsWKL0 := by
  intro h
  obtain ⟨f, hf, hbr⟩ := h allZeroTree (Set.mem_singleton _) isCodedBinaryTree_allZeroTree
    isInfiniteCodedTree_allZeroTree
  rw [Set.mem_singleton_iff.mp hf] at hbr; exact not_isBinaryBranch_allZeroTree_self hbr

/-- Separating hierarchy modeling `IsACA0Omega` and `ModelsSuslin2` (with full lower carriers)
while omitting $(\mathcal{S}_2^2)$ and hence refuting `IsZ2Omega`. -/
noncomputable def suslinOnlyHierarchy : HenkinHierarchy :=
  ⟨Set.univ, Set.univ, Set.univ, Set.univ,
    {kleeneExists2, suslinFunctional} ∪ Set.range (fun k (f : ℕ → ℕ) ↦ f k), Set.univ, ∅⟩

/-- Strict separation: `IsACA0Omega ∧ ModelsSuslin2` does not imply `IsZ2Omega`. -/
theorem exists_isACA0Omega_modelsSuslin2_not_isZ2Omega :
    ∃ M : HenkinHierarchy, M.IsACA0Omega ∧ M.ModelsSuslin2 ∧ ¬ M.IsZ2Omega := by
  refine ⟨suslinOnlyHierarchy, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
      ⟨trivial, trivial, trivial, fun _ _ _ _ ↦ by simp [suslinOnlyHierarchy]⟩,
      ⟨fun k ↦ Or.inr ⟨k, rfl⟩, trivial, fun _ _ _ _ ↦ trivial⟩,
      ⟨fun _ ↦ trivial, fun _ _ _ _ ↦ by simp [suslinOnlyHierarchy]⟩,
      ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩,
      ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
      ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
      ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
        fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩⟩,
      omegaModel_eq_univ_of_seqs_eq_univ (M := suslinOnlyHierarchy) rfl ▸ isACA0Model_univ,
      ⟨kleeneExists2, Or.inl (Set.mem_insert _ _), isKleeneExists2_kleeneExists2⟩,
      fun _ _ _ ↦ trivial⟩
  · exact ⟨suslinFunctional, Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
      isSuslinFunctional_suslinFunctional⟩
  · intro hZ
    obtain ⟨F, hFM, hF, _⟩ := hZ.2.2.2 2 (by omega)
    have hF0 : F (fun _ ↦ 0) = 1 := by
      have hle := hF.1 (fun _ ↦ 0)
      have hne : F (fun _ ↦ 0) ≠ 0 := fun h0 ↦ by
        obtain ⟨_, _, hnot⟩ := (hF.2 (fun _ ↦ 0)).mp h0
        exact hnot ⟨fun _ ↦ 0, Set.mem_univ _, fun _ ↦ rfl⟩
      omega
    have hF1 : F (fun _ ↦ 1) = 0 := (hF.2 (fun _ ↦ 1)).mpr
      ⟨fun _ ↦ 0, Set.mem_univ _, fun ⟨_, _, h⟩ ↦ one_ne_zero (h 0)⟩
    rcases hFM with (rfl | rfl) | ⟨k, rfl⟩
    · have hk1 : kleeneExists2 (fun _ ↦ 1) = 1 :=
        (kleeneExists2_eq_one_iff _).mpr fun _ ↦ one_ne_zero
      omega
    · have hs0 : suslinFunctional (fun _ ↦ 0) = 0 :=
        (suslinFunctional_eq_zero_iff _).mpr ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
      omega
    · exact zero_ne_one hF0

/-- Separating hierarchy modeling `IsZ2Omega` while having empty type-3 carrier and hence refuting
`IsZ2BigOmega`. -/
def z2OmegaOnlyHierarchy : HenkinHierarchy :=
  ⟨Set.univ, Set.univ, Set.univ, Set.univ, Set.univ, Set.univ, ∅⟩

/-- Strict separation: `IsZ2Omega` does not imply `IsZ2BigOmega`. -/
theorem exists_isZ2Omega_not_isZ2BigOmega :
    ∃ M : HenkinHierarchy, M.IsZ2Omega ∧ ¬ M.IsZ2BigOmega := by
  refine ⟨z2OmegaOnlyHierarchy, ?_, fun h ↦ by obtain ⟨_, hE, _⟩ := h.2.2.2.1; exact hE⟩
  refine ⟨⟨⟨⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
    ⟨trivial, trivial, trivial, fun _ _ _ _ ↦ by simp [z2OmegaOnlyHierarchy]⟩,
    ⟨fun _ ↦ trivial, trivial, fun _ _ _ _ ↦ trivial⟩,
    ⟨fun _ ↦ trivial, fun _ _ _ _ ↦ by simp [z2OmegaOnlyHierarchy]⟩,
    ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩,
    ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
    ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
    ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
      fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩⟩,
    hasArithClosure_of_seqs_baireFuns1_eq_univ rfl rfl⟩,
    omegaModel_eq_univ_of_seqs_eq_univ (M := z2OmegaOnlyHierarchy) rfl ▸ isZ2Model_univ,
    fun _ _ ↦ trivial,
    fun k _ ↦ ⟨suslinFunctionalK k, trivial, isSuslinFunctionalK_suslinFunctionalK k,
      fun f _ ↦ (isSuslinFunctionalK_suslinFunctionalK k).1 f,
      fun f _ ↦ (isSuslinFunctionalK_suslinFunctionalK k).2 f⟩⟩

section CountableZ2BigOmegaModel

private def natSetOfSeq (χ : ℕ → ℕ) : Set ℕ := {n : ℕ | χ n = 1}

private noncomputable def seqOfNatSet (X : Set ℕ) (n : ℕ) : ℕ := by
  classical exact if n ∈ X then 1 else 0

private lemma natSetOfSeq_seqOfNatSet (X : Set ℕ) : natSetOfSeq (seqOfNatSet X) = X := by
  ext n; simp only [natSetOfSeq, seqOfNatSet, Set.mem_ofPred_eq]
  split_ifs with h <;> simp [h]

private noncomputable def skolemExists3 (Y : (ℕ → ℕ) → ℕ) : ℕ → ℕ := by
  classical exact if h : ∃ f : ℕ → ℕ, Y f = 0 then Classical.choose h else fun _ ↦ 0

private noncomputable def skolemTV {m k : ℕ} (φ : FullArithFormula m (k + 1)) (v : Fin m → ℕ)
    (Y : Fin k → Set ℕ) : Set ℕ := by
  classical
  exact if h : ∃ X : Set ℕ, φ.Holds Set.univ v (Fin.cons X Y) then Classical.choose h else ∅

private def IsCountableHierarchy (H : HenkinHierarchy) : Prop :=
  H.seqs.Countable ∧ H.reals.Countable ∧ H.realSeqs.Countable ∧ H.realFuns.Countable ∧
    H.baireFuns1.Countable ∧ H.baireFuns2.Countable ∧ H.type3Funs.Countable

private noncomputable def dlsBase : HenkinHierarchy := ⟨∅, ∅, ∅, ∅, ∅, ∅, {kleeneExists3}⟩

private lemma isCountableHierarchy_dlsBase : IsCountableHierarchy dlsBase :=
  ⟨Set.countable_empty, Set.countable_empty, Set.countable_empty, Set.countable_empty,
    Set.countable_empty, Set.countable_empty, Set.countable_singleton _⟩

private def dlsSeqsArith (H : HenkinHierarchy) : Set (ℕ → ℕ) :=
  Set.range (fun c : ℕ ↦ fun _ : ℕ ↦ c) ∪
  ({id, fun n : ℕ ↦ n.unpair.1, fun n : ℕ ↦ n.unpair.2} : Set (ℕ → ℕ)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ p.1 n + p.2 n) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ p.1 n - p.2 n) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ p.1 n * p.2 n) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ min (p.1 n) (p.2 n)) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 ∘ p.2) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ Nat.pair (p.1 n) (p.2 n)) '' (H.seqs ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun n ↦ if p.1 n = p.2 n then 1 else 0) '' (H.seqs ×ˢ H.seqs))

private noncomputable def dlsSeqsMisc (H : HenkinHierarchy) : Set (ℕ → ℕ) :=
  ((fun p : ((ℕ → ℕ) → ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 p.2) '' (H.baireFuns2 ×ˢ H.seqs)) ∪
  ((fun x : ℝ ↦ cantorToSeq (MeasureTheory.realToCantor x)) '' H.reals) ∪
  ((fun u : ℕ → ℝ ↦ fun m : ℕ ↦
      cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) '' H.realSeqs) ∪
  ((fun p : (ℕ → ℕ) × (ℕ × ℕ) ↦ Function.update p.1 p.2.1 p.2.2) ''
    (H.seqs ×ˢ (Set.univ : Set (ℕ × ℕ)))) ∪
  ((fun p : ℕ × (ℕ → ℕ) ↦ fun n : ℕ ↦ Nat.rec p.1 (fun k y ↦ p.2 (Nat.pair k y)) n) ''
    ((Set.univ : Set ℕ) ×ˢ H.seqs)) ∪
  ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ bddMin p.1 p.2) '' (H.seqs ×ˢ H.seqs)) ∪
  (unbddMin '' H.seqs)

private noncomputable def dlsSeqsSkolem (H : HenkinHierarchy) : Set (ℕ → ℕ) :=
  (skolemExists3 '' H.baireFuns1) ∪
  Set.range (fun t : (k : ℕ) × FullArithFormula 1 k × (Fin k → H.seqs) ↦
    seqOfNatSet (t.2.1.comprehensionSet Set.univ (fun i ↦ natSetOfSeq (t.2.2 i).1))) ∪
  Set.range (fun t : (m : ℕ) × (k : ℕ) × FullArithFormula m (k + 1) ×
      (Fin m → ℕ) × (Fin k → H.seqs) ↦
    seqOfNatSet (skolemTV t.2.2.1 t.2.2.2.1 (fun i ↦ natSetOfSeq (t.2.2.2.2 i).1)))

private noncomputable def dlsStep (H : HenkinHierarchy) : HenkinHierarchy where
  seqs := H.seqs ∪ dlsSeqsArith H ∪ dlsSeqsMisc H ∪ dlsSeqsSkolem H
  reals :=
    H.reals ∪ Set.range (Rat.cast : ℚ → ℝ) ∪
    ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' (H.reals ×ˢ H.reals)) ∪
    ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' (H.reals ×ˢ H.reals)) ∪
    ((fun p : ℝ × ℝ ↦ p.1 * p.2) '' (H.reals ×ˢ H.reals)) ∪
    ((fun p : (ℕ → ℝ) × ℕ ↦ p.1 p.2) '' (H.realSeqs ×ˢ (Set.univ : Set ℕ))) ∪
    ((fun p : (ℝ → ℝ) × ℝ ↦ p.1 p.2) '' (H.realFuns ×ˢ H.reals)) ∪
    ((fun f : ℕ → ℕ ↦ MeasureTheory.binaryCantorToReal (seqToCantor f)) '' H.seqs) ∪
    ((fun f : ℕ → ℕ ↦ cantorToIcc (seqToCantor f)) '' H.seqs)
  realSeqs :=
    H.realSeqs ∪ ((fun r : ℝ ↦ fun _ : ℕ ↦ r) '' H.reals) ∪
    ((fun p : (ℕ → ℝ) × (ℕ → ℕ) ↦ p.1 ∘ p.2) '' (H.realSeqs ×ˢ H.seqs)) ∪
    ((fun p : (ℝ → ℝ) × (ℕ → ℝ) ↦ p.1 ∘ p.2) '' (H.realFuns ×ˢ H.realSeqs)) ∪
    ((fun f : ℕ → ℕ ↦ fun n : ℕ ↦ (f n : ℝ)) '' H.seqs) ∪
    ((fun p : ((ℕ → ℝ) × ℕ) × ℝ ↦ Function.update p.1.1 p.1.2 p.2) ''
      ((H.realSeqs ×ˢ (Set.univ : Set ℕ)) ×ˢ H.reals))
  realFuns :=
    H.realFuns ∪
    ((fun p : ℝ × ℝ ↦ fun x : ℝ ↦ max 0 (min (x - p.1) (p.2 - x))) '' (H.reals ×ˢ H.reals)) ∪
    ((fun c : ℝ ↦ fun x : ℝ ↦ |x - c|) '' H.reals)
  baireFuns1 :=
    H.baireFuns1 ∪ Set.range (fun k : ℕ ↦ fun f : ℕ → ℕ ↦ f k) ∪
    ((fun E₃ : ((ℕ → ℕ) → ℕ) → ℕ ↦ fun f ↦ E₃ (fun g ↦ f (g 0))) '' H.type3Funs) ∪
    ((fun E₃ : ((ℕ → ℕ) → ℕ) → ℕ ↦
        fun f ↦ E₃ (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1))) ''
      H.type3Funs) ∪
    ((fun p : (((ℕ → ℕ) → ℕ) → ℕ) × (ℕ → ℕ) ↦
        fun g ↦ 1 - p.1 (fun h ↦ 1 - min (p.2 (encodeNatPrefix g (h 0))) 1)) ''
      (H.type3Funs ×ˢ H.seqs)) ∪
    ((fun p : (((ℕ → ℕ) → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) ↦ suslinStep p.1 p.2) ''
      (H.type3Funs ×ˢ H.baireFuns1)) ∪
    ((fun p : ((ℕ → ℕ) → ℕ) × (ℕ → ℕ) ↦
        fun g ↦ 1 - p.1 (fun c ↦ p.2 (Nat.pair (encodeNatPrefix g c) c))) ''
      (H.baireFuns1 ×ˢ H.seqs))
  baireFuns2 :=
    H.baireFuns2 ∪ {(fun (f : ℕ → ℕ) (n : ℕ) ↦ f n)} ∪
    ((fun F : (ℕ → ℕ) → ℕ ↦ fun (h : ℕ → ℕ) (n : ℕ) ↦ F (fun k ↦ h (Nat.pair n k))) ''
      H.baireFuns1)
  type3Funs := H.type3Funs

private lemma le_dlsStep (H : HenkinHierarchy) : H ≤ dlsStep H := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_rfl⟩ <;> intro x hx <;>
    simp only [dlsStep, Set.mem_union] <;> tauto

private lemma isCountableHierarchy_dlsStep {H : HenkinHierarchy} (hH : IsCountableHierarchy H) :
    IsCountableHierarchy (dlsStep H) := by
  rcases hH with ⟨hS, hR, hRS, hRF, hB1, hB2, hT3⟩
  have : Countable H.seqs := Set.countable_coe_iff.mpr hS
  have hN : (Set.univ : Set ℕ).Countable := Set.to_countable _
  have hNN : (Set.univ : Set (ℕ × ℕ)).Countable := Set.to_countable _
  have hSS := hS.prod hS
  have hArith : (dlsSeqsArith H).Countable :=
    ((((((((Set.countable_range _).union (Set.to_countable _)).union (hSS.image _)).union
      (hSS.image _)).union (hSS.image _)).union (hSS.image _)).union (hSS.image _)).union
      (hSS.image _)).union (hSS.image _)
  have hMisc : (dlsSeqsMisc H).Countable :=
    (((((((hB2.prod hS).image _).union (hR.image _)).union (hRS.image _)).union
      ((hS.prod hNN).image _)).union ((hN.prod hS).image _)).union (hSS.image _)).union
      (hS.image _)
  have hSkolem : (dlsSeqsSkolem H).Countable :=
    ((hB1.image _).union (Set.countable_range _)).union (Set.countable_range _)
  refine ⟨((hS.union hArith).union hMisc).union hSkolem, ?_, ?_, ?_, ?_, ?_, hT3⟩
  · exact (((((((hR.union (Set.countable_range _)).union ((hR.prod hR).image _)).union
      ((hR.prod hR).image _)).union ((hR.prod hR).image _)).union ((hRS.prod hN).image _)).union
      ((hRF.prod hR).image _)).union (hS.image _)).union (hS.image _)
  · exact ((((hRS.union (hR.image _)).union ((hRS.prod hS).image _)).union
      ((hRF.prod hRS).image _)).union (hS.image _)).union (((hRS.prod hN).prod hR).image _)
  · exact (hRF.union ((hR.prod hR).image _)).union (hR.image _)
  · exact (((((hB1.union (Set.countable_range _)).union (hT3.image _)).union
      (hT3.image _)).union ((hT3.prod hS).image _)).union ((hT3.prod hB1).image _)).union
      ((hB1.prod hS).image _)
  · exact (hB2.union (Set.countable_singleton _)).union (hB1.image _)

private noncomputable def dlsChain (n : ℕ) : HenkinHierarchy := dlsStep^[n] dlsBase

private lemma dlsChain_mono : Monotone dlsChain :=
  monotone_nat_of_le_succ fun n ↦ by
    simpa [dlsChain, Function.iterate_succ_apply'] using le_dlsStep _

private lemma isCountableHierarchy_dlsChain (n : ℕ) : IsCountableHierarchy (dlsChain n) := by
  induction n with
  | zero => exact isCountableHierarchy_dlsBase
  | succ n ih =>
    simpa [dlsChain, Function.iterate_succ_apply'] using isCountableHierarchy_dlsStep ih

private noncomputable def dlsModel : HenkinHierarchy := ⨆ n : ℕ, dlsChain n

private lemma dlsModel_seqs : dlsModel.seqs = ⋃ n : ℕ, (dlsChain n).seqs := by
  simp [dlsModel, iSup, sSup_seqs]
private lemma dlsModel_reals : dlsModel.reals = ⋃ n : ℕ, (dlsChain n).reals := by
  simp [dlsModel, iSup, sSup_reals]
private lemma dlsModel_realSeqs : dlsModel.realSeqs = ⋃ n : ℕ, (dlsChain n).realSeqs := by
  simp [dlsModel, iSup, sSup_realSeqs]
private lemma dlsModel_realFuns : dlsModel.realFuns = ⋃ n : ℕ, (dlsChain n).realFuns := by
  simp [dlsModel, iSup, sSup_realFuns]
private lemma dlsModel_baireFuns1 : dlsModel.baireFuns1 = ⋃ n : ℕ, (dlsChain n).baireFuns1 := by
  simp [dlsModel, iSup, sSup_baireFuns1]
private lemma dlsModel_baireFuns2 : dlsModel.baireFuns2 = ⋃ n : ℕ, (dlsChain n).baireFuns2 := by
  simp [dlsModel, iSup, sSup_baireFuns2]
private lemma dlsModel_type3Funs : dlsModel.type3Funs = ⋃ n : ℕ, (dlsChain n).type3Funs := by
  simp [dlsModel, iSup, sSup_type3Funs]

private lemma dlsChain_le_dlsModel (n : ℕ) : dlsChain n ≤ dlsModel := le_iSup dlsChain n

private lemma dls_stage2 {α β} {p : HenkinHierarchy → Set α} {q : HenkinHierarchy → Set β}
    (hp : Monotone p) (hq : Monotone q) {a b}
    (ha : a ∈ ⋃ n, p (dlsChain n)) (hb : b ∈ ⋃ n, q (dlsChain n)) :
    ∃ N, a ∈ p (dlsChain N) ∧ b ∈ q (dlsChain N) := by
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp ha
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hb
  exact ⟨max n₁ n₂, hp (dlsChain_mono (le_max_left _ _)) hn₁,
    hq (dlsChain_mono (le_max_right _ _)) hn₂⟩

private lemma exists_stage_fin_seqs {k : ℕ} {χ : Fin k → ℕ → ℕ} (hχ : ∀ i, χ i ∈ dlsModel.seqs) :
    ∃ N : ℕ, ∀ i : Fin k, χ i ∈ (dlsChain N).seqs := by
  induction k with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hχ 0)
    obtain ⟨N, hN⟩ := ih fun i ↦ hχ i.succ
    refine ⟨max n₀ N, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact (dlsChain_mono (le_max_left n₀ N)).1 hn₀
    | succ j => exact (dlsChain_mono (le_max_right n₀ N)).1 (hN j)

private lemma mem_dlsModel_seqs_of_step {n : ℕ} {f : ℕ → ℕ} (hf : f ∈ (dlsStep (dlsChain n)).seqs) :
    f ∈ dlsModel.seqs :=
  (dlsChain_le_dlsModel (n + 1)).1 (by simpa [dlsChain, Function.iterate_succ_apply'] using hf)

private lemma mem_dlsModel_reals_of_step {n : ℕ} {x : ℝ} (hx : x ∈ (dlsStep (dlsChain n)).reals) :
    x ∈ dlsModel.reals :=
  (dlsChain_le_dlsModel (n + 1)).2.1 (by simpa [dlsChain, Function.iterate_succ_apply'] using hx)

private lemma mem_dlsModel_realSeqs_of_step {n : ℕ} {u : ℕ → ℝ}
    (hu : u ∈ (dlsStep (dlsChain n)).realSeqs) : u ∈ dlsModel.realSeqs :=
  (dlsChain_le_dlsModel (n + 1)).2.2.1 (by simpa [dlsChain, Function.iterate_succ_apply'] using hu)

private lemma mem_dlsModel_realFuns_of_step {n : ℕ} {F : ℝ → ℝ}
    (hF : F ∈ (dlsStep (dlsChain n)).realFuns) : F ∈ dlsModel.realFuns :=
  (dlsChain_le_dlsModel (n + 1)).2.2.2.1
    (by simpa [dlsChain, Function.iterate_succ_apply'] using hF)

private lemma mem_dlsModel_baireFuns1_of_step {n : ℕ} {F : (ℕ → ℕ) → ℕ}
    (hF : F ∈ (dlsStep (dlsChain n)).baireFuns1) : F ∈ dlsModel.baireFuns1 :=
  (dlsChain_le_dlsModel (n + 1)).2.2.2.2.1
    (by simpa [dlsChain, Function.iterate_succ_apply'] using hF)

private lemma mem_dlsModel_baireFuns2_of_step {n : ℕ} {Y : (ℕ → ℕ) → ℕ → ℕ}
    (hY : Y ∈ (dlsStep (dlsChain n)).baireFuns2) : Y ∈ dlsModel.baireFuns2 :=
  (dlsChain_le_dlsModel (n + 1)).2.2.2.2.2.1
    (by simpa [dlsChain, Function.iterate_succ_apply'] using hY)

private lemma dlsModel_isRCA0Omega : dlsModel.IsRCA0Omega := by
  have mS : Monotone HenkinHierarchy.seqs := fun _ _ h ↦ h.1
  have mR : Monotone HenkinHierarchy.reals := fun _ _ h ↦ h.2.1
  have mRS : Monotone HenkinHierarchy.realSeqs := fun _ _ h ↦ h.2.2.1
  have mRF : Monotone HenkinHierarchy.realFuns := fun _ _ h ↦ h.2.2.2.1
  have mB2 : Monotone HenkinHierarchy.baireFuns2 := fun _ _ h ↦ h.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c; refine mem_dlsModel_seqs_of_step (n := 0) ?_
    simp only [dlsStep, dlsSeqsArith, Set.mem_union, Set.mem_range]; tauto
  · intro r hr; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_reals ▸ hr)
    refine mem_dlsModel_realSeqs_of_step (n := n) ?_
    simp only [dlsStep, Set.mem_union, Set.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hn, rfl⟩))))
  · refine mem_dlsModel_seqs_of_step (n := 0) ?_
    simp only [dlsStep, dlsSeqsArith, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine mem_dlsModel_seqs_of_step (n := 0) ?_
    simp only [dlsStep, dlsSeqsArith, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine mem_dlsModel_seqs_of_step (n := 0) ?_
    simp only [dlsStep, dlsSeqsArith, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro f hf g hg
    obtain ⟨N, hfN, hgN⟩ := dls_stage2 mS mS (dlsModel_seqs ▸ hf) (dlsModel_seqs ▸ hg)
    have hfg : (f, g) ∈ (dlsChain N).seqs ×ˢ (dlsChain N).seqs := ⟨hfN, hgN⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem_dlsModel_seqs_of_step (n := N) ?_ <;>
      simp only [dlsStep, dlsSeqsArith, Set.mem_union]
    · refine Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))))
      exact Or.inl (Or.inr ⟨_, hfg, rfl⟩)
    · refine Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))
      exact Or.inl (Or.inr ⟨_, hfg, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hfg, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hfg, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨_, hfg, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨_, hfg, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨_, hfg, rfl⟩)))
  · intro k; refine mem_dlsModel_baireFuns1_of_step (n := 0) ?_
    simp only [dlsStep, Set.mem_union, Set.mem_range]; tauto
  · refine mem_dlsModel_baireFuns2_of_step (n := 0) ?_
    simp only [dlsStep, Set.mem_union, Set.mem_singleton_iff]; tauto
  · intro Y hY f hf
    obtain ⟨N, hYN, hfN⟩ := dls_stage2 mB2 mS (dlsModel_baireFuns2 ▸ hY) (dlsModel_seqs ▸ hf)
    refine mem_dlsModel_seqs_of_step (n := N) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    refine Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))
    exact Or.inl ⟨(Y, f), ⟨hYN, hfN⟩, rfl⟩
  · intro q; refine mem_dlsModel_reals_of_step (n := 0) ?_
    simp only [dlsStep, Set.mem_union, Set.mem_range]; tauto
  · intro a ha b hb
    obtain ⟨N, haN, hbN⟩ := dls_stage2 mR mR (dlsModel_reals ▸ ha) (dlsModel_reals ▸ hb)
    have hab : (a, b) ∈ (dlsChain N).reals ×ˢ (dlsChain N).reals := ⟨haN, hbN⟩
    refine ⟨?_, ?_, ?_⟩ <;> refine mem_dlsModel_reals_of_step (n := N) ?_ <;>
      simp only [dlsStep, Set.mem_union]
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hab, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hab, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hab, rfl⟩))))
  · intro u hu m; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_realSeqs ▸ hu)
    refine mem_dlsModel_reals_of_step (n := n) ?_
    simp only [dlsStep, Set.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(u, m), ⟨hn, trivial⟩, rfl⟩)))
  · intro u hu i hi
    obtain ⟨N, huN, hiN⟩ := dls_stage2 mRS mS (dlsModel_realSeqs ▸ hu) (dlsModel_seqs ▸ hi)
    refine mem_dlsModel_realSeqs_of_step (n := N) ?_
    simp only [dlsStep, Set.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(u, i), ⟨huN, hiN⟩, rfl⟩)))
  · intro F hF x hx
    obtain ⟨N, hFN, hxN⟩ := dls_stage2 mRF mR (dlsModel_realFuns ▸ hF) (dlsModel_reals ▸ hx)
    refine mem_dlsModel_reals_of_step (n := N) ?_
    simp only [dlsStep, Set.mem_union]
    exact Or.inl (Or.inl (Or.inr ⟨(F, x), ⟨hFN, hxN⟩, rfl⟩))
  · intro F hF u hu
    obtain ⟨N, hFN, huN⟩ := dls_stage2 mRF mRS (dlsModel_realFuns ▸ hF) (dlsModel_realSeqs ▸ hu)
    refine mem_dlsModel_realSeqs_of_step (n := N) ?_
    simp only [dlsStep, Set.mem_union]
    exact Or.inl (Or.inl (Or.inr ⟨(F, u), ⟨hFN, huN⟩, rfl⟩))
  · intro a ha b hb
    obtain ⟨N, haN, hbN⟩ := dls_stage2 mR mR (dlsModel_reals ▸ ha) (dlsModel_reals ▸ hb)
    refine mem_dlsModel_realFuns_of_step (n := N) ?_
    simp only [dlsStep, Set.mem_union]; exact Or.inl (Or.inr ⟨(a, b), ⟨haN, hbN⟩, rfl⟩)
  · intro c hc; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_reals ▸ hc)
    refine mem_dlsModel_realFuns_of_step (n := n) ?_
    simp only [dlsStep, Set.mem_union]; exact Or.inr ⟨c, hn, rfl⟩
  · intro f hf; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hf)
    refine ⟨mem_dlsModel_reals_of_step (n := n) ?_, mem_dlsModel_reals_of_step (n := n) ?_⟩
    · simp only [dlsStep, Set.mem_union]; exact Or.inl (Or.inr ⟨f, hn, rfl⟩)
    · simp only [dlsStep, Set.mem_union]; exact Or.inr ⟨f, hn, rfl⟩
  · intro x hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_reals ▸ hx.2)
    refine mem_dlsModel_seqs_of_step (n := n) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩)))))))
  · intro u hu; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_realSeqs ▸ hu)
    refine mem_dlsModel_seqs_of_step (n := n) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hn, rfl⟩))))))
  · intro f hf k v; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hf)
    refine mem_dlsModel_seqs_of_step (n := n) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨(f, (k, v)), ⟨hn, trivial⟩, rfl⟩)))))
  · intro a step hstep; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hstep)
    refine mem_dlsModel_seqs_of_step (n := n) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨(a, step), ⟨trivial, hn⟩, rfl⟩))))
  · intro b hb h hh
    obtain ⟨N, hbN, hhN⟩ := dls_stage2 mS mS (dlsModel_seqs ▸ hb) (dlsModel_seqs ▸ hh)
    refine mem_dlsModel_seqs_of_step (n := N) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inr ⟨(b, h), ⟨hbN, hhN⟩, rfl⟩)))
  · intro f hf; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hf)
    refine mem_dlsModel_realSeqs_of_step (n := n) ?_
    simp only [dlsStep, Set.mem_union]; exact Or.inl (Or.inr ⟨f, hn, rfl⟩)
  · intro u hu k r hr
    obtain ⟨N, huN, hrN⟩ := dls_stage2 mRS mR (dlsModel_realSeqs ▸ hu) (dlsModel_reals ▸ hr)
    refine mem_dlsModel_realSeqs_of_step (n := N) ?_
    simp only [dlsStep, Set.mem_union]; exact Or.inr ⟨((u, k), r), ⟨⟨huN, trivial⟩, hrN⟩, rfl⟩

private lemma dlsModel_isZ2Model : IsZ2Model dlsModel.omegaModel := by
  have hTV : ∀ {m k : ℕ} (φ : FullArithFormula m (k + 1)) (v : Fin m → ℕ) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ dlsModel.omegaModel) → (∃ X : Set ℕ, φ.Holds Set.univ v (Fin.cons X Y)) →
      ∃ X ∈ dlsModel.omegaModel, φ.Holds Set.univ v (Fin.cons X Y) := by
    intro m k φ v Y hY hex
    have hY' : ∀ i : Fin k, ∃ χ ∈ dlsModel.seqs, natSetOfSeq χ = Y i := fun i ↦ by
      rw [dlsModel.omegaModel_eq_image_seqs] at hY; exact hY i
    choose χ hχM hχeq using hY'
    obtain ⟨N, hN⟩ := exists_stage_fin_seqs hχM
    let W := skolemTV φ v (fun i ↦ natSetOfSeq (χ i))
    have hW_mem : W ∈ dlsModel.omegaModel := by
      rw [dlsModel.omegaModel_eq_image_seqs]
      refine ⟨seqOfNatSet W, ?_, natSetOfSeq_seqOfNatSet W⟩
      refine mem_dlsModel_seqs_of_step (n := N) ?_
      simp only [dlsStep, dlsSeqsSkolem, Set.mem_union]
      exact Or.inr (Or.inr ⟨⟨m, k, φ, v, fun i ↦ ⟨χ i, hN i⟩⟩, rfl⟩)
    refine ⟨W, hW_mem, ?_⟩
    have hYeq : (fun i ↦ natSetOfSeq (χ i)) = Y := funext hχeq
    have hW_spec : φ.Holds Set.univ v (Fin.cons (skolemTV φ v Y) Y) := by
      unfold skolemTV; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    simpa [W, hYeq] using hW_spec
  refine ⟨⟨fun _ ↦ 0, dlsModel_isRCA0Omega.hasConstClosure.1 0, fun _ ↦ by simp⟩,
    fun {k} φ Y hY ↦ ?_⟩
  have hY' : ∀ i : Fin k, ∃ χ ∈ dlsModel.seqs, natSetOfSeq χ = Y i := fun i ↦ by
    rw [dlsModel.omegaModel_eq_image_seqs] at hY; exact hY i
  choose χ hχM hχeq using hY'
  obtain ⟨N, hN⟩ := exists_stage_fin_seqs hχM
  have heq : φ.comprehensionSet dlsModel.omegaModel Y =
      φ.comprehensionSet Set.univ (fun i ↦ natSetOfSeq (χ i)) := by
    ext n; simp only [FullArithFormula.mem_comprehensionSet_iff]
    rw [FullArithFormula.holds_iff_univ_of_tarskiVaught hTV φ ![n] hY, funext hχeq]
  rw [heq, dlsModel.omegaModel_eq_image_seqs]
  refine ⟨seqOfNatSet (φ.comprehensionSet Set.univ (fun i ↦ natSetOfSeq (χ i))), ?_,
    natSetOfSeq_seqOfNatSet _⟩
  refine mem_dlsModel_seqs_of_step (n := N) ?_
  simp only [dlsStep, dlsSeqsSkolem, Set.mem_union]
  exact Or.inr (Or.inl (Or.inr ⟨⟨k, φ, fun i ↦ ⟨χ i, hN i⟩⟩, rfl⟩))

private lemma dlsModel_isZ2BigOmega : dlsModel.IsZ2BigOmega := by
  have mS : Monotone HenkinHierarchy.seqs := fun _ _ h ↦ h.1
  have mB1 : Monotone HenkinHierarchy.baireFuns1 := fun _ _ h ↦ h.2.2.2.2.1
  have mT3 : Monotone HenkinHierarchy.type3Funs := fun _ _ h ↦ h.2.2.2.2.2.2
  refine ⟨dlsModel_isRCA0Omega, ?_, dlsModel_isZ2Model, ?_, ?_⟩
  · intro h hh _; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_seqs ▸ hh)
    refine mem_dlsModel_seqs_of_step (n := n) ?_
    simp only [dlsStep, dlsSeqsMisc, Set.mem_union]; exact Or.inl (Or.inr (Or.inr ⟨h, hn, rfl⟩))
  · refine ⟨kleeneExists3, (dlsChain_le_dlsModel 0).2.2.2.2.2.2 (Set.mem_singleton _),
      isKleeneExists3_kleeneExists3, fun Y _ ↦ kleeneExists3_le_one Y, fun Y hY ↦ ?_⟩
    rw [kleeneExists3_eq_zero_iff]
    refine ⟨fun hex ↦ ?_, fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_baireFuns1 ▸ hY)
    refine ⟨skolemExists3 Y, mem_dlsModel_seqs_of_step (n := n) ?_, ?_⟩
    · simp only [dlsStep, dlsSeqsSkolem, Set.mem_union]; exact Or.inr (Or.inl (Or.inl ⟨Y, hn, rfl⟩))
    · unfold skolemExists3; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F hF; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_baireFuns1 ▸ hF)
      refine mem_dlsModel_baireFuns2_of_step (n := n) ?_
      simp only [dlsStep, Set.mem_union]; exact Or.inr ⟨F, hn, rfl⟩
    · intro E₃ hE₃; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_type3Funs ▸ hE₃)
      refine mem_dlsModel_baireFuns1_of_step (n := n) ?_
      simp only [dlsStep, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨E₃, hn, rfl⟩))))
    · intro E₃ hE₃; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (dlsModel_type3Funs ▸ hE₃)
      refine mem_dlsModel_baireFuns1_of_step (n := n) ?_
      simp only [dlsStep, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨E₃, hn, rfl⟩)))
    · intro E₃ hE₃ f hf
      obtain ⟨N, hE₃N, hfN⟩ := dls_stage2 mT3 mS (dlsModel_type3Funs ▸ hE₃) (dlsModel_seqs ▸ hf)
      refine mem_dlsModel_baireFuns1_of_step (n := N) ?_
      simp only [dlsStep, Set.mem_union]
      exact Or.inl (Or.inl (Or.inr ⟨(E₃, f), ⟨hE₃N, hfN⟩, rfl⟩))
    · intro E₃ hE₃ F hF
      obtain ⟨N, hE₃N, hFN⟩ :=
        dls_stage2 mT3 mB1 (dlsModel_type3Funs ▸ hE₃) (dlsModel_baireFuns1 ▸ hF)
      refine mem_dlsModel_baireFuns1_of_step (n := N) ?_
      simp only [dlsStep, Set.mem_union]; exact Or.inl (Or.inr ⟨(E₃, F), ⟨hE₃N, hFN⟩, rfl⟩)
    · intro F hF f hf
      obtain ⟨N, hFN, hfN⟩ := dls_stage2 mB1 mS (dlsModel_baireFuns1 ▸ hF) (dlsModel_seqs ▸ hf)
      refine mem_dlsModel_baireFuns1_of_step (n := N) ?_
      simp only [dlsStep, Set.mem_union]; exact Or.inr ⟨(F, f), ⟨hFN, hfN⟩, rfl⟩

end CountableZ2BigOmegaModel

/-- **Downward Löwenheim–Skolem theorem for $\mathsf{Z}_2^\Omega$**: there exists a Henkin
hierarchy modeling `IsZ2BigOmega` whose sequence, real, and second-order $\omega$-model carriers
are all countable. -/
theorem exists_countable_isZ2BigOmega :
    ∃ M : HenkinHierarchy, M.IsZ2BigOmega ∧ M.seqs.Countable ∧ M.reals.Countable ∧
      M.omegaModel.Countable := by
  have hS : dlsModel.seqs.Countable :=
    dlsModel_seqs ▸ Set.countable_iUnion fun n ↦ (isCountableHierarchy_dlsChain n).1
  have hR : dlsModel.reals.Countable :=
    dlsModel_reals ▸ Set.countable_iUnion fun n ↦ (isCountableHierarchy_dlsChain n).2.1
  have hO : dlsModel.omegaModel.Countable := dlsModel.omegaModel_eq_image_seqs ▸ hS.image _
  exact ⟨dlsModel, dlsModel_isZ2BigOmega, hS, hR, hO⟩

/-- $\mathsf{Z}_2^\Omega$ does not force $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$. -/
theorem exists_isZ2BigOmega_seqs_ne_univ :
    ∃ M : HenkinHierarchy, M.IsZ2BigOmega ∧ M.seqs ≠ Set.univ := by
  obtain ⟨M, hZ, hS, _, _⟩ := exists_countable_isZ2BigOmega
  refine ⟨M, hZ, fun huniv ↦ ?_⟩
  rw [huniv] at hS
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injective.mp hS
  exact not_exists_injective_cantor ⟨fun α ↦ g ⟨cantorToSeq α, trivial⟩,
    fun α β h ↦ injective_cantorToSeq (congrArg Subtype.val (hg h))⟩

/-- $\mathsf{Z}_2^\Omega$ does not force $\mathcal{M}_2(\mathcal{M}) = \mathcal{P}(\mathbb{N})$. -/
theorem exists_isZ2BigOmega_omegaModel_ne_univ :
    ∃ M : HenkinHierarchy, M.IsZ2BigOmega ∧ M.omegaModel ≠ Set.univ := by
  obtain ⟨M, hZ, _, _, hO⟩ := exists_countable_isZ2BigOmega
  refine ⟨M, hZ, fun huniv ↦ ?_⟩
  rw [huniv] at hO
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injective.mp hO
  exact Function.cantor_injective (fun X : Set ℕ ↦ g ⟨X, trivial⟩)
    (fun X Y h ↦ congrArg Subtype.val (hg h))

/-- $\mathsf{Z}_2^\Omega$ does not force $\mathcal{R} = \mathbb{R}$. -/
theorem exists_isZ2BigOmega_reals_ne_univ :
    ∃ M : HenkinHierarchy, M.IsZ2BigOmega ∧ M.reals ≠ Set.univ := by
  obtain ⟨M, hZ, _, hR, _⟩ := exists_countable_isZ2BigOmega
  refine ⟨M, hZ, fun huniv ↦ ?_⟩
  rw [huniv] at hR
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injective.mp hR
  exact not_exists_injective_cantor ⟨fun α ↦ g ⟨cantorToIcc α, trivial⟩,
    fun α β h ↦ injective_cantorToIcc (congrArg Subtype.val (hg h))⟩

end HenkinHierarchy

/-- The $n$-th unit spike sequence $\mathbf{e}_n : \mathbb{N} \to \mathbb{N}$. -/
def spikeSeq (n k : ℕ) : ℕ := if k = n then 1 else 0

/-- Evaluating `spikeSeq n` at $n$ returns $1$. -/
@[simp, grind =] theorem spikeSeq_self (n : ℕ) : spikeSeq n n = 1 := by simp [spikeSeq]

/-- Evaluating `spikeSeq n` at $k \ne n$ returns $0$. -/
theorem spikeSeq_eq_zero_of_ne {n k : ℕ} (h : k ≠ n) : spikeSeq n k = 0 := by simp [spikeSeq, h]

namespace HenkinHierarchy

/-- Spike-sequence counterhierarchy refuting `ModelsBddQFAC01` and `ModelsQFAC01` (while still
satisfying `ModelsSigmaInd`). -/
def spikeHierarchy : HenkinHierarchy := ⟨Set.range spikeSeq, ∅, ∅, ∅, ∅, {fun f n ↦ 1 - f n}, ∅⟩

private lemma spikeSeq_pair_contradiction {m : ℕ} {Φ : ℕ → ℕ → ℕ}
    (hm0 : spikeSeq m (Nat.pair 0 0) = Φ 0 0) (hm1 : spikeSeq m (Nat.pair 1 1) = Φ 1 1)
    (h0 : 1 - Φ 0 0 = 0) (h1 : 1 - Φ 1 1 = 0) : False := by
  have heq0 : Nat.pair 0 0 = m := by
    by_contra hne; have h := spikeSeq_eq_zero_of_ne hne; omega
  have heq1 : Nat.pair 1 1 = m := by
    by_contra hne; have h := spikeSeq_eq_zero_of_ne hne; omega
  have heq : Nat.pair 0 0 = Nat.pair 1 1 := heq0.trans heq1.symm
  simp at heq

/-- `spikeHierarchy` refutes `ModelsBddQFAC01`. -/
theorem not_modelsBddQFAC01_spikeHierarchy : ¬ spikeHierarchy.ModelsBddQFAC01 := by
  intro hAC
  obtain ⟨Φ, _, ⟨m, hm⟩, hY⟩ := hAC (fun f n ↦ 1 - f n) (Set.mem_singleton _) 1
    (fun n _ ↦ ⟨spikeSeq n, ⟨n, rfl⟩, by simp⟩)
  exact spikeSeq_pair_contradiction
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 0 0))
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 1 1))
    (hY 0 (Nat.zero_le 1)) (hY 1 le_rfl)

/-- `spikeHierarchy` refutes `ModelsQFAC01`. -/
theorem not_modelsQFAC01_spikeHierarchy : ¬ spikeHierarchy.ModelsQFAC01 := by
  intro hAC
  obtain ⟨Φ, _, ⟨m, hm⟩, hY⟩ := hAC (fun f n ↦ 1 - f n) (Set.mem_singleton _)
    fun n ↦ ⟨spikeSeq n, ⟨n, rfl⟩, by simp⟩
  exact spikeSeq_pair_contradiction
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 0 0))
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 1 1))
    (hY 0) (hY 1)

end HenkinHierarchy

end SubsystemImplicationsAndCountermodels
