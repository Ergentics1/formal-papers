module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.Basic
public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.CurveGenus
public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.OrbitCounts
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination

/-!
# Fricke–Ogg Elliptic Orbits, Hurwitz Class Numbers, and Moonshine Signatures

Reusable Layer 3 elliptic-orbit and orbifold-signature theory for the moonshine groups
$\Gamma_0(N)^+$ ($N > 0$ squarefree), bridging the computable combinatorial formulas directly to
the genuine geometric objects of `(moonshineGroup N).detOnePSLImage` and
`moonshineCurve N := (moonshineGroup N).detOnePSLImage.CompactifiedQuotient` (via
`OrbitStructure`, `OrbitCounts`, and `CurveGenus`).

## Main declarations

- `ModularForm.fastHurwitzClassNumber`, `ModularForm.hurwitzClassNumber_eq_fastHurwitzClassNumber`:
  verified $O(D)$ evaluator for `TauCeti.hurwitzClassNumber`.
- `ModularForm.IsTraceZeroAtkinLehner`, `ModularForm.traceZeroAtkinLehnerEquivForm`,
  `ModularForm.isTraceZeroAtkinLehner_conj`, `ModularForm.atkinLehnerGL_smul_root_eq_self`:
  trace-zero Atkin–Lehner matrices, quadratic forms of discriminant $-4e$, and $\mathbb{H}$ roots.
- `ModularForm.gamma0Elliptic2Count`, `ModularForm.gamma0Elliptic3Count`,
  `ModularForm.atkinLehnerElliptic2Contrib`, `ModularForm.moonshineEllipticOrders`,
  `ModularForm.moonshineGenusRat`, `ModularForm.moonshineGenus`: computable counts and genus.
- **Geometric bridges** (`atkinLehnerElliptic2Contrib_eq_card`,
  `moonshineElliptic{2,3,4,6}Count_eq_card`, `count_moonshineEllipticOrders_eq_card`,
  `finsum_ellipticOrbits_moonshineGroup_eq_list_sum`, `moonshineGenusRat_eq_genus_moonshineCurve`,
  `moonshineGenus_eq_genus_moonshineCurve`,
  `oneCuspGaussBonnetVolume_moonshineSignature_eq_covolume_of_squarefree`): exact non-circular
  identification of every combinatorial count, elliptic order list, and genus with the actual
  stabilizer orbits and algebraic function-field genus `TauCeti.genus ℂ (MeromorphicFunction
  (moonshineCurve N))` of $X_0(N)^+$.
- `ModularForm.riemannHurwitz_gamma0_moonshine`, `ModularForm.moonshineSignature_{one,two,three,
  five,six,195}`, and geometric witnesses `ModularForm.moonshineCurve_signature_{one,two,three,
  five,six,195}`.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Complex Matrix Matrix.SpecialLinearGroup Real Subgroup UpperHalfPlane
open PaperLib.AutomorphicForm TauCeti.RiemannSurface
open scoped MatrixGroups TauCeti.ExactDivisor

/-! ### Fast verified evaluator for `TauCeti.hurwitzClassNumber` -/

section FastHurwitz

/-- Contribution to $H(D)$ from reduced forms with leading coefficient $a$ and middle coefficient
$\pm b$ ($1 \le a \le \sqrt{D/3}$, $0 \le b \le a$). -/
def fastReducedTerm (D a b : ℕ) : ℚ :=
  let num := D + b * b; let den := 4 * a
  if num % den = 0 then
    let c := num / den
    if a ≤ c then
      if b = 0 ∧ a = c then 1 / 2 else if b = a ∧ a = c then 1 / 3
      else if 0 < b ∧ b < a ∧ a < c then 2 else 1
    else 0
  else 0

/-- Fast $O(D)$ evaluator for `TauCeti.hurwitzClassNumber D`. -/
def fastHurwitzClassNumber (D : ℕ) : ℚ :=
  if D = 0 then -1 / 12
  else ∑ a ∈ Finset.Icc 1 (D / 3).sqrt, ∑ b ∈ Finset.Icc 0 a, fastReducedTerm D a b

/-- Defining formula for `ModularForm.fastHurwitzClassNumber`. -/
lemma fastHurwitzClassNumber_def (D : ℕ) :
    fastHurwitzClassNumber D =
      if D = 0 then -1 / 12
      else ∑ a ∈ Finset.Icc 1 (D / 3).sqrt, ∑ b ∈ Finset.Icc 0 a, fastReducedTerm D a b := rfl

private lemma reducedForms_fiber_sum {D a b : ℕ} (hD : D ≠ 0) (ha : 1 ≤ a) (hba : b ≤ a) :
    ∑ f ∈ (TauCeti.reducedForms D).filter (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)),
      TauCeti.reducedFormWeight f = fastReducedTerm D a b := by
  have hmem_iff : ∀ f : TauCeti.BinaryQuadraticForm ℤ,
      f ∈ (TauCeti.reducedForms D).filter (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)) ↔
        f.a = (a : ℤ) ∧ (f.b = (b : ℤ) ∨ f.b = -(b : ℤ)) ∧
        (f.b ^ 2 - 4 * f.a * f.c = -(D : ℤ)) ∧ TauCeti.IsReducedForm f := fun f ↦ by
    simp only [Finset.mem_filter, TauCeti.mem_reducedForms hD, Prod.mk.injEq,
      TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    refine ⟨fun ⟨⟨hd, hr⟩, ha', hb'⟩ ↦ ?_, fun ⟨ha', hb', hd, hr⟩ ↦ ⟨⟨hd, hr⟩, by omega, ?_⟩⟩
    · have := TauCeti.a_pos_of_mem_reducedForms ((TauCeti.mem_reducedForms hD).mpr ⟨hd, hr⟩)
      exact ⟨by omega, by rcases Int.natAbs_eq f.b with h1 | h1 <;> omega, hd, hr⟩
    · rcases hb' with h1 | h1 <;> simp [h1]
  dsimp only [fastReducedTerm]
  set num := D + b * b; set den := 4 * a; set c := num / den
  by_cases hmod : num % den = 0
  · have hmulZ : 4 * (a : ℤ) * (c : ℤ) = (D : ℤ) + (b : ℤ) ^ 2 := by
      have hmul : 4 * a * c = D + b ^ 2 := by
        simpa [den, num, c, mul_assoc, sq] using Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      exact_mod_cast hmul
    have hc_uniq : ∀ f : TauCeti.BinaryQuadraticForm ℤ, f.a = (a : ℤ) →
        (f.b = (b : ℤ) ∨ f.b = -(b : ℤ)) → f.b ^ 2 - 4 * f.a * f.c = -(D : ℤ) →
        f.c = (c : ℤ) := fun f ha' hb' hd ↦ by
      have hsq : f.b ^ 2 = (b : ℤ) ^ 2 := by rcases hb' with h | h <;> simp [h]
      exact mul_left_cancel₀ (by positivity : (4 : ℤ) * (a : ℤ) ≠ 0)
        (by rw [ha', hsq] at hd; linarith)
    simp only [hmod, ↓reduceIte]
    by_cases hac : a ≤ c
    · simp only [hac, ↓reduceIte]
      let fp : TauCeti.BinaryQuadraticForm ℤ := ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩
      let fm : TauCeti.BinaryQuadraticForm ℤ := ⟨(a : ℤ), -(b : ℤ), (c : ℤ)⟩
      have hfp_mem : fp ∈ (TauCeti.reducedForms D).filter
          (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)) := (hmem_iff fp).mpr ⟨rfl, Or.inl rfl,
        by dsimp [fp]; linarith, TauCeti.isReducedForm_iff.mpr
          ⟨by dsimp [fp]; rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hba,
           by dsimp [fp]; exact_mod_cast hac, fun _ ↦ Nat.cast_nonneg b⟩⟩
      by_cases hstrict : 0 < b ∧ b < a ∧ a < c
      · have hfm_mem : fm ∈ (TauCeti.reducedForms D).filter
            (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)) := (hmem_iff fm).mpr ⟨rfl, Or.inr rfl,
          by dsimp [fm]; linarith, TauCeti.isReducedForm_iff.mpr
            ⟨by dsimp [fm]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hba,
             by dsimp [fm]; exact_mod_cast hac, fun h ↦ by
               dsimp [fm] at h; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg b)] at h; omega⟩⟩
        have hfilt : (TauCeti.reducedForms D).filter
            (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)) = {fp, fm} := by
          ext f; rw [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨ha', hb', hd, _⟩ ↦ ?_, fun h ↦ h.elim
            (fun h ↦ h ▸ (hmem_iff fp).mp hfp_mem) (fun h ↦ h ▸ (hmem_iff fm).mp hfm_mem)⟩
          have hc' := hc_uniq f ha' hb' hd
          rcases hb' with h | h
          · left; ext <;> assumption
          · right; ext <;> assumption
        have hne : fp ≠ fm := fun h ↦ by have := congrArg (·.b) h; dsimp [fp, fm] at this; omega
        rw [hfilt, Finset.sum_pair hne,
          TauCeti.reducedFormWeight_eq_one (by dsimp [fp]; omega) (by dsimp [fp]; omega),
          TauCeti.reducedFormWeight_eq_one (by dsimp [fm]; omega) (by dsimp [fm]; omega)]
        split_ifs <;> first | omega | norm_num
      · have hfilt : (TauCeti.reducedForms D).filter
            (fun f ↦ (f.a.toNat, f.b.natAbs) = (a, b)) = {fp} := by
          ext f; rw [hmem_iff, Finset.mem_singleton]
          refine ⟨fun ⟨ha', hb', hd, hr⟩ ↦ ?_, fun h ↦ h ▸ (hmem_iff fp).mp hfp_mem⟩
          have hc' := hc_uniq f ha' hb' hd
          have hfb : f.b = (b : ℤ) := by
            rcases hb' with h | h
            · exact h
            · by_cases hb0 : b = 0
              · simp [h, hb0]
              · rw [TauCeti.isReducedForm_iff] at hr
                have hnn : 0 ≤ -(b : ℤ) := h ▸ hr.2.2 (by
                  rw [h, abs_neg, abs_of_nonneg (Nat.cast_nonneg b), ha', hc']
                  rcases (show b = a ∨ a = c by omega) with hEq | hEq <;> simp [hEq])
                omega
          ext <;> assumption
        rw [hfilt, Finset.sum_singleton]; by_cases h0 : b = 0 ∧ a = c
        · simp [fp, h0.1, h0.2]
        · by_cases h3 : b = a ∧ a = c
          · have hc0 : (c : ℤ) ≠ 0 := by omega
            simp [fp, h3.1, h3.2, show c ≠ 0 by omega, TauCeti.reducedFormWeight_self_self_self hc0]
          · simp only [h0, h3, hstrict, ↓reduceIte]
            exact TauCeti.reducedFormWeight_eq_one (by dsimp [fp]; omega) (by dsimp [fp]; omega)
    · simp only [hac, ↓reduceIte]
      rw [Finset.filter_eq_empty_iff.mpr fun f hf hEq ↦ ?_, Finset.sum_empty]
      obtain ⟨ha', hb', hd, hr⟩ := (hmem_iff f).mp (Finset.mem_filter.mpr ⟨hf, hEq⟩)
      have hc' := hc_uniq f ha' hb' hd; rw [TauCeti.isReducedForm_iff, ha', hc'] at hr; omega
  · simp only [hmod, ↓reduceIte]
    rw [Finset.filter_eq_empty_iff.mpr fun f hf hEq ↦ ?_, Finset.sum_empty]
    obtain ⟨ha', hb', hd, hr⟩ := (hmem_iff f).mp (Finset.mem_filter.mpr ⟨hf, hEq⟩)
    have hsq : f.b ^ 2 = (b : ℤ) ^ 2 := by rcases hb' with h | h <;> simp [h]
    have hc_nn : 0 ≤ f.c := by rw [TauCeti.isReducedForm_iff] at hr; omega
    lift f.c to ℕ using hc_nn with c'
    exact hmod (Nat.mod_eq_zero_of_dvd ⟨c', (show den * c' = num by
      exact_mod_cast (show ((4 * a * c' : ℕ) : ℤ) = ((D + b * b : ℕ) : ℤ) by
        push_cast; rw [ha', hsq] at hd; linarith)).symm⟩)

/-- `fastHurwitzClassNumber D` agrees identically with `TauCeti.hurwitzClassNumber D`. -/
theorem hurwitzClassNumber_eq_fastHurwitzClassNumber (D : ℕ) :
    TauCeti.hurwitzClassNumber D = fastHurwitzClassNumber D := by
  by_cases hD : D = 0
  · subst hD; rfl
  rw [TauCeti.hurwitzClassNumber_of_ne_zero hD, fastHurwitzClassNumber_def, ite_eq_right hD]
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (D / 3).sqrt).biUnion
    fun a ↦ (Finset.Icc 0 a).image fun b ↦ (a, b)
  have hmaps : ∀ f ∈ TauCeti.reducedForms D, (f.a.toNat, f.b.natAbs) ∈ S := fun f hf ↦ by
    obtain ⟨hd, hr⟩ := (TauCeti.mem_reducedForms hD).mp hf
    have hpos : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hf
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd
    rw [TauCeti.isReducedForm_iff] at hr
    have hba : f.b.natAbs ≤ f.a.toNat := by
      exact_mod_cast (show (f.b.natAbs : ℤ) ≤ (f.a.toNat : ℤ) by
        rw [Int.natCast_natAbs, Int.toNat_of_nonneg hpos.le]; exact hr.1)
    have h3 : 3 * f.a.toNat ^ 2 ≤ D := by
      have hsq : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hpos]; exact hr.1)
      have hac : f.a ^ 2 ≤ f.a * f.c := by nlinarith [hr.2.1]
      exact_mod_cast (show (3 * f.a.toNat ^ 2 : ℤ) ≤ D by
        rw [Int.toNat_of_nonneg hpos.le]; linarith)
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    exact ⟨f.a.toNat, ⟨by omega, Nat.le_sqrt.mpr (by rw [← sq]; omega)⟩,
      f.b.natAbs, ⟨Nat.zero_le _, hba⟩, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_biUnion fun a₁ _ a₂ _ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, hEq⟩ := hp2; exact hne (congrArg Prod.fst hEq).symm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  exact Finset.sum_congr rfl fun b hb ↦
    reducedForms_fiber_sum hD (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).2

end FastHurwitz

/-! ### Trace-zero Atkin–Lehner matrices and `TauCeti.BinaryQuadraticForm.ofMatrix` -/

section TraceZeroAtkinLehner

/-- Trace-zero Atkin–Lehner matrix of level $N$ and determinant $e$: integral matrix $M$ with
`TauCeti.IsAtkinLehnerMatrix N e M` and $\mathrm{tr}(M) = 0$. -/
def IsTraceZeroAtkinLehner (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  TauCeti.IsAtkinLehnerMatrix N e M ∧ M.trace = 0

/-- Defining formula for `ModularForm.IsTraceZeroAtkinLehner`. -/
lemma isTraceZeroAtkinLehner_def (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsTraceZeroAtkinLehner N e M = (TauCeti.IsAtkinLehnerMatrix N e M ∧ M.trace = 0) := rfl

/-- Characterization of `ModularForm.IsTraceZeroAtkinLehner`. -/
@[simp, grind =] theorem isTraceZeroAtkinLehner_iff (N e : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsTraceZeroAtkinLehner N e M ↔ TauCeti.IsAtkinLehnerMatrix N e M ∧ M.trace = 0 := Iff.rfl

/-- Positive witness: the Fricke matrix is trace-zero Atkin–Lehner of level $N$, det $N$. -/
theorem isTraceZeroAtkinLehner_fricke (N : ℕ) :
    IsTraceZeroAtkinLehner N N (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then (N : ℤ) else 0) :=
  ⟨⟨by simp, by simp, by simp, by rw [Matrix.det_fin_two]; simp⟩,
    by rw [Matrix.trace_fin_two]; simp⟩

/-- Negative witness: identity matrix has trace $2 \neq 0$ and fails `IsTraceZeroAtkinLehner`. -/
theorem not_isTraceZeroAtkinLehner_one (N e : ℕ) :
    ¬ IsTraceZeroAtkinLehner N e (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun h ↦ by
  have htr := h.2; rw [Matrix.trace_fin_two] at htr; simp at htr

/-- For squarefree $N$ and $e \mid N$ ($e > 0$), $M \in M_2(\mathbb{Z})$ satisfies
`IsTraceZeroAtkinLehner N e M` iff $\mathrm{tr}(M) = 0$, `ofMatrix M` has discriminant $-4e$, and
$N \mid (\mathrm{ofMatrix}\ M).a$. -/
theorem isTraceZeroAtkinLehner_iff_ofMatrix {N e : ℕ} (hsq : Squarefree N) (he : e ∣ N)
    (he_pos : 0 < e) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsTraceZeroAtkinLehner N e M ↔
      M.trace = 0 ∧ (TauCeti.BinaryQuadraticForm.ofMatrix M).discrim = -(4 * (e : ℤ)) ∧
        (N : ℤ) ∣ (TauCeti.BinaryQuadraticForm.ofMatrix M).a := by
  rw [TauCeti.BinaryQuadraticForm.ofMatrix_a]
  constructor
  · rintro ⟨hAL, htr⟩
    exact ⟨htr, by rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, htr, hAL.det_eq]; ring,
      hAL.dvd_apply_one_zero⟩
  · rintro ⟨htr, hdisc, hN⟩
    have hdet : M.det = (e : ℤ) := by
      rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, htr] at hdisc; linarith
    have h11 : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linarith
    have hdet' := hdet; rw [Matrix.det_fin_two, h11] at hdet'
    have he_dvd_sq : (e : ℤ) ∣ (M 0 0) ^ 2 := by
      obtain ⟨k, hk⟩ := (Int.natCast_dvd_natCast.mpr he).trans hN
      exact ⟨-(1 + M 0 1 * k), by rw [hk] at hdet'; linarith⟩
    have he_dvd_00 : (e : ℤ) ∣ M 0 0 := by
      refine Int.natCast_dvd.mpr ?_
      by_cases hm0 : (M 0 0).natAbs = 0
      · simp [hm0]
      rw [← Nat.factorization_le_iff_dvd he_pos.ne' hm0]; intro p
      have hdvdN : e ∣ (M 0 0).natAbs ^ 2 := Int.natCast_dvd_natCast.mp (by
        simpa [sq_abs] using he_dvd_sq)
      have hle := (Nat.factorization_le_iff_dvd he_pos.ne' (pow_ne_zero 2 hm0)).mpr hdvdN p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      have := (Nat.squarefree_iff_factorization_le_one he_pos.ne').mp (hsq.squarefree_of_dvd he) p
      omega
    exact ⟨⟨he_dvd_00, hN, h11 ▸ he_dvd_00.neg_right, hdet⟩, htr⟩

/-- Bijection between trace-zero Atkin–Lehner matrices of squarefree level $N$ and determinant
$e \mid N$ ($e > 0$) and binary quadratic forms of discriminant $-4e$ with $N \mid a$. -/
def traceZeroAtkinLehnerEquivForm {N e : ℕ} (hsq : Squarefree N) (he : e ∣ N) (he_pos : 0 < e) :
    {M : Matrix (Fin 2) (Fin 2) ℤ // IsTraceZeroAtkinLehner N e M} ≃
      {f : TauCeti.BinaryQuadraticForm ℤ // f.discrim = -(4 * (e : ℤ)) ∧ (N : ℤ) ∣ f.a} where
  toFun M :=
    let h := (isTraceZeroAtkinLehner_iff_ofMatrix hsq he he_pos M.1).mp M.2
    ⟨TauCeti.BinaryQuadraticForm.ofMatrix M.1, h.2.1, h.2.2⟩
  invFun f :=
    let M0 := (TauCeti.BinaryQuadraticForm.ofMatrixEquiv 0 (e : ℤ)).symm
      ⟨f.1, by simpa using f.2.1⟩
    ⟨M0.1, (isTraceZeroAtkinLehner_iff_ofMatrix hsq he he_pos M0.1).mpr ⟨M0.2.1,
      by rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, M0.2.1, M0.2.2]; ring,
      by rw [TauCeti.BinaryQuadraticForm.ofMatrix_a]
         simpa [M0, TauCeti.BinaryQuadraticForm.coe_ofMatrixEquiv_symm_apply] using f.2.2⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM : M.1.trace = 0 ∧ M.1.det = (e : ℤ) := ⟨M.2.2, M.2.1.det_eq⟩
    have hsub : (⟨TauCeti.BinaryQuadraticForm.ofMatrix M.1,
        by rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, hM.1, hM.2]⟩ :
        {f : TauCeti.BinaryQuadraticForm ℤ // f.discrim = 0 ^ 2 - 4 * (e : ℤ)}) =
        TauCeti.BinaryQuadraticForm.ofMatrixEquiv 0 (e : ℤ) ⟨M.1, hM⟩ :=
      Subtype.ext (TauCeti.BinaryQuadraticForm.coe_ofMatrixEquiv_apply ⟨M.1, hM⟩).symm
    change ((TauCeti.BinaryQuadraticForm.ofMatrixEquiv 0 (e : ℤ)).symm _ :
      Matrix (Fin 2) (Fin 2) ℤ) = M.1
    rw [hsub, Equiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    let f' : {f : TauCeti.BinaryQuadraticForm ℤ // f.discrim = 0 ^ 2 - 4 * (e : ℤ)} :=
      ⟨f.1, by simpa using f.2.1⟩
    change TauCeti.BinaryQuadraticForm.ofMatrix
      ((TauCeti.BinaryQuadraticForm.ofMatrixEquiv 0 (e : ℤ)).symm f' : _) = f.1
    rw [← TauCeti.BinaryQuadraticForm.coe_ofMatrixEquiv_apply, Equiv.apply_symm_apply]

/-- `traceZeroAtkinLehnerEquivForm` acts on underlying values by
`TauCeti.BinaryQuadraticForm.ofMatrix`. -/
@[simp, grind =] theorem coe_traceZeroAtkinLehnerEquivForm_apply {N e : ℕ} (hsq : Squarefree N)
    (he : e ∣ N) (he_pos : 0 < e)
    (M : {M : Matrix (Fin 2) (Fin 2) ℤ // IsTraceZeroAtkinLehner N e M}) :
    (traceZeroAtkinLehnerEquivForm hsq he he_pos M : TauCeti.BinaryQuadraticForm ℤ) =
      TauCeti.BinaryQuadraticForm.ofMatrix M.1 := rfl

/-- Conjugation by $\gamma \in \Gamma_0(N)$ preserves `IsTraceZeroAtkinLehner N e` ($e \mid N$). -/
theorem isTraceZeroAtkinLehner_conj {N e : ℕ} (he : e ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsTraceZeroAtkinLehner N e M) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    IsTraceZeroAtkinLehner N e
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have heN : (e : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr he
  have hγ10 : (N : ℤ) ∣ γ 1 0 := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  have he_γ10 : (e : ℤ) ∣ γ 1 0 := heN.trans hγ10
  have he_M10 : (e : ℤ) ∣ M 1 0 := heN.trans hM.1.dvd_apply_one_zero
  have hγinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).adjugate := Matrix.SpecialLinearGroup.coe_inv γ
  let C := (γ : Matrix (Fin 2) (Fin 2) ℤ) * M * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have hdvd : (e : ℤ) ∣ C 0 0 ∧ (N : ℤ) ∣ C 1 0 ∧ (e : ℤ) ∣ C 1 1 := by
    simp only [C, hγinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_right hM.1.dvd_apply_zero_zero _)
        (dvd_mul_of_dvd_right he_M10 _)) _) (dvd_mul_of_dvd_right he_γ10.neg_right _),
      dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hγ10 _)
          (dvd_mul_of_dvd_right hM.1.dvd_apply_one_zero _)) _)
        (dvd_mul_of_dvd_right hγ10.neg_right _),
      dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left he_γ10 _)
        (dvd_mul_of_dvd_right he_M10 _)) _) (dvd_mul_of_dvd_left (dvd_add
        (dvd_mul_of_dvd_left he_γ10 _) (dvd_mul_of_dvd_right hM.1.dvd_apply_one_one _)) _)⟩
  refine ⟨⟨hdvd.1, hdvd.2.1, hdvd.2.2, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, γ.det_coe, γ⁻¹.det_coe, hM.1.det_eq, one_mul, mul_one]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hm := Matrix.SpecialLinearGroup.coe_mul γ⁻¹ γ
    rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one] at hm; rw [← hm, one_mul, hM.2]

/-- Every trace-zero rescaled Atkin–Lehner matrix squares to $-I_2$ in
$\mathrm{GL}_2(\mathbb{R})$. -/
theorem atkinLehnerGL_sq_eq_neg_one_of_trace_zero {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsTraceZeroAtkinLehner N e M) (he : 0 < e) :
    atkinLehnerGL N e M hM.1 he * atkinLehnerGL N e M hM.1 he = -1 := by
  have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hsq : Real.sqrt e * Real.sqrt e = (e : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg e)
  have htr : (M 0 0 : ℝ) + (M 1 1 : ℝ) = 0 := by
    have ht := hM.2; rw [Matrix.trace_fin_two] at ht; exact_mod_cast ht
  have hdet : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = (e : ℝ) := by
    have hd := hM.1.det_eq; rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
  let g := atkinLehnerGL N e M hM.1 he; ext i j
  change ((g : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, g, atkinLehnerGL_apply,
      Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, neg_zero]
  · rw [div_mul_div_comm, hsq, div_mul_div_comm, hsq, ← add_div, div_eq_iff heR]
    linear_combination M 0 0 * htr - hdet
  · rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_zero_iff]
    exact Or.inl (by linear_combination M 0 1 * htr)
  · rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_zero_iff]
    exact Or.inl (by linear_combination M 1 0 * htr)
  · rw [div_mul_div_comm, hsq, div_mul_div_comm, hsq, ← add_div, div_eq_iff heR]
    linear_combination M 1 1 * htr - hdet

/-- For trace-zero Atkin–Lehner $M$ with $M_{1,0} > 0$, `ofMatrix M` is positive-definite of
discriminant $-4e$. -/
theorem ofMatrix_mem_posDef_of_isTraceZeroAtkinLehner {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsTraceZeroAtkinLehner N e M) (he : 0 < e) (hpos : 0 < M 1 0) :
    have : NeZero (4 * e) := ⟨by omega⟩
    TauCeti.BinaryQuadraticForm.ofMatrix M ∈ TauCeti.BinaryQuadraticForm.posDef (4 * e) := by
  have : NeZero (4 * e) := ⟨by omega⟩
  rw [TauCeti.BinaryQuadraticForm.mem_posDef, TauCeti.BinaryQuadraticForm.discrim_ofMatrix,
    hM.2, hM.1.det_eq, TauCeti.BinaryQuadraticForm.ofMatrix_a]
  exact ⟨by push_cast; ring, hpos⟩

/-- A trace-zero rescaled Atkin–Lehner matrix with $M_{1,0} > 0$ fixes the upper-half-plane root
of `TauCeti.BinaryQuadraticForm.ofMatrix M`. -/
theorem atkinLehnerGL_smul_root_eq_self {N e : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsTraceZeroAtkinLehner N e M) (he : 0 < e) (hpos : 0 < M 1 0) :
    have : NeZero (4 * e) := ⟨by omega⟩
    let f : TauCeti.BinaryQuadraticForm.posDef (4 * e) :=
      ⟨TauCeti.BinaryQuadraticForm.ofMatrix M,
        ofMatrix_mem_posDef_of_isTraceZeroAtkinLehner hM he hpos⟩
    atkinLehnerGL N e M hM.1 he • TauCeti.BinaryQuadraticForm.root f =
      TauCeti.BinaryQuadraticForm.root f := by
  have : NeZero (4 * e) := ⟨by omega⟩
  let f : TauCeti.BinaryQuadraticForm.posDef (4 * e) :=
    ⟨TauCeti.BinaryQuadraticForm.ofMatrix M,
      ofMatrix_mem_posDef_of_isTraceZeroAtkinLehner hM he hpos⟩
  let g := atkinLehnerGL N e M hM.1 he; let z := TauCeti.BinaryQuadraticForm.root f
  have hroot : (M 1 0 : ℂ) * (z : ℂ) ^ 2 + ((M 1 1 : ℂ) - (M 0 0 : ℂ)) * (z : ℂ) +
      -(M 0 1 : ℂ) = 0 := by simpa [f] using (TauCeti.BinaryQuadraticForm.eq_root_iff f z).mp rfl
  have hsq : ((Real.sqrt e : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he)).ne'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_atkinLehnerGL]; norm_num),
    div_eq_iff (UpperHalfPlane.denom_ne_zero g z)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, atkinLehnerGL_apply, Complex.ofReal_div,
    Complex.ofReal_intCast]
  field_simp [hsq]; linear_combination -hroot

end TraceZeroAtkinLehner

/-! ### $\Gamma_0(N)$ elliptic counts, Atkin–Lehner contributions, and moonshine signatures -/

section MoonshineSignature

/-- Computable elliptic order-2 count $\varepsilon_2(\Gamma_0(N))$ for $N \in \mathbb{N}$. -/
def gamma0Elliptic2Count (N : ℕ) : ℕ :=
  if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, if p = 2 then 1 else if p % 4 = 1 then 2 else 0

/-- Computable elliptic order-3 count $\varepsilon_3(\Gamma_0(N))$ for $N \in \mathbb{N}$. -/
def gamma0Elliptic3Count (N : ℕ) : ℕ :=
  if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, if p = 3 then 1 else if p % 3 = 1 then 2 else 0

private lemma one_add_chi4_prime {p : ℕ} (hp : p.Prime) :
    (1 + ZMod.χ₄ (p : ZMod 4) : ℤ) =
      ((if p = 2 then 1 else if p % 4 = 1 then 2 else 0 : ℕ) : ℤ) := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    rw [ite_eq_right hp2, ← ZMod.natCast_mod p 4]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> (rw [h]; decide)

private lemma one_add_legendreSym_three_prime {p : ℕ} (hp : p.Prime) :
    (1 + legendreSym 3 (p : ℤ) : ℤ) =
      ((if p = 3 then 1 else if p % 3 = 1 then 2 else 0 : ℕ) : ℤ) := by
  rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % ((3 : ℕ) : ℤ) = ((p % 3 : ℕ) : ℤ) by omega]
  by_cases hp3 : p = 3
  · subst hp3; norm_num
  · have hndvd : p % 3 ≠ 0 := fun h0 ↦ hp3 <|
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [ite_eq_right hp3]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> rw [h]
    · norm_num
    · decide

/-- `gamma0Elliptic2Count N` equals `Nat.card` of the order-2 elliptic orbits of $\Gamma_0(N)$. -/
theorem gamma0Elliptic2Count_eq_card (N : ℕ) :
    gamma0Elliptic2Count N = Nat.card {q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2} := by
  apply Nat.cast_injective (R := ℤ)
  rw [TauCeti.card_orderTwoElliptic_Gamma0_eq_prod, gamma0Elliptic2Count]; split_ifs
  · simp
  · rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp ↦
      (one_add_chi4_prime (Nat.prime_of_mem_primeFactors hp)).symm

/-- `gamma0Elliptic3Count N` equals `Nat.card` of the order-3 elliptic orbits of $\Gamma_0(N)$. -/
theorem gamma0Elliptic3Count_eq_card (N : ℕ) :
    gamma0Elliptic3Count N = Nat.card {q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3} := by
  apply Nat.cast_injective (R := ℤ)
  rw [TauCeti.card_orderThreeElliptic_Gamma0_eq_prod, gamma0Elliptic3Count]; split_ifs
  · simp
  · rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp ↦
      (one_add_legendreSym_three_prime (Nat.prime_of_mem_primeFactors hp)).symm

/-- Odd-prime splitting factor $\prod_{p \mid (N/e),\, p \neq 2} \frac{1 + (-e/p)}{2}$ in Ogg's
formula for the order-2 elliptic points of $\Gamma_0(N)^+$ fixed by $W_e$. -/
def atkinLehnerSplittingFactor (N e : ℕ) : ℚ :=
  ∏ p ∈ (N / e).primeFactors.erase 2, (1 + (jacobiSym (-(e : ℤ)) p : ℚ)) / 2

/-- Atkin–Lehner involution order-2 elliptic contribution for $e \mid N$ ($e > 1$) in Ogg's
formula for $\Gamma_0(N)^+$, matching `TauCeti.hurwitzClassNumber` via
`atkinLehnerElliptic2Contrib_eq_hurwitzClassNumber`. -/
def atkinLehnerElliptic2Contrib (N e : ℕ) : ℚ :=
  atkinLehnerSplittingFactor N e *
    (if 2 ∣ N / e then (fastHurwitzClassNumber (4 * e) + 2 * fastHurwitzClassNumber e) /
      (2 ^ e.primeFactors.card : ℚ)
    else (if e = 3 then fastHurwitzClassNumber 12 - fastHurwitzClassNumber 3
      else fastHurwitzClassNumber (4 * e)) / (2 ^ (e.primeFactors.card - 1) : ℚ))

/-- Exact identity expressing `atkinLehnerElliptic2Contrib` via `TauCeti.hurwitzClassNumber`. -/
theorem atkinLehnerElliptic2Contrib_eq_hurwitzClassNumber (N e : ℕ) :
    atkinLehnerElliptic2Contrib N e = atkinLehnerSplittingFactor N e *
      (if 2 ∣ N / e then
        (TauCeti.hurwitzClassNumber (4 * e) + 2 * TauCeti.hurwitzClassNumber e) /
          (2 ^ e.primeFactors.card : ℚ)
      else (if e = 3 then TauCeti.hurwitzClassNumber 12 - TauCeti.hurwitzClassNumber 3
        else TauCeti.hurwitzClassNumber (4 * e)) / (2 ^ (e.primeFactors.card - 1) : ℚ)) := by
  simp only [atkinLehnerElliptic2Contrib, hurwitzClassNumber_eq_fastHurwitzClassNumber]

/-- Rational order-2 elliptic point count $\nu_2(\Gamma_0(N)^+)$ for squarefree $N > 0$. -/
def moonshineElliptic2Rat (N : ℕ) : ℚ :=
  (if 2 ∣ N then 0 else (gamma0Elliptic2Count N : ℚ) / (2 ^ N.primeFactors.card : ℚ)) +
    ∑ e ∈ N.divisors.erase 1, atkinLehnerElliptic2Contrib N e

/-- Order-2 elliptic point count $\nu_2(\Gamma_0(N)^+) \in \mathbb{N}$. -/
def moonshineElliptic2Count (N : ℕ) : ℕ := (moonshineElliptic2Rat N).num.toNat

/-- Order-3 elliptic point count $\nu_3(\Gamma_0(N)^+) \in \mathbb{N}$. -/
def moonshineElliptic3Count (N : ℕ) : ℕ :=
  if 3 ∣ N then 0 else gamma0Elliptic3Count N / 2 ^ N.primeFactors.card

/-- Order-4 elliptic point count $\nu_4(\Gamma_0(N)^+) \in \mathbb{N}$ ($W_2$ when $2 \mid N$). -/
def moonshineElliptic4Count (N : ℕ) : ℕ :=
  if 2 ∣ N then gamma0Elliptic2Count N / 2 ^ (N.primeFactors.card - 1) else 0

/-- Order-6 elliptic point count $\nu_6(\Gamma_0(N)^+) \in \mathbb{N}$ ($W_3$ when $3 \mid N$). -/
def moonshineElliptic6Count (N : ℕ) : ℕ :=
  if 3 ∣ N then gamma0Elliptic3Count N / 2 ^ (N.primeFactors.card - 1) else 0

/-- Exact orbifold elliptic-order list of $\Gamma_0(N)^+$ ($2^{\nu_2}, 3^{\nu_3}, 4^{\nu_4},
6^{\nu_6}$). -/
def moonshineEllipticOrders (N : ℕ) : List ℕ :=
  List.replicate (moonshineElliptic2Count N) 2 ++ List.replicate (moonshineElliptic3Count N) 3 ++
    List.replicate (moonshineElliptic4Count N) 4 ++ List.replicate (moonshineElliptic6Count N) 6

/-- Rational Gauss–Bonnet genus formula for the one-cusp moonshine group $\Gamma_0(N)^+$. -/
def moonshineGenusRat (N : ℕ) : ℚ :=
  (1 + (1 / 6 : ℚ) * (∏ p ∈ N.primeFactors, (((p : ℚ) + 1) / 2)) -
    ((moonshineElliptic2Count N : ℚ) / 2 + 2 * (moonshineElliptic3Count N : ℚ) / 3 +
      3 * (moonshineElliptic4Count N : ℚ) / 4 + 5 * (moonshineElliptic6Count N : ℚ) / 6)) / 2

/-- Genus $g(\Gamma_0(N)^+) \in \mathbb{N}$ of the moonshine quotient $X_0(N)^+$. -/
def moonshineGenus (N : ℕ) : ℕ := (moonshineGenusRat N).num.toNat

/-- Rational genus formula for $\Gamma_0(N)$ at squarefree level $N > 0$. -/
def gamma0GenusRat (N : ℕ) : ℚ :=
  1 + (1 / 12 : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) + 1)) -
    (2 ^ N.primeFactors.card : ℚ) / 2 -
    (gamma0Elliptic2Count N : ℚ) / 4 - (gamma0Elliptic3Count N : ℚ) / 3

private lemma two_pow_dvd_prod_primeFactors {N q : ℕ} (hq : q.Prime) (f : ℕ → ℕ)
    (hf1 : f q = 1) (hf2 : ∀ p ∈ N.primeFactors, p ≠ q → 2 ∣ f p) :
    (if q ∣ N then 2 ^ (N.primeFactors.card - 1) else 2 ^ N.primeFactors.card) ∣
      ∏ p ∈ N.primeFactors, f p := by
  by_cases hqN : q ∣ N
  · simp only [hqN, ↓reduceIte]
    by_cases hN0 : N = 0
    · simp [hN0]
    have hqmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, hN0⟩
    rw [← Finset.mul_prod_erase _ _ hqmem, hf1, one_mul]
    simpa [Finset.card_erase_of_mem hqmem] using Finset.prod_dvd_prod_of_dvd
      (s := N.primeFactors.erase q) (fun _ ↦ 2) f
      fun p hp ↦ hf2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  · simp only [hqN, ↓reduceIte]
    simpa using Finset.prod_dvd_prod_of_dvd (s := N.primeFactors) (fun _ ↦ 2) f
      fun p hp ↦ hf2 p hp fun h ↦ hqN (h ▸ Nat.dvd_of_mem_primeFactors hp)

private lemma gamma0Elliptic2Count_dvd (N : ℕ) :
    (if 2 ∣ N then 2 ^ (N.primeFactors.card - 1) else 2 ^ N.primeFactors.card) ∣
      gamma0Elliptic2Count N := by
  rw [gamma0Elliptic2Count]; by_cases h4 : 4 ∣ N
  · simp [h4]
  · simp only [h4, ↓reduceIte]; exact two_pow_dvd_prod_primeFactors Nat.prime_two _ (by simp)
      fun p _ hp2 ↦ by simp only [hp2, ↓reduceIte]; split_ifs <;> simp

private lemma gamma0Elliptic3Count_dvd (N : ℕ) :
    (if 3 ∣ N then 2 ^ (N.primeFactors.card - 1) else 2 ^ N.primeFactors.card) ∣
      gamma0Elliptic3Count N := by
  rw [gamma0Elliptic3Count]; by_cases h9 : 9 ∣ N
  · simp [h9]
  · simp only [h9, ↓reduceIte]; exact two_pow_dvd_prod_primeFactors Nat.prime_three _ (by simp)
      fun p _ hp3 ↦ by simp only [hp3, ↓reduceIte]; split_ifs <;> simp

private lemma cast_div_two_pow {a k : ℕ} (hdvd : 2 ^ k ∣ a) :
    ((a / 2 ^ k : ℕ) : ℚ) = (a : ℚ) / (2 ^ k : ℚ) := by
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_pow, Nat.cast_ofNat]

private lemma two_pow_eq_two_mul_pred {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p ∣ N) :
    (2 ^ N.primeFactors.card : ℚ) = 2 * (2 ^ (N.primeFactors.card - 1) : ℚ) := by
  have := Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hN.ne'⟩⟩
  conv_lhs => rw [show N.primeFactors.card = (N.primeFactors.card - 1) + 1 by omega,
    pow_succ, mul_comm]

/-- **Riemann–Hurwitz cover relation** between $\Gamma_0(N)$ and $\Gamma_0(N)^+$ (degree
$2^{\omega(N)}$ cover) when `moonshineElliptic2Rat N = (moonshineElliptic2Count N : ℚ)`. -/
theorem riemannHurwitz_gamma0_moonshine {N : ℕ} (hN : 0 < N)
    (hν2 : moonshineElliptic2Rat N = (moonshineElliptic2Count N : ℚ)) :
    2 * gamma0GenusRat N - 2 =
      (2 ^ N.primeFactors.card : ℚ) * (2 * moonshineGenusRat N - 2) +
        (2 ^ N.primeFactors.card : ℚ) *
          (∑ e ∈ N.divisors.erase 1, atkinLehnerElliptic2Contrib N e) / 2 +
        (if 2 ∣ N then (gamma0Elliptic2Count N : ℚ) else 0) +
        (if 3 ∣ N then (gamma0Elliptic3Count N : ℚ) else 0) := by
  have hprod : (2 ^ N.primeFactors.card : ℚ) * ∏ p ∈ N.primeFactors, (((p : ℚ) + 1) / 2) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by
    rw [← Finset.prod_const (2 : ℚ), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  have h2term : (2 ^ N.primeFactors.card : ℚ) * ((moonshineElliptic2Count N : ℚ) / 2 +
      3 * (moonshineElliptic4Count N : ℚ) / 4) =
      (gamma0Elliptic2Count N : ℚ) / 2 +
      (2 ^ N.primeFactors.card : ℚ) *
        (∑ e ∈ N.divisors.erase 1, atkinLehnerElliptic2Contrib N e) / 2 +
      (if 2 ∣ N then (gamma0Elliptic2Count N : ℚ) else 0) := by
    rw [← hν2, moonshineElliptic2Rat, moonshineElliptic4Count]
    by_cases h2 : 2 ∣ N
    · simp only [h2, ↓reduceIte, zero_add]
      rw [cast_div_two_pow (by simpa [h2] using gamma0Elliptic2Count_dvd N),
        two_pow_eq_two_mul_pred hN Nat.prime_two h2]
      field_simp [show (2 ^ (N.primeFactors.card - 1) : ℚ) ≠ 0 by positivity]; ring
    · simp only [h2, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, add_zero]
      field_simp [show (2 ^ N.primeFactors.card : ℚ) ≠ 0 by positivity]
  have h3term : (2 ^ N.primeFactors.card : ℚ) * (2 * (moonshineElliptic3Count N : ℚ) / 3 +
      5 * (moonshineElliptic6Count N : ℚ) / 6) =
      2 * (gamma0Elliptic3Count N : ℚ) / 3 +
      (if 3 ∣ N then (gamma0Elliptic3Count N : ℚ) else 0) := by
    rw [moonshineElliptic3Count, moonshineElliptic6Count]
    by_cases h3 : 3 ∣ N
    · simp only [h3, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, zero_add]
      rw [cast_div_two_pow (by simpa [h3] using gamma0Elliptic3Count_dvd N),
        two_pow_eq_two_mul_pred hN Nat.prime_three h3]
      field_simp [show (2 ^ (N.primeFactors.card - 1) : ℚ) ≠ 0 by positivity]; ring
    · simp only [h3, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, add_zero]
      rw [cast_div_two_pow (by simpa [h3] using gamma0Elliptic3Count_dvd N)]
      field_simp [show (2 ^ N.primeFactors.card : ℚ) ≠ 0 by positivity]
  rw [gamma0GenusRat, moonshineGenusRat]
  linear_combination -(1 / 6 : ℚ) * hprod + h2term + h3term

/-- Closed form of `PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume` on
`moonshineEllipticOrders N`. -/
theorem oneCuspGaussBonnetVolume_moonshineEllipticOrders (g N : ℕ) :
    PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume g (moonshineEllipticOrders N) =
      2 * Real.pi * (2 * (g : ℝ) - 1 +
        (moonshineElliptic2Count N : ℝ) / 2 + 2 * (moonshineElliptic3Count N : ℝ) / 3 +
        3 * (moonshineElliptic4Count N : ℝ) / 4 + 5 * (moonshineElliptic6Count N : ℝ) / 6) := by
  rw [PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume_def, moonshineEllipticOrders]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Whenever `moonshineGenusRat N = (g : ℚ)`, `moonshineGenus N = g` and the Gauss–Bonnet volume
equals $\frac{\pi}{3} \prod_{p \mid N} \frac{p + 1}{2}$. -/
theorem oneCuspGaussBonnetVolume_moonshineSignature_of_genusRat_eq {N g : ℕ}
    (hgen : moonshineGenusRat N = (g : ℚ)) :
    moonshineGenus N = g ∧
      PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume (moonshineGenus N)
          (moonshineEllipticOrders N) =
        (Real.pi / 3) * ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / 2) := by
  have hg : moonshineGenus N = g := by rw [moonshineGenus, hgen]; simp
  refine ⟨hg, ?_⟩
  rw [hg, oneCuspGaussBonnetVolume_moonshineEllipticOrders]
  have hQ : 2 * (g : ℚ) - 1 + ((moonshineElliptic2Count N : ℚ) / 2 +
      2 * (moonshineElliptic3Count N : ℚ) / 3 + 3 * (moonshineElliptic4Count N : ℚ) / 4 +
      5 * (moonshineElliptic6Count N : ℚ) / 6) =
      (1 / 6 : ℚ) * ∏ p ∈ N.primeFactors, (((p : ℚ) + 1) / 2) := by
    rw [← hgen, moonshineGenusRat]; ring
  have hR : 2 * (g : ℝ) - 1 + ((moonshineElliptic2Count N : ℝ) / 2 +
      2 * (moonshineElliptic3Count N : ℝ) / 3 + 3 * (moonshineElliptic4Count N : ℝ) / 4 +
      5 * (moonshineElliptic6Count N : ℝ) / 6) =
      (1 / 6 : ℝ) * ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / 2) := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one, Rat.cast_prod] using congrArg (Rat.cast : ℚ → ℝ) hQ
  linear_combination 2 * Real.pi * hR

/-- `moonshineGenusRat N = g` implies `PaperLib.AutomorphicForm.IsOneCuspSignature`. -/
theorem isOneCuspSignature_moonshineSignature_of_genusRat_eq {N g : ℕ}
    (hgen : moonshineGenusRat N = (g : ℚ)) :
    PaperLib.AutomorphicForm.IsOneCuspSignature (moonshineGenus N)
      (moonshineEllipticOrders N) := by
  refine (PaperLib.AutomorphicForm.isOneCuspSignature_iff _ _).mpr ⟨fun m hm ↦ ?_, by
    rw [(oneCuspGaussBonnetVolume_moonshineSignature_of_genusRat_eq hgen).2]
    exact mul_pos (by positivity) (Finset.prod_pos fun p hp ↦ by
      have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)⟩
  simp only [moonshineEllipticOrders, List.mem_append, List.mem_replicate] at hm
  rcases hm with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> norm_num

/-! ### Geometric bridges to `(moonshineGroup N).detOnePSLImage` and `moonshineCurve N` -/

private lemma hurwitzClassNumber_three : TauCeti.hurwitzClassNumber 3 = 1 / 3 := by
  rw [hurwitzClassNumber_eq_fastHurwitzClassNumber]
  decide +kernel

/-- For squarefree $N > 0$ and $d \mid N$ ($d > 1$), `atkinLehnerElliptic2Contrib N d` equals the
exact number of order-$2$ Atkin–Lehner elliptic orbits of `(moonshineGroup N).detOnePSLImage`
attached to the exact divisor $d$. -/
theorem atkinLehnerElliptic2Contrib_eq_card {N d : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (hd : d ∈ N.divisors.erase 1) :
    atkinLehnerElliptic2Contrib N d =
      (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        IsAtkinLehnerOrderTwoOrbit N d q } : ℚ) := by
  rw [atkinLehnerElliptic2Contrib_eq_hurwitzClassNumber, atkinLehnerSplittingFactor,
    card_atkinLehnerOrderTwoOrbit hN hsq hd hurwitzClassNumber_three, mul_comm]
  congr 1
  by_cases h2 : 2 ∣ N / d
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    by_cases hd3 : d = 3
    · subst hd3; simp
    · simp [hd3]

/-- For squarefree $N > 0$, `moonshineElliptic2Rat N` equals the exact cardinality of order-$2$
elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem moonshineElliptic2Rat_eq_card {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineElliptic2Rat N =
      (Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2 } : ℚ) := by
  rw [moonshineElliptic2Rat, card_orderTwoElliptic_moonshineGroup hN hsq,
    gamma0Elliptic2Count_eq_card]
  congr 1
  exact Finset.sum_congr rfl fun d hd ↦ atkinLehnerElliptic2Contrib_eq_card hN hsq hd

/-- For squarefree $N > 0$, `moonshineElliptic2Count N` equals the exact number of order-$2$
elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem moonshineElliptic2Count_eq_card {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineElliptic2Count N =
      Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2 } := by
  rw [moonshineElliptic2Count, moonshineElliptic2Rat_eq_card hN hsq]
  simp

/-- For every squarefree $N > 0$, `moonshineElliptic2Rat N` is a natural number, equal to
`moonshineElliptic2Count N`. -/
theorem moonshineElliptic2Rat_eq_moonshineElliptic2Count {N : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) :
    moonshineElliptic2Rat N = (moonshineElliptic2Count N : ℚ) := by
  rw [moonshineElliptic2Rat_eq_card hN hsq, moonshineElliptic2Count_eq_card hN hsq]

/-- For squarefree $N > 0$, `moonshineElliptic3Count N` equals the exact number of order-$3$
elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem moonshineElliptic3Count_eq_card {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineElliptic3Count N =
      Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3 } := by
  rw [moonshineElliptic3Count, card_orderThreeElliptic_moonshineGroup hN hsq,
    gamma0Elliptic3Count_eq_card]

/-- For squarefree $N > 0$, `moonshineElliptic4Count N` equals the exact number of order-$4$
elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem moonshineElliptic4Count_eq_card {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineElliptic4Count N =
      Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 4 } := by
  rw [moonshineElliptic4Count, card_orderFourElliptic_moonshineGroup hN hsq,
    gamma0Elliptic2Count_eq_card]

/-- For squarefree $N > 0$, `moonshineElliptic6Count N` equals the exact number of order-$6$
elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem moonshineElliptic6Count_eq_card {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineElliptic6Count N =
      Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = 6 } := by
  rw [moonshineElliptic6Count, card_orderSixElliptic_moonshineGroup hN hsq,
    gamma0Elliptic3Count_eq_card]

/-- For squarefree $N > 0$ and every $m \ge 2$, the multiplicity of $m$ in
`moonshineEllipticOrders N` equals the exact number of elliptic orbits of
`(moonshineGroup N).detOnePSLImage` of stabilizer order $m$. -/
theorem count_moonshineEllipticOrders_eq_card {N m : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (hm : 2 ≤ m) :
    (moonshineEllipticOrders N).count m =
      Nat.card { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
        TauCeti.cardStabilizerOnOrbit q = m } := by
  rw [moonshineEllipticOrders]
  simp only [List.count_append, List.count_replicate]
  by_cases h2 : m = 2
  · subst h2; simpa using moonshineElliptic2Count_eq_card hN hsq
  · by_cases h3 : m = 3
    · subst h3; simpa using moonshineElliptic3Count_eq_card hN hsq
    · by_cases h4 : m = 4
      · subst h4; simpa using moonshineElliptic4Count_eq_card hN hsq
      · by_cases h6 : m = 6
        · subst h6; simpa using moonshineElliptic6Count_eq_card hN hsq
        · have : IsEmpty { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
              TauCeti.cardStabilizerOnOrbit q = m } := ⟨fun ⟨q, hq⟩ ↦ by
            have hmem := cardStabilizerOnOrbit_mem_of_moonshineGroup hN hsq q
            rw [hq] at hmem
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            omega⟩
          have h2' : (2 == m) = false := beq_false_of_ne (Ne.symm h2)
          have h3' : (3 == m) = false := beq_false_of_ne (Ne.symm h3)
          have h4' : (4 == m) = false := beq_false_of_ne (Ne.symm h4)
          have h6' : (6 == m) = false := beq_false_of_ne (Ne.symm h6)
          simp [h2', h3', h4', h6']

/-- For squarefree $N > 0$, the orbifold elliptic defect sum over the actual elliptic orbits of
`(moonshineGroup N).detOnePSLImage` equals the list sum over `moonshineEllipticOrders N`. -/
theorem finsum_ellipticOrbits_moonshineGroup_eq_list_sum {N : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) :
    ∑ᶠ q ∈ (moonshineGroup N).detOnePSLImage.ellipticOrbits,
        (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
      ((moonshineEllipticOrders N).map (fun m : ℕ ↦ 1 - (m : ℝ)⁻¹)).sum := by
  rw [finsum_ellipticOrbits_moonshineGroup_eq_cards hN hsq,
    ← moonshineElliptic2Count_eq_card hN hsq, ← moonshineElliptic3Count_eq_card hN hsq,
    ← moonshineElliptic4Count_eq_card hN hsq, ← moonshineElliptic6Count_eq_card hN hsq,
    moonshineEllipticOrders]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Non-circular genus identification**: for every squarefree level $N > 0$, the computable
rational formula `moonshineGenusRat N` equals the genuine algebraic function-field genus
`TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N))` of $X_0(N)^+$. -/
theorem moonshineGenusRat_eq_genus_moonshineCurve {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineGenusRat N = (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℚ) := by
  have hgb := oneCuspGaussBonnetVolume_genus_moonshineCurve_eq_covolume hN hsq
  rw [finsum_ellipticOrbits_moonshineGroup_eq_list_sum hN hsq,
    moonshineGroup_covolume_eq hN hsq] at hgb
  have hsum : ((moonshineEllipticOrders N).map (fun m : ℕ ↦ 1 - (m : ℝ)⁻¹)).sum =
      (moonshineElliptic2Count N : ℝ) / 2 + 2 * (moonshineElliptic3Count N : ℝ) / 3 +
        3 * (moonshineElliptic4Count N : ℝ) / 4 + 5 * (moonshineElliptic6Count N : ℝ) / 6 := by
    rw [moonshineEllipticOrders]
    simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hsum] at hgb
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hR : (moonshineGenusRat N : ℝ) =
      (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℝ) := by
    rw [moonshineGenusRat]
    push_cast
    apply mul_left_cancel₀ hpi
    linear_combination -hgb / 2
  exact Rat.cast_injective (α := ℝ) (by simpa using hR)

/-- For every squarefree $N > 0$, `moonshineGenus N` equals the genuine algebraic genus
`TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N))` of $X_0(N)^+$. -/
theorem moonshineGenus_eq_genus_moonshineCurve {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineGenus N = TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) := by
  rw [moonshineGenus, moonshineGenusRat_eq_genus_moonshineCurve hN hsq]
  simp

/-- For every squarefree $N > 0$, `moonshineGenusRat N` is a natural number, equal to
`moonshineGenus N`. -/
theorem moonshineGenusRat_eq_moonshineGenus {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    moonshineGenusRat N = (moonshineGenus N : ℚ) := by
  rw [moonshineGenusRat_eq_genus_moonshineCurve hN hsq,
    moonshineGenus_eq_genus_moonshineCurve hN hsq]

/-- Unconditional Riemann–Hurwitz cover relation between $\Gamma_0(N)$ and $\Gamma_0(N)^+$ for
every squarefree level $N > 0$. -/
theorem riemannHurwitz_gamma0_moonshine_of_squarefree {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    2 * gamma0GenusRat N - 2 =
      (2 ^ N.primeFactors.card : ℚ) * (2 * moonshineGenusRat N - 2) +
        (2 ^ N.primeFactors.card : ℚ) *
          (∑ e ∈ N.divisors.erase 1, atkinLehnerElliptic2Contrib N e) / 2 +
        (if 2 ∣ N then (gamma0Elliptic2Count N : ℚ) else 0) +
        (if 3 ∣ N then (gamma0Elliptic3Count N : ℚ) else 0) :=
  riemannHurwitz_gamma0_moonshine hN (moonshineElliptic2Rat_eq_moonshineElliptic2Count hN hsq)

/-- **Unconditional non-circular Gauss–Bonnet covolume bridge**: for every squarefree $N > 0$,
the orbifold Gauss–Bonnet volume of `(moonshineGenus N, moonshineEllipticOrders N)` equals the
exact group-index covolume of `moonshineGroup N`, proved via the algebraic genus of
`moonshineCurve N` and the actual elliptic orbits of `(moonshineGroup N).detOnePSLImage`. -/
theorem oneCuspGaussBonnetVolume_moonshineSignature_eq_covolume_of_squarefree {N : ℕ}
    (hN : 0 < N) (hsq : Squarefree N) :
    PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume (moonshineGenus N)
        (moonshineEllipticOrders N) =
      (Real.pi / 3) * (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
        (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index : ℝ) := by
  rw [PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume_def,
    moonshineGenus_eq_genus_moonshineCurve hN hsq]
  simp only [one_div]
  rw [← finsum_ellipticOrbits_moonshineGroup_eq_list_sum hN hsq]
  exact oneCuspGaussBonnetVolume_genus_moonshineCurve_eq_covolume hN hsq

/-- For every squarefree $N > 0$, `(moonshineGenus N, moonshineEllipticOrders N)` is a valid
one-cusp Fuchsian signature. -/
theorem isOneCuspSignature_moonshineSignature {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    PaperLib.AutomorphicForm.IsOneCuspSignature (moonshineGenus N)
      (moonshineEllipticOrders N) :=
  isOneCuspSignature_moonshineSignature_of_genusRat_eq (moonshineGenusRat_eq_moonshineGenus hN hsq)

/-- **Gauss–Bonnet covolume bridge**: for squarefree $N > 0$ with `moonshineGenusRat N = (g : ℚ)`,
the orbifold Gauss–Bonnet volume equals the exact group-index covolume of `moonshineGroup N`,
proved non-circularly via `oneCuspGaussBonnetVolume_genus_moonshineCurve_eq_covolume`. -/
theorem oneCuspGaussBonnetVolume_moonshineSignature_eq_covolume {N g : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) (_hgen : moonshineGenusRat N = (g : ℚ)) :
    PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume (moonshineGenus N)
        (moonshineEllipticOrders N) =
      (Real.pi / 3) * (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
        (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index : ℝ) :=
  oneCuspGaussBonnetVolume_moonshineSignature_eq_covolume_of_squarefree hN hsq

/-- Certify genus, elliptic-order list, and exact hyperbolic volume from three rational identities
(discharged by `decide +kernel` at any concrete squarefree level $N$). -/
theorem moonshineSignature_of_rat {N g : ℕ} {ell : List ℕ} {c : ℚ}
    (hg : moonshineGenusRat N = (g : ℚ)) (he : moonshineEllipticOrders N = ell)
    (hprod : (1 / 3 : ℚ) * (∏ p ∈ N.primeFactors, (((p : ℚ) + 1) / 2)) = c) :
    moonshineGenus N = g ∧ moonshineEllipticOrders N = ell ∧
      PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume (moonshineGenus N)
          (moonshineEllipticOrders N) =
        (c : ℝ) * Real.pi := by
  obtain ⟨hgen, hvol⟩ := oneCuspGaussBonnetVolume_moonshineSignature_of_genusRat_eq hg
  have hprodR : (1 / 3 : ℝ) * (∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / 2)) = (c : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_prod] using congrArg (Rat.cast : ℚ → ℝ) hprod
  exact ⟨hgen, he, by rw [hvol]; linear_combination Real.pi * hprodR⟩

/-- Certify the genuine geometric invariants of `moonshineCurve N` and
`(moonshineGroup N).detOnePSLImage` — algebraic genus, unique cusp count, exact elliptic orbit
counts of every order $m \ge 2$, and exact hyperbolic covolume — at squarefree $N > 0$. -/
theorem moonshineCurve_signature_of_rat {N g : ℕ} {ell : List ℕ} {c : ℚ}
    (hN : 0 < N) (hsq : Squarefree N)
    (hg : moonshineGenusRat N = (g : ℚ)) (he : moonshineEllipticOrders N = ell)
    (hprod : (1 / 3 : ℚ) * (∏ p ∈ N.primeFactors, (((p : ℚ) + 1) / 2)) = c) :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) = g ∧
      Nat.card (moonshineGroup N).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup N).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ell.count m) ∧
      (Real.pi / 3) * (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index : ℝ) =
        (c : ℝ) * Real.pi := by
  obtain ⟨hgen, hell, hvol⟩ := moonshineSignature_of_rat hg he hprod
  refine ⟨?_, card_cuspOrbit_moonshineGroup hN hsq, ?_, ?_⟩
  · rw [← moonshineGenus_eq_genus_moonshineCurve hN hsq, hgen]
  · intro m hm
    rw [← count_moonshineEllipticOrders_eq_card hN hsq hm, hell]
  · rw [← oneCuspGaussBonnetVolume_moonshineSignature_eq_covolume_of_squarefree hN hsq, hvol]

end MoonshineSignature

/-! ### Verified concrete moonshine signatures ($N = 1, 2, 3, 5, 6, 195$) -/

section ConcreteSignatures

/-- Level $N = 1$: $\Gamma_0(1)^+$ has signature $(0; 2, 3; 1)$ and volume $\pi / 3$. -/
theorem moonshineSignature_one :
    moonshineGenus 1 = 0 ∧ moonshineEllipticOrders 1 = [2, 3] ∧
      oneCuspGaussBonnetVolume (moonshineGenus 1) (moonshineEllipticOrders 1) = Real.pi / 3 := by
  simpa [div_eq_mul_inv, mul_comm] using moonshineSignature_of_rat (N := 1) (g := 0) (ell := [2, 3])
    (c := 1 / 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Level $N = 2$: $\Gamma_0(2)^+$ has signature $(0; 2, 4; 1)$ and volume $\pi / 2$. -/
theorem moonshineSignature_two :
    moonshineGenus 2 = 0 ∧ moonshineEllipticOrders 2 = [2, 4] ∧
      oneCuspGaussBonnetVolume (moonshineGenus 2) (moonshineEllipticOrders 2) = Real.pi / 2 := by
  simpa [div_eq_mul_inv, mul_comm] using moonshineSignature_of_rat (N := 2) (g := 0) (ell := [2, 4])
    (c := 1 / 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Level $N = 3$: $\Gamma_0(3)^+$ has signature $(0; 2, 6; 1)$ and volume $2\pi / 3$. -/
theorem moonshineSignature_three :
    moonshineGenus 3 = 0 ∧ moonshineEllipticOrders 3 = [2, 6] ∧
      oneCuspGaussBonnetVolume (moonshineGenus 3) (moonshineEllipticOrders 3) =
        2 * Real.pi / 3 := by
  have h := moonshineSignature_of_rat (N := 3) (g := 0) (ell := [2, 6]) (c := 2 / 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨h.1, h.2.1, ?_⟩; rw [h.2.2]; norm_num; ring

/-- Level $N = 5$: $\Gamma_0(5)^+$ has signature $(0; 2, 2, 2; 1)$ and hyperbolic volume $\pi$. -/
theorem moonshineSignature_five :
    moonshineGenus 5 = 0 ∧ moonshineEllipticOrders 5 = [2, 2, 2] ∧
      oneCuspGaussBonnetVolume (moonshineGenus 5) (moonshineEllipticOrders 5) = Real.pi := by
  simpa using moonshineSignature_of_rat (N := 5) (g := 0) (ell := [2, 2, 2]) (c := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Level $N = 6$: $\Gamma_0(6)^+$ shares signature $(0; 2, 2, 2; 1)$ and volume $\pi$ with $5$. -/
theorem moonshineSignature_six :
    moonshineGenus 6 = 0 ∧ moonshineEllipticOrders 6 = [2, 2, 2] ∧
      oneCuspGaussBonnetVolume (moonshineGenus 6) (moonshineEllipticOrders 6) = Real.pi := by
  simpa using moonshineSignature_of_rat (N := 6) (g := 0) (ell := [2, 2, 2]) (c := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- High-level witness: $N = 195 = 3 \cdot 5 \cdot 13$ has genus $1$, $12$ order-$2$ points, and
volume $14\pi$. -/
theorem moonshineSignature_195 :
    moonshineGenus 195 = 1 ∧ moonshineEllipticOrders 195 = List.replicate 12 2 ∧
      oneCuspGaussBonnetVolume (moonshineGenus 195) (moonshineEllipticOrders 195) =
        14 * Real.pi := by
  simpa using moonshineSignature_of_rat (N := 195) (g := 1) (ell := List.replicate 12 2) (c := 14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Geometric signature of $X_0(1)^+$: algebraic genus $0$, $1$ cusp, elliptic orders $[2, 3]$,
and hyperbolic covolume $\pi / 3$. -/
theorem moonshineCurve_signature_one :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 1)) = 0 ∧
      Nat.card (moonshineGroup 1).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 1).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ([2, 3] : List ℕ).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 1 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 1 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 1)).index : ℝ) =
        Real.pi / 3 := by
  simpa [div_eq_mul_inv, mul_comm] using moonshineCurve_signature_of_rat (N := 1) (g := 0)
    (ell := [2, 3]) (c := 1 / 3) (by decide) squarefree_one
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Geometric signature of $X_0(2)^+$: algebraic genus $0$, $1$ cusp, elliptic orders $[2, 4]$,
and hyperbolic covolume $\pi / 2$. -/
theorem moonshineCurve_signature_two :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 2)) = 0 ∧
      Nat.card (moonshineGroup 2).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 2).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ([2, 4] : List ℕ).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 2 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 2 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 2)).index : ℝ) =
        Real.pi / 2 := by
  simpa [div_eq_mul_inv, mul_comm] using moonshineCurve_signature_of_rat (N := 2) (g := 0)
    (ell := [2, 4]) (c := 1 / 2) (by decide) Nat.prime_two.squarefree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Geometric signature of $X_0(3)^+$: algebraic genus $0$, $1$ cusp, elliptic orders $[2, 6]$,
and hyperbolic covolume $2\pi / 3$. -/
theorem moonshineCurve_signature_three :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 3)) = 0 ∧
      Nat.card (moonshineGroup 3).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 3).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ([2, 6] : List ℕ).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 3 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 3 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 3)).index : ℝ) =
        2 * Real.pi / 3 := by
  have h := moonshineCurve_signature_of_rat (N := 3) (g := 0) (ell := [2, 6]) (c := 2 / 3)
    (by decide) Nat.prime_three.squarefree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [h.2.2.2]; push_cast; ring

/-- Geometric signature of $X_0(5)^+$: algebraic genus $0$, $1$ cusp, elliptic orders $[2, 2, 2]$,
and hyperbolic covolume $\pi$. -/
theorem moonshineCurve_signature_five :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 5)) = 0 ∧
      Nat.card (moonshineGroup 5).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 5).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ([2, 2, 2] : List ℕ).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 5 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 5 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 5)).index : ℝ) =
        Real.pi := by
  simpa using moonshineCurve_signature_of_rat (N := 5) (g := 0) (ell := [2, 2, 2]) (c := 1)
    (by decide) Nat.prime_five.squarefree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Geometric signature of $X_0(6)^+$: algebraic genus $0$, $1$ cusp, elliptic orders $[2, 2, 2]$,
and hyperbolic covolume $\pi$. -/
theorem moonshineCurve_signature_six :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 6)) = 0 ∧
      Nat.card (moonshineGroup 6).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 6).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = ([2, 2, 2] : List ℕ).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 6 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 6 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 6)).index : ℝ) =
        Real.pi := by
  have hsq6 : Squarefree 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  simpa using moonshineCurve_signature_of_rat (N := 6) (g := 0) (ell := [2, 2, 2]) (c := 1)
    (by decide) hsq6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Geometric signature of $X_0(195)^+$: algebraic genus $1$, $1$ cusp, $12$ order-$2$ elliptic
orbits, and hyperbolic covolume $14\pi$. -/
theorem moonshineCurve_signature_195 :
    TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve 195)) = 1 ∧
      Nat.card (moonshineGroup 195).detOnePSLImage.CuspOrbit = 1 ∧
      (∀ m ≥ 2, Nat.card
          { q : MulAction.orbitRel.Quotient (moonshineGroup 195).detOnePSLImage ℍ //
            TauCeti.cardStabilizerOnOrbit q = m } = (List.replicate 12 2).count m) ∧
      (Real.pi / 3) * (((moonshineGroup 195 ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((moonshineGroup 195 ⊓ 𝒮ℒ).subgroupOf (moonshineGroup 195)).index : ℝ) =
        14 * Real.pi := by
  have hsq195 : Squarefree 195 := by
    rw [show (195 : ℕ) = 3 * (5 * 13) by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_three.squarefree,
      Nat.squarefree_mul_iff.mpr
        ⟨by decide, Nat.prime_five.squarefree, (by decide : Nat.Prime 13).squarefree⟩⟩
  simpa using moonshineCurve_signature_of_rat (N := 195) (g := 1) (ell := List.replicate 12 2)
    (c := 14) (by decide) hsq195 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConcreteSignatures

end ModularForm
