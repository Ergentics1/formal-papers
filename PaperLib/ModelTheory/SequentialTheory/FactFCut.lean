module

public import PaperLib.ModelTheory.SequentialTheory.Sequential
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Finite-Language Computability, Nelson–Solovay Cut Shortening, and Pairing in $\mathsf{PA}^-$

This module provides the arithmetic and coding foundations for partial satisfaction in sequential
theories:

1. **Finite-language computability witness**:
   `FirstOrder.Language.nonempty_computableLanguage_of_finite`.
2. **Nelson–Solovay cut shortening from $\mathsf{Q}$ to $\mathsf{PA}^-$**:
   `FirstOrder.Language.SyntacticInterpretation.restrictCut`,
   `FirstOrder.Language.SyntacticInterpretation.paCutFormula`,
   `FirstOrder.Language.SyntacticInterpretation.isDefinableCut_paCut`,
   `FirstOrder.Language.Theory.InterpretsVia.restrictCut_paCut`,
   `FirstOrder.Language.Theory.IsSequentialVia.restrictCut_paCut`, and
   `FirstOrder.Language.SyntacticInterpretation.IsDefinableCut.of_restrictCut`.
3. **Cantor pairing and fixed-length list coding in $\mathsf{PA}^-$**: totality, uniqueness,
   injectivity, and strict bounds for `pairFormula`, together with the fixed-length list coding
   formula `FirstOrder.Arithmetic.listCodeFormula` and its element bounds, standard-model
   characterization, and injectivity over $\mathsf{PA}^-$.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section PrivateHelpers
universe u v u₁ v₁ w w'

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma realize_subst1 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_domAt {L : Language.{u, v}} {L' : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {k : ℕ} (I : L.SyntacticInterpretation L') (i : Fin k) (xs : Fin k → M) :
    (relabelVars (fun _ ↦ Sum.inr i) I.domFormula).Realize Empty.elim xs ↔
      xs i ∈ I.domSet M := by
  rw [realize_relabelVars, SyntacticInterpretation.mem_domSet_iff]; rfl

private lemma realize_translate1 {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {π : M → N} (hI : I.Interprets M N π) (ψ : Language.arithmetic.BoundedFormula Empty 1)
    {a : M} (ha : a ∈ I.domSet M) :
    (I.translateFormula false ψ).Realize Empty.elim ![a] ↔ ψ.Realize Empty.elim ![π a] := by
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
    (xs := ![a]) (fun j ↦ by fin_cases j; exact ha),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim,
    show π ∘ ![a] = ![π a] by ext j; fin_cases j; rfl]

private lemma realize_bvar_N {N : Type w'} [Language.arithmetic.Structure N] {k : ℕ}
    (xs : Fin k → N) (i : Fin k) :
    (&i : Language.arithmetic.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

end PrivateHelpers

/-! ### 1. Finite-Language `ComputableLanguage` Witness -/

section FiniteLanguageComputable

/-- Every finite first-order language `L : Language.{0, 0}` (`[Finite L.Symbols]`) admits a
`ComputableLanguage L` structure. -/
theorem nonempty_computableLanguage_of_finite (L : Language.{0, 0}) [Finite L.Symbols] :
    Nonempty (ComputableLanguage L) := by
  have _ : Finite (Σ n, L.Functions n) :=
    Finite.of_injective (Sum.inl : (Σ n, L.Functions n) → L.Symbols) Sum.inl_injective
  have _ : Finite (Σ n, L.Relations n) :=
    Finite.of_injective (Sum.inr : (Σ n, L.Relations n) → L.Symbols) Sum.inr_injective
  exact ⟨ComputableLanguage.ofFinite L⟩

end FiniteLanguageComputable

/-! ### 2. Cut Shortening from `robinsonQ` to `paMinusTheory` -/

section RobinsonQToPaMinus
universe u v u₁ v₁ w w'

private def cutDown (D P : Language.arithmetic.BoundedFormula Empty 1) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  D ⊓ P ⊓ ∀' (Term.le (L := Language.arithmetic) (&1) (&0) ⟹ P.substBound ![&1])

private def arithC0 : Language.arithmetic.BoundedFormula Empty 1 :=
  ((0 + &0) =' &0) ⊓
  (∀' (((&1 + 1) + &0) =' ((&1 + &0) + 1))) ⊓
  (∀' ∀' (((&1 + &2) + &0) =' (&1 + (&2 + &0)))) ⊓
  (∀' ∀' (((&1 + &0) =' (&2 + &0)) ⟹ (&1 =' &2))) ⊓
  ((0 * &0) =' 0) ⊓
  ((1 * &0) =' &0)

private def arithD0 : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC0 ⊓ ∀' (Term.le (L := Language.arithmetic) (&1) (&0) ⟹ arithC0.substBound ![&1])

private def arithD1 : Language.arithmetic.BoundedFormula Empty 1 :=
  arithD0 ⊓ ∀' (Term.le (L := Language.arithmetic) (&1) (&0) ⟹
    (arithD0.substBound ![&1] ⊓ ∀' (Term.le (L := Language.arithmetic) (&2) (&1) ⟹
      Term.le (L := Language.arithmetic) (&2) (&0))))

private def arithD2 : Language.arithmetic.BoundedFormula Empty 1 :=
  arithD1 ⊓ ∀' (Term.le (L := Language.arithmetic) (&1) (&0) ⟹ arithD1.substBound ![&1])

private def arithC2 : Language.arithmetic.BoundedFormula Empty 1 :=
  cutDown arithD2
    (∀' (arithD2.substBound ![&1] ⟹
      (((&1 + &0) =' (&0 + &1)) ⊓
        (Term.le (L := Language.arithmetic) (&1) (&0) ⊔
          Term.le (L := Language.arithmetic) (&0) (&1)))))

private def arithC3 : Language.arithmetic.BoundedFormula Empty 1 :=
  cutDown arithD2 (arithC2 ⊓ ∀' ∀' (((&1 + &2) =' &0) ⟹
    (arithC2.substBound ![&1] ⊓ arithC2.substBound ![&2])))

private def arithC4a : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC3 ⊓ ∀' ∀' (arithC3.substBound ![&1] ⟹
    ((&1 * (&2 + &0)) =' ((&1 * &2) + (&1 * &0))))

private def arithC4b : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC4a ⊓
  (∀' (arithC4a.substBound ![&1] ⟹ (((&1 + 1) * &0) =' ((&1 * &0) + &0)))) ⊓
  (∀' ∀' ((arithC4a.substBound ![&1] ⊓ arithC4a.substBound ![&2]) ⟹
    (((&1 * &2) * &0) =' (&1 * (&2 * &0)))))

private def arithC4c : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC4b ⊓ ∀' (arithC4b.substBound ![&1] ⟹ ((&1 * &0) =' (&0 * &1)))

private def arithC4 : Language.arithmetic.BoundedFormula Empty 1 :=
  cutDown arithD2 arithC4c

private def arithC5 : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC4 ⊓ ∀' (arithC4.substBound ![&1] ⟹ arithC4.substBound ![&1 + &0])

private def paCutArith : Language.arithmetic.BoundedFormula Empty 1 :=
  arithC5 ⊓ ∀' (arithC5.substBound ![&1] ⟹ arithC5.substBound ![&1 * &0])

private structure QFacts (N : Type*) [Zero N] [One N] [Add N] [Mul N] [LE N] : Prop where
  succ_ne_zero : ∀ x : N, x + 1 ≠ 0
  succ_inj : ∀ x y : N, x + 1 = y + 1 → x = y
  zero_or_succ : ∀ x : N, x = 0 ∨ ∃ y : N, x = y + 1
  add_zero : ∀ x : N, x + 0 = x
  add_succ : ∀ x y : N, x + (y + 1) = (x + y) + 1
  mul_zero : ∀ x : N, x * 0 = 0
  mul_succ : ∀ x y : N, x * (y + 1) = x * y + x
  le_iff : ∀ x y : N, x ≤ y ↔ ∃ z : N, z + x = y

private lemma qFacts_of_models {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] [M_Q : N ⊨ robinsonQ] :
    QFacts N := by
  have hm := M_Q; rw [robinsonQ_def, Theory.model_iff] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_le, realize_add, realize_mul, realize_zero,
    realize_one, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, realize_bvar_N,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩

private lemma q_zero_le {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LE N]
    (hQ : QFacts N) (x : N) : (0 : N) ≤ x :=
  (hQ.le_iff 0 x).mpr ⟨x, hQ.add_zero x⟩

private lemma q_le_zero_eq {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LE N]
    (hQ : QFacts N) {y : N} (hy : y ≤ 0) : y = 0 := by
  obtain ⟨z, hz⟩ := (hQ.le_iff y 0).mp hy
  rcases hQ.zero_or_succ y with rfl | ⟨y', rfl⟩
  · rfl
  · rw [hQ.add_succ] at hz; exact absurd hz (hQ.succ_ne_zero _)

private lemma q_add_eq_zero {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LE N]
    (hQ : QFacts N) {a b : N} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases hQ.zero_or_succ b with rfl | ⟨b', rfl⟩
  · exact ⟨by simpa [hQ.add_zero] using h, rfl⟩
  · rw [hQ.add_succ] at h; exact absurd h (hQ.succ_ne_zero _)

private lemma q_zero_add_one {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LE N]
    (hQ : QFacts N) : (0 : N) + 1 = 1 := by
  obtain ⟨y, hy⟩ := (hQ.zero_or_succ 1).resolve_left fun h10 ↦
    hQ.succ_ne_zero 0 ((congrArg (0 + ·) h10).trans (hQ.add_zero 0))
  rcases hQ.zero_or_succ y with rfl | ⟨z, rfl⟩
  · exact hy.symm
  · exact absurd ((hQ.succ_inj 0 _ ((congrArg (0 + ·) hy).trans (hQ.add_succ 0 _))).trans
      (hQ.add_succ 0 z)).symm (hQ.succ_ne_zero (0 + z))

private lemma q_down_ind {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LE N] (hQ : QFacts N)
    {P : N → Prop} (h0 : P 0) (hs : ∀ x, P x → P (x + 1)) :
    (P 0 ∧ ∀ y ≤ (0 : N), P y) ∧
      (∀ x, (P x ∧ ∀ y ≤ x, P y) → (P (x + 1) ∧ ∀ y ≤ x + 1, P y)) := by
  refine ⟨⟨h0, fun y hy ↦ (q_le_zero_eq hQ hy) ▸ h0⟩,
    fun x ⟨hx, hx_le⟩ ↦ ⟨hs x hx, fun y hy ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := (hQ.le_iff y (x + 1)).mp hy
  rcases hQ.zero_or_succ y with rfl | ⟨y', rfl⟩
  · exact h0
  · rw [hQ.add_succ] at ha
    exact hs y' (hx_le y' ((hQ.le_iff y' x).mpr ⟨a, hQ.succ_inj _ _ ha⟩))

private lemma realize_arithC0 {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (x : N) :
    arithC0.Realize Empty.elim ![x] ↔
      (0 + x = x) ∧ (∀ y : N, (y + 1) + x = (y + x) + 1) ∧
      (∀ y z : N, (y + z) + x = y + (z + x)) ∧ (∀ y z : N, y + x = z + x → y = z) ∧
      (0 * x = 0) ∧ (1 * x = x) := by
  simp only [arithC0, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
    realize_zero, realize_one, fin_snoc_single, fin_snoc_pair, realize_bvar_N,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, and_assoc]

private lemma arithC0_ind {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithC0.Realize Empty.elim ![(0 : N)] ∧
      ∀ x : N, arithC0.Realize Empty.elim ![x] → arithC0.Realize Empty.elim ![x + 1] := by
  simp only [realize_arithC0]
  refine ⟨⟨hQ.add_zero 0, fun y ↦ by rw [hQ.add_zero, hQ.add_zero],
      fun y z ↦ by rw [hQ.add_zero, hQ.add_zero],
      fun y z h ↦ by rwa [hQ.add_zero, hQ.add_zero] at h, hQ.mul_zero 0, hQ.mul_zero 1⟩,
    fun x ⟨h0x, hsx, hassoc, hcan, hm0, hm1⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hQ.add_succ, h0x]
  · intro y; rw [hQ.add_succ, hsx y, hQ.add_succ]
  · intro y z; rw [hQ.add_succ, hassoc y z, hQ.add_succ, hQ.add_succ]
  · intro y z h; rw [hQ.add_succ, hQ.add_succ] at h; exact hcan y z (hQ.succ_inj _ _ h)
  · rw [hQ.mul_succ, hm0, hQ.add_zero]
  · rw [hQ.mul_succ, hm1]

private lemma realize_arithD0 {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (x : N) :
    arithD0.Realize Empty.elim ![x] ↔
      arithC0.Realize Empty.elim ![x] ∧ ∀ y ≤ x, arithC0.Realize Empty.elim ![y] := by
  simp only [arithD0, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, realize_subst1, fin_snoc_single,
    realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma realize_arithD1 {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (x : N) :
    arithD1.Realize Empty.elim ![x] ↔
      arithD0.Realize Empty.elim ![x] ∧
      ∀ y ≤ x, arithD0.Realize Empty.elim ![y] ∧ ∀ z ≤ y, z ≤ x := by
  simp only [arithD1, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, realize_subst1, fin_snoc_single,
    fin_snoc_pair, realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma realize_arithD2 {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (x : N) :
    arithD2.Realize Empty.elim ![x] ↔
      arithD1.Realize Empty.elim ![x] ∧ ∀ y ≤ x, arithD1.Realize Empty.elim ![y] := by
  simp only [arithD2, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, realize_subst1, fin_snoc_single,
    realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma arithD2_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithD2.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, arithD2.Realize Empty.elim ![x] → arithD2.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, arithD2.Realize Empty.elim ![x] → y ≤ x →
      arithD2.Realize Empty.elim ![y]) ∧
    (∀ x y z : N, arithD2.Realize Empty.elim ![x] → y ≤ x → z ≤ y → z ≤ x) ∧
    (∀ x : N, arithD2.Realize Empty.elim ![x] → arithC0.Realize Empty.elim ![x]) := by
  have ⟨hc0, hcs⟩ := arithC0_ind hQ
  have ⟨hd0_0, hd0_s⟩ := q_down_ind hQ hc0 hcs
  have hd0_0' : arithD0.Realize Empty.elim ![(0 : N)] := (realize_arithD0 (0 : N)).mpr hd0_0
  have hd0_s' : ∀ x : N,
      arithD0.Realize Empty.elim ![x] → arithD0.Realize Empty.elim ![x + 1] :=
    fun x hx ↦ (realize_arithD0 _).mpr (hd0_s x ((realize_arithD0 x).mp hx))
  have hd1_0 : arithD1.Realize Empty.elim ![(0 : N)] := (realize_arithD1 (0 : N)).mpr
    ⟨hd0_0', fun y hy ↦ by
      have hy0 := q_le_zero_eq hQ hy; subst hy0
      exact ⟨hd0_0', fun z hz ↦ (q_le_zero_eq hQ hz) ▸ q_zero_le hQ 0⟩⟩
  have hd1_s : ∀ x : N,
      arithD1.Realize Empty.elim ![x] → arithD1.Realize Empty.elim ![x + 1] := by
    intro x hx; obtain ⟨hx0, hxle⟩ := (realize_arithD1 x).mp hx
    have hx10 := hd0_s' x hx0
    refine (realize_arithD1 _).mpr ⟨hx10, fun y hy ↦ ?_⟩
    have hyc := ((realize_arithD0 _).mp hx10).2 y hy
    obtain ⟨h0y, hsy, _⟩ := (realize_arithC0 y).mp hyc
    obtain ⟨a, ha⟩ := (hQ.le_iff y (x + 1)).mp hy
    rcases hQ.zero_or_succ a with rfl | ⟨a', rfl⟩
    · rw [h0y] at ha; subst ha; exact ⟨hx10, fun z hz ↦ hz⟩
    · rw [hsy a'] at ha
      have hyx : y ≤ x := (hQ.le_iff y x).mpr ⟨a', hQ.succ_inj _ _ ha⟩
      obtain ⟨hy0, htrans⟩ := hxle y hyx
      refine ⟨hy0, fun z hz ↦ ?_⟩
      have hzx := htrans z hz
      have hzc := ((realize_arithD0 x).mp hx0).2 z hzx
      obtain ⟨_, hsz, _⟩ := (realize_arithC0 z).mp hzc
      obtain ⟨b, hb⟩ := (hQ.le_iff z x).mp hzx
      exact (hQ.le_iff z (x + 1)).mpr ⟨b + 1, by rw [hsz b, hb]⟩
  have ⟨hd2_0, hd2_s⟩ := q_down_ind hQ hd1_0 hd1_s
  have hd2_0' : arithD2.Realize Empty.elim ![(0 : N)] := (realize_arithD2 (0 : N)).mpr hd2_0
  have hd2_s' : ∀ x : N,
      arithD2.Realize Empty.elim ![x] → arithD2.Realize Empty.elim ![x + 1] :=
    fun x hx ↦ (realize_arithD2 _).mpr (hd2_s x ((realize_arithD2 x).mp hx))
  refine ⟨hd2_0', hd2_s', fun x y hx hyx ↦ ?_, fun x y z hx hyx hzy ↦ ?_, fun x hx ↦
    ((realize_arithD0 x).mp ((realize_arithD1 x).mp ((realize_arithD2 x).mp hx).1).1).1⟩
  · obtain ⟨hx1, hxle⟩ := (realize_arithD2 x).mp hx
    have htr := ((realize_arithD1 x).mp hx1).2
    exact (realize_arithD2 y).mpr ⟨hxle y hyx, fun z hzy ↦ hxle z ((htr y hyx).2 z hzy)⟩
  · exact (((realize_arithD1 x).mp ((realize_arithD2 x).mp hx).1).2 y hyx).2 z hzy

private lemma q_cutDown_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N)
    {P : Language.arithmetic.BoundedFormula Empty 1}
    (h0 : P.Realize Empty.elim ![(0 : N)])
    (hs : ∀ x : N, arithD2.Realize Empty.elim ![x] →
      P.Realize Empty.elim ![x] → P.Realize Empty.elim ![x + 1]) :
    (cutDown arithD2 P).Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, (cutDown arithD2 P).Realize Empty.elim ![x] →
      (cutDown arithD2 P).Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, (cutDown arithD2 P).Realize Empty.elim ![x] → y ≤ x →
      (cutDown arithD2 P).Realize Empty.elim ![y]) ∧
    (∀ x : N, (cutDown arithD2 P).Realize Empty.elim ![x] →
      arithD2.Realize Empty.elim ![x] ∧ P.Realize Empty.elim ![x]) := by
  have ⟨hd0, hds, hd_down, hd_tr, _⟩ := arithD2_props hQ
  have hiff : ∀ x : N, (cutDown arithD2 P).Realize Empty.elim ![x] ↔
      arithD2.Realize Empty.elim ![x] ∧ P.Realize Empty.elim ![x] ∧
      ∀ y ≤ x, P.Realize Empty.elim ![y] := fun x ↦ by
    simp only [cutDown, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, Term.realize_le, realize_subst1, fin_snoc_single,
      realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  refine ⟨(hiff (0 : N)).mpr ⟨hd0, h0, fun y hy ↦ (q_le_zero_eq hQ hy) ▸ h0⟩,
    fun x hx ↦ ?_, fun x y hx hyx ↦ ?_,
    fun x hx ↦ let ⟨h1, h2, _⟩ := (hiff x).mp hx; ⟨h1, h2⟩⟩
  · obtain ⟨hxD, hxP, hxle⟩ := (hiff x).mp hx
    refine (hiff _).mpr ⟨hds x hxD, hs x hxD hxP, fun y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hQ.le_iff y (x + 1)).mp hy
    rcases hQ.zero_or_succ y with rfl | ⟨y', rfl⟩
    · exact h0
    · rw [hQ.add_succ] at ha
      have hyx : y' ≤ x := (hQ.le_iff y' x).mpr ⟨a, hQ.succ_inj _ _ ha⟩
      exact hs y' (hd_down x y' hxD hyx) (hxle y' hyx)
  · obtain ⟨hxD, _, hxle⟩ := (hiff x).mp hx
    exact (hiff y).mpr
      ⟨hd_down x y hxD hyx, hxle y hyx, fun z hzy ↦ hxle z (hd_tr x y z hxD hyx hzy)⟩

private lemma arithC2_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithC2.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, arithC2.Realize Empty.elim ![x] → arithC2.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, arithC2.Realize Empty.elim ![x] → y ≤ x →
      arithC2.Realize Empty.elim ![y]) ∧
    (∀ x : N, arithC2.Realize Empty.elim ![x] → arithD2.Realize Empty.elim ![x]) ∧
    (∀ x y : N, arithC2.Realize Empty.elim ![x] → arithC2.Realize Empty.elim ![y] →
      x + y = y + x ∧ (x ≤ y ∨ y ≤ x)) := by
  have ⟨_, _, _, _, hd_c0⟩ := arithD2_props hQ
  let P : Language.arithmetic.BoundedFormula Empty 1 :=
    ∀' (arithD2.substBound ![&1] ⟹
      (((&1 + &0) =' (&0 + &1)) ⊓
        (Term.le (L := Language.arithmetic) (&1) (&0) ⊔
          Term.le (L := Language.arithmetic) (&0) (&1))))
  have hP : ∀ x : N, P.Realize Empty.elim ![x] ↔ ∀ y : N, arithD2.Realize Empty.elim ![y] →
      y + x = x + y ∧ (y ≤ x ∨ x ≤ y) := fun x ↦ by
    simp only [P, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      Term.realize_le, realize_add, realize_subst1, fin_snoc_single, realize_bvar_N,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : P.Realize Empty.elim ![(0 : N)] := (hP (0 : N)).mpr fun y hy ↦
    let ⟨h0y, _⟩ := (realize_arithC0 y).mp (hd_c0 y hy)
    ⟨(hQ.add_zero y).trans h0y.symm, Or.inr (q_zero_le hQ y)⟩
  have hs : ∀ x : N, arithD2.Realize Empty.elim ![x] →
      P.Realize Empty.elim ![x] → P.Realize Empty.elim ![x + 1] := fun x hxD hxP ↦ by
    refine (hP (x + 1)).mpr fun y hy ↦ ?_
    have ⟨hadd, hord⟩ := (hP x).mp hxP y hy
    obtain ⟨h0y, hsy, _⟩ := (realize_arithC0 y).mp (hd_c0 y hy)
    obtain ⟨h0x, hsx, _⟩ := (realize_arithC0 x).mp (hd_c0 x hxD)
    refine ⟨by rw [hQ.add_succ, hadd, hsy x], ?_⟩
    rcases hord with hyx | hxy
    · obtain ⟨a, ha⟩ := (hQ.le_iff y x).mp hyx
      exact Or.inl ((hQ.le_iff y (x + 1)).mpr ⟨a + 1, by rw [hsy a, ha]⟩)
    · obtain ⟨a, ha⟩ := (hQ.le_iff x y).mp hxy
      rcases hQ.zero_or_succ a with rfl | ⟨a', rfl⟩
      · rw [h0x] at ha; subst ha
        exact Or.inl ((hQ.le_iff x (x + 1)).mpr
          ⟨1, by rw [← q_zero_add_one hQ, hsy 0, h0y, q_zero_add_one hQ]⟩)
      · exact Or.inr ((hQ.le_iff (x + 1) y).mpr ⟨a', by rw [hQ.add_succ, ← hsx a', ha]⟩)
  have ⟨hc0, hcs, hc_down, hc_el⟩ := q_cutDown_props hQ h0 hs
  refine ⟨hc0, hcs, hc_down, fun x hx ↦ (hc_el x hx).1, fun x y hx hy ↦ ?_⟩
  exact (hP y).mp (hc_el y hy).2 x (hc_el x hx).1

private lemma arithC3_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithC3.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, arithC3.Realize Empty.elim ![x] → arithC3.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, arithC3.Realize Empty.elim ![x] → y ≤ x →
      arithC3.Realize Empty.elim ![y]) ∧
    (∀ x : N, arithC3.Realize Empty.elim ![x] → arithC2.Realize Empty.elim ![x]) ∧
    (∀ x a b : N, arithC3.Realize Empty.elim ![x] → a + b = x →
      arithC3.Realize Empty.elim ![a] ∧ arithC3.Realize Empty.elim ![b]) := by
  have ⟨hc2_0, hc2_s, _, _, hc2_comm⟩ := arithC2_props hQ
  let P : Language.arithmetic.BoundedFormula Empty 1 :=
    arithC2 ⊓ ∀' ∀' (((&1 + &2) =' &0) ⟹
      (arithC2.substBound ![&1] ⊓ arithC2.substBound ![&2]))
  have hP : ∀ x : N, P.Realize Empty.elim ![x] ↔
      arithC2.Realize Empty.elim ![x] ∧ ∀ a b : N, a + b = x →
        arithC2.Realize Empty.elim ![a] ∧ arithC2.Realize Empty.elim ![b] := fun x ↦ by
    simp only [P, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add, realize_subst1,
      fin_snoc_single, fin_snoc_pair, realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h0 : P.Realize Empty.elim ![(0 : N)] := (hP (0 : N)).mpr ⟨hc2_0, fun a b hab ↦
    let ⟨ha, hb⟩ := q_add_eq_zero hQ hab; ⟨ha ▸ hc2_0, hb ▸ hc2_0⟩⟩
  have hs : ∀ x : N, arithD2.Realize Empty.elim ![x] →
      P.Realize Empty.elim ![x] → P.Realize Empty.elim ![x + 1] := fun x _ hxP ↦ by
    obtain ⟨hx2, hxsum⟩ := (hP x).mp hxP
    refine (hP (x + 1)).mpr ⟨hc2_s x hx2, fun a b hab ↦ ?_⟩
    rcases hQ.zero_or_succ b with rfl | ⟨b', rfl⟩
    · rw [hQ.add_zero] at hab; exact ⟨hab ▸ hc2_s x hx2, hc2_0⟩
    · rw [hQ.add_succ] at hab
      obtain ⟨ha, hb'⟩ := hxsum a b' (hQ.succ_inj _ _ hab)
      exact ⟨ha, hc2_s b' hb'⟩
  have ⟨hc0, hcs, hc_down, hc_el⟩ := q_cutDown_props hQ h0 hs
  refine ⟨hc0, hcs, hc_down, fun x hx ↦ ((hP x).mp (hc_el x hx).2).1, fun x a b hx hab ↦ ?_⟩
  obtain ⟨ha2, hb2⟩ := ((hP x).mp (hc_el x hx).2).2 a b hab
  have hcomm := (hc2_comm a b ha2 hb2).1
  exact ⟨hc_down x a hx ((hQ.le_iff a x).mpr ⟨b, hcomm.symm.trans hab⟩),
    hc_down x b hx ((hQ.le_iff b x).mpr ⟨a, hab⟩)⟩

private lemma arithC4_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithC4.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, arithC4.Realize Empty.elim ![x] → arithC4.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, arithC4.Realize Empty.elim ![x] → y ≤ x →
      arithC4.Realize Empty.elim ![y]) ∧
    (∀ x : N, arithC4.Realize Empty.elim ![x] → arithC3.Realize Empty.elim ![x]) ∧
    (∀ x y z : N, arithC4.Realize Empty.elim ![x] → arithC4.Realize Empty.elim ![y] →
      arithC4.Realize Empty.elim ![z] →
      x * (y + z) = x * y + x * z ∧ (x * y) * z = x * (y * z) ∧ x * y = y * x) := by
  have ⟨_, _, _, _, hd_c0⟩ := arithD2_props hQ
  have ⟨_, _, _, hc2_d2, hc2_comm⟩ := arithC2_props hQ
  have ⟨hc3_0, hc3_s, _, hc3_c2, _⟩ := arithC3_props hQ
  have h4a : ∀ z : N, arithC4a.Realize Empty.elim ![z] ↔ arithC3.Realize Empty.elim ![z] ∧
      ∀ x y : N, arithC3.Realize Empty.elim ![x] → x * (y + z) = x * y + x * z := fun z ↦ by
    simp only [arithC4a, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
      realize_subst1, fin_snoc_single, fin_snoc_pair, realize_bvar_N, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h4a_0 : arithC4a.Realize Empty.elim ![(0 : N)] := (h4a (0 : N)).mpr
    ⟨hc3_0, fun x y _ ↦ by rw [hQ.add_zero, hQ.mul_zero, hQ.add_zero]⟩
  have h4a_s : ∀ z : N, arithC4a.Realize Empty.elim ![z] →
      arithC4a.Realize Empty.elim ![z + 1] := by
    intro z hz; obtain ⟨hz3, hzd⟩ := (h4a z).mp hz
    refine (h4a _).mpr ⟨hc3_s z hz3, fun x y hx3 ↦ ?_⟩
    have ⟨_, _, hassoc, _⟩ := (realize_arithC0 x).mp (hd_c0 x (hc2_d2 x (hc3_c2 x hx3)))
    rw [hQ.add_succ, hQ.mul_succ, hzd x y hx3, hassoc, ← hQ.mul_succ]
  have h4b : ∀ z : N, arithC4b.Realize Empty.elim ![z] ↔ arithC4a.Realize Empty.elim ![z] ∧
      (∀ y : N, arithC4a.Realize Empty.elim ![y] → (y + 1) * z = y * z + z) ∧
      (∀ x y : N, arithC4a.Realize Empty.elim ![x] → arithC4a.Realize Empty.elim ![y] →
        (x * y) * z = x * (y * z)) := fun z ↦ by
    simp only [arithC4b, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
      realize_one, realize_subst1, fin_snoc_single, fin_snoc_pair, realize_bvar_N,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ and_imp
  have h4b_0 : arithC4b.Realize Empty.elim ![(0 : N)] := (h4b (0 : N)).mpr
    ⟨h4a_0, fun y _ ↦ by rw [hQ.mul_zero, hQ.mul_zero, hQ.add_zero],
     fun x y _ _ ↦ by rw [hQ.mul_zero, hQ.mul_zero, hQ.mul_zero]⟩
  have h4b_s : ∀ z : N, arithC4b.Realize Empty.elim ![z] →
      arithC4b.Realize Empty.elim ![z + 1] := by
    intro z hz; obtain ⟨hz4a, hzs, hza⟩ := (h4b z).mp hz
    have hz3 := ((h4a z).mp hz4a).1; have hz2 := hc3_c2 z hz3
    have hz0 := (realize_arithC0 z).mp (hd_c0 z (hc2_d2 z hz2))
    refine (h4b _).mpr ⟨h4a_s z hz4a, fun y hy4a ↦ ?_, fun x y hx4a hy4a ↦ ?_⟩
    · have hy3 := ((h4a y).mp hy4a).1; have hy2 := hc3_c2 y hy3
      have hy0 := (realize_arithC0 y).mp (hd_c0 y (hc2_d2 y hy2))
      rw [hQ.mul_succ, hzs y hy4a, hQ.add_succ, hy0.2.2.1 (y * z) z, (hc2_comm z y hz2 hy2).1,
        ← hz0.2.2.1 (y * z) y, ← hQ.add_succ, ← hQ.mul_succ]
    · have hx3 := ((h4a x).mp hx4a).1; have hyd := ((h4a y).mp hy4a).2
      rw [hQ.mul_succ, hza x y hx4a hy4a, ← hyd x (y * z) hx3, ← hQ.mul_succ]
  have h4c : ∀ z : N, arithC4c.Realize Empty.elim ![z] ↔ arithC4b.Realize Empty.elim ![z] ∧
      ∀ y : N, arithC4b.Realize Empty.elim ![y] → y * z = z * y := fun z ↦ by
    simp only [arithC4c, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_mul, realize_subst1,
      fin_snoc_single, realize_bvar_N, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h4c_0 : arithC4c.Realize Empty.elim ![(0 : N)] := (h4c (0 : N)).mpr ⟨h4b_0, fun y hy ↦ by
    have hy3 := ((h4a y).mp ((h4b y).mp hy).1).1
    have hy0 := (realize_arithC0 y).mp (hd_c0 y (hc2_d2 y (hc3_c2 y hy3)))
    rw [hQ.mul_zero, hy0.2.2.2.2.1]⟩
  have h4c_s : ∀ z : N, arithC4c.Realize Empty.elim ![z] →
      arithC4c.Realize Empty.elim ![z + 1] := by
    intro z hz; obtain ⟨hz4b, hzc⟩ := (h4c z).mp hz
    refine (h4c _).mpr ⟨h4b_s z hz4b, fun y hy4b ↦ ?_⟩
    rw [hQ.mul_succ, hzc y hy4b, ((h4b y).mp hy4b).2.1 z ((h4b z).mp hz4b).1]
  have ⟨hc0, hcs, hc_down, hc_el⟩ := q_cutDown_props hQ h4c_0 (fun z _ hz ↦ h4c_s z hz)
  refine ⟨hc0, hcs, hc_down,
    fun x hx ↦ ((h4a x).mp ((h4b x).mp ((h4c x).mp (hc_el x hx).2).1).1).1,
    fun x y z hx hy hz ↦ ?_⟩
  have hxb := ((h4c x).mp (hc_el x hx).2).1; have hyb := ((h4c y).mp (hc_el y hy).2).1
  have hzb := ((h4c z).mp (hc_el z hz).2).1
  have hxa := ((h4b x).mp hxb).1; have hya := ((h4b y).mp hyb).1; have hza := ((h4b z).mp hzb).1
  exact ⟨((h4a z).mp hza).2 x y ((h4a x).mp hxa).1,
    ((h4b z).mp hzb).2.2 x y hxa hya, ((h4c y).mp (hc_el y hy).2).2 x hxb⟩

private lemma arithC5_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] (hQ : QFacts N) :
    arithC5.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, arithC5.Realize Empty.elim ![x] → arithC5.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, arithC5.Realize Empty.elim ![x] → y ≤ x →
      arithC5.Realize Empty.elim ![y]) ∧
    (∀ x : N, arithC5.Realize Empty.elim ![x] → arithC4.Realize Empty.elim ![x]) ∧
    (∀ x y : N, arithC5.Realize Empty.elim ![x] → arithC5.Realize Empty.elim ![y] →
      arithC5.Realize Empty.elim ![x + y]) := by
  have ⟨_, _, _, _, hd_c0⟩ := arithD2_props hQ
  have ⟨_, _, _, hc2_d2, hc2_comm⟩ := arithC2_props hQ
  have ⟨_, _, _, hc3_c2, hc3_sum⟩ := arithC3_props hQ
  have ⟨hc4_0, hc4_s, hc4_down, hc4_c3, _⟩ := arithC4_props hQ
  have hiff : ∀ x : N, arithC5.Realize Empty.elim ![x] ↔ arithC4.Realize Empty.elim ![x] ∧
      ∀ y : N, arithC4.Realize Empty.elim ![y] →
        arithC4.Realize Empty.elim ![y + x] := fun x ↦ by
    simp only [arithC5, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_subst1, fin_snoc_single, realize_add, realize_bvar_N,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(hiff (0 : N)).mpr ⟨hc4_0, fun y hy ↦ by rwa [hQ.add_zero]⟩, fun x hx ↦ ?_,
    fun x y hx hyx ↦ ?_, fun x hx ↦ ((hiff x).mp hx).1, fun x y hx hy ↦ ?_⟩
  · obtain ⟨hx4, hxadd⟩ := (hiff x).mp hx
    exact (hiff _).mpr ⟨hc4_s x hx4, fun y hy ↦ by
      rw [hQ.add_succ]; exact hc4_s _ (hxadd y hy)⟩
  · obtain ⟨hx4, hxadd⟩ := (hiff x).mp hx; have hy4 := hc4_down x y hx4 hyx
    refine (hiff y).mpr ⟨hy4, fun w hw ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hQ.le_iff y x).mp hyx
    obtain ⟨ha3, _⟩ := hc3_sum x a y (hc4_c3 x hx4) ha
    have ha2 := hc3_c2 a ha3; have hw2 := hc3_c2 w (hc4_c3 w hw)
    have hy2 := hc3_c2 y (hc4_c3 y hy4)
    have hy0 := (realize_arithC0 y).mp (hd_c0 y (hc2_d2 y hy2))
    have hle : w + y ≤ w + x := (hQ.le_iff (w + y) (w + x)).mpr ⟨a, by
      rw [← hy0.2.2.1 a w, (hc2_comm a w ha2 hw2).1, hy0.2.2.1 w a, ha]⟩
    exact hc4_down (w + x) (w + y) (hxadd w hw) hle
  · obtain ⟨hx4, hxadd⟩ := (hiff x).mp hx; obtain ⟨hy4, hyadd⟩ := (hiff y).mp hy
    refine (hiff _).mpr ⟨?_, fun w hw ↦ ?_⟩
    · rw [(hc2_comm x y (hc3_c2 x (hc4_c3 x hx4)) (hc3_c2 y (hc4_c3 y hy4))).1]
      exact hxadd y hy4
    · have hy0 := (realize_arithC0 y).mp (hd_c0 y (hc2_d2 y (hc3_c2 y (hc4_c3 y hy4))))
      rw [← hy0.2.2.1 w x]; exact hyadd (w + x) (hxadd w hw)

private lemma realize_paCutArith_props {N : Type*}
    [Zero N] [One N] [Add N] [Mul N] [LE N] [CompatibleArithmetic N] [N ⊨ robinsonQ] :
    paCutArith.Realize Empty.elim ![(0 : N)] ∧
    (∀ x : N, paCutArith.Realize Empty.elim ![x] → paCutArith.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : N, paCutArith.Realize Empty.elim ![x] → paCutArith.Realize Empty.elim ![y] →
      paCutArith.Realize Empty.elim ![x + y]) ∧
    (∀ x y : N, paCutArith.Realize Empty.elim ![x] → paCutArith.Realize Empty.elim ![y] →
      paCutArith.Realize Empty.elim ![x * y]) ∧
    (∀ x y : N, paCutArith.Realize Empty.elim ![x] → y ≤ x →
      paCutArith.Realize Empty.elim ![y]) ∧
    (∀ x : N, paCutArith.Realize Empty.elim ![x] → arithC4.Realize Empty.elim ![x]) := by
  have hQ : QFacts N := qFacts_of_models
  have ⟨_, _, hc2_comm⟩ := (arithC2_props hQ).2.2
  have ⟨_, _, _, hc3_c2, hc3_sum⟩ := arithC3_props hQ
  have ⟨_, _, _, hc4_c3, hc4_mul⟩ := arithC4_props hQ
  have ⟨hc5_0, hc5_s, hc5_down, hc5_c4, hc5_add⟩ := arithC5_props hQ
  have hiff : ∀ x : N, paCutArith.Realize Empty.elim ![x] ↔ arithC5.Realize Empty.elim ![x] ∧
      ∀ y : N, arithC5.Realize Empty.elim ![y] →
        arithC5.Realize Empty.elim ![y * x] := fun x ↦ by
    simp only [paCutArith, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_subst1, fin_snoc_single, realize_mul, realize_bvar_N,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(hiff (0 : N)).mpr ⟨hc5_0, fun y _ ↦ by rwa [hQ.mul_zero]⟩, fun x hx ↦ ?_,
    fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hyx ↦ ?_,
    fun x hx ↦ hc5_c4 x ((hiff x).mp hx).1⟩
  · obtain ⟨hx5, hxmul⟩ := (hiff x).mp hx
    exact (hiff _).mpr
      ⟨hc5_s x hx5, fun y hy ↦ by rw [hQ.mul_succ]; exact hc5_add _ _ (hxmul y hy) hy⟩
  · obtain ⟨hx5, hxmul⟩ := (hiff x).mp hx; obtain ⟨hy5, hymul⟩ := (hiff y).mp hy
    refine (hiff _).mpr ⟨hc5_add x y hx5 hy5, fun w hw ↦ ?_⟩
    rw [(hc4_mul w x y (hc5_c4 w hw) (hc5_c4 x hx5) (hc5_c4 y hy5)).1]
    exact hc5_add _ _ (hxmul w hw) (hymul w hw)
  · obtain ⟨hx5, hxmul⟩ := (hiff x).mp hx; obtain ⟨hy5, hymul⟩ := (hiff y).mp hy
    refine (hiff _).mpr ⟨hymul x hx5, fun w hw ↦ ?_⟩
    rw [← (hc4_mul w x y (hc5_c4 w hw) (hc5_c4 x hx5) (hc5_c4 y hy5)).2.1]
    exact hymul _ (hxmul w hw)
  · obtain ⟨hx5, hxmul⟩ := (hiff x).mp hx; have hy5 := hc5_down x y hx5 hyx
    refine (hiff y).mpr ⟨hy5, fun w hw ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hQ.le_iff y x).mp hyx
    have ha3 := (hc3_sum x a y (hc4_c3 x (hc5_c4 x hx5)) ha).1
    have ha4 := (arithC4_props hQ).2.2.1 x a (hc5_c4 x hx5)
      ((hQ.le_iff a x).mpr ⟨y, (hc2_comm y a (hc3_c2 y (hc4_c3 y (hc5_c4 y hy5)))
        (hc3_c2 a ha3)).1.trans ha⟩)
    have hwd := (hc4_mul w a y (hc5_c4 w hw) ha4 (hc5_c4 y hy5)).1
    exact hc5_down (w * x) (w * y) (hxmul w hw)
      ((hQ.le_iff (w * y) (w * x)).mpr ⟨w * a, by rw [← hwd, ha]⟩)

/-- Restricts the interpreted domain of an interpretation `I` by a unary formula `J`. -/
def SyntacticInterpretation.restrictCut {L : Language.{u, v}} {L' : Language.{u₁, v₁}}
    (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1) :
    L.SyntacticInterpretation L' where
  domFormula := I.domFormula ⊓
    (J.relabel (Empty.elim : Empty → Fin 1 ⊕ Fin 0)).substBound ![Term.var (Sum.inl 0)]
  eqFormula := I.eqFormula
  funFormula := I.funFormula
  relFormula := I.relFormula

/-- Definitional unfolding of `SyntacticInterpretation.restrictCut`. -/
theorem SyntacticInterpretation.restrictCut_def {L : Language.{u, v}} {L' : Language.{u₁, v₁}}
    (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1) :
    I.restrictCut J =
      { domFormula := I.domFormula ⊓
          (J.relabel (Empty.elim : Empty → Fin 1 ⊕ Fin 0)).substBound ![Term.var (Sum.inl 0)]
        eqFormula := I.eqFormula
        funFormula := I.funFormula
        relFormula := I.relFormula } := rfl

@[simp]
theorem SyntacticInterpretation.restrictCut_eqFormula {L : Language.{u, v}}
    {L' : Language.{u₁, v₁}} (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1) :
    (I.restrictCut J).eqFormula = I.eqFormula := rfl

@[simp]
theorem SyntacticInterpretation.restrictCut_funFormula {L : Language.{u, v}}
    {L' : Language.{u₁, v₁}} (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1)
    {m : ℕ} (f : L'.Functions m) :
    (I.restrictCut J).funFormula f = I.funFormula f := rfl

@[simp]
theorem SyntacticInterpretation.restrictCut_relFormula {L : Language.{u, v}}
    {L' : Language.{u₁, v₁}} (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1)
    {m : ℕ} (r : L'.Relations m) :
    (I.restrictCut J).relFormula r = I.relFormula r := rfl

@[grind =]
theorem SyntacticInterpretation.mem_domSet_restrictCut_iff {L : Language.{u, v}}
    {L' : Language.{u₁, v₁}} (I : L.SyntacticInterpretation L') (J : L.BoundedFormula Empty 1)
    (M : Type w) [L.Structure M] (a : M) :
    a ∈ (I.restrictCut J).domSet M ↔ a ∈ I.domSet M ∧ J.Realize Empty.elim ![a] := by
  rw [SyntacticInterpretation.mem_domSet_iff, SyntacticInterpretation.restrictCut_def,
    BoundedFormula.realize_inf, realize_substBound, BoundedFormula.realize_relabel,
    SyntacticInterpretation.mem_domSet_iff]
  refine and_congr_right fun _ ↦ iff_of_eq <|
    congr (congrArg J.Realize (Subsingleton.elim _ _)) (funext fun i ↦ by fin_cases i; rfl)

end RobinsonQToPaMinus
end FirstOrder.Language
end

public section
namespace FirstOrder.Language
open FirstOrder FirstOrder.Arithmetic BoundedFormula

universe u v in
/-- Unary `L`-formula defining the Nelson–Solovay `paMinusTheory` cut inside `I.domFormula`. -/
def SyntacticInterpretation.paCutFormula {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) : L.BoundedFormula Empty 1 :=
  relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula ⊓ I.translateFormula false paCutArith

end FirstOrder.Language
end

@[expose] public section
namespace FirstOrder.Language
open FirstOrder FirstOrder.Arithmetic BoundedFormula

section RobinsonQToPaMinusPart2
universe u v u₁ v₁ w w'

private lemma realize_paCutFormula_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (x : M) :
    I.paCutFormula.Realize Empty.elim ![x] ↔
      x ∈ I.domSet M ∧ paCutArith.Realize Empty.elim ![π x] := by
  rw [SyntacticInterpretation.paCutFormula, BoundedFormula.realize_inf, realize_domAt]
  exact and_congr_right fun hx ↦ realize_translate1 hI paCutArith hx

private lemma restrictCut_interprets {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {T : L.Theory} {J : L.BoundedFormula Empty 1}
    (hI : T.InterpretsVia robinsonQ I) (hJ : I.IsDefinableCut T J)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    let Q := I.InterpretedQuotient M hV.equivalence
    let S := {q : Q // ∃ x : M, J.Realize Empty.elim ![x] ∧ hV.proj x = q}
    ∃ (instS : Language.arithmetic.Structure S) (πS : M → S),
      @SyntacticInterpretation.Interprets _ _ (I.restrictCut J) M _ S instS πS ∧
      (∀ x : M, x ∈ (I.restrictCut J).domSet M → (πS x).1 = hV.proj x) ∧
      (Structure.funMap (M := S) (L := Language.arithmetic) zeroFunc ![] ).1 =
        Structure.funMap (M := Q) zeroFunc ![] ∧
      (Structure.funMap (M := S) (L := Language.arithmetic) oneFunc ![] ).1 =
        Structure.funMap (M := Q) oneFunc ![] ∧
      (∀ a b : S, (Structure.funMap (M := S) (L := Language.arithmetic) addFunc ![a, b]).1 =
        Structure.funMap (M := Q) addFunc ![a.1, b.1]) ∧
      (∀ a b : S, (Structure.funMap (M := S) (L := Language.arithmetic) mulFunc ![a, b]).1 =
        Structure.funMap (M := Q) mulFunc ![a.1, b.1]) ∧
      (∀ a b : S, @Structure.RelMap Language.arithmetic S instS 2 leSymb ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a.1, b.1]) := by
  classical
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  let Q := I.InterpretedQuotient M hV.equivalence
  let S := {q : Q // ∃ x : M, J.Realize Empty.elim ![x] ∧ hV.proj x = q}
  have _ : Q ⊨ robinsonQ := hI.models_quotient M
  have _ : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
  have hsub : ∀ x : M, J.Realize Empty.elim ![x] → x ∈ I.domSet M :=
    (I.realize_cutSubsetDomSentence_iff M J).mp (hJ.2.1.realize_sentence M)
  obtain ⟨z0, hz0, hπz0, hJz0⟩ := (I.realize_atNumeral_iff hV.interprets_quotient J 0).mp
    (hJ.2.2.1.realize_sentence M)
  have h0S : ∃ x : M, J.Realize Empty.elim ![x] ∧ hV.proj x = Structure.funMap zeroFunc ![] :=
    ⟨z0, hJz0, hπz0.trans (evalNumeral_zero Q)⟩
  obtain ⟨z1, hz1, hπz1⟩ := hV.interprets_quotient.surjOn_dom (Structure.funMap oneFunc ![] )
  have hJz1 : J.Realize Empty.elim ![z1] := by
    have h1eq :
        hV.proj z1 = Structure.funMap addFunc ![hV.proj z0, Structure.funMap oneFunc ![] ] :=
      hπz1.trans (evalNumeral_one.trans ((evalNumeral_succ Q 0).trans (by rw [← hπz0])))
    exact ((I.realize_cutClosedSuccSentence_iff hV.interprets_quotient J).mp
      (hJ.2.2.2.1.realize_sentence M)) z0 z1 hz0 hz1 hJz0 h1eq
  have h1S : ∃ x : M, J.Realize Empty.elim ![x] ∧ hV.proj x = Structure.funMap oneFunc ![] :=
    ⟨z1, hJz1, hπz1⟩
  have haddS : ∀ a b : S, ∃ x : M, J.Realize Empty.elim ![x] ∧
      hV.proj x = Structure.funMap addFunc ![a.1, b.1] := fun a b ↦ by
    obtain ⟨xa, hJa, hπa⟩ := a.2; obtain ⟨xb, hJb, hπb⟩ := b.2
    obtain ⟨z, hz, hπz⟩ := hV.interprets_quotient.surjOn_dom
      (Structure.funMap addFunc ![hV.proj xa, hV.proj xb])
    exact ⟨z, ((I.realize_cutClosedAddSentence_iff hV.interprets_quotient J).mp
      (hJ.2.2.2.2.1.realize_sentence M)) xa xb z (hsub xa hJa) (hsub xb hJb) hz hJa hJb hπz,
      by rw [hπz, hπa, hπb]⟩
  have hmulS : ∀ a b : S, ∃ x : M, J.Realize Empty.elim ![x] ∧
      hV.proj x = Structure.funMap mulFunc ![a.1, b.1] := fun a b ↦ by
    obtain ⟨xa, hJa, hπa⟩ := a.2; obtain ⟨xb, hJb, hπb⟩ := b.2
    obtain ⟨z, hz, hπz⟩ := hV.interprets_quotient.surjOn_dom
      (Structure.funMap mulFunc ![hV.proj xa, hV.proj xb])
    exact ⟨z, ((I.realize_cutClosedMulSentence_iff hV.interprets_quotient J).mp
      (hJ.2.2.2.2.2.1.realize_sentence M)) xa xb z (hsub xa hJa) (hsub xb hJb) hz hJa hJb hπz,
      by rw [hπz, hπa, hπb]⟩
  let instS : Language.arithmetic.Structure S :=
    { funMap := fun {m} f xs ↦ match m, f with
        | 0, Sum.inl .zero => ⟨Structure.funMap zeroFunc ![], h0S⟩
        | 0, Sum.inl .one => ⟨Structure.funMap oneFunc ![], h1S⟩
        | 2, Sum.inl .add =>
          ⟨Structure.funMap addFunc ![(xs 0).1, (xs 1).1], haddS (xs 0) (xs 1)⟩
        | 2, Sum.inl .mul =>
          ⟨Structure.funMap mulFunc ![(xs 0).1, (xs 1).1], hmulS (xs 0) (xs 1)⟩
        | _, Sum.inr f => f.elim
      RelMap := fun {m} R xs ↦ match m, R with
        | _, Sum.inl r => r.elim
        | 2, Sum.inr .le =>
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![(xs 0).1, (xs 1).1] }
  let πS : M → S := fun x ↦ if hx : J.Realize Empty.elim ![x] then ⟨hV.proj x, x, hx, rfl⟩
    else ⟨Structure.funMap zeroFunc ![], h0S⟩
  have hπS : ∀ x : M,
      x ∈ (I.restrictCut J).domSet M → (πS x).1 = hV.proj x := fun x hx ↦ by
    have hJx := ((I.mem_domSet_restrictCut_iff J M x).mp hx).2
    dsimp only [πS]; rw [dite_eq_left_of_eq_true (eq_true hJx)]
  refine ⟨instS, πS, ⟨?_, ?_, ?_, ?_⟩, hπS, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ Iff.rfl⟩
  · rintro ⟨q, x, hx, rfl⟩
    exact ⟨x, (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hsub x hx, hx⟩,
      Subtype.ext (by simp [πS, hx])⟩
  · intro a₁ a₂ ha₁ ha₂
    rw [SyntacticInterpretation.restrictCut_def]; dsimp only
    rw [hV.interprets_quotient.eqFormula_iff
        (hsub _ ((I.mem_domSet_restrictCut_iff J M a₁).mp ha₁).2)
        (hsub _ ((I.mem_domSet_restrictCut_iff J M a₂).mp ha₂).2),
      Subtype.ext_iff, hπS a₁ ha₁, hπS a₂ ha₂]
  · intro m f zs y hzs hy
    rw [SyntacticInterpretation.restrictCut_def]; dsimp only
    have hzs' : ∀ i, zs i ∈ I.domSet M :=
      fun i ↦ hsub _ ((I.mem_domSet_restrictCut_iff J M (zs i)).mp (hzs i)).2
    have hy' : y ∈ I.domSet M := hsub _ ((I.mem_domSet_restrictCut_iff J M y).mp hy).2
    rw [hV.interprets_quotient.funFormula_iff f zs y hzs' hy', Subtype.ext_iff, hπS y hy]
    rcases f with f | f
    · cases f with
      | zero =>
        change Structure.funMap (M := Q) zeroFunc (hV.proj ∘ zs) = _ ↔ _
        rw [Subsingleton.elim (hV.proj ∘ zs) ![] ]; rfl
      | one =>
        change Structure.funMap (M := Q) oneFunc (hV.proj ∘ zs) = _ ↔ _
        rw [Subsingleton.elim (hV.proj ∘ zs) ![] ]; rfl
      | add =>
        have hp : hV.proj ∘ zs = ![hV.proj (zs 0), hV.proj (zs 1)] := by
          ext i; fin_cases i <;> rfl
        change Structure.funMap (M := Q) addFunc (hV.proj ∘ zs) = _ ↔
          Structure.funMap (M := Q) addFunc ![(πS (zs 0)).1, (πS (zs 1)).1] = _
        rw [hp, hπS (zs 0) (hzs 0), hπS (zs 1) (hzs 1)]
      | mul =>
        have hp : hV.proj ∘ zs = ![hV.proj (zs 0), hV.proj (zs 1)] := by
          ext i; fin_cases i <;> rfl
        change Structure.funMap (M := Q) mulFunc (hV.proj ∘ zs) = _ ↔
          Structure.funMap (M := Q) mulFunc ![(πS (zs 0)).1, (πS (zs 1)).1] = _
        rw [hp, hπS (zs 0) (hzs 0), hπS (zs 1) (hzs 1)]
    · exact f.elim
  · intro m R zs hzs
    rw [SyntacticInterpretation.restrictCut_def]; dsimp only
    have hzs' : ∀ i, zs i ∈ I.domSet M :=
      fun i ↦ hsub _ ((I.mem_domSet_restrictCut_iff J M (zs i)).mp (hzs i)).2
    rw [hV.interprets_quotient.relFormula_iff R zs hzs']
    rcases R with R | R
    · exact R.elim
    · cases R
      have hp₁ : hV.proj ∘ zs = ![hV.proj (zs 0), hV.proj (zs 1)] := by
        ext i; fin_cases i <;> rfl
      have hpS : πS ∘ zs = ![πS (zs 0), πS (zs 1)] := by
        ext i; fin_cases i <;> rfl
      have hp₂ : ∀ a b : S,
          @Structure.RelMap Language.arithmetic S instS 2 (Sum.inr orderRel.le) ![a, b] ↔
          @Structure.RelMap Language.arithmetic Q _ 2 (Sum.inr orderRel.le) ![a.1, b.1] :=
        fun _ _ ↦ Iff.rfl
      rw [hp₁, hpS, hp₂, hπS (zs 0) (hzs 0), hπS (zs 1) (hzs 1)]

/-- `I.paCutFormula` is a $T$-provable definable cut of `I` whenever
`T.InterpretsVia robinsonQ I`. -/
theorem SyntacticInterpretation.isDefinableCut_paCut {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} (hI : T.InterpretsVia robinsonQ I) :
    I.IsDefinableCut T I.paCutFormula := by
  refine (SyntacticInterpretation.isDefinableCut_iff_forall_model I hI.1 I.paCutFormula).mpr
    fun M _ _ _ ↦ ?_
  let hVM := hI.validIn_of_models M
  let _ := hVM.quotientStructure
  let Q := I.InterpretedQuotient M hVM.equivalence
  have _ : Q ⊨ robinsonQ := hI.models_quotient M
  let _ := zeroOfStructure Q; let _ := oneOfStructure Q; let _ := addOfStructure Q
  let _ := mulOfStructure Q; let _ := FirstOrder.Arithmetic.leOfStructure Q
  let _ := compatibleArithmeticOfStructure Q
  have hP := realize_paCutArith_props (N := Q)
  have hcut := fun x ↦ realize_paCutFormula_iff hVM.interprets_quotient x
  obtain ⟨z0, hz0, hπz0⟩ := hVM.interprets_quotient.surjOn_dom (evalNumeral Q 0)
  refine ⟨fun x y hx hy hπ ↦ by
      rw [hcut x, hcut y, hπ]; exact and_congr_left fun _ ↦ ⟨fun _ ↦ hy, fun _ ↦ hx⟩,
    fun x hx ↦ ((hcut x).mp hx).1, ⟨z0, hz0, hπz0, (hcut z0).mpr ⟨hz0, ?_⟩⟩,
    fun x y _ hy hx hπy ↦ (hcut y).mpr ⟨hy, ?_⟩,
    fun x y z _ _ hz hx hy hπz ↦ (hcut z).mpr ⟨hz, ?_⟩,
    fun x y z _ _ hz hx hy hπz ↦ (hcut z).mpr ⟨hz, ?_⟩,
    fun x y _ hy hx hle ↦ (hcut y).mpr ⟨hy, ?_⟩⟩
  · have h' : hVM.proj z0 = (0 : Q) := hπz0.trans (evalNumeral_zero Q)
    exact h' ▸ hP.1
  · have h' : hVM.proj y = hVM.proj x + 1 := by simpa [realize_add, realize_one] using hπy
    exact h' ▸ hP.2.1 _ ((hcut x).mp hx).2
  · have h' : hVM.proj z = hVM.proj x + hVM.proj y := by simpa [realize_add] using hπz
    exact h' ▸ hP.2.2.1 _ _ ((hcut x).mp hx).2 ((hcut y).mp hy).2
  · have h' : hVM.proj z = hVM.proj x * hVM.proj y := by simpa [realize_mul] using hπz
    exact h' ▸ hP.2.2.2.1 _ _ ((hcut x).mp hx).2 ((hcut y).mp hy).2
  · exact hP.2.2.2.2.1 _ _ ((hcut x).mp hx).2 ((leOfStructure_le_iff Q _ _).mp hle)

private lemma models_paMinusTheory_of_paCutSub {Q : Type*} [Language.arithmetic.Structure Q]
    [Q ⊨ robinsonQ] (S : Type*) [instS : Language.arithmetic.Structure S] (f : S → Q)
    (hf_inj : Function.Injective f) (hf_mem : ∀ s : S, paCutArith.Realize Empty.elim ![f s])
    (hf_surj : ∀ q : Q, paCutArith.Realize Empty.elim ![q] → ∃ s : S, f s = q)
    (hf0 : f (Structure.funMap zeroFunc ![] ) = Structure.funMap zeroFunc ![] )
    (hf1 : f (Structure.funMap oneFunc ![] ) = Structure.funMap oneFunc ![] )
    (hfadd : ∀ a b : S, f (Structure.funMap addFunc ![a, b]) =
      Structure.funMap addFunc ![f a, f b])
    (hfmul : ∀ a b : S, f (Structure.funMap mulFunc ![a, b]) =
      Structure.funMap mulFunc ![f a, f b])
    (hfle : ∀ a b : S, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![f a, f b]) :
    S ⊨ paMinusTheory := by
  let _ := zeroOfStructure Q; let _ := oneOfStructure Q; let _ := addOfStructure Q
  let _ := mulOfStructure Q; let _ := FirstOrder.Arithmetic.leOfStructure Q
  let _ := compatibleArithmeticOfStructure Q
  let _ := zeroOfStructure S; let _ := oneOfStructure S; let _ := addOfStructure S
  let _ := mulOfStructure S; let _ := FirstOrder.Arithmetic.leOfStructure S
  have hQ : QFacts Q := qFacts_of_models
  have _ : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
  have hP := realize_paCutArith_props (N := Q)
  have ⟨_, _, _, hc2_d2, hc2_comm⟩ := arithC2_props hQ
  have ⟨_, _, _, hc3_c2, hc3_sum⟩ := arithC3_props hQ
  have ⟨_, _, hc4_down, hc4_c3, hc4_mul⟩ := arithC4_props hQ
  have ⟨_, _, _, hd_tr, hd_c0⟩ := arithD2_props hQ
  have hc4 : ∀ s : S, arithC4.Realize Empty.elim ![f s] := fun s ↦ hP.2.2.2.2.2 (f s) (hf_mem s)
  have hc3 : ∀ s : S, arithC3.Realize Empty.elim ![f s] := fun s ↦ hc4_c3 _ (hc4 s)
  have hc2 : ∀ s : S, arithC2.Realize Empty.elim ![f s] := fun s ↦ hc3_c2 _ (hc3 s)
  have hc0 : ∀ s : S, arithC0.Realize Empty.elim ![f s] := fun s ↦ hd_c0 _ (hc2_d2 _ (hc2 s))
  have hf_add' : ∀ a b : S, f (a + b) = f a + f b := hfadd
  have hf_mul' : ∀ a b : S, f (a * b) = f a * f b := hfmul
  have hf_zero' : f 0 = 0 := hf0
  have hf_one' : f 1 = 1 := hf1
  have hf_le' : ∀ a b : S, a ≤ b ↔ f a ≤ f b := fun a b ↦ by
    change Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![f a, f b]
    exact hfle a b
  have hadd_assoc : ∀ x y z : S, (x + y) + z = x + (y + z) := fun x y z ↦ hf_inj (by
    simp only [hf_add']; exact ((realize_arithC0 _).mp (hc0 z)).2.2.1 (f x) (f y))
  have hadd_comm : ∀ x y : S, x + y = y + x := fun x y ↦ hf_inj (by
    simp only [hf_add']; exact (hc2_comm (f x) (f y) (hc2 x) (hc2 y)).1)
  have hadd_zero : ∀ x : S, x + 0 = x := fun x ↦ hf_inj (by
    rw [hf_add', hf_zero']; exact hQ.add_zero (f x))
  have hmul_assoc : ∀ x y z : S, (x * y) * z = x * (y * z) := fun x y z ↦ hf_inj (by
    simp only [hf_mul']; exact (hc4_mul (f x) (f y) (f z) (hc4 x) (hc4 y) (hc4 z)).2.1)
  have hmul_comm : ∀ x y : S, x * y = y * x := fun x y ↦ hf_inj (by
    simp only [hf_mul']; exact (hc4_mul (f x) (f y) (f 0) (hc4 x) (hc4 y) (hc4 0)).2.2)
  have hmul_one : ∀ x : S, x * 1 = x := fun x ↦ hf_inj (by
    rw [hf_mul', hf_one']
    rw [(hc4_mul (f x) (1 : Q) (0 : Q) (hc4 x)
      (by simpa [hf_one'] using hc4 1) (by simpa [hf_zero'] using hc4 0)).2.2]
    exact ((realize_arithC0 _).mp (hc0 x)).2.2.2.2.2)
  have hmul_zero : ∀ x : S, x * 0 = 0 := fun x ↦ hf_inj (by
    rw [hf_mul', hf_zero']; exact hQ.mul_zero (f x))
  have hdistrib : ∀ x y z : S, x * (y + z) = x * y + x * z := fun x y z ↦ hf_inj (by
    simp only [hf_mul', hf_add']; exact (hc4_mul (f x) (f y) (f z) (hc4 x) (hc4 y) (hc4 z)).1)
  have h01 : (0 : S) ≠ 1 := fun h ↦ by
    have h' := congrArg f h; rw [hf_zero', hf_one'] at h'
    have h01Q : (0 : Q) ≠ 1 := fun e ↦ by
      have e' : evalNumeral Q 0 = evalNumeral Q 1 := by
        rw [evalNumeral_zero, evalNumeral_succ, evalNumeral_zero]
        change (0 : Q) = (0 : Q) + 1
        rw [q_zero_add_one hQ]; exact e
      have := evalNumeral_injective e'; omega
    exact h01Q h'
  have hle_refl : ∀ x : S, x ≤ x := fun x ↦ (hf_le' x x).mpr ((hQ.le_iff (f x) (f x)).mpr
    ⟨0, ((realize_arithC0 _).mp (hc0 x)).1⟩)
  have hle_trans : ∀ x y z : S, x ≤ y → y ≤ z → x ≤ z := fun x y z hxy hyz ↦
    (hf_le' x z).mpr (hd_tr (f z) (f y) (f x) (hc2_d2 _ (hc2 z))
      ((hf_le' y z).mp hyz) ((hf_le' x y).mp hxy))
  have hle_antisymm : ∀ x y : S, x ≤ y → y ≤ x → x = y := fun x y hxy hyx ↦ hf_inj (by
    obtain ⟨a, ha⟩ := (hQ.le_iff (f x) (f y)).mp ((hf_le' x y).mp hxy)
    obtain ⟨b, hb⟩ := (hQ.le_iff (f y) (f x)).mp ((hf_le' y x).mp hyx)
    have h0x := ((realize_arithC0 _).mp (hc0 x)).1
    have h0y := ((realize_arithC0 _).mp (hc0 y)).1
    have hass := ((realize_arithC0 _).mp (hc0 x)).2.2.1
    have hcan := ((realize_arithC0 _).mp (hc0 x)).2.2.2.1
    have hba : b + a = 0 := hcan (b + a) 0 (by rw [hass b a, ha, hb, h0x])
    rw [(q_add_eq_zero hQ hba).1, h0y] at hb; exact hb.symm)
  have hle_total : ∀ x y : S, x ≤ y ∨ y ≤ x := fun x y ↦ by
    rcases (hc2_comm (f x) (f y) (hc2 x) (hc2 y)).2 with h | h
    · exact Or.inl ((hf_le' x y).mpr h)
    · exact Or.inr ((hf_le' y x).mpr h)
  have hle_iff_add : ∀ x y : S, x ≤ y ↔ ∃ z : S, x + z = y := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (hQ.le_iff (f x) (f y)).mp ((hf_le' x y).mp hxy)
      have ha3 := (hc3_sum (f y) a (f x) (hc3 y) ha).1
      have ha_cut : paCutArith.Realize Empty.elim ![a] := hP.2.2.2.2.1 (f y) a (hf_mem y)
        ((hQ.le_iff a (f y)).mpr ⟨f x, by rw [(hc2_comm (f x) a (hc2 x) (hc3_c2 _ ha3)).1, ha]⟩)
      obtain ⟨z, hz⟩ := hf_surj a ha_cut
      exact ⟨z, hf_inj (by rw [hf_add', hz, (hc2_comm (f x) a (hc2 x) (hc3_c2 _ ha3)).1, ha])⟩
    · exact (hf_le' x y).mpr ((hQ.le_iff (f x) (f y)).mpr
        ⟨f z, by rw [← hf_add', hadd_comm z x, hz]⟩)
  have hadd_lt : ∀ x y z : S,
      (x ≤ y ∧ ¬ (y ≤ x)) → (x + z ≤ y + z ∧ ¬ (y + z ≤ x + z)) :=
    fun x y z ⟨hxy_le, hyx_nle⟩ ↦ by
      obtain ⟨a, ha⟩ := (hle_iff_add x y).mp hxy_le
      refine ⟨(hle_iff_add (x + z) (y + z)).mpr
        ⟨a, by rw [hadd_assoc, hadd_comm z a, ← hadd_assoc, ha]⟩, fun hle ↦ hyx_nle ?_⟩
      obtain ⟨b, hb⟩ := (hle_iff_add (y + z) (x + z)).mp hle
      have hcan := ((realize_arithC0 _).mp (hc0 (x + z))).2.2.2.1
      have hab : f (a + b) = 0 := hcan (f (a + b)) 0 (by
        have heq : (a + b) + (x + z) = 0 + (x + z) := by
          rw [hadd_comm a b, hadd_assoc b a (x + z), hadd_comm a (x + z),
            hadd_assoc x z a, hadd_comm z a, ← hadd_assoc x a z, ha,
            hadd_comm b (y + z), hb]
          exact ((hadd_comm 0 (x + z)).trans (hadd_zero (x + z))).symm
        rw [← hf_add', heq, hf_add', hf_zero'])
      have ha0 : a = 0 :=
        hf_inj ((q_add_eq_zero hQ (by simpa [hf_add'] using hab)).1.trans hf_zero'.symm)
      rw [ha0, hadd_zero] at ha; subst ha; exact hle_refl x
  have hmul_lt : ∀ x y z : S, (x ≤ y ∧ ¬ (y ≤ x)) → (0 ≤ z ∧ ¬ (z ≤ 0)) →
      (x * z ≤ y * z ∧ ¬ (y * z ≤ x * z)) :=
    fun x y z ⟨hxy_le, hyx_nle⟩ ⟨_, hz0⟩ ↦ by
      obtain ⟨a, ha⟩ := (hle_iff_add x y).mp hxy_le
      refine ⟨(hle_iff_add (x * z) (y * z)).mpr ⟨a * z, by
        rw [← ha, hmul_comm (x + a) z, hdistrib, hmul_comm z x, hmul_comm z a]⟩,
        fun hle ↦ hyx_nle ?_⟩
      obtain ⟨b, hb⟩ := (hle_iff_add (y * z) (x * z)).mp hle
      have hcan := ((realize_arithC0 _).mp (hc0 (x * z))).2.2.2.1
      have hsum0 : f (a * z + b) = 0 := hcan (f (a * z + b)) 0 (by
        have heq : (a * z + b) + x * z = 0 + x * z := by
          rw [hadd_comm (a * z + b) (x * z), ← hadd_assoc,
            show x * z + a * z = y * z by
              rw [hmul_comm x z, hmul_comm a z, ← hdistrib, hmul_comm z, ha],
            hb, hadd_comm 0 (x * z), hadd_zero]
        rw [← hf_add', heq, hf_add', hf_zero'])
      have haz0 : f a * f z = 0 := by
        rw [← hf_mul']; exact (q_add_eq_zero hQ (by simpa [hf_add', hf_zero'] using hsum0)).1
      have hane : a ≠ 0 :=
        fun h ↦ hyx_nle (by rw [h, hadd_zero] at ha; subst ha; exact hle_refl x)
      have hzne : z ≠ 0 := fun h ↦ hz0 (by rw [h]; exact hle_refl 0)
      rcases hQ.zero_or_succ (f a) with ha0 | ⟨a', ha'⟩
      · exact absurd (hf_inj (ha0.trans hf_zero'.symm)) hane
      · rcases hQ.zero_or_succ (f z) with hz0' | ⟨z', hz'⟩
        · exact absurd (hf_inj (hz0'.trans hf_zero'.symm)) hzne
        · rw [ha', hz', hQ.mul_succ, hQ.add_succ] at haz0
          exact absurd haz0 (hQ.succ_ne_zero _)
  have hdisc : ∀ x y : S, (x ≤ y ∧ ¬ (y ≤ x)) ↔ x + 1 ≤ y := fun x y ↦ by
    refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (hle_iff_add x y).mp hxy
      rcases hQ.zero_or_succ (f a) with ha0 | ⟨a', ha'⟩
      · exact absurd
          ((hf_inj (ha0.trans hf_zero'.symm) ▸ hadd_zero x).symm.trans ha ▸ hle_refl x) hyx
      · have ha'3 : arithC3.Realize Empty.elim ![a'] :=
          (hc3_sum (f a) a' (1 : Q) (hc3 a) ha'.symm).1
        have ha'le : a' ≤ f a := (hQ.le_iff a' (f a)).mpr ⟨f 1, by
          rw [(hc2_comm (f 1) a' (hc2 1) (hc3_c2 _ ha'3)).1, hf_one', ← ha']⟩
        obtain ⟨b, hb⟩ := hf_surj a' (hP.2.2.2.2.1 (f a) a' (hf_mem a) ha'le)
        have hba : b + 1 = a := hf_inj (by rw [hf_add', hb, hf_one', ha'])
        exact (hle_iff_add (x + 1) y).mpr ⟨b, by rw [hadd_assoc, hadd_comm 1 b, hba, ha]⟩
    · obtain ⟨a, ha⟩ := (hle_iff_add (x + 1) y).mp hle
      refine ⟨(hle_iff_add x y).mpr ⟨1 + a, by rw [← hadd_assoc, ha]⟩, fun hyx ↦ ?_⟩
      obtain ⟨b, hb⟩ := (hle_iff_add y x).mp hyx
      have hcan := ((realize_arithC0 _).mp (hc0 x)).2.2.2.1
      have hsum : f ((a + b) + 1) = 0 := hcan (f ((a + b) + 1)) 0 (by
        have heq : ((a + b) + 1) + x = 0 + x := by
          rw [hadd_comm (a + b) 1, ← hadd_assoc 1 a b, hadd_comm ((1 + a) + b) x,
            ← hadd_assoc x (1 + a) b, ← hadd_assoc x 1 a, ha, hb]
          exact ((hadd_comm 0 x).trans (hadd_zero x)).symm
        rw [← hf_add', heq, hf_add', hf_zero'])
      rw [hf_add', hf_one'] at hsum; exact absurd hsum (hQ.succ_ne_zero _)
  let instCS : CommSemiring S :=
    { zero := (0 : S), one := (1 : S), add := (· + ·), mul := (· * ·),
      add_assoc := hadd_assoc, zero_add := fun x ↦ (hadd_comm 0 x).trans (hadd_zero x),
      add_zero := hadd_zero, nsmul := nsmulRec, add_comm := hadd_comm, left_distrib := hdistrib,
      right_distrib := fun x y w ↦ by rw [hmul_comm, hdistrib, hmul_comm x w, hmul_comm y w],
      zero_mul := fun x ↦ (hmul_comm 0 x).trans (hmul_zero x), mul_zero := hmul_zero,
      mul_assoc := hmul_assoc, one_mul := fun x ↦ (hmul_comm 1 x).trans (hmul_one x),
      mul_one := hmul_one, natCast := Nat.unaryCast, natCast_zero := rfl,
      natCast_succ := fun _ ↦ rfl, npow := npowRec, mul_comm := hmul_comm }
  let instLO : LinearOrder S :=
    { le := (· ≤ ·), le_refl := hle_refl, le_trans := hle_trans, le_antisymm := hle_antisymm,
      le_total := hle_total, toDecidableLE := Classical.decRel _ }
  let instCA : CompatibleArithmetic S :=
    { toStructure := instS
      funMap_zero := by simp only [Fin.forall_fin_zero_pi]; rfl
      funMap_one := by simp only [Fin.forall_fin_zero_pi]; rfl
      funMap_add := by
        simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
      funMap_mul := by
        simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
      relMap_le := by
        simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl }
  exact (@models_paMinusTheory_iff S instCS instLO instCA).mpr
    ⟨{ __ := IsOrderedCancelAddMonoid.of_add_lt_add_left fun a b c hbc ↦ by
          simpa only [hadd_comm a] using (lt_iff_le_not_ge.mpr
            (hadd_lt b c a (lt_iff_le_not_ge.mp hbc)))
       zero_le_one := (hle_iff_add 0 1).mpr ⟨1, (hadd_comm 0 1).trans (hadd_zero 1)⟩
       exists_pair_ne := ⟨0, 1, h01⟩
       mul_lt_mul_of_pos_left := fun a ha b c hbc ↦ by
         simpa only [hmul_comm a] using (lt_iff_le_not_ge.mpr
           (hmul_lt b c a (lt_iff_le_not_ge.mp hbc) (lt_iff_le_not_ge.mp ha)))
       mul_lt_mul_of_pos_right := fun a ha b c hbc ↦ lt_iff_le_not_ge.mpr
         (hmul_lt b c a (lt_iff_le_not_ge.mp hbc) (lt_iff_le_not_ge.mp ha)) },
     { exists_add_of_le := fun {a b} hab ↦
         let ⟨c, hc⟩ := (hle_iff_add a b).mp hab; ⟨c, hc.symm⟩
       le_add_self := fun a b ↦ (hle_iff_add a (b + a)).mpr ⟨b, hadd_comm a b⟩
       le_self_add := fun a b ↦ (hle_iff_add a (a + b)).mpr ⟨b, rfl⟩ },
     ⟨{ __ := SuccOrder.ofSuccLeIff (· + 1) fun {a b} ↦
          ((lt_iff_le_not_ge).trans (hdisc a b)).symm
        succ_eq_add_one := fun _ ↦ rfl }⟩⟩

/-- Shortening `T.InterpretsVia robinsonQ I` to `I.restrictCut I.paCutFormula` yields an
interpretation of `paMinusTheory`. -/
theorem Theory.InterpretsVia.restrictCut_paCut {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} (hI : T.InterpretsVia robinsonQ I) :
    T.InterpretsVia paMinusTheory (I.restrictCut I.paCutFormula) := by
  have hJ := I.isDefinableCut_paCut hI
  refine ⟨fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · obtain ⟨instS, πS, hS, _⟩ := restrictCut_interprets hI hJ M
    have _ : Nonempty {q : I.InterpretedQuotient M (hI.validIn_of_models M).equivalence //
        ∃ x : M, I.paCutFormula.Realize Empty.elim ![x] ∧
          (hI.validIn_of_models M).proj x = q} := ⟨πS (Classical.arbitrary M)⟩
    exact ((SyntacticInterpretation.models_validityTheory_iff _ M).mpr hS.validIn).realize_of_mem
      σ hσ
  · let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    let Q := I.InterpretedQuotient M hV.equivalence
    have _ : Q ⊨ robinsonQ := hI.models_quotient M
    obtain ⟨instS, πS, hS, _, h0, h1, hadd, hmul, hle⟩ := restrictCut_interprets hI hJ M
    let S := {q : Q // ∃ x : M, I.paCutFormula.Realize Empty.elim ![x] ∧ hV.proj x = q}
    have hS_pa : @Theory.Model Language.arithmetic S instS paMinusTheory :=
      models_paMinusTheory_of_paCutSub S Subtype.val Subtype.val_injective
        (fun ⟨q, x, hx, hπx⟩ ↦
          hπx ▸ ((realize_paCutFormula_iff hV.interprets_quotient x).mp hx).2)
        (fun q hq ↦ by
          obtain ⟨x, hx, hπx⟩ := hV.interprets_quotient.surjOn_dom q
          exact ⟨⟨q, x,
            (realize_paCutFormula_iff hV.interprets_quotient x).mpr ⟨hx, hπx.symm ▸ hq⟩,
            hπx⟩, rfl⟩)
        h0 h1 hadd hmul hle
    exact ((I.restrictCut I.paCutFormula).realize_translateSentence_iff hS σ).mpr
      (@Theory.realize_sentence_of_mem _ S instS paMinusTheory hS_pa σ hσ)

/-- Shortening `T.IsSequentialVia I β` to `I.restrictCut I.paCutFormula` preserves sequentiality
and upgrades the arithmetic interpretation from `robinsonQ` to `paMinusTheory`. -/
theorem Theory.IsSequentialVia.restrictCut_paCut {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) :
    T.IsSequentialVia (I.restrictCut I.paCutFormula) β := by
  have hJ := I.isDefinableCut_paCut hSeq.interpretsVia_robinsonQ
  have hpa := hSeq.interpretsVia_robinsonQ.restrictCut_paCut
  refine ⟨⟨hpa.1, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩,
    Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · let hVpa := hpa.validIn_of_models M
    let _ := hVpa.quotientStructure
    have _ := hpa.models_quotient M
    exact ((I.restrictCut I.paCutFormula).realize_translateSentence_iff
      hVpa.interprets_quotient σ).mpr
      (@Theory.realize_sentence_of_mem _ _ _ robinsonQ
        (models_robinsonQ_of_models_paMinusTheory _) σ hσ)
  · let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
    let _ := hV.quotientStructure
    let Q := I.InterpretedQuotient M hV.equivalence
    obtain ⟨instS, πS, hS, hπS, _, _, _, _, hle⟩ :=
      restrictCut_interprets hSeq.interpretsVia_robinsonQ hJ M
    have hβ := (realize_pudlakSeqExtensionSentence_iff hV.interprets_quotient).mp
      (hSeq.2.realize_sentence M)
    rw [realize_pudlakSeqExtensionSentence_iff hS]
    intro w x k
    obtain ⟨w', hw'⟩ := hβ w x k
    refine ⟨w', fun i y hk hi hleS ↦ ?_⟩
    have hkI : k ∈ I.domSet M := ((I.mem_domSet_restrictCut_iff I.paCutFormula M k).mp hk).1
    have hiI : i ∈ I.domSet M := ((I.mem_domSet_restrictCut_iff I.paCutFormula M i).mp hi).1
    have hleQ : Structure.RelMap (M := Q) (leSymb : Language.arithmetic.Relations 2)
        ![hV.proj i, hV.proj k] := by
      rw [← hπS i hi, ← hπS k hk]; exact (hle _ _).mp hleS
    have h' := hw' i y hkI hiI hleQ
    rw [hle (πS i) (πS k), hle (πS k) (πS i), hπS i hi, hπS k hk,
      Subtype.ext_iff, hπS i hi, hπS k hk]
    exact h'

/-- Any $T$-provable definable cut `K` of `I.restrictCut J` is also a $T$-provable definable cut
of `I` whenever `J` is already a definable cut of `I`. -/
theorem SyntacticInterpretation.IsDefinableCut.of_restrictCut {L : Language.{u, v}}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {J K : L.BoundedFormula Empty 1} (hI : T.InterpretsVia robinsonQ I)
    (hJ : I.IsDefinableCut T J)
    (hIJ_valid : ∀ σ ∈ (I.restrictCut J).validityTheory, T ⊨ᵇ σ)
    (hK : (I.restrictCut J).IsDefinableCut T K) :
    I.IsDefinableCut T K := by
  refine (SyntacticInterpretation.isDefinableCut_iff_forall_model I hI.1 K).mpr fun M _ _ _ ↦ ?_
  have hK' := (SyntacticInterpretation.isDefinableCut_iff_forall_model
    (I.restrictCut J) hIJ_valid K).mp hK M
  have hJ' := (SyntacticInterpretation.isDefinableCut_iff_forall_model I hI.1 J).mp hJ M
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  let Q := I.InterpretedQuotient M hV.equivalence
  have _ : Q ⊨ robinsonQ := hI.models_quotient M
  obtain ⟨instS, πS, hS, hπS, h0, h1, hadd, hmul, hle⟩ := restrictCut_interprets hI hJ M
  have hIJ_model : (I.restrictCut J).ValidIn M :=
    (SyntacticInterpretation.models_validityTheory_iff _ M).mp <|
      (Theory.model_iff _).mpr fun σ hσ ↦ (hIJ_valid σ hσ).realize_sentence M
  let _ := hIJ_model.quotientStructure
  have heq_proj : ∀ a ∈ (I.restrictCut J).domSet M, ∀ b ∈ (I.restrictCut J).domSet M,
      hIJ_model.proj a = hIJ_model.proj b ↔ hV.proj a = hV.proj b := fun a ha b hb ↦ by
    rw [← hIJ_model.interprets_quotient.eqFormula_iff ha hb,
      ← hV.interprets_quotient.eqFormula_iff
        ((I.mem_domSet_restrictCut_iff J M a).mp ha).1
        ((I.mem_domSet_restrictCut_iff J M b).mp hb).1]
    rfl
  have hsub_K : ∀ x : M,
      K.Realize Empty.elim ![x] → x ∈ I.domSet M ∧ J.Realize Empty.elim ![x] :=
    fun x hx ↦ (I.mem_domSet_restrictCut_iff J M x).mp (hK'.2.1 x hx)
  refine ⟨fun x y hx hy hπ ↦ ?_, fun x hx ↦ (hsub_K x hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro hKx
    · have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, (hsub_K x hKx).2⟩
      have hyJ : J.Realize Empty.elim ![y] := (hJ'.1 x y hx hy hπ).mp (hsub_K x hKx).2
      have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, hyJ⟩
      exact (hK'.1 x y hxS hyS ((heq_proj x hxS y hyS).mpr hπ)).mp hKx
    · have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, (hsub_K y hKx).2⟩
      have hxJ : J.Realize Empty.elim ![x] := (hJ'.1 x y hx hy hπ).mpr (hsub_K y hKx).2
      have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, hxJ⟩
      exact (hK'.1 x y hxS hyS ((heq_proj x hxS y hyS).mpr hπ)).mpr hKx
  · obtain ⟨x0, hx0, hπx0, hKx0⟩ := (I.restrictCut J).realize_atNumeral_iff hS K 0 |>.mp
      (hK.2.2.1.realize_sentence M)
    refine ⟨x0, ((I.mem_domSet_restrictCut_iff J M x0).mp hx0).1, ?_, hKx0⟩
    rw [← hπS x0 hx0, hπx0, evalNumeral_zero, evalNumeral_zero]; exact h0
  · intro x y hx hy hKx hπy
    have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, (hsub_K x hKx).2⟩
    have hyJ := hJ'.2.2.2.1 x y hx hy (hsub_K x hKx).2 hπy
    have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, hyJ⟩
    have hπS' : πS y = @Structure.funMap Language.arithmetic _ instS 2 addFunc
        ![πS x, @Structure.funMap Language.arithmetic _ instS 0 oneFunc ![] ] := Subtype.ext <| by
      rw [hπS y hyS, hadd, hπS x hxS, h1]; exact hπy
    exact ((I.restrictCut J).realize_cutClosedSuccSentence_iff hS K).mp
      (hK.2.2.2.1.realize_sentence M) x y hxS hyS hKx hπS'
  · intro x y z hx hy hz hKx hKy hπz
    have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, (hsub_K x hKx).2⟩
    have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, (hsub_K y hKy).2⟩
    have hzJ := hJ'.2.2.2.2.1 x y z hx hy hz (hsub_K x hKx).2 (hsub_K y hKy).2 hπz
    have hzS := (I.mem_domSet_restrictCut_iff J M z).mpr ⟨hz, hzJ⟩
    have hπS' : πS z = @Structure.funMap Language.arithmetic _ instS 2 addFunc ![πS x, πS y] :=
      Subtype.ext <| by rw [hπS z hzS, hadd, hπS x hxS, hπS y hyS]; exact hπz
    exact ((I.restrictCut J).realize_cutClosedAddSentence_iff hS K).mp
      (hK.2.2.2.2.1.realize_sentence M) x y z hxS hyS hzS hKx hKy hπS'
  · intro x y z hx hy hz hKx hKy hπz
    have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, (hsub_K x hKx).2⟩
    have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, (hsub_K y hKy).2⟩
    have hzJ := hJ'.2.2.2.2.2.1 x y z hx hy hz (hsub_K x hKx).2 (hsub_K y hKy).2 hπz
    have hzS := (I.mem_domSet_restrictCut_iff J M z).mpr ⟨hz, hzJ⟩
    have hπS' : πS z = @Structure.funMap Language.arithmetic _ instS 2 mulFunc ![πS x, πS y] :=
      Subtype.ext <| by rw [hπS z hzS, hmul, hπS x hxS, hπS y hyS]; exact hπz
    exact ((I.restrictCut J).realize_cutClosedMulSentence_iff hS K).mp
      (hK.2.2.2.2.2.1.realize_sentence M) x y z hxS hyS hzS hKx hKy hπS'
  · intro x y hx hy hKx hleQ
    have hxS := (I.mem_domSet_restrictCut_iff J M x).mpr ⟨hx, (hsub_K x hKx).2⟩
    have hyJ := hJ'.2.2.2.2.2.2 x y hx hy (hsub_K x hKx).2 hleQ
    have hyS := (I.mem_domSet_restrictCut_iff J M y).mpr ⟨hy, hyJ⟩
    have hleS : @Structure.RelMap Language.arithmetic _ instS 2 leSymb ![πS y, πS x] :=
      (hle _ _).mpr <| by rw [hπS y hyS, hπS x hxS]; exact hleQ
    exact ((I.restrictCut J).realize_cutDownwardClosedSentence_iff hS K).mp
      (hK.2.2.2.2.2.2.realize_sentence M) x y hxS hyS hKx hleS

end RobinsonQToPaMinusPart2
end FirstOrder.Language

/-! ### 3. Cantor Pairing and Fixed-Length List Coding in `paMinusTheory` -/

namespace FirstOrder.Arithmetic

open FirstOrder Language Structure BoundedFormula

section PairInPaMinus

private lemma realize_pairFormula_iff_pa {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b p : M) :
    pairFormula.Realize Empty.elim ![a, b, p] ↔
      (a < b ∧ p = b * b + a) ∨ (b ≤ a ∧ p = a * a + a + b) :=
  realize_pairFormula_iff_of_models_peanoTheory a b p

/-- In every model of `paMinusTheory`, `pairFormula` defines a total functional pairing. -/
theorem existsUnique_pairFormula_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) :
    ∃! p : M, pairFormula.Realize Empty.elim ![a, b, p] := by
  by_cases h : a < b
  · refine ⟨b * b + a,
      (realize_pairFormula_iff_pa a b _).mpr (Or.inl ⟨h, rfl⟩), fun p hp ↦ ?_⟩
    rcases (realize_pairFormula_iff_pa a b p).mp hp with ⟨_, rfl⟩ | ⟨hle, _⟩
    · rfl
    · exact absurd h (not_lt_of_ge hle)
  · refine ⟨a * a + a + b,
      (realize_pairFormula_iff_pa a b _).mpr (Or.inr ⟨not_lt.mp h, rfl⟩), fun p hp ↦ ?_⟩
    rcases (realize_pairFormula_iff_pa a b p).mp hp with ⟨hlt, _⟩ | ⟨_, rfl⟩
    · exact absurd hlt h
    · rfl

/-- Coordinate and sum bounds for `pairFormula` in any model of `paMinusTheory`. -/
theorem pairFormula_le_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) : a ≤ p ∧ b ≤ p ∧ a + b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_pa a b p).mp h with ⟨hlt, rfl⟩ | ⟨hle, rfl⟩
  · have hb1 : (1 : M) ≤ b := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_lt zero_le hlt)
    have hbb : b ≤ b * b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 zero_le
    have hab : a + b ≤ b * b + a := by rw [add_comm a b]; exact add_le_add_left hbb a
    exact ⟨le_add_self, hbb.trans le_self_add, hab⟩
  · have haa : a ≤ a * a := by
      rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ a) with rfl | ha
      · simp
      · have ha1 : (1 : M) ≤ a := by simpa only [zero_add] using Order.add_one_le_iff.mpr ha
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 zero_le
    have hab : a + b ≤ a * a + a + b :=
      add_le_add (haa.trans le_self_add) le_rfl
    exact ⟨le_add_self.trans le_self_add, le_add_self, hab⟩

/-- Injectivity of `pairFormula` in any model of `paMinusTheory`. -/
theorem pairFormula_inj_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {a₁ b₁ a₂ b₂ p : M}
    (h₁ : pairFormula.Realize Empty.elim ![a₁, b₁, p])
    (h₂ : pairFormula.Realize Empty.elim ![a₂, b₂, p]) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hbounds : ∀ {a b : M}, pairFormula.Realize Empty.elim ![a, b, p] →
      (max a b) * (max a b) ≤ p ∧ p < (max a b + 1) * (max a b + 1) := fun {a b} hp ↦ by
    rcases (realize_pairFormula_iff_pa a b p).mp hp with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [max_eq_right h.le, show (b + 1) * (b + 1) = b * b + (b + (b + 1)) by ring]
      exact ⟨le_self_add, add_lt_add_of_le_of_lt le_rfl
        (h.trans (lt_add_of_pos_right b (add_pos_of_nonneg_of_pos zero_le zero_lt_one)))⟩
    · rw [max_eq_left h, show (a + 1) * (a + 1) = a * a + a + (a + 1) by ring]
      exact ⟨le_self_add.trans le_self_add, add_lt_add_of_le_of_lt le_rfl
        (Order.lt_add_one_iff.mpr h)⟩
  have hm_eq : max a₁ b₁ = max a₂ b₂ := by
    have hlt_abs : ∀ {u v : M},
        u * u ≤ p → p < (u + 1) * (u + 1) → v * v ≤ p → u < v → False :=
      fun _ hu hv huv ↦ lt_irrefl p (hu.trans_le ((mul_le_mul (Order.add_one_le_iff.mpr huv)
        (Order.add_one_le_iff.mpr huv) zero_le zero_le).trans hv))
    exact (lt_trichotomy (max a₁ b₁) (max a₂ b₂)).elim
      (fun h ↦ (hlt_abs (hbounds h₁).1 (hbounds h₁).2 (hbounds h₂).1 h).elim)
      (fun h ↦ h.elim id fun h' ↦
        (hlt_abs (hbounds h₂).1 (hbounds h₂).2 (hbounds h₁).1 h').elim)
  rcases (realize_pairFormula_iff_pa a₁ b₁ p).mp h₁ with ⟨h1, hp1⟩ | ⟨h1, hp1⟩ <;>
    rcases (realize_pairFormula_iff_pa a₂ b₂ p).mp h₂ with ⟨h2, hp2⟩ | ⟨h2, hp2⟩
  · rw [max_eq_right h1.le, max_eq_right h2.le] at hm_eq; subst hm_eq
    exact ⟨add_left_cancel (hp1.symm.trans hp2), rfl⟩
  · rw [max_eq_right h1.le, max_eq_left h2] at hm_eq
    have hle' : a₂ * a₂ + a₂ ≤ b₁ * b₁ + a₁ :=
      le_self_add.trans (hp2.symm.trans hp1).le
    rw [← hm_eq] at hle'; exact absurd (le_of_add_le_add_left hle') (not_le_of_gt h1)
  · rw [max_eq_left h1, max_eq_right h2.le] at hm_eq
    have hle' : a₁ * a₁ + a₁ ≤ b₂ * b₂ + a₂ :=
      le_self_add.trans (hp1.symm.trans hp2).le
    rw [hm_eq] at hle'; exact absurd (le_of_add_le_add_left hle') (not_le_of_gt h2)
  · rw [max_eq_left h1, max_eq_left h2] at hm_eq
    have hp2' : p = a₁ * a₁ + a₁ + b₂ := hm_eq ▸ hp2
    exact ⟨hm_eq, add_left_cancel (hp1.symm.trans hp2')⟩

/-- For `1 ≤ t`, `pair(t, u)` strictly exceeds `u`. -/
theorem lt_pairFormula_of_one_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {t u p : M}
    (ht : 1 ≤ t) (hp : pairFormula.Realize Empty.elim ![t, u, p]) : u < p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_pa t u p).mp hp with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have hu1 : (1 : M) ≤ u := by
      simpa only [zero_add] using
        Order.add_one_le_iff.mpr (lt_of_le_of_lt zero_le (ht.trans_lt hlt))
    have huu : u ≤ u * u := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1 zero_le
    exact Order.add_one_le_iff.mp (add_le_add huu ht)
  · have hpos : 0 < t * t + t := add_pos_of_nonneg_of_pos zero_le (zero_lt_one.trans_le ht)
    exact lt_add_of_pos_left u hpos

/-- For `3 ≤ t`, `u + 2 < pair(t, u)`. -/
theorem add_two_lt_pairFormula_of_three_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {t u p : M}
    (ht : (1 + 1 + 1 : M) ≤ t) (hp : pairFormula.Realize Empty.elim ![t, u, p]) :
    u + (1 + 1) < p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have ht3 : (1 + 1 : M) < t :=
    (Order.lt_add_one_iff.mpr (le_rfl : (1 + 1 : M) ≤ 1 + 1)).trans_le ht
  rcases (realize_pairFormula_iff_pa t u p).mp hp with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have h02 : (0 : M) < 1 + 1 + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg zero_le zero_le) zero_lt_one
    have hu1 : (1 : M) ≤ u := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (h02.trans (ht.trans_lt hlt))
    have huu : u ≤ u * u := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1 zero_le
    exact add_lt_add_of_le_of_lt huu ht3
  · have ht1 : (1 : M) ≤ t :=
      le_trans (le_trans (le_self_add : (1 : M) ≤ 1 + 1) le_self_add) ht
    have htt : t ≤ t * t := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 zero_le
    have hle2 : (1 + 1 : M) < t * t + t := lt_of_lt_of_le ht3 (htt.trans le_self_add)
    rw [add_comm (t * t + t) u]
    exact add_lt_add_of_le_of_lt (le_rfl : u ≤ u) hle2

/-- Fixed-length list Gödel coding formula `listCodeFormula n` (`&0 = code`, `&(i+1) = elem_i`). -/
def listCodeFormula : (n : ℕ) → Language.arithmetic.BoundedFormula Empty (n + 1)
  | 0 => (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' 0
  | n + 1 =>
    ∃' ∃' (((&0 : Language.arithmetic.Term (Empty ⊕ Fin (n + 4))) ='
        ((&(Fin.last (n + 3)) : Language.arithmetic.Term (Empty ⊕ Fin (n + 4))) + 1)) ⊓
      pairFormula.substBound ![&1, &(Fin.castSucc (Fin.last (n + 2))), &(Fin.last (n + 3))] ⊓
      (listCodeFormula n).substBound
        (Fin.cases &(Fin.castSucc (Fin.last (n + 2))) fun i ↦ &(i.succ.succ.castSucc.castSucc)))

private lemma realize_listCodeFormula_zero {M : Type*} [Language.arithmetic.Structure M]
    (code : M) (xs : Fin 0 → M) :
    (listCodeFormula 0).Realize Empty.elim (Fin.cons code xs) ↔
      code = Structure.funMap zeroFunc ![] := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := FirstOrder.Arithmetic.leOfStructure M
  let _ := compatibleArithmeticOfStructure M
  simp only [listCodeFormula, BoundedFormula.realize_bdEqual, realize_zero]
  exact iff_of_eq (congrArg (· = _) rfl)

private lemma realize_listCodeFormula_succ {M : Type*} [Language.arithmetic.Structure M]
    {n : ℕ} (code : M) (xs : Fin (n + 1) → M) :
    (listCodeFormula (n + 1)).Realize Empty.elim (Fin.cons code xs) ↔
      ∃ tl p : M,
        code = Structure.funMap addFunc ![p, Structure.funMap oneFunc ![] ] ∧
        pairFormula.Realize Empty.elim ![xs 0, tl, p] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons tl (fun i ↦ xs i.succ)) := by
  let _ := addOfStructure M; let _ := oneOfStructure M
  let _ := zeroOfStructure M; let _ := mulOfStructure M
  let _ := FirstOrder.Arithmetic.leOfStructure M; let _ := compatibleArithmeticOfStructure M
  simp only [listCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_add, realize_one, realize_substBound, and_assoc]
  refine exists₂_congr fun tl p ↦ and_congr ?_ (and_congr ?_ ?_)
  · simp [Fin.snoc, funMap_add, funMap_one]
  · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
    ext j; fin_cases j
    · dsimp [Fin.snoc]; exact congrArg (Fin.cons code xs) (Fin.ext rfl)
    · simp [Fin.snoc_castSucc, Fin.snoc_last]
    · simp [Fin.snoc_last]
  · refine iff_of_eq (congrArg ((listCodeFormula n).Realize Empty.elim) ?_)
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [Fin.cases_zero, Fin.snoc_castSucc, Fin.snoc_last]
    · rw [Fin.cases_succ]
      simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.cons_succ]

/-- In `paMinusTheory`, `listCodeFormula n` holds on `(code, xs)` only if every element is
strictly less than `code`. -/
theorem listCodeFormula_lt_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] :
    ∀ {n : ℕ} {code : M} {xs : Fin n → M},
      (listCodeFormula n).Realize Empty.elim (Fin.cons code xs) → ∀ i : Fin n, xs i < code := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro n; induction n with
  | zero => intro _ _ _ i; exact i.elim0
  | succ n ih =>
    intro code xs h i
    obtain ⟨tl, p, hc, hp, hrec⟩ := (realize_listCodeFormula_succ code xs).mp h
    have hc' : code = p + 1 := by simpa [funMap_add, funMap_one] using hc
    subst hc'
    have hle := pairFormula_le_of_paMinus hp
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Order.lt_add_one_iff.mpr hle.1
    · exact (ih hrec j).trans_le (hle.2.1.trans le_self_add)

/-- Over `ℕ`, `listCodeFormula n` characterizes `Encodable.encode (List.ofFn xs)`. -/
theorem realize_listCodeFormula_nat :
    ∀ {n : ℕ} (code : ℕ) (xs : Fin n → ℕ),
      (listCodeFormula n).Realize Empty.elim (Fin.cons code xs) ↔
        code = Encodable.encode (List.ofFn xs) := by
  intro n; induction n with
  | zero =>
    intro code xs
    rw [realize_listCodeFormula_zero]
    rfl
  | succ n ih =>
    intro code xs
    rw [realize_listCodeFormula_succ]
    constructor
    · rintro ⟨tl, p, hc, hp, hrec⟩
      rw [realize_pairFormula_iff] at hp
      have htl := (ih tl (fun i ↦ xs i.succ)).mp hrec
      rw [List.ofFn_succ, show Encodable.encode (xs 0 :: List.ofFn fun i ↦ xs i.succ) =
        Nat.pair (xs 0) (Encodable.encode (List.ofFn fun i ↦ xs i.succ)) + 1 from rfl,
        ← htl, hp]
      exact hc
    · intro hcode
      rw [List.ofFn_succ, show Encodable.encode (xs 0 :: List.ofFn fun i ↦ xs i.succ) =
        Nat.pair (xs 0) (Encodable.encode (List.ofFn fun i ↦ xs i.succ)) + 1 from rfl]
        at hcode
      refine ⟨Encodable.encode (List.ofFn fun i : Fin n ↦ xs i.succ),
        Nat.pair (xs 0) (Encodable.encode (List.ofFn fun i : Fin n ↦ xs i.succ)),
        hcode, (realize_pairFormula_iff _ _ _).mpr rfl, (ih _ _).mpr rfl⟩

/-- `listCodeFormula n` is injective in its elements `xs : Fin n → M` over `paMinusTheory`. -/
theorem listCodeFormula_inj_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] :
    ∀ {n : ℕ} {code : M} {xs ys : Fin n → M},
      (listCodeFormula n).Realize Empty.elim (Fin.cons code xs) →
      (listCodeFormula n).Realize Empty.elim (Fin.cons code ys) → xs = ys := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro n; induction n with
  | zero => intro _ xs ys _ _; exact Subsingleton.elim xs ys
  | succ n ih =>
    intro code xs ys hx hy
    obtain ⟨tl₁, p₁, hc₁, hp₁, hrec₁⟩ := (realize_listCodeFormula_succ code xs).mp hx
    obtain ⟨tl₂, p₂, hc₂, hp₂, hrec₂⟩ := (realize_listCodeFormula_succ code ys).mp hy
    have hc₁' : code = p₁ + 1 := by simpa [funMap_add, funMap_one] using hc₁
    have hc₂' : code = p₂ + 1 := by simpa [funMap_add, funMap_one] using hc₂
    have hp_eq : p₁ = p₂ := add_right_cancel (hc₁'.symm.trans hc₂')
    subst hp_eq
    obtain ⟨hx0, htl⟩ := pairFormula_inj_of_paMinus hp₁ hp₂
    subst htl
    have htail := ih hrec₁ hrec₂
    ext i; refine Fin.cases hx0 (fun j ↦ congrFun htail j) i

end PairInPaMinus

end FirstOrder.Arithmetic
