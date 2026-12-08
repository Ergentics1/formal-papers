module

public import PaperLib.Algebra.Group.PseudogroupQuantale
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse

/-!
# Green's Relations, Idempotent Orders, and the Wagner–Preston Representation

Green's quasi-orders and five equivalence relations via `WithOne S`, `[Monoid M]` specializations,
$\mathcal{L} \circ \mathcal{R} = \mathcal{R} \circ \mathcal{L}$, functoriality, `MulEquiv` and
`MulOpposite` invariance, idempotent identity laws, `Semigroup.IdempotentPoset`, structural
predicates, `Semigroup.HasUniqueInverses`, `InverseSemigroup.NaturalLE`, and the faithful
Wagner–Preston representation into `InverseSemigroup.PartialPerm S`.

## Main declarations

- `Semigroup.GreenLLE`, `Semigroup.GreenRLE`, `Semigroup.GreenJLE`, `Semigroup.GreenL`,
  `Semigroup.GreenR`, `Semigroup.GreenJ`, `Semigroup.GreenH`, `Semigroup.GreenD`,
  `Semigroup.IdempotentPoset`, `Semigroup.IsRegular`, `Semigroup.HasUniqueInverses`,
  `Semigroup.hasUniqueInverses_iff_isRegular_and_comm`, `InverseSemigroup.NaturalLE`,
  `InverseSemigroup.naturalLE_tfae`, `InverseSemigroup.wagnerPrestonPEquiv`,
  `InverseSemigroup.wagnerPrestonHom`, `InverseSemigroup.wagnerPrestonHom_injective`.
-/

@[expose] public section
namespace Semigroup
section WithOneHelpers
private def mapWithOne {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) : WithOne S →* WithOne T :=
  ⟨⟨WithOne.recOneCoe 1 fun s ↦ (f s : WithOne T), rfl⟩, fun u v ↦
    WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
      WithOne.cases_on v (by rw [mul_one]; exact (mul_one _).symm) fun y ↦ by
        rw [← WithOne.coe_mul]; exact (congrArg _ (map_mul f x y)).trans (WithOne.coe_mul _ _)⟩

private lemma mapWithOne_coe {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (s : S) :
    mapWithOne f ↑s = ↑(f s) := rfl

private def foldWithOne {M : Type*} [Monoid M] : WithOne M →* M :=
  ⟨⟨WithOne.recOneCoe 1 id, rfl⟩, fun u v ↦
    WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
      WithOne.cases_on v (by rw [mul_one]; exact (mul_one x).symm) fun _ ↦ by
        rw [← WithOne.coe_mul]; rfl⟩

private lemma foldWithOne_coe {M : Type*} [Monoid M] (m : M) : foldWithOne ↑m = m := rfl

private def opWithOne {S : Type*} : WithOne S → WithOne Sᵐᵒᵖ :=
  WithOne.recOneCoe 1 fun s ↦ (MulOpposite.op s : WithOne Sᵐᵒᵖ)

private lemma opWithOne_coe {S : Type*} (s : S) :
    opWithOne (s : WithOne S) = (MulOpposite.op s : WithOne Sᵐᵒᵖ) := rfl

private lemma opWithOne_mul {S : Type*} [Mul S] (u v : WithOne S) :
    opWithOne (u * v) = opWithOne v * opWithOne u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, opWithOne_coe, opWithOne_coe, opWithOne_coe, MulOpposite.op_mul,
        WithOne.coe_mul]

private def unopWithOne {S : Type*} : WithOne Sᵐᵒᵖ → WithOne S :=
  WithOne.recOneCoe 1 fun s ↦ (s.unop : WithOne S)

private lemma unopWithOne_coe {S : Type*} (s : Sᵐᵒᵖ) :
    unopWithOne (s : WithOne Sᵐᵒᵖ) = (s.unop : WithOne S) := rfl

private lemma unopWithOne_mul {S : Type*} [Mul S] (u v : WithOne Sᵐᵒᵖ) :
    unopWithOne (u * v) = unopWithOne v * unopWithOne u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, unopWithOne_coe, unopWithOne_coe, unopWithOne_coe,
        MulOpposite.unop_mul, WithOne.coe_mul]
end WithOneHelpers
section GreenQuasiOrdersAndEquivalences
variable {S : Type*} [Semigroup S]
/-- Green's left quasi-order $a \le_{\mathcal{L}} b$ on $S$: $\exists u \in S^1,\, u b = a$. -/
def GreenLLE (a b : S) : Prop := ∃ u : WithOne S, u * (b : WithOne S) = (a : WithOne S)

/-- Definitional unfolding of `Semigroup.GreenLLE`. -/
lemma greenLLE_def (a b : S) : GreenLLE a b = ∃ u : WithOne S, u * ↑b = ↑a := rfl

/-- Simp characterization of `Semigroup.GreenLLE`. -/
@[simp, grind =] theorem greenLLE_iff {a b : S} : GreenLLE a b ↔ ∃ u : WithOne S, u * ↑b = ↑a :=
  Iff.rfl

/-- Reflexivity of `Semigroup.GreenLLE`. -/
@[refl] theorem GreenLLE.refl (a : S) : GreenLLE a a := ⟨1, one_mul (a : WithOne S)⟩

/-- Transitivity of `Semigroup.GreenLLE`. -/
theorem GreenLLE.trans {a b c : S} (hab : GreenLLE a b) (hbc : GreenLLE b c) : GreenLLE a c :=
  let ⟨u, hu⟩ := hab; let ⟨v, hv⟩ := hbc; ⟨u * v, by rw [mul_assoc, hv, hu]⟩

/-- Left multiplication decreases in `Semigroup.GreenLLE`: $x a \le_{\mathcal{L}} a$. -/
theorem greenLLE_mul_left (x a : S) : GreenLLE (x * a) a := ⟨x, (WithOne.coe_mul x a).symm⟩

/-- Right multiplication preserves `Semigroup.GreenLLE`. -/
theorem GreenLLE.mul_right {a b : S} (h : GreenLLE a b) (c : S) : GreenLLE (a * c) (b * c) :=
  let ⟨u, hu⟩ := h; ⟨u, by rw [WithOne.coe_mul, WithOne.coe_mul, ← mul_assoc, hu]⟩

private lemma greenLLE_iff_eq_or_exists {a b : S} : GreenLLE a b ↔ a = b ∨ ∃ u : S, u * b = a :=
  ⟨fun ⟨u, hu⟩ ↦ WithOne.cases_on u
      (fun h ↦ Or.inl (WithOne.coe_inj.mp ((one_mul _).symm.trans h)).symm)
      (fun x h ↦ Or.inr ⟨x, WithOne.coe_inj.mp ((WithOne.coe_mul x b).trans h)⟩) hu,
    fun h ↦ h.elim (fun hEq ↦ hEq ▸ GreenLLE.refl b) fun ⟨u, hu⟩ ↦ hu ▸ greenLLE_mul_left u b⟩

/-- Green's right quasi-order $a \le_{\mathcal{R}} b$ on $S$: $\exists u \in S^1,\, b u = a$. -/
def GreenRLE (a b : S) : Prop := ∃ u : WithOne S, (b : WithOne S) * u = (a : WithOne S)

/-- Definitional unfolding of `Semigroup.GreenRLE`. -/
lemma greenRLE_def (a b : S) : GreenRLE a b = ∃ u : WithOne S, ↑b * u = ↑a := rfl

/-- Simp characterization of `Semigroup.GreenRLE`. -/
@[simp, grind =] theorem greenRLE_iff {a b : S} :
    GreenRLE a b ↔ ∃ u : WithOne S, ↑b * u = ↑a := Iff.rfl

/-- Reflexivity of `Semigroup.GreenRLE`. -/
@[refl] theorem GreenRLE.refl (a : S) : GreenRLE a a := ⟨1, mul_one (a : WithOne S)⟩

/-- Transitivity of `Semigroup.GreenRLE`. -/
theorem GreenRLE.trans {a b c : S} (hab : GreenRLE a b) (hbc : GreenRLE b c) : GreenRLE a c :=
  let ⟨u, hu⟩ := hab; let ⟨v, hv⟩ := hbc; ⟨v * u, by rw [← mul_assoc, hv, hu]⟩

/-- Right multiplication decreases in `Semigroup.GreenRLE`: $a x \le_{\mathcal{R}} a$. -/
theorem greenRLE_mul_right (a x : S) : GreenRLE (a * x) a := ⟨x, (WithOne.coe_mul a x).symm⟩

/-- Left multiplication preserves `Semigroup.GreenRLE`. -/
theorem GreenRLE.mul_left {a b : S} (h : GreenRLE a b) (c : S) : GreenRLE (c * a) (c * b) :=
  let ⟨u, hu⟩ := h; ⟨u, by rw [WithOne.coe_mul, WithOne.coe_mul, mul_assoc, hu]⟩

private lemma greenRLE_iff_eq_or_exists {a b : S} : GreenRLE a b ↔ a = b ∨ ∃ u : S, b * u = a :=
  ⟨fun ⟨u, hu⟩ ↦ WithOne.cases_on u
      (fun h ↦ Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans h)).symm)
      (fun x h ↦ Or.inr ⟨x, WithOne.coe_inj.mp ((WithOne.coe_mul b x).trans h)⟩) hu,
    fun h ↦ h.elim (fun hEq ↦ hEq ▸ GreenRLE.refl b) fun ⟨u, hu⟩ ↦ hu ▸ greenRLE_mul_right b u⟩

/-- Green's two-sided quasi-order $a \le_{\mathcal{J}} b$: $\exists u, v \in S^1,\, u b v = a$. -/
def GreenJLE (a b : S) : Prop := ∃ u v : WithOne S, u * (b : WithOne S) * v = (a : WithOne S)

/-- Definitional unfolding of `Semigroup.GreenJLE`. -/
lemma greenJLE_def (a b : S) : GreenJLE a b = ∃ u v : WithOne S, u * ↑b * v = ↑a := rfl

/-- Simp characterization of `Semigroup.GreenJLE`. -/
@[simp, grind =] theorem greenJLE_iff {a b : S} :
    GreenJLE a b ↔ ∃ u v : WithOne S, u * ↑b * v = ↑a := Iff.rfl

/-- Reflexivity of `Semigroup.GreenJLE`. -/
@[refl] theorem GreenJLE.refl (a : S) : GreenJLE a a := ⟨1, 1, by rw [one_mul, mul_one]⟩

/-- Transitivity of `Semigroup.GreenJLE`. -/
theorem GreenJLE.trans {a b c : S} (hab : GreenJLE a b) (hbc : GreenJLE b c) : GreenJLE a c :=
  let ⟨u₁, v₁, h₁⟩ := hab; let ⟨u₂, v₂, h₂⟩ := hbc
  ⟨u₁ * u₂, v₂ * v₁, by simpa only [mul_assoc] using
    (by rw [h₂, h₁] : u₁ * (u₂ * (c : WithOne S) * v₂) * v₁ = (a : WithOne S))⟩

/-- `Semigroup.GreenLLE` implies `Semigroup.GreenJLE`. -/
theorem GreenLLE.greenJLE {a b : S} (h : GreenLLE a b) : GreenJLE a b :=
  let ⟨u, hu⟩ := h; ⟨u, 1, by rw [mul_one, hu]⟩

/-- `Semigroup.GreenRLE` implies `Semigroup.GreenJLE`. -/
theorem GreenRLE.greenJLE {a b : S} (h : GreenRLE a b) : GreenJLE a b :=
  let ⟨u, hu⟩ := h; ⟨1, u, by rw [one_mul, hu]⟩

/-- Left multiplication decreases in `Semigroup.GreenJLE`: $x a \le_{\mathcal{J}} a$. -/
theorem greenJLE_mul_left (x a : S) : GreenJLE (x * a) a := (greenLLE_mul_left x a).greenJLE

/-- Right multiplication decreases in `Semigroup.GreenJLE`: $a x \le_{\mathcal{J}} a$. -/
theorem greenJLE_mul_right (a x : S) : GreenJLE (a * x) a := (greenRLE_mul_right a x).greenJLE

/-- Green's $\mathcal{L}$-equivalence relation $a \mathrel{\mathcal{L}} b$ on $S$. -/
def GreenL (a b : S) : Prop := GreenLLE a b ∧ GreenLLE b a

/-- Definitional unfolding of `Semigroup.GreenL`. -/
lemma greenL_def (a b : S) : GreenL a b = (GreenLLE a b ∧ GreenLLE b a) := rfl

/-- Simp characterization of `Semigroup.GreenL`. -/
@[simp, grind =] theorem greenL_iff {a b : S} : GreenL a b ↔ GreenLLE a b ∧ GreenLLE b a := Iff.rfl

/-- Reflexivity of `Semigroup.GreenL`. -/
@[refl] theorem GreenL.refl (a : S) : GreenL a a := ⟨GreenLLE.refl a, GreenLLE.refl a⟩

/-- Symmetry of `Semigroup.GreenL`. -/
@[symm] theorem GreenL.symm {a b : S} (h : GreenL a b) : GreenL b a := ⟨h.2, h.1⟩

/-- Transitivity of `Semigroup.GreenL`. -/
theorem GreenL.trans {a b c : S} (hab : GreenL a b) (hbc : GreenL b c) : GreenL a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- `Semigroup.GreenL` is an equivalence relation on $S$. -/
theorem greenL_equivalence : Equivalence (GreenL (S := S)) := ⟨.refl, .symm, .trans⟩

/-- Right multiplication preserves `Semigroup.GreenL`. -/
theorem GreenL.mul_right {a b : S} (h : GreenL a b) (c : S) : GreenL (a * c) (b * c) :=
  ⟨h.1.mul_right c, h.2.mul_right c⟩

/-- Green's $\mathcal{R}$-equivalence relation $a \mathrel{\mathcal{R}} b$ on $S$. -/
def GreenR (a b : S) : Prop := GreenRLE a b ∧ GreenRLE b a

/-- Definitional unfolding of `Semigroup.GreenR`. -/
lemma greenR_def (a b : S) : GreenR a b = (GreenRLE a b ∧ GreenRLE b a) := rfl

/-- Simp characterization of `Semigroup.GreenR`. -/
@[simp, grind =] theorem greenR_iff {a b : S} : GreenR a b ↔ GreenRLE a b ∧ GreenRLE b a := Iff.rfl

/-- Reflexivity of `Semigroup.GreenR`. -/
@[refl] theorem GreenR.refl (a : S) : GreenR a a := ⟨GreenRLE.refl a, GreenRLE.refl a⟩

/-- Symmetry of `Semigroup.GreenR`. -/
@[symm] theorem GreenR.symm {a b : S} (h : GreenR a b) : GreenR b a := ⟨h.2, h.1⟩

/-- Transitivity of `Semigroup.GreenR`. -/
theorem GreenR.trans {a b c : S} (hab : GreenR a b) (hbc : GreenR b c) : GreenR a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- `Semigroup.GreenR` is an equivalence relation on $S$. -/
theorem greenR_equivalence : Equivalence (GreenR (S := S)) := ⟨.refl, .symm, .trans⟩

/-- Left multiplication preserves `Semigroup.GreenR`. -/
theorem GreenR.mul_left {a b : S} (h : GreenR a b) (c : S) : GreenR (c * a) (c * b) :=
  ⟨h.1.mul_left c, h.2.mul_left c⟩

/-- Green's $\mathcal{J}$-equivalence relation $a \mathrel{\mathcal{J}} b$ on $S$. -/
def GreenJ (a b : S) : Prop := GreenJLE a b ∧ GreenJLE b a

/-- Definitional unfolding of `Semigroup.GreenJ`. -/
lemma greenJ_def (a b : S) : GreenJ a b = (GreenJLE a b ∧ GreenJLE b a) := rfl

/-- Simp characterization of `Semigroup.GreenJ`. -/
@[simp, grind =] theorem greenJ_iff {a b : S} : GreenJ a b ↔ GreenJLE a b ∧ GreenJLE b a := Iff.rfl

/-- Reflexivity of `Semigroup.GreenJ`. -/
@[refl] theorem GreenJ.refl (a : S) : GreenJ a a := ⟨GreenJLE.refl a, GreenJLE.refl a⟩

/-- Symmetry of `Semigroup.GreenJ`. -/
@[symm] theorem GreenJ.symm {a b : S} (h : GreenJ a b) : GreenJ b a := ⟨h.2, h.1⟩

/-- Transitivity of `Semigroup.GreenJ`. -/
theorem GreenJ.trans {a b c : S} (hab : GreenJ a b) (hbc : GreenJ b c) : GreenJ a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- `Semigroup.GreenJ` is an equivalence relation on $S$. -/
theorem greenJ_equivalence : Equivalence (GreenJ (S := S)) := ⟨.refl, .symm, .trans⟩

/-- Green's $\mathcal{H}$-equivalence relation $a \mathrel{\mathcal{H}} b$ on $S$. -/
def GreenH (a b : S) : Prop := GreenL a b ∧ GreenR a b

/-- Definitional unfolding of `Semigroup.GreenH`. -/
lemma greenH_def (a b : S) : GreenH a b = (GreenL a b ∧ GreenR a b) := rfl

/-- Simp characterization of `Semigroup.GreenH`. -/
@[simp, grind =] theorem greenH_iff {a b : S} : GreenH a b ↔ GreenL a b ∧ GreenR a b := Iff.rfl

/-- Reflexivity of `Semigroup.GreenH`. -/
@[refl] theorem GreenH.refl (a : S) : GreenH a a := ⟨GreenL.refl a, GreenR.refl a⟩

/-- Symmetry of `Semigroup.GreenH`. -/
@[symm] theorem GreenH.symm {a b : S} (h : GreenH a b) : GreenH b a := ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `Semigroup.GreenH`. -/
theorem GreenH.trans {a b c : S} (hab : GreenH a b) (hbc : GreenH b c) : GreenH a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- `Semigroup.GreenH` is an equivalence relation on $S$. -/
theorem greenH_equivalence : Equivalence (GreenH (S := S)) := ⟨.refl, .symm, .trans⟩

/-- `Semigroup.GreenH` implies `Semigroup.GreenL`. -/
theorem GreenH.greenL {a b : S} (h : GreenH a b) : GreenL a b := h.1

/-- `Semigroup.GreenH` implies `Semigroup.GreenR`. -/
theorem GreenH.greenR {a b : S} (h : GreenH a b) : GreenR a b := h.2

/-- Green's $\mathcal{D}$-relation $a \mathrel{\mathcal{D}} b$ on $S$. -/
def GreenD (a b : S) : Prop := ∃ c : S, GreenL a c ∧ GreenR c b

/-- Definitional unfolding of `Semigroup.GreenD`. -/
lemma greenD_def (a b : S) : GreenD a b = ∃ c : S, GreenL a c ∧ GreenR c b := rfl

/-- Simp characterization of `Semigroup.GreenD`. -/
@[simp, grind =] theorem greenD_iff {a b : S} : GreenD a b ↔ ∃ c, GreenL a c ∧ GreenR c b := Iff.rfl

private lemma mul_coe_mem_range_coe (u : WithOne S) (b : S) :
    ∃ d : S, u * (b : WithOne S) = (d : WithOne S) :=
  WithOne.cases_on u ⟨b, one_mul (b : WithOne S)⟩ fun x ↦ ⟨x * b, (WithOne.coe_mul x b).symm⟩

private lemma coe_mul_mem_range_coe (b : S) (u : WithOne S) :
    ∃ d : S, (b : WithOne S) * u = (d : WithOne S) :=
  WithOne.cases_on u ⟨b, mul_one (b : WithOne S)⟩ fun x ↦ ⟨b * x, (WithOne.coe_mul b x).symm⟩

/-- Green's $\mathcal{L}$ and $\mathcal{R}$ relations commute on any semigroup $S$. -/
theorem exists_greenL_and_greenR_iff {a b : S} :
    (∃ c : S, GreenL a c ∧ GreenR c b) ↔ ∃ d : S, GreenR a d ∧ GreenL d b :=
  ⟨fun ⟨c, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ↦
      let ⟨d, hd⟩ := mul_coe_mem_range_coe u b
      ⟨d, ⟨⟨x, by rw [← hd, mul_assoc, hx, hu]⟩, ⟨y, by rw [← hd, ← hu, mul_assoc, hy]⟩⟩,
        ⟨⟨u, hd⟩, ⟨v, by rw [← hd, ← hy, ← mul_assoc u, hu, ← mul_assoc, hv]⟩⟩⟩,
    fun ⟨d, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩ ↦
      let ⟨c, hc⟩ := coe_mul_mem_range_coe b x
      ⟨c, ⟨⟨u, by rw [← hc, ← mul_assoc, hu, hx]⟩, ⟨v, by rw [← hc, ← hx, ← mul_assoc, hv]⟩⟩,
        ⟨⟨x, hc⟩, ⟨y, by
          calc (c : WithOne S) * y = v * ((d : WithOne S) * x * y) := by
                rw [← hc, ← hv]; simp only [mul_assoc]
            _ = (b : WithOne S) := by rw [hx, hy, hv]⟩⟩⟩⟩

/-- Reflexivity of `Semigroup.GreenD`. -/
@[refl] theorem GreenD.refl (a : S) : GreenD a a := ⟨a, GreenL.refl a, GreenR.refl a⟩

/-- Symmetry of `Semigroup.GreenD`. -/
@[symm] theorem GreenD.symm {a b : S} (h : GreenD a b) : GreenD b a :=
  let ⟨c, hac, hcb⟩ := h; exists_greenL_and_greenR_iff.mpr ⟨c, hcb.symm, hac.symm⟩

/-- Transitivity of `Semigroup.GreenD`. -/
theorem GreenD.trans {a b c : S} (hab : GreenD a b) (hbc : GreenD b c) : GreenD a c :=
  let ⟨_, hax, hxb⟩ := hab; let ⟨_, hby, hyc⟩ := hbc
  let ⟨z, hxz, hzy⟩ := exists_greenL_and_greenR_iff.mpr ⟨b, hxb, hby⟩
  ⟨z, hax.trans hxz, hzy.trans hyc⟩

/-- `Semigroup.GreenD` is an equivalence relation on $S$. -/
theorem greenD_equivalence : Equivalence (GreenD (S := S)) := ⟨.refl, .symm, .trans⟩

/-- `Semigroup.GreenL` implies `Semigroup.GreenD`. -/
theorem GreenL.greenD {a b : S} (h : GreenL a b) : GreenD a b := ⟨b, h, GreenR.refl b⟩

/-- `Semigroup.GreenR` implies `Semigroup.GreenD`. -/
theorem GreenR.greenD {a b : S} (h : GreenR a b) : GreenD a b := ⟨a, GreenL.refl a, h⟩

/-- `Semigroup.GreenH` implies `Semigroup.GreenD`. -/
theorem GreenH.greenD {a b : S} (h : GreenH a b) : GreenD a b := h.greenL.greenD

/-- `Semigroup.GreenD` implies `Semigroup.GreenJ`. -/
theorem GreenD.greenJ {a b : S} (h : GreenD a b) : GreenJ a b :=
  let ⟨_, hac, hcb⟩ := h; ⟨hac.1.greenJLE.trans hcb.1.greenJLE, hcb.2.greenJLE.trans hac.2.greenJLE⟩
end GreenQuasiOrdersAndEquivalences
end Semigroup
namespace IsIdempotentElem
section GreenAbsorption
open Semigroup
variable {S : Type*} [Semigroup S]
/-- Right-identity property of an idempotent $e \in S$ on elements $a \le_{\mathcal{L}} e$. -/
theorem mul_eq_left_of_greenLLE {a e : S} (he : IsIdempotentElem e) (h : GreenLLE a e) :
    a * e = a := by
  rcases greenLLE_iff_eq_or_exists.mp h with rfl | ⟨u, rfl⟩
  exacts [he.eq, by rw [mul_assoc, he.eq]]

/-- Left-identity property of an idempotent $e \in S$ on elements $a \le_{\mathcal{R}} e$. -/
theorem mul_eq_right_of_greenRLE {a e : S} (he : IsIdempotentElem e) (h : GreenRLE a e) :
    e * a = a := by
  rcases greenRLE_iff_eq_or_exists.mp h with rfl | ⟨u, rfl⟩
  exacts [he.eq, by rw [← mul_assoc, he.eq]]
end GreenAbsorption
end IsIdempotentElem
namespace Semigroup
section GreenSetoids
/-- Setoid on $S$ induced by Green's $\mathcal{L}$-relation. -/
def greenLSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenL, greenL_equivalence⟩

/-- Setoid on $S$ induced by Green's $\mathcal{R}$-relation. -/
def greenRSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenR, greenR_equivalence⟩

/-- Setoid on $S$ induced by Green's $\mathcal{J}$-relation. -/
def greenJSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenJ, greenJ_equivalence⟩

/-- Setoid on $S$ induced by Green's $\mathcal{H}$-relation. -/
def greenHSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenH, greenH_equivalence⟩

/-- Setoid on $S$ induced by Green's $\mathcal{D}$-relation. -/
def greenDSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenD, greenD_equivalence⟩
end GreenSetoids
section MonoidGroupZeroSpecializations
section MonoidSpecializations
variable {M : Type*} [Monoid M] {a b : M}
/-- On a monoid $M$, `Semigroup.GreenLLE` coincides with $\exists u \in M,\, u b = a$. -/
theorem greenLLE_monoid_iff : GreenLLE a b ↔ ∃ u : M, u * b = a :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨foldWithOne u, by
      simpa only [map_mul, foldWithOne_coe] using congrArg foldWithOne hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [← WithOne.coe_mul, hu]⟩⟩

/-- On a monoid $M$, `Semigroup.GreenRLE` coincides with $\exists u \in M,\, b u = a$. -/
theorem greenRLE_monoid_iff : GreenRLE a b ↔ ∃ u : M, b * u = a :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨foldWithOne u, by
      simpa only [map_mul, foldWithOne_coe] using congrArg foldWithOne hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [← WithOne.coe_mul, hu]⟩⟩

/-- On a monoid $M$, `Semigroup.GreenJLE` coincides with $\exists u, v \in M,\, u b v = a$. -/
theorem greenJLE_monoid_iff : GreenJLE a b ↔ ∃ u v : M, u * b * v = a :=
  ⟨fun ⟨u, v, huv⟩ ↦ ⟨foldWithOne u, foldWithOne v, by
      simpa only [map_mul, foldWithOne_coe] using congrArg foldWithOne huv⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨u, v, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, huv]⟩⟩

/-- On a monoid $M$, `Semigroup.GreenL` is mutual left divisibility in $M$. -/
theorem greenL_monoid_iff : GreenL a b ↔ (∃ u : M, u * b = a) ∧ ∃ v : M, v * a = b :=
  and_congr greenLLE_monoid_iff greenLLE_monoid_iff

/-- On a monoid $M$, `Semigroup.GreenR` is mutual right divisibility in $M$. -/
theorem greenR_monoid_iff : GreenR a b ↔ (∃ u : M, b * u = a) ∧ ∃ v : M, a * v = b :=
  and_congr greenRLE_monoid_iff greenRLE_monoid_iff

/-- On a monoid $M$, `Semigroup.GreenJ` is mutual two-sided divisibility in $M$. -/
theorem greenJ_monoid_iff : GreenJ a b ↔ (∃ u v : M, u * b * v = a) ∧ ∃ x y : M, x * a * y = b :=
  and_congr greenJLE_monoid_iff greenJLE_monoid_iff
end MonoidSpecializations
/-- In any group $G$, all pairs of elements satisfy `Semigroup.GreenH`. -/
theorem Group.greenH {G : Type*} [Group G] (a b : G) : GreenH a b :=
  ⟨greenL_monoid_iff.mpr ⟨⟨a * b⁻¹, inv_mul_cancel_right a b⟩, ⟨b * a⁻¹, inv_mul_cancel_right b a⟩⟩,
    greenR_monoid_iff.mpr ⟨⟨b⁻¹ * a, mul_inv_cancel_left b a⟩, ⟨a⁻¹ * b, mul_inv_cancel_left a b⟩⟩⟩

/-- In any nontrivial monoid with zero $M_0$, $0$ and $1$ are not $\mathcal{J}$-related. -/
theorem not_greenJ_zero_one {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀] :
    ¬ GreenJ (0 : M₀) 1 := fun h ↦ by
  obtain ⟨u, v, huv⟩ := (greenJ_monoid_iff.mp h).2
  rw [mul_zero, zero_mul] at huv; exact zero_ne_one huv
end MonoidGroupZeroSpecializations
section FunctorialityAndOpposition
section HomMap
variable {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) {a b : S}
/-- Multiplicative homomorphisms preserve `Semigroup.GreenLLE`. -/
theorem GreenLLE.map (h : GreenLLE a b) : GreenLLE (f a) (f b) := let ⟨u, hu⟩ := h
  ⟨mapWithOne f u, by simpa only [map_mul, mapWithOne_coe] using congrArg (mapWithOne f) hu⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenRLE`. -/
theorem GreenRLE.map (h : GreenRLE a b) : GreenRLE (f a) (f b) := let ⟨u, hu⟩ := h
  ⟨mapWithOne f u, by simpa only [map_mul, mapWithOne_coe] using congrArg (mapWithOne f) hu⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenJLE`. -/
theorem GreenJLE.map (h : GreenJLE a b) : GreenJLE (f a) (f b) := let ⟨u, v, huv⟩ := h
  ⟨mapWithOne f u, mapWithOne f v,
    by simpa only [map_mul, mapWithOne_coe] using congrArg (mapWithOne f) huv⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenL`. -/
theorem GreenL.map (h : GreenL a b) : GreenL (f a) (f b) := ⟨h.1.map f, h.2.map f⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenR`. -/
theorem GreenR.map (h : GreenR a b) : GreenR (f a) (f b) := ⟨h.1.map f, h.2.map f⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenH`. -/
theorem GreenH.map (h : GreenH a b) : GreenH (f a) (f b) := ⟨h.1.map f, h.2.map f⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenD`. -/
theorem GreenD.map (h : GreenD a b) : GreenD (f a) (f b) :=
  let ⟨c, hac, hcb⟩ := h; ⟨f c, hac.map f, hcb.map f⟩

/-- Multiplicative homomorphisms preserve `Semigroup.GreenJ`. -/
theorem GreenJ.map (h : GreenJ a b) : GreenJ (f a) (f b) := ⟨h.1.map f, h.2.map f⟩
end HomMap
end FunctorialityAndOpposition
end Semigroup
namespace MulEquiv
section MulEquivInvariance
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) {a b : S}
/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenLLE`. -/
@[grind =] theorem greenLLE_iff : GreenLLE (e a) (e b) ↔ GreenLLE a b :=
  ⟨fun h ↦ by simpa only [MulEquiv.coe_toMulHom, MulEquiv.symm_apply_apply] using
    GreenLLE.map e.symm.toMulHom h, GreenLLE.map e.toMulHom⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenRLE`. -/
@[grind =] theorem greenRLE_iff : GreenRLE (e a) (e b) ↔ GreenRLE a b :=
  ⟨fun h ↦ by simpa only [MulEquiv.coe_toMulHom, MulEquiv.symm_apply_apply] using
    GreenRLE.map e.symm.toMulHom h, GreenRLE.map e.toMulHom⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenJLE`. -/
@[grind =] theorem greenJLE_iff : GreenJLE (e a) (e b) ↔ GreenJLE a b :=
  ⟨fun h ↦ by simpa only [MulEquiv.coe_toMulHom, MulEquiv.symm_apply_apply] using
    GreenJLE.map e.symm.toMulHom h, GreenJLE.map e.toMulHom⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenL`. -/
@[grind =] theorem greenL_iff : GreenL (e a) (e b) ↔ GreenL a b :=
  and_congr e.greenLLE_iff e.greenLLE_iff

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenR`. -/
@[grind =] theorem greenR_iff : GreenR (e a) (e b) ↔ GreenR a b :=
  and_congr e.greenRLE_iff e.greenRLE_iff

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenH`. -/
@[grind =] theorem greenH_iff : GreenH (e a) (e b) ↔ GreenH a b :=
  and_congr e.greenL_iff e.greenR_iff

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenD`. -/
@[grind =] theorem greenD_iff : GreenD (e a) (e b) ↔ GreenD a b :=
  ⟨fun h ↦ by simpa only [MulEquiv.coe_toMulHom, MulEquiv.symm_apply_apply] using
    GreenD.map e.symm.toMulHom h, GreenD.map e.toMulHom⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.GreenJ`. -/
@[grind =] theorem greenJ_iff : GreenJ (e a) (e b) ↔ GreenJ a b :=
  and_congr e.greenJLE_iff e.greenJLE_iff
end MulEquivInvariance
end MulEquiv
namespace Semigroup
section FunctorialityAndOpposition
section Opposition
variable {S : Type*} [Semigroup S]
/-- Passing to `MulOpposite` swaps `GreenLLE` and `GreenRLE`. -/
@[grind =] theorem greenLLE_op_iff_greenRLE {a b : S} :
    GreenLLE (MulOpposite.op a) (MulOpposite.op b) ↔ GreenRLE a b :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨unopWithOne u, by
      simpa only [unopWithOne_mul, unopWithOne_coe, MulOpposite.unop_op] using
        congrArg unopWithOne hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨opWithOne u,
      by simpa only [opWithOne_mul, opWithOne_coe] using congrArg opWithOne hu⟩⟩

/-- Passing to `MulOpposite` swaps `GreenRLE` and `GreenLLE`. -/
@[grind =] theorem greenRLE_op_iff_greenLLE {a b : S} :
    GreenRLE (MulOpposite.op a) (MulOpposite.op b) ↔ GreenLLE a b :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨unopWithOne u, by
      simpa only [unopWithOne_mul, unopWithOne_coe, MulOpposite.unop_op] using
        congrArg unopWithOne hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨opWithOne u,
      by simpa only [opWithOne_mul, opWithOne_coe] using congrArg opWithOne hu⟩⟩

/-- Passing to `MulOpposite` preserves `GreenJLE`. -/
@[grind =] theorem greenJLE_op_iff {a b : S} :
    GreenJLE (MulOpposite.op a) (MulOpposite.op b) ↔ GreenJLE a b :=
  ⟨fun ⟨u, v, huv⟩ ↦ ⟨unopWithOne v, unopWithOne u, by
      simpa only [unopWithOne_mul, unopWithOne_coe, MulOpposite.unop_op, mul_assoc] using
        congrArg unopWithOne huv⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨opWithOne v, opWithOne u,
      by simpa only [opWithOne_mul, opWithOne_coe, mul_assoc] using congrArg opWithOne huv⟩⟩

/-- Passing to `MulOpposite` swaps `GreenL` and `GreenR`. -/
@[grind =] theorem greenL_op_iff_greenR {a b : S} :
    GreenL (MulOpposite.op a) (MulOpposite.op b) ↔ GreenR a b :=
  and_congr greenLLE_op_iff_greenRLE greenLLE_op_iff_greenRLE

/-- Passing to `MulOpposite` swaps `GreenR` and `GreenL`. -/
@[grind =] theorem greenR_op_iff_greenL {a b : S} :
    GreenR (MulOpposite.op a) (MulOpposite.op b) ↔ GreenL a b :=
  and_congr greenRLE_op_iff_greenLLE greenRLE_op_iff_greenLLE

/-- Passing to `MulOpposite` preserves `GreenH`. -/
@[grind =] theorem greenH_op_iff {a b : S} :
    GreenH (MulOpposite.op a) (MulOpposite.op b) ↔ GreenH a b :=
  (and_congr greenL_op_iff_greenR greenR_op_iff_greenL).trans and_comm

/-- Passing to `MulOpposite` preserves `GreenD`. -/
@[grind =] theorem greenD_op_iff {a b : S} :
    GreenD (MulOpposite.op a) (MulOpposite.op b) ↔ GreenD a b :=
  ⟨fun ⟨c, hac, hcb⟩ ↦ exists_greenL_and_greenR_iff.mpr ⟨c.unop,
      greenL_op_iff_greenR.mp (by simpa only [MulOpposite.op_unop] using hac),
      greenR_op_iff_greenL.mp (by simpa only [MulOpposite.op_unop] using hcb)⟩,
    fun ⟨c, hac, hcb⟩ ↦ let ⟨d, had, hdb⟩ := exists_greenL_and_greenR_iff.mp ⟨c, hac, hcb⟩
      ⟨MulOpposite.op d, greenL_op_iff_greenR.mpr had, greenR_op_iff_greenL.mpr hdb⟩⟩

/-- Passing to `MulOpposite` preserves `GreenJ`. -/
@[grind =] theorem greenJ_op_iff {a b : S} :
    GreenJ (MulOpposite.op a) (MulOpposite.op b) ↔ GreenJ a b :=
  and_congr greenJLE_op_iff greenJLE_op_iff
end Opposition
end FunctorialityAndOpposition
section IdempotentPoset
/-- The Rees poset $(E(S), \le_{\mathcal{E}})$ of idempotent elements of a semigroup $S$. -/
@[ext] structure IdempotentPoset (S : Type*) [Semigroup S] where
  /-- The underlying element of $S$. -/
  val : S
  /-- Idempotency witness $e^2 = e$. -/
  isIdempotent : IsIdempotentElem val
namespace IdempotentPoset
section SemigroupPoset
variable {S : Type*} [Semigroup S]
/-- Rees partial order $e \le_{\mathcal{E}} f \iff e f = e \land f e = e$ on `IdempotentPoset S`. -/
instance instPartialOrder : PartialOrder (IdempotentPoset S) where
  le e f := e.val * f.val = e.val ∧ f.val * e.val = e.val
  le_refl e := ⟨e.isIdempotent.eq, e.isIdempotent.eq⟩
  le_trans _ _ _ hef hfg :=
    ⟨by rw [← hef.1, mul_assoc, hfg.1], by rw [← hef.2, ← mul_assoc, hfg.2]⟩
  le_antisymm _ _ hef hfe := IdempotentPoset.ext (hef.1.symm.trans hfe.2)

/-- Simp characterization of the Rees order on `IdempotentPoset S`. -/
@[simp, grind =] theorem le_iff {e f : IdempotentPoset S} :
    e ≤ f ↔ e.val * f.val = e.val ∧ f.val * e.val = e.val := Iff.rfl
end SemigroupPoset
section InverseSemigroupSemilattice
variable {S : Type*} [InverseSemigroup S]
/-- On an inverse semigroup $S$, the Rees order on `IdempotentPoset S` is $e \le f \iff e f = e$. -/
theorem le_iff_mul_eq_left {e f : IdempotentPoset S} : e ≤ f ↔ e.val * f.val = e.val :=
  le_iff.trans ⟨And.left, fun h ↦
    ⟨h, (InverseSemigroup.comm_of_idempotent f.isIdempotent e.isIdempotent).trans h⟩⟩

/-- Meet-semilattice structure on `IdempotentPoset S` for an inverse semigroup $S$. -/
instance instSemilatticeInf : SemilatticeInf (IdempotentPoset S) where
  inf e f := ⟨e.val * f.val, InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent⟩
  inf_le_left e f := le_iff_mul_eq_left.mpr <| by
    rw [mul_assoc, InverseSemigroup.comm_of_idempotent f.isIdempotent e.isIdempotent, ← mul_assoc,
      e.isIdempotent.eq]
  inf_le_right e f := le_iff_mul_eq_left.mpr (by rw [mul_assoc, f.isIdempotent.eq])
  le_inf _ _ _ hef heg := le_iff_mul_eq_left.mpr <| by
    rw [← mul_assoc, le_iff_mul_eq_left.mp hef, le_iff_mul_eq_left.mp heg]

/-- Underlying element of a binary meet in `IdempotentPoset S`. -/
@[simp, grind =] theorem val_inf (e f : IdempotentPoset S) : (e ⊓ f).val = e.val * f.val := rfl
end InverseSemigroupSemilattice
end IdempotentPoset
end IdempotentPoset
section RegularityUniqueInversesAndStructure
/-- A semigroup $S$ is *regular* if every element of $S$ is von Neumann regular. -/
def IsRegular (S : Type*) [Semigroup S] : Prop := ∀ a : S, IsVonNeumannRegularElem a

/-- Definitional unfolding of `Semigroup.IsRegular`. -/
lemma isRegular_def (S : Type*) [Semigroup S] :
    IsRegular S = ∀ a : S, IsVonNeumannRegularElem a := rfl

/-- Simp characterization of `Semigroup.IsRegular`. -/
@[simp, grind =] theorem isRegular_iff {S : Type*} [Semigroup S] :
    IsRegular S ↔ ∀ a : S, IsVonNeumannRegularElem a := Iff.rfl

/-- A semigroup $S$ *has unique inverses* if every element admits a unique semigroup inverse. -/
def HasUniqueInverses (S : Type*) [Semigroup S] : Prop := ∀ a : S, ∃! b : S, IsSemigroupInverse a b

/-- Definitional unfolding of `Semigroup.HasUniqueInverses`. -/
lemma hasUniqueInverses_def (S : Type*) [Semigroup S] :
    HasUniqueInverses S = ∀ a : S, ∃! b : S, IsSemigroupInverse a b := rfl

/-- Simp characterization of `Semigroup.HasUniqueInverses`. -/
@[simp, grind =] theorem hasUniqueInverses_iff {S : Type*} [Semigroup S] :
    HasUniqueInverses S ↔ ∀ a : S, ∃! b : S, IsSemigroupInverse a b := Iff.rfl

private lemma isSemigroupInverse_mul_left_of_idempotent {S : Type*} [Semigroup S] {e f x : S}
    (he : IsIdempotentElem e) (hx : IsSemigroupInverse (e * f) x) :
    IsSemigroupInverse (e * f) (x * e) :=
  let ⟨hx1, hx2⟩ := isSemigroupInverse_iff.mp hx; isSemigroupInverse_iff.mpr
    ⟨by calc (e * f) * (x * e) * (e * f) = (e * f) * x * ((e * e) * f) := by simp only [mul_assoc]
        _ = e * f := by rw [he.eq, hx1],
      by calc (x * e) * (e * f) * (x * e) = x * ((e * e) * f) * x * e := by simp only [mul_assoc]
        _ = x * e := by rw [he.eq, hx2]⟩

private lemma isSemigroupInverse_mul_right_of_idempotent {S : Type*} [Semigroup S] {e f x : S}
    (hf : IsIdempotentElem f) (hx : IsSemigroupInverse (e * f) x) :
    IsSemigroupInverse (e * f) (f * x) :=
  let ⟨hx1, hx2⟩ := isSemigroupInverse_iff.mp hx; isSemigroupInverse_iff.mpr
    ⟨by calc (e * f) * (f * x) * (e * f) = (e * (f * f)) * x * (e * f) := by simp only [mul_assoc]
        _ = e * f := by rw [hf.eq, hx1],
      by calc (f * x) * (e * f) * (f * x) = f * (x * (e * (f * f)) * x) := by simp only [mul_assoc]
        _ = f * x := by rw [hf.eq, hx2]⟩

/-- **Wagner–Preston characterization**: unique inverses iff regular with commuting $E(S)$. -/
theorem hasUniqueInverses_iff_isRegular_and_comm {S : Type*} [Semigroup S] :
    HasUniqueInverses S ↔
      IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := by
  refine ⟨fun hU ↦ ⟨fun a ↦ let ⟨b, hb, _⟩ := hU a
      isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr ⟨b, hb⟩, fun e f he hf ↦ ?_⟩,
    fun ⟨hReg, hComm⟩ a ↦ ?_⟩
  · have hm : ∀ {u v : S}, IsIdempotentElem u → IsIdempotentElem v → IsIdempotentElem (u * v) :=
      fun {u v} hu hv ↦ by
        obtain ⟨x, hx, huniq⟩ := hU (u * v)
        have hxu : x * u = x := huniq (x * u) (isSemigroupInverse_mul_left_of_idempotent hu hx)
        have hvx : v * x = x := huniq (v * x) (isSemigroupInverse_mul_right_of_idempotent hv hx)
        have hx_idem : IsIdempotentElem x := by
          calc x * x = (x * u) * (v * x) := by rw [hxu, hvx]
            _ = x * (u * v) * x := by simp only [mul_assoc]
            _ = x := (isSemigroupInverse_iff.mp hx).2
        obtain ⟨_, -, hz_uniq⟩ := hU x
        exact ((hz_uniq (u * v) hx.symm).trans (hz_uniq x hx_idem.isSemigroupInverse_self).symm) ▸
          hx_idem
    have hmul : ∀ {u v : S}, IsIdempotentElem u → IsIdempotentElem v →
        (u * v) * (v * u) * (u * v) = u * v := fun {u v} hu hv ↦ by
      calc (u * v) * (v * u) * (u * v) = u * (v * v) * (u * u) * v := by simp only [mul_assoc]
        _ = (u * v) * (u * v) := by rw [hv.eq, hu.eq]; simp only [mul_assoc]
        _ = u * v := (hm hu hv).eq
    obtain ⟨_, -, hz_uniq⟩ := hU (e * f)
    exact (hz_uniq (e * f) (hm he hf).isSemigroupInverse_self).trans
      (hz_uniq (f * e) (isSemigroupInverse_iff.mpr ⟨hmul he hf, hmul hf he⟩)).symm
  · obtain ⟨b, hb⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hReg a)
    refine ⟨b, hb, fun y hy ↦ ?_⟩
    rcases isSemigroupInverse_iff.mp hb with ⟨hb1, hb2⟩
    rcases isSemigroupInverse_iff.mp hy with ⟨hy1, hy2⟩
    have h_right : a * y = a * b := by
      calc a * y = (a * y) * (a * b) := by
            rw [← hComm hb.mul_right_idempotent hy.mul_right_idempotent, ← mul_assoc, hb1]
        _ = a * (y * a) * (b * a * b) := by rw [hb2]; simp only [mul_assoc]
        _ = a * ((y * a) * (b * a)) * b := by simp only [mul_assoc]
        _ = (a * b * a) * (y * a) * b := by
          rw [hComm hy.mul_left_idempotent hb.mul_left_idempotent]; simp only [mul_assoc]
        _ = a * b := by rw [hb1, ← mul_assoc, hy1]
    have h_left : y * a = b * a := by
      calc y * a = (y * a) * (b * a) := by rw [mul_assoc y a (b * a), ← mul_assoc a b a, hb1]
        _ = (b * a) * (y * a) := hComm hy.mul_left_idempotent hb.mul_left_idempotent
        _ = (b * a * b) * (a * y) * a := by rw [hb2]; simp only [mul_assoc]
        _ = b * ((a * b) * (a * y)) * a := by simp only [mul_assoc]
        _ = b * (a * y * a) * (b * a) := by
          rw [hComm hb.mul_right_idempotent hy.mul_right_idempotent]; simp only [mul_assoc]
        _ = b * a := by rw [hy1, mul_assoc b a (b * a), ← mul_assoc a b a, hb1]
    rw [← hy2, h_left, mul_assoc, h_right, ← mul_assoc, hb2]

/-- Constructs an `InverseSemigroup S` structure from `Semigroup.HasUniqueInverses S`. -/
@[instance_reducible]
noncomputable def HasUniqueInverses.toInverseSemigroup {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) : InverseSemigroup S :=
  let invFun : S → S := fun s ↦ Classical.choose (h s).exists
  have inv_spec : ∀ s : S, IsSemigroupInverse s (invFun s) :=
    fun s ↦ Classical.choose_spec (h s).exists
  have inv_eq : ∀ {s t : S}, IsSemigroupInverse s t → t = invFun s :=
    fun {s t} hst ↦ (h s).unique hst (inv_spec s)
  have hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e :=
    (hasUniqueInverses_iff_isRegular_and_comm.mp h).2
  { star := invFun
    star_involutive := fun s ↦ (inv_eq (inv_spec s).symm).symm
    star_mul := fun a b ↦ (inv_eq (isSemigroupInverse_iff.mpr
      ⟨calc (a * b) * (invFun b * invFun a) * (a * b) =
            a * ((b * invFun b) * (invFun a * a)) * b := by simp only [mul_assoc]
          _ = (a * invFun a * a) * (b * invFun b * b) := by
            rw [hComm (inv_spec b).mul_right_idempotent (inv_spec a).mul_left_idempotent]
            simp only [mul_assoc]
          _ = a * b := by rw [(isSemigroupInverse_iff.mp (inv_spec a)).1,
              (isSemigroupInverse_iff.mp (inv_spec b)).1],
        calc (invFun b * invFun a) * (a * b) * (invFun b * invFun a) =
            invFun b * ((invFun a * a) * (b * invFun b)) * invFun a := by simp only [mul_assoc]
          _ = (invFun b * b * invFun b) * (invFun a * a * invFun a) := by
            rw [hComm (inv_spec a).mul_left_idempotent (inv_spec b).mul_right_idempotent]
            simp only [mul_assoc]
          _ = invFun b * invFun a := by rw [(isSemigroupInverse_iff.mp (inv_spec b)).2,
              (isSemigroupInverse_iff.mp (inv_spec a)).2]⟩)).symm
    mul_star_mul_self := fun s ↦ (isSemigroupInverse_iff.mp (inv_spec s)).1
    comm_of_idempotent := fun {e f} he hf ↦ hComm he hf }

/-- A semigroup $S$ is *simple* if Green's $\mathcal{J}$-relation is universal on $S$. -/
def IsSimple (S : Type*) [Semigroup S] : Prop := ∀ a b : S, GreenJ a b

/-- Definitional unfolding of `Semigroup.IsSimple`. -/
lemma isSimple_def (S : Type*) [Semigroup S] : IsSimple S = ∀ a b : S, GreenJ a b := rfl

/-- Simp characterization of `Semigroup.IsSimple`. -/
@[simp, grind =] theorem isSimple_iff {S : Type*} [Semigroup S] :
    IsSimple S ↔ ∀ a b : S, GreenJ a b := Iff.rfl

/-- A semigroup $S$ is *bisimple* if Green's $\mathcal{D}$-relation is universal on $S$. -/
def IsBisimple (S : Type*) [Semigroup S] : Prop := ∀ a b : S, GreenD a b

/-- Definitional unfolding of `Semigroup.IsBisimple`. -/
lemma isBisimple_def (S : Type*) [Semigroup S] : IsBisimple S = ∀ a b : S, GreenD a b := rfl

/-- Simp characterization of `Semigroup.IsBisimple`. -/
@[simp, grind =] theorem isBisimple_iff {S : Type*} [Semigroup S] :
    IsBisimple S ↔ ∀ a b : S, GreenD a b := Iff.rfl

/-- A semigroup $S$ is *combinatorial* if $a \mathrel{\mathcal{H}} b$ implies $a = b$. -/
def IsCombinatorial (S : Type*) [Semigroup S] : Prop := ∀ ⦃a b : S⦄, GreenH a b → a = b

/-- Definitional unfolding of `Semigroup.IsCombinatorial`. -/
lemma isCombinatorial_def (S : Type*) [Semigroup S] :
    IsCombinatorial S = ∀ ⦃a b : S⦄, GreenH a b → a = b := rfl

/-- Simp characterization of `Semigroup.IsCombinatorial`. -/
@[simp, grind =] theorem isCombinatorial_iff {S : Type*} [Semigroup S] :
    IsCombinatorial S ↔ ∀ ⦃a b : S⦄, GreenH a b → a = b := Iff.rfl

/-- A semigroup $S$ is *$E$-unitary* if $e \in E(S)$ and $e s \in E(S)$ imply $s \in E(S)$. -/
def IsEUnitary (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃e s : S⦄, IsIdempotentElem e → IsIdempotentElem (e * s) → IsIdempotentElem s

/-- Definitional unfolding of `Semigroup.IsEUnitary`. -/
lemma isEUnitary_def (S : Type*) [Semigroup S] :
    IsEUnitary S =
      ∀ ⦃e s : S⦄, IsIdempotentElem e → IsIdempotentElem (e * s) → IsIdempotentElem s := rfl

/-- Simp characterization of `Semigroup.IsEUnitary`. -/
@[simp, grind =] theorem isEUnitary_iff {S : Type*} [Semigroup S] :
    IsEUnitary S ↔
      ∀ ⦃e s : S⦄, IsIdempotentElem e → IsIdempotentElem (e * s) → IsIdempotentElem s := Iff.rfl

/-- Stability: $a b \mathrel{\mathcal{J}} a \implies a b \mathrel{\mathcal{R}} a$ and dual. -/
def IsStable (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃a b : S⦄, (GreenJ (a * b) a → GreenR (a * b) a) ∧ (GreenJ (b * a) a → GreenL (b * a) a)

/-- Definitional unfolding of `Semigroup.IsStable`. -/
lemma isStable_def (S : Type*) [Semigroup S] :
    IsStable S = ∀ ⦃a b : S⦄,
      (GreenJ (a * b) a → GreenR (a * b) a) ∧ (GreenJ (b * a) a → GreenL (b * a) a) := rfl

/-- Simp characterization of `Semigroup.IsStable`. -/
@[simp, grind =] theorem isStable_iff {S : Type*} [Semigroup S] :
    IsStable S ↔ ∀ ⦃a b : S⦄,
      (GreenJ (a * b) a → GreenR (a * b) a) ∧ (GreenJ (b * a) a → GreenL (b * a) a) := Iff.rfl

/-- An idempotent $e \in S$ is *primitive* if it is minimal in the Rees idempotent order. -/
def IsPrimitiveIdempotent {S : Type*} [Semigroup S] (e : S) : Prop :=
  IsIdempotentElem e ∧ ∀ ⦃f : S⦄, IsIdempotentElem f → f * e = f → e * f = f → f = e

/-- Definitional unfolding of `Semigroup.IsPrimitiveIdempotent`. -/
lemma isPrimitiveIdempotent_def {S : Type*} [Semigroup S] (e : S) :
    IsPrimitiveIdempotent e =
      (IsIdempotentElem e ∧ ∀ ⦃f : S⦄, IsIdempotentElem f → f * e = f → e * f = f → f = e) := rfl

/-- Simp characterization of `Semigroup.IsPrimitiveIdempotent`. -/
@[simp, grind =] theorem isPrimitiveIdempotent_iff {S : Type*} [Semigroup S] {e : S} :
    IsPrimitiveIdempotent e ↔
      IsIdempotentElem e ∧ ∀ ⦃f : S⦄, IsIdempotentElem f → f * e = f → e * f = f → f = e := Iff.rfl

/-- A semigroup $S$ is *completely simple* if nonempty, simple, with a primitive idempotent. -/
def IsCompletelySimple (S : Type*) [Semigroup S] : Prop :=
  Nonempty S ∧ IsSimple S ∧ ∃ e : S, IsPrimitiveIdempotent e

/-- Definitional unfolding of `Semigroup.IsCompletelySimple`. -/
lemma isCompletelySimple_def (S : Type*) [Semigroup S] :
    IsCompletelySimple S = (Nonempty S ∧ IsSimple S ∧ ∃ e : S, IsPrimitiveIdempotent e) := rfl

/-- Simp characterization of `Semigroup.IsCompletelySimple`. -/
@[simp, grind =] theorem isCompletelySimple_iff {S : Type*} [Semigroup S] :
    IsCompletelySimple S ↔ Nonempty S ∧ IsSimple S ∧ ∃ e : S, IsPrimitiveIdempotent e := Iff.rfl

/-- A semigroup $S$ is *completely semisimple* if it is regular and idempotents in the same
$\mathcal{D}$-class are incomparable under the Rees idempotent order. -/
def IsCompletelySemisimple (S : Type*) [Semigroup S] : Prop :=
  IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenD e f →
    e * f = e → f * e = e → e = f

/-- Definitional unfolding of `Semigroup.IsCompletelySemisimple`. -/
lemma isCompletelySemisimple_def (S : Type*) [Semigroup S] :
    IsCompletelySemisimple S = (IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e →
      IsIdempotentElem f → GreenD e f → e * f = e → f * e = e → e = f) := rfl

/-- Simp characterization of `Semigroup.IsCompletelySemisimple`. -/
@[simp, grind =] theorem isCompletelySemisimple_iff {S : Type*} [Semigroup S] :
    IsCompletelySemisimple S ↔ IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e →
      IsIdempotentElem f → GreenD e f → e * f = e → f * e = e → e = f := Iff.rfl

/-- Every bisimple semigroup is simple. -/
theorem IsBisimple.isSimple {S : Type*} [Semigroup S] (h : IsBisimple S) : IsSimple S :=
  fun a b ↦ (h a b).greenJ

/-- Every completely simple semigroup is simple. -/
theorem IsCompletelySimple.isSimple {S : Type*} [Semigroup S] (h : IsCompletelySimple S) :
    IsSimple S := h.2.1

/-- Every completely semisimple semigroup is regular. -/
theorem IsCompletelySemisimple.isRegular {S : Type*} [Semigroup S]
    (h : IsCompletelySemisimple S) : IsRegular S := h.1
section GroupSemigroupProperties
variable (G : Type*) [Group G]
/-- Every group $G$ has unique semigroup inverses. -/
theorem Group.hasUniqueInverses : HasUniqueInverses G := fun a ↦
  ⟨a⁻¹, by simp only [isSemigroupInverse_iff, mul_inv_cancel, inv_mul_cancel, one_mul, and_self],
    fun b hb ↦ by
      have h1 := (isSemigroupInverse_iff.mp hb).1
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using
        congrArg (fun x ↦ a⁻¹ * (x * a⁻¹)) h1⟩

/-- Every group $G$ is a regular semigroup. -/
theorem Group.isRegular : IsRegular G :=
  (hasUniqueInverses_iff_isRegular_and_comm.mp (Group.hasUniqueInverses G)).1

/-- Every group $G$ is bisimple. -/
theorem Group.isBisimple : IsBisimple G := fun a b ↦ (Group.greenH a b).greenD

/-- Every group $G$ is simple. -/
theorem Group.isSimple : IsSimple G := (Group.isBisimple G).isSimple

/-- Every group $G$ is $E$-unitary. -/
theorem Group.isEUnitary : IsEUnitary G := fun e _ he hes ↦ by
  rwa [mul_left_cancel (he.eq.trans (mul_one e).symm), one_mul] at hes

/-- Every group $G$ is stable. -/
theorem Group.isStable : IsStable G :=
  fun a b ↦ ⟨fun _ ↦ (Group.greenH (a * b) a).greenR, fun _ ↦ (Group.greenH (b * a) a).greenL⟩

/-- In any group $G$, the identity $1_G$ is a primitive idempotent. -/
theorem Group.isPrimitiveIdempotent_one : IsPrimitiveIdempotent (1 : G) :=
  ⟨IsIdempotentElem.one, fun f hf _ _ ↦ mul_left_cancel (hf.eq.trans (mul_one f).symm)⟩

/-- Every group $G$ is completely simple. -/
theorem Group.isCompletelySimple : IsCompletelySimple G :=
  ⟨⟨1⟩, Group.isSimple G, 1, Group.isPrimitiveIdempotent_one G⟩

/-- Every group $G$ is completely semisimple. -/
theorem Group.isCompletelySemisimple : IsCompletelySemisimple G :=
  ⟨Group.isRegular G, fun e f he hf _ _ _ ↦
    (mul_left_cancel (he.eq.trans (mul_one e).symm)).trans
      (mul_left_cancel (hf.eq.trans (mul_one f).symm)).symm⟩
end GroupSemigroupProperties
end RegularityUniqueInversesAndStructure
end Semigroup
namespace InverseSemigroup
/-- Every `InverseSemigroup` satisfies `Semigroup.HasUniqueInverses`. -/
theorem hasUniqueInverses (S : Type*) [InverseSemigroup S] : Semigroup.HasUniqueInverses S :=
  existsUnique_isSemigroupInverse

/-- Every `InverseSemigroup` is regular (`Semigroup.IsRegular`). -/
theorem isRegular (S : Type*) [InverseSemigroup S] : Semigroup.IsRegular S :=
  (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mp (hasUniqueInverses S)).1

/-- Any multiplicative homomorphism between inverse semigroups preserves `star`. -/
theorem map_star {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (f : S →ₙ* T) (x : S) : f (star x) = star (f x) :=
  (isSemigroupInverse_iff_eq_star (f x) (f (star x))).mp ((isSemigroupInverse_star x).map f)
section GreenCalculusAndNaturalOrder
variable {S : Type*} [InverseSemigroup S]
/-- In an inverse semigroup, every element $a \in S$ satisfies $a \mathrel{\mathcal{R}} a a^*$. -/
theorem greenR_mul_star_self (a : S) : Semigroup.GreenR a (a * star a) :=
  ⟨⟨a, by rw [← WithOne.coe_mul, InverseSemigroup.mul_star_mul_self]⟩,
    ⟨(star a : S), (WithOne.coe_mul a (star a)).symm⟩⟩

/-- In an inverse semigroup, every element $a \in S$ satisfies $a \mathrel{\mathcal{L}} a^* a$. -/
theorem greenL_star_mul_self (a : S) : Semigroup.GreenL a (star a * a) :=
  ⟨⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, InverseSemigroup.mul_star_mul_self]⟩,
    ⟨(star a : S), (WithOne.coe_mul (star a) a).symm⟩⟩

/-- In an inverse semigroup, $a \mathrel{\mathcal{R}} b \iff a a^* = b b^*$. -/
theorem greenR_iff_mul_star_eq {a b : S} : Semigroup.GreenR a b ↔ a * star a = b * star b := by
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_, fun h ↦
    ⟨⟨(star b * a : S), by rw [← WithOne.coe_mul, ← mul_assoc, ← h,
        InverseSemigroup.mul_star_mul_self]⟩,
      ⟨(star a * b : S), by rw [← WithOne.coe_mul, ← mul_assoc, h,
        InverseSemigroup.mul_star_mul_self]⟩⟩⟩
  have hb_idem : IsIdempotentElem (b * star b) := mul_star_self_mem_idempotents b
  have ha_idem : IsIdempotentElem (a * star a) := mul_star_self_mem_idempotents a
  have hba : (b * star b) * a = a := hb_idem.mul_eq_right_of_greenRLE
    ⟨(b : WithOne S) * u, by rw [← mul_assoc, ← WithOne.coe_mul,
      InverseSemigroup.mul_star_mul_self, hu]⟩
  have hab : (a * star a) * b = b := ha_idem.mul_eq_right_of_greenRLE
    ⟨(a : WithOne S) * v, by rw [← mul_assoc, ← WithOne.coe_mul,
      InverseSemigroup.mul_star_mul_self, hv]⟩
  exact (by rw [← mul_assoc, hba] : (b * star b) * (a * star a) = a * star a).symm.trans
    ((InverseSemigroup.comm_of_idempotent hb_idem ha_idem).trans (by rw [← mul_assoc, hab]))

/-- In an inverse semigroup, $a \mathrel{\mathcal{L}} b \iff a^* a = b^* b$. -/
theorem greenL_iff_star_mul_eq {a b : S} : Semigroup.GreenL a b ↔ star a * a = star b * b := by
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_, fun h ↦
    ⟨⟨(a * star b : S), by rw [← WithOne.coe_mul, mul_assoc, ← h, ← mul_assoc,
        InverseSemigroup.mul_star_mul_self]⟩,
      ⟨(b * star a : S), by rw [← WithOne.coe_mul, mul_assoc, h, ← mul_assoc,
        InverseSemigroup.mul_star_mul_self]⟩⟩⟩
  have hb_idem : IsIdempotentElem (star b * b) := star_mul_self_mem_idempotents b
  have ha_idem : IsIdempotentElem (star a * a) := star_mul_self_mem_idempotents a
  have hba : a * (star b * b) = a := hb_idem.mul_eq_left_of_greenLLE
    ⟨u * (b : WithOne S), by rw [mul_assoc, ← WithOne.coe_mul, ← mul_assoc,
      InverseSemigroup.mul_star_mul_self, hu]⟩
  have hab : b * (star a * a) = b := ha_idem.mul_eq_left_of_greenLLE
    ⟨v * (a : WithOne S), by rw [mul_assoc, ← WithOne.coe_mul, ← mul_assoc,
      InverseSemigroup.mul_star_mul_self, hv]⟩
  exact (by rw [mul_assoc (star a), hba] : (star a * a) * (star b * b) = star a * a).symm.trans
    ((InverseSemigroup.comm_of_idempotent ha_idem hb_idem).trans (by rw [mul_assoc (star b), hab]))

/-- Idempotents $e, f$ are $\mathcal{D}$-related iff $\exists a,\, a a^* = e \land a^* a = f$. -/
theorem greenD_idempotents_iff {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Semigroup.GreenD e f ↔ ∃ a : S, a * star a = e ∧ star a * a = f := by
  have he_s : star e = e := star_eq_self_of_mem_idempotents he
  have hf_s : star f = f := star_eq_self_of_mem_idempotents hf
  refine ⟨fun ⟨c, hec, hcf⟩ ↦ ⟨star c, ?_, ?_⟩, fun ⟨a, hae, haf⟩ ↦ ⟨star a, ?_, ?_⟩⟩
  · rw [star_star, ← greenL_iff_star_mul_eq.mp hec, he_s, he.eq]
  · rw [star_star, greenR_iff_mul_star_eq.mp hcf, hf_s, hf.eq]
  · rw [greenL_iff_star_mul_eq, star_star, hae, he_s, he.eq]
  · rw [greenR_iff_mul_star_eq, star_star, haf, hf_s, hf.eq]

/-- The *natural partial order* $a \le b$ on an inverse semigroup $S$, defined by $a = b a^* a$. -/
def NaturalLE (a b : S) : Prop := a = b * star a * a

/-- Definitional unfolding of `InverseSemigroup.NaturalLE`. -/
lemma naturalLE_def (a b : S) : NaturalLE a b = (a = b * star a * a) := rfl

/-- Simp characterization of `InverseSemigroup.NaturalLE`. -/
@[simp, grind =] theorem naturalLE_iff {a b : S} : NaturalLE a b ↔ a = b * star a * a := Iff.rfl

private lemma naturalLE_iff_eq_mul_star_mul {a b : S} : NaturalLE a b ↔ a = a * star a * b := by
  rw [naturalLE_iff, ← exists_idempotent_mul_iff]
  refine ⟨?_, fun h ↦ ⟨a * star a, mul_star_self_mem_idempotents a, h⟩⟩
  rintro ⟨e, he, rfl⟩
  calc e * b = (e * e) * (b * star b * b) := by
        rw [mem_idempotents_iff.mp he, InverseSemigroup.mul_star_mul_self b]
    _ = e * (e * (b * star b)) * b := by simp only [mul_assoc]
    _ = (e * b) * star (e * b) * b := by
      rw [InverseSemigroup.comm_of_idempotent he (mul_star_self_mem_idempotents b)]
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]

/-- Four-way characterization of the natural partial order on an inverse semigroup $S$. -/
theorem naturalLE_tfae (a b : S) :
    [NaturalLE a b, ∃ e ∈ idempotents S, a = e * b, a = a * star a * b,
      ∃ f ∈ idempotents S, a = b * f].TFAE := by
  tfae_have 1 ↔ 2 := (exists_idempotent_mul_iff a b).symm
  tfae_have 1 ↔ 3 := naturalLE_iff_eq_mul_star_mul
  tfae_have 1 ↔ 4 := (exists_mul_idempotent_iff a b).symm
  tfae_finish

/-- Reflexivity of `InverseSemigroup.NaturalLE`. -/
@[refl] theorem NaturalLE.refl (a : S) : NaturalLE a a :=
  (InverseSemigroup.mul_star_mul_self a).symm

/-- Antisymmetry of `InverseSemigroup.NaturalLE`. -/
theorem NaturalLE.antisymm {a b : S} (hab : NaturalLE a b) (hba : NaturalLE b a) : a = b := by
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a b).mpr hab
  obtain ⟨f, hf, hbf⟩ := (exists_mul_idempotent_iff b (b * e)).mpr hba
  refine (?_ : b * e = (b * e) * f).trans hbf.symm; conv_lhs => rw [hbf]; simp only [mul_assoc]
  rw [InverseSemigroup.comm_of_idempotent hf he, ← mul_assoc e e f, mem_idempotents_iff.mp he,
    mul_assoc]

/-- Transitivity of `InverseSemigroup.NaturalLE`. -/
theorem NaturalLE.trans {a b c : S} (hab : NaturalLE a b) (hbc : NaturalLE b c) :
    NaturalLE a c := by
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a b).mpr hab
  obtain ⟨f, hf, rfl⟩ := (exists_mul_idempotent_iff b c).mpr hbc
  exact (exists_mul_idempotent_iff _ c).mp ⟨f * e, mul_mem_idempotents hf he, mul_assoc c f e⟩

/-- Multiplication in an inverse semigroup is monotone in both arguments under `NaturalLE`. -/
theorem NaturalLE.mul_mono {a₁ b₁ a₂ b₂ : S}
    (h₁ : NaturalLE a₁ b₁) (h₂ : NaturalLE a₂ b₂) : NaturalLE (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a₁ b₁).mpr h₁
  obtain ⟨f, hf, rfl⟩ := (exists_mul_idempotent_iff a₂ b₂).mpr h₂
  refine (exists_mul_idempotent_iff _ (b₁ * b₂)).mp
    ⟨(star b₂ * e * b₂) * f, mul_mem_idempotents (conj_mem_idempotents b₂ he) hf, ?_⟩
  rw [mul_assoc b₁ e, ← mul_assoc e b₂ f, idempotent_mul_eq_mul_conj b₂ he]
  simp only [mul_assoc]

/-- Involution `star` in an inverse semigroup preserves `NaturalLE`. -/
theorem NaturalLE.star_mono {a b : S} (hab : NaturalLE a b) : NaturalLE (star a) (star b) := by
  obtain ⟨e, he, rfl⟩ := (exists_idempotent_mul_iff a b).mpr hab
  exact (exists_mul_idempotent_iff _ (star b)).mp
    ⟨e, he, by rw [star_mul, star_eq_self_of_mem_idempotents he]⟩

/-- Any element bounded above by an idempotent under `NaturalLE` is itself idempotent. -/
theorem isIdempotentElem_of_naturalLE {a e : S} (he : IsIdempotentElem e) (h : NaturalLE a e) :
    IsIdempotentElem a :=
  let ⟨_, hf, ha⟩ := (exists_mul_idempotent_iff a e).mpr h; ha ▸ mul_mem_idempotents he hf

/-- Green's right cancellation under `NaturalLE` ($a \mathrel{\mathcal{R}} b \land a \le b$). -/
theorem eq_of_greenR_of_naturalLE {a b : S} (hr : Semigroup.GreenR a b) (hle : NaturalLE a b) :
    a = b := by
  have ha : a = a * star a * b := naturalLE_iff_eq_mul_star_mul.mp hle
  rwa [greenR_iff_mul_star_eq.mp hr, InverseSemigroup.mul_star_mul_self] at ha

/-- Green's left cancellation under `NaturalLE` ($a \mathrel{\mathcal{L}} b \land a \le b$). -/
theorem eq_of_greenL_of_naturalLE {a b : S} (hl : Semigroup.GreenL a b) (hle : NaturalLE a b) :
    a = b := by
  have ha : a = b * (star a * a) := (naturalLE_iff.mp hle).trans (mul_assoc b (star a) a)
  rwa [greenL_iff_star_mul_eq.mp hl, ← mul_assoc, InverseSemigroup.mul_star_mul_self] at ha

/-- Green's right cancellation under `AreCompatible` ($a \mathrel{\mathcal{R}} b$, $a \sim b$). -/
theorem eq_of_greenR_of_areCompatible {a b : S} (hr : Semigroup.GreenR a b)
    (hc : AreCompatible a b) : a = b := eq_of_greenR_of_naturalLE hr <|
  (exists_mul_idempotent_iff a b).mp ⟨star b * a, hc.symm.1,
    by rw [← mul_assoc, ← greenR_iff_mul_star_eq.mp hr, InverseSemigroup.mul_star_mul_self]⟩

/-- Green's left cancellation under `AreCompatible` ($a \mathrel{\mathcal{L}} b$, $a \sim b$). -/
theorem eq_of_greenL_of_areCompatible {a b : S} (hl : Semigroup.GreenL a b)
    (hc : AreCompatible a b) : a = b := eq_of_greenL_of_naturalLE hl <|
  (exists_idempotent_mul_iff a b).mp ⟨a * star b, hc.2, by
    rw [mul_assoc, ← greenL_iff_star_mul_eq.mp hl, ← mul_assoc,
      InverseSemigroup.mul_star_mul_self]⟩
end GreenCalculusAndNaturalOrder
section WagnerPrestonRepresentation
variable {S : Type*} [InverseSemigroup S]
/-- Wagner–Preston partial bijection $x \mapsto x a$ on $\{x \in S \mid x a a^* = x\}$. -/
noncomputable def wagnerPrestonPEquiv (a : S) : S ≃. S where
  toFun x := have := Classical.propDecidable (x * a * star a = x)
    if x * a * star a = x then some (x * a) else none
  invFun y := have := Classical.propDecidable (y * star a * a = y)
    if y * star a * a = y then some (y * star a) else none
  inv x y := by
    classical simp only; constructor <;> intro h <;> split_ifs at h with hd <;> rcases h with ⟨⟩
    · have hxd : (y * star a) * a * star a = y * star a := by
        simpa only [mul_assoc] using congrArg (y * ·) (star_mul_self_mul_star a)
      simp only [hxd, ↓reduceIte, Option.some.injEq]; exact hd
    · simp only [hd, ↓reduceIte]

/-- Evaluation of `wagnerPrestonPEquiv a` at `x` equals `some y` iff $x a a^* = x$ and $x a = y$. -/
@[simp, grind =] theorem wagnerPrestonPEquiv_eq_some_iff {a x y : S} :
    wagnerPrestonPEquiv a x = some y ↔ x * a * star a = x ∧ x * a = y := by
  classical change (wagnerPrestonPEquiv a).toFun x = some y ↔ _
  dsimp only [wagnerPrestonPEquiv]
  split_ifs with hx <;> simp only [Option.some.injEq, hx, true_and, false_and]

/-- Graph membership in `wagnerPrestonPEquiv a`. -/
@[grind =] theorem mem_wagnerPrestonPEquiv_iff {a x y : S} :
    y ∈ wagnerPrestonPEquiv a x ↔ x * a * star a = x ∧ x * a = y :=
  wagnerPrestonPEquiv_eq_some_iff

/-- **Wagner–Preston homomorphism** $S \to \mathcal{I}(S)$ into `PartialPerm S`. -/
noncomputable def wagnerPrestonHom : S →ₙ* PartialPerm S where
  toFun a := ⟨wagnerPrestonPEquiv a⟩
  map_mul' a b := PartialPerm.ext_mem_iff fun x z ↦ by
    simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, mem_wagnerPrestonPEquiv_iff]
    constructor
    · rintro ⟨hx_ab, rfl⟩
      have hxa : x * a * star a = x := by
        calc x * a * star a = (x * (a * b) * star (a * b)) * a * star a := by rw [hx_ab]
          _ = x * a * ((b * star b) * (star a * a)) * star a := by simp only [star_mul, mul_assoc]
          _ = x * a * ((star a * a) * (b * star b)) * star a := by
            rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents b)
              (star_mul_self_mem_idempotents a)]
          _ = x * (a * star a * a) * b * star b * star a := by simp only [mul_assoc]
          _ = x * (a * b) * star (a * b) := by
            rw [InverseSemigroup.mul_star_mul_self a]; simp only [star_mul, mul_assoc]
          _ = x := hx_ab
      refine ⟨x * a, ⟨hxa, rfl⟩, ?_, mul_assoc x a b⟩
      calc (x * a) * b * star b = (x * a * star a) * a * (b * star b) := by
            rw [hxa, mul_assoc (x * a)]
        _ = x * a * ((star a * a) * (b * star b)) := by simp only [mul_assoc]
        _ = (x * (a * b) * star (a * b)) * a := by
          rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents a)
            (mul_star_self_mem_idempotents b)]; simp only [star_mul, mul_assoc]
        _ = x * a := by rw [hx_ab]
    · rintro ⟨_, ⟨hx_a, rfl⟩, hy_b, rfl⟩
      refine ⟨?_, (mul_assoc x a b).symm⟩
      calc x * (a * b) * star (a * b) = ((x * a) * b * star b) * star a := by
            simp only [star_mul, mul_assoc]
        _ = x := by rw [hy_b, hx_a]

/-- Definitional unfolding of `InverseSemigroup.wagnerPrestonHom`. -/
lemma wagnerPrestonHom_def (a : S) : wagnerPrestonHom a = ⟨wagnerPrestonPEquiv a⟩ := rfl

/-- Underlying `PEquiv` of `InverseSemigroup.wagnerPrestonHom a`. -/
@[simp, grind =] theorem toPEquiv_wagnerPrestonHom (a : S) :
    (wagnerPrestonHom a).toPEquiv = wagnerPrestonPEquiv a := rfl

/-- The Wagner–Preston homomorphism preserves `star`. -/
@[simp] theorem wagnerPrestonHom_star (a : S) :
    wagnerPrestonHom (star a) = star (wagnerPrestonHom a) := map_star wagnerPrestonHom a

private lemma mul_star_eq_of_wagnerPrestonHom_eq {a b : S}
    (hab : wagnerPrestonHom a = wagnerPrestonHom b) : a * star a = b * star b := by
  have hdom : ∀ {u v : S}, wagnerPrestonHom u = wagnerPrestonHom v →
      (u * star u) * (v * star v) = u * star u := fun {u v} huv ↦ by
    have h1 : u ∈ (wagnerPrestonHom v).toPEquiv (u * star u) :=
      huv ▸ mem_wagnerPrestonPEquiv_iff.mpr
        ⟨by rw [InverseSemigroup.mul_star_mul_self], InverseSemigroup.mul_star_mul_self u⟩
    simpa only [mul_assoc] using (mem_wagnerPrestonPEquiv_iff.mp h1).1
  exact (hdom hab).symm.trans ((InverseSemigroup.comm_of_idempotent
    (mul_star_self_mem_idempotents a) (mul_star_self_mem_idempotents b)).trans (hdom hab.symm))

/-- **Wagner–Preston Representation Theorem**: `wagnerPrestonHom` is injective. -/
theorem wagnerPrestonHom_injective :
    Function.Injective (wagnerPrestonHom : S →ₙ* PartialPerm S) := fun a b hab ↦ by
  have hmem : a ∈ wagnerPrestonPEquiv b (a * star a) := by
    rw [← toPEquiv_wagnerPrestonHom, ← hab, toPEquiv_wagnerPrestonHom, mem_wagnerPrestonPEquiv_iff]
    exact ⟨by rw [InverseSemigroup.mul_star_mul_self], InverseSemigroup.mul_star_mul_self a⟩
  have hba : (a * star a) * b = a := (mem_wagnerPrestonPEquiv_iff.mp hmem).2
  rwa [mul_star_eq_of_wagnerPrestonHom_eq hab, InverseSemigroup.mul_star_mul_self, eq_comm] at hba
end WagnerPrestonRepresentation
end InverseSemigroup
namespace Semigroup
section NontrivialWitnesses
/-- The multiplicative semigroup of $\mathbb{Z}$ is not regular. -/
theorem not_isRegular_int : ¬ IsRegular ℤ := fun h ↦ Int.not_isVonNeumannRegularElem_two (h 2)

/-- The multiplicative semigroup of $\mathbb{Z}$ does not satisfy `HasUniqueInverses`. -/
theorem not_hasUniqueInverses_int : ¬ HasUniqueInverses ℤ :=
  fun h ↦ not_isRegular_int (hasUniqueInverses_iff_isRegular_and_comm.mp h).1

/-- No nontrivial monoid with zero is simple. -/
theorem not_isSimple_of_monoidWithZero {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀] :
    ¬ IsSimple M₀ := fun h ↦ not_greenJ_zero_one (h 0 1)

/-- No nontrivial monoid with zero is bisimple. -/
theorem not_isBisimple_of_monoidWithZero {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀] :
    ¬ IsBisimple M₀ := fun h ↦ not_isSimple_of_monoidWithZero h.isSimple

/-- No nontrivial monoid with zero is completely simple. -/
theorem not_isCompletelySimple_of_monoidWithZero {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀] :
    ¬ IsCompletelySimple M₀ := fun h ↦ not_isSimple_of_monoidWithZero h.isSimple

/-- No nontrivial group is combinatorial. -/
theorem not_isCombinatorial_of_group {G : Type*} [Group G] [Nontrivial G] : ¬ IsCombinatorial G :=
  fun h ↦ let ⟨a, b, hab⟩ := exists_pair_ne G; hab (h (Group.greenH a b))

/-- The additive monoid $\mathbb{N}$ (`Multiplicative ℕ`) is combinatorial. -/
theorem isCombinatorial_multiplicative_nat : IsCombinatorial (Multiplicative ℕ) := fun a b hab ↦
  let ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := greenL_monoid_iff.mp hab.greenL
  have h1 : u.toAdd + b.toAdd = a.toAdd := hu; have h2 : v.toAdd + a.toAdd = b.toAdd := hv
  Multiplicative.toAdd.injective (by omega)

/-- The multiplicative semigroup of $\mathbb{Z}$ is not $E$-unitary. -/
theorem not_isEUnitary_int : ¬ IsEUnitary ℤ := fun h ↦ by
  have h0 : IsIdempotentElem (0 : ℤ) := zero_mul 0
  have h2 : (2 : ℤ) * 2 = 2 := (h h0 (by rwa [zero_mul])).eq; omega

/-- The multiplicative semigroup of $\mathbb{Z}$ is not completely semisimple. -/
theorem not_isCompletelySemisimple_int : ¬ IsCompletelySemisimple ℤ :=
  fun h ↦ not_isRegular_int h.isRegular

/-- Positive `[Nontrivial]` witness on `Multiplicative ℤ` for group-like semigroup predicates. -/
theorem exists_nontrivial_group_semigroup_properties :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S), HasUniqueInverses S ∧ IsRegular S ∧
      IsBisimple S ∧ IsSimple S ∧ IsEUnitary S ∧ IsStable S ∧ IsCompletelySimple S ∧
      IsCompletelySemisimple S ∧ ¬ IsCombinatorial S :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, Group.hasUniqueInverses _, Group.isRegular _,
    Group.isBisimple _, Group.isSimple _, Group.isEUnitary _, Group.isStable _,
    Group.isCompletelySimple _, Group.isCompletelySemisimple _, not_isCombinatorial_of_group⟩

/-- Negative `[Nontrivial]` separation witness on $\mathbb{Z}$ for semigroup predicates. -/
theorem exists_nontrivial_neg_semigroup_properties :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S), ¬ HasUniqueInverses S ∧ ¬ IsRegular S ∧
      ¬ IsSimple S ∧ ¬ IsBisimple S ∧ ¬ IsCompletelySimple S ∧ ¬ IsEUnitary S :=
  ⟨ℤ, inferInstance, inferInstance, not_hasUniqueInverses_int, not_isRegular_int,
    not_isSimple_of_monoidWithZero, not_isBisimple_of_monoidWithZero,
    not_isCompletelySimple_of_monoidWithZero, not_isEUnitary_int⟩

open InverseSemigroup InverseSemigroup.PartialPerm in
/-- In $\mathcal{I}(\mathbb{N})$, $\tau_{0,1}$ and $e_0$ satisfy `GreenR` while failing `GreenL`. -/
theorem greenR_and_not_greenL_shift01_id0 :
    GreenR shift01 id0 ∧ ¬ GreenL shift01 id0 := by
  have hmul : shift01 * star shift01 = id0 := by
    rw [star_shift01]; exact PartialPerm.ext (PEquiv.single_trans_single 0 1 0)
  refine ⟨hmul ▸ greenR_mul_star_self shift01, fun hL ↦ id0_ne_id1 ?_⟩
  have hsmul : star shift01 * shift01 = id1 := by
    rw [star_shift01]; exact PartialPerm.ext (PEquiv.single_trans_single 1 0 1)
  have hid0 : star id0 * id0 = id0 := by
    rw [star_eq_self_of_mem_idempotents id0_mem_idempotents]; exact id0_mem_idempotents
  have heq := (greenL_iff_star_mul_eq.mp hL).symm
  rwa [hsmul, hid0] at heq
end NontrivialWitnesses
end Semigroup
