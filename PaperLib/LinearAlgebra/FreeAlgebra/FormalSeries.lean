module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.WordSeries.Filtration
public import TauCeti.RingTheory.WordSeries.PowerSeries

import Mathlib.Data.Nat.Cast.Field

/-!
# Formal Word Series, Power-Series Calculus, and the Exponential-Logarithm Bijection

This module embeds `FreeAlgebra R X` into `TauCeti.WordSeries X R`, identifies its image with the
finitely supported subalgebra `TauCeti.WordSeries.finSupportSubalgebra R X`, constructs homogeneous
and bounded-length truncations together with functorial pushforward `TauCeti.WordSeries.map`, and
develops continuous univariate power-series evaluation `TauCeti.WordSeries.evalPowerSeries`, formal
exponential `TauCeti.WordSeries.exp`, formal shifted logarithm `TauCeti.WordSeries.logOneAdd`,
their bijection `TauCeti.WordSeries.expEquiv` over commutative `ℚ`-algebras, the commuting
exponential addition law, and the two-letter Baker-Campbell-Hausdorff obstruction over `ℚ`.

## Main declarations

- `FreeAlgebra.toWordSeries`, `FreeAlgebra.coeff_toWordSeries`,
  `FreeAlgebra.constantCoeff_toWordSeries`, `FreeAlgebra.toWordSeries_injective`,
  `FreeAlgebra.range_toWordSeries`, `FreeAlgebra.toFinSupportAlgEquiv`,
  `FreeAlgebra.algEquivPolynomial`, `TauCeti.WordSeries.powerSeriesAlgEquiv`.
- `TauCeti.WordSeries.finSupportSubalgebra`, `TauCeti.WordSeries.homogeneousProj`,
  `TauCeti.WordSeries.truncLtSeries`, `TauCeti.WordSeries.truncLtFreeAlgebra`,
  `TauCeti.WordSeries.quotientFiltrationEquivRangeTruncLt`, `TauCeti.WordSeries.map`.
- `TauCeti.WordSeries.evalPowerSeries`, `TauCeti.WordSeries.evalPowerSeries_subst`,
  `TauCeti.WordSeries.exp`, `TauCeti.WordSeries.logOneAdd`, `TauCeti.WordSeries.expEquiv`,
  `TauCeti.WordSeries.exp_add_of_commute`, `TauCeti.WordSeries.exp_X_add_X_ne_mul_rat`.
-/

@[expose] public section
noncomputable section
open TauCeti

/-! ### 1. Word-Series Embedding, Finitely Supported Subalgebra, Truncations, and Pushforward -/

namespace FreeAlgebra

section ToWordSeries

/-- Canonical $R$-algebra homomorphism $\iota_{\mathrm{ws}} : R\langle X \rangle \to
R\langle\langle X \rangle\rangle$ sending each free generator $\iota_R(x)$ to the letter series
$X_x$. -/
def toWordSeries (R X : Type*) [CommSemiring R] :
    FreeAlgebra R X →ₐ[R] WordSeries X R :=
  FreeAlgebra.lift R WordSeries.X

theorem toWordSeries_def (R X : Type*) [CommSemiring R] :
    toWordSeries R X = FreeAlgebra.lift R WordSeries.X := rfl

@[simp, grind =] theorem toWordSeries_ι (R : Type*) {X : Type*} [CommSemiring R] (x : X) :
    toWordSeries R X (FreeAlgebra.ι R x) = WordSeries.X x :=
  FreeAlgebra.lift_ι_apply WordSeries.X x

@[simp, grind =] theorem toWordSeries_list_prod_map_ι (R : Type*) {X : Type*} [CommSemiring R]
    (l : List X) :
    toWordSeries R X (l.map (FreeAlgebra.ι R)).prod =
      WordSeries.monomial (FreeMonoid.ofList l) 1 := by
  rw [map_list_prod, List.map_map, toWordSeries_def, FreeAlgebra.ι_comp_lift,
    WordSeries.list_prod_X]

/-- Under `FreeAlgebra.toWordSeries`, each word-basis vector $e_w$ maps to the single-word monomial
$\delta_w \in R\langle\langle X \rangle\rangle$. -/
@[grind =] theorem toWordSeries_basisFreeMonoid (R X : Type*) [CommSemiring R]
    (w : FreeMonoid X) :
    toWordSeries R X (basisFreeMonoid R X w) = WordSeries.monomial w 1 := by
  rw [TauCeti.basisFreeMonoid_apply, toWordSeries_list_prod_map_ι, FreeMonoid.ofList_toList]

/-- For every word $w \in X^*$ and every $p \in R\langle X \rangle$, the $w$-th coefficient of
`toWordSeries R X p` equals the $w$-th word-basis coordinate `FreeAlgebra.coeff w p`. -/
@[simp, grind =] theorem coeff_toWordSeries {R X : Type*} [CommSemiring R] (w : FreeMonoid X)
    (p : FreeAlgebra R X) :
    WordSeries.coeff w (toWordSeries R X p) = FreeAlgebra.coeff w p := by
  classical
  let coeffLM : WordSeries X R →ₗ[R] R :=
    ⟨⟨WordSeries.coeff w, WordSeries.coeff_add w⟩, WordSeries.coeff_smul w⟩
  refine LinearMap.congr_fun (f := coeffLM.comp (toWordSeries R X).toLinearMap)
    (g := FreeAlgebra.coeff w) ((basisFreeMonoid R X).ext fun v ↦ ?_) p
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toWordSeries_basisFreeMonoid,
    coeffLM, LinearMap.coe_mk, AddHom.coe_mk, WordSeries.coeff_monomial, coeff_basisFreeMonoid]
  by_cases h : v = w
  · subst h; simp
  · simp [Ne.symm h, show v.toList ≠ w.toList from fun heq ↦ h (FreeMonoid.ext heq)]

/-- The constant coefficient of `toWordSeries R X p` equals the zero-evaluation counit
`FreeAlgebra.algebraMapInv p`. -/
@[simp, grind =] theorem constantCoeff_toWordSeries {R X : Type*} [CommSemiring R]
    (p : FreeAlgebra R X) :
    WordSeries.constantCoeff (toWordSeries R X p) = algebraMapInv p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp [WordSeries.algebraMap_eq_C]
  | grade1 x => simp [algebraMapInv]
  | mul a b ha hb | add a b ha hb => simp [ha, hb]

/-- The canonical homomorphism `FreeAlgebra.toWordSeries R X` is unconditionally injective over
every commutative semiring $R$ and every alphabet $X$. -/
theorem toWordSeries_injective (R X : Type*) [CommSemiring R] :
    Function.Injective (toWordSeries R X) := fun _ _ hpq ↦
  ext_coeff fun w ↦ by rw [← coeff_toWordSeries, ← coeff_toWordSeries, hpq]

end ToWordSeries
end FreeAlgebra

namespace TauCeti.WordSeries

section FinSupportAndTruncations

/-- The $R$-subalgebra $R\langle\langle X \rangle\rangle_{\mathrm{fin}} \le
R\langle\langle X \rangle\rangle$ of formal word series with finite word support. -/
def finSupportSubalgebra (R X : Type*) [CommSemiring R] : Subalgebra R (WordSeries X R) where
  carrier := {f | (Function.support fun w ↦ coeff w f).Finite}
  mul_mem' {f g} hf hg := (hf.image2 (· * ·) hg).subset fun w hw ↦ by
    rw [Function.mem_support, coeff_mul] at hw
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact ⟨p.1, left_ne_zero_of_mul hne, p.2, right_ne_zero_of_mul hne,
      Finset.mem_mulAntidiagonal.mp hp⟩
  one_mem' := by
    classical
    refine (Set.finite_singleton (1 : FreeMonoid X)).subset fun w hw ↦ ?_
    rw [Function.mem_support, coeff_one] at hw
    exact by_contra fun hne ↦ hw (ite_eq_right hne)
  add_mem' {f g} hf hg := (hf.union hg).subset fun w hw ↦ by
    rw [Function.mem_support, coeff_add] at hw
    by_contra hnot
    rw [Set.mem_union, not_or, Function.mem_support, not_not, Function.mem_support, not_not]
      at hnot
    exact hw (by rw [hnot.1, hnot.2, add_zero])
  zero_mem' := by simp
  algebraMap_mem' r := by
    classical
    refine (Set.finite_singleton (1 : FreeMonoid X)).subset fun w hw ↦ ?_
    rw [Function.mem_support, coeff_algebraMap] at hw
    exact by_contra fun hne ↦ hw (ite_eq_right hne)

theorem finSupportSubalgebra_def (R X : Type*) [CommSemiring R] :
    (finSupportSubalgebra R X : Set (WordSeries X R)) =
      {f | (Function.support fun w ↦ coeff w f).Finite} := rfl

@[simp, grind =] theorem mem_finSupportSubalgebra_iff {R X : Type*} [CommSemiring R]
    {f : WordSeries X R} :
    f ∈ finSupportSubalgebra R X ↔ (Function.support fun w ↦ coeff w f).Finite := Iff.rfl

/-- Degree-$n$ homogeneous $R$-linear projection $\mathcal{H}_n : R\langle\langle X \rangle\rangle
\to R\langle\langle X \rangle\rangle$ retaining coefficients on words of length $n$. -/
def homogeneousProj (R X : Type*) [CommSemiring R] (n : ℕ) :
    WordSeries X R →ₗ[R] WordSeries X R where
  toFun f := mk fun w ↦ if w.toList.length = n then coeff w f else 0
  map_add' f g := by ext w; simp [ite_add_zero]
  map_smul' r f := by ext w; simp

theorem homogeneousProj_def (R X : Type*) [CommSemiring R] (n : ℕ) (f : WordSeries X R) :
    homogeneousProj R X n f = mk fun w ↦ if w.toList.length = n then coeff w f else 0 := rfl

@[simp, grind =] theorem coeff_homogeneousProj {R X : Type*} [CommSemiring R] (n : ℕ)
    (w : FreeMonoid X) (f : WordSeries X R) :
    coeff w (homogeneousProj R X n f) = if w.toList.length = n then coeff w f else 0 := by
  rw [homogeneousProj_def, coeff_mk]

/-- Degree-$< n$ series truncation $\mathcal{T}_{< n} : R\langle\langle X \rangle\rangle \to
R\langle\langle X \rangle\rangle$ retaining coefficients on words of length $< n$. -/
def truncLtSeries (R X : Type*) [CommSemiring R] (n : ℕ) :
    WordSeries X R →ₗ[R] WordSeries X R where
  toFun f := mk fun w ↦ if w.toList.length < n then coeff w f else 0
  map_add' f g := by ext w; simp [ite_add_zero]
  map_smul' r f := by ext w; simp

theorem truncLtSeries_def (R X : Type*) [CommSemiring R] (n : ℕ) (f : WordSeries X R) :
    truncLtSeries R X n f = mk fun w ↦ if w.toList.length < n then coeff w f else 0 := rfl

@[simp, grind =] theorem coeff_truncLtSeries {R X : Type*} [CommSemiring R] (n : ℕ)
    (w : FreeMonoid X) (f : WordSeries X R) :
    coeff w (truncLtSeries R X n f) = if w.toList.length < n then coeff w f else 0 := by
  rw [truncLtSeries_def, coeff_mk]

/-- The kernel of the degree-$< n$ series truncation $\mathcal{T}_{< n}$ coincides with the $n$-th
filtration ideal $\mathcal{F}_n(X, R)$ viewed as an $R$-submodule. -/
theorem ker_truncLtSeries (R X : Type*) [CommSemiring R] (n : ℕ) :
    LinearMap.ker (truncLtSeries R X n) = (filtration (ι := X) (R := R) n).restrictScalars R := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_filtration]
  refine ⟨fun hf w hw ↦ by simpa [hw] using congrArg (coeff w) hf, fun hf ↦ ?_⟩
  ext w; rw [coeff_truncLtSeries, coeff_zero]
  split_ifs with hw; · exact hf w hw
  rfl

/-- Over a finite alphabet $X$, the set of words in `FreeMonoid X` of length $< n$ is finite. -/
theorem finite_words_length_lt (X : Type*) [Finite X] (n : ℕ) :
    {w : FreeMonoid X | w.toList.length < n}.Finite := by
  refine (Set.finite_iUnion fun i : Fin n ↦
    Set.finite_range (fun g : Fin i.1 → X ↦ FreeMonoid.ofList (List.ofFn g))).subset fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw
  exact Set.mem_iUnion.mpr ⟨⟨w.toList.length, hw⟩, fun j ↦ w.toList[j.1],
    FreeMonoid.ext (by simp)⟩

/-- Degree-$< n$ polynomial truncation $\tau_{< n} : R\langle\langle X \rangle\rangle \to
R\langle X \rangle$ over a finite alphabet $X$, summing $\mathrm{coeff}_w(f)\, e_w$ over words
$w \in X^*$ of length $< n$. -/
def truncLtFreeAlgebra (R X : Type*) [CommSemiring R] [Finite X] (n : ℕ) :
    WordSeries X R →ₗ[R] FreeAlgebra R X where
  toFun f := ∑ w ∈ (finite_words_length_lt X n).toFinset,
    coeff w f • FreeAlgebra.basisFreeMonoid R X w
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum, mul_smul]

theorem truncLtFreeAlgebra_def (R X : Type*) [CommSemiring R] [Finite X] (n : ℕ)
    (f : WordSeries X R) :
    truncLtFreeAlgebra R X n f = ∑ w ∈ (finite_words_length_lt X n).toFinset,
      coeff w f • FreeAlgebra.basisFreeMonoid R X w := rfl

@[simp, grind =] theorem coeff_truncLtFreeAlgebra {R X : Type*} [CommSemiring R] [Finite X]
    (n : ℕ) (w : FreeMonoid X) (f : WordSeries X R) :
    FreeAlgebra.coeff w (truncLtFreeAlgebra R X n f) =
      if w.toList.length < n then coeff w f else 0 := by
  rw [truncLtFreeAlgebra_def, map_sum]
  simp only [map_smul, smul_eq_mul]
  by_cases hw : w.toList.length < n
  · rw [ite_eq_left hw, Finset.sum_eq_single w
      (fun u _ hu ↦ by rw [FreeAlgebra.coeff_basisFreeMonoid_of_ne hu, mul_zero])
      (fun hnot ↦ (hnot ((finite_words_length_lt X n).mem_toFinset.mpr hw)).elim),
      FreeAlgebra.coeff_basisFreeMonoid_self, mul_one]
  · rw [ite_eq_right hw, Finset.sum_eq_zero fun u hu ↦ by
      have hwu : u ≠ w := fun h : u = w ↦ hw (h ▸ (finite_words_length_lt X n).mem_toFinset.mp hu)
      rw [FreeAlgebra.coeff_basisFreeMonoid_of_ne hwu, mul_zero]]

@[simp, grind =] theorem toWordSeries_truncLtFreeAlgebra {R X : Type*} [CommSemiring R]
    [Finite X] (n : ℕ) (f : WordSeries X R) :
    FreeAlgebra.toWordSeries R X (truncLtFreeAlgebra R X n f) = truncLtSeries R X n f := by
  ext w; rw [FreeAlgebra.coeff_toWordSeries, coeff_truncLtFreeAlgebra, coeff_truncLtSeries]

/-- Evaluation of polynomial truncation $\tau_{< n}$ on a monomial $\delta_w \cdot r$. -/
@[simp, grind =] theorem truncLtFreeAlgebra_monomial {R X : Type*} [CommSemiring R] [Finite X]
    (n : ℕ) (w : FreeMonoid X)
    (r : R) :
    truncLtFreeAlgebra R X n (monomial w r) =
      if w.toList.length < n then r • (w.toList.map (FreeAlgebra.ι R)).prod else 0 := by
  refine FreeAlgebra.toWordSeries_injective R X ?_
  ext u
  classical
  rw [toWordSeries_truncLtFreeAlgebra, coeff_truncLtSeries, coeff_monomial]
  by_cases hw : w.toList.length < n
  · rw [ite_eq_left hw, map_smul, FreeAlgebra.toWordSeries_list_prod_map_ι,
      FreeMonoid.ofList_toList, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases huw : u = w <;> simp_all
  · rw [ite_eq_right hw, map_zero, coeff_zero]
    by_cases huw : u = w <;> simp_all

/-- Over a finite alphabet $X$, $\tau_{< n}(\iota_{\mathrm{ws}}(e_w))$ equals the generator product
$e_w$ when $|w| < n$ and $0$ when $|w| \ge n$. -/
@[grind =] theorem truncLtFreeAlgebra_toWordSeries_list_prod_map_ι {R X : Type*}
    [CommSemiring R] [Finite X] (n : ℕ)
    (l : List X) :
    truncLtFreeAlgebra R X n (FreeAlgebra.toWordSeries R X (l.map (FreeAlgebra.ι R)).prod) =
      if l.length < n then (l.map (FreeAlgebra.ι R)).prod else 0 := by
  rw [FreeAlgebra.toWordSeries_list_prod_map_ι, truncLtFreeAlgebra_monomial,
    FreeMonoid.toList_ofList, one_smul]

/-- Word-basis form of `truncLtFreeAlgebra_toWordSeries_list_prod_map_ι`. -/
@[grind =] theorem truncLtFreeAlgebra_toWordSeries_basisFreeMonoid {R X : Type*}
    [CommSemiring R] [Finite X] (n : ℕ)
    (w : FreeMonoid X) :
    truncLtFreeAlgebra R X n (FreeAlgebra.toWordSeries R X (FreeAlgebra.basisFreeMonoid R X w)) =
      if w.toList.length < n then FreeAlgebra.basisFreeMonoid R X w else 0 := by
  rw [TauCeti.basisFreeMonoid_apply, truncLtFreeAlgebra_toWordSeries_list_prod_map_ι]

/-- Over a finite alphabet $X$, the kernel of the polynomial truncation $\tau_{< n}$ coincides with
the $n$-th filtration ideal $\mathcal{F}_n(X, R)$. -/
theorem ker_truncLtFreeAlgebra (R X : Type*) [CommSemiring R] [Finite X] (n : ℕ) :
    LinearMap.ker (truncLtFreeAlgebra R X n) =
      (filtration (ι := X) (R := R) n).restrictScalars R := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_filtration]
  refine ⟨fun hf w hw ↦ ?_, fun hf ↦ FreeAlgebra.ext_coeff fun w ↦ ?_⟩
  · have hc := congrArg (FreeAlgebra.coeff (R := R) w) hf
    rwa [coeff_truncLtFreeAlgebra, map_zero, ite_eq_left hw] at hc
  · rw [map_zero, coeff_truncLtFreeAlgebra]
    split_ifs with hw
    · exact hf w hw
    · rfl

/-- Over a commutative ring $R$ and a finite alphabet $X$, polynomial truncation $\tau_{< n}$
induces a canonical $R$-linear equivalence $R\langle\langle X \rangle\rangle / \mathcal{F}_n(X, R)
\simeq_R \mathrm{im}(\tau_{< n})$. -/
def quotientFiltrationEquivRangeTruncLt (R X : Type*) [CommRing R] [Finite X] (n : ℕ) :
    (WordSeries X R ⧸ (filtration (ι := X) (R := R) n).restrictScalars R) ≃ₗ[R]
      LinearMap.range (truncLtFreeAlgebra R X n) :=
  (Submodule.quotEquivOfEq _ _ (ker_truncLtFreeAlgebra R X n).symm).trans
    (truncLtFreeAlgebra R X n).quotKerEquivRange

@[simp, grind =] theorem quotientFiltrationEquivRangeTruncLt_mk {R X : Type*} [CommRing R]
    [Finite X] (n : ℕ) (f : WordSeries X R) :
    (quotientFiltrationEquivRangeTruncLt R X n (Submodule.Quotient.mk f) : FreeAlgebra R X) =
      truncLtFreeAlgebra R X n f := rfl

end FinSupportAndTruncations
section Map
variable {ι R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Coefficient pushforward $\varphi_* : R\langle\langle \iota \rangle\rangle \to
S\langle\langle \iota \rangle\rangle$ induced coefficientwise by a semiring homomorphism
$\varphi : R \to S$. -/
def map (φ : R →+* S) : WordSeries ι R →+* WordSeries ι S where
  toFun f := mk fun w ↦ φ (coeff w f)
  map_one' := by classical ext w; simp [apply_ite φ]
  map_mul' f g := by ext w; simp [coeff_mul, map_sum, map_mul]
  map_zero' := by ext w; simp
  map_add' f g := by ext w; simp

theorem map_def (φ : R →+* S) (f : WordSeries ι R) :
    map φ f = mk fun w ↦ φ (coeff w f) := rfl

@[simp, grind =] theorem coeff_map (φ : R →+* S) (w : FreeMonoid ι) (f : WordSeries ι R) :
    coeff w (map φ f) = φ (coeff w f) := by rw [map_def, coeff_mk]

/-- Pushforward along the identity semiring homomorphism is the identity. -/
@[simp, grind =] theorem map_id :
    (map (RingHom.id R) : WordSeries ι R →+* WordSeries ι R) = RingHom.id _ := by ext f w; simp

/-- Functoriality $(\psi \circ \varphi)_* = \psi_* \circ \varphi_*$ of coefficient pushforward. -/
theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    (map (ψ.comp φ) : WordSeries ι R →+* WordSeries ι T) = (map ψ).comp (map φ) := by
  ext f w; simp

@[simp, grind =] theorem map_monomial (φ : R →+* S) (w : FreeMonoid ι) (r : R) :
    map φ (monomial w r : WordSeries ι R) = monomial w (φ r) := by
  classical ext u; simp [apply_ite φ]

/-- Coefficient pushforward maps constant series `C r` to `C (φ r)`. -/
@[simp, grind =] theorem map_C (φ : R →+* S) (r : R) :
    map φ (C r : WordSeries ι R) = C (φ r) := by classical ext w; simp [apply_ite φ]

/-- Coefficient pushforward preserves every single-letter series `X x`. -/
@[simp, grind =] theorem map_X (φ : R →+* S) (x : ι) :
    map φ (WordSeries.X x : WordSeries ι R) = WordSeries.X x := by
  classical ext w; simp [apply_ite φ]

/-- Coefficient pushforward commutes with `constantCoeff`. -/
@[simp, grind =] theorem constantCoeff_map (φ : R →+* S) (f : WordSeries ι R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := by
  rw [constantCoeff_apply, constantCoeff_apply, coeff_map]

end Map
section MapToWordSeries

/-- Coefficient pushforward along `algebraMap R S` intertwines `FreeAlgebra.toWordSeries` with the
canonical scalar extension `FreeAlgebra.lift R (FreeAlgebra.ι S)`. -/
theorem map_toWordSeries_algebra {R S X : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (p : FreeAlgebra R X) :
    map (algebraMap R S) (FreeAlgebra.toWordSeries R X p) =
      FreeAlgebra.toWordSeries S X (FreeAlgebra.lift R (FreeAlgebra.ι S) p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [(FreeAlgebra.toWordSeries R X).commutes, (FreeAlgebra.lift R (FreeAlgebra.ι S)).commutes,
      IsScalarTower.algebraMap_apply R S (FreeAlgebra S X),
      (FreeAlgebra.toWordSeries S X).commutes, algebraMap_eq_C, algebraMap_eq_C, map_C]
  | grade1 x => simp
  | mul a b ha hb | add a b ha hb => simp [map_mul, map_add, ha, hb]

/-- Coefficient pushforward `WordSeries.map φ` along any homomorphism $\varphi : R \to S$ of
commutative semirings intertwines `FreeAlgebra.toWordSeries`. -/
theorem map_toWordSeries {R S X : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : FreeAlgebra R X) :
    map φ (FreeAlgebra.toWordSeries R X p) =
      FreeAlgebra.toWordSeries S X
        (let _ : Algebra R S := φ.toAlgebra; FreeAlgebra.lift R (FreeAlgebra.ι S) p) := by
  let _ : Algebra R S := φ.toAlgebra
  exact map_toWordSeries_algebra p

end MapToWordSeries
end TauCeti.WordSeries

/-! ### 2. Finitely Supported Image Equivalence and Univariate Compatibility -/

namespace FreeAlgebra

section FinSupportEquiv

private lemma toWordSeries_sum_basisFreeMonoid {R X : Type*} [CommSemiring R]
    {f : WordSeries X R} {s : Finset (FreeMonoid X)}
    (hs : ∀ w, WordSeries.coeff w f ≠ 0 → w ∈ s) :
    toWordSeries R X (∑ w ∈ s, WordSeries.coeff w f • basisFreeMonoid R X w) = f := by
  ext w
  rw [coeff_toWordSeries, map_sum]
  simp only [map_smul, smul_eq_mul]
  by_cases hw : WordSeries.coeff w f = 0
  · rw [hw, Finset.sum_eq_zero fun u _ ↦ by
      by_cases hwu : u = w
      · subst hwu; simp [hw]
      · rw [coeff_basisFreeMonoid_of_ne hwu, mul_zero]]
  · rw [Finset.sum_eq_single w
      (fun u _ hu ↦ by rw [coeff_basisFreeMonoid_of_ne hu, mul_zero])
      (fun hnot ↦ (hnot (hs w hw)).elim), coeff_basisFreeMonoid_self, mul_one]

/-- The image of `FreeAlgebra.toWordSeries R X` is precisely the subalgebra
`WordSeries.finSupportSubalgebra R X` of finitely supported word series. -/
theorem range_toWordSeries (R X : Type*) [CommSemiring R] :
    (toWordSeries R X).range = WordSeries.finSupportSubalgebra R X := by
  ext f
  simp only [AlgHom.mem_range, WordSeries.mem_finSupportSubalgebra_iff]
  refine ⟨?_, fun hf ↦ ⟨∑ w ∈ hf.toFinset, WordSeries.coeff w f • basisFreeMonoid R X w,
    toWordSeries_sum_basisFreeMonoid fun w hw ↦ hf.mem_toFinset.mpr hw⟩⟩
  rintro ⟨p, rfl⟩
  refine (((basisFreeMonoid R X).repr p).support.finite_toSet).subset fun w hw ↦ ?_
  rw [Function.mem_support, coeff_toWordSeries, ← repr_basisFreeMonoid_apply] at hw
  exact Finsupp.mem_support_iff.mpr hw

/-- Canonical $R$-algebra isomorphism $R\langle X \rangle \simeq_R
R\langle\langle X \rangle\rangle_{\mathrm{fin}}$ between the free associative algebra and the
finitely supported formal word-series subalgebra, with explicit finite-sum inverse. -/
def toFinSupportAlgEquiv (R X : Type*) [CommSemiring R] :
    FreeAlgebra R X ≃ₐ[R] WordSeries.finSupportSubalgebra R X := by
  refine AlgEquiv.ofBijective
    ((toWordSeries R X).codRestrict (WordSeries.finSupportSubalgebra R X) fun p ↦ by
      rw [← range_toWordSeries]; exact ⟨p, rfl⟩)
    ⟨fun p q hpq ↦ toWordSeries_injective R X (congrArg Subtype.val hpq), fun ⟨f, hf⟩ ↦ ?_⟩
  rw [← range_toWordSeries] at hf; obtain ⟨p, rfl⟩ := hf; exact ⟨p, rfl⟩

@[simp, grind =] theorem toFinSupportAlgEquiv_apply_coe {R X : Type*} [CommSemiring R]
    (p : FreeAlgebra R X) :
    (toFinSupportAlgEquiv R X p : WordSeries X R) = toWordSeries R X p := rfl

@[simp, grind =] theorem toFinSupportAlgEquiv_symm_apply {R X : Type*} [CommSemiring R]
    (f : WordSeries.finSupportSubalgebra R X) :
    (toFinSupportAlgEquiv R X).symm f =
      ∑ w ∈ (WordSeries.mem_finSupportSubalgebra_iff.mp f.2).toFinset,
        WordSeries.coeff w (f : WordSeries X R) • basisFreeMonoid R X w := by
  refine toWordSeries_injective R X ?_
  rw [← toFinSupportAlgEquiv_apply_coe, (toFinSupportAlgEquiv R X).apply_symm_apply,
    toWordSeries_sum_basisFreeMonoid fun w hw ↦
      (WordSeries.mem_finSupportSubalgebra_iff.mp f.2).mem_toFinset.mpr hw]

end FinSupportEquiv
section UnivariateCompatibility

/-- Canonical $R$-algebra isomorphism $R\langle X \rangle \simeq_R R[T]$ on a singleton alphabet
$X$. -/
def algEquivPolynomial (R X : Type*) [CommSemiring R] [Unique X] :
    FreeAlgebra R X ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (FreeAlgebra.lift R fun _ ↦ Polynomial.X)
    (Polynomial.aeval (FreeAlgebra.ι R default))
    (Polynomial.algHom_ext (by simp))
    (FreeAlgebra.hom_ext (funext fun x ↦ by simp [Subsingleton.elim x default]))

theorem algEquivPolynomial_def (R X : Type*) [CommSemiring R] [Unique X] :
    (algEquivPolynomial R X).toAlgHom = FreeAlgebra.lift R fun _ ↦ Polynomial.X := rfl

@[simp, grind =] theorem algEquivPolynomial_ι {R X : Type*} [CommSemiring R] [Unique X]
    (x : X) :
    algEquivPolynomial R X (FreeAlgebra.ι R x) = Polynomial.X := by simp [algEquivPolynomial]

@[simp, grind =] theorem algEquivPolynomial_symm_apply {R X : Type*} [CommSemiring R]
    [Unique X] (p : Polynomial R) :
    (algEquivPolynomial R X).symm p = Polynomial.aeval (FreeAlgebra.ι R default) p := rfl

@[grind =] theorem algEquivPolynomial_symm_X {R X : Type*} [CommSemiring R] [Unique X] :
    (algEquivPolynomial R X).symm Polynomial.X = FreeAlgebra.ι R default := by simp

end UnivariateCompatibility
end FreeAlgebra

namespace TauCeti.WordSeries

section PowerSeriesAlgEquiv

/-- Canonical $R$-algebra isomorphism $R\llbracket T \rrbracket \simeq_R
R\langle\langle \iota \rangle\rangle$ on a singleton alphabet $\iota$, upgrading
`TauCeti.WordSeries.powerSeriesEquiv`. -/
def powerSeriesAlgEquiv (R ι : Type*) [CommSemiring R] [Unique ι] :
    PowerSeries R ≃ₐ[R] WordSeries ι R where
  __ := powerSeriesEquiv (ι := ι) (R := R)
  commutes' r := by
    change powerSeriesEquiv (algebraMap R (PowerSeries R) r) = algebraMap R (WordSeries ι R) r
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, powerSeriesEquiv_C,
      algebraMap_eq_C]

theorem powerSeriesAlgEquiv_def (R ι : Type*) [CommSemiring R] [Unique ι] :
    (powerSeriesAlgEquiv R ι).toRingEquiv = powerSeriesEquiv (ι := ι) (R := R) := rfl

@[simp, grind =] theorem coeff_powerSeriesAlgEquiv {R ι : Type*} [CommSemiring R] [Unique ι]
    (Φ : PowerSeries R) (w : FreeMonoid ι) :
    coeff w (powerSeriesAlgEquiv R ι Φ) = PowerSeries.coeff w.toList.length Φ :=
  coeff_powerSeriesEquiv Φ w

@[simp, grind =] theorem coeff_powerSeriesAlgEquiv_symm {R ι : Type*} [CommSemiring R]
    [Unique ι] (f : WordSeries ι R) (n : ℕ) :
    PowerSeries.coeff n ((powerSeriesAlgEquiv R ι).symm f) =
      coeff (FreeMonoid.ofList (List.replicate n default)) f :=
  coeff_powerSeriesEquiv_symm f n

@[simp, grind =] theorem powerSeriesAlgEquiv_C {R ι : Type*} [CommSemiring R] [Unique ι]
    (r : R) : powerSeriesAlgEquiv R ι (PowerSeries.C r) = C r := powerSeriesEquiv_C r

@[simp, grind =] theorem powerSeriesAlgEquiv_X {R ι : Type*} [CommSemiring R] [Unique ι] :
    powerSeriesAlgEquiv R ι PowerSeries.X = WordSeries.X default := powerSeriesEquiv_X

end PowerSeriesAlgEquiv
end TauCeti.WordSeries

namespace FreeAlgebra

section UnivariateBridge

/-- On a singleton alphabet $X$, `FreeAlgebra.toWordSeries R X` factors through
`FreeAlgebra.algEquivPolynomial R X`, the polynomial-to-power-series inclusion, and
`TauCeti.WordSeries.powerSeriesAlgEquiv R X`. -/
theorem toWordSeries_eq_comp_powerSeriesAlgEquiv (R X : Type*) [CommSemiring R] [Unique X] :
    toWordSeries R X =
      (WordSeries.powerSeriesAlgEquiv R X).toAlgHom.comp
        ((Polynomial.coeToPowerSeries.algHom R).comp (algEquivPolynomial R X).toAlgHom) := by
  ext x; simp [Subsingleton.elim x default]

/-- Pointwise singleton-alphabet compatibility between `FreeAlgebra.toWordSeries R X` and the
inclusion `Polynomial R → PowerSeries R`. -/
theorem toWordSeries_apply_eq_powerSeriesAlgEquiv {R X : Type*} [CommSemiring R] [Unique X]
    (p : FreeAlgebra R X) :
    toWordSeries R X p =
      WordSeries.powerSeriesAlgEquiv R X
        ((algEquivPolynomial R X p : Polynomial R) : PowerSeries R) := by
  simpa [PowerSeries.map_id] using
    AlgHom.congr_fun (toWordSeries_eq_comp_powerSeriesAlgEquiv R X) p

end UnivariateBridge
end FreeAlgebra

/-! ### 3. Continuous Power-Series Evaluation, Formal Exponential, and Formal Logarithm -/

namespace TauCeti.WordSeries

private lemma double_sum_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → M) (hzero : ∀ i j, n < i + j → F i j = 0) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, F p.1 p.2 := by
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.antidiagonal k, F p.1 p.2 =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + j = k then F i j else 0 := fun k hk ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub : ∑ i ∈ Finset.range (k + 1), F i (k - i) =
        ∑ i ∈ Finset.range (n + 1), if i ≤ k then F i (k - i) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i) (fun j _ hj ↦ ite_eq_right (by omega))
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim), ite_eq_left (by omega)]
    · rw [ite_eq_right hik, Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)]
  symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i + j ≤ n
  · rw [Finset.sum_eq_single (i + j) (fun k _ hk ↦ ite_eq_right (Ne.symm hk))
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)]; simp
  · rw [hzero i j (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)

section EvalPowerSeriesSemiring
variable {R ι : Type*} [CommSemiring R]

/-- Continuous univariate formal power-series evaluation homomorphism
$\mathrm{ev}_f : R\llbracket T \rrbracket \to R\langle\langle \iota \rangle\rangle$ at a word series
$f \in R\langle\langle \iota \rangle\rangle$ with vanishing constant term $\mathrm{const}(f) = 0$,
defined at each word $w \in \iota^*$ by $\sum_{k=0}^{|w|} a_k\,\mathrm{coeff}_w(f^k)$. -/
def evalPowerSeries {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    PowerSeries R →ₐ[R] WordSeries ι R where
  toFun Φ := mk fun w ↦
    ∑ k ∈ Finset.range (w.toList.length + 1), PowerSeries.coeff k Φ * coeff w (f ^ k)
  map_one' := by
    classical ext w; simp only [coeff_mk, PowerSeries.coeff_one, coeff_one]
    rw [Finset.sum_eq_single 0] <;> simp +contextual
  map_mul' Φ Θ := by
    ext w; set n := w.toList.length
    have hsum : ∀ Ψ : PowerSeries R, ∀ v : FreeMonoid ι, v.toList.length ≤ n →
        ∑ k ∈ Finset.range (v.toList.length + 1), PowerSeries.coeff k Ψ * coeff v (f ^ k) =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k Ψ * coeff v (f ^ k) := fun Ψ v hv ↦ by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [coeff_pow_eq_zero_of_length_lt hf (by omega), mul_zero]
    rw [coeff_mul, coeff_mk]
    have h1 : ∑ p ∈ Finset.mulAntidiagonal w,
        coeff p.1 (mk fun v ↦
          ∑ k ∈ Finset.range (v.toList.length + 1), PowerSeries.coeff k Φ * coeff v (f ^ k)) *
        coeff p.2 (mk fun v ↦
          ∑ k ∈ Finset.range (v.toList.length + 1), PowerSeries.coeff k Θ * coeff v (f ^ k)) =
      ∑ p ∈ Finset.mulAntidiagonal w,
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i Φ * coeff p.1 (f ^ i)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j Θ * coeff p.2 (f ^ j)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlen := congrArg (fun v : FreeMonoid ι ↦ v.toList.length)
        (Finset.mem_mulAntidiagonal.mp hp)
      simp only [FreeMonoid.toList_mul, List.length_append] at hlen
      simp only [coeff_mk]; rw [hsum Φ p.1 (by omega), hsum Θ p.2 (by omega)]
    rw [h1]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have h2 : ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.mulAntidiagonal w,
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff i Φ * coeff x.1 (f ^ i) * (PowerSeries.coeff j Θ * coeff x.2 (f ^ j)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff i Φ * PowerSeries.coeff j Θ * coeff w (f ^ (i + j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, coeff_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    rw [h2, double_sum_eq_sum_antidiagonal n _
      (fun i j hij ↦ by rw [coeff_pow_eq_zero_of_length_lt hf hij, mul_zero])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]
  map_zero' := by ext w; simp
  map_add' Φ Θ := by ext w; simp [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    classical ext w
    simp only [coeff_mk, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      PowerSeries.coeff_C, coeff_algebraMap]
    rw [Finset.sum_eq_single 0] <;> simp +contextual

theorem evalPowerSeries_def {f : WordSeries ι R} (hf : constantCoeff f = 0) (Φ : PowerSeries R) :
    evalPowerSeries hf Φ = mk fun w ↦
      ∑ k ∈ Finset.range (w.toList.length + 1), PowerSeries.coeff k Φ * coeff w (f ^ k) := rfl

/-- Word-coefficient formula for `evalPowerSeries`. -/
@[simp, grind =] theorem coeff_evalPowerSeries {f : WordSeries ι R} (hf : constantCoeff f = 0)
    (Φ : PowerSeries R) (w : FreeMonoid ι) :
    coeff w (evalPowerSeries hf Φ) =
      ∑ k ∈ Finset.range (w.toList.length + 1), PowerSeries.coeff k Φ * coeff w (f ^ k) := by
  rw [evalPowerSeries_def, coeff_mk]

/-- Continuous power-series evaluation maps constant series `PowerSeries.C r` to `C r`. -/
@[simp, grind =] theorem evalPowerSeries_C {f : WordSeries ι R} (hf : constantCoeff f = 0)
    (r : R) : evalPowerSeries hf (PowerSeries.C r) = C r := by
  have hc : (PowerSeries.C r : PowerSeries R) = algebraMap R (PowerSeries R) r := by
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [hc, (evalPowerSeries hf).commutes, algebraMap_eq_C]

/-- Continuous power-series evaluation sends the univariate indeterminate `PowerSeries.X` to $f$. -/
@[simp, grind =] theorem evalPowerSeries_X {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    evalPowerSeries hf PowerSeries.X = f := by
  ext w; rw [coeff_evalPowerSeries]
  rcases eq_or_ne w 1 with rfl | hw
  · rw [FreeMonoid.toList_one, List.length_nil, Finset.sum_range_one, PowerSeries.coeff_X,
      ite_eq_right zero_ne_one, zero_mul, ← constantCoeff_apply, hf]
  · have hpos : 0 < w.toList.length := List.length_pos_iff.mpr fun hnil ↦ hw (FreeMonoid.ext hnil)
    rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [PowerSeries.coeff_X, hk])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)]; simp

/-- Continuous power-series evaluation preserves the constant coefficient:
$\mathrm{const}(\mathrm{ev}_f(\Phi)) = \Phi(0)$. -/
@[simp, grind =] theorem constantCoeff_evalPowerSeries {f : WordSeries ι R}
    (hf : constantCoeff f = 0) (Φ : PowerSeries R) :
    constantCoeff (evalPowerSeries hf Φ) = PowerSeries.constantCoeff Φ := by
  rw [constantCoeff_apply, coeff_evalPowerSeries, FreeMonoid.toList_one, List.length_nil,
    Finset.sum_range_one, pow_zero, coeff_one, ite_eq_left rfl, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff]

end EvalPowerSeriesSemiring
section EvalPowerSeriesSubst
variable {R ι : Type*} [CommRing R]

/-- If $\Psi \in R\llbracket T \rrbracket$ has zero constant term, then $\mathrm{ev}_f(\Psi)$ also
has zero constant term, allowing iterated power-series evaluation. -/
theorem constantCoeff_evalPowerSeries_eq_zero {f : WordSeries ι R} (hf : constantCoeff f = 0)
    {Ψ : PowerSeries R} (hΨ : PowerSeries.constantCoeff Ψ = 0) :
    constantCoeff (evalPowerSeries hf Ψ) = 0 := by rw [constantCoeff_evalPowerSeries, hΨ]

/-- Formal composition law for continuous power-series evaluation: for every
$f \in R\langle\langle \iota \rangle\rangle$ with $\mathrm{const}(f) = 0$, every
$\Psi \in R\llbracket T \rrbracket$ with $\Psi(0) = 0$, and every
$\Phi \in R\llbracket T \rrbracket$, one has
$\mathrm{ev}_{\mathrm{ev}_f(\Psi)}(\Phi) = \mathrm{ev}_f(\Phi(\Psi(T)))$. -/
theorem evalPowerSeries_subst {f : WordSeries ι R} (hf : constantCoeff f = 0) {Ψ : PowerSeries R}
    (hΨ : PowerSeries.constantCoeff Ψ = 0) (Φ : PowerSeries R) :
    evalPowerSeries (constantCoeff_evalPowerSeries_eq_zero hf hΨ) Φ =
      evalPowerSeries hf (Φ.subst Ψ) := by
  ext w; set n := w.toList.length
  rw [coeff_evalPowerSeries, coeff_evalPowerSeries]
  have hΨ_sub : PowerSeries.HasSubst Ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hΨ
  have hpow_zero : ∀ m d : ℕ, m < d → PowerSeries.coeff m (Ψ ^ d) = 0 := fun m d hmd ↦
    (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hΨ) d)) m hmd
  have hsubst_coeff : ∀ m ≤ n, PowerSeries.coeff m (Φ.subst Ψ) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d Φ * PowerSeries.coeff m (Ψ ^ d) :=
    fun m hm ↦ by
      rw [PowerSeries.coeff_subst' hΨ_sub Φ m,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · simp [smul_eq_mul]
      · intro d hd
        rw [Function.mem_support, smul_eq_mul] at hd
        rw [Finset.coe_range, Set.mem_Iio]
        exact by_contra fun hge ↦ hd (by rw [hpow_zero m d (by omega), mul_zero])
  have hrhs : ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (Φ.subst Ψ) * coeff w (f ^ m) =
      ∑ m ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d Φ * PowerSeries.coeff m (Ψ ^ d) * coeff w (f ^ m) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [hsubst_coeff m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), Finset.sum_mul]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← map_pow (evalPowerSeries hf) Ψ d, coeff_evalPowerSeries, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

end EvalPowerSeriesSubst
section ExpAndLog
variable {R ι : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal word-series exponential $\exp(f) := \mathrm{ev}_f(\exp(T))$ over a commutative
$\mathbb{Q}$-algebra $R$ for any $f \in R\langle\langle \iota \rangle\rangle$ with
$\mathrm{const}(f) = 0$. -/
def exp {f : WordSeries ι R} (hf : constantCoeff f = 0) : WordSeries ι R :=
  evalPowerSeries hf (PowerSeries.exp R)

theorem exp_def {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    exp hf = evalPowerSeries hf (PowerSeries.exp R) := rfl

/-- Formal shifted word-series logarithm $\log(1 + f) := \mathrm{ev}_f(\log(1 + T))$ over a
commutative $\mathbb{Q}$-algebra $R$ for any $f \in R\langle\langle \iota \rangle\rangle$ with
$\mathrm{const}(f) = 0$. -/
def logOneAdd {f : WordSeries ι R} (hf : constantCoeff f = 0) : WordSeries ι R :=
  evalPowerSeries hf (PowerSeries.log R)

theorem logOneAdd_def {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    logOneAdd hf = evalPowerSeries hf (PowerSeries.log R) := rfl

/-- Explicit word-coefficient expansion
$\mathrm{coeff}_w(\exp(f)) = \sum_{k=0}^{|w|} \frac{1}{k!}\,\mathrm{coeff}_w(f^k)$. -/
theorem coeff_exp {f : WordSeries ι R} (hf : constantCoeff f = 0) (w : FreeMonoid ι) :
    coeff w (exp hf) =
      ∑ k ∈ Finset.range (w.toList.length + 1),
        algebraMap ℚ R (1 / k.factorial) * coeff w (f ^ k) := by simp [exp_def]

/-- Explicit word-coefficient expansion
$\mathrm{coeff}_w(\log(1 + f)) = \sum_{k=1}^{|w|} \frac{(-1)^{k-1}}{k}\,\mathrm{coeff}_w(f^k)$. -/
theorem coeff_logOneAdd {f : WordSeries ι R} (hf : constantCoeff f = 0) (w : FreeMonoid ι) :
    coeff w (logOneAdd hf) =
      ∑ k ∈ Finset.Icc 1 w.toList.length,
        algebraMap ℚ R ((-1 : ℚ) ^ (k - 1) / k) * coeff w (f ^ k) := by
  rw [logOneAdd_def, coeff_evalPowerSeries]
  have hr : Finset.range (w.toList.length + 1) = insert 0 (Finset.Icc 1 w.toList.length) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), PowerSeries.coeff_log, ite_eq_left rfl, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [PowerSeries.coeff_log, ite_eq_right (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  simp [pow_add]

/-- Constant coefficient $\mathrm{const}(\exp(f)) = 1$. -/
@[simp, grind =] theorem constantCoeff_exp {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    constantCoeff (exp hf) = 1 := by
  rw [exp_def, constantCoeff_evalPowerSeries, PowerSeries.constantCoeff_exp]

/-- Constant coefficient $\mathrm{const}(\log(1 + f)) = 0$. -/
@[simp, grind =] theorem constantCoeff_logOneAdd {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    constantCoeff (logOneAdd hf) = 0 := by
  rw [logOneAdd_def, constantCoeff_evalPowerSeries, PowerSeries.constantCoeff_log]

/-- Exponential-of-logarithm identity $\exp(\log(1 + f)) = 1 + f$ for every word series $f$ with
$\mathrm{const}(f) = 0$ over a commutative $\mathbb{Q}$-algebra. -/
@[simp, grind =] theorem exp_logOneAdd {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    exp (constantCoeff_logOneAdd hf) = 1 + f := by
  have heq : exp (constantCoeff_logOneAdd hf) =
      evalPowerSeries (constantCoeff_evalPowerSeries_eq_zero hf PowerSeries.constantCoeff_log)
        (PowerSeries.exp R) := rfl
  rw [heq, evalPowerSeries_subst hf PowerSeries.constantCoeff_log (PowerSeries.exp R),
    PowerSeries.subst_exp_log R, map_add, map_one, evalPowerSeries_X]

/-- For every word series $f$ with $\mathrm{const}(f) = 0$, the shifted exponential $\exp(f) - 1$
has vanishing constant coefficient. -/
theorem constantCoeff_exp_sub_one {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    constantCoeff (exp hf - 1) = 0 := by rw [map_sub, constantCoeff_exp, map_one, sub_self]

/-- Logarithm-of-exponential identity $\log(1 + (\exp(f) - 1)) = f$ for every word series $f$ with
$\mathrm{const}(f) = 0$ over a commutative $\mathbb{Q}$-algebra. -/
@[simp, grind =] theorem logOneAdd_exp_sub_one {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    logOneAdd (constantCoeff_exp_sub_one hf) = f := by
  have hΨ : PowerSeries.constantCoeff (PowerSeries.exp R - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  have hsub : evalPowerSeries hf (PowerSeries.exp R - 1) = exp hf - 1 := by
    rw [map_sub, map_one, exp_def]
  have heq : logOneAdd (constantCoeff_exp_sub_one hf) =
      evalPowerSeries (constantCoeff_evalPowerSeries_eq_zero hf hΨ) (PowerSeries.log R) := by
    simp only [logOneAdd_def, hsub]
  rw [heq, evalPowerSeries_subst hf hΨ (PowerSeries.log R), PowerSeries.subst_log_exp_sub_one R,
    evalPowerSeries_X]

variable (R ι) in
/-- Canonical bijection $\{f \in R\langle\langle \iota \rangle\rangle \mid \mathrm{const}(f) = 0\}
\simeq \{g \in R\langle\langle \iota \rangle\rangle \mid \mathrm{const}(g) = 1\}$ over a commutative
$\mathbb{Q}$-algebra $R$, given by $f \mapsto \exp(f)$ and $g \mapsto \log(1 + (g - 1))$. -/
def expEquiv :
    {f : WordSeries ι R // constantCoeff f = 0} ≃ {g : WordSeries ι R // constantCoeff g = 1} where
  toFun f := ⟨exp f.2, constantCoeff_exp f.2⟩
  invFun g := ⟨logOneAdd (by rw [map_sub, g.2, map_one, sub_self] : constantCoeff (g.1 - 1) = 0),
    constantCoeff_logOneAdd _⟩
  left_inv f := Subtype.ext (logOneAdd_exp_sub_one f.2)
  right_inv g := Subtype.ext (by simp [exp_logOneAdd])

@[simp, grind =] theorem expEquiv_apply_coe (f : {f : WordSeries ι R // constantCoeff f = 0}) :
    (expEquiv R ι f : WordSeries ι R) = exp f.2 := rfl

@[simp, grind =] theorem expEquiv_symm_apply_coe (g : {g : WordSeries ι R // constantCoeff g = 1}) :
    ((expEquiv R ι).symm g : WordSeries ι R) =
      logOneAdd (by rw [map_sub, g.2, map_one, sub_self] : constantCoeff (g.1 - 1) = 0) := rfl

/-- Commuting exponential addition law: if $f, g \in R\langle\langle \iota \rangle\rangle$ have zero
constant term and commute ($f g = g f$), then $\exp(f + g) = \exp(f)\,\exp(g)$. -/
theorem exp_add_of_commute {f g : WordSeries ι R} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (hfg : Commute f g) :
    exp (by simp [hf, hg] : constantCoeff (f + g) = 0) = exp hf * exp hg := by
  ext w; set n := w.toList.length
  have hpow : ∀ i j : ℕ, n < i + j → coeff w (f ^ i * g ^ j) = 0 := fun i j hij ↦
    coeff_mul_eq_zero_of_length_lt
      (fun _ hu ↦ coeff_pow_eq_zero_of_length_lt hf hu)
      (fun _ hv ↦ coeff_pow_eq_zero_of_length_lt hg hv) hij
  have hrat : ∀ p : ℕ × ℕ, ∀ k : ℕ, p.1 + p.2 = k →
      algebraMap ℚ R (1 / k.factorial) * (k.choose p.1 : R) =
        algebraMap ℚ R (1 / p.1.factorial) * algebraMap ℚ R (1 / p.2.factorial) := by
    intro p k hpk
    have hp1 : p.1 ≤ k := by omega
    have hp2 : p.2 = k - p.1 := by omega
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]; congr 1
    rw [hp2, Nat.choose_eq_factorial_div_factorial hp1,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hp1) (by positivity), Nat.cast_mul]
    have hf1 : (p.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((k - p.1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hrhs : coeff w (exp hf * exp hg) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (algebraMap ℚ R (1 / i.factorial) * algebraMap ℚ R (1 / j.factorial)) *
          coeff w (f ^ i * g ^ j) := by
    have hsum : ∀ {h : WordSeries ι R} (hh : constantCoeff h = 0) (v : FreeMonoid ι),
        v.toList.length ≤ n →
        coeff v (exp hh) =
          ∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (1 / i.factorial) * coeff v (h ^ i) :=
      fun hh v hv ↦ by
        rw [coeff_exp]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        rw [coeff_pow_eq_zero_of_length_lt hh (by omega), mul_zero]
    rw [coeff_mul]
    have h1 : ∑ p ∈ Finset.mulAntidiagonal w, coeff p.1 (exp hf) * coeff p.2 (exp hg) =
        ∑ p ∈ Finset.mulAntidiagonal w,
          (∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (1 / i.factorial) * coeff p.1 (f ^ i)) *
          (∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (1 / j.factorial) * coeff p.2 (g ^ j)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlen := congrArg (fun v : FreeMonoid ι ↦ v.toList.length)
        (Finset.mem_mulAntidiagonal.mp hp)
      simp only [FreeMonoid.toList_mul, List.length_append] at hlen
      rw [hsum hf p.1 (by omega), hsum hg p.2 (by omega)]
    rw [h1]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrhs, double_sum_eq_sum_antidiagonal n _
    (fun i j hij ↦ by rw [hpow i j hij, mul_zero]), coeff_exp]
  let coeffAdd : WordSeries ι R →+ R := ⟨⟨coeff w, coeff_zero w⟩, coeff_add w⟩
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfg.add_pow']
  change algebraMap ℚ R (1 / k.factorial) * coeffAdd _ = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_nsmul, nsmul_eq_mul, ← mul_assoc, hrat p k (Finset.mem_antidiagonal.mp hp)]
  rfl

end ExpAndLog
section TwoLetterObstruction

private lemma coeff_exp_X {R ι : Type*} [CommRing R] [Algebra ℚ R] (x : ι) (w : FreeMonoid ι) :
    coeff w (exp (constantCoeff_X x : constantCoeff (WordSeries.X x : WordSeries ι R) = 0)) =
      by classical exact if w = FreeMonoid.ofList (List.replicate w.toList.length x) then
        (algebraMap ℚ R (1 / w.toList.length.factorial)) else 0 := by
  classical
  have hpow : ∀ k : ℕ, (WordSeries.X x : WordSeries ι R) ^ k =
      monomial (FreeMonoid.ofList (List.replicate k x)) 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', ih,
        show (WordSeries.X x : WordSeries ι R) = monomial (FreeMonoid.of x) 1 by ext v; simp,
        monomial_mul_monomial, mul_one, ← FreeMonoid.ofList_cons, ← List.replicate_succ]
  rw [coeff_exp, Finset.sum_eq_single w.toList.length (fun k _ hk ↦ by
      rw [hpow, coeff_monomial, ite_eq_right, mul_zero]; intro hwk
      have hl := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) hwk
      simp at hl; exact hk hl.symm)
    (by simp), hpow, coeff_monomial]
  split_ifs <;> simp

/-- On the two-letter alphabet `Fin 2` over `ℚ`, the coefficient of $\exp(X_0 + X_1)$ at the
length-$2$ word $x_0 x_1$ equals $\frac{1}{2}$. -/
theorem coeff_exp_X_add_X_zero_one_rat :
    coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)
      (exp (by simp : constantCoeff (X (0 : Fin 2) + X 1 : WordSeries (Fin 2) ℚ) = 0)) = 1 / 2 := by
  rw [coeff_exp]
  have hlen : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).toList.length = 2 := rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hne : ∀ u : FreeMonoid (Fin 2), u.toList ≠ [0, 1] →
      FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠ u := fun u hu h ↦
    hu (congrArg FreeMonoid.toList h).symm
  have hX : ∀ i : Fin 2, (X i : WordSeries (Fin 2) ℚ) = monomial (FreeMonoid.of i) 1 := fun i ↦ by
    ext v; simp
  have hsq : (X (0 : Fin 2) + X 1 : WordSeries (Fin 2) ℚ) ^ 2 =
      monomial (FreeMonoid.of 0 * FreeMonoid.of 0) 1 +
      monomial (FreeMonoid.of 0 * FreeMonoid.of 1) 1 +
      monomial (FreeMonoid.of 1 * FreeMonoid.of 0) 1 +
      monomial (FreeMonoid.of 1 * FreeMonoid.of 1) 1 := by
    rw [sq, mul_add, add_mul, add_mul, hX 0, hX 1]; simp only [monomial_mul_monomial, mul_one]; abel
  simp only [pow_zero, pow_one, hsq, Algebra.algebraMap_self_apply, coeff_one, coeff_add, coeff_X,
    coeff_monomial, hne 1 (by simp), hne (FreeMonoid.of 0) (by simp),
    hne (FreeMonoid.of 1) (by simp), hne (FreeMonoid.of 0 * FreeMonoid.of 0) (by simp),
    hne (FreeMonoid.of 1 * FreeMonoid.of 0) (by simp),
    hne (FreeMonoid.of 1 * FreeMonoid.of 1) (by simp), ↓reduceIte]
  norm_num

/-- On the two-letter alphabet `Fin 2` over `ℚ`, the coefficient of $\exp(X_0)\,\exp(X_1)$ at the
length-$2$ word $x_0 x_1$ equals $1$. -/
theorem coeff_exp_X_mul_exp_X_zero_one_rat :
    coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)
      (exp (constantCoeff_X (0 : Fin 2)) * exp (constantCoeff_X (1 : Fin 2)) :
        WordSeries (Fin 2) ℚ) = 1 := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  have hlist : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).toList = [0, 1] := rfl
  rw [hlist, List.length_cons, List.length_singleton, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [List.take, List.drop, FreeMonoid.ofList_nil, FreeMonoid.ofList_cons, mul_one]
  rw [coeff_exp_X, coeff_exp_X, coeff_exp_X, coeff_exp_X, coeff_exp_X, coeff_exp_X]
  have hne : ∀ i : Fin 2, FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠
      FreeMonoid.ofList (List.replicate 2 i) := fun i h ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      (have hl := congrArg FreeMonoid.toList h; simp at hl)
  have hl2 : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).toList.length = 2 := rfl
  have hl1 : ∀ i : Fin 2, (FreeMonoid.of i).toList.length = 1 := fun _ ↦ rfl
  simp only [FreeMonoid.toList_one, List.length_nil, hl2, hl1, hne, List.replicate_zero,
    FreeMonoid.ofList_nil, List.replicate_one, FreeMonoid.ofList_singleton, ↓reduceIte,
    Algebra.algebraMap_self_apply]
  norm_num

/-- Baker-Campbell-Hausdorff noncommutativity obstruction on two letters over `ℚ`:
$\exp(X_0 + X_1) \ne \exp(X_0)\,\exp(X_1)$ in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$. -/
theorem exp_X_add_X_ne_mul_rat :
    exp (by simp : constantCoeff (X (0 : Fin 2) + X 1 : WordSeries (Fin 2) ℚ) = 0) ≠
      exp (constantCoeff_X (0 : Fin 2)) * exp (constantCoeff_X (1 : Fin 2)) := fun h ↦ by
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h
  rw [coeff_exp_X_add_X_zero_one_rat, coeff_exp_X_mul_exp_X_zero_one_rat] at hc
  norm_num at hc

end TwoLetterObstruction
end TauCeti.WordSeries

end
