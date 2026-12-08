module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-`k` Tensor Arrays, Kronecker Operations, Local Maps, and Flattenings

Coordinate-level `k`-th order tensor arrays (`PaperLib.TensorArray k R`) over a commutative semiring
`R`, equipped with Kronecker direct sum `kroneckerAdd`, Kronecker product `kroneckerMul`, leg
concatenation `tensorConstruct`, diagonal arrays `diagArray`, aligned partial direct sums
`partialDirectSum`, leg permutations `permuteLegs`, local matrix action `applyLocal`, restriction
`RestrictsTo`, local isomorphism `Isomorphic`, within-leg coordinate-permutation equivalence
`CoordPermEquiv`, and matrix flattenings (`flatteningMatrix`, `flatteningRank`).

## Main definitions

- `PaperLib.TensorArray`, `kroneckerAdd`, `kroneckerMul`, `tensorConstruct`, `diagArray`,
  `partialDirectSum`, `permuteLegs`, `applyLocal`, `RestrictsTo`, `Isomorphic`, `MutuallyRestricts`,
  `CoordPermEquiv`, `flatteningMatrix`, `flatteningRank`.

## Main results

- `PaperLib.TensorArray.kroneckerAdd_comm_coordPermEquiv`, `kroneckerAdd_assoc_coordPermEquiv`,
  `kroneckerMul_comm_coordPermEquiv`, `kroneckerMul_assoc_coordPermEquiv`,
  `kroneckerMul_kroneckerAdd_distrib`, `diagArray_one_kroneckerMul_coordPermEquiv`.
- `PaperLib.TensorArray.RestrictsTo.refl`, `trans`, `kroneckerAdd`, `kroneckerMul`.
- `PaperLib.TensorArray.flatteningRank_mono_of_restrictsTo`, `flatteningRank_kroneckerAdd`,
  `flatteningRank_kroneckerMul`, `flatteningRank_diagArray`.

## References

* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications, and extensions*,
  Bull. Amer. Math. Soc. 63 (2026), 199–331.
-/

public section

universe u

namespace PaperLib

open scoped Matrix Kronecker

/-- A `k`-th order *tensor array* over `R` consists of a positive dimension vector
`dims : Fin k → ℕ` together with an entry table `(∀ d : Fin k, Fin (dims d)) → R`. -/
structure TensorArray (k : ℕ) (R : Type u) where
  /-- Positive dimension along each leg `d : Fin k`. -/
  dims : Fin k → ℕ
  /-- Positivity of every leg dimension. -/
  dims_pos : ∀ d : Fin k, 0 < dims d
  /-- Coordinate entry table. -/
  entry : (∀ d : Fin k, Fin (dims d)) → R

namespace TensorArray

private theorem ifPos {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private theorem ifNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

private theorem difPos {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if h' : P then a h' else b h') = a h := by split_ifs; rfl

private theorem difNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if h' : P then a h' else b h') = b h := by split_ifs; rfl

section Basic

variable {k : ℕ} {R : Type u}

/-- Construct a `TensorArray` from explicit positive dimensions and entries. -/
@[expose] def ofDims (dims : Fin k → ℕ) (hpos : ∀ d, 0 < dims d)
    (entry : (∀ d : Fin k, Fin (dims d)) → R) : TensorArray k R := ⟨dims, hpos, entry⟩

/-- Support `{i | T.entry i ≠ 0}` of a tensor array. -/
@[expose] def support [Zero R] (T : TensorArray k R) : Set (∀ d : Fin k, Fin (T.dims d)) :=
  {i | T.entry i ≠ 0}

/-- A tensor array is *nonzero* if its support is nonempty. -/
@[expose] def IsNonzero [Zero R] (T : TensorArray k R) : Prop := T.support.Nonempty

theorem isNonzero_iff [Zero R] {T : TensorArray k R} : T.IsNonzero ↔ ∃ i, T.entry i ≠ 0 := Iff.rfl

theorem ext_entry {A B : TensorArray k R} (hdims : A.dims = B.dims)
    (hentry : ∀ j : ∀ d, Fin (A.dims d),
      A.entry j = B.entry fun d ↦ Fin.cast (congrFun hdims d) (j d)) : A = B := by
  rcases A with ⟨ad, ap, ae⟩; rcases B with ⟨bd, bp, be⟩
  dsimp only at hdims hentry; subst hdims
  exact congrArg (TensorArray.mk ad ap) (funext hentry)

/-- Zero array in prescribed positive ambient dimensions. -/
@[expose] def zeroOfDims [Zero R] (dims : Fin k → ℕ) (hpos : ∀ d, 0 < dims d) : TensorArray k R :=
  ⟨dims, hpos, fun _ ↦ 0⟩

/-- Entrywise scalar multiple of a tensor array. -/
@[expose] def smul [Mul R] (c : R) (T : TensorArray k R) : TensorArray k R :=
  ⟨T.dims, T.dims_pos, fun i ↦ c * T.entry i⟩

/-- Entrywise sum of two arrays sharing the same ambient dimension vector `dims`. -/
@[expose] def entrywiseAdd [Add R] {dims : Fin k → ℕ} (hpos : ∀ d, 0 < dims d)
    (f g : (∀ d : Fin k, Fin (dims d)) → R) : TensorArray k R :=
  ⟨dims, hpos, fun i ↦ f i + g i⟩

end Basic

/-! ### Kronecker Direct Sum, Kronecker Product, Construction, and Diagonal Arrays -/

section Operations

variable {k p q : ℕ} {R : Type u} [CommSemiring R]

/-- **Kronecker direct sum** `A ⊕_K B` of two `k`-th order tensor arrays: dimension `n_d + m_d` on
leg `d`, taking `A`'s entry when all indices lie in the left block, `B`'s entry when all indices lie
in the right block, and `0` otherwise. -/
@[expose] def kroneckerAdd (A B : TensorArray k R) : TensorArray k R where
  dims d := A.dims d + B.dims d
  dims_pos d := Nat.add_pos_left (A.dims_pos d) (B.dims d)
  entry u :=
    if hL : ∀ d : Fin k, (u d).1 < A.dims d then
      A.entry fun d ↦ ⟨(u d).1, hL d⟩
    else if hR : ∀ d : Fin k, A.dims d ≤ (u d).1 then
      B.entry fun d ↦ ⟨(u d).1 - A.dims d,
        Nat.sub_lt_left_of_lt_add (hR d) (u d).2⟩
    else 0

@[simp]
theorem kroneckerAdd_dims (A B : TensorArray k R) (d : Fin k) :
    (A.kroneckerAdd B).dims d = A.dims d + B.dims d := rfl

theorem kroneckerAdd_entry_left (A B : TensorArray k R) (i : ∀ d, Fin (A.dims d)) :
    (A.kroneckerAdd B).entry (fun d ↦ Fin.castAdd (B.dims d) (i d)) = A.entry i := by
  have hL : ∀ d : Fin k, (Fin.castAdd (B.dims d) (i d)).1 < A.dims d := fun d ↦ (i d).2
  dsimp only [kroneckerAdd]
  rw [difPos hL]; rfl

theorem kroneckerAdd_entry_right [NeZero k] (A B : TensorArray k R) (j : ∀ d, Fin (B.dims d)) :
    (A.kroneckerAdd B).entry (fun d ↦ Fin.natAdd (A.dims d) (j d)) = B.entry j := by
  have d₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hnotL : ¬ ∀ d : Fin k, (Fin.natAdd (A.dims d) (j d)).1 < A.dims d := by
    intro h; have := h d₀; simp at this
  have hR : ∀ d : Fin k, A.dims d ≤ (Fin.natAdd (A.dims d) (j d)).1 := fun d ↦ by simp
  dsimp only [kroneckerAdd]
  rw [difNeg hnotL, difPos hR]
  congr 1; funext d; ext; simp

theorem kroneckerAdd_entry_of_lt (A B : TensorArray k R) (u : ∀ d, Fin (A.dims d + B.dims d))
    (hL : ∀ d : Fin k, (u d).1 < A.dims d) :
    (A.kroneckerAdd B).entry u = A.entry fun d ↦ ⟨(u d).1, hL d⟩ := by
  dsimp only [kroneckerAdd]; exact difPos hL

theorem kroneckerAdd_entry_of_ge (A B : TensorArray k R) (u : ∀ d, Fin (A.dims d + B.dims d))
    (hnotL : ¬ ∀ d : Fin k, (u d).1 < A.dims d) (hR : ∀ d : Fin k, A.dims d ≤ (u d).1) :
    (A.kroneckerAdd B).entry u =
      B.entry fun d ↦ ⟨(u d).1 - A.dims d, Nat.sub_lt_left_of_lt_add (hR d) (u d).2⟩ := by
  dsimp only [kroneckerAdd]; rw [difNeg hnotL, difPos hR]

theorem kroneckerAdd_entry_of_mixed (A B : TensorArray k R) (u : ∀ d, Fin (A.dims d + B.dims d))
    (hnotL : ¬ ∀ d : Fin k, (u d).1 < A.dims d) (hnotR : ¬ ∀ d : Fin k, A.dims d ≤ (u d).1) :
    (A.kroneckerAdd B).entry u = 0 := by
  dsimp only [kroneckerAdd]; rw [difNeg hnotL, difNeg hnotR]

/-- **Kronecker product** `A ⊗_K B` of two `k`-th order tensor arrays: dimension `n_d * m_d` on
leg `d`, with entry `A_i * B_j` at paired coordinate `i_d * m_d + j_d` (`finProdFinEquiv`). -/
@[expose] def kroneckerMul (A B : TensorArray k R) : TensorArray k R where
  dims d := A.dims d * B.dims d
  dims_pos d := Nat.mul_pos (A.dims_pos d) (B.dims_pos d)
  entry u :=
    A.entry (fun d ↦ (finProdFinEquiv.symm (u d)).1) *
      B.entry (fun d ↦ (finProdFinEquiv.symm (u d)).2)

@[simp]
theorem kroneckerMul_dims (A B : TensorArray k R) (d : Fin k) :
    (A.kroneckerMul B).dims d = A.dims d * B.dims d := rfl

@[simp]
theorem kroneckerMul_entry_pair (A B : TensorArray k R)
    (i : ∀ d, Fin (A.dims d)) (j : ∀ d, Fin (B.dims d)) :
    (A.kroneckerMul B).entry (fun d ↦ finProdFinEquiv (i d, j d)) = A.entry i * B.entry j := by
  simp [kroneckerMul]

theorem kroneckerMul_entry (A B : TensorArray k R) (u : ∀ d, Fin (A.dims d * B.dims d)) :
    (A.kroneckerMul B).entry u =
      A.entry (fun d ↦ (finProdFinEquiv.symm (u d)).1) *
        B.entry (fun d ↦ (finProdFinEquiv.symm (u d)).2) := rfl

/-- **Tensor construction** `A ⊗_C B` concatenating `p` legs of `A` with `q` legs of `B`. -/
@[expose] def tensorConstruct (A : TensorArray p R) (B : TensorArray q R) :
    TensorArray (p + q) R where
  dims := Fin.append A.dims B.dims
  dims_pos := Fin.addCases (fun d ↦ by simpa using A.dims_pos d)
    (fun d ↦ by simpa using B.dims_pos d)
  entry u :=
    A.entry (fun d ↦ Fin.cast (Fin.append_left A.dims B.dims d) (u (Fin.castAdd q d))) *
      B.entry (fun d ↦ Fin.cast (Fin.append_right A.dims B.dims d) (u (Fin.natAdd p d)))

/-- Standard basis `1`-st order array `e_a^{(q)}` of dimension `q`. -/
@[expose] def basisVec1 (q : ℕ) (hq : 0 < q) (a : Fin q) : TensorArray 1 R where
  dims _ := q
  dims_pos _ := hq
  entry i := if i 0 = a then 1 else 0

/-- **Diagonal tensor array** `Id_k(q)` of order `k` and dimension `(q, ..., q)` (`q ≥ 1`):
`∑_{a=0}^{q-1} ⨂_{h=1}^k e_a^{(q)}`. -/
@[expose] def diagArray (k q : ℕ) (hq : 0 < q) : TensorArray k R where
  dims _ := q
  dims_pos _ := hq
  entry i := ∑ a : Fin q, ∏ h : Fin k, if i h = a then (1 : R) else 0

@[simp]
theorem diagArray_dims (k q : ℕ) (hq : 0 < q) (d : Fin k) :
    (diagArray (R := R) k q hq).dims d = q := rfl

theorem diagArray_entry (k q : ℕ) (hq : 0 < q) (i : Fin k → Fin q) :
    (diagArray (R := R) k q hq).entry i =
      ∑ a : Fin q, ∏ h : Fin k, if i h = a then (1 : R) else 0 := rfl

private theorem sum_prod_ite_eq [NeZero k] {q : ℕ} (i : Fin k → Fin q) :
    (∑ a : Fin q, ∏ h : Fin k, if i h = a then (1 : R) else 0) =
      if ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩ then 1 else 0 := by
  classical
  by_cases hall : ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩
  · rw [ifPos hall, Finset.sum_eq_single (i ⟨0, NeZero.pos k⟩)]
    · exact Finset.prod_eq_one fun h _ ↦ ifPos (hall h)
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos k⟩) (ifNeg (Ne.symm hb))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ifNeg hall]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = i ⟨0, NeZero.pos k⟩
    · subst hb; push Not at hall; obtain ⟨h₁, hh₁⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ h₁) (ifNeg hh₁)
    · exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos k⟩) (ifNeg (Ne.symm hb))

theorem diagArray_entry_eq_ite [NeZero k] {q : ℕ} (hq : 0 < q) (i : Fin k → Fin q) :
    (diagArray (R := R) k q hq).entry i =
      if ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩ then 1 else 0 :=
  sum_prod_ite_eq i

theorem diagArray_one_entry (k : ℕ) (i : Fin k → Fin 1) :
    (diagArray (R := R) k 1 Nat.one_pos).entry i = 1 := by
  dsimp [diagArray]
  rw [Fin.sum_univ_one]
  exact Finset.prod_eq_one fun h _ ↦ by rw [Fin.eq_zero (i h)]; simp

/-- Prefix-sum sector offset `∑_{t < h} n_t` for `partialDirectSum`. -/
@[expose] def sectorOffset {M : ℕ} (n : Fin M → ℕ) (h : Fin M) : ℕ :=
  ∑ t ∈ Finset.univ.filter (· < h), n t

@[simp] theorem sectorOffset_zero {M : ℕ} [NeZero M] (n : Fin M → ℕ) : sectorOffset n 0 = 0 := by
  dsimp [sectorOffset]
  exact Finset.sum_eq_zero fun t ht ↦ False.elim (Fin.not_lt_zero t (Finset.mem_filter.mp ht).2)

theorem sectorOffset_add_one {M : ℕ} (n : Fin M → ℕ) (h : Fin M) (hlt : h.1 + 1 < M) :
    sectorOffset n ⟨h.1 + 1, hlt⟩ = sectorOffset n h + n h := by
  dsimp [sectorOffset]
  have hfilt : Finset.univ.filter (· < (⟨h.1 + 1, hlt⟩ : Fin M)) =
      insert h (Finset.univ.filter (· < h)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
    exact ⟨fun hx ↦ if hxe : x.1 = h.1 then .inl (Fin.ext hxe) else .inr (by omega),
      by rintro (rfl | hx) <;> omega⟩
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

theorem sectorOffset_succ {M : ℕ} (n : Fin (M + 1) → ℕ) (h : Fin M) :
    sectorOffset n h.succ = n 0 + sectorOffset (fun i ↦ n i.succ) h := by
  dsimp [sectorOffset]
  have hfilt : Finset.univ.filter (· < h.succ) =
      insert (0 : Fin (M + 1)) ((Finset.univ.filter (· < h)).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.cases (by simp [Fin.succ_pos]) (fun y ↦ by simp [Fin.succ_lt_succ_iff,
      Fin.succ_ne_zero]) x
  rw [hfilt, Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_map]; rfl

theorem sectorOffset_add_le_of_lt {M : ℕ} (n : Fin M → ℕ) {a b : Fin M} (hab : a < b) :
    sectorOffset n a + n a ≤ sectorOffset n b := by
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxa
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hxa).2 hab⟩
  have hle := Finset.sum_le_sum_of_subset (f := n) hsub
  rw [Finset.sum_insert (by simp)] at hle; dsimp [sectorOffset]; omega

theorem sectorOffset_add_lt_sum {M : ℕ} {n : Fin M → ℕ} (h : Fin M) {i : ℕ} (hi : i < n h) :
    sectorOffset n h + i < ∑ t : Fin M, n t := by
  have h1 : (Finset.univ : Finset (Fin M)) =
      insert h (Finset.univ.filter (· < h) ∪ Finset.univ.filter (h < ·)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy x h with hlt | rfl | hgt
    · exact .inr (.inl hlt)
    · exact .inl rfl
    · exact .inr (.inr hgt)
  have hdisj : Disjoint (Finset.univ.filter (· < h)) (Finset.univ.filter (h < ·)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      lt_asymm (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hsplit : ∑ t : Fin M, n t =
      sectorOffset n h + n h + ∑ t ∈ Finset.univ.filter (h < ·), n t := by
    conv_lhs => rw [h1]
    rw [Finset.sum_insert (by simp), Finset.sum_union hdisj, sectorOffset]; omega
  omega

theorem eq_of_sectorOffset_overlap {M : ℕ} {n : Fin M → ℕ} {h₁ h₂ : Fin M} {i₁ i₂ : ℕ}
    (hi₁ : i₁ < n h₁) (hi₂ : i₂ < n h₂)
    (heq : sectorOffset n h₁ + i₁ = sectorOffset n h₂ + i₂) : h₁ = h₂ ∧ i₁ = i₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have := sectorOffset_add_le_of_lt n hlt; omega
  · exact ⟨rfl, by omega⟩
  · have := sectorOffset_add_le_of_lt n hgt; omega

/-- **Partial direct sum** `T_0 ⊞_{(u,v)} ⋯ ⊞_{(u,v)} T_{M-1}` in aligned coordinates on legs
`u ≠ v`, sharing common ambient dimensions `shared d` on all other legs `d ∉ {u, v}`. -/
@[expose] def partialDirectSum {M : ℕ} (hM : 0 < M) (u v : Fin k) (huv : u ≠ v)
    (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (nu nv : Fin M → ℕ) (hnu : ∀ h, 0 < nu h) (hnv : ∀ h, 0 < nv h)
    (blocks : ∀ h : Fin M,
      (∀ d : Fin k, Fin (if d = u then nu h else if d = v then nv h else shared d)) → R) :
    TensorArray k R where
  dims d :=
    if d = u then ∑ h : Fin M, nu h
    else if d = v then ∑ h : Fin M, nv h
    else shared d
  dims_pos d := by
    split_ifs
    · exact Finset.sum_pos (fun h _ ↦ hnu h) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    · exact Finset.sum_pos (fun h _ ↦ hnv h) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    · exact hshared d
  entry idx :=
    ∑ h : Fin M,
      if hsec : sectorOffset nu h ≤ (idx u).1 ∧ (idx u).1 < sectorOffset nu h + nu h ∧
          sectorOffset nv h ≤ (idx v).1 ∧ (idx v).1 < sectorOffset nv h + nv h then
        blocks h fun d ↦
          if hdu : d = u then
            Fin.cast (by simp [hdu])
              ⟨(idx u).1 - sectorOffset nu h, Nat.sub_lt_left_of_lt_add hsec.1 hsec.2.1⟩
          else if hdv : d = v then
            Fin.cast (by simp [hdv, huv.symm])
              ⟨(idx v).1 - sectorOffset nv h,
                Nat.sub_lt_left_of_lt_add hsec.2.2.1 hsec.2.2.2⟩
          else
            Fin.cast (by simp [hdu, hdv]) (idx d)
      else 0

@[simp] theorem partialDirectSum_dims {M : ℕ} (hM : 0 < M) (u v : Fin k) (huv : u ≠ v)
    (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (nu nv : Fin M → ℕ) (hnu : ∀ h, 0 < nu h) (hnv : ∀ h, 0 < nv h)
    (blocks : ∀ h : Fin M,
      (∀ d : Fin k, Fin (if d = u then nu h else if d = v then nv h else shared d)) → R)
    (d : Fin k) :
    (partialDirectSum hM u v huv shared hshared nu nv hnu hnv blocks).dims d =
      if d = u then ∑ h : Fin M, nu h else if d = v then ∑ h : Fin M, nv h else shared d := rfl

theorem partialDirectSum_entry {M : ℕ} (hM : 0 < M) (u v : Fin k) (huv : u ≠ v)
    (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (nu nv : Fin M → ℕ) (hnu : ∀ h, 0 < nu h) (hnv : ∀ h, 0 < nv h)
    (blocks : ∀ h : Fin M,
      (∀ d : Fin k, Fin (if d = u then nu h else if d = v then nv h else shared d)) → R)
    (idx : ∀ d : Fin k,
      Fin ((partialDirectSum hM u v huv shared hshared nu nv hnu hnv blocks).dims d)) :
    (partialDirectSum hM u v huv shared hshared nu nv hnu hnv blocks).entry idx =
      ∑ h : Fin M,
        if hsec : sectorOffset nu h ≤ (idx u).1 ∧ (idx u).1 < sectorOffset nu h + nu h ∧
            sectorOffset nv h ≤ (idx v).1 ∧ (idx v).1 < sectorOffset nv h + nv h then
          blocks h fun d ↦
            if hdu : d = u then
              Fin.cast (by simp [hdu])
                ⟨(idx u).1 - sectorOffset nu h, Nat.sub_lt_left_of_lt_add hsec.1 hsec.2.1⟩
            else if hdv : d = v then
              Fin.cast (by simp [hdv, huv.symm])
                ⟨(idx v).1 - sectorOffset nv h,
                  Nat.sub_lt_left_of_lt_add hsec.2.2.1 hsec.2.2.2⟩
            else Fin.cast (by rw [partialDirectSum_dims]; simp [hdu, hdv]) (idx d)
        else 0 := rfl

/-- **Permutation of tensor legs** `π T` (`(π T)_{j_1, ..., j_k} = T_{j_{π 1}, ..., j_{π k}}`),
with dimensions `dims (π⁻¹ d)` so old leg `d` becomes new leg `π d`. -/
@[expose] def permuteLegs (π : Equiv.Perm (Fin k)) (T : TensorArray k R) : TensorArray k R where
  dims d := T.dims (π.symm d)
  dims_pos d := T.dims_pos (π.symm d)
  entry j := T.entry fun d ↦ Fin.cast (by simp) (j (π d))

omit [CommSemiring R] in
@[simp] theorem permuteLegs_dims (π : Equiv.Perm (Fin k)) (T : TensorArray k R) (d : Fin k) :
    (T.permuteLegs π).dims d = T.dims (π.symm d) := rfl

omit [CommSemiring R] in
theorem permuteLegs_entry (π : Equiv.Perm (Fin k)) (T : TensorArray k R)
    (j : ∀ d : Fin k, Fin (T.dims (π.symm d))) :
    (T.permuteLegs π).entry j = T.entry fun d ↦ Fin.cast (by simp) (j (π d)) := rfl

end Operations

/-! ### Local Maps, Restriction, Isomorphism, and Coordinate-Permutation Equivalence -/

section Relations

variable {k : ℕ} {R : Type u} [CommSemiring R]

/-- Action `(L · T)_j = ∑_i T_i * ∏_d L_d j_d i_d` of a tuple of local matrices
`L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R` on `T`. -/
@[expose] def applyLocal (T : TensorArray k R) {m : Fin k → ℕ} (hm : ∀ d, 0 < m d)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R) : TensorArray k R where
  dims := m
  dims_pos := hm
  entry j := ∑ i : (∀ d : Fin k, Fin (T.dims d)), T.entry i * ∏ d : Fin k, L d (j d) (i d)

@[simp] theorem applyLocal_dims (T : TensorArray k R) {m : Fin k → ℕ} (hm : ∀ d, 0 < m d)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R) : (applyLocal T hm L).dims = m := rfl

theorem applyLocal_entry (T : TensorArray k R) {m : Fin k → ℕ} (hm : ∀ d, 0 < m d)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R) (j : ∀ d, Fin (m d)) :
    (applyLocal T hm L).entry j =
      ∑ i : (∀ d : Fin k, Fin (T.dims d)), T.entry i * ∏ d : Fin k, L d (j d) (i d) := rfl

theorem applyLocal_id (T : TensorArray k R) :
    applyLocal T T.dims_pos (fun d ↦ (1 : Matrix (Fin (T.dims d)) (Fin (T.dims d)) R)) = T := by
  cases T with | mk dims hpos entry =>
  simp only [applyLocal, mk.injEq, heq_eq_eq, true_and]; funext j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    obtain ⟨d, hd⟩ : ∃ d, j d ≠ i d := by
      by_contra hall; push Not at hall; exact hij (funext hall).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem applyLocal_comp (T : TensorArray k R) {m l : Fin k → ℕ}
    (hm : ∀ d, 0 < m d) (hl : ∀ d, 0 < l d)
    (M : ∀ d : Fin k, Matrix (Fin (l d)) (Fin (m d)) R)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R) :
    applyLocal (applyLocal T hm L) hl M = applyLocal T hl (fun d ↦ M d * L d) := by
  simp only [applyLocal, mk.injEq, heq_eq_eq, true_and]; funext r
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ d : Fin k, (M d * L d) (r d) (i d) =
      ∑ j : (∀ d : Fin k, Fin (m d)), ∏ d : Fin k, M d (r d) (j d) * L d (j d) (i d) := by
    simp only [Matrix.mul_apply]; rw [Fintype.prod_sum]
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib]; ring

/-- **Restriction** `S ≼ T`: `S = L · T` for some tuple of local matrices `L`. -/
@[expose] def RestrictsTo (S T : TensorArray k R) : Prop :=
  ∃ L : ∀ d : Fin k, Matrix (Fin (S.dims d)) (Fin (T.dims d)) R, applyLocal T S.dims_pos L = S

/-- **Local isomorphism** `S ≅ T`: `S` and `T` share dimensions and are related by invertible
local matrices (`LinearEquiv` / `Matrix` inverse pairs). -/
@[expose] def Isomorphic (S T : TensorArray k R) : Prop :=
  ∃ (L : ∀ d : Fin k, Matrix (Fin (S.dims d)) (Fin (T.dims d)) R)
    (Linv : ∀ d : Fin k, Matrix (Fin (T.dims d)) (Fin (S.dims d)) R),
    (∀ d, L d * Linv d = 1) ∧ (∀ d, Linv d * L d = 1) ∧ applyLocal T S.dims_pos L = S

/-- **Mutual restriction** `S ∼ T`: `S ≼ T` and `T ≼ S`. -/
@[expose] def MutuallyRestricts (S T : TensorArray k R) : Prop :=
  S.RestrictsTo T ∧ T.RestrictsTo S

/-- **Coordinate-permutation equivalence** `A ≡_perm B`: legwise coordinate bijections
`σ d : Fin (B.dims d) ≃ Fin (A.dims d)` identifying entries `B_i = A_{σ i}`. -/
@[expose] def CoordPermEquiv (A B : TensorArray k R) : Prop :=
  ∃ σ : ∀ d : Fin k, Fin (B.dims d) ≃ Fin (A.dims d),
    ∀ i : ∀ d, Fin (B.dims d), B.entry i = A.entry (fun d ↦ σ d (i d))

omit [CommSemiring R] in
theorem CoordPermEquiv.dims_eq {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    A.dims = B.dims := by
  obtain ⟨σ, _⟩ := h; funext d; simpa using Fintype.card_congr (σ d).symm

omit [CommSemiring R] in
/-- Equivalence between `CoordPermEquiv` and `A.dims = B.dims` plus within-leg permutations
`π : ∀ d, Equiv.Perm (Fin (A.dims d))`. -/
theorem coordPermEquiv_iff_dims_eq {A B : TensorArray k R} :
    A.CoordPermEquiv B ↔
      ∃ (hd : A.dims = B.dims) (π : ∀ d : Fin k, Equiv.Perm (Fin (A.dims d))),
        ∀ i : ∀ d, Fin (B.dims d),
          B.entry i = A.entry (fun d ↦ π d (Fin.cast (congrFun hd.symm d) (i d))) :=
  ⟨fun h ↦ by
    have hd := h.dims_eq; obtain ⟨σ, hσ⟩ := h
    exact ⟨hd, fun d ↦ (finCongr (congrFun hd d)).trans (σ d), fun i ↦ by rw [hσ i]; rfl⟩,
   fun ⟨hd, π, hπ⟩ ↦ ⟨fun d ↦ (finCongr (congrFun hd.symm d)).trans (π d), hπ⟩⟩

omit [CommSemiring R] in
@[refl] theorem CoordPermEquiv.refl (A : TensorArray k R) : A.CoordPermEquiv A :=
  ⟨fun _ ↦ Equiv.refl _, fun _ ↦ rfl⟩

omit [CommSemiring R] in
@[symm] theorem CoordPermEquiv.symm {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    B.CoordPermEquiv A := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨fun d ↦ (σ d).symm, fun i ↦ by simpa using (hσ (fun d ↦ (σ d).symm (i d))).symm⟩

omit [CommSemiring R] in
@[trans] theorem CoordPermEquiv.trans {A B C : TensorArray k R}
    (hAB : A.CoordPermEquiv B) (hBC : B.CoordPermEquiv C) : A.CoordPermEquiv C := by
  obtain ⟨σ₁, h₁⟩ := hAB; obtain ⟨σ₂, h₂⟩ := hBC
  exact ⟨fun d ↦ (σ₂ d).trans (σ₁ d), fun i ↦ (h₂ i).trans (h₁ _)⟩

theorem CoordPermEquiv.isNonzero_iff {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    A.IsNonzero ↔ B.IsNonzero := by
  obtain ⟨σ, hσ⟩ := h; rw [TensorArray.isNonzero_iff, TensorArray.isNonzero_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨fun d ↦ (σ d).symm (i d), by rw [hσ]; simpa using hi⟩
  · rintro ⟨j, hj⟩; exact ⟨fun d ↦ σ d (j d), by rwa [← hσ j]⟩

omit [CommSemiring R] in
private theorem coordPermEquiv_mk {dimsA dimsB : Fin k → ℕ}
    {hposA : ∀ d, 0 < dimsA d} {hposB : ∀ d, 0 < dimsB d}
    {entryA : (∀ d, Fin (dimsA d)) → R} {entryB : (∀ d, Fin (dimsB d)) → R}
    (σ : ∀ d : Fin k, Fin (dimsB d) ≃ Fin (dimsA d))
    (h : ∀ u : ∀ d, Fin (dimsB d), entryB u = entryA (fun d ↦ σ d (u d))) :
    CoordPermEquiv ⟨dimsA, hposA, entryA⟩ ⟨dimsB, hposB, entryB⟩ := ⟨σ, h⟩

omit [CommSemiring R] in
private theorem coordPermEquiv_id_mk {dims : Fin k → ℕ} {hposA hposB : ∀ d, 0 < dims d}
    {entryA entryB : (∀ d, Fin (dims d)) → R} (h : ∀ u, entryB u = entryA u) :
    CoordPermEquiv ⟨dims, hposA, entryA⟩ ⟨dims, hposB, entryB⟩ := ⟨fun _ ↦ Equiv.refl _, h⟩

private theorem restrictsTo_mk {dimsS dimsT : Fin k → ℕ}
    {hposS : ∀ d, 0 < dimsS d} {hposT : ∀ d, 0 < dimsT d}
    {entryS : (∀ d, Fin (dimsS d)) → R} {entryT : (∀ d, Fin (dimsT d)) → R}
    (L : ∀ d : Fin k, Matrix (Fin (dimsS d)) (Fin (dimsT d)) R)
    (h : ∀ u : ∀ d, Fin (dimsS d),
      (∑ i : ∀ d, Fin (dimsT d), entryT i * ∏ d : Fin k, L d (u d) (i d)) = entryS u) :
    RestrictsTo ⟨dimsS, hposS, entryS⟩ ⟨dimsT, hposT, entryT⟩ :=
  ⟨L, congrArg (TensorArray.mk dimsS hposS) (funext h)⟩

@[refl]
theorem RestrictsTo.refl (T : TensorArray k R) : T.RestrictsTo T := ⟨fun _ ↦ 1, applyLocal_id T⟩

@[trans]
theorem RestrictsTo.trans {A B C : TensorArray k R}
    (hAB : A.RestrictsTo B) (hBC : B.RestrictsTo C) : A.RestrictsTo C := by
  rcases A with ⟨adims, ahpos, aentry⟩; rcases B with ⟨bdims, bhpos, bentry⟩
  obtain ⟨L₁, h₁⟩ := hAB; obtain ⟨L₂, h₂⟩ := hBC; dsimp only at L₁ h₁ L₂ h₂
  have he₂ : bentry = (applyLocal C bhpos L₂).entry := by
    change TensorArray.mk bdims bhpos (applyLocal C bhpos L₂).entry =
      TensorArray.mk bdims bhpos bentry at h₂
    injection h₂ with _ h; exact h.symm
  subst he₂
  exact ⟨fun d ↦ L₁ d * L₂ d, (applyLocal_comp C bhpos ahpos L₁ L₂).symm.trans h₁⟩

theorem CoordPermEquiv.isomorphic {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    B.Isomorphic A := by
  obtain ⟨σ, hσ⟩ := h
  let L : ∀ d : Fin k, Matrix (Fin (B.dims d)) (Fin (A.dims d)) R :=
    fun d ↦ Matrix.of fun j i ↦ if σ d j = i then 1 else 0
  let Linv : ∀ d : Fin k, Matrix (Fin (A.dims d)) (Fin (B.dims d)) R :=
    fun d ↦ Matrix.of fun i j ↦ if σ d j = i then 1 else 0
  refine ⟨L, Linv, fun d ↦ ?_, fun d ↦ ?_, ?_⟩
  · ext j₁ j₂
    simp only [L, Linv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ d j₁)]
    · by_cases h12 : j₁ = j₂
      · subst h12; simp
      · simp [h12, (σ d).injective.ne (Ne.symm h12)]
    · intro i _ hi; simp [hi.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · ext i₁ i₂
    simp only [L, Linv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((σ d).symm i₁)]
    · by_cases h12 : i₁ = i₂
      · subst h12; simp
      · simp [h12]
    · intro j _ hj
      have hne : σ d j ≠ i₁ := fun heq ↦ hj ((σ d).eq_symm_apply.mpr heq); simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · cases B with | mk bdims bhpos bentry =>
    simp only [applyLocal, mk.injEq, heq_eq_eq, true_and]; funext j
    rw [Finset.sum_eq_single (fun d ↦ σ d (j d))]
    · have hj := hσ j; dsimp at hj; simp [L, hj]
    · intro i _ hij
      obtain ⟨d, hd⟩ : ∃ d, σ d (j d) ≠ i d := by
        by_contra hall; push Not at hall; exact hij (funext hall).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem Isomorphic.restrictsTo {A B : TensorArray k R} (h : A.Isomorphic B) : A.RestrictsTo B :=
  let ⟨L, _, _, _, hL⟩ := h; ⟨L, hL⟩

theorem Isomorphic.symm {A B : TensorArray k R} (h : A.Isomorphic B) : B.Isomorphic A := by
  rcases A with ⟨adims, ahpos, aentry⟩; rcases B with ⟨bdims, bhpos, bentry⟩
  obtain ⟨L, Linv, hLL, hLinvL, hEq⟩ := h; dsimp only at L Linv hLL hLinvL hEq
  have he : aentry = (applyLocal ⟨bdims, bhpos, bentry⟩ ahpos L).entry := by
    change TensorArray.mk adims ahpos (applyLocal ⟨bdims, bhpos, bentry⟩ ahpos L).entry =
      TensorArray.mk adims ahpos aentry at hEq
    injection hEq with _ h'; exact h'.symm
  subst he; refine ⟨Linv, L, hLinvL, hLL, ?_⟩
  let B₀ : TensorArray k R := ⟨bdims, bhpos, bentry⟩
  change (B₀.applyLocal ahpos L).applyLocal bhpos Linv = B₀
  rw [applyLocal_comp, show (fun d ↦ Linv d * L d) = fun d ↦ 1 from funext hLinvL, applyLocal_id]

theorem CoordPermEquiv.restrictsTo {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    A.RestrictsTo B :=
  h.symm.isomorphic.restrictsTo

/-! ### Semiring-Up-To-Permutation Identities and Compatibility -/

private theorem finSumFinEquiv_symm_inl {m n : ℕ} (x : Fin (m + n)) (hlt : x.1 < m) :
    finSumFinEquiv.symm x = Sum.inl ⟨x.1, hlt⟩ :=
  finSumFinEquiv.injective (by simp [Fin.castAdd])

private theorem finSumFinEquiv_symm_inr {m n : ℕ} (x : Fin (m + n)) (hge : m ≤ x.1) :
    finSumFinEquiv.symm x = Sum.inr ⟨x.1 - m, Nat.sub_lt_left_of_lt_add hge x.2⟩ :=
  finSumFinEquiv.injective (by ext; simp [Fin.natAdd]; omega)

theorem kroneckerAdd_coordPermEquiv {A₁ A₂ B₁ B₂ : TensorArray k R}
    (hA : A₁.CoordPermEquiv A₂) (hB : B₁.CoordPermEquiv B₂) :
    (A₁.kroneckerAdd B₁).CoordPermEquiv (A₂.kroneckerAdd B₂) := by
  obtain ⟨σA, hσA⟩ := hA; obtain ⟨σB, hσB⟩ := hB
  let τ : ∀ d : Fin k, Fin (A₂.dims d + B₂.dims d) ≃ Fin (A₁.dims d + B₁.dims d) :=
    fun d ↦ finSumFinEquiv.symm.trans ((Equiv.sumCongr (σA d) (σB d)).trans finSumFinEquiv)
  have hτ_left : ∀ d (u : Fin (A₂.dims d + B₂.dims d)) (hlt : u.1 < A₂.dims d),
      τ d u = Fin.castAdd (B₁.dims d) (σA d ⟨u.1, hlt⟩) := fun d u hlt ↦ by
    dsimp only [τ]; simp only [Equiv.trans_apply, finSumFinEquiv_symm_inl u hlt]; rfl
  have hτ_right : ∀ d (u : Fin (A₂.dims d + B₂.dims d)) (hge : A₂.dims d ≤ u.1),
      τ d u = Fin.natAdd (A₁.dims d)
        (σB d ⟨u.1 - A₂.dims d, Nat.sub_lt_left_of_lt_add hge u.2⟩) := fun d u hge ↦ by
    dsimp only [τ]; simp only [Equiv.trans_apply, finSumFinEquiv_symm_inr u hge]; rfl
  unfold kroneckerAdd; refine coordPermEquiv_mk τ fun u ↦ ?_
  by_cases hL₂ : ∀ d : Fin k, (u d).1 < A₂.dims d
  · have hL₁ : ∀ d : Fin k, (τ d (u d)).1 < A₁.dims d := fun d ↦ by
      rw [hτ_left d (u d) (hL₂ d)]; exact (σA d _).2
    rw [difPos hL₂, difPos hL₁, hσA]
    congr 1; funext d; ext; simp [hτ_left d (u d) (hL₂ d)]
  · rw [difNeg hL₂]
    have hnotL₁ : ¬ ∀ d : Fin k, (τ d (u d)).1 < A₁.dims d := fun hall ↦ hL₂ fun d ↦ by
      by_contra hnot
      have := hall d; rw [hτ_right d (u d) (Nat.not_lt.mp hnot)] at this; simp at this
    rw [difNeg hnotL₁]
    by_cases hR₂ : ∀ d : Fin k, A₂.dims d ≤ (u d).1
    · have hR₁ : ∀ d : Fin k, A₁.dims d ≤ (τ d (u d)).1 := fun d ↦ by
        rw [hτ_right d (u d) (hR₂ d)]; simp
      rw [difPos hR₂, difPos hR₁, hσB]
      congr 1; funext d; ext; simp [hτ_right d (u d) (hR₂ d)]
    · have hnotR₁ : ¬ ∀ d : Fin k, A₁.dims d ≤ (τ d (u d)).1 := fun hall ↦ hR₂ fun d ↦ by
        by_contra hnot
        have hlt : (u d).1 < A₂.dims d := Nat.lt_of_not_ge hnot
        have := hall d; rw [hτ_left d (u d) hlt] at this
        exact not_le_of_gt (σA d ⟨(u d).1, hlt⟩).2 this
      rw [difNeg hR₂, difNeg hnotR₁]

theorem kroneckerMul_coordPermEquiv {A₁ A₂ B₁ B₂ : TensorArray k R}
    (hA : A₁.CoordPermEquiv A₂) (hB : B₁.CoordPermEquiv B₂) :
    (A₁.kroneckerMul B₁).CoordPermEquiv (A₂.kroneckerMul B₂) := by
  obtain ⟨σA, hσA⟩ := hA; obtain ⟨σB, hσB⟩ := hB; unfold kroneckerMul
  refine coordPermEquiv_mk
    (fun d ↦ finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (σA d) (σB d)).trans finProdFinEquiv)) fun u ↦ ?_
  rw [hσA, hσB]
  refine congrArg₂ (· * ·) (congrArg _ (funext fun d ↦ ?_)) (congrArg _ (funext fun d ↦ ?_)) <;>
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd]

theorem kroneckerAdd_comm_coordPermEquiv [NeZero k] (A B : TensorArray k R) :
    (A.kroneckerAdd B).CoordPermEquiv (B.kroneckerAdd A) := by
  let τ : ∀ d : Fin k, Fin (B.dims d + A.dims d) ≃ Fin (A.dims d + B.dims d) :=
    fun d ↦ finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hτ_left : ∀ d (u : Fin (B.dims d + A.dims d)) (hlt : u.1 < B.dims d),
      τ d u = Fin.natAdd (A.dims d) ⟨u.1, hlt⟩ := fun d u hlt ↦ by
    dsimp only [τ]; simp only [Equiv.trans_apply, finSumFinEquiv_symm_inl u hlt]; rfl
  have hτ_right : ∀ d (u : Fin (B.dims d + A.dims d)) (hge : B.dims d ≤ u.1),
      τ d u = Fin.castAdd (B.dims d) ⟨u.1 - B.dims d, Nat.sub_lt_left_of_lt_add hge u.2⟩ :=
    fun d u hge ↦ by
      dsimp only [τ]; simp only [Equiv.trans_apply, finSumFinEquiv_symm_inr u hge]; rfl
  unfold kroneckerAdd; refine coordPermEquiv_mk τ fun u ↦ ?_
  have d₀ : Fin k := ⟨0, NeZero.pos k⟩
  by_cases hL : ∀ d : Fin k, (u d).1 < B.dims d
  · have hnotL' : ¬ ∀ d : Fin k, (τ d (u d)).1 < A.dims d := fun h ↦ by
      have := h d₀; rw [hτ_left d₀ (u d₀) (hL d₀)] at this; simp at this
    have hR' : ∀ d : Fin k, A.dims d ≤ (τ d (u d)).1 := fun d ↦ by
      rw [hτ_left d (u d) (hL d)]; simp
    rw [difPos hL, difNeg hnotL', difPos hR']
    congr 1; funext d; ext; simp [hτ_left d (u d) (hL d)]
  · rw [difNeg hL]
    by_cases hR : ∀ d : Fin k, B.dims d ≤ (u d).1
    · have hL' : ∀ d : Fin k, (τ d (u d)).1 < A.dims d := fun d ↦ by
        rw [hτ_right d (u d) (hR d)]; exact Nat.sub_lt_left_of_lt_add (hR d) (u d).2
      rw [difPos hR, difPos hL']; congr 1; funext d; ext; simp [hτ_right d (u d) (hR d)]
    · have hnotL' : ¬ ∀ d : Fin k, (τ d (u d)).1 < A.dims d := fun hall ↦ hR fun d ↦ by
        by_contra hnot
        have := hall d; rw [hτ_left d (u d) (Nat.lt_of_not_ge hnot)] at this; simp at this
      have hnotR' : ¬ ∀ d : Fin k, A.dims d ≤ (τ d (u d)).1 := fun hall ↦ hL fun d ↦ by
        by_contra hnot
        have hge := Nat.not_lt.mp hnot; have := hall d; rw [hτ_right d (u d) hge] at this
        exact not_le_of_gt (Nat.sub_lt_left_of_lt_add hge (u d).2) this
      rw [difNeg hR, difNeg hnotL', difNeg hnotR']

theorem kroneckerAdd_assoc_coordPermEquiv [NeZero k] (A B C : TensorArray k R) :
    ((A.kroneckerAdd B).kroneckerAdd C).CoordPermEquiv (A.kroneckerAdd (B.kroneckerAdd C)) := by
  let σ : ∀ d : Fin k,
      Fin (A.dims d + (B.dims d + C.dims d)) ≃ Fin ((A.dims d + B.dims d) + C.dims d) :=
    fun d ↦ finCongr (Nat.add_assoc _ _ _).symm
  unfold kroneckerAdd; refine coordPermEquiv_mk σ fun u ↦ ?_
  have d₀ : Fin k := ⟨0, NeZero.pos k⟩
  simp only [σ, finCongr_apply, Fin.val_cast]
  by_cases hA : ∀ d : Fin k, (u d).1 < A.dims d
  · rw [difPos hA, difPos fun d ↦ lt_trans (hA d) (Nat.lt_add_of_pos_right (B.dims_pos d)),
      difPos hA]
  · rw [difNeg hA]
    by_cases hgeA : ∀ d : Fin k, A.dims d ≤ (u d).1
    · rw [difPos hgeA]
      by_cases hAB : ∀ d : Fin k, (u d).1 < A.dims d + B.dims d
      · rw [difPos fun d ↦ Nat.sub_lt_left_of_lt_add (hgeA d) (hAB d), difPos hAB, difNeg hA,
          difPos hgeA]
      · rw [difNeg hAB]
        by_cases hgeAB : ∀ d : Fin k, A.dims d + B.dims d ≤ (u d).1
        · rw [difNeg fun hall ↦ by have := hall d₀; have := hgeAB d₀; omega,
            difPos fun d ↦ by have := hgeAB d; omega, difPos hgeAB]
          congr 1; funext d; ext; dsimp; omega
        · rw [difNeg fun hall ↦ hAB fun d ↦ by have := hall d; have := hgeA d; omega,
            difNeg fun hall ↦ hgeAB fun d ↦ by have := hall d; have := hgeA d; omega,
            difNeg hgeAB]
    · rw [difNeg hgeA]
      by_cases hAB : ∀ d : Fin k, (u d).1 < A.dims d + B.dims d
      · rw [difPos hAB, difNeg hA, difNeg hgeA]
      · rw [difNeg hAB, difNeg fun hall ↦ hgeA fun d ↦ by have := hall d; omega]

theorem kroneckerMul_comm_coordPermEquiv (A B : TensorArray k R) :
    (A.kroneckerMul B).CoordPermEquiv (B.kroneckerMul A) := by
  unfold kroneckerMul
  refine coordPermEquiv_mk
    (fun d ↦ finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)) fun u ↦ ?_
  rw [mul_comm]
  refine congrArg₂ (· * ·) (congrArg _ (funext fun d ↦ ?_)) (congrArg _ (funext fun d ↦ ?_)) <;>
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]

theorem kroneckerMul_assoc_coordPermEquiv (A B C : TensorArray k R) :
    ((A.kroneckerMul B).kroneckerMul C).CoordPermEquiv (A.kroneckerMul (B.kroneckerMul C)) := by
  unfold kroneckerMul; dsimp only
  refine coordPermEquiv_mk
    (fun d ↦ finProdFinEquiv.symm.trans ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongrLeft fun _ ↦ finProdFinEquiv).trans finProdFinEquiv)))) fun u ↦ ?_
  rw [mul_assoc]
  refine congrArg₂ (· * ·) (congrArg _ (funext fun d ↦ ?_))
    (congrArg₂ (· * ·) (congrArg _ (funext fun d ↦ ?_)) (congrArg _ (funext fun d ↦ ?_))) <;>
    (dsimp only [Equiv.trans_apply, Equiv.prodCongrRight, Equiv.prodCongrLeft, Equiv.prodAssoc,
       Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; simp only [Equiv.symm_apply_apply])

theorem kroneckerMul_kroneckerAdd_distrib [NeZero k] (A B C : TensorArray k R) :
    (A.kroneckerMul (B.kroneckerAdd C)).CoordPermEquiv
      ((A.kroneckerMul B).kroneckerAdd (A.kroneckerMul C)) := by
  let σ : ∀ d : Fin k,
      Fin (A.dims d * B.dims d + A.dims d * C.dims d) ≃ Fin (A.dims d * (B.dims d + C.dims d)) :=
    fun d ↦ finSumFinEquiv.symm.trans
      ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).symm.trans
          ((Equiv.prodCongrRight fun _ ↦ finSumFinEquiv).trans finProdFinEquiv)))
  have hσ_left : ∀ d (v : Fin (A.dims d * B.dims d + A.dims d * C.dims d))
      (hlt : v.1 < A.dims d * B.dims d), finProdFinEquiv.symm (σ d v) =
        ((finProdFinEquiv.symm ⟨v.1, hlt⟩).1,
         Fin.castAdd (C.dims d) (finProdFinEquiv.symm ⟨v.1, hlt⟩).2) := fun d v hlt ↦ by
    dsimp only [σ]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_inl v hlt]; rfl
  have hσ_right : ∀ d (v : Fin (A.dims d * B.dims d + A.dims d * C.dims d))
      (hge : A.dims d * B.dims d ≤ v.1), finProdFinEquiv.symm (σ d v) =
        ((finProdFinEquiv.symm ⟨v.1 - A.dims d * B.dims d,
          Nat.sub_lt_left_of_lt_add hge v.2⟩).1, Fin.natAdd (B.dims d)
          (finProdFinEquiv.symm ⟨v.1 - A.dims d * B.dims d,
            Nat.sub_lt_left_of_lt_add hge v.2⟩).2) := fun d v hge ↦ by
    dsimp only [σ]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_inr v hge]; rfl
  unfold kroneckerMul kroneckerAdd; dsimp only; refine coordPermEquiv_mk σ fun u ↦ ?_; dsimp only
  have d₀ : Fin k := ⟨0, NeZero.pos k⟩
  by_cases hL : ∀ d : Fin k, (u d).1 < A.dims d * B.dims d
  · rw [difPos hL,
      difPos fun d ↦ by rw [hσ_left d (u d) (hL d)]; exact (finProdFinEquiv.symm _).2.2]
    congr 1 <;> (congr 1; funext d; ext; simp [hσ_left d (u d) (hL d)])
  · rw [difNeg hL]
    by_cases hR : ∀ d : Fin k, A.dims d * B.dims d ≤ (u d).1
    · rw [difPos hR, difNeg fun hall ↦ by
          have := hall d₀; rw [hσ_right d₀ (u d₀) (hR d₀)] at this; simp at this,
        difPos fun d ↦ by rw [hσ_right d (u d) (hR d)]; simp]
      congr 1 <;> (congr 1; funext d; ext; simp [hσ_right d (u d) (hR d)])
    · rw [difNeg hR, difNeg fun hall ↦ hL fun d ↦ by
          by_contra hge; have := hall d; rw [hσ_right d (u d) (Nat.not_lt.mp hge)] at this
          simp at this,
        difNeg fun hall ↦ hR fun d ↦ by
          by_contra hlt; have hlt' := Nat.lt_of_not_ge hlt
          have := hall d; rw [hσ_left d (u d) hlt'] at this
          exact not_le_of_gt (finProdFinEquiv.symm ⟨(u d).1, hlt'⟩).2.2 this, mul_zero]

theorem diagArray_one_kroneckerMul_coordPermEquiv (A : TensorArray k R) :
    ((diagArray (R := R) k 1 Nat.one_pos).kroneckerMul A).CoordPermEquiv A := by
  rcases A with ⟨adims, ahpos, aentry⟩
  unfold diagArray kroneckerMul; dsimp only
  refine coordPermEquiv_mk
    (fun d ↦ (Equiv.uniqueProd (Fin (adims d)) (Fin 1)).symm.trans finProdFinEquiv) fun i ↦ ?_
  dsimp only
  have hone : ∀ u : Fin k → Fin 1,
      (∑ a : Fin 1, ∏ h : Fin k, if u h = a then (1 : R) else 0) = 1 := fun u ↦ by
    rw [Fin.sum_univ_one]
    exact Finset.prod_eq_one fun h _ ↦ by rw [Fin.eq_zero (u h)]; simp
  rw [hone, one_mul]
  congr 1; funext d; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

theorem diagArray_add_coordPermEquiv [NeZero k] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((diagArray (R := R) k p hp).kroneckerAdd (diagArray k q hq)).CoordPermEquiv
      (diagArray k (p + q) (Nat.add_pos_left hp q)) := by
  unfold diagArray kroneckerAdd; dsimp only
  refine coordPermEquiv_id_mk fun i ↦ ?_
  rw [sum_prod_ite_eq]
  by_cases hL : ∀ d : Fin k, (i d).1 < p
  · rw [difPos hL, sum_prod_ite_eq]
    by_cases hall : ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩
    · have hallL : ∀ h : Fin k,
          (⟨(i h).1, hL h⟩ : Fin p) = ⟨(i ⟨0, NeZero.pos k⟩).1, hL _⟩ :=
        fun h ↦ Fin.ext (congrArg (Fin.val : Fin (p + q) → ℕ) (hall h))
      rw [ifPos hall, ifPos hallL]
    · have hnotL : ¬ ∀ h : Fin k,
          (⟨(i h).1, hL h⟩ : Fin p) = ⟨(i ⟨0, NeZero.pos k⟩).1, hL _⟩ :=
        fun hall' ↦ hall fun h ↦ Fin.ext (congrArg (Fin.val : Fin p → ℕ) (hall' h))
      rw [ifNeg hall, ifNeg hnotL]
  · rw [difNeg hL]
    by_cases hR : ∀ d : Fin k, p ≤ (i d).1
    · rw [difPos hR, sum_prod_ite_eq]
      by_cases hall : ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩
      · have hallR : ∀ h : Fin k,
            (⟨(i h).1 - p, Nat.sub_lt_left_of_lt_add (hR h) (i h).2⟩ : Fin q) =
              ⟨(i ⟨0, NeZero.pos k⟩).1 - p, Nat.sub_lt_left_of_lt_add (hR _) (i _).2⟩ :=
          fun h ↦ Fin.ext (congrArg (fun x : Fin (p + q) ↦ x.1 - p) (hall h))
        rw [ifPos hall, ifPos hallR]
      · have hnotR : ¬ ∀ h : Fin k,
            (⟨(i h).1 - p, Nat.sub_lt_left_of_lt_add (hR h) (i h).2⟩ : Fin q) =
              ⟨(i ⟨0, NeZero.pos k⟩).1 - p, Nat.sub_lt_left_of_lt_add (hR _) (i _).2⟩ := by
          intro hall'; apply hall; intro h; ext
          have h1 : (i h).1 - p = (i ⟨0, NeZero.pos k⟩).1 - p :=
            congrArg (Fin.val : Fin q → ℕ) (hall' h)
          have := hR h; have := hR ⟨0, NeZero.pos k⟩; omega
        rw [ifNeg hall, ifNeg hnotR]
    · rw [difNeg hR, ifNeg]
      intro hall
      by_cases hp0 : (i ⟨0, NeZero.pos k⟩).1 < p
      · exact hL fun d ↦ by rw [hall d]; exact hp0
      · exact hR fun d ↦ by rw [hall d]; exact Nat.not_lt.mp hp0

theorem diagArray_mul_coordPermEquiv [NeZero k] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((diagArray (R := R) k p hp).kroneckerMul (diagArray k q hq)).CoordPermEquiv
      (diagArray k (p * q) (Nat.mul_pos hp hq)) := by
  unfold diagArray kroneckerMul; dsimp only
  refine coordPermEquiv_id_mk fun i ↦ ?_
  rw [sum_prod_ite_eq, sum_prod_ite_eq, sum_prod_ite_eq]
  by_cases hall : ∀ h : Fin k, i h = i ⟨0, NeZero.pos k⟩
  · have h1 : ∀ h : Fin k,
        (finProdFinEquiv.symm (i h)).1 = (finProdFinEquiv.symm (i ⟨0, NeZero.pos k⟩)).1 :=
      fun h ↦ by rw [hall h]
    have h2 : ∀ h : Fin k,
        (finProdFinEquiv.symm (i h)).2 = (finProdFinEquiv.symm (i ⟨0, NeZero.pos k⟩)).2 :=
      fun h ↦ by rw [hall h]
    rw [ifPos hall, ifPos h1, ifPos h2, one_mul]
  · rw [ifNeg hall]
    by_cases h1 : ∀ h : Fin k,
        (finProdFinEquiv.symm (i h)).1 = (finProdFinEquiv.symm (i ⟨0, NeZero.pos k⟩)).1
    · have hnot2 : ¬ ∀ h : Fin k,
          (finProdFinEquiv.symm (i h)).2 = (finProdFinEquiv.symm (i ⟨0, NeZero.pos k⟩)).2 :=
        fun h2 ↦ hall fun h ↦ finProdFinEquiv.symm.injective (Prod.ext (h1 h) (h2 h))
      rw [ifPos h1, ifNeg hnot2, mul_zero]
    · rw [ifNeg h1, zero_mul]

theorem kroneckerAdd_isNonzero_left {A B : TensorArray k R}
    (hA : A.IsNonzero) : (A.kroneckerAdd B).IsNonzero := by
  rw [isNonzero_iff] at hA ⊢
  obtain ⟨i, hi⟩ := hA
  exact ⟨fun d ↦ Fin.castAdd (B.dims d) (i d), by rwa [kroneckerAdd_entry_left]⟩

theorem kroneckerMul_isNonzero [NoZeroDivisors R] {A B : TensorArray k R}
    (hA : A.IsNonzero) (hB : B.IsNonzero) : (A.kroneckerMul B).IsNonzero := by
  rw [isNonzero_iff] at hA hB ⊢
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  exact ⟨fun d ↦ finProdFinEquiv (i d, j d), by
    rw [kroneckerMul_entry_pair]; exact mul_ne_zero hi hj⟩

theorem diagArray_isNonzero [Nontrivial R] [NeZero k] {q : ℕ} (hq : 0 < q) :
    (diagArray (R := R) k q hq).IsNonzero := by
  unfold diagArray IsNonzero support
  refine ⟨fun _ ↦ ⟨0, hq⟩, ?_⟩
  change (∑ a : Fin q, ∏ h : Fin k, if (⟨0, hq⟩ : Fin q) = a then (1 : R) else 0) ≠ 0
  rw [sum_prod_ite_eq (i := fun _ : Fin k ↦ ⟨0, hq⟩), ifPos (fun _ ↦ rfl)]
  exact one_ne_zero

theorem RestrictsTo.kroneckerAdd_left (A B : TensorArray k R) :
    A.RestrictsTo (A.kroneckerAdd B) := by
  rcases A with ⟨ad, ap, ae⟩
  rcases B with ⟨bd, bp, be⟩
  let L : ∀ d : Fin k, Matrix (Fin (ad d)) (Fin (ad d + bd d)) R :=
    fun d ↦ Matrix.of fun j i ↦ if i = Fin.castAdd (bd d) j then 1 else 0
  unfold TensorArray.kroneckerAdd; dsimp only
  refine restrictsTo_mk L fun j ↦ ?_
  rw [Finset.sum_eq_single (fun d ↦ Fin.castAdd (bd d) (j d))]
  · simp only [L, Matrix.of_apply, ↓reduceIte, Fin.val_castAdd, Finset.prod_const_one, mul_one]
    rw [difPos (fun d ↦ (j d).2)]
  · intro i _ hij
    have hex : ∃ d, i d ≠ Fin.castAdd (bd d) (j d) := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    obtain ⟨d, hd⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem RestrictsTo.kroneckerAdd [NeZero k] {A₁ A₂ B₁ B₂ : TensorArray k R}
    (hA : A₁.RestrictsTo A₂) (hB : B₁.RestrictsTo B₂) :
    (A₁.kroneckerAdd B₁).RestrictsTo (A₂.kroneckerAdd B₂) := by
  rcases A₁ with ⟨a1d, a1p, a1e⟩; rcases A₂ with ⟨a2d, a2p, a2e⟩
  rcases B₁ with ⟨b1d, b1p, b1e⟩; rcases B₂ with ⟨b2d, b2p, b2e⟩
  obtain ⟨LA, hLA⟩ := hA
  obtain ⟨LB, hLB⟩ := hB
  dsimp only at LA LB
  let L : ∀ d : Fin k, Matrix (Fin (a1d d + b1d d)) (Fin (a2d d + b2d d)) R :=
    fun d ↦ Matrix.of fun j i ↦
      match finSumFinEquiv.symm j, finSumFinEquiv.symm i with
      | .inl jA, .inl iA => LA d jA iA
      | .inr jB, .inr iB => LB d jB iB
      | _, _ => 0
  unfold TensorArray.kroneckerAdd; dsimp only
  refine restrictsTo_mk L fun u ↦ ?_
  have d₀ : Fin k := ⟨0, NeZero.pos k⟩
  by_cases huL : ∀ d : Fin k, (u d).1 < a1d d
  · rw [difPos huL]
    let embA : (∀ d, Fin (a2d d)) ↪ (∀ d, Fin (a2d d + b2d d)) :=
      ⟨fun iA d ↦ Fin.castAdd (b2d d) (iA d), fun i₁ i₂ h ↦ funext fun d ↦
        Fin.castAdd_injective _ _ (congrFun h d)⟩
    have hvanish : ∀ i : (∀ d, Fin (a2d d + b2d d)),
        i ∉ Finset.univ.map embA →
        (if hL : ∀ d, (i d).1 < a2d d then a2e fun d ↦ ⟨(i d).1, hL d⟩
         else if hR : ∀ d, a2d d ≤ (i d).1 then
           b2e fun d ↦ ⟨(i d).1 - a2d d, Nat.sub_lt_left_of_lt_add (hR d) (i d).2⟩
         else 0) * ∏ d : Fin k, L d (u d) (i d) = 0 := by
      intro i hi
      have hex : ∃ d : Fin k, ¬ (i d).1 < a2d d := by
        by_contra hall; push Not at hall
        exact hi (Finset.mem_map.mpr ⟨fun d ↦ ⟨(i d).1, hall d⟩, Finset.mem_univ _,
          funext fun d ↦ Fin.ext rfl⟩)
      obtain ⟨d, hd⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
      have hud := finSumFinEquiv_symm_inl (u d) (huL d)
      have hiB := finSumFinEquiv_symm_inr (i d) (Nat.not_lt.mp hd)
      simp [L, hud, hiB]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embA))
      (fun i _ hi ↦ hvanish i hi), Finset.sum_map]
    have hLA_entry : (∑ iA : ∀ d, Fin (a2d d),
        a2e iA * ∏ d : Fin k, LA d ⟨(u d).1, huL d⟩ (iA d)) =
        a1e (fun d ↦ ⟨(u d).1, huL d⟩) := by
      change TensorArray.mk a1d a1p _ = TensorArray.mk a1d a1p a1e at hLA
      injection hLA with _ h; exact congrFun h _
    rw [← hLA_entry]
    refine Finset.sum_congr rfl fun iA _ ↦ ?_
    have hL_emb : ∀ d : Fin k, (embA iA d).1 < a2d d := fun d ↦ (iA d).2
    rw [difPos hL_emb]
    congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
    have hud := finSumFinEquiv_symm_inl (u d) (huL d)
    have hembA : finSumFinEquiv.symm (embA iA d) = Sum.inl (iA d) :=
      finSumFinEquiv.injective (by simp [embA, Fin.castAdd])
    simp [L, hud, hembA]
  · rw [difNeg huL]
    by_cases huR : ∀ d : Fin k, a1d d ≤ (u d).1
    · rw [difPos huR]
      let embB : (∀ d, Fin (b2d d)) ↪ (∀ d, Fin (a2d d + b2d d)) :=
        ⟨fun iB d ↦ Fin.natAdd (a2d d) (iB d), fun i₁ i₂ h ↦ funext fun d ↦
          Fin.natAdd_injective _ _ (congrFun h d)⟩
      have hvanish : ∀ i : (∀ d, Fin (a2d d + b2d d)),
          i ∉ Finset.univ.map embB →
          (if hL : ∀ d, (i d).1 < a2d d then a2e fun d ↦ ⟨(i d).1, hL d⟩
           else if hR : ∀ d, a2d d ≤ (i d).1 then
             b2e fun d ↦ ⟨(i d).1 - a2d d, Nat.sub_lt_left_of_lt_add (hR d) (i d).2⟩
           else 0) * ∏ d : Fin k, L d (u d) (i d) = 0 := by
        intro i hi
        have hex : ∃ d : Fin k, (i d).1 < a2d d := by
          by_contra hall; push Not at hall
          exact hi (Finset.mem_map.mpr ⟨fun d ↦ ⟨(i d).1 - a2d d,
            Nat.sub_lt_left_of_lt_add (hall d) (i d).2⟩, Finset.mem_univ _,
            funext fun d ↦ Fin.ext (by
              have hval := Fin.val_natAdd (a2d d) ⟨(i d).1 - a2d d,
                Nat.sub_lt_left_of_lt_add (hall d) (i d).2⟩
              change (Fin.natAdd (a2d d) _).1 = (i d).1
              rw [hval]; dsimp; have := hall d; omega)⟩)
        obtain ⟨d, hd⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
        have hud := finSumFinEquiv_symm_inr (u d) (huR d)
        have hid := finSumFinEquiv_symm_inl (i d) hd
        simp [L, hud, hid]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embB))
        (fun i _ hi ↦ hvanish i hi), Finset.sum_map]
      have hLB_entry : (∑ iB : ∀ d, Fin (b2d d),
          b2e iB * ∏ d : Fin k,
            LB d ⟨(u d).1 - a1d d, Nat.sub_lt_left_of_lt_add (huR d) (u d).2⟩ (iB d)) =
          b1e (fun d ↦ ⟨(u d).1 - a1d d, Nat.sub_lt_left_of_lt_add (huR d) (u d).2⟩) := by
        change TensorArray.mk b1d b1p _ = TensorArray.mk b1d b1p b1e at hLB
        injection hLB with _ h; exact congrFun h _
      rw [← hLB_entry]
      refine Finset.sum_congr rfl fun iB _ ↦ ?_
      have hembB_val : ∀ d : Fin k, (embB iB d).1 = a2d d + (iB d).1 :=
        fun d ↦ Fin.val_natAdd (a2d d) (iB d)
      have hnotL_emb : ¬ ∀ d : Fin k, (embB iB d).1 < a2d d := by
        intro h; have := h d₀; rw [hembB_val d₀] at this; omega
      have hR_emb : ∀ d : Fin k, a2d d ≤ (embB iB d).1 := fun d ↦ by
        rw [hembB_val d]; omega
      rw [difNeg hnotL_emb, difPos hR_emb]
      have hb2_eq : (b2e fun d ↦ ⟨(embB iB d).1 - a2d d,
          Nat.sub_lt_left_of_lt_add (hR_emb d) (embB iB d).2⟩) = b2e iB := by
        congr 1; funext d; ext
        simp only [hembB_val d, add_tsub_cancel_left]
      rw [hb2_eq]
      congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
      have hud := finSumFinEquiv_symm_inr (u d) (huR d)
      have hembB : finSumFinEquiv.symm (embB iB d) = Sum.inr (iB d) :=
        finSumFinEquiv.injective (by simp [embB, Fin.natAdd])
      simp [L, hud, hembB]
    · rw [difNeg huR]
      push Not at huL huR
      obtain ⟨d₁, hd₁⟩ := huL
      obtain ⟨d₂, hd₂⟩ := huR
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : (i d₁).1 < a2d d₁
      · rw [Finset.prod_eq_zero (Finset.mem_univ d₁), mul_zero]
        have hud1 := finSumFinEquiv_symm_inr (u d₁) hd₁
        have hid1 := finSumFinEquiv_symm_inl (i d₁) hi1
        simp [L, hud1, hid1]
      · by_cases hi2 : (i d₂).1 < a2d d₂
        · rw [difNeg (fun h ↦ hi1 (h d₁)), difNeg (fun h ↦ not_le_of_gt hi2 (h d₂)), zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ d₂), mul_zero]
          have hud2 := finSumFinEquiv_symm_inl (u d₂) hd₂
          have hid2 := finSumFinEquiv_symm_inr (i d₂) (Nat.not_lt.mp hi2)
          simp [L, hud2, hid2]

theorem RestrictsTo.kroneckerMul {A₁ A₂ B₁ B₂ : TensorArray k R}
    (hA : A₁.RestrictsTo A₂) (hB : B₁.RestrictsTo B₂) :
    (A₁.kroneckerMul B₁).RestrictsTo (A₂.kroneckerMul B₂) := by
  rcases A₁ with ⟨a1d, a1p, a1e⟩; rcases A₂ with ⟨a2d, a2p, a2e⟩
  rcases B₁ with ⟨b1d, b1p, b1e⟩; rcases B₂ with ⟨b2d, b2p, b2e⟩
  obtain ⟨LA, hLA⟩ := hA
  obtain ⟨LB, hLB⟩ := hB
  dsimp only at LA LB
  let L : ∀ d : Fin k, Matrix (Fin (a1d d * b1d d)) (Fin (a2d d * b2d d)) R :=
    fun d ↦ Matrix.of fun j i ↦
      LA d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1 *
        LB d (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2
  unfold TensorArray.kroneckerMul; dsimp only
  refine restrictsTo_mk L fun u ↦ ?_
  let pairEquiv : ((∀ d, Fin (a2d d)) × (∀ d, Fin (b2d d))) ≃
      (∀ d, Fin (a2d d * b2d d)) :=
    { toFun := fun p d ↦ finProdFinEquiv (p.1 d, p.2 d)
      invFun := fun i ↦ (fun d ↦ (finProdFinEquiv.symm (i d)).1,
        fun d ↦ (finProdFinEquiv.symm (i d)).2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun d ↦ by simp) (funext fun d ↦ by simp)
      right_inv := fun i ↦ funext fun d ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← Equiv.sum_comp pairEquiv]
  have hLA_u : (∑ iA : ∀ d, Fin (a2d d),
      a2e iA * ∏ d : Fin k, LA d (finProdFinEquiv.symm (u d)).1 (iA d)) =
      a1e (fun d ↦ (finProdFinEquiv.symm (u d)).1) := by
    change TensorArray.mk a1d a1p _ = TensorArray.mk a1d a1p a1e at hLA
    injection hLA with _ h; exact congrFun h _
  have hLB_u : (∑ iB : ∀ d, Fin (b2d d),
      b2e iB * ∏ d : Fin k, LB d (finProdFinEquiv.symm (u d)).2 (iB d)) =
      b1e (fun d ↦ (finProdFinEquiv.symm (u d)).2) := by
    change TensorArray.mk b1d b1p _ = TensorArray.mk b1d b1p b1e at hLB
    injection hLB with _ h; exact congrFun h _
  rw [← hLA_u, ← hLB_u, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun iA _ ↦ Finset.sum_congr rfl fun iB _ ↦ ?_
  simp only [pairEquiv, L, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Matrix.of_apply,
    Finset.prod_mul_distrib]
  ring

end Relations

/-! ### Matrix Flattenings and Flattening Rank -/

section Flattening

variable {k : ℕ}

/-- Row index type of the matrix flattening across `U : Set (Fin k)`. -/
abbrev FlatteningRow (U : Set (Fin k)) (dims : Fin k → ℕ) : Type :=
  ∀ d : {d : Fin k // d ∈ U}, Fin (dims d.1)

/-- Column index type of the matrix flattening across `U : Set (Fin k)`. -/
abbrev FlatteningCol (U : Set (Fin k)) (dims : Fin k → ℕ) : Type :=
  ∀ d : {d : Fin k // d ∉ U}, Fin (dims d.1)

/-- Combine row and column indices across `U` into a full tensor coordinate tuple. -/
@[expose] def joinFlatteningIdx (U : Set (Fin k)) [DecidablePred (· ∈ U)] {dims : Fin k → ℕ}
    (r : FlatteningRow U dims) (c : FlatteningCol U dims) (d : Fin k) : Fin (dims d) :=
  if hd : d ∈ U then r ⟨d, hd⟩ else c ⟨d, hd⟩

@[simp] theorem joinFlatteningIdx_of_mem (U : Set (Fin k)) [DecidablePred (· ∈ U)]
    {dims : Fin k → ℕ} (r : FlatteningRow U dims) (c : FlatteningCol U dims) {d : Fin k}
    (hd : d ∈ U) : joinFlatteningIdx U r c d = r ⟨d, hd⟩ := difPos hd

@[simp] theorem joinFlatteningIdx_of_notMem (U : Set (Fin k)) [DecidablePred (· ∈ U)]
    {dims : Fin k → ℕ} (r : FlatteningRow U dims) (c : FlatteningCol U dims) {d : Fin k}
    (hd : d ∉ U) : joinFlatteningIdx U r c d = c ⟨d, hd⟩ := difNeg hd

/-- Equivalence between `(FlatteningRow U dims) × (FlatteningCol U dims)` and
`∀ d : Fin k, Fin (dims d)`. -/
@[expose] def flatteningIdxEquiv (U : Set (Fin k)) [DecidablePred (· ∈ U)] (dims : Fin k → ℕ) :
    FlatteningRow U dims × FlatteningCol U dims ≃ (∀ d : Fin k, Fin (dims d)) where
  toFun p := joinFlatteningIdx U p.1 p.2
  invFun i := (fun d ↦ i d.1, fun d ↦ i d.1)
  left_inv p := by
    rcases p with ⟨r, c⟩
    exact Prod.ext (funext fun d ↦ by simp [joinFlatteningIdx, d.2])
      (funext fun d ↦ by simp [joinFlatteningIdx, d.2])
  right_inv i := by
    funext d
    by_cases hd : d ∈ U <;> simp [joinFlatteningIdx, hd]

/-- **Matrix flattening** of a tensor array `T` across `U : Set (Fin k)`. -/
@[expose] def flatteningMatrix {R : Type u} (U : Set (Fin k)) [DecidablePred (· ∈ U)]
    (T : TensorArray k R) :
    Matrix (FlatteningRow U T.dims) (FlatteningCol U T.dims) R :=
  Matrix.of fun r c ↦ T.entry (joinFlatteningIdx U r c)

@[simp] theorem flatteningMatrix_apply {R : Type u} (U : Set (Fin k)) [DecidablePred (· ∈ U)]
    (T : TensorArray k R) (r : FlatteningRow U T.dims) (c : FlatteningCol U T.dims) :
    T.flatteningMatrix U r c = T.entry (joinFlatteningIdx U r c) := rfl

/-- **Flattening rank** `FR_U(T)` over a field `F`: the matrix rank of `flatteningMatrix U T`. -/
@[expose] noncomputable def flatteningRank {F : Type*} [Field F] (U : Set (Fin k))
    (T : TensorArray k F) : ℕ := by
  classical
  exact (T.flatteningMatrix U).rank

theorem flatteningRank_eq_rank {F : Type*} [Field F] (U : Set (Fin k))
    [inst : DecidablePred (· ∈ U)] (T : TensorArray k F) :
    T.flatteningRank U = (T.flatteningMatrix U).rank := by
  have hsub : (fun x ↦ Classical.propDecidable (x ∈ U)) = inst := Subsingleton.elim _ _
  cases hsub
  rfl

theorem flatteningRank_eq_zero_of_not_isNonzero {F : Type*} [Field F] (U : Set (Fin k))
    {A : TensorArray k F} (hA : ¬ A.IsNonzero) : A.flatteningRank U = 0 := by
  classical
  have h0 : A.flatteningMatrix U = 0 := Matrix.ext fun r c ↦ by_contra fun hne ↦ hA ⟨_, hne⟩
  dsimp [flatteningRank]; rw [h0, Matrix.rank_zero]

/-- Local action factors the flattening matrix as `M_row * T.flatteningMatrix U * M_colᵀ`. -/
theorem flatteningMatrix_applyLocal {R : Type u} [CommSemiring R]
    (U : Set (Fin k)) [DecidablePred (· ∈ U)] (T : TensorArray k R)
    {m : Fin k → ℕ} (hm : ∀ d, 0 < m d)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R) :
    (applyLocal T hm L).flatteningMatrix U =
      (Matrix.of fun (r : FlatteningRow U m) (r' : FlatteningRow U T.dims) ↦
        ∏ d : {d : Fin k // d ∈ U}, L d.1 (r d) (r' d)) *
      T.flatteningMatrix U *
      (Matrix.of fun (c' : FlatteningCol U T.dims) (c : FlatteningCol U m) ↦
        ∏ d : {d : Fin k // d ∉ U}, L d.1 (c d) (c' d)) := by
  rcases T with ⟨tdims, thpos, tentry⟩
  dsimp only at L ⊢
  unfold applyLocal flatteningMatrix
  dsimp only
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [← (flatteningIdxEquiv U tdims).sum_comp, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
  have hsplit : ∏ d : Fin k, L d (joinFlatteningIdx U r c d) (joinFlatteningIdx U r' c' d) =
      (∏ d : {d : Fin k // d ∈ U}, L d.1 (r d) (r' d)) *
        (∏ d : {d : Fin k // d ∉ U}, L d.1 (c d) (c' d)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ U)]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∈ U)) (p := (· ∈ U)) (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun d _ ↦ by simp [joinFlatteningIdx, d.2]
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∉ U)) (p := (· ∉ U)) (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun d _ ↦ by simp [joinFlatteningIdx, d.2]
  dsimp [flatteningIdxEquiv]
  rw [hsplit]
  ring

/-- **Monotonicity of flattening rank under restriction**: `S ≼ T → FR_U(S) ≤ FR_U(T)`. -/
theorem flatteningRank_mono_of_restrictsTo {F : Type*} [Field F] (U : Set (Fin k))
    {S T : TensorArray k F} (hST : S.RestrictsTo T) : S.flatteningRank U ≤ T.flatteningRank U := by
  classical
  rcases S with ⟨sdims, shpos, sentry⟩; obtain ⟨L, hEq⟩ := hST
  rw [← hEq]; dsimp [flatteningRank]; rw [flatteningMatrix_applyLocal]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem CoordPermEquiv.flatteningRank_eq {F : Type*} [Field F] (U : Set (Fin k))
    {A B : TensorArray k F} (h : A.CoordPermEquiv B) : A.flatteningRank U = B.flatteningRank U :=
  le_antisymm (flatteningRank_mono_of_restrictsTo U h.restrictsTo)
    (flatteningRank_mono_of_restrictsTo U h.symm.restrictsTo)

/-- **Flattening rank of Kronecker direct sum**: when `U` is nonempty and proper (`U.Nonempty`,
`Uᶜ.Nonempty`), `FR_U(A ⊕_K B) = FR_U(A) + FR_U(B)`. -/
theorem flatteningRank_kroneckerAdd {F : Type*} [Field F] {U : Set (Fin k)}
    (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) (A B : TensorArray k F) :
    (A.kroneckerAdd B).flatteningRank U = A.flatteningRank U + B.flatteningRank U := by
  classical
  rcases A with ⟨ad, ap, ae⟩; rcases B with ⟨bd, bp, be⟩
  obtain ⟨u₀, hu₀⟩ := hU; obtain ⟨v₀, hv₀⟩ := hUc
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) u₀.2)⟩
  unfold flatteningRank flatteningMatrix kroneckerAdd; dsimp only
  set MA : Matrix (FlatteningRow U ad) (FlatteningCol U ad) F :=
    Matrix.of fun r c ↦ ae (joinFlatteningIdx U r c)
  set MB : Matrix (FlatteningRow U bd) (FlatteningCol U bd) F :=
    Matrix.of fun r c ↦ be (joinFlatteningIdx U r c)
  set MAB : Matrix (FlatteningRow U fun d ↦ ad d + bd d) (FlatteningCol U fun d ↦ ad d + bd d) F :=
    Matrix.of fun r c ↦
      if hL : ∀ d : Fin k, (joinFlatteningIdx U r c d).1 < ad d then
        ae fun d ↦ ⟨(joinFlatteningIdx U r c d).1, hL d⟩
      else if hR : ∀ d : Fin k, ad d ≤ (joinFlatteningIdx U r c d).1 then
        be fun d ↦ ⟨(joinFlatteningIdx U r c d).1 - ad d,
          Nat.sub_lt_left_of_lt_add (hR d) (joinFlatteningIdx U r c d).2⟩
      else 0
  let rowEmbA (rA : FlatteningRow U ad) : FlatteningRow U (fun d ↦ ad d + bd d) :=
    fun d ↦ Fin.castAdd (bd d.1) (rA d)
  let rowEmbB (rB : FlatteningRow U bd) : FlatteningRow U (fun d ↦ ad d + bd d) :=
    fun d ↦ Fin.natAdd (ad d.1) (rB d)
  let colEmbA (cA : FlatteningCol U ad) : FlatteningCol U (fun d ↦ ad d + bd d) :=
    fun d ↦ Fin.castAdd (bd d.1) (cA d)
  let colEmbB (cB : FlatteningCol U bd) : FlatteningCol U (fun d ↦ ad d + bd d) :=
    fun d ↦ Fin.natAdd (ad d.1) (cB d)
  have rowEmbA_inj : Function.Injective rowEmbA := fun _ _ h ↦
    funext fun d ↦ Fin.castAdd_injective _ _ (congrFun h d)
  have rowEmbB_inj : Function.Injective rowEmbB := fun _ _ h ↦
    funext fun d ↦ Fin.natAdd_injective _ _ (congrFun h d)
  have colEmbA_inj : Function.Injective colEmbA := fun _ _ h ↦
    funext fun d ↦ Fin.castAdd_injective _ _ (congrFun h d)
  have colEmbB_inj : Function.Injective colEmbB := fun _ _ h ↦
    funext fun d ↦ Fin.natAdd_injective _ _ (congrFun h d)
  let P_row : Matrix (FlatteningRow U ad ⊕ FlatteningRow U bd)
      (FlatteningRow U fun d ↦ ad d + bd d) F := Matrix.of fun s r ↦
    Sum.elim (fun rA ↦ if r = rowEmbA rA then 1 else 0)
      (fun rB ↦ if r = rowEmbB rB then 1 else 0) s
  let Q_row : Matrix (FlatteningRow U fun d ↦ ad d + bd d)
      (FlatteningRow U ad ⊕ FlatteningRow U bd) F := Matrix.of fun r s ↦
    Sum.elim (fun rA ↦ if r = rowEmbA rA then 1 else 0)
      (fun rB ↦ if r = rowEmbB rB then 1 else 0) s
  let P_col : Matrix (FlatteningCol U fun d ↦ ad d + bd d)
      (FlatteningCol U ad ⊕ FlatteningCol U bd) F := Matrix.of fun c t ↦
    Sum.elim (fun cA ↦ if c = colEmbA cA then 1 else 0)
      (fun cB ↦ if c = colEmbB cB then 1 else 0) t
  let Q_col : Matrix (FlatteningCol U ad ⊕ FlatteningCol U bd)
      (FlatteningCol U fun d ↦ ad d + bd d) F := Matrix.of fun t c ↦
    Sum.elim (fun cA ↦ if c = colEmbA cA then 1 else 0)
      (fun cB ↦ if c = colEmbB cB then 1 else 0) t
  have hdisj_row : ∀ rA rB, rowEmbA rA ≠ rowEmbB rB := fun rA rB heq ↦ by
    have := congrArg Fin.val (congrFun heq ⟨u₀, hu₀⟩)
    simp only [rowEmbA, rowEmbB, Fin.val_castAdd, Fin.val_natAdd] at this
    have := (rA ⟨u₀, hu₀⟩).2; omega
  have hdisj_col : ∀ cA cB, colEmbA cA ≠ colEmbB cB := fun cA cB heq ↦ by
    have := congrArg Fin.val (congrFun heq ⟨v₀, hv₀⟩)
    simp only [colEmbA, colEmbB, Fin.val_castAdd, Fin.val_natAdd] at this
    have := (cA ⟨v₀, hv₀⟩).2; omega
  have hMAB_AA : ∀ rA cA, MAB (rowEmbA rA) (colEmbA cA) = MA rA cA := fun rA cA ↦ by
    have hL : ∀ d : Fin k, (joinFlatteningIdx U (rowEmbA rA) (colEmbA cA) d).1 < ad d := fun d ↦ by
      by_cases hd : d ∈ U <;> simp [hd, rowEmbA, colEmbA]
    dsimp only [MAB, MA]; simp only [Matrix.of_apply]; rw [difPos hL]
    congr 1; funext d; ext; by_cases hd : d ∈ U <;> simp [hd, rowEmbA, colEmbA]
  have hMAB_BB : ∀ rB cB, MAB (rowEmbB rB) (colEmbB cB) = MB rB cB := fun rB cB ↦ by
    have hnotL : ¬ ∀ d : Fin k, (joinFlatteningIdx U (rowEmbB rB) (colEmbB cB) d).1 < ad d :=
      fun h ↦ by have := h u₀; simp [hu₀, rowEmbB] at this
    have hR : ∀ d : Fin k, ad d ≤ (joinFlatteningIdx U (rowEmbB rB) (colEmbB cB) d).1 := fun d ↦ by
      by_cases hd : d ∈ U <;> simp [hd, rowEmbB, colEmbB]
    dsimp only [MAB, MB]; simp only [Matrix.of_apply]; rw [difNeg hnotL, difPos hR]
    congr 1; funext d; ext; by_cases hd : d ∈ U <;> simp [hd, rowEmbB, colEmbB]
  have hblock_eq : P_row * MAB * P_col = Matrix.fromBlocks MA 0 0 MB := by
    ext (rA | rB) (cA | cB) <;>
      simp only [P_row, P_col, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · rw [Finset.sum_eq_single (colEmbA cA) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (rowEmbA rA) (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hMAB_AA]
    · rw [Finset.sum_eq_single (colEmbB cB) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (rowEmbA rA) (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul, MAB, Matrix.of_apply]
      rw [difNeg fun h ↦ by have := h v₀; simp [show v₀ ∉ U from hv₀, colEmbB] at this,
        difNeg fun h ↦ not_le_of_gt (rA ⟨u₀, hu₀⟩).2 (by simpa [hu₀, rowEmbA] using h u₀)]
    · rw [Finset.sum_eq_single (colEmbA cA) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (rowEmbB rB) (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul, MAB, Matrix.of_apply]
      rw [difNeg fun h ↦ by have := h u₀; simp [hu₀, rowEmbB] at this,
        difNeg fun h ↦ not_le_of_gt (cA ⟨v₀, hv₀⟩).2
          (by simpa [show v₀ ∉ U from hv₀, colEmbA] using h v₀)]
    · rw [Finset.sum_eq_single (colEmbB cB) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (rowEmbB rB) (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hMAB_BB]
  have hMAB_eq : Q_row * Matrix.fromBlocks MA 0 0 MB * Q_col = MAB := by
    ext r c; simp only [Q_row, Q_col, Matrix.mul_apply, Matrix.of_apply]
    by_cases hrL : ∀ d : {d : Fin k // d ∈ U}, (r d).1 < ad d.1
    · let rA : FlatteningRow U ad := fun d ↦ ⟨(r d).1, hrL d⟩
      have hr_eq : r = rowEmbA rA := funext fun _ ↦ Fin.ext rfl
      by_cases hcL : ∀ d : {d : Fin k // d ∉ U}, (c d).1 < ad d.1
      · let cA : FlatteningCol U ad := fun d ↦ ⟨(c d).1, hcL d⟩
        have hc_eq : c = colEmbA cA := funext fun _ ↦ Fin.ext rfl
        rw [Finset.sum_eq_single (Sum.inl cA)]
        · simp only [hc_eq, Sum.elim_inl, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (Sum.inl rA)]
          · simp [hr_eq, hMAB_AA]
          · rintro (rA' | rB') _ hne
            · simp [hr_eq, show rowEmbA rA ≠ rowEmbA rA' from
                fun h ↦ hne (congrArg Sum.inl (rowEmbA_inj h)).symm]
            · simp [hr_eq, hdisj_row rA rB']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rintro (cA' | cB') _ hne
          · simp [hc_eq, show colEmbA cA ≠ colEmbA cA' from
              fun h ↦ hne (congrArg Sum.inl (colEmbA_inj h)).symm]
          · simp [hc_eq, hdisj_col cA cB']
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hMAB0 : MAB r c = 0 := by
          push Not at hcL; obtain ⟨d₁, hd₁⟩ := hcL
          dsimp only [MAB]; simp only [Matrix.of_apply]
          rw [difNeg fun h ↦ not_lt_of_ge hd₁ (by simpa [d₁.2] using h d₁.1),
            difNeg fun h ↦ not_le_of_gt (hrL ⟨u₀, hu₀⟩) (by simpa [hu₀] using h u₀)]
        rw [hMAB0]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        rcases t with cA' | cB'
        · simp [show c ≠ colEmbA cA' from fun heq ↦ hcL fun d ↦ by rw [heq]; exact (cA' d).2]
        · by_cases hce : c = colEmbB cB'
          · simp only [hce, Sum.elim_inr, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (Sum.inl rA)]
            · simp [hr_eq]
            · rintro (rA' | rB') _ hne
              · simp [hr_eq, show rowEmbA rA ≠ rowEmbA rA' from
                  fun h ↦ hne (congrArg Sum.inl (rowEmbA_inj h)).symm]
              · simp [hr_eq, hdisj_row rA rB']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hce]
    · by_cases hrR : ∀ d : {d : Fin k // d ∈ U}, ad d.1 ≤ (r d).1
      · let rB : FlatteningRow U bd := fun d ↦ ⟨(r d).1 - ad d.1,
          Nat.sub_lt_left_of_lt_add (hrR d) (r d).2⟩
        have hr_eq : r = rowEmbB rB :=
          funext fun d ↦ Fin.ext (by simp only [rowEmbB, rB, Fin.val_natAdd]; have := hrR d; omega)
        by_cases hcR : ∀ d : {d : Fin k // d ∉ U}, ad d.1 ≤ (c d).1
        · let cB : FlatteningCol U bd := fun d ↦ ⟨(c d).1 - ad d.1,
            Nat.sub_lt_left_of_lt_add (hcR d) (c d).2⟩
          have hc_eq : c = colEmbB cB := funext fun d ↦ Fin.ext
            (by simp only [colEmbB, cB, Fin.val_natAdd]; have := hcR d; omega)
          rw [Finset.sum_eq_single (Sum.inr cB)]
          · simp only [hc_eq, Sum.elim_inr, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (Sum.inr rB)]
            · simp [hr_eq, hMAB_BB]
            · rintro (rA' | rB') _ hne
              · simp [hr_eq, (hdisj_row rA' rB).symm]
              · simp [hr_eq, show rowEmbB rB ≠ rowEmbB rB' from
                  fun h ↦ hne (congrArg Sum.inr (rowEmbB_inj h)).symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rintro (cA' | cB') _ hne
            · simp [hc_eq, (hdisj_col cA' cB).symm]
            · simp [hc_eq, show colEmbB cB ≠ colEmbB cB' from
                fun h ↦ hne (congrArg Sum.inr (colEmbB_inj h)).symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hMAB0 : MAB r c = 0 := by
            push Not at hcR; obtain ⟨d₁, hd₁⟩ := hcR
            dsimp only [MAB]; simp only [Matrix.of_apply]
            rw [difNeg fun h ↦ not_lt_of_ge (hrR ⟨u₀, hu₀⟩) (by simpa [hu₀] using h u₀),
              difNeg fun h ↦ not_le_of_gt hd₁ (by simpa [d₁.2] using h d₁.1)]
          rw [hMAB0]; refine Finset.sum_eq_zero fun t _ ↦ ?_
          rcases t with cA' | cB'
          · by_cases hce : c = colEmbA cA'
            · simp only [hce, Sum.elim_inl, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single (Sum.inr rB)]
              · simp [hr_eq]
              · rintro (rA' | rB') _ hne
                · simp [hr_eq, (hdisj_row rA' rB).symm]
                · simp [hr_eq, show rowEmbB rB ≠ rowEmbB rB' from
                    fun h ↦ hne (congrArg Sum.inr (rowEmbB_inj h)).symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hce]
          · simp [show c ≠ colEmbB cB' from fun heq ↦ hcR fun d ↦ by rw [heq]; simp [colEmbB]]
      · have hr_noA : ∀ rA', r ≠ rowEmbA rA' := fun rA' heq ↦ hrL fun d ↦ by
          rw [heq]; exact (rA' d).2
        have hr_noB : ∀ rB', r ≠ rowEmbB rB' := fun rB' heq ↦ hrR fun d ↦ by
          rw [heq]; simp [rowEmbB]
        push Not at hrL hrR; obtain ⟨d₁, hd₁⟩ := hrL; obtain ⟨d₂, hd₂⟩ := hrR
        rw [show MAB r c = 0 by
            dsimp only [MAB]; simp only [Matrix.of_apply]
            rw [difNeg fun h ↦ not_lt_of_ge hd₁ (by simpa [d₁.2] using h d₁.1),
              difNeg fun h ↦ not_le_of_gt hd₂ (by simpa [d₂.2] using h d₂.1)]]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [Finset.sum_eq_zero fun x _ ↦ by rcases x with rA' | rB' <;> simp [hr_noA, hr_noB],
          zero_mul]
  have hle1 : (Matrix.fromBlocks MA 0 0 MB).rank ≤ MAB.rank := by
    rw [← hblock_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : MAB.rank ≤ (Matrix.fromBlocks MA 0 0 MB).rank := by
    rw [← hMAB_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hblk_rank : (Matrix.fromBlocks MA 0 0 MB).rank = MA.rank + MB.rank := by
    dsimp [Matrix.rank]
    let eIn := LinearEquiv.sumArrowLequivProdArrow (FlatteningCol U ad) (FlatteningCol U bd) F F
    let eOut := LinearEquiv.sumArrowLequivProdArrow (FlatteningRow U ad) (FlatteningRow U bd) F F
    have hmap : eOut.toLinearMap.comp
        ((Matrix.fromBlocks MA 0 0 MB).mulVecLin.comp eIn.symm.toLinearMap) =
        MA.mulVecLin.prodMap MB.mulVecLin := by
      apply LinearMap.ext; rintro ⟨xA, xB⟩
      have hsymm : eIn.symm (xA, xB) = Sum.elim xA xB := by
        ext t; rcases t with cA | cB <;> simp [eIn]
      apply Prod.ext <;> (ext r; simp [eOut, hsymm, Matrix.fromBlocks_mulVec])
    have hr2 : Module.finrank F (LinearMap.range (MA.mulVecLin.prodMap MB.mulVecLin)) =
        Module.finrank F (LinearMap.range (Matrix.fromBlocks MA 0 0 MB).mulVecLin) := by
      rw [← hmap, LinearMap.range_comp,
        LinearMap.range_comp_of_range_eq_top _ eIn.symm.range]
      exact LinearEquiv.finrank_map_eq eOut _
    rw [← hr2, LinearMap.range_prodMap, LinearEquiv.finrank_eq (Submodule.prodEquiv _ _),
      Module.finrank_prod]
  omega

/-- **Flattening rank of Kronecker product**: over any field `F`,
`FR_U(A ⊗_K B) = FR_U(A) * FR_U(B)`. -/
theorem flatteningRank_kroneckerMul {F : Type*} [Field F] (U : Set (Fin k))
    (A B : TensorArray k F) :
    (A.kroneckerMul B).flatteningRank U = A.flatteningRank U * B.flatteningRank U := by
  classical
  rcases A with ⟨ad, ap, ae⟩
  rcases B with ⟨bd, bp, be⟩
  unfold flatteningRank flatteningMatrix kroneckerMul
  dsimp only
  let eRow : FlatteningRow U ad × FlatteningRow U bd ≃ FlatteningRow U (fun d ↦ ad d * bd d) :=
    ⟨fun p d ↦ finProdFinEquiv (p.1 d, p.2 d),
      fun r ↦ (fun d ↦ (finProdFinEquiv.symm (r d)).1, fun d ↦ (finProdFinEquiv.symm (r d)).2),
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp),
      fun _ ↦ funext fun _ ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  let eCol : FlatteningCol U ad × FlatteningCol U bd ≃ FlatteningCol U (fun d ↦ ad d * bd d) :=
    ⟨fun p d ↦ finProdFinEquiv (p.1 d, p.2 d),
      fun c ↦ (fun d ↦ (finProdFinEquiv.symm (c d)).1, fun d ↦ (finProdFinEquiv.symm (c d)).2),
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp),
      fun _ ↦ funext fun _ ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  set MAB : Matrix (FlatteningRow U fun d ↦ ad d * bd d)
      (FlatteningCol U fun d ↦ ad d * bd d) F :=
    Matrix.of fun r c ↦ ae (fun d ↦ (finProdFinEquiv.symm (joinFlatteningIdx U r c d)).1) *
      be (fun d ↦ (finProdFinEquiv.symm (joinFlatteningIdx U r c d)).2)
  set MA : Matrix (FlatteningRow U ad) (FlatteningCol U ad) F :=
    Matrix.of fun r c ↦ ae (joinFlatteningIdx U r c)
  set MB : Matrix (FlatteningRow U bd) (FlatteningCol U bd) F :=
    Matrix.of fun r c ↦ be (joinFlatteningIdx U r c)
  have hsub : MAB.submatrix eRow eCol = MA ⊗ₖ MB := by
    ext ⟨rA, rB⟩ ⟨cA, cB⟩
    simp only [MAB, MA, MB, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [show joinFlatteningIdx U (eRow (rA, rB)) (eCol (cA, cB)) =
        fun d ↦ finProdFinEquiv (joinFlatteningIdx U rA cA d, joinFlatteningIdx U rB cB d) from
      funext fun d ↦ by by_cases hd : d ∈ U <;> simp [joinFlatteningIdx, hd, eRow, eCol]]
    simp only [Equiv.symm_apply_apply]
  rw [← Matrix.rank_submatrix MAB eRow eCol, hsub, PaperLib.LinearAlgebra.Matrix.rank_kronecker]

/-- **Flattening rank of the diagonal array**: when `U` is nonempty and proper (`U.Nonempty`,
`Uᶜ.Nonempty`), `FR_U(Id_k(q)) = q`. -/
theorem flatteningRank_diagArray {F : Type*} [Field F] {U : Set (Fin k)}
    (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) {q : ℕ} (hq : 0 < q) :
    (diagArray (R := F) k q hq).flatteningRank U = q := by
  classical
  have ⟨u₀, hu₀⟩ := hU
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) u₀.2)⟩
  have hbase : (diagArray (R := F) k 1 Nat.one_pos).flatteningRank U = 1 := by
    dsimp [flatteningRank]
    let er := Fintype.equivFinOfCardEq (show Fintype.card
      (FlatteningRow U (diagArray (R := F) k 1 Nat.one_pos).dims) = 1 from
      by dsimp [FlatteningRow, diagArray]; exact Fintype.card_unique)
    let ec := Fintype.equivFinOfCardEq (show Fintype.card
      (FlatteningCol U (diagArray (R := F) k 1 Nat.one_pos).dims) = 1 from
      by dsimp [FlatteningCol, diagArray]; exact Fintype.card_unique)
    rw [← Matrix.rank_submatrix _ er.symm ec.symm,
      show ((diagArray (R := F) k 1 Nat.one_pos).flatteningMatrix U).submatrix er.symm ec.symm =
        (1 : Matrix (Fin 1) (Fin 1) F) by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.submatrix_apply, flatteningMatrix, Matrix.of_apply, Matrix.one_apply,
          ↓reduceIte]
        exact diagArray_one_entry k _,
      Matrix.rank_one, Fintype.card_fin]
  induction q, hq using Nat.le_induction with
  | base => exact hbase
  | succ q hq ih =>
    have hperm := diagArray_add_coordPermEquiv (R := F) (k := k) hq Nat.one_pos
    rw [← hperm.flatteningRank_eq U, flatteningRank_kroneckerAdd hU hUc, ih, hbase]

end Flattening

/-! ### Private Non-Vacuity Witness -/

example : (diagArray (R := ℚ) 2 3 (by decide)).flatteningRank ({0} : Set (Fin 2)) = 3 :=
  flatteningRank_diagArray ⟨0, rfl⟩ ⟨1, by decide⟩ (by decide)

end TensorArray

end PaperLib
