module

public import PaperLib.Combinatorics.AssociationScheme.BoseMesner
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Algebra.Order.Group.Action.End

/-!
# Coherent Configurations, Coherent Algebras, and Orbital Association Schemes

Coherent configurations, coherent algebras, the canonical pair-equivalence bijection between
coherent algebras and coherent configurations, coherent closures, Weisfeiler--Leman rank of finite
digraphs, and orbital (Schurian) association schemes with permutation rank bounds.

## Main declarations

* `IsCoherentConfig`, `isAssociationScheme_iff_isCoherentConfig`,
  `AssociationScheme.CoherentAlgebra`, `AssociationScheme.CoherentAlgebra.basisAdj`,
  `AssociationScheme.CoherentAlgebra.isCoherentConfig_basisAdj`,
  `AssociationScheme.CoherentAlgebra.exists_isCoherentConfig`,
  `AssociationScheme.coherentClosure`, `Digraph.wlRank`,
  `Digraph.wlRank_le_card_of_isCoherentConfig`, `Digraph.exists_isCoherentConfig_card_eq_wlRank`.
* `AssociationScheme.IsVertexTransitiveScheme`, `AssociationScheme.Orbital`,
  `AssociationScheme.diagOrbital`, `AssociationScheme.orbitalAdjMatrix`,
  `AssociationScheme.isAssociationScheme_orbital`,
  `AssociationScheme.isVertexTransitiveScheme_orbital`,
  `AssociationScheme.adjMatrix_mem_boseMesnerSubalgebra_orbital`, `AssociationScheme.permRank`,
  `AssociationScheme.orbitalEquivStabilizerOrbits`,
  `AssociationScheme.permRank_eq_card_stabilizer_orbits`,
  `Digraph.IsVertexTransitive.wlRank_le_permRank`,
  `Digraph.IsVertexTransitive.exists_isAssociationScheme_card_eq_wlRank`.
* Concrete `[Nontrivial]` positive, negative, strict-generality, and orbital witnesses.
-/

@[expose] public section

open scoped Matrix
open AssociationScheme
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### Section 1: Coherent Configurations, Coherent Algebras, and Weisfeiler--Leman Rank -/

section CoherentConfigDef
universe u
variable {X : Type u} {I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]

/-- A finite matrix family $(A_i)_{i \in I}$ on $X$ is a *coherent configuration* if each $A_i$ is
a nonzero $\{0, 1\}$-matrix, some subset of $(A_i)$ sums to $I_X$, $\sum_i A_i = J_X$, the family
is closed under transposition, and every product $A_i A_j$ lies in the $\mathbb{C}$-linear span of
$(A_k)_{k \in I}$. -/
def IsCoherentConfig (A : I → Matrix X X ℂ) : Prop :=
  (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧
  (∃ s : Finset I, ∑ i ∈ s, A i = 1) ∧ ∑ i, A i = allOnes X ℂ ∧
  (∀ i, ∃ i', (A i)ᵀ = A i') ∧ (∀ i j, ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k)

/-- Unfolding characterization of `IsCoherentConfig`. -/
@[simp, grind =] lemma isCoherentConfig_iff {A : I → Matrix X X ℂ} :
    IsCoherentConfig A ↔ (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧
      (∃ s : Finset I, ∑ i ∈ s, A i = 1) ∧ ∑ i, A i = allOnes X ℂ ∧
      (∀ i, ∃ i', (A i)ᵀ = A i') ∧ (∀ i j, ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k) := Iff.rfl

namespace IsCoherentConfig
variable {A : I → Matrix X X ℂ}

lemma isZeroOneMatrix (hC : IsCoherentConfig A) (i : I) : IsZeroOneMatrix (A i) := hC.1 i

lemma ne_zero (hC : IsCoherentConfig A) (i : I) : A i ≠ 0 := hC.2.1 i

lemma exists_sum_eq_one (hC : IsCoherentConfig A) : ∃ s : Finset I, ∑ i ∈ s, A i = 1 := hC.2.2.1

lemma sum_eq_allOnes (hC : IsCoherentConfig A) : ∑ i, A i = allOnes X ℂ := hC.2.2.2.1

lemma exists_transpose (hC : IsCoherentConfig A) (i : I) : ∃ i', (A i)ᵀ = A i' := hC.2.2.2.2.1 i

lemma exists_mul_eq_sum (hC : IsCoherentConfig A) (i j : I) :
    ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k := hC.2.2.2.2.2 i j

/-- The basis matrices of a coherent configuration are linearly independent over $\mathbb{C}$. -/
lemma linearIndependent (hC : IsCoherentConfig A) : LinearIndependent ℂ A :=
  linearIndependent_of_sum_allOnes hC.isZeroOneMatrix hC.ne_zero hC.sum_eq_allOnes

/-- Distinct indices of a coherent configuration give distinct adjacency matrices. -/
lemma injective (hC : IsCoherentConfig A) : Function.Injective A := hC.linearIndependent.injective

/-- Every ordered pair $(x, y)$ has entry $1$ in a unique basis matrix of a coherent
configuration. -/
lemma existsUnique_apply_eq_one (hC : IsCoherentConfig A) (x y : X) : ∃! i, A i x y = 1 :=
  existsUnique_apply_eq_one_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes x y

/-- Entrywise Hadamard orthogonality $A_i \circ A_j = \delta_{i, j} A_i$. -/
lemma hadamard_eq [DecidableEq I] (hC : IsCoherentConfig A) (i j : I) :
    Matrix.hadamard (A i) (A j) = if i = j then A i else 0 := Matrix.ext fun x y ↦ by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.hadamard_apply] using (hC.isZeroOneMatrix i).mul_self_entry x y
  · simp only [hij, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    rcases hC.isZeroOneMatrix i x y with h0 | h1
    · simp [h0]
    · simp [apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes h1
        (Ne.symm hij)]

/-- Reindexing invariance of `IsCoherentConfig` along a bijection $e : J \simeq I$. -/
theorem reindex (hC : IsCoherentConfig A) (e : J ≃ I) : IsCoherentConfig (A ∘ e) := by
  classical
  obtain ⟨s, hs⟩ := hC.exists_sum_eq_one
  refine ⟨fun j ↦ hC.isZeroOneMatrix (e j), fun j ↦ hC.ne_zero (e j),
    ⟨s.map e.symm.toEmbedding, by rw [Finset.sum_map]; simpa [Function.comp_apply] using hs⟩,
    by simpa [Function.comp_apply] using (Equiv.sum_comp e A).trans hC.sum_eq_allOnes,
    fun j ↦ let ⟨i', hi'⟩ := hC.exists_transpose (e j)
      ⟨e.symm i', by simp [Function.comp_apply, hi']⟩,
    fun j₁ j₂ ↦ let ⟨p, hp⟩ := hC.exists_mul_eq_sum (e j₁) (e j₂)
      ⟨p ∘ e, by simpa [Function.comp_apply] using hp.trans (Equiv.sum_comp e _).symm⟩⟩

end IsCoherentConfig

/-- An association scheme with diagonal index $i_0$ is precisely a homogeneous coherent
configuration satisfying $A_{i_0} = I_X$. -/
theorem isAssociationScheme_iff_isCoherentConfig {i₀ : I} {A : I → Matrix X X ℂ} :
    IsAssociationScheme i₀ A ↔ IsCoherentConfig A ∧ A i₀ = 1 :=
  ⟨fun hA ↦ ⟨⟨hA.isZeroOneMatrix, hA.ne_zero, ⟨{i₀}, by simp [hA.apply_i₀]⟩, hA.sum_eq_allOnes,
      hA.exists_transpose, hA.exists_mul_eq_sum⟩, hA.apply_i₀⟩,
    fun ⟨hC, hi₀⟩ ↦ ⟨hC.isZeroOneMatrix, hC.ne_zero, hi₀, hC.sum_eq_allOnes,
      hC.exists_transpose, hC.exists_mul_eq_sum⟩⟩

/-- Every association scheme is a coherent configuration. -/
lemma IsAssociationScheme.isCoherentConfig {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) : IsCoherentConfig A :=
  (isAssociationScheme_iff_isCoherentConfig.mp hA).1

end CoherentConfigDef

namespace AssociationScheme

/-- A *coherent algebra* on a finite vertex set $X$ is a unital $\mathbb{C}$-subalgebra of
$\mathrm{Mat}_{X \times X}(\mathbb{C})$ containing $J_X$ and closed under transposition and
entrywise Hadamard multiplication. -/
@[ext]
structure CoherentAlgebra (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The underlying unital $\mathbb{C}$-subalgebra of matrices. -/
  toSubalgebra : Subalgebra ℂ (Matrix X X ℂ)
  /-- Inclusion of the all-ones matrix $J_X$. -/
  allOnes_mem' : allOnes X ℂ ∈ toSubalgebra
  /-- Closure under matrix transposition. -/
  transpose_mem' : ∀ M ∈ toSubalgebra, Mᵀ ∈ toSubalgebra
  /-- Closure under entrywise Hadamard multiplication. -/
  hadamard_mem' : ∀ M ∈ toSubalgebra, ∀ N ∈ toSubalgebra, Matrix.hadamard M N ∈ toSubalgebra

namespace CoherentAlgebra
universe u
variable {X : Type u} [Fintype X] [DecidableEq X] {W W₁ W₂ : CoherentAlgebra X} {M N : Matrix X X ℂ}

/-- Set-like membership of complex matrices in a coherent algebra. -/
instance instSetLike : SetLike (CoherentAlgebra X) (Matrix X X ℂ) where
  coe W := (W.toSubalgebra : Set (Matrix X X ℂ))
  coe_injective _ _ h := CoherentAlgebra.ext (SetLike.coe_injective h)

@[simp, grind =] lemma mem_toSubalgebra : M ∈ W.toSubalgebra ↔ M ∈ W := Iff.rfl

/-- Underlying $\mathbb{C}$-submodule of a coherent algebra. -/
def toSubmodule (W : CoherentAlgebra X) : Submodule ℂ (Matrix X X ℂ) := W.toSubalgebra.toSubmodule

lemma toSubmodule_def (W : CoherentAlgebra X) : W.toSubmodule = W.toSubalgebra.toSubmodule := rfl

@[simp, grind =] lemma mem_toSubmodule : M ∈ W.toSubmodule ↔ M ∈ W := Iff.rfl

lemma one_mem (W : CoherentAlgebra X) : (1 : Matrix X X ℂ) ∈ W := W.toSubalgebra.one_mem

lemma zero_mem (W : CoherentAlgebra X) : (0 : Matrix X X ℂ) ∈ W := W.toSubalgebra.zero_mem

lemma add_mem (hM : M ∈ W) (hN : N ∈ W) : M + N ∈ W := W.toSubalgebra.add_mem hM hN

lemma sub_mem (hM : M ∈ W) (hN : N ∈ W) : M - N ∈ W := W.toSubalgebra.sub_mem hM hN

lemma smul_mem (c : ℂ) (hM : M ∈ W) : c • M ∈ W := W.toSubalgebra.smul_mem hM c

lemma mul_mem (hM : M ∈ W) (hN : N ∈ W) : M * N ∈ W := W.toSubalgebra.mul_mem hM hN

lemma allOnes_mem (W : CoherentAlgebra X) : allOnes X ℂ ∈ W := W.allOnes_mem'

lemma transpose_mem (hM : M ∈ W) : Mᵀ ∈ W := W.transpose_mem' M hM

lemma hadamard_mem (hM : M ∈ W) (hN : N ∈ W) : Matrix.hadamard M N ∈ W := W.hadamard_mem' M hM N hN

/-- Inclusion partial order on coherent algebras over `X`. -/
instance instPartialOrder : PartialOrder (CoherentAlgebra X) :=
  PartialOrder.lift toSubalgebra fun _ _ ↦ CoherentAlgebra.ext

lemma le_iff : W₁ ≤ W₂ ↔ ∀ M ∈ W₁, M ∈ W₂ := Iff.rfl

/-- Full matrix algebra `Matrix X X ℂ` as the top coherent algebra on `X`. -/
instance instTop : Top (CoherentAlgebra X) where
  top := ⟨⊤, trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Arbitrary intersection of coherent algebras on `X`. -/
instance instInfSet : InfSet (CoherentAlgebra X) where
  sInf S :=
    { toSubalgebra :=
        { carrier := ⋂ W ∈ S, (W : Set (Matrix X X ℂ))
          mul_mem' := fun hM hN ↦ Set.mem_iInter₂.mpr fun W hW ↦
            W.mul_mem (Set.mem_iInter₂.mp hM W hW) (Set.mem_iInter₂.mp hN W hW)
          one_mem' := Set.mem_iInter₂.mpr fun W _ ↦ W.one_mem
          add_mem' := fun hM hN ↦ Set.mem_iInter₂.mpr fun W hW ↦
            W.add_mem (Set.mem_iInter₂.mp hM W hW) (Set.mem_iInter₂.mp hN W hW)
          zero_mem' := Set.mem_iInter₂.mpr fun W _ ↦ W.zero_mem
          algebraMap_mem' := fun r ↦ Set.mem_iInter₂.mpr fun W _ ↦
            W.toSubalgebra.algebraMap_mem r }
      allOnes_mem' := Set.mem_iInter₂.mpr fun W _ ↦ W.allOnes_mem
      transpose_mem' := fun _ hM ↦ Set.mem_iInter₂.mpr fun W hW ↦
        W.transpose_mem (Set.mem_iInter₂.mp hM W hW)
      hadamard_mem' := fun _ hM _ hN ↦ Set.mem_iInter₂.mpr fun W hW ↦
        W.hadamard_mem (Set.mem_iInter₂.mp hM W hW) (Set.mem_iInter₂.mp hN W hW) }

@[simp] lemma mem_sInf {S : Set (CoherentAlgebra X)} : M ∈ sInf S ↔ ∀ W ∈ S, M ∈ W :=
  Set.mem_iInter₂

/-- The coherent algebra spanned by a coherent configuration $(A_i)_{i \in I}$. -/
def ofIsCoherentConfig {I : Type*} [Fintype I] {A : I → Matrix X X ℂ} (hC : IsCoherentConfig A) :
    CoherentAlgebra X where
  toSubalgebra :=
    { carrier := (Submodule.span ℂ (Set.range A) : Set (Matrix X X ℂ))
      one_mem' := by
        obtain ⟨s, hs⟩ := hC.exists_sum_eq_one; change _ ∈ Submodule.span ℂ (Set.range A)
        rw [← hs]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
      mul_mem' := fun {M N} hM hN ↦ by
        change M ∈ Submodule.span ℂ (Set.range A) at hM
        change N ∈ Submodule.span ℂ (Set.range A) at hN
        change M * N ∈ Submodule.span ℂ (Set.range A)
        rw [Submodule.mem_span_range_iff_exists_fun] at hM hN
        obtain ⟨c, rfl⟩ := hM; obtain ⟨d, rfl⟩ := hN
        rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        obtain ⟨p, hp⟩ := hC.exists_mul_eq_sum i j; rw [Matrix.smul_mul, Matrix.mul_smul, hp]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
      add_mem' := fun hM hN ↦ Submodule.add_mem _ hM hN
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ by
        obtain ⟨s, hs⟩ := hC.exists_sum_eq_one; change _ ∈ Submodule.span ℂ (Set.range A)
        rw [Algebra.algebraMap_eq_smul_one, ← hs]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.subset_span ⟨i, rfl⟩) }
  allOnes_mem' := by
    change _ ∈ Submodule.span ℂ (Set.range A)
    rw [← hC.sum_eq_allOnes]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  transpose_mem' := fun M hM ↦ by
    change M ∈ Submodule.span ℂ (Set.range A) at hM; change Mᵀ ∈ Submodule.span ℂ (Set.range A)
    rw [Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, rfl⟩ := hM
    rw [Matrix.transpose_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨i', hi'⟩ := hC.exists_transpose i
    rw [Matrix.transpose_smul, hi']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  hadamard_mem' := fun M hM N hN ↦ by
    classical
    change M ∈ Submodule.span ℂ (Set.range A) at hM
    change N ∈ Submodule.span ℂ (Set.range A) at hN
    change Matrix.hadamard M N ∈ Submodule.span ℂ (Set.range A)
    rw [Submodule.mem_span_range_iff_exists_fun] at hM hN ⊢
    obtain ⟨c, rfl⟩ := hM; obtain ⟨d, rfl⟩ := hN
    refine ⟨fun i ↦ c i * d i, Matrix.ext fun x y ↦ ?_⟩
    obtain ⟨k, hk, _⟩ := hC.existsUnique_apply_eq_one x y
    have hz : ∀ m ≠ k, A m x y = 0 := fun m hm ↦
      apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hk hm
    simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
      Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
      Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp), hk]; ring

lemma ofIsCoherentConfig_def {I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hC : IsCoherentConfig A) :
    ((ofIsCoherentConfig hC : CoherentAlgebra X) : Set (Matrix X X ℂ)) =
      (Submodule.span ℂ (Set.range A) : Set (Matrix X X ℂ)) := rfl

@[simp] lemma mem_ofIsCoherentConfig_iff {I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hC : IsCoherentConfig A) :
    M ∈ ofIsCoherentConfig hC ↔ M ∈ Submodule.span ℂ (Set.range A) := Iff.rfl

@[simp] lemma toSubmodule_ofIsCoherentConfig {I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hC : IsCoherentConfig A) :
    (ofIsCoherentConfig hC).toSubmodule = Submodule.span ℂ (Set.range A) := by ext M; rfl

/-- The complex dimension of the coherent algebra spanned by a coherent configuration equals its
number of basis relations. -/
@[simp] lemma finrank_ofIsCoherentConfig {I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hC : IsCoherentConfig A) :
    Module.finrank ℂ (ofIsCoherentConfig hC).toSubmodule = Fintype.card I := by
  rw [toSubmodule_ofIsCoherentConfig]
  exact Module.finrank_eq_card_basis (Module.Basis.span hC.linearIndependent)

/-- The pair equivalence relation on $X \times X$ induced by a coherent algebra $W$: two pairs are
equivalent if every matrix in $W$ takes the same value on both pairs. -/
def pairSetoid (W : CoherentAlgebra X) : Setoid (X × X) where
  r p q := ∀ M ∈ W, M p.1 p.2 = M q.1 q.2
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h M hM ↦ (h M hM).symm, fun h1 h2 M hM ↦ (h1 M hM).trans (h2 M hM)⟩

lemma pairSetoid_def (W : CoherentAlgebra X) (p q : X × X) :
    W.pairSetoid.r p q = (∀ M ∈ W, M p.1 p.2 = M q.1 q.2) := rfl

/-- Canonical $\{0, 1\}$-basis matrix associated to each equivalence class of `W.pairSetoid`. -/
noncomputable def basisAdj (W : CoherentAlgebra X) (c : Quotient W.pairSetoid) : Matrix X X ℂ :=
  relAdjMatrix ℂ {p : X × X | Quotient.mk W.pairSetoid p = c}

lemma basisAdj_def (W : CoherentAlgebra X) (c : Quotient W.pairSetoid) :
    W.basisAdj c = relAdjMatrix ℂ {p : X × X | Quotient.mk W.pairSetoid p = c} := rfl

private lemma hadamard_list_mem (W : CoherentAlgebra X) (L : List (Matrix X X ℂ))
    (hL : ∀ M ∈ L, M ∈ W) : L.foldr Matrix.hadamard (allOnes X ℂ) ∈ W := by
  induction L with
  | nil => exact W.allOnes_mem
  | cons a t ih =>
    exact W.hadamard_mem (hL a List.mem_cons_self) (ih fun M hM ↦ hL M (List.mem_cons_of_mem a hM))

omit [Fintype X] [DecidableEq X] in
private lemma hadamard_list_apply (L : List (Matrix X X ℂ)) (x y : X) :
    (L.foldr Matrix.hadamard (allOnes X ℂ)) x y = (L.map fun M ↦ M x y).prod := by
  induction L with | nil => simp | cons a t ih => simp [Matrix.hadamard_apply, ih]

/-- Every canonical basis matrix `W.basisAdj c` belongs to `W`. -/
lemma basisAdj_mem (W : CoherentAlgebra X) (c : Quotient W.pairSetoid) : W.basisAdj c ∈ W := by
  classical
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  have hsep : ∀ d ∈ Finset.univ.erase c, ∃ M ∈ W, M c.out.1 c.out.2 ≠ M d.out.1 d.out.2 := by
    intro d hd; by_contra! hall
    have heq : Quotient.mk W.pairSetoid c.out = Quotient.mk W.pairSetoid d.out :=
      Quotient.sound hall
    rw [Quotient.out_eq, Quotient.out_eq] at heq; exact (Finset.mem_erase.mp hd).1 heq.symm
  choose f hfW hfne using hsep
  let L : List {d // d ∈ Finset.univ.erase c} := (Finset.univ.erase c).attach.toList
  let fac : {d // d ∈ Finset.univ.erase c} → Matrix X X ℂ := fun d ↦
    (f d.1 d.2 c.out.1 c.out.2 - f d.1 d.2 d.1.out.1 d.1.out.2)⁻¹ •
      (f d.1 d.2 - f d.1 d.2 d.1.out.1 d.1.out.2 • allOnes X ℂ)
  have hfold_mem : (L.map fac).foldr Matrix.hadamard (allOnes X ℂ) ∈ W :=
    hadamard_list_mem W _ fun M hM ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hM
      exact W.smul_mem _ (W.sub_mem (hfW d.1 d.2) (W.smul_mem _ W.allOnes_mem))
  have hfold_eq : (L.map fac).foldr Matrix.hadamard (allOnes X ℂ) = W.basisAdj c := by
    ext x y; rw [hadamard_list_apply, List.map_map, basisAdj_def]
    by_cases hxy : Quotient.mk W.pairSetoid (x, y) = c
    · rw [relAdjMatrix_apply_of_mem (show (x, y) ∈ _ from hxy)]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
      have hev := Quotient.exact (hxy.trans (Quotient.out_eq c).symm) _ (hfW d.1 d.2)
      simp only [Function.comp_apply, fac, Matrix.smul_apply, Matrix.sub_apply, allOnes_apply,
        smul_eq_mul, mul_one, hev]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hfne d.1 d.2))
    · rw [relAdjMatrix_apply_of_notMem (show (x, y) ∉ _ from hxy)]
      let d₀ : {d // d ∈ Finset.univ.erase c} :=
        ⟨Quotient.mk W.pairSetoid (x, y), Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩⟩
      refine List.prod_eq_zero (List.mem_map.mpr
        ⟨d₀, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩)
      simp [fac, Quotient.exact (Quotient.out_eq d₀.1).symm _ (hfW d₀.1 d₀.2)]
  exact hfold_eq ▸ hfold_mem

/-- The canonical $\{0, 1\}$-basis matrices `W.basisAdj` span `W.toSubmodule`. -/
theorem span_basisAdj (W : CoherentAlgebra X) :
    Submodule.span ℂ (Set.range W.basisAdj) = W.toSubmodule := by
  classical
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ W.basisAdj_mem c) fun M hM ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun c ↦ M c.out.1 c.out.2, Matrix.ext fun x y ↦ ?_⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (Quotient.mk W.pairSetoid (x, y))]
  · have h1 : W.basisAdj (Quotient.mk W.pairSetoid (x, y)) x y = 1 :=
      relAdjMatrix_apply_of_mem rfl
    simp only [Matrix.smul_apply, smul_eq_mul, h1, mul_one]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk W.pairSetoid (x, y))) M hM
  · intro c _ hne
    have h0 : W.basisAdj c x y = 0 := relAdjMatrix_apply_of_notMem (Ne.symm hne)
    simp [h0]
  · simp

/-- The canonical basis `W.basisAdj` of a coherent algebra forms a coherent configuration. -/
theorem isCoherentConfig_basisAdj (W : CoherentAlgebra X) [Fintype (Quotient W.pairSetoid)] :
    IsCoherentConfig W.basisAdj := by
  classical
  refine ⟨fun _ ↦ isZeroOneMatrix_relAdjMatrix _, fun c h0 ↦ ?_, ?_, ?_, fun c ↦ ?_, fun c₁ c₂ ↦ ?_⟩
  · have hm : W.basisAdj c c.out.1 c.out.2 = 1 :=
      relAdjMatrix_apply_of_mem (show (c.out.1, c.out.2) ∈ _ from Quotient.out_eq c)
    exact one_ne_zero (hm.symm.trans (congr_fun (congr_fun h0 c.out.1) c.out.2))
  · refine ⟨Finset.univ.filter fun c ↦ c.out.1 = c.out.2, Matrix.ext fun x y ↦ ?_⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have hmem : Quotient.mk W.pairSetoid (x, x) ∈
          Finset.univ.filter fun c : Quotient W.pairSetoid ↦ c.out.1 = c.out.2 := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := Quotient.exact (Quotient.out_eq (Quotient.mk W.pairSetoid (x, x))) 1 W.one_mem
        by_contra hne; simp [Matrix.one_apply_ne hne] at h1
      rw [Finset.sum_eq_single (Quotient.mk W.pairSetoid (x, x))]
      · exact relAdjMatrix_apply_of_mem (show (x, x) ∈ _ from rfl)
      · intro c _ hne; exact relAdjMatrix_apply_of_notMem (show (x, x) ∉ _ from Ne.symm hne)
      · exact fun h ↦ absurd hmem h
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun c hc ↦ relAdjMatrix_apply_of_notMem fun hmk ↦ ?_
      have h1 := Quotient.exact (hmk.trans (Quotient.out_eq c).symm) 1 W.one_mem
      rw [Matrix.one_apply_ne hxy, (Finset.mem_filter.mp hc).2, Matrix.one_apply_eq] at h1
      exact zero_ne_one h1
  · ext x y
    rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (Quotient.mk W.pairSetoid (x, y))]
    · exact relAdjMatrix_apply_of_mem (show (x, y) ∈ _ from rfl)
    · intro c _ hne; exact relAdjMatrix_apply_of_notMem (show (x, y) ∉ _ from Ne.symm hne)
    · simp
  · refine ⟨Quotient.mk W.pairSetoid c.out.swap, ?_⟩
    rw [basisAdj_def, transpose_relAdjMatrix, basisAdj_def]
    congr 1; ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq]
    constructor <;> intro h
    · refine Quotient.sound fun M hM ↦ by
        simpa [Matrix.transpose_apply] using
          Quotient.exact (h.trans (Quotient.out_eq c).symm) Mᵀ (W.transpose_mem hM)
    · rw [← Quotient.out_eq c]; refine Quotient.sound fun M hM ↦ by
        simpa [Matrix.transpose_apply] using Quotient.exact h Mᵀ (W.transpose_mem hM)
  · have hmul : W.basisAdj c₁ * W.basisAdj c₂ ∈ Submodule.span ℂ (Set.range W.basisAdj) := by
      rw [W.span_basisAdj]; exact W.mul_mem (W.basisAdj_mem c₁) (W.basisAdj_mem c₂)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmul
    obtain ⟨p, hp⟩ := hmul; exact ⟨p, hp.symm⟩

/-- Every coherent algebra is automatically closed under conjugate transposition. -/
theorem conjTranspose_mem (W : CoherentAlgebra X) (hM : M ∈ W) : Mᴴ ∈ W := by
  classical
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  have hspan : M ∈ Submodule.span ℂ (Set.range W.basisAdj) := W.span_basisAdj.symm ▸ hM
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan; obtain ⟨c, rfl⟩ := hspan
  rw [Matrix.conjTranspose_sum]
  exact Submodule.sum_mem W.toSubmodule fun i _ ↦ by
    rw [Matrix.conjTranspose_smul, basisAdj_def,
      (isZeroOneMatrix_relAdjMatrix _).conjTranspose_eq_transpose, ← basisAdj_def]
    exact W.smul_mem _ (W.transpose_mem (W.basisAdj_mem i))

/-- Every coherent algebra $W$ is the span of a canonical coherent configuration whose rank equals
$\dim_{\mathbb{C}} W$. -/
theorem exists_isCoherentConfig (W : CoherentAlgebra X) :
    ∃ (I : Type u) (_ : Fintype I) (A : I → Matrix X X ℂ),
      IsCoherentConfig A ∧ Submodule.span ℂ (Set.range A) = W.toSubmodule ∧
        Fintype.card I = Module.finrank ℂ W.toSubmodule := by
  classical
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  have hC := W.isCoherentConfig_basisAdj
  refine ⟨Quotient W.pairSetoid, inferInstance, W.basisAdj, hC, W.span_basisAdj, ?_⟩
  rw [← W.span_basisAdj, ← Module.finrank_eq_card_basis (Module.Basis.span hC.linearIndependent)]

end CoherentAlgebra

section CoherentClosure
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The *coherent closure* (coarsest coherent algebra) containing a set of matrices $S$. -/
def coherentClosure (S : Set (Matrix X X ℂ)) : CoherentAlgebra X :=
  sInf {W : CoherentAlgebra X | S ⊆ (W : Set (Matrix X X ℂ))}

lemma coherentClosure_def (S : Set (Matrix X X ℂ)) :
    coherentClosure S = sInf {W : CoherentAlgebra X | S ⊆ (W : Set (Matrix X X ℂ))} := rfl

lemma subset_coherentClosure (S : Set (Matrix X X ℂ)) :
    S ⊆ (coherentClosure S : Set (Matrix X X ℂ)) :=
  fun _ hM ↦ CoherentAlgebra.mem_sInf.mpr fun _ hW ↦ hW hM

lemma coherentClosure_le_iff {S : Set (Matrix X X ℂ)} {W : CoherentAlgebra X} :
    coherentClosure S ≤ W ↔ S ⊆ (W : Set (Matrix X X ℂ)) :=
  ⟨fun h ↦ (subset_coherentClosure S).trans h, fun h _ hM ↦ CoherentAlgebra.mem_sInf.mp hM W h⟩

lemma coherentClosure_mono {S T : Set (Matrix X X ℂ)} (h : S ⊆ T) :
    coherentClosure S ≤ coherentClosure T :=
  coherentClosure_le_iff.mpr (h.trans (subset_coherentClosure T))

end CoherentClosure
end AssociationScheme

section DigraphWLRank
universe u

/-- The Bose--Mesner algebra of an association scheme viewed as a `CoherentAlgebra`. -/
def IsAssociationScheme.boseMesnerCoherentAlgebra {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) :
    CoherentAlgebra X :=
  CoherentAlgebra.ofIsCoherentConfig hA.isCoherentConfig

lemma IsAssociationScheme.boseMesnerCoherentAlgebra_def {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerCoherentAlgebra = CoherentAlgebra.ofIsCoherentConfig hA.isCoherentConfig := rfl

@[simp] lemma IsAssociationScheme.mem_boseMesnerCoherentAlgebra_iff {X I : Type*} [Fintype X]
    [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {M : Matrix X X ℂ} :
    M ∈ hA.boseMesnerCoherentAlgebra ↔ M ∈ hA.boseMesnerSubmodule := Iff.rfl

@[simp] lemma IsAssociationScheme.boseMesnerCoherentAlgebra_toSubmodule {X I : Type*} [Fintype X]
    [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerCoherentAlgebra.toSubmodule = hA.boseMesnerSubmodule := by
  ext M; rfl

/-- The *Weisfeiler--Leman rank* (`wlRank`) of a finite digraph $D$ is the complex dimension of the
coherent closure of $\{A(D)\}$, i.e., the number of basis relations in the coarsest coherent
configuration refining $D$. -/
noncomputable def Digraph.wlRank {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : ℕ :=
  Module.finrank ℂ (coherentClosure {adjMatrix D ℂ}).toSubmodule

lemma Digraph.wlRank_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    D.wlRank = Module.finrank ℂ (coherentClosure {adjMatrix D ℂ}).toSubmodule := rfl

/-- Any coherent algebra containing $A(D)$ has dimension at least `D.wlRank`. -/
theorem Digraph.wlRank_le_finrank_of_mem {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {W : CoherentAlgebra V} (hD : adjMatrix D ℂ ∈ W) :
    D.wlRank ≤ Module.finrank ℂ W.toSubmodule :=
  Submodule.finrank_mono (coherentClosure_le_iff.mpr (Set.singleton_subset_iff.mpr hD))

/-- Any coherent configuration whose linear span contains $A(D)$ has rank at least `D.wlRank`. -/
theorem Digraph.wlRank_le_card_of_isCoherentConfig {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] (D : Digraph V) {A : I → Matrix V V ℂ} (hC : IsCoherentConfig A)
    (hD : adjMatrix D ℂ ∈ Submodule.span ℂ (Set.range A)) : D.wlRank ≤ Fintype.card I := by
  simpa [CoherentAlgebra.finrank_ofIsCoherentConfig hC] using
    D.wlRank_le_finrank_of_mem (W := CoherentAlgebra.ofIsCoherentConfig hC)
      ((CoherentAlgebra.mem_ofIsCoherentConfig_iff hC).mpr hD)

/-- Any association scheme whose Bose--Mesner algebra contains $A(D)$ has rank at least
`D.wlRank`. -/
theorem Digraph.wlRank_le_card_of_isAssociationScheme {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] (D : Digraph V) {i₀ : I} {A : I → Matrix V V ℂ} (hA : IsAssociationScheme i₀ A)
    (hD : adjMatrix D ℂ ∈ hA.boseMesnerSubmodule) : D.wlRank ≤ Fintype.card I :=
  D.wlRank_le_card_of_isCoherentConfig hA.isCoherentConfig hD

/-- Every finite digraph $D$ is refined by a coherent configuration of rank exactly `D.wlRank`. -/
theorem Digraph.exists_isCoherentConfig_card_eq_wlRank {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    ∃ (I : Type u) (_ : Fintype I) (A : I → Matrix V V ℂ),
      IsCoherentConfig A ∧ adjMatrix D ℂ ∈ Submodule.span ℂ (Set.range A) ∧
        Fintype.card I = D.wlRank := by
  obtain ⟨I, hI, A, hC, hspan, hcard⟩ := (coherentClosure {adjMatrix D ℂ}).exists_isCoherentConfig
  exact ⟨I, hI, A, hC, hspan.symm ▸ subset_coherentClosure {adjMatrix D ℂ} rfl, hcard⟩

end DigraphWLRank

/-! ### Section 2: Orbital (Schurian) Association Schemes and Permutation Rank -/

section OrbitalSchemes
namespace AssociationScheme

/-- The type of *orbitals* (orbits on $X \times X$ under the diagonal action) of a group $G$
acting on $X$. -/
abbrev Orbital (G X : Type*) [Group G] [MulAction G X] : Type _ :=
  MulAction.orbitRel.Quotient G (X × X)

/-- The diagonal orbital of a group $G$ acting on a nonempty set $X$. -/
noncomputable def diagOrbital (G X : Type*) [Group G] [MulAction G X] [Nonempty X] : Orbital G X :=
  Quotient.mk (MulAction.orbitRel G (X × X)) (Classical.arbitrary X, Classical.arbitrary X)

lemma diagOrbital_def (G X : Type*) [Group G] [MulAction G X] [Nonempty X] :
    diagOrbital G X =
      Quotient.mk (MulAction.orbitRel G (X × X)) (Classical.arbitrary X, Classical.arbitrary X) :=
  rfl

/-- The $\{0, 1\}$-adjacency matrix of an orbital $\omega \in \mathrm{Orbital}(G, X)$. -/
noncomputable def orbitalAdjMatrix (G X : Type*) [Group G] [MulAction G X] (ω : Orbital G X) :
    Matrix X X ℂ :=
  relAdjMatrix ℂ (MulAction.orbitRel.Quotient.orbit ω)

lemma orbitalAdjMatrix_def (G X : Type*) [Group G] [MulAction G X] (ω : Orbital G X) :
    orbitalAdjMatrix G X ω = relAdjMatrix ℂ (MulAction.orbitRel.Quotient.orbit ω) := rfl

/-- The *permutation rank* of a group action $G \curvearrowright X$ is the number of orbitals. -/
noncomputable def permRank (G X : Type*) [Group G] [MulAction G X] : ℕ :=
  Nat.card (Orbital G X)

lemma permRank_def (G X : Type*) [Group G] [MulAction G X] :
    permRank G X = Nat.card (Orbital G X) := rfl

/-- For a transitive group action $G \curvearrowright X$ and any base point $x_0 \in X$, the
orbitals of $G$ on $X \times X$ are in canonical bijection with the orbits of the point stabilizer
$G_{x_0}$ on $X$. -/
noncomputable def orbitalEquivStabilizerOrbits (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    Orbital G X ≃ MulAction.orbitRel.Quotient (MulAction.stabilizer G x₀) X where
  toFun := Quotient.lift (fun p : X × X ↦
      Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x₀) X)
        ((MulAction.exists_smul_eq G p.1 x₀).choose • p.2)) fun p₁ p₂ ⟨g, hg⟩ ↦ by
    apply Quotient.sound
    let g₁ := (MulAction.exists_smul_eq G p₁.1 x₀).choose
    let g₂ := (MulAction.exists_smul_eq G p₂.1 x₀).choose
    have hg₁ : g₁ • p₁.1 = x₀ := (MulAction.exists_smul_eq G p₁.1 x₀).choose_spec
    have hg₂ : g₂ • p₂.1 = x₀ := (MulAction.exists_smul_eq G p₂.1 x₀).choose_spec
    have h1 : g • p₂.1 = p₁.1 := congr_arg Prod.fst hg
    have h2 : g • p₂.2 = p₁.2 := congr_arg Prod.snd hg
    refine ⟨⟨g₁ * g * g₂⁻¹, ?_⟩, ?_⟩
    · calc (g₁ * g * g₂⁻¹) • x₀ = g₁ • g • g₂⁻¹ • (g₂ • p₂.1) := by rw [← hg₂, mul_smul, mul_smul]
        _ = x₀ := by rw [inv_smul_smul, h1, hg₁]
    · change (g₁ * g * g₂⁻¹) • (g₂ • p₂.2) = g₁ • p₁.2
      rw [mul_smul, mul_smul, inv_smul_smul, h2]
  invFun := Quotient.lift (fun y : X ↦ Quotient.mk (MulAction.orbitRel G (X × X)) (x₀, y))
    fun _ _ ⟨⟨g, hg⟩, hy⟩ ↦ Quotient.sound ⟨g, Prod.ext hg hy⟩
  left_inv ω := Quotient.inductionOn ω fun ⟨x, _⟩ ↦ Quotient.sound
    ⟨(MulAction.exists_smul_eq G x x₀).choose,
      Prod.ext (MulAction.exists_smul_eq G x x₀).choose_spec rfl⟩
  right_inv o := Quotient.inductionOn o fun _ ↦
    Quotient.sound ⟨⟨_, (MulAction.exists_smul_eq G x₀ x₀).choose_spec⟩, rfl⟩

lemma orbitalEquivStabilizerOrbits_def (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) (p : X × X) :
    orbitalEquivStabilizerOrbits G x₀ (Quotient.mk (MulAction.orbitRel G (X × X)) p) =
      Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x₀) X)
        ((MulAction.exists_smul_eq G p.1 x₀).choose • p.2) := rfl

@[simp] lemma orbitalEquivStabilizerOrbits_apply (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) (x y : X) :
    orbitalEquivStabilizerOrbits G x₀ (Quotient.mk (MulAction.orbitRel G (X × X)) (x, y)) =
      Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x₀) X)
        ((MulAction.exists_smul_eq G x x₀).choose • y) := rfl

@[simp] lemma orbitalEquivStabilizerOrbits_symm_apply (G : Type*) {X : Type*} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] (x₀ y : X) :
    (orbitalEquivStabilizerOrbits G x₀).symm
        (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x₀) X) y) =
      Quotient.mk (MulAction.orbitRel G (X × X)) (x₀, y) := rfl

/-- For any transitive action $G \curvearrowright X$ and $x_0 \in X$, the permutation rank equals
the number of orbits of the point stabilizer $G_{x_0}$ on $X$. -/
theorem permRank_eq_card_stabilizer_orbits (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    permRank G X = Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G x₀) X) :=
  Nat.card_congr (orbitalEquivStabilizerOrbits G x₀)

/-- **Orbital (Schurian) association scheme theorem**: the orbitals of any transitive group action
$G \curvearrowright X$ on a finite nonempty set $X$ form an association scheme with diagonal
relation `diagOrbital G X`. -/
theorem isAssociationScheme_orbital (G X : Type*) [Group G] [Fintype X] [DecidableEq X]
    [MulAction G X] [MulAction.IsPretransitive G X] [Nonempty X] [Fintype (Orbital G X)] :
    IsAssociationScheme (diagOrbital G X) (orbitalAdjMatrix G X) := by
  classical
  rw [funext (orbitalAdjMatrix_def G X), isAssociationScheme_relAdjMatrix_iff]
  refine ⟨fun ω ↦ MulAction.orbitRel.Quotient.nonempty_orbit ω,
    fun x y ↦ ⟨Quotient.mk _ (x, y), MulAction.orbitRel.Quotient.mem_orbit.mpr rfl,
      fun ω hω ↦ (MulAction.orbitRel.Quotient.mem_orbit.mp hω).symm⟩,
    ?_, fun ω ↦ ?_, fun ω₁ ω₂ ω₃ ↦ ?_⟩
  · ext ⟨x, y⟩
    simp only [MulAction.orbitRel.Quotient.mem_orbit, diagOrbital_def, Set.mem_ofPred_eq]
    constructor
    · intro h; obtain ⟨g, hg⟩ := Quotient.exact h
      exact (congr_arg Prod.fst hg).symm.trans (congr_arg Prod.snd hg)
    · rintro rfl; obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (Classical.arbitrary X) x
      exact Quotient.sound ⟨g, Prod.ext hg hg⟩
  · let p₀ : X × X := ω.out
    have hp₀ : Quotient.mk (MulAction.orbitRel G (X × X)) p₀ = ω := Quotient.out_eq ω
    refine ⟨Quotient.mk _ p₀.swap, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, MulAction.orbitRel.Quotient.mem_orbit, ← hp₀]
    constructor
    · intro h; obtain ⟨g, hg⟩ := Quotient.exact h
      exact Quotient.sound ⟨g, Prod.ext (congr_arg Prod.snd hg) (congr_arg Prod.fst hg)⟩
    · intro h; obtain ⟨g, hg⟩ := Quotient.exact h
      exact Quotient.sound ⟨g, Prod.ext (congr_arg Prod.snd hg) (congr_arg Prod.fst hg)⟩
  · let p₀ : X × X := ω₃.out
    refine ⟨(Set.toFinite {z : X | (p₀.1, z) ∈ MulAction.orbitRel.Quotient.orbit ω₁ ∧
      (z, p₀.2) ∈ MulAction.orbitRel.Quotient.orbit ω₂}).toFinset.card, fun x y hxy ↦ ?_⟩
    obtain ⟨g, hg⟩ := Quotient.exact
      ((MulAction.orbitRel.Quotient.mem_orbit.mp hxy).trans (Quotient.out_eq ω₃).symm)
    have hx : g • p₀.1 = x := congr_arg Prod.fst hg
    have hy : g • p₀.2 = y := congr_arg Prod.snd hg
    refine Finset.card_bij (fun z _ ↦ g⁻¹ • z) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ (MulAction.injective g⁻¹) h) (fun z' hz' ↦ ?_)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        MulAction.orbitRel.Quotient.mem_orbit] at hz ⊢
      have hx' : g⁻¹ • x = p₀.1 := by rw [← hx, inv_smul_smul]
      have hy' : g⁻¹ • y = p₀.2 := by rw [← hy, inv_smul_smul]
      exact ⟨hz.1 ▸ Quotient.sound ⟨g⁻¹, Prod.ext hx' rfl⟩,
        hz.2 ▸ Quotient.sound ⟨g⁻¹, Prod.ext rfl hy'⟩⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        MulAction.orbitRel.Quotient.mem_orbit] at hz'
      refine ⟨g • z', ?_, inv_smul_smul g z'⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, MulAction.orbitRel.Quotient.mem_orbit]
      exact ⟨hz'.1 ▸ Quotient.sound ⟨g, Prod.ext hx rfl⟩,
        hz'.2 ▸ Quotient.sound ⟨g, Prod.ext rfl hy⟩⟩

/-- The adjacency matrix of any $G$-invariant digraph belongs to the Bose--Mesner algebra of the
orbital association scheme of $G$. -/
theorem adjMatrix_mem_boseMesnerSubalgebra_orbital {G X : Type*} [Group G] [Fintype X]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] [Nonempty X]
    [Fintype (Orbital G X)] (D : Digraph X)
    (hinv : ∀ (g : G) (x y : X), D.Adj (g • x) (g • y) ↔ D.Adj x y) :
    adjMatrix D ℂ ∈ (isAssociationScheme_orbital G X).boseMesnerSubalgebra := by
  classical
  rw [(isAssociationScheme_orbital G X).mem_boseMesnerSubalgebra_iff]
  refine ⟨fun ω ↦ if D.Adj ω.out.1 ω.out.2 then 1 else 0, Matrix.ext fun x y ↦ ?_⟩
  let q : Orbital G X := Quotient.mk (MulAction.orbitRel G (X × X)) (x, y)
  rw [Matrix.sum_apply, Finset.sum_eq_single q]
  · have h1 : orbitalAdjMatrix G X q x y = 1 :=
      relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
    simp only [Matrix.smul_apply, smul_eq_mul, h1, mul_one, PaperLib.Digraph.adjMatrix_apply]
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hiff : D.Adj q.out.1 q.out.2 ↔ D.Adj x y := by
      rw [← congr_arg Prod.fst hg, ← congr_arg Prod.snd hg]; exact hinv g x y
    by_cases hadj : D.Adj x y <;> simp [hadj, hiff]
  · intro ω _ hne
    have hnot : (x, y) ∉ MulAction.orbitRel.Quotient.orbit ω := by
      rw [MulAction.orbitRel.Quotient.mem_orbit]; exact Ne.symm hne
    simp [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem hnot]
  · simp

/-- A matrix family $(A_i)_{i \in I}$ on $X$ is *vertex-transitive* if for every $u, v \in X$
there exists a permutation $\sigma \in \mathrm{Sym}(X)$ mapping $u$ to $v$ and preserving every
relation matrix entrywise ($A_i(\sigma(x), \sigma(y)) = A_i(x, y)$). -/
def IsVertexTransitiveScheme {X I : Type*} (A : I → Matrix X X ℂ) : Prop :=
  ∀ u v : X, ∃ σ : Equiv.Perm X, σ u = v ∧ ∀ i x y, A i (σ x) (σ y) = A i x y

lemma isVertexTransitiveScheme_def {X I : Type*} (A : I → Matrix X X ℂ) :
    IsVertexTransitiveScheme A =
      (∀ u v : X, ∃ σ : Equiv.Perm X, σ u = v ∧ ∀ i x y, A i (σ x) (σ y) = A i x y) := rfl

@[simp, grind =] theorem isVertexTransitiveScheme_iff {X I : Type*} {A : I → Matrix X X ℂ} :
    IsVertexTransitiveScheme A ↔
      ∀ u v : X, ∃ σ : Equiv.Perm X, σ u = v ∧ ∀ i x y, A i (σ x) (σ y) = A i x y := Iff.rfl

/-- Every orbital association scheme of a transitive group action is vertex-transitive. -/
theorem isVertexTransitiveScheme_orbital (G X : Type*) [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] :
    IsVertexTransitiveScheme (orbitalAdjMatrix G X) := by
  intro u v
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G u v
  refine ⟨MulAction.toPerm g, hg, fun ω x y ↦ ?_⟩
  change orbitalAdjMatrix G X ω (g • x) (g • y) = orbitalAdjMatrix G X ω x y
  have hmk : Quotient.mk (MulAction.orbitRel G (X × X)) (g • x, g • y) =
      Quotient.mk (MulAction.orbitRel G (X × X)) (x, y) :=
    Quotient.sound ⟨g, rfl⟩
  have hiff : (g • x, g • y) ∈ MulAction.orbitRel.Quotient.orbit ω ↔
      (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω := by
    simp only [MulAction.orbitRel.Quotient.mem_orbit, hmk]
  by_cases hm : (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω
  · rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_mem (hiff.mpr hm),
      relAdjMatrix_apply_of_mem hm]
  · rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem (mt hiff.mp hm),
      relAdjMatrix_apply_of_notMem hm]

/-- If every matrix in $S$ is invariant under simultaneous row-and-column permutation by
$\sigma \in \mathrm{Sym}(X)$, then every matrix in `coherentClosure S` is also $\sigma$-invariant.
-/
theorem coherentClosure_perm_invariant {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (Matrix X X ℂ)} (σ : Equiv.Perm X)
    (hS : ∀ M ∈ S, ∀ x y : X, M (σ x) (σ y) = M x y)
    {M : Matrix X X ℂ} (hM : M ∈ coherentClosure S) (x y : X) :
    M (σ x) (σ y) = M x y := by
  let invW : CoherentAlgebra X :=
    { toSubalgebra :=
        { carrier := {N : Matrix X X ℂ | ∀ a b : X, N (σ a) (σ b) = N a b}
          mul_mem' := fun {A B} hA hB a b ↦ by
            simp only [Matrix.mul_apply]
            rw [← Equiv.sum_comp σ (fun z ↦ A (σ a) z * B z (σ b))]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [hA a z, hB z b]
          one_mem' := fun a b ↦ by simp [Matrix.one_apply, σ.injective.eq_iff]
          add_mem' := fun hA hB a b ↦ by simp [hA a b, hB a b]
          zero_mem' := fun _ _ ↦ rfl
          algebraMap_mem' := fun r a b ↦ by
            simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, σ.injective.eq_iff] }
      allOnes_mem' := fun _ _ ↦ rfl
      transpose_mem' := fun _ hN a b ↦ hN b a
      hadamard_mem' := fun _ hA _ hB a b ↦ by simp [Matrix.hadamard_apply, hA a b, hB a b] }
  exact coherentClosure_le_iff (W := invW) |>.mpr hS hM x y

end AssociationScheme

/-- The automorphism group `D.Iso D` of a vertex-transitive digraph acts transitively on `V`. -/
lemma Digraph.IsVertexTransitive.isPretransitive_iso {V : Type*} {D : Digraph V}
    (hvt : D.IsVertexTransitive) : MulAction.IsPretransitive (D.Iso D) V :=
  ⟨fun u v ↦ hvt u v⟩

/-- For every finite nonempty vertex-transitive digraph $D$, the Weisfeiler--Leman rank is bounded
above by the permutation rank of its automorphism group `D.Iso D`. -/
theorem Digraph.IsVertexTransitive.wlRank_le_permRank {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} (hvt : D.IsVertexTransitive) :
    D.wlRank ≤ permRank (D.Iso D) V := by
  classical
  have _ : MulAction.IsPretransitive (D.Iso D) V := hvt.isPretransitive_iso
  let _ : Fintype (Orbital (D.Iso D) V) := Fintype.ofFinite _
  have hmem : adjMatrix D ℂ ∈ (isAssociationScheme_orbital (D.Iso D) V).boseMesnerSubmodule :=
    adjMatrix_mem_boseMesnerSubalgebra_orbital D fun φ _ _ ↦ φ.map_rel_iff
  rw [permRank_def, Nat.card_eq_fintype_card]
  exact D.wlRank_le_card_of_isAssociationScheme (isAssociationScheme_orbital (D.Iso D) V) hmem

/-- For any finite nonempty vertex-transitive digraph $D$, the canonical basis of
`coherentClosure {adjMatrix D ℂ}` forms a vertex-transitive association scheme of rank `D.wlRank`
in which $A(D)$ is a $\{0, 1\}$-sum of basis relations. -/
theorem Digraph.IsVertexTransitive.exists_isAssociationScheme_card_eq_wlRank.{u}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hvt : D.IsVertexTransitive) :
    ∃ (I : Type u) (_ : Fintype I) (i₀ : I) (A : I → Matrix V V ℂ) (S : Finset I),
      IsAssociationScheme i₀ A ∧ IsVertexTransitiveScheme A ∧
        adjMatrix D ℂ = ∑ i ∈ S, A i ∧ Fintype.card I = D.wlRank := by
  classical
  let W : CoherentAlgebra V := coherentClosure {adjMatrix D ℂ}
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  have hinv : ∀ (φ : D.Iso D) {M : Matrix V V ℂ}, M ∈ W → ∀ x y : V, M (φ x) (φ y) = M x y := by
    intro φ M hM x y
    refine coherentClosure_perm_invariant φ.toEquiv (fun N hN a b ↦ ?_) hM x y
    rw [Set.mem_singleton_iff.mp hN]
    simp [PaperLib.Digraph.adjMatrix_apply, φ.map_rel_iff]
  have hC : IsCoherentConfig W.basisAdj := W.isCoherentConfig_basisAdj
  let x₀ : V := Classical.arbitrary V
  let i₀ : Quotient W.pairSetoid := Quotient.mk W.pairSetoid (x₀, x₀)
  have hi₀ : W.basisAdj i₀ = 1 := by
    ext x y
    rw [CoherentAlgebra.basisAdj_def, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      obtain ⟨φ, hφ⟩ := hvt x₀ x
      refine relAdjMatrix_apply_of_mem (Quotient.sound fun M hM ↦ ?_)
      simpa [hφ] using hinv φ hM x₀ x₀
    · simp only [hxy, ↓reduceIte]
      refine relAdjMatrix_apply_of_notMem fun hmk ↦ ?_
      have h1 := Quotient.exact hmk (1 : Matrix V V ℂ) W.one_mem
      simp [Matrix.one_apply_ne hxy] at h1
  have hA : IsAssociationScheme i₀ W.basisAdj :=
    isAssociationScheme_iff_isCoherentConfig.mpr ⟨hC, hi₀⟩
  have hvtA : IsVertexTransitiveScheme W.basisAdj := by
    intro u v
    obtain ⟨φ, hφ⟩ := hvt u v
    refine ⟨φ.toEquiv, hφ, fun c x y ↦ ?_⟩
    change W.basisAdj c (φ x) (φ y) = W.basisAdj c x y
    let R : Set (V × V) := {p | Quotient.mk W.pairSetoid p = c}
    have hmk : Quotient.mk W.pairSetoid (φ x, φ y) = Quotient.mk W.pairSetoid (x, y) :=
      Quotient.sound fun M hM ↦ hinv φ hM x y
    have hR : (φ x, φ y) ∈ R ↔ (x, y) ∈ R := by simp [R, hmk]
    by_cases hm : (x, y) ∈ R
    · rw [CoherentAlgebra.basisAdj_def, relAdjMatrix_apply_of_mem (hR.mpr hm),
        relAdjMatrix_apply_of_mem hm]
    · rw [CoherentAlgebra.basisAdj_def, relAdjMatrix_apply_of_notMem (mt hR.mp hm),
        relAdjMatrix_apply_of_notMem hm]
  let S : Finset (Quotient W.pairSetoid) :=
    Finset.univ.filter fun c ↦ D.Adj c.out.1 c.out.2
  have hDmem : adjMatrix D ℂ ∈ W := subset_coherentClosure {adjMatrix D ℂ} rfl
  have hsum : adjMatrix D ℂ = ∑ c ∈ S, W.basisAdj c := by
    ext x y
    let q : Quotient W.pairSetoid := Quotient.mk W.pairSetoid (x, y)
    rw [Matrix.sum_apply, PaperLib.Digraph.adjMatrix_apply]
    have hq_eq : adjMatrix D ℂ q.out.1 q.out.2 = adjMatrix D ℂ x y :=
      Quotient.exact (Quotient.out_eq q) _ hDmem
    have hiff : D.Adj q.out.1 q.out.2 ↔ D.Adj x y := by
      by_cases h1 : D.Adj q.out.1 q.out.2 <;> by_cases h2 : D.Adj x y <;>
        simp [PaperLib.Digraph.adjMatrix_apply, h1, h2] at hq_eq ⊢
    by_cases hadj : D.Adj x y
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mpr hadj⟩
      simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · rw [CoherentAlgebra.basisAdj_def]
        exact (relAdjMatrix_apply_of_mem (show (x, y) ∈ _ from rfl)).symm
      · intro c _ hne
        rw [CoherentAlgebra.basisAdj_def]
        exact relAdjMatrix_apply_of_notMem (show (x, y) ∉ _ from Ne.symm hne)
      · intro h; exact absurd hqS h
    · have hqS : q ∉ S := by simp [S, hiff, hadj]
      simp only [hadj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hne : c ≠ q := fun h ↦ hqS (h ▸ hc)
      rw [CoherentAlgebra.basisAdj_def]
      exact relAdjMatrix_apply_of_notMem (show (x, y) ∉ _ from Ne.symm hne)
  have hcard : Fintype.card (Quotient W.pairSetoid) = D.wlRank := by
    rw [Digraph.wlRank_def, ← W.span_basisAdj,
      ← Module.finrank_eq_card_basis (Module.Basis.span hC.linearIndependent)]
  exact ⟨Quotient W.pairSetoid, inferInstance, i₀, W.basisAdj, S, hA, hvtA, hsum, hcard⟩

end OrbitalSchemes

/-! ### Section 3: Nontrivial Witnesses -/

section ConcreteWitnesses
namespace AssociationScheme

/-- Positive witness: `completeSchemeAdj (Fin 3)` is a coherent configuration on a nontrivial
vertex set. -/
theorem exists_isCoherentConfig :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (A : I → Matrix X X ℂ),
      IsCoherentConfig A :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, Fin 2, inferInstance, inferInstance,
    completeSchemeAdj (Fin 3),
    (isSymmAssociationScheme_completeSchemeAdj (Fin 3)).1.isCoherentConfig⟩

/-- Negative witness: on `Fin 3`, a symmetric $\{0, 1\}$-partition of $J_3$ containing $I_3$ that
fails `IsCoherentConfig`. -/
theorem exists_not_isCoherentConfig :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (A : I → Matrix X X ℂ),
      (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧ ∑ i, A i = allOnes X ℂ ∧
      ¬ IsCoherentConfig A := by
  obtain ⟨X, hFX, hDX, hNX, I, hFI, hNI, i₀, A, hzo, hne, hi₀, hsum, _, hnot⟩ :=
    exists_not_isAssociationScheme
  exact ⟨X, hFX, hDX, hNX, I, hFI, hNI, A, hzo, hne, hsum,
    fun hC ↦ hnot (isAssociationScheme_iff_isCoherentConfig.mpr ⟨hC, hi₀⟩)⟩

/-- Strict generality witness: the discrete coherent configuration of matrix units on `Fin 2`
satisfies `IsCoherentConfig` while no single basis matrix equals `1`. -/
theorem exists_isCoherentConfig_not_homogeneous :
    ∃ (A : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsCoherentConfig A ∧ ∀ i, A i ≠ 1 := by
  let A : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun p ↦ Matrix.of fun x y ↦ if (x, y) = p then 1 else 0
  refine ⟨A, ⟨fun p x y ↦ by dsimp [A]; split_ifs <;> simp, fun p h0 ↦ by
    simpa [A] using congr_fun (congr_fun h0 p.1) p.2,
    ⟨{(0, 0), (1, 1)}, by ext x y; fin_cases x <;> fin_cases y <;> simp [A]⟩,
    by ext x y; fin_cases x <;> fin_cases y <;> simp [A],
    fun p ↦ ⟨p.swap, by ext x y; fin_cases x <;> fin_cases y <;> simp [A, Prod.ext_iff, and_comm]⟩,
    fun p q ↦ ⟨fun r ↦ if p.2 = q.1 ∧ r = (p.1, q.2) then 1 else 0, by
      ext x y; simp only [A, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
        fin_cases x <;> fin_cases y <;> simp⟩⟩, fun p h1 ↦ ?_⟩
  rcases p with ⟨p1, p2⟩; fin_cases p1 <;> fin_cases p2
  · simpa [A] using congr_fun (congr_fun h1 1) 1
  · simpa [A] using congr_fun (congr_fun h1 0) 0
  · simpa [A] using congr_fun (congr_fun h1 0) 0
  · simpa [A] using congr_fun (congr_fun h1 0) 0

/-- Orbital witness on `ZMod 3`: the directed $3$-cycle digraph is vertex-transitive, its
Weisfeiler--Leman rank is bounded by the permutation rank of its automorphism group, and that
permutation rank equals $3$. -/
theorem exists_directedThreeCycle_wlRank_le_permRank :
    ∃ D : Digraph (ZMod 3), D.IsVertexTransitive ∧
      D.wlRank ≤ permRank (D.Iso D) (ZMod 3) ∧ permRank (D.Iso D) (ZMod 3) = 3 := by
  let D : Digraph (ZMod 3) := ⟨fun x y ↦ y - x = 1⟩
  have hvt : D.IsVertexTransitive := fun u v ↦
    ⟨{ toEquiv := Equiv.addRight (v - u)
       map_rel_iff' := fun {a b} ↦ by
         change (b + (v - u)) - (a + (v - u)) = 1 ↔ b - a = 1; ring_nf }, by simp⟩
  have _ : MulAction.IsPretransitive (D.Iso D) (ZMod 3) := hvt.isPretransitive_iso
  have hstab : ∀ φ : MulAction.stabilizer (D.Iso D) (0 : ZMod 3), ∀ x : ZMod 3, φ.1 x = x := by
    intro ⟨φ, hφ0⟩ x
    have h0 : φ 0 = 0 := hφ0
    have h1 : φ 1 = 1 := by
      have hadj : D.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr (by decide)
      rw [h0] at hadj; change φ 1 - 0 = 1 at hadj; simpa using hadj
    have h2 : φ 2 = 2 := by
      have hadj : D.Adj (φ 1) (φ 2) := φ.map_rel_iff.mpr (by decide)
      rw [h1] at hadj; change φ 2 - 1 = 1 at hadj
      calc φ 2 = (φ 2 - 1) + 1 := by ring
        _ = 1 + 1 := by rw [hadj]
        _ = 2 := by decide
    fin_cases x <;> assumption
  have hcard : permRank (D.Iso D) (ZMod 3) = 3 := by
    rw [permRank_eq_card_stabilizer_orbits (D.Iso D) (0 : ZMod 3)]
    have e : MulAction.orbitRel.Quotient (MulAction.stabilizer (D.Iso D) (0 : ZMod 3)) (ZMod 3) ≃
        ZMod 3 :=
      { toFun := Quotient.lift id fun x y ⟨g, hg⟩ ↦ by
          change g.1 y = x at hg; rw [hstab g y] at hg; exact hg.symm
        invFun := Quotient.mk _, left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨D, hvt, hvt.wlRank_le_permRank, hcard⟩

/-- Positive and negative `[Nontrivial]` witnesses for `AssociationScheme.IsVertexTransitiveScheme`:
`completeSchemeAdj (Fin 3)` is vertex-transitive, whereas the matrix-unit coherent configuration on
`Fin 2` is not vertex-transitive. -/
theorem exists_isVertexTransitiveScheme_and_not :
    (Nontrivial (Fin 3) ∧ IsVertexTransitiveScheme (completeSchemeAdj (Fin 3))) ∧
    (Nontrivial (Fin 2) ∧ ∃ A : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      IsCoherentConfig A ∧ ¬ IsVertexTransitiveScheme A) := by
  refine ⟨⟨inferInstance, fun u v ↦ ⟨Equiv.swap u v, Equiv.swap_apply_left u v, fun i x y ↦ ?_⟩⟩,
    ⟨inferInstance, fun p ↦ Matrix.of fun x y ↦ if (x, y) = p then 1 else 0, ?_, ?_⟩⟩
  · fin_cases i <;> simp [Matrix.one_apply, allOnes_apply, (Equiv.swap u v).injective.eq_iff]
  · refine ⟨fun p x y ↦ by dsimp; split_ifs <;> simp, fun p h0 ↦ by
      simpa using congr_fun (congr_fun h0 p.1) p.2,
      ⟨{(0, 0), (1, 1)}, by ext x y; fin_cases x <;> fin_cases y <;> simp⟩,
      by ext x y; fin_cases x <;> fin_cases y <;> simp,
      fun p ↦ ⟨p.swap, by ext x y; fin_cases x <;> fin_cases y <;> simp [Prod.ext_iff, and_comm]⟩,
      fun p q ↦ ⟨fun r ↦ if p.2 = q.1 ∧ r = (p.1, q.2) then 1 else 0, by
        ext x y; simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
          fin_cases x <;> fin_cases y <;> simp⟩⟩
  · intro hvt
    obtain ⟨σ, hσ01, hpres⟩ := hvt 0 1
    have h := hpres (0, 0) 0 0
    simp [hσ01] at h

end AssociationScheme
end ConcreteWitnesses
