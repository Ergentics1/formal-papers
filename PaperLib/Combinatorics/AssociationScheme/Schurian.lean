module

public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig

/-!
# Schurian Association Schemes and Coherent Configurations

Schurian (group-orbital) matrix families, their automorphism groups, and Weisfeiler--Leman closures.

## Main declarations

* `AssociationScheme.IsSchurianScheme`, `SchemeAut`, `subgroup_le_schemeAut_of_orbital`,
  `IsSchurianScheme.isPretransitive_schemeAut`, `IsSchurianScheme.isVertexTransitiveScheme`,
  `isSchurianScheme_orbital`, `isSchurianScheme_completeSchemeAdj`
* `Digraph.digraphAutSubgroup`, `Digraph.isVertexTransitive_iff_isPretransitive_digraphAutSubgroup`
* `AssociationScheme.schemeAut_eq_digraphAutSubgroup_of_coherentClosure_eq`,
  `AssociationScheme.not_isSchurianScheme_of_coherentClosure_eq_of_not_isVertexTransitive`,
  `AssociationScheme.exists_not_isSchurianScheme_coherentConfig`
-/

public section

open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)
namespace AssociationScheme

/-- A matrix family `(A_i)_{i ∈ I}` on `X` is *Schurian* if it coincides, up to index
bijection, with the orbital adjacency matrices of some permutation subgroup `G ≤ Equiv.Perm X`. -/
@[expose] def IsSchurianScheme {X I : Type*} (A : I → Matrix X X ℂ) : Prop :=
  ∃ (G : Subgroup (Equiv.Perm X)) (e : I ≃ Orbital G X), ∀ i : I, A i = orbitalAdjMatrix G X (e i)

/-- Definitional unfolding of `AssociationScheme.IsSchurianScheme`. -/
lemma isSchurianScheme_def {X I : Type*} (A : I → Matrix X X ℂ) :
    IsSchurianScheme A = (∃ (G : Subgroup (Equiv.Perm X)) (e : I ≃ Orbital G X),
      ∀ i : I, A i = orbitalAdjMatrix G X (e i)) := rfl

/-- Characterization of `AssociationScheme.IsSchurianScheme`. -/
@[simp, grind =] theorem isSchurianScheme_iff {X I : Type*} {A : I → Matrix X X ℂ} :
    IsSchurianScheme A ↔ ∃ (G : Subgroup (Equiv.Perm X)) (e : I ≃ Orbital G X),
      ∀ i : I, A i = orbitalAdjMatrix G X (e i) := Iff.rfl

/-- The automorphism subgroup of `(A_i)_{i ∈ I}`, preserving every `A i` entrywise. -/
@[expose] def SchemeAut {X I : Type*} (A : I → Matrix X X ℂ) : Subgroup (Equiv.Perm X) where
  carrier := {σ : Equiv.Perm X | ∀ i x y, A i (σ x) (σ y) = A i x y}
  one_mem' _ _ _ := rfl
  mul_mem' {σ τ} hσ hτ i x y := (hσ i (τ x) (τ y)).trans (hτ i x y)
  inv_mem' {σ} hσ i x y := by simpa using (hσ i (σ⁻¹ x) (σ⁻¹ y)).symm

/-- Membership characterization of `AssociationScheme.SchemeAut`. -/
@[simp, grind =] lemma mem_schemeAut_iff {X I : Type*} {A : I → Matrix X X ℂ}
    {σ : Equiv.Perm X} : σ ∈ SchemeAut A ↔ ∀ i x y, A i (σ x) (σ y) = A i x y := Iff.rfl

/-- A matrix family is vertex-transitive iff `SchemeAut A` acts transitively on `X`. -/
theorem isVertexTransitiveScheme_iff_isPretransitive_schemeAut {X I : Type*}
    {A : I → Matrix X X ℂ} :
    IsVertexTransitiveScheme A ↔ MulAction.IsPretransitive (SchemeAut A) X :=
  ⟨fun hvt ↦ ⟨fun u v ↦ let ⟨σ, hσu, hpres⟩ := hvt u v; ⟨⟨σ, hpres⟩, hσu⟩⟩,
    fun htr u v ↦ let ⟨⟨σ, hσ⟩, hσu⟩ := htr.exists_smul_eq u v; ⟨σ, hσu, hσ⟩⟩

private lemma orbitalAdjMatrix_smul_apply {G X : Type*} [Group G] [MulAction G X]
    (ω : Orbital G X) (g : G) (x y : X) :
    orbitalAdjMatrix G X ω (g • x) (g • y) = orbitalAdjMatrix G X ω x y := by
  have hiff : (g • x, g • y) ∈ MulAction.orbitRel.Quotient.orbit ω ↔
      (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω := by
    simp only [MulAction.orbitRel.Quotient.mem_orbit, show Quotient.mk (MulAction.orbitRel G
      (X × X)) (g • x, g • y) = Quotient.mk _ (x, y) from Quotient.sound ⟨g, rfl⟩]
  rw [orbitalAdjMatrix_def]; by_cases hm : (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω
  · rw [relAdjMatrix_apply_of_mem (hiff.mpr hm), relAdjMatrix_apply_of_mem hm]
  · rw [relAdjMatrix_apply_of_notMem (mt hiff.mp hm), relAdjMatrix_apply_of_notMem hm]

/-- Any subgroup `G ≤ Equiv.Perm X` whose orbitals realize `A` is contained in `SchemeAut A`. -/
theorem subgroup_le_schemeAut_of_orbital {X I : Type*} {G : Subgroup (Equiv.Perm X)}
    {A : I → Matrix X X ℂ} {e : I → Orbital G X}
    (hA : ∀ i : I, A i = orbitalAdjMatrix G X (e i)) : G ≤ SchemeAut A := fun g hg ↦ by
  rw [mem_schemeAut_iff]; intro i x y; rw [hA i]
  exact orbitalAdjMatrix_smul_apply (e i) (⟨g, hg⟩ : G) x y

/-- If an orbital `ω₀` of `G ↷ X` has adjacency matrix `1`, then `G` acts transitively on `X`. -/
theorem isPretransitive_of_orbital_of_diag_eq_one {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] {ω₀ : Orbital G X} (hω₀ : orbitalAdjMatrix G X ω₀ = 1) :
    MulAction.IsPretransitive G X := ⟨fun u v ↦ by
  have hmem : ∀ z : X, (z, z) ∈ MulAction.orbitRel.Quotient.orbit ω₀ := fun z ↦ by
    by_contra hz; exact zero_ne_one ((orbitalAdjMatrix_def G X ω₀ ▸
      relAdjMatrix_apply_of_notMem hz).symm.trans (by rw [hω₀, Matrix.one_apply_eq]))
  obtain ⟨g, hg⟩ := Quotient.exact ((MulAction.orbitRel.Quotient.mem_orbit.mp (hmem v)).trans
    (MulAction.orbitRel.Quotient.mem_orbit.mp (hmem u)).symm)
  exact ⟨g, congr_arg Prod.fst hg⟩⟩

/-- `SchemeAut A` of a Schurian matrix family with a diagonal matrix `1` acts transitively. -/
theorem IsSchurianScheme.isPretransitive_schemeAut {X I : Type*} [DecidableEq X]
    {A : I → Matrix X X ℂ} (hS : IsSchurianScheme A) {i₀ : I} (hi₀ : A i₀ = 1) :
    MulAction.IsPretransitive (SchemeAut A) X := by
  obtain ⟨G, e, hA⟩ := hS
  have hG := isPretransitive_of_orbital_of_diag_eq_one ((hA i₀).symm.trans hi₀)
  exact ⟨fun u v ↦ let ⟨⟨g, hg⟩, h⟩ := hG.exists_smul_eq u v
    ⟨⟨g, subgroup_le_schemeAut_of_orbital hA hg⟩, h⟩⟩

/-- Every Schurian matrix family containing the identity matrix is vertex-transitive. -/
theorem IsSchurianScheme.isVertexTransitiveScheme {X I : Type*} [DecidableEq X]
    {A : I → Matrix X X ℂ} (hS : IsSchurianScheme A) {i₀ : I} (hi₀ : A i₀ = 1) :
    IsVertexTransitiveScheme A :=
  isVertexTransitiveScheme_iff_isPretransitive_schemeAut.mpr (hS.isPretransitive_schemeAut hi₀)

/-- Every orbital family `orbitalAdjMatrix G X` of any group action `G ↷ X` is Schurian,
realized by the permutation image `(MulAction.toPermHom G X).range`. -/
theorem isSchurianScheme_orbital (G X : Type*) [Group G] [MulAction G X] :
    IsSchurianScheme (orbitalAdjMatrix G X) := by
  let H : Subgroup (Equiv.Perm X) := (MulAction.toPermHom G X).range
  have hrel : ∀ p₁ p₂ : X × X, MulAction.orbitRel G (X × X) p₁ p₂ ↔
      MulAction.orbitRel H (X × X) p₁ p₂ := fun _ _ ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨⟨MulAction.toPerm g, g, rfl⟩, hg⟩, fun ⟨⟨_, g, rfl⟩, hg⟩ ↦ ⟨g, hg⟩⟩
  let e : Orbital G X ≃ Orbital H X :=
    { toFun := Quotient.lift (Quotient.mk _) fun _ _ hp ↦ Quotient.sound ((hrel _ _).mp hp)
      invFun := Quotient.lift (Quotient.mk _) fun _ _ hp ↦ Quotient.sound ((hrel _ _).mpr hp)
      left_inv := fun ω ↦ Quotient.inductionOn ω fun _ ↦ rfl
      right_inv := fun ω ↦ Quotient.inductionOn ω fun _ ↦ rfl }
  refine ⟨H, e, fun ω ↦ ?_⟩; rw [orbitalAdjMatrix_def, orbitalAdjMatrix_def]; congr 1; ext p
  refine Quotient.inductionOn ω fun q ↦ ?_; simp only [MulAction.orbitRel.Quotient.mem_orbit, e]
  exact Quotient.eq.trans ((hrel p q).trans Quotient.eq.symm)

end AssociationScheme

namespace Digraph

/-- The automorphism group of a digraph `D` viewed as a subgroup of `Equiv.Perm W`. -/
@[expose] def digraphAutSubgroup {W : Type*} (D : Digraph W) : Subgroup (Equiv.Perm W) where
  carrier := {σ : Equiv.Perm W | ∀ x y : W, D.Adj (σ x) (σ y) ↔ D.Adj x y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x y := (hσ (τ x) (τ y)).trans (hτ x y)
  inv_mem' {σ} hσ x y := by simpa using (hσ (σ⁻¹ x) (σ⁻¹ y)).symm

/-- Membership characterization of `Digraph.digraphAutSubgroup`. -/
@[simp, grind =] lemma mem_digraphAutSubgroup_iff {W : Type*} {D : Digraph W}
    {σ : Equiv.Perm W} : σ ∈ D.digraphAutSubgroup ↔ ∀ x y : W, D.Adj (σ x) (σ y) ↔ D.Adj x y :=
  Iff.rfl

/-- `D` is vertex-transitive if and only if `D.digraphAutSubgroup` acts transitively on `W`. -/
theorem isVertexTransitive_iff_isPretransitive_digraphAutSubgroup {W : Type*} (D : Digraph W) :
    D.IsVertexTransitive ↔ MulAction.IsPretransitive D.digraphAutSubgroup W :=
  ⟨fun hvt ↦ ⟨fun u v ↦ let ⟨φ, hφ⟩ := hvt u v; ⟨⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff⟩, hφ⟩⟩,
    fun htr u v ↦ let ⟨⟨σ, hσ⟩, hσu⟩ := htr.exists_smul_eq u v; ⟨⟨σ, fun {a b} ↦ hσ a b⟩, hσu⟩⟩

end Digraph

namespace AssociationScheme

/-- If the Weisfeiler--Leman coherent closure of `D` coincides with the Bose--Mesner coherent
algebra of an association scheme `A`, then `SchemeAut A = D.digraphAutSubgroup`. -/
theorem schemeAut_eq_digraphAutSubgroup_of_coherentClosure_eq {X I : Type*} [Fintype X]
    [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) {D : Digraph X}
    (hWL : coherentClosure {adjMatrix D ℂ} = hA.boseMesnerCoherentAlgebra) :
    SchemeAut A = D.digraphAutSubgroup := by
  classical
  ext σ; rw [mem_schemeAut_iff, Digraph.mem_digraphAutSubgroup_iff]; constructor
  · intro hσ x y
    obtain ⟨c, hc⟩ := (hA.mem_boseMesnerCoherentAlgebra_iff.trans
      hA.mem_boseMesnerSubmodule_iff).mp (hWL ▸ subset_coherentClosure {adjMatrix D ℂ} rfl)
    have hmat : adjMatrix D ℂ (σ x) (σ y) = adjMatrix D ℂ x y := by
      rw [hc]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hσ i x y]
    simp only [adjMatrix_apply] at hmat
    by_cases h1 : D.Adj (σ x) (σ y) <;> by_cases h2 : D.Adj x y <;> simp_all
  · intro hσ i x y
    refine coherentClosure_perm_invariant σ (fun N hN a b ↦ ?_)
      (hWL ▸ hA.mem_boseMesnerCoherentAlgebra_iff.mpr (hA.apply_mem_boseMesnerSubmodule i)) x y
    rw [Set.mem_singleton_iff.mp hN]; simp [adjMatrix_apply, hσ a b]

/-- If the Weisfeiler--Leman coherent closure of a non-vertex-transitive digraph `D` equals the
Bose--Mesner coherent algebra of an association scheme `A`, then `A` is not Schurian. -/
theorem not_isSchurianScheme_of_coherentClosure_eq_of_not_isVertexTransitive {X I : Type*}
    [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) {D : Digraph X}
    (hWL : coherentClosure {adjMatrix D ℂ} = hA.boseMesnerCoherentAlgebra)
    (hnot : ¬ D.IsVertexTransitive) : ¬ IsSchurianScheme A := by
  intro hS; have htr := hS.isPretransitive_schemeAut hA.apply_i₀
  rw [schemeAut_eq_digraphAutSubgroup_of_coherentClosure_eq hA hWL] at htr
  exact hnot ((Digraph.isVertexTransitive_iff_isPretransitive_digraphAutSubgroup D).mpr htr)

private lemma top_perm_orbit_iff {X : Type*} (p q : X × X) :
    MulAction.orbitRel (⊤ : Subgroup (Equiv.Perm X)) (X × X) p q ↔
      (p.1 = p.2 ↔ q.1 = q.2) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ by subst hg; simp, fun h ↦ ?_⟩
  by_cases hp : p.1 = p.2
  · obtain ⟨x, x'⟩ := p; obtain ⟨y, y'⟩ := q; dsimp at hp
    have hq : y = y' := h.mp hp; subst hp; subst hq
    exact ⟨⟨Equiv.swap y x, trivial⟩, by change (Equiv.swap y x y, Equiv.swap y x y) = _; simp⟩
  · have hq : q.1 ≠ q.2 := fun hq' ↦ hp (h.mpr hq')
    let σ₁ := Equiv.swap q.1 p.1; let σ₂ := Equiv.swap (σ₁ q.2) p.2
    refine ⟨⟨σ₂ * σ₁, trivial⟩, Prod.ext ?_ (Equiv.swap_apply_left (σ₁ q.2) p.2)⟩
    change σ₂ (σ₁ q.1) = p.1; rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (by simpa [σ₁] using (σ₁.injective.ne hq.symm).symm) hp

/-- The complete-graph association scheme `completeSchemeAdj X` on any nontrivial type `X` is
Schurian, realized by `(⊤ : Subgroup (Equiv.Perm X))`. -/
theorem isSchurianScheme_completeSchemeAdj (X : Type*) [DecidableEq X] [Nontrivial X] :
    IsSchurianScheme (completeSchemeAdj X) := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  let G : Subgroup (Equiv.Perm X) := ⊤
  let e : Fin 2 ≃ Orbital G X :=
    { toFun := fun i ↦ Quotient.mk _ (if i = 0 then (x₀, x₀) else (x₀, y₀))
      invFun := Quotient.lift (fun p : X × X ↦ if p.1 = p.2 then (0 : Fin 2) else 1) fun p q h ↦
        by have hiff := (top_perm_orbit_iff p q).mp h; by_cases hp : p.1 = p.2 <;>
          simp [hp, hiff.mp, mt hiff.mpr]
      left_inv := fun i ↦ by fin_cases i <;> simp [hxy₀]
      right_inv := fun ω ↦ Quotient.inductionOn ω fun p ↦ Quotient.sound <| by
        by_cases hp : p.1 = p.2 <;> simp [hp, hxy₀, top_perm_orbit_iff] }
  have horb : ∀ (a b x y : X), (x, y) ∈ MulAction.orbitRel.Quotient.orbit
      (Quotient.mk (MulAction.orbitRel G (X × X)) (a, b)) ↔ (x = y ↔ a = b) := fun a b x y ↦ by
    rw [MulAction.orbitRel.Quotient.mem_orbit, Quotient.eq, top_perm_orbit_iff]
  refine ⟨G, e, fun i ↦ ?_⟩; ext x y; fin_cases i
  · have hm : (x, y) ∈ MulAction.orbitRel.Quotient.orbit (e 0) ↔ x = y := by
      simpa [e] using horb x₀ x₀ x y
    change completeSchemeAdj X 0 x y = orbitalAdjMatrix G X (e 0) x y
    rw [completeSchemeAdj_zero, Matrix.one_apply, orbitalAdjMatrix_def]
    by_cases hxy : x = y
    · rw [relAdjMatrix_apply_of_mem (hm.mpr hxy)]; simp [hxy]
    · rw [relAdjMatrix_apply_of_notMem (mt hm.mp hxy)]; simp [hxy]
  · have hm : (x, y) ∈ MulAction.orbitRel.Quotient.orbit (e 1) ↔ x ≠ y := by
      simpa [e, hxy₀] using horb x₀ y₀ x y
    change completeSchemeAdj X 1 x y = orbitalAdjMatrix G X (e 1) x y
    rw [completeSchemeAdj_one, Matrix.sub_apply, allOnes_apply, Matrix.one_apply,
      orbitalAdjMatrix_def]
    by_cases hxy : x = y
    · rw [relAdjMatrix_apply_of_notMem (mt hm.mp (not_not.mpr hxy))]; simp [hxy]
    · rw [relAdjMatrix_apply_of_mem (hm.mpr hxy)]; simp [hxy]

private def latinClass {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) : Fin 5 :=
  if p = q then 0 else if p.1 = q.1 then 1 else if p.2 = q.2 then 2
  else if L p.1 p.2 = L q.1 q.2 then 3 else 4

private lemma latinClass_zero_iff {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L p q = 0 ↔ p = q := by unfold latinClass; split_ifs <;> simp_all

private lemma latinClass_one_iff {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L p q = 1 ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  unfold latinClass; split_ifs <;> simp_all [Prod.ext_iff]

private lemma latinClass_two_iff {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L p q = 2 ↔ p.1 ≠ q.1 ∧ p.2 = q.2 := by
  unfold latinClass; split_ifs <;> simp_all [Prod.ext_iff]

private lemma latinClass_three_iff {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L p q = 3 ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ L p.1 p.2 = L q.1 q.2 := by
  unfold latinClass; split_ifs <;> simp_all [Prod.ext_iff]

private lemma latinClass_four_iff {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L p q = 4 ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ L p.1 p.2 ≠ L q.1 q.2 := by
  unfold latinClass; split_ifs <;> simp_all [Prod.ext_iff]

private lemma latinClass_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (p q : Fin n × Fin n) :
    latinClass L q p = latinClass L p q := by
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    by_cases h3 : L p.1 p.2 = L q.1 q.2 <;> simp [latinClass, Prod.ext_iff, h1, h2, h3, eq_comm]

private noncomputable def latinSchemeAdj {n : ℕ} (L : Fin n → Fin n → Fin n) (k : Fin 5) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  relAdjMatrix ℂ {pq | latinClass L pq.1 pq.2 = k}

private lemma latinSchemeAdj_apply_eq_one {n : ℕ} (L : Fin n → Fin n → Fin n) (k : Fin 5)
    (p q : Fin n × Fin n) : latinSchemeAdj L k p q = 1 ↔ latinClass L p q = k := by
  by_cases h : latinClass L p q = k <;> simp [latinSchemeAdj, h, zero_ne_one]

private lemma latinSchemeAdj_apply_ite {n : ℕ} (L : Fin n → Fin n → Fin n) (k : Fin 5)
    (p q : Fin n × Fin n) : latinSchemeAdj L k p q = if latinClass L p q = k then 1 else 0 := by
  by_cases h : latinClass L p q = k <;> simp [latinSchemeAdj, h]

private lemma latinSchemeAdj_zero {n : ℕ} (L : Fin n → Fin n → Fin n) :
    latinSchemeAdj L 0 = 1 := by
  ext p q; by_cases hpq : p = q <;>
    simp [latinSchemeAdj_apply_ite, latinClass_zero_iff, Matrix.one_apply, hpq]

private lemma latinSchemeAdj_isSymm {n : ℕ} (L : Fin n → Fin n → Fin n) (k : Fin 5) :
    (latinSchemeAdj L k)ᵀ = latinSchemeAdj L k := by
  rw [latinSchemeAdj, transpose_relAdjMatrix]; congr 1; ext ⟨p, q⟩; simp [latinClass_symm]

private lemma latinSchemeAdj_submatrix_swap {n : ℕ} (L : Fin n → Fin n → Fin n) (k k' : Fin 5)
    (hk : k' = if k = 1 then 2 else if k = 2 then 1 else k) :
    (latinSchemeAdj (fun r c ↦ L c r) k).submatrix (Equiv.prodComm (Fin n) (Fin n))
        (Equiv.prodComm (Fin n) (Fin n)) = latinSchemeAdj L k' := by
  subst hk; ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap, latinSchemeAdj_apply_ite]
  by_cases h1 : r₁ = r₂ <;> by_cases h2 : c₁ = c₂ <;> by_cases h3 : L r₁ c₁ = L r₂ c₂ <;>
    fin_cases k <;> simp [latinClass, h1, h2, h3]

private lemma latinSchemeAdj_swap_mul {n : ℕ} (L : Fin n → Fin n → Fin n) (i j i' j' : Fin 5)
    (hi : i' = if i = 1 then 2 else if i = 2 then 1 else i)
    (hj : j' = if j = 1 then 2 else if j = 2 then 1 else j)
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (h : latinSchemeAdj (fun r c ↦ L c r) i * latinSchemeAdj (fun r c ↦ L c r) j = M) :
    latinSchemeAdj L i' * latinSchemeAdj L j' =
      M.submatrix (Equiv.prodComm (Fin n) (Fin n)) (Equiv.prodComm (Fin n) (Fin n)) := by
  let s := Equiv.prodComm (Fin n) (Fin n)
  rw [← latinSchemeAdj_submatrix_swap L i i' hi, ← latinSchemeAdj_submatrix_swap L j j' hj,
    Matrix.submatrix_mul_equiv _ _ s s s, h]

private noncomputable def latinRowEquiv {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hrow : ∀ r, Function.Bijective (L r)) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (p.1, L p.1 p.2)
  invFun q := (q.1, (Equiv.ofBijective (L q.1) (hrow q.1)).symm q.2)
  left_inv p := Prod.ext rfl ((Equiv.ofBijective (L p.1) (hrow p.1)).symm_apply_apply p.2)
  right_inv q := Prod.ext rfl ((Equiv.ofBijective (L q.1) (hrow q.1)).apply_symm_apply q.2)

private lemma latinSchemeAdj_submatrix_rowEquiv {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hrow : ∀ r, Function.Bijective (L r)) (hcol : ∀ c, Function.Bijective (fun r ↦ L r c))
    (k k' : Fin 5) (hk : k' = if k = 2 then 3 else if k = 3 then 2 else k) :
    (latinSchemeAdj (fun r s ↦ (Equiv.ofBijective (L r) (hrow r)).symm s) k).submatrix
      (latinRowEquiv L hrow) (latinRowEquiv L hrow) = latinSchemeAdj L k' := by
  subst hk; ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  simp only [Matrix.submatrix_apply, latinSchemeAdj_apply_ite]
  by_cases h1 : r₁ = r₂ <;> by_cases h2 : c₁ = c₂
  · subst h1 h2; fin_cases k <;> simp [latinClass, latinRowEquiv]
  · subst h1; have h3 : L r₁ c₁ ≠ L r₁ c₂ := fun h ↦ h2 ((hrow r₁).injective h)
    fin_cases k <;> simp [latinClass, latinRowEquiv, h2, h3, Prod.ext_iff]
  · subst h2; have h3 : L r₁ c₁ ≠ L r₂ c₁ := fun h ↦ h1 ((hcol c₁).injective h)
    fin_cases k <;> simp [latinClass, latinRowEquiv, h1, h3, Prod.ext_iff]
  · by_cases h3 : L r₁ c₁ = L r₂ c₂ <;>
      fin_cases k <;> simp [latinClass, latinRowEquiv, h1, h2, h3, Prod.ext_iff]

private lemma sum_fin_ne_eq {n : ℕ} (a : Fin n) :
    (∑ x : Fin n, if x = a then (0 : ℂ) else 1) = (n : ℂ) - 1 := by
  simp only [show ∀ x : Fin n, (if x = a then (0 : ℂ) else 1) = 1 - if x = a then 1 else 0 from
    fun x ↦ by split_ifs <;> norm_num, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_ne₂_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (∑ x : Fin n, if x = a then (0 : ℂ) else if x = b then 0 else 1) = (n : ℂ) - 2 := by
  have h : ∀ x : Fin n, (if x = a then (0 : ℂ) else if x = b then 0 else 1) =
      1 - (if x = a then 1 else 0) - if x = b then 1 else 0 := fun x ↦ by
    split_ifs with h1 h2; { exact absurd (h1.symm.trans h2) hab }; all_goals norm_num
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma latinSchemeAdj_mul_1_1 {n : ℕ} (L : Fin n → Fin n → Fin n) :
    latinSchemeAdj L 1 * latinSchemeAdj L 1 =
      ((n : ℂ) - 1) • latinSchemeAdj L 0 + ((n : ℂ) - 2) • latinSchemeAdj L 1 := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    latinSchemeAdj_apply_ite, latinClass_one_iff, latinClass_zero_iff, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r₁ (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
  by_cases hr : r₁ = r₂; swap; · simp [hr]
  subst hr; by_cases hc : c₁ = c₂
  · subst hc; rw [show ((n : ℂ) - 1) * (if (r₁, c₁) = (r₁, c₁) then 1 else 0) + ((n : ℂ) - 2) *
      (if r₁ = r₁ ∧ c₁ ≠ c₁ then 1 else 0) = (n : ℂ) - 1 by simp, ← sum_fin_ne_eq c₁]
    exact Finset.sum_congr rfl fun c _ ↦ if h : c = c₁ then by simp [h] else by simp [h, Ne.symm h]
  · rw [show ((n : ℂ) - 1) * (if (r₁, c₁) = (r₁, c₂) then 1 else 0) + ((n : ℂ) - 2) *
      (if r₁ = r₁ ∧ c₁ ≠ c₂ then 1 else 0) = (n : ℂ) - 2 by simp [hc], ← sum_fin_ne₂_eq hc]
    exact Finset.sum_congr rfl fun c _ ↦ if h1 : c = c₁ then by simp [h1]
      else if h2 : c = c₂ then by simp [h2] else by simp [h1, h2, Ne.symm h1]

private lemma latinSchemeAdj_mul_1_2 {n : ℕ} (L : Fin n → Fin n → Fin n) :
    latinSchemeAdj L 1 * latinSchemeAdj L 2 = latinSchemeAdj L 3 + latinSchemeAdj L 4 := by
  ext p q; simp only [Matrix.mul_apply, Fintype.sum_prod_type, latinSchemeAdj_apply_ite,
    latinClass_one_iff, latinClass_two_iff, latinClass_three_iff, latinClass_four_iff,
    Matrix.add_apply]
  rw [Finset.sum_eq_single p.1 (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp),
    Finset.sum_eq_single q.2 (fun c _ hc ↦ by simp [hc]) (by simp)]
  by_cases hr : p.1 = q.1 <;> by_cases hc : p.2 = q.2 <;>
    by_cases hL : L p.1 p.2 = L q.1 q.2 <;> simp [hr, hc, hL]

private lemma latinSchemeAdj_mul_1_3 {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hrow : ∀ r, Function.Bijective (L r)) (hcol : ∀ c, Function.Bijective (fun r ↦ L r c)) :
    latinSchemeAdj L 1 * latinSchemeAdj L 3 = latinSchemeAdj L 2 + latinSchemeAdj L 4 := by
  let ψ := latinRowEquiv L hrow
  have h := congr_arg (·.submatrix ψ ψ)
    (latinSchemeAdj_mul_1_2 fun r s ↦ (Equiv.ofBijective (L r) (hrow r)).symm s)
  simp only [← Matrix.submatrix_mul_equiv _ _ ψ ψ ψ, Matrix.submatrix_add, Pi.add_apply] at h
  rwa [latinSchemeAdj_submatrix_rowEquiv L hrow hcol 1 1 (by decide),
    latinSchemeAdj_submatrix_rowEquiv L hrow hcol 2 3 (by decide),
    latinSchemeAdj_submatrix_rowEquiv L hrow hcol 3 2 (by decide),
    latinSchemeAdj_submatrix_rowEquiv L hrow hcol 4 4 (by decide)] at h

private lemma latinSchemeAdj_mul_allOnes_1 {n : ℕ} (L : Fin n → Fin n → Fin n) :
    latinSchemeAdj L 1 * allOnes (Fin n × Fin n) ℂ =
      ((n : ℂ) - 1) • allOnes (Fin n × Fin n) ℂ := by
  ext p q; simp only [Matrix.mul_apply, Fintype.sum_prod_type, allOnes_apply, mul_one,
    latinSchemeAdj_apply_ite, latinClass_one_iff, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1 (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp), ← sum_fin_ne_eq p.2]
  exact Finset.sum_congr rfl fun c _ ↦ if h : c = p.2 then by simp [h] else by simp [h, Ne.symm h]

private lemma latinScheme_isCoherentConfig {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hrow : ∀ r, Function.Bijective (L r)) (hcol : ∀ c, Function.Bijective (fun r ↦ L r c))
    (hne : ∀ k : Fin 5, ∃ p q : Fin n × Fin n, latinClass L p q = k) :
    IsCoherentConfig (latinSchemeAdj L) := by
  classical
  let A := latinSchemeAdj L; let J := allOnes (Fin n × Fin n) ℂ
  let W := Submodule.span ℂ (Set.range A); let ψ := latinRowEquiv L hrow
  let s := Equiv.prodComm (Fin n) (Fin n)
  have hmem : ∀ k : Fin 5, A k ∈ W := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  have hnz : ∀ k, A k ≠ 0 := fun k h0 ↦ let ⟨p, q, hpq⟩ := hne k
    absurd ((latinSchemeAdj_apply_eq_one L k p q).mpr hpq) (by simp [show A k = 0 from h0, A])
  have h0 : A 0 = 1 := latinSchemeAdj_zero L
  have hsum : ∑ k : Fin 5, A k = J := by
    ext p q; dsimp only [J]
    rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (latinClass L p q)
      (fun k _ hk ↦ by simp [A, latinSchemeAdj_apply_ite, hk.symm]) (by simp)]
    exact (latinSchemeAdj_apply_eq_one L _ p q).mpr rfl
  have hJ : J ∈ W := hsum ▸ Submodule.sum_mem _ fun k _ ↦ hmem k
  have hT : ∀ {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}, M ∈ W → Mᵀ ∈ W := fun hMW ↦ by
    rw [Submodule.mem_span_range_iff_exists_fun] at hMW ⊢; obtain ⟨c, rfl⟩ := hMW; refine ⟨c, ?_⟩
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_smul, latinSchemeAdj_isSymm]
  have hsym : ∀ {i j : Fin 5}, A j * A i ∈ W → A i * A j ∈ W := fun hij ↦ by
    have := hT hij; rwa [Matrix.transpose_mul, latinSchemeAdj_isSymm, latinSchemeAdj_isSymm] at this
  have h22 := latinSchemeAdj_swap_mul L 1 1 2 2 (by decide) (by decide)
    (latinSchemeAdj_mul_1_1 fun r c ↦ L c r)
  have h23 := latinSchemeAdj_swap_mul L 1 3 2 3 (by decide) (by decide)
    (latinSchemeAdj_mul_1_3 (fun r c ↦ L c r) hcol hrow)
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
    latinSchemeAdj_submatrix_swap _ 0 0 (by decide), latinSchemeAdj_submatrix_swap _ 1 2
      (by decide), latinSchemeAdj_submatrix_swap _ 2 1 (by decide),
    latinSchemeAdj_submatrix_swap _ 4 4 (by decide)] at h22 h23
  have h33 : A 3 * A 3 = ((n : ℂ) - 1) • A 0 + ((n : ℂ) - 2) • A 3 := by
    let L' := fun r s ↦ (Equiv.ofBijective (L r) (hrow r)).symm s
    have h := congr_arg (·.submatrix ψ ψ)
      (latinSchemeAdj_swap_mul L' 1 1 2 2 (by decide) (by decide) (latinSchemeAdj_mul_1_1 _))
    simp only [← Matrix.submatrix_mul_equiv _ _ ψ ψ ψ, Matrix.submatrix_add,
      Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
      latinSchemeAdj_submatrix_swap L' 0 0 (by decide),
      latinSchemeAdj_submatrix_swap L' 1 2 (by decide)] at h
    rwa [latinSchemeAdj_submatrix_rowEquiv L hrow hcol 2 3 (by decide),
      latinSchemeAdj_submatrix_rowEquiv L hrow hcol 0 0 (by decide)] at h
  have hmul_small : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → A i * A j ∈ W := fun i j hi hj ↦ by
    by_cases hi0 : i = 0; · subst hi0; rw [h0, one_mul]; exact hmem j
    by_cases hj0 : j = 0; · subst hj0; rw [h0, mul_one]; exact hmem i
    have h12 := latinSchemeAdj_mul_1_2 L ▸ W.add_mem (hmem 3) (hmem 4)
    have h13 := latinSchemeAdj_mul_1_3 L hrow hcol ▸ W.add_mem (hmem 2) (hmem 4)
    have h23m := h23 ▸ W.add_mem (hmem 1) (hmem 4)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hi0 | exact absurd rfl hj0
      | exact h12 | exact h13 | exact hsym h12 | exact h23m | exact hsym h13 | exact hsym h23m
      | exact latinSchemeAdj_mul_1_1 L ▸ W.add_mem (W.smul_mem _ (hmem 0)) (W.smul_mem _ (hmem 1))
      | exact h22 ▸ W.add_mem (W.smul_mem _ (hmem 0)) (W.smul_mem _ (hmem 2))
      | exact h33 ▸ W.add_mem (W.smul_mem _ (hmem 0)) (W.smul_mem _ (hmem 3))
  have hJ2 : ∀ (M : Fin n → Fin n → Fin n), latinSchemeAdj M 2 * J = ((n : ℂ) - 1) • J := fun M ↦ by
    have h := congr_arg (·.submatrix s s) (latinSchemeAdj_mul_allOnes_1 fun r c ↦ M c r)
    simp only [← Matrix.submatrix_mul_equiv _ _ s s s, Matrix.submatrix_smul, Pi.smul_apply] at h
    rwa [latinSchemeAdj_submatrix_swap M 1 2 (by decide)] at h
  have hJ3 : A 3 * J = ((n : ℂ) - 1) • J := by
    have h := congr_arg (·.submatrix ψ ψ) (hJ2 fun r s ↦ (Equiv.ofBijective (L r) (hrow r)).symm s)
    simp only [← Matrix.submatrix_mul_equiv _ _ ψ ψ ψ, Matrix.submatrix_smul, Pi.smul_apply] at h
    rwa [latinSchemeAdj_submatrix_rowEquiv L hrow hcol 2 3 (by decide)] at h
  have hJ_small : ∀ i : Fin 5, i ≠ 4 → A i * J ∈ W := fun i hi ↦ by
    fin_cases i
    · exact h0 ▸ (one_mul J).symm ▸ hJ
    · exact latinSchemeAdj_mul_allOnes_1 L ▸ W.smul_mem _ hJ
    · exact hJ2 L ▸ W.smul_mem _ hJ
    · exact hJ3 ▸ W.smul_mem _ hJ
    · exact absurd rfl hi
  have hA4 : A 4 = J - ∑ k ∈ Finset.univ.erase (4 : Fin 5), A k :=
    eq_sub_of_add_eq (by rw [Finset.add_sum_erase _ _ (Finset.mem_univ (4 : Fin 5)), hsum])
  have hJJ : J * J ∈ W := (show J * J = ((Fintype.card (Fin n × Fin n) : ℕ) : ℂ) • J by
    ext; simp [J, Matrix.mul_apply]) ▸ W.smul_mem _ hJ
  have hmul_J : ∀ a : Fin 5, A a * J ∈ W := fun a ↦ by
    by_cases ha : a = 4; swap; · exact hJ_small a ha
    rw [ha, hA4, sub_mul, Finset.sum_mul]
    exact W.sub_mem hJJ (W.sum_mem fun k hk ↦ hJ_small k (Finset.mem_erase.mp hk).1)
  have hleft : ∀ a : Fin 5, a ≠ 4 → ∀ b : Fin 5, A a * A b ∈ W := fun a ha b ↦ by
    by_cases hb : b = 4; swap; · exact hmul_small a b ha hb
    rw [hb, hA4, mul_sub, Finset.mul_sum]
    exact W.sub_mem (hJ_small a ha)
      (W.sum_mem fun k hk ↦ hmul_small a k ha (Finset.mem_erase.mp hk).1)
  refine ⟨fun _ ↦ isZeroOneMatrix_relAdjMatrix _, hnz, ⟨{0}, by simp [A, h0]⟩,
    hsum, fun k ↦ ⟨k, latinSchemeAdj_isSymm L k⟩, fun i j ↦ ?_⟩
  have hmem_mul : A i * A j ∈ W := by
    by_cases hi : i = 4; swap; · exact hleft i hi j
    rw [hi, hA4, sub_mul, Finset.sum_mul]
    refine W.sub_mem ?_ (W.sum_mem fun k hk ↦ hleft k (Finset.mem_erase.mp hk).1 j)
    rw [show J * A j = (A j * J)ᵀ by rw [Matrix.transpose_mul, transpose_allOnes,
      latinSchemeAdj_isSymm]]; exact hT (hmul_J j)
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hmem_mul
  exact ⟨p, hp.symm⟩

private def nonCyclicLatin5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1], ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]]

/-- Negative witness: there exists a finite coherent configuration that is not Schurian, realized by
the rank-5 association scheme of a non-cyclic $5 \times 5$ Latin square on `Fin 5 × Fin 5`. -/
theorem exists_not_isSchurianScheme_coherentConfig :
    ∃ (X I : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype I)
      (A : I → Matrix X X ℂ), IsCoherentConfig A ∧ ¬ IsSchurianScheme A := by
  let L := nonCyclicLatin5
  have hrow : ∀ r, Function.Bijective (L r) := fun r ↦
    Finite.injective_iff_bijective.mp fun a b hab ↦ by revert r a b hab; decide
  have hcol : ∀ c, Function.Bijective (fun r ↦ L r c) := fun c ↦
    Finite.injective_iff_bijective.mp fun a b hab ↦ by revert c a b hab; decide
  refine ⟨Fin 5 × Fin 5, Fin 5, inferInstance, inferInstance, inferInstance, latinSchemeAdj L,
    latinScheme_isCoherentConfig L hrow hcol (by decide), fun hS ↦ ?_⟩
  obtain ⟨σ, hσ0, hpres⟩ := hS.isVertexTransitiveScheme (latinSchemeAdj_zero L) (0, 0) (2, 2)
  have hclass : ∀ k p q, latinClass L p q = k → latinClass L (σ p) (σ q) = k := fun k p q hk ↦ by
    rwa [← latinSchemeAdj_apply_eq_one, hpres k p q, latinSchemeAdj_apply_eq_one]
  have h1 := (latinClass_one_iff L _ _).mp (hclass 1 (0, 0) (0, 1) (by decide))
  have h2 := (latinClass_two_iff L _ _).mp (hclass 2 (0, 0) (1, 0) (by decide))
  have h3 := (latinClass_two_iff L _ _).mp (hclass 2 (0, 1) (1, 1) (by decide))
  have h4 := (latinClass_one_iff L _ _).mp (hclass 1 (1, 0) (1, 1) (by decide))
  have h5 := (latinClass_three_iff L _ _).mp (hclass 3 (0, 0) (1, 1) (by decide))
  have h6 := (latinClass_three_iff L _ _).mp (hclass 3 (0, 1) (1, 0) (by decide))
  rw [hσ0] at h1 h2 h5; dsimp only at h1 h2 h5
  rw [show σ (0, 1) = (2, (σ (1, 1)).2) from Prod.ext h1.1.symm h3.2,
    show σ (1, 0) = ((σ (1, 1)).1, 2) from Prod.ext h4.1 h2.2.symm] at h6
  exact (by decide : ∀ r c : Fin 5, r ≠ 2 → c ≠ 2 → L 2 2 = L r c → L 2 c ≠ L r 2)
    (σ (1, 1)).1 (σ (1, 1)).2 h5.1.symm h5.2.1.symm h5.2.2 h6.2.2

end AssociationScheme
