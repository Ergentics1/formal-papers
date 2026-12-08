module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalVectorSpace

/-!
# Graded Homotopy Connectivity, Bijectivity, Eilenberg–Mac Lane Groups, and Short Exactness

This module establishes foundational algebraic definitions, topological bridges, and graded
homomorphism infrastructure for:
1. Graded vanishing below degree $n$ (`IsGradedConnected`), stagewise degree-bounded bijectivity
   (`IsGradedBijectiveUpTo`), global degreewise bijectivity (`IsGradedBijective`), and canonical
   reduced abelianized homotopy groups (`ReducedAbelianizedHomotopyGroup`) of pointed spaces built
   on `HomotopyGroup.Pi`, `Abelianization`, and affine contractibility of real topological vector
   spaces.
2. Graded Eilenberg–Mac Lane $K(G, n)$ group families (`IsEilenbergMacLaneGraded`), the canonical
   model `eilenbergMacLaneModel`, and loop shift operators (`loopShift`, `iterLoopShift`).
3. Genuine singular cohomology representability (`IsRepresentableCohomology`): homotopy classes
   $[X, K]$ (`HomotopyClasses`), integral-chain singular cohomology $H^n(X; G)$
   (`SingularCohomologyGroup`), natural pullback evaluation $[f] \mapsto f^* \iota$
   (`cohomologyPullbackEval`), homotopy invariance and Yoneda uniqueness up to homotopy equivalence
   (`IsRepresentableCohomology.exists_homotopyEquiv`), degree-$0$ representability of $H^0(-; G)$
   by discrete $K(G, 0)$ on locally path-connected spaces (`isRepresentableCohomology_zero`,
   `cohomologyPullbackEvalAddEquivZero`) with non-tautology witnesses, and the canonical universal
   fundamental class $\iota_{m+2} \in H^{m+2}(K; G)$ of a topological Eilenberg–Mac Lane space
   (`IsEilenbergMacLaneGraded.existsUnique_fundamentalClass`,
   `IsEilenbergMacLaneGraded.fundamentalClass`) via the Hurewicz and Universal Coefficient theorems.
4. Short exact sequences of additive homomorphisms (`IsShortExactAddHom`) built on `Function.Exact`.

## Main declarations

- `IsGradedConnected`, `IsGradedBijectiveUpTo`, `IsGradedBijective`,
  `ReducedAbelianizedHomotopyGroup`, `subsingleton_homotopyGroup_zero_iff_pathConnectedSpace`,
  `isGradedConnected_reducedAbelianizedHomotopyGroup_iff_of_simplyConnected`,
  `isGradedConnected_reducedAbelianizedHomotopyGroup_of_topologicalVectorSpace`.
- `IsEilenbergMacLaneGraded`, `eilenbergMacLaneModel`, `loopShift`, `iterLoopShift`.
- `HomotopyClasses`, `SingularCohomologyGroup`, `cohomologyPullbackEval`,
  `IsRepresentableCohomology`, `IsRepresentableCohomology.exists_homotopyEquiv`,
  `isRepresentableCohomology_zero`, `cohomologyPullbackEvalAddEquivZero`,
  `IsEilenbergMacLaneGraded.existsUnique_fundamentalClass`,
  `IsEilenbergMacLaneGraded.fundamentalClass`.
- `IsShortExactAddHom`.
-/

public section

namespace PaperLib.AlgebraicTopology

section GradedConnectivity

variable {G : ℕ → Type*} [∀ k : ℕ, Zero (G k)]

variable (G) in
/-- For $n \in \mathbb{N}$, an $\mathbb{N}$-graded family of types equipped with zero elements
(`Zero`) $G = (G_k)_{k \in \mathbb{N}}$ is $(n - 1)$-connected in the graded algebraic sense if
for every degree $k < n$, every element $x \in G_k$ satisfies $x = 0$. Note that for topological
spaces this coincides with topological $(n - 1)$-connectedness only when $G$ faithfully records
$\pi_0$ and non-abelian $\pi_1$ across basepoints. -/
@[expose]
def IsGradedConnected (n : ℕ) : Prop :=
  ∀ k < n, ∀ x : G k, x = 0

variable (G) in
/-- Definitional characterization of `IsGradedConnected`: every element in degree $k < n$ is $0$. -/
@[grind =]
lemma isGradedConnected_iff (n : ℕ) :
    IsGradedConnected G n ↔ ∀ k < n, ∀ x : G k, x = 0 :=
  Iff.rfl

/-- Under `IsGradedConnected` at bound $n$, every element of $G_k$ for $k < n$ is equal to $0$. -/
lemma IsGradedConnected.eq_zero_of_lt {n k : ℕ}
    (hG : IsGradedConnected G n) (hk : k < n) (x : G k) : x = 0 :=
  hG k hk x

/-- Under `IsGradedConnected` at bound $n$, each graded component $G_k$ for $k < n$ is a
`Subsingleton`. -/
lemma IsGradedConnected.subsingleton_of_lt {n k : ℕ}
    (hG : IsGradedConnected G n) (hk : k < n) : Subsingleton (G k) :=
  ⟨fun x y ↦ by rw [hG.eq_zero_of_lt hk x, hG.eq_zero_of_lt hk y]⟩

variable (G) in
/-- An $\mathbb{N}$-graded family of types with zero elements $G$ satisfies `IsGradedConnected` at
bound $n$ if and only if $G_k$ is a `Subsingleton` for every $k < n$. -/
theorem isGradedConnected_iff_subsingleton (n : ℕ) :
    IsGradedConnected G n ↔ ∀ k < n, Subsingleton (G k) :=
  ⟨fun hG _ hk ↦ hG.subsingleton_of_lt hk,
   fun h _ hk x ↦ @Subsingleton.elim _ (h _ hk) x 0⟩

variable (G) in
/-- Every $\mathbb{N}$-graded family of types with zero elements is vacuously $(-1)$-connected
($n = 0$). -/
theorem isGradedConnected_zero : IsGradedConnected G 0 :=
  fun k hk ↦ False.elim (Nat.not_lt_zero k hk)

variable (G) in
/-- An $\mathbb{N}$-graded family of types with zero elements $G$ satisfies `IsGradedConnected` at
bound $n + 1$ if and only if it satisfies it at $n$ and every element of $G_n$ vanishes. -/
theorem isGradedConnected_succ_iff (n : ℕ) :
    IsGradedConnected G (n + 1) ↔ IsGradedConnected G n ∧ ∀ x : G n, x = 0 :=
  ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩,
   fun ⟨hlt, hn⟩ k hk ↦ by
     rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
     · exact hlt k hk'
     · exact hn⟩

/-- `IsGradedConnected` on $\mathbb{N}$-graded families of types with zero elements is downward
monotone in the bound $n$. -/
theorem IsGradedConnected.mono {m n : ℕ}
    (hmn : m ≤ n) (hG : IsGradedConnected G n) : IsGradedConnected G m :=
  fun k hk x ↦ hG k (Nat.lt_of_lt_of_le hk hmn) x

/-- Binary product closure of `IsGradedConnected`: for $\mathbb{N}$-graded families of types with
zero elements, if $G_1$ and $G_2$ satisfy `IsGradedConnected` at bound $n$, then
$k \mapsto G_1(k) \times G_2(k)$ does as well. -/
theorem IsGradedConnected.prod {G₂ : ℕ → Type*} [∀ k : ℕ, Zero (G₂ k)] {n : ℕ}
    (h₁ : IsGradedConnected G n) (h₂ : IsGradedConnected G₂ n) :
    IsGradedConnected (fun k ↦ G k × G₂ k) n :=
  fun k hk ⟨x₁, x₂⟩ ↦ Prod.ext (h₁ k hk x₁) (h₂ k hk x₂)

/-- Indexed product closure of `IsGradedConnected`: for $\mathbb{N}$-graded families of types with
zero elements, if each $F_i$ satisfies `IsGradedConnected` at bound $n$, then
$k \mapsto \prod_{i \in I} F_i(k)$ does as well. -/
theorem IsGradedConnected.pi {I : Type*} {F : I → ℕ → Type*}
    [∀ i k, Zero (F i k)] {n : ℕ}
    (h : ∀ i : I, IsGradedConnected (F i) n) :
    IsGradedConnected (fun k ↦ ∀ i : I, F i k) n :=
  fun k hk x ↦ funext fun i ↦ h i k hk (x i)

end GradedConnectivity

section GradedBijectiveUpTo

variable {π H : ℕ → Type*} [∀ k : ℕ, AddZeroClass (π k)] [∀ k : ℕ, AddZeroClass (H k)]

/-- If a graded additive homomorphism $h : \pi \to H$ is surjective in all degrees $k < n$ and
$\pi$ satisfies `IsGradedConnected` at bound $n$, then $H$ satisfies `IsGradedConnected` at $n$. -/
theorem IsGradedConnected.of_surjective {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hsurj : ∀ k < n, Function.Surjective (h k)) (hπ : IsGradedConnected π n) :
    IsGradedConnected H n := by
  intro k hk y
  obtain ⟨x, rfl⟩ := hsurj k hk y
  rw [hπ k hk x, map_zero]

/-- If a graded additive homomorphism $h : \pi \to H$ is injective in all degrees $k < n$ and $H$
satisfies `IsGradedConnected` at bound $n$, then $\pi$ satisfies `IsGradedConnected` at $n$. -/
theorem IsGradedConnected.of_injective {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hinj : ∀ k < n, Function.Injective (h k)) (hH : IsGradedConnected H n) :
    IsGradedConnected π n := by
  intro k hk x
  apply hinj k hk
  rw [map_zero]
  exact hH k hk (h k x)

/-- If a graded additive homomorphism $h : \pi \to H$ is bijective in all degrees $k < n$, then
$\pi$ satisfies `IsGradedConnected` at $n$ if and only if $H$ does. -/
theorem isGradedConnected_iff_of_bijective_lt {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hbij : ∀ k < n, Function.Bijective (h k)) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  ⟨IsGradedConnected.of_surjective fun _ hk ↦ (hbij _ hk).surjective,
   IsGradedConnected.of_injective fun _ hk ↦ (hbij _ hk).injective⟩

/-- Equivalence invariance of `IsGradedConnected` across a degreewise family of additive
equivalences $e_k : \pi_k \simeq H_k$. -/
theorem isGradedConnected_congr (e : ∀ k : ℕ, π k ≃+ H k) (n : ℕ) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  isGradedConnected_iff_of_bijective_lt (h := fun k ↦ (e k).toAddMonoidHom)
    fun k _ ↦ (e k).bijective

/-- A graded family of additive homomorphisms $(h_k : \pi_k \to H_k)_{k \in \mathbb{N}}$ between
$\mathbb{N}$-graded families of additive zero types is graded bijective up to degree $n$ if $h_k$
is bijective (`Function.Bijective`) for every degree $k \le n$. -/
@[expose]
def IsGradedBijectiveUpTo (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) : Prop :=
  ∀ k ≤ n, Function.Bijective (h k)

/-- Definitional characterization of `IsGradedBijectiveUpTo`: $h_k$ is bijective for every
$k \le n$. -/
@[grind =]
lemma isGradedBijectiveUpTo_iff (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) :
    IsGradedBijectiveUpTo h n ↔ ∀ k ≤ n, Function.Bijective (h k) :=
  Iff.rfl

/-- At degree bound $n = 0$, `IsGradedBijectiveUpTo` holds for $h$ if and only if the degree-$0$
homomorphism $h_0$ is bijective. -/
@[grind =]
theorem isGradedBijectiveUpTo_zero_iff (h : ∀ k : ℕ, π k →+ H k) :
    IsGradedBijectiveUpTo h 0 ↔ Function.Bijective (h 0) :=
  ⟨fun hh ↦ hh 0 (Nat.le_refl 0), fun hh k hk ↦ by rw [Nat.le_zero.mp hk]; exact hh⟩

/-- `IsGradedBijectiveUpTo` holds at $n + 1$ if and only if it holds at $n$ and $h_{n+1}$ is
bijective. -/
theorem isGradedBijectiveUpTo_succ_iff (h : ∀ k : ℕ, π k →+ H k) (n : ℕ) :
    IsGradedBijectiveUpTo h (n + 1) ↔
      IsGradedBijectiveUpTo h n ∧ Function.Bijective (h (n + 1)) :=
  ⟨fun hh ↦ ⟨fun k hk ↦ hh k (Nat.le_succ_of_le hk), hh (n + 1) (Nat.le_refl _)⟩,
   fun ⟨hjn, hsucc⟩ k hk ↦ by
     rcases Nat.lt_or_eq_of_le hk with hlt | rfl
     · exact hjn k (Nat.le_of_lt_succ hlt)
     · exact hsucc⟩

/-- `IsGradedBijectiveUpTo` is downward monotone in the degree bound $n$. -/
theorem IsGradedBijectiveUpTo.mono {h : ∀ k : ℕ, π k →+ H k} {m n : ℕ}
    (hmn : m ≤ n) (hh : IsGradedBijectiveUpTo h n) : IsGradedBijectiveUpTo h m :=
  fun k hk ↦ hh k (Nat.le_trans hk hmn)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $h_k$ is bijective for every $k \le n$. -/
theorem IsGradedBijectiveUpTo.bijective_of_le {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) : Function.Bijective (h k) :=
  hh k hk

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $h_k$ is bijective for every $k < n$. -/
theorem IsGradedBijectiveUpTo.bijective_of_lt {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k < n) : Function.Bijective (h k) :=
  hh k (Nat.le_of_lt hk)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, the threshold homomorphism $h_n$ is bijective. -/
theorem IsGradedBijectiveUpTo.bijective_self {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) : Function.Bijective (h n) :=
  hh n (Nat.le_refl _)

variable (π) in
/-- The degreewise identity homomorphism on $\pi$ satisfies `IsGradedBijectiveUpTo` at every stage
$n \in \mathbb{N}$. -/
theorem IsGradedBijectiveUpTo.id (n : ℕ) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ AddMonoidHom.id (π k)) n :=
  fun _ _ ↦ Function.bijective_id

/-- Closure of `IsGradedBijectiveUpTo` under degreewise composition of graded additive
homomorphisms. -/
theorem IsGradedBijectiveUpTo.comp {K : ℕ → Type*} [∀ k : ℕ, AddZeroClass (K k)]
    {f : ∀ k : ℕ, π k →+ H k} {g : ∀ k : ℕ, H k →+ K k} {n : ℕ}
    (hg : IsGradedBijectiveUpTo g n) (hf : IsGradedBijectiveUpTo f n) :
    IsGradedBijectiveUpTo (fun k : ℕ ↦ (g k).comp (f k)) n :=
  fun k hk ↦ (hg k hk).comp (hf k hk)

/-- Under `IsGradedBijectiveUpTo` at degree $n$, each homomorphism $h_k$ for $k \le n$ induces a
canonical additive isomorphism $\pi_k \simeq H_k$. -/
@[expose]
noncomputable def IsGradedBijectiveUpTo.addEquivOfLe {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) : π k ≃+ H k :=
  AddEquiv.ofBijective (h k) (hh.bijective_of_le hk)

/-- Definitional unfolding of `IsGradedBijectiveUpTo.addEquivOfLe` via `AddEquiv.ofBijective`. -/
lemma IsGradedBijectiveUpTo.addEquivOfLe_def {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) :
    hh.addEquivOfLe hk = AddEquiv.ofBijective (h k) (hh.bijective_of_le hk) :=
  rfl

/-- Applying `IsGradedBijectiveUpTo.addEquivOfLe` evaluates the underlying homomorphism $h_k$. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.addEquivOfLe_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (x : π k) :
    hh.addEquivOfLe hk x = h k x :=
  rfl

/-- Left-inverse cancellation for `IsGradedBijectiveUpTo.addEquivOfLe` and $h_k$. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.addEquivOfLe_symm_apply_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (x : π k) :
    (hh.addEquivOfLe hk).symm (h k x) = x :=
  (hh.addEquivOfLe hk).symm_apply_apply x

/-- Right-inverse cancellation for $h_k$ and the inverse of
`IsGradedBijectiveUpTo.addEquivOfLe`. -/
@[simp, grind =]
lemma IsGradedBijectiveUpTo.apply_addEquivOfLe_symm_apply {h : ∀ k : ℕ, π k →+ H k} {n k : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (hk : k ≤ n) (y : H k) :
    h k ((hh.addEquivOfLe hk).symm y) = y :=
  (hh.addEquivOfLe hk).apply_symm_apply y

/-- Under `IsGradedBijectiveUpTo` at degree $n$, the threshold homomorphism $h_n$ induces a
canonical additive isomorphism $\pi_n \simeq H_n$. -/
noncomputable abbrev IsGradedBijectiveUpTo.addEquivSelf {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) : π n ≃+ H n :=
  hh.addEquivOfLe (Nat.le_refl n)

/-- Applying `IsGradedBijectiveUpTo.addEquivSelf` evaluates the threshold homomorphism $h_n$. -/
lemma IsGradedBijectiveUpTo.addEquivSelf_apply {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) (x : π n) :
    hh.addEquivSelf x = h n x :=
  rfl

/-- Under `IsGradedBijectiveUpTo` at degree $n$, $\pi$ satisfies `IsGradedConnected` at bound $n$
if and only if $H$ does. -/
theorem IsGradedBijectiveUpTo.isGradedConnected_iff {h : ∀ k : ℕ, π k →+ H k} {n : ℕ}
    (hh : IsGradedBijectiveUpTo h n) :
    IsGradedConnected π n ↔ IsGradedConnected H n :=
  isGradedConnected_iff_of_bijective_lt fun _ hk ↦ hh.bijective_of_lt hk

end GradedBijectiveUpTo

section GradedBijective

variable {πX πY : ℕ → Type*} [∀ k : ℕ, AddZeroClass (πX k)] [∀ k : ℕ, AddZeroClass (πY k)]

/-- Given two $\mathbb{N}$-graded families of additive zero types $\pi^X$ and $\pi^Y$, a graded
family of additive homomorphisms $(f_k : \pi^X_k \to \pi^Y_k)_{k \in \mathbb{N}}$ is graded
bijective if $f_k$ is bijective (`Function.Bijective`) in every degree $k \in \mathbb{N}$. -/
@[expose]
def IsGradedBijective (f : ∀ k : ℕ, πX k →+ πY k) : Prop :=
  ∀ k : ℕ, Function.Bijective (f k)

/-- Definitional characterization of `IsGradedBijective`: $f_k$ is bijective in every degree. -/
@[grind =]
lemma isGradedBijective_iff (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ k : ℕ, Function.Bijective (f k) :=
  Iff.rfl

/-- Every degree-$k$ component of a graded bijective family is injective. -/
lemma IsGradedBijective.injective {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : Function.Injective (f k) :=
  (hf k).injective

/-- Every degree-$k$ component of a graded bijective family is surjective. -/
lemma IsGradedBijective.surjective {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : Function.Surjective (f k) :=
  (hf k).surjective

/-- A graded bijective family $f$ induces a canonical additive isomorphism
$\pi^X_k \simeq \pi^Y_k$ (`AddEquiv`) in every degree $k \in \mathbb{N}$. -/
@[expose]
noncomputable def IsGradedBijective.addEquiv {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) : πX k ≃+ πY k :=
  AddEquiv.ofBijective (f k) (hf k)

/-- Definitional unfolding of `IsGradedBijective.addEquiv` via `AddEquiv.ofBijective`. -/
lemma IsGradedBijective.addEquiv_def {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) :
    hf.addEquiv k = AddEquiv.ofBijective (f k) (hf k) :=
  rfl

/-- Applying `IsGradedBijective.addEquiv` evaluates the underlying homomorphism $f_k$. -/
@[simp, grind =]
lemma IsGradedBijective.addEquiv_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (x : πX k) :
    hf.addEquiv k x = f k x :=
  rfl

/-- Left-inverse cancellation for `IsGradedBijective.addEquiv` and $f_k$. -/
@[simp, grind =]
lemma IsGradedBijective.addEquiv_symm_apply_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (x : πX k) :
    (hf.addEquiv k).symm (f k x) = x :=
  (hf.addEquiv k).symm_apply_apply x

/-- Right-inverse cancellation for $f_k$ and the inverse of `IsGradedBijective.addEquiv`. -/
@[simp, grind =]
lemma IsGradedBijective.apply_addEquiv_symm_apply {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (k : ℕ) (y : πY k) :
    f k ((hf.addEquiv k).symm y) = y :=
  (hf.addEquiv k).apply_symm_apply y

/-- The family of identity homomorphisms on an $\mathbb{N}$-graded family of additive zero types
is graded bijective. -/
theorem IsGradedBijective.id :
    IsGradedBijective (fun k : ℕ ↦ AddMonoidHom.id (πX k)) :=
  fun _ ↦ Function.bijective_id

/-- The degreewise inverse of a graded bijective family is graded bijective. -/
theorem IsGradedBijective.symm {f : ∀ k : ℕ, πX k →+ πY k} (hf : IsGradedBijective f) :
    IsGradedBijective (fun k : ℕ ↦ (hf.addEquiv k).symm.toAddMonoidHom) :=
  fun k ↦ (hf.addEquiv k).symm.bijective

/-- Every graded bijective family satisfies `IsGradedBijectiveUpTo` at every stage
$n \in \mathbb{N}$. -/
theorem IsGradedBijective.isGradedBijectiveUpTo {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) : IsGradedBijectiveUpTo f n :=
  fun k _ ↦ hf k

/-- A graded family of additive homomorphisms $f$ is graded bijective if and only if $f$ satisfies
`IsGradedBijectiveUpTo` at every stage $n \in \mathbb{N}$. -/
theorem isGradedBijective_iff_forall_isGradedBijectiveUpTo (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ n : ℕ, IsGradedBijectiveUpTo f n :=
  ⟨fun hf n ↦ hf.isGradedBijectiveUpTo n, fun h k ↦ h k k (Nat.le_refl k)⟩

/-- Every graded bijective family $f : \pi^X \to \pi^Y$ preserves and reflects
`IsGradedConnected` at every bound $n \in \mathbb{N}$. -/
theorem IsGradedBijective.isGradedConnected_iff {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) :
    IsGradedConnected πX n ↔ IsGradedConnected πY n :=
  (hf.isGradedBijectiveUpTo n).isGradedConnected_iff

end GradedBijective

section ReducedAbelianizedHomotopyGroup

/- Explicit universe parameter `u` ensures that all degrees of
`ReducedAbelianizedHomotopyGroup X x₀` (`PUnit.{u + 1}`,
`Additive (Abelianization (π_ 1 X x₀))`, and `Additive (π_ (m + 2) X x₀)`)
inhabit the same universe `Type u` as `X : Type u`. -/
universe u

open scoped Topology

/-- The canonical $\mathbb{N}$-graded family of reduced abelianized homotopy groups of a pointed
topological space $(X, x_0)$: the trivial group `PUnit` in degree $0$ (by reduced convention, since
$\pi_0(X, x_0)$ is a pointed set without a canonical group structure), the additive abelianization
$\pi_1(X, x_0)^{\mathrm{ab}}$ in degree $1$, and the additive higher homotopy group
$\pi_{m+2}(X, x_0)$ (`HomotopyGroup.Pi`) in degrees $k = m + 2 \ge 2$. Note that degree $0$ is
reduced to `PUnit` regardless of whether $X$ is path-connected (`PathConnectedSpace`). -/
@[expose]
def ReducedAbelianizedHomotopyGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => Additive (Group.Abelianization (π_ 1 X x₀))
  | m + 2 => Additive (π_ (m + 2) X x₀)

/-- In degree $0$, `ReducedAbelianizedHomotopyGroup` is definitionally `PUnit`. -/
lemma reducedAbelianizedHomotopyGroup_zero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ReducedAbelianizedHomotopyGroup X x₀ 0 = PUnit.{u + 1} :=
  rfl

/-- In degree $1$, `ReducedAbelianizedHomotopyGroup` is definitionally the additive abelianization
of $\pi_1(X, x_0)$. -/
lemma reducedAbelianizedHomotopyGroup_one (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ReducedAbelianizedHomotopyGroup X x₀ 1 = Additive (Group.Abelianization (π_ 1 X x₀)) :=
  rfl

/-- In degree $m + 2$, `ReducedAbelianizedHomotopyGroup` is definitionally the additive higher
homotopy group $\pi_{m+2}(X, x_0)$. -/
lemma reducedAbelianizedHomotopyGroup_add_two (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    ReducedAbelianizedHomotopyGroup X x₀ (m + 2) = Additive (π_ (m + 2) X x₀) :=
  rfl

/-- Canonical additive commutative group structure on `ReducedAbelianizedHomotopyGroup` in every
degree $k \in \mathbb{N}$, induced by `PUnit` in degree $0$, `Abelianization` of $\pi_1(X, x_0)$ in
degree $1$, and Eckmann–Hilton commutativity (`HomotopyGroup.commGroup`) of $\pi_{m+2}(X, x_0)$ in
degrees $m + 2 \ge 2$. -/
noncomputable instance instAddCommGroupReducedAbelianizedHomotopyGroup
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ k : ℕ, AddCommGroup (ReducedAbelianizedHomotopyGroup X x₀ k)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | 1 => inferInstanceAs (AddCommGroup (Additive (Group.Abelianization (π_ 1 X x₀))))
  | m + 2 => inferInstanceAs (AddCommGroup (Additive (π_ (m + 2) X x₀)))

/-- In degree $0$, `ReducedAbelianizedHomotopyGroup` is a `Subsingleton`. -/
@[expose]
instance instSubsingletonReducedAbelianizedHomotopyGroupZero
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ 0) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Canonical multiplicative group isomorphism identifying degree $1$ of
`ReducedAbelianizedHomotopyGroup` with Mathlib's `Abelianization` of $\pi_1(X, x_0)$. -/
@[expose]
noncomputable def reducedAbelianizedHomotopyGroupOneMulEquiv
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ 1) ≃*
      Group.Abelianization (π_ 1 X x₀) :=
  MulEquiv.refl (Group.Abelianization (π_ 1 X x₀))

/-- Definitional unfolding of `reducedAbelianizedHomotopyGroupOneMulEquiv` as `MulEquiv.refl`. -/
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    reducedAbelianizedHomotopyGroupOneMulEquiv X x₀ =
      MulEquiv.refl (Group.Abelianization (π_ 1 X x₀)) :=
  rfl

/-- Forward evaluation of `reducedAbelianizedHomotopyGroupOneMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X)
    (g : Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ 1)) :
    reducedAbelianizedHomotopyGroupOneMulEquiv X x₀ g = Multiplicative.toAdd g :=
  rfl

/-- Inverse evaluation of `reducedAbelianizedHomotopyGroupOneMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupOneMulEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (g : Group.Abelianization (π_ 1 X x₀)) :
    (reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).symm g =
      Multiplicative.ofAdd (Additive.ofMul g) :=
  rfl

/-- Canonical multiplicative group isomorphism identifying degree $m + 2$ of
`ReducedAbelianizedHomotopyGroup` with Mathlib's higher homotopy group $\pi_{m+2}(X, x_0)$. -/
@[expose]
noncomputable def reducedAbelianizedHomotopyGroupAddTwoMulEquiv
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) ≃* π_ (m + 2) X x₀ :=
  MulEquiv.refl (π_ (m + 2) X x₀)

/-- Definitional unfolding of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv` as
`MulEquiv.refl`. -/
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m = MulEquiv.refl (π_ (m + 2) X x₀) :=
  rfl

/-- Forward evaluation of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (g : Multiplicative (ReducedAbelianizedHomotopyGroup X x₀ (m + 2))) :
    reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m g = Multiplicative.toAdd g :=
  rfl

/-- Inverse evaluation of `reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupAddTwoMulEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) (g : π_ (m + 2) X x₀) :
    (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).symm g =
      Multiplicative.ofAdd (Additive.ofMul g) :=
  rfl

/-- For any pointed topological space $(X, x_0)$, the zeroth homotopy set
$\pi_0(X, x_0)$ (`HomotopyGroup.Pi 0 X x₀`) is a `Subsingleton` if and only if $X$ is path
connected (`PathConnectedSpace`). -/
theorem subsingleton_homotopyGroup_zero_iff_pathConnectedSpace
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subsingleton (π_ 0 X x₀) ↔ PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  have hne : Nonempty (ZerothHomotopy X) :=
    Nonempty.map (HomotopyGroup.pi0EquivZerothHomotopy (x := x₀)) ⟨⟦GenLoop.const⟧⟩
  exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x₀)).subsingleton_congr.trans
    ⟨fun h ↦ ⟨hne, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- For every pointed topological space $(X, x_0)$, `ReducedAbelianizedHomotopyGroup` satisfies
`IsGradedConnected` at bound $n = 1$ because its degree-$0$ component is reduced to `PUnit`
(independent of whether `PathConnectedSpace X` holds). -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_one
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) 1 := by
  rw [isGradedConnected_iff_subsingleton]
  intro k hk
  rw [Nat.lt_one_iff.mp hk]
  infer_instance

/-- Separation witness for reduced degree-$0$ convention: on the discrete two-point space `Bool`,
`PathConnectedSpace Bool` (equivalently `Subsingleton (π_ 0 Bool false)`) fails, even though
`ReducedAbelianizedHomotopyGroup Bool false` satisfies `IsGradedConnected` at bound $1$. -/
theorem not_subsingleton_homotopyGroup_zero_bool_and_isGradedConnected_one :
    ¬ Subsingleton (π_ 0 Bool false) ∧
      IsGradedConnected (ReducedAbelianizedHomotopyGroup Bool false) 1 := by
  refine ⟨fun hsub ↦ ?_, isGradedConnected_reducedAbelianizedHomotopyGroup_one Bool false⟩
  have hpc : PathConnectedSpace Bool :=
    (subsingleton_homotopyGroup_zero_iff_pathConnectedSpace Bool false).mp hsub
  obtain ⟨γ⟩ := @PathConnectedSpace.joined Bool _ hpc false true
  have huniv : (γ ⁻¹' {false}) = Set.univ :=
    ((isClopen_discrete ({false} : Set Bool)).preimage γ.continuous).eq_univ ⟨0, γ.source⟩
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' {false} := huniv ▸ Set.mem_univ 1
  exact Bool.false_ne_true (h1.symm.trans γ.target)

/-- If the homotopy groups $\pi_k(X, x_0)$ (`HomotopyGroup.Pi`) of a pointed topological space
$(X, x_0)$ are subsingletons for all $1 \le k < n$, then `ReducedAbelianizedHomotopyGroup`
satisfies `IsGradedConnected` at bound $n$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (π_ k X x₀)) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n := by
  rw [isGradedConnected_iff_subsingleton]
  intro k hk
  match k with
  | 0 => exact inferInstanceAs (Subsingleton PUnit.{u + 1})
  | 1 =>
    have : Subsingleton (π_ 1 X x₀) := h 1 (Nat.le_refl 1) hk
    have : Subsingleton (Group.Abelianization (π_ 1 X x₀)) :=
      QuotientGroup.mk_surjective.subsingleton
    exact Additive.ofMul.symm.injective.subsingleton
  | m + 2 =>
    have : Subsingleton (π_ (m + 2) X x₀) := h (m + 2) (by omega) hk
    exact Additive.ofMul.symm.injective.subsingleton

/-- If every homotopy set or group $\pi_k(X, x_0)$ (`HomotopyGroup.Pi`) vanishes for all $k < n$
and $1 \le n$, then $X$ is path-connected (`PathConnectedSpace`) and
`ReducedAbelianizedHomotopyGroup` satisfies `IsGradedConnected` at bound $n$. -/
theorem pathConnectedSpace_and_isGradedConnected_of_subsingleton
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k : ℕ, k < n → Subsingleton (π_ k X x₀)) :
    PathConnectedSpace X ∧ IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n :=
  ⟨(subsingleton_homotopyGroup_zero_iff_pathConnectedSpace X x₀).mp (h 0 hn),
   isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton fun k _ hkn ↦ h k hkn⟩

/-- Conversely, if `ReducedAbelianizedHomotopyGroup` of $(X, x_0)$ satisfies `IsGradedConnected`
at bound $n$, then every higher homotopy group $\pi_{m+2}(X, x_0)$ with $m + 2 < n$ is a
`Subsingleton`. -/
theorem IsGradedConnected.subsingleton_homotopyGroup_add_two
    {X : Type u} [TopologicalSpace X] {x₀ : X} {n m : ℕ}
    (hconn : IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n) (hm : m + 2 < n) :
    Subsingleton (π_ (m + 2) X x₀) := by
  have : Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) :=
    hconn.subsingleton_of_lt hm
  exact (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).symm.injective.subsingleton

/-- When $\pi_1(X, x_0)$ is trivial (`Subsingleton`), `ReducedAbelianizedHomotopyGroup` of
$(X, x_0)$ satisfies `IsGradedConnected` at bound $n$ if and only if $\pi_k(X, x_0)$ is a
`Subsingleton` for all $1 \le k < n$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_iff_of_simplyConnected
    {X : Type u} [TopologicalSpace X] {x₀ : X} [h₁ : Subsingleton (π_ 1 X x₀)] (n : ℕ) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup X x₀) n ↔
      ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (π_ k X x₀) := by
  refine ⟨fun hconn k hk1 hkn ↦ ?_,
    isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton⟩
  match k with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 hk1)
  | 1 => exact h₁
  | m + 2 => exact hconn.subsingleton_homotopyGroup_add_two hkn

/-- For every real topological vector space $E$, `ReducedAbelianizedHomotopyGroup` satisfies
`IsGradedConnected` at every bound $n \in \mathbb{N}$ and basepoint $x_0 \in E$. -/
theorem isGradedConnected_reducedAbelianizedHomotopyGroup_of_topologicalVectorSpace
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (n : ℕ) (x₀ : E) :
    IsGradedConnected (ReducedAbelianizedHomotopyGroup E x₀) n :=
  isGradedConnected_reducedAbelianizedHomotopyGroup_of_subsingleton
    fun _ _ _ ↦ HomotopyGroup.subsingleton_of_topologicalVectorSpace

end ReducedAbelianizedHomotopyGroup

section EilenbergMacLaneAndRepresentability

/-- Let $G$ be an additive commutative group and $n \in \mathbb{N}$. A purely algebraic graded
family of additive commutative groups $\pi = (\pi_k)_{k \in \mathbb{N}}$ equipped with
homomorphisms $\iota : G \to \pi_n$ and $\rho : \pi_n \to G$ is a graded Eilenberg–Mac Lane
$K(G, n)$ group family if $\rho \circ \iota = \mathrm{id}_G$,
$\iota \circ \rho = \mathrm{id}_{\pi_n}$, and every element of $\pi_k$ is zero for $k \ne n$.
(This algebraic profile models the homotopy groups of a $K(G, n)$ space in the abelianized
graded setting, independent of point-set topology or non-abelian $\pi_1$.) -/
@[expose]
def IsEilenbergMacLaneGraded (G : Type*) [AddCommGroup G] (n : ℕ) (π : ℕ → Type*)
    [∀ k, AddCommGroup (π k)] (ι : G →+ π n) (ρ : π n →+ G) : Prop :=
  (ρ.comp ι = AddMonoidHom.id G ∧ ι.comp ρ = AddMonoidHom.id (π n)) ∧
    ∀ k ≠ n, ∀ x : π k, x = 0

variable {G : Type*} [AddCommGroup G] {n : ℕ} {π : ℕ → Type*} [∀ k, AddCommGroup (π k)]
  {ι : G →+ π n} {ρ : π n →+ G}

/-- Definitional characterization of `IsEilenbergMacLaneGraded`. -/
@[grind =]
lemma isEilenbergMacLaneGraded_iff :
    IsEilenbergMacLaneGraded G n π ι ρ ↔
      (ρ.comp ι = AddMonoidHom.id G ∧ ι.comp ρ = AddMonoidHom.id (π n)) ∧
        ∀ k ≠ n, ∀ x : π k, x = 0 :=
  Iff.rfl

/-- Elementwise characterization of `IsEilenbergMacLaneGraded`. -/
lemma isEilenbergMacLaneGraded_iff_forall :
    IsEilenbergMacLaneGraded G n π ι ρ ↔
      ((∀ g : G, ρ (ι g) = g) ∧ ∀ x : π n, ι (ρ x) = x) ∧
        ∀ k ≠ n, ∀ x : π k, x = 0 := by
  simp only [isEilenbergMacLaneGraded_iff, DFunLike.ext_iff, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply]

/-- Left-inverse homomorphism identity $\rho \circ \iota = \mathrm{id}_G$ for a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.comp_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    ρ.comp ι = AddMonoidHom.id G :=
  h.1.1

/-- Right-inverse homomorphism identity $\iota \circ \rho = \mathrm{id}_{\pi_n}$ for a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.iota_comp (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    ι.comp ρ = AddMonoidHom.id (π n) :=
  h.1.2

/-- Pointwise left-inverse identity $\rho(\iota(g)) = g$ for a graded Eilenberg–Mac Lane $K(G, n)$
group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.rho_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) (g : G) :
    ρ (ι g) = g :=
  DFunLike.congr_fun h.comp_iota g

/-- Pointwise right-inverse identity $\iota(\rho(x)) = x$ for a graded Eilenberg–Mac Lane
$K(G, n)$ group family. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.iota_rho (h : IsEilenbergMacLaneGraded G n π ι ρ) (x : π n) :
    ι (ρ x) = x :=
  DFunLike.congr_fun h.iota_comp x

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, every element of $\pi_k$ vanishes for
$k \ne n$. -/
lemma IsEilenbergMacLaneGraded.eq_zero_of_ne (h : IsEilenbergMacLaneGraded G n π ι ρ) {k : ℕ}
    (hk : k ≠ n) (x : π k) : x = 0 :=
  h.2 k hk x

/-- The canonical additive group isomorphism $G \simeq \pi_n$ induced by a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
@[expose]
def IsEilenbergMacLaneGraded.degreeAddEquiv
    (h : IsEilenbergMacLaneGraded G n π ι ρ) : G ≃+ π n where
  toFun := ι
  invFun := ρ
  left_inv := h.rho_iota
  right_inv := h.iota_rho
  map_add' := ι.map_add

/-- Definitional unfolding of `IsEilenbergMacLaneGraded.degreeAddEquiv`. -/
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_def
    (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    h.degreeAddEquiv =
      { toFun := ι
        invFun := ρ
        left_inv := h.rho_iota
        right_inv := h.iota_rho
        map_add' := ι.map_add } :=
  rfl

/-- Forward evaluation of `IsEilenbergMacLaneGraded.degreeAddEquiv` gives $\iota$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_apply
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (g : G) :
    h.degreeAddEquiv g = ι g :=
  rfl

/-- Inverse evaluation of `IsEilenbergMacLaneGraded.degreeAddEquiv` gives $\rho$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.degreeAddEquiv_symm_apply
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (x : π n) :
    h.degreeAddEquiv.symm x = ρ x :=
  rfl

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, the structure map $\iota : G \to \pi_n$
is bijective. -/
theorem IsEilenbergMacLaneGraded.bijective_iota (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    Function.Bijective ι :=
  h.degreeAddEquiv.bijective

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, the structure map $\rho : \pi_n \to G$
is bijective. -/
theorem IsEilenbergMacLaneGraded.bijective_rho (h : IsEilenbergMacLaneGraded G n π ι ρ) :
    Function.Bijective ρ :=
  h.degreeAddEquiv.symm.bijective

/-- In a graded Eilenberg–Mac Lane $K(G, n)$ group family, each group $\pi_k$ for $k \ne n$ is a
subsingleton. -/
theorem IsEilenbergMacLaneGraded.subsingleton_of_ne
    (h : IsEilenbergMacLaneGraded G n π ι ρ) {k : ℕ} (hk : k ≠ n) :
    Subsingleton (π k) :=
  ⟨fun x y ↦ by rw [h.eq_zero_of_ne hk x, h.eq_zero_of_ne hk y]⟩

/-- The canonical graded Eilenberg–Mac Lane $K(G, n)$ group family, defined in degree $k$ as the
additive group of functions from `PLift` of $k = n$ to $G$. -/
abbrev eilenbergMacLaneModel (G : Type*) (n k : ℕ) : Type _ :=
  PLift (k = n) → G

variable (G n) in
/-- The canonical inclusion homomorphism $\iota : G \to \pi_n$ on `eilenbergMacLaneModel` for
$(G, n)$, sending $g \in G$ to the constant function on `PLift` of $n = n$. -/
@[expose]
def eilenbergMacLaneIota : G →+ eilenbergMacLaneModel G n n where
  toFun g _ := g
  map_zero' := rfl
  map_add' _ _ := rfl

variable (G n) in
/-- Definitional unfolding of `eilenbergMacLaneIota`. -/
lemma eilenbergMacLaneIota_def :
    eilenbergMacLaneIota G n =
      { toFun := fun g _ ↦ g
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `eilenbergMacLaneIota` at any `PLift` witness of $n = n$ returns $g$. -/
@[simp, grind =]
lemma eilenbergMacLaneIota_apply (g : G) (h : PLift (n = n)) :
    eilenbergMacLaneIota G n g h = g :=
  rfl

variable (G n) in
/-- The canonical retraction homomorphism $\rho : \pi_n \to G$ on `eilenbergMacLaneModel` for
$(G, n)$, evaluating a family at the canonical reflexivity witness (`PLift.up`) for $n = n$. -/
@[expose]
def eilenbergMacLaneRho : eilenbergMacLaneModel G n n →+ G where
  toFun x := x (PLift.up rfl)
  map_zero' := rfl
  map_add' _ _ := rfl

variable (G n) in
/-- Definitional unfolding of `eilenbergMacLaneRho`. -/
lemma eilenbergMacLaneRho_def :
    eilenbergMacLaneRho G n =
      { toFun := fun x ↦ x (PLift.up rfl)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `eilenbergMacLaneRho` evaluates its argument at `PLift.up rfl`. -/
@[simp, grind =]
lemma eilenbergMacLaneRho_apply (x : eilenbergMacLaneModel G n n) :
    eilenbergMacLaneRho G n x = x (PLift.up rfl) :=
  rfl

variable (G n) in
/-- For any additive commutative group $G$ and degree $n \in \mathbb{N}$, `eilenbergMacLaneModel`
for $(G, n)$ equipped with `eilenbergMacLaneIota` and `eilenbergMacLaneRho` is a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
theorem isEilenbergMacLaneGraded_eilenbergMacLaneModel :
    IsEilenbergMacLaneGraded G n (eilenbergMacLaneModel G n)
      (eilenbergMacLaneIota G n) (eilenbergMacLaneRho G n) := by
  refine ⟨⟨?_, ?_⟩, fun k hk x ↦ ?_⟩
  · ext g
    rfl
  · refine AddMonoidHom.ext fun x ↦ funext fun ⟨h⟩ ↦ ?_
    cases h
    rfl
  · funext ⟨h⟩
    exact (hk h).elim

/-- The loop-shifted $\mathbb{N}$-graded family $(\Omega\pi)_k = \pi_{k+1}$. -/
abbrev loopShift (π : ℕ → Type*) (k : ℕ) : Type _ :=
  π (k + 1)

/-- The $d$-fold iterated loop-shifted $\mathbb{N}$-graded family $(\Omega^d\pi)_k = \pi_{k+d}$. -/
abbrev iterLoopShift (d : ℕ) (π : ℕ → Type*) (k : ℕ) : Type _ :=
  π (k + d)

/-- The $0$-fold iterated loop shift $\Omega^0\pi$ agrees with $\pi$ in every degree. -/
lemma iterLoopShift_zero (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift 0 π k = π k :=
  rfl

/-- The $1$-fold iterated loop shift $\Omega^1\pi$ is definitionally $\Omega\pi$ (`loopShift`). -/
lemma iterLoopShift_one (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift 1 π k = loopShift π k :=
  rfl

/-- Iterated loop shifts compose additively in the shift degree:
$(\Omega^{d_1}(\Omega^{d_2}\pi))_k = (\Omega^{d_1 + d_2}\pi)_k$. -/
lemma iterLoopShift_add (d₁ d₂ : ℕ) (π : ℕ → Type*) (k : ℕ) :
    iterLoopShift d₁ (iterLoopShift d₂ π) k = iterLoopShift (d₁ + d₂) π k :=
  congrArg π (Nat.add_assoc k d₁ d₂)

end EilenbergMacLaneAndRepresentability

section CohomologyRepresentability

open CategoryTheory
open scoped Topology

/-- The homotopy equivalence relation (`ContinuousMap.Homotopic`) as a `Setoid` on $C(X, Y)$. -/
@[expose] def homotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Setoid C(X, Y) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- The type $[X, Y]$ of unbased homotopy classes of continuous maps $X \to Y$. -/
@[expose] def HomotopyClasses (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Quotient (homotopySetoid X Y)

namespace HomotopyClasses

variable {X X' X'' Y Z : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homotopy class $[f] \in [X, Y]$ of a continuous map $f : C(X, Y)$. -/
@[expose] def mk (f : C(X, Y)) : HomotopyClasses X Y := Quotient.mk (homotopySetoid X Y) f

/-- Two continuous maps represent the same class in $[X, Y]$ iff they are homotopic. -/
lemma mk_eq_iff {f g : C(X, Y)} : mk f = mk g ↔ f.Homotopic g :=
  Quotient.eq (r := homotopySetoid X Y)

/-- Induction principle for homotopy classes $[X, Y]$. -/
@[elab_as_elim] lemma ind {motive : HomotopyClasses X Y → Prop} (h : ∀ f : C(X, Y), motive (mk f))
    (c : HomotopyClasses X Y) : motive c := Quotient.ind h c

/-- Contravariant precomposition $g^* : [X, Y] \to [X', Y]$, $[f] \mapsto [f \circ g]$. -/
@[expose] def precomp (g : C(X', X)) : HomotopyClasses X Y → HomotopyClasses X' Y :=
  Quotient.lift (fun f ↦ mk (f.comp g))
    fun _ _ hf ↦ mk_eq_iff.mpr (hf.comp (ContinuousMap.Homotopic.refl g))

/-- Evaluating `HomotopyClasses.precomp` on $[f]$ yields $[f \circ g]$. -/
@[simp, grind =] lemma precomp_mk (g : C(X', X)) (f : C(X, Y)) :
    precomp g (mk f) = mk (f.comp g) := rfl

/-- Precomposition with the identity map is the identity on $[X, Y]$. -/
@[simp, grind =] lemma precomp_id (c : HomotopyClasses X Y) :
    precomp (ContinuousMap.id X) c = c := by
  induction c using ind with | h f => exact congrArg mk (ContinuousMap.comp_id f)

/-- Contravariant functoriality of `HomotopyClasses.precomp`. -/
lemma precomp_comp (g₁ : C(X', X)) (g₂ : C(X'', X')) (c : HomotopyClasses X Y) :
    precomp (g₁.comp g₂) c = precomp g₂ (precomp g₁ c) := by
  induction c using ind with | h f => exact congrArg mk (ContinuousMap.comp_assoc f g₁ g₂).symm

/-- Homotopic maps $g_0 \simeq g_1 : C(X', X)$ induce the same precomposition map. -/
theorem precomp_congr {g₀ g₁ : C(X', X)} (hg : g₀.Homotopic g₁) (c : HomotopyClasses X Y) :
    precomp g₀ c = precomp g₁ c := by
  induction c using ind with
  | h f => exact mk_eq_iff.mpr ((ContinuousMap.Homotopic.refl f).comp hg)

/-- Covariant postcomposition $h_* : [X, Y] \to [X, Z]$, $[f] \mapsto [h \circ f]$. -/
@[expose] def postcomp (h : C(Y, Z)) : HomotopyClasses X Y → HomotopyClasses X Z :=
  Quotient.lift (fun f ↦ mk (h.comp f))
    fun _ _ hf ↦ mk_eq_iff.mpr ((ContinuousMap.Homotopic.refl h).comp hf)

/-- Evaluating `HomotopyClasses.postcomp` on $[f]$ yields $[h \circ f]$. -/
@[simp, grind =] lemma postcomp_mk (h : C(Y, Z)) (f : C(X, Y)) :
    postcomp h (mk f) = mk (h.comp f) := rfl

/-- Postcomposition with the identity map is the identity on $[X, Y]$. -/
@[simp, grind =] lemma postcomp_id (c : HomotopyClasses X Y) :
    postcomp (ContinuousMap.id Y) c = c := by
  induction c using ind with | h f => exact congrArg mk (ContinuousMap.id_comp f)

/-- Covariant functoriality of `HomotopyClasses.postcomp`. -/
lemma postcomp_comp {W : Type*} [TopologicalSpace W] (h₂ : C(Z, W)) (h₁ : C(Y, Z))
    (c : HomotopyClasses X Y) : postcomp (h₂.comp h₁) c = postcomp h₂ (postcomp h₁ c) := by
  induction c using ind with | h f => exact congrArg mk (ContinuousMap.comp_assoc h₂ h₁ f)

/-- Homotopic maps $h_0 \simeq h_1 : C(Y, Z)$ induce the same postcomposition map. -/
theorem postcomp_congr {h₀ h₁ : C(Y, Z)} (hh : h₀.Homotopic h₁) (c : HomotopyClasses X Y) :
    postcomp h₀ c = postcomp h₁ c := by
  induction c using ind with
  | h f => exact mk_eq_iff.mpr (hh.comp (ContinuousMap.Homotopic.refl f))

/-- A homotopy equivalence $e : Y \simeq_h Z$ induces a bijection $[X, Y] \simeq [X, Z]$. -/
@[expose] def equivOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv Y Z) :
    HomotopyClasses X Y ≃ HomotopyClasses X Z where
  toFun := postcomp e.toFun
  invFun := postcomp e.invFun
  left_inv c := by rw [← postcomp_comp, postcomp_congr e.left_inv, postcomp_id]
  right_inv c := by rw [← postcomp_comp, postcomp_congr e.right_inv, postcomp_id]

section
variable [AddCommGroup Y] [IsTopologicalAddGroup Y]

/-- Pointwise addition of continuous maps into a topological abelian group $Y$ descends to a
canonical `AddCommGroup` structure on $[X, Y]$. -/
instance instAddCommGroup : AddCommGroup (HomotopyClasses X Y) :=
  let add₀ : HomotopyClasses X Y → HomotopyClasses X Y → HomotopyClasses X Y :=
    Quotient.lift₂ (fun f g ↦ mk (f + g)) fun _ _ _ _ ⟨F⟩ ⟨G⟩ ↦ mk_eq_iff.mpr ⟨{
      toFun := fun p ↦ F p + G p, continuous_toFun := F.continuous.add G.continuous
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩
  let neg₀ : HomotopyClasses X Y → HomotopyClasses X Y :=
    Quotient.lift (fun f ↦ mk (-f)) fun _ _ ⟨F⟩ ↦ mk_eq_iff.mpr ⟨{
      toFun := fun p ↦ -F p, continuous_toFun := F.continuous.neg
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩
  let nsmul₀ := @nsmulRec (HomotopyClasses X Y) ⟨mk 0⟩ ⟨add₀⟩
  { zero := mk 0, add := add₀, neg := neg₀, nsmul := nsmul₀
    zsmul := @zsmulRec (HomotopyClasses X Y) ⟨mk 0⟩ ⟨add₀⟩ ⟨neg₀⟩ nsmul₀
    add_assoc := fun a b c ↦ by
      induction a using ind with | h f => induction b using ind with | h g =>
      induction c using ind with | h h => exact congrArg mk (add_assoc f g h)
    zero_add := fun a ↦ by induction a using ind with | h f => exact congrArg mk (zero_add f)
    add_zero := fun a ↦ by induction a using ind with | h f => exact congrArg mk (add_zero f)
    neg_add_cancel := fun a ↦ by
      induction a using ind with | h f => exact congrArg mk (neg_add_cancel f)
    add_comm := fun a b ↦ by
      induction a using ind with | h f => induction b using ind with | h g =>
      exact congrArg mk (add_comm f g) }

/-- The zero element of $[X, Y]$ is the homotopy class of the zero map. -/
@[simp, grind =] lemma mk_zero : mk (0 : C(X, Y)) = (0 : HomotopyClasses X Y) := rfl

/-- Addition in $[X, Y]$ is represented by pointwise addition of continuous maps. -/
@[simp, grind =] lemma mk_add (f g : C(X, Y)) : mk (f + g) = mk f + mk g := rfl

/-- Negation in $[X, Y]$ is represented by pointwise negation of continuous maps. -/
@[simp, grind =] lemma mk_neg (f : C(X, Y)) : mk (-f) = -mk f := rfl

/-- Precomposition along $g : C(X', X)$ is an additive homomorphism $[X, Y] \to [X', Y]$. -/
@[expose] def precompAddHom (g : C(X', X)) : HomotopyClasses X Y →+ HomotopyClasses X' Y where
  toFun := precomp g
  map_zero' := by change mk ((0 : C(X, Y)).comp g) = mk 0; congr 1
  map_add' a b := by
    induction a using ind with | h f₁ => induction b using ind with | h f₂ =>
    change mk ((f₁ + f₂).comp g) = mk (f₁.comp g + f₂.comp g); congr 1
end
end HomotopyClasses

/-- Singular cohomology module $H^n(X; M)$ over a commutative ring $k$. -/
noncomputable abbrev SingularCohomologyMod (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]
    (M : ModuleCat.{0} k) (n : ℕ) : ModuleCat.{0} k :=
  (TopCat.of X).singularCohomology (ModuleCat.of k k) k M n

/-- Integral-chain singular cohomology $H^n(X; G)$ of $X$ with coefficients in $G$. -/
noncomputable abbrev SingularCohomologyGroup (X : Type) [TopologicalSpace X]
    (G : Type) [AddCommGroup G] (n : ℕ) : Type :=
  SingularCohomologyMod ℤ X (ModuleCat.of ℤ G) n

/-- The Kronecker pairing $H^n(X; M) \to \mathrm{Hom}_k(H_n(X; k), M)$ over $k$. -/
@[expose] noncomputable def singularCohomologyKroneckerMod {k : Type} [CommRing k] {X : Type}
    [TopologicalSpace X] {M : ModuleCat.{0} k} (n : ℕ) :
    SingularCohomologyMod k X M n →ₗ[k]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (ModuleCat.of k k)).obj (TopCat.of X) ⟶ M) :=
  (TopCat.of X).singularKronecker (R := ModuleCat.of k k) (M := M) k n

/-- Pullback morphism on `SingularCohomologyMod` induced by $f : C(X, Y)$. -/
@[expose] noncomputable def singularCohomologyPullbackMod {k : Type} [CommRing k] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {M : ModuleCat.{0} k} (n : ℕ) (f : C(X, Y)) :
    SingularCohomologyMod k Y M n ⟶ SingularCohomologyMod k X M n :=
  TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) (TopCat.ofHom f) n

section
variable {k : Type} [CommRing k] {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] {M : ModuleCat.{0} k}
private lemma singularCohomologyPullbackMod_id (n : ℕ) :
    singularCohomologyPullbackMod (k := k) (M := M) n (ContinuousMap.id X) = 𝟙 _ :=
  TopCat.singularCohomologyMap_id (R := ModuleCat.of k k) (k := k) (M := M) (TopCat.of X) n
private lemma singularCohomologyPullbackMod_comp (n : ℕ) (f : C(X, Y)) (g : C(X', X)) :
    singularCohomologyPullbackMod (k := k) (M := M) n (f.comp g) =
      singularCohomologyPullbackMod n f ≫ singularCohomologyPullbackMod n g :=
  TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k) (M := M)
    (TopCat.ofHom g) (TopCat.ofHom f) n
private lemma singularCohomologyPullbackMod_congr (n : ℕ) {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.Homotopy f₀ f₁) :
    singularCohomologyPullbackMod (k := k) (M := M) n f₀ =
      singularCohomologyPullbackMod (k := k) (M := M) n f₁ :=
  TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f₀) (g := TopCat.ofHom f₁) H
    (ModuleCat.of k k) k M n
private lemma singularCohomologyKroneckerMod_naturality (n : ℕ) (f : C(X, Y))
    (u : SingularCohomologyMod k Y M n) :
    singularCohomologyKroneckerMod n (singularCohomologyPullbackMod n f u) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom f) ≫ singularCohomologyKroneckerMod n u :=
  TopCat.singularKronecker_naturality (R := ModuleCat.of k k) (M := M) (TopCat.ofHom f) k n u
private lemma singularCohomologyKroneckerMod_bijective_zero :
    Function.Bijective (singularCohomologyKroneckerMod (k := k) (X := X) (M := M) 0) :=
  (TopCat.of X).singularKronecker_bijective_zero (R := ModuleCat.of k k) (M := M) k
end
section SingularCohomologyPullback
variable {X X' Y K K' G : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace K'] [AddCommGroup G]

/-- The contravariant pullback homomorphism $f^* : H^n(Y; G) \to H^n(X; G)$ induced by $f$. -/
@[expose] noncomputable def singularCohomologyPullback (n : ℕ) (f : C(X, Y)) :
    SingularCohomologyGroup Y G n →+ SingularCohomologyGroup X G n :=
  (singularCohomologyPullbackMod (k := ℤ) (M := ModuleCat.of ℤ G) n f).hom.toAddMonoidHom

/-- The identity map induces the identity pullback on singular cohomology. -/
@[simp, grind =] lemma singularCohomologyPullback_id (n : ℕ) (u : SingularCohomologyGroup X G n) :
    singularCohomologyPullback n (ContinuousMap.id X) u = u := by
  change (singularCohomologyPullbackMod (k := ℤ) (M := ModuleCat.of ℤ G) n
    (ContinuousMap.id X)) u = u; rw [singularCohomologyPullbackMod_id]; rfl

/-- Contravariant functoriality of singular cohomology pullback: $(f \circ g)^* = g^* \circ f^*$. -/
lemma singularCohomologyPullback_comp (n : ℕ) (f : C(X, Y)) (g : C(X', X))
    (u : SingularCohomologyGroup Y G n) :
    singularCohomologyPullback n (f.comp g) u =
      singularCohomologyPullback n g (singularCohomologyPullback n f u) := by
  change (singularCohomologyPullbackMod (k := ℤ) (M := ModuleCat.of ℤ G) n (f.comp g)) u = _
  rw [singularCohomologyPullbackMod_comp]; rfl

/-- Homotopy invariance of singular cohomology pullback: homotopic maps induce equal pullbacks. -/
theorem singularCohomologyPullback_congr (n : ℕ) {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    singularCohomologyPullback (G := G) n f₀ = singularCohomologyPullback n f₁ := by
  obtain ⟨H⟩ := h; ext u
  exact congrArg (fun φ ↦ φ u) (singularCohomologyPullbackMod_congr (k := ℤ) n H)

/-- Pullback evaluation $\mathrm{ev}_\iota : [X, K] \to H^n(X; G)$, $[f] \mapsto f^*(\iota)$. -/
@[expose] noncomputable def cohomologyPullbackEval (n : ℕ) (ι : SingularCohomologyGroup K G n) :
    HomotopyClasses X K → SingularCohomologyGroup X G n :=
  Quotient.lift (fun f : C(X, K) ↦ singularCohomologyPullback n f ι)
    fun _ _ h ↦ congrArg (fun φ ↦ φ ι) (singularCohomologyPullback_congr n h)

/-- Evaluating `cohomologyPullbackEval` on $[f]$ yields $f^*(\iota)$. -/
@[simp, grind =] lemma cohomologyPullbackEval_mk (n : ℕ) (ι : SingularCohomologyGroup K G n)
    (f : C(X, K)) :
    cohomologyPullbackEval n ι (HomotopyClasses.mk f) = singularCohomologyPullback n f ι := rfl

/-- Contravariant naturality of `cohomologyPullbackEval` in $X$. -/
theorem cohomologyPullbackEval_precomp (n : ℕ) (ι : SingularCohomologyGroup K G n)
    (g : C(X', X)) (c : HomotopyClasses X K) :
    cohomologyPullbackEval n ι (HomotopyClasses.precomp g c) =
      singularCohomologyPullback n g (cohomologyPullbackEval n ι c) := by
  induction c using HomotopyClasses.ind with | h f => exact singularCohomologyPullback_comp n f g ι

/-- Compatibility of `cohomologyPullbackEval` with postcomposition in the target space. -/
theorem cohomologyPullbackEval_postcomp (n : ℕ) (ι : SingularCohomologyGroup K' G n)
    (h : C(K, K')) (c : HomotopyClasses X K) :
    cohomologyPullbackEval n ι (HomotopyClasses.postcomp h c) =
      cohomologyPullbackEval n (singularCohomologyPullback n h ι) c := by
  induction c using HomotopyClasses.ind with | h f => exact singularCohomologyPullback_comp n h f ι

/-- Singular cohomology representability: $(K, \iota)$ represents $H^n(-; G)$ on $\mathcal{P}$ if
$[X, K] \to H^n(X; G)$, $[f] \mapsto f^*(\iota)$, is bijective for every $X \in \mathcal{P}$. -/
@[expose] def IsRepresentableCohomology (G : Type) [AddCommGroup G] (n : ℕ)
    (P : TopCat.{0} → Prop) (K : Type) [TopologicalSpace K]
    (ι : SingularCohomologyGroup K G n) : Prop :=
  ∀ (X : Type) [TopologicalSpace X], P (TopCat.of X) →
    Function.Bijective (cohomologyPullbackEval (X := X) n ι)

/-- Definitional characterization of `IsRepresentableCohomology`. -/
@[grind =] lemma isRepresentableCohomology_iff {n : ℕ} {P : TopCat.{0} → Prop}
    {ι : SingularCohomologyGroup K G n} :
    IsRepresentableCohomology G n P K ι ↔
      ∀ (X : Type) [TopologicalSpace X], P (TopCat.of X) →
        Function.Bijective (cohomologyPullbackEval (X := X) n ι) := Iff.rfl

namespace IsRepresentableCohomology
variable {n : ℕ} {P : TopCat.{0} → Prop} {ι : SingularCohomologyGroup K G n}

/-- Under `IsRepresentableCohomology`, pullback evaluation $[X, K] \to H^n(X; G)$ is bijective. -/
theorem bijective_eval (h : IsRepresentableCohomology G n P K ι) (hX : P (TopCat.of X)) :
    Function.Bijective (cohomologyPullbackEval (X := X) n ι) := h X hX

/-- The canonical natural bijection $[X, K] \simeq H^n(X; G)$ for $X \in \mathcal{P}$. -/
@[expose] noncomputable def equiv (h : IsRepresentableCohomology G n P K ι)
    (hX : P (TopCat.of X)) : HomotopyClasses X K ≃ SingularCohomologyGroup X G n :=
  Equiv.ofBijective (cohomologyPullbackEval n ι) (h.bijective_eval hX)

/-- The canonical classification map $\Phi : H^n(X; G) \to [X, K]$ inverse to pullback. -/
@[expose] noncomputable def classify (h : IsRepresentableCohomology G n P K ι)
    (hX : P (TopCat.of X)) : SingularCohomologyGroup X G n → HomotopyClasses X K :=
  (h.equiv hX).symm

/-- Left-inverse identity $\Phi(\mathrm{ev}_\iota(c)) = c$ for representable cohomology. -/
@[simp, grind =] lemma classify_eval (h : IsRepresentableCohomology G n P K ι)
    (hX : P (TopCat.of X)) (c : HomotopyClasses X K) :
    h.classify hX (cohomologyPullbackEval n ι c) = c := (h.equiv hX).symm_apply_apply c

/-- Right-inverse identity $\mathrm{ev}_\iota(\Phi(u)) = u$ for representable cohomology. -/
@[simp, grind =] lemma eval_classify (h : IsRepresentableCohomology G n P K ι)
    (hX : P (TopCat.of X)) (u : SingularCohomologyGroup X G n) :
    cohomologyPullbackEval n ι (h.classify hX u) = u := (h.equiv hX).apply_symm_apply u

/-- Under `IsRepresentableCohomology`, the classification map $\Phi$ is bijective. -/
theorem bijective_classify (h : IsRepresentableCohomology G n P K ι) (hX : P (TopCat.of X)) :
    Function.Bijective (h.classify hX) := (h.equiv hX).symm.bijective

/-- Contravariant naturality of the classification map: $\Phi_{X'}(g^* u) = g^*(\Phi_X(u))$. -/
theorem classify_naturality (h : IsRepresentableCohomology G n P K ι)
    (hX : P (TopCat.of X)) (hX' : P (TopCat.of X')) (g : C(X', X))
    (u : SingularCohomologyGroup X G n) :
    h.classify hX' (singularCohomologyPullback n g u) =
      HomotopyClasses.precomp g (h.classify hX u) := by
  apply (h.bijective_eval hX').injective
  rw [h.eval_classify hX', cohomologyPullbackEval_precomp, h.eval_classify hX]

/-- Uniqueness of classifying maps up to homotopy. -/
theorem homotopic_of_pullback_eq (h : IsRepresentableCohomology G n P K ι) (hX : P (TopCat.of X))
    {f₁ f₂ : C(X, K)}
    (hf : singularCohomologyPullback n f₁ ι = singularCohomologyPullback n f₂ ι) :
    f₁.Homotopic f₂ := HomotopyClasses.mk_eq_iff.mp ((h.bijective_eval hX).injective hf)

/-- Monotonicity of `IsRepresentableCohomology` under restricting the class of spaces. -/
theorem mono {P' : TopCat.{0} → Prop} (h : IsRepresentableCohomology G n P K ι)
    (hP : ∀ Z : TopCat.{0}, P' Z → P Z) : IsRepresentableCohomology G n P' K ι :=
  fun Z _ hZ ↦ h Z (hP (TopCat.of Z) hZ)

/-- Homotopy invariance of representing pairs under $e : K \simeq_h K'$. -/
theorem of_homotopyEquiv (h : IsRepresentableCohomology G n P K ι)
    (e : ContinuousMap.HomotopyEquiv K K') :
    IsRepresentableCohomology G n P K' (singularCohomologyPullback n e.invFun ι) := by
  intro Z _ hZ
  have hcomp : cohomologyPullbackEval (X := Z) n (singularCohomologyPullback n e.invFun ι) =
      cohomologyPullbackEval n ι ∘ (HomotopyClasses.equivOfHomotopyEquiv e).symm :=
    funext fun c ↦ (cohomologyPullbackEval_postcomp n ι e.invFun c).symm
  rw [hcomp]; exact (h Z hZ).comp (HomotopyClasses.equivOfHomotopyEquiv e).symm.bijective

/-- **Yoneda uniqueness up to homotopy equivalence**: two pairs $(K, \iota)$ and $(K', \iota')$
representing $H^n(-; G)$ on $\mathcal{P}$ with $K, K' \in \mathcal{P}$ admit a homotopy
equivalence $e : K \simeq_h K'$ with $e^*(\iota') = \iota$ and $(e^{-1})^*(\iota) = \iota'$. -/
theorem exists_homotopyEquiv {ι' : SingularCohomologyGroup K' G n}
    (h : IsRepresentableCohomology G n P K ι) (h' : IsRepresentableCohomology G n P K' ι')
    (hK : P (TopCat.of K)) (hK' : P (TopCat.of K')) :
    ∃ e : ContinuousMap.HomotopyEquiv K K',
      singularCohomologyPullback n e.toFun ι' = ι ∧
      singularCohomologyPullback n e.invFun ι = ι' := by
  obtain ⟨cf, hcf⟩ := (h'.bijective_eval hK).surjective ι
  obtain ⟨cg, hcg⟩ := (h.bijective_eval hK').surjective ι'
  induction cf using HomotopyClasses.ind with | h f =>
  induction cg using HomotopyClasses.ind with | h g =>
  rw [cohomologyPullbackEval_mk] at hcf hcg
  exact ⟨⟨f, g,
    h.homotopic_of_pullback_eq hK (by
      rw [singularCohomologyPullback_comp, hcg, hcf, singularCohomologyPullback_id]),
    h'.homotopic_of_pullback_eq hK' (by
      rw [singularCohomologyPullback_comp, hcf, hcg, singularCohomologyPullback_id])⟩, hcf, hcg⟩
end IsRepresentableCohomology
end SingularCohomologyPullback

section DegreeZeroRepresentability
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]

/-- Pointwise evaluation $\mathrm{ev}_x : H^0(X; G) \to G$ via Kronecker pairing with $[x]$. -/
@[expose] noncomputable def singularCohomologyZeroEvalG (x : X) :
    SingularCohomologyGroup X G 0 →+ G where
  toFun u := ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x ≫
    singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) 0 u).hom) (1 : ℤ)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Naturality of point evaluation: $\mathrm{ev}_x(f^* u) = \mathrm{ev}_{f(x)}(u)$. -/
@[simp] lemma singularCohomologyZeroEvalG_naturality (f : C(X, Y)) (x : X)
    (u : SingularCohomologyGroup Y G 0) :
    singularCohomologyZeroEvalG x (singularCohomologyPullback 0 f u) =
      singularCohomologyZeroEvalG (f x) u := by
  change ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x ≫
    singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) 0
      (singularCohomologyPullbackMod (k := ℤ) (M := ModuleCat.of ℤ G) 0 f u)).hom) (1 : ℤ) = _
  rw [singularCohomologyKroneckerMod_naturality, TauCeti.singularHomology₀Section_naturality_assoc]
  rfl

/-- Point values of a degree-$0$ singular cohomology class are constant on path components. -/
theorem singularCohomologyZeroEvalG_eq_of_joined {x y : X} (h : Joined x y)
    (u : SingularCohomologyGroup X G 0) :
    singularCohomologyZeroEvalG x u = singularCohomologyZeroEvalG y u := by
  simp only [singularCohomologyZeroEvalG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [TauCeti.singularHomology₀Section_eq_of_joined (X := TopCat.of X) _ h]

/-- Extensionality for $H^0(X; G)$: a degree-$0$ class is determined by its point values. -/
theorem singularCohomologyZeroEvalG_ext {u v : SingularCohomologyGroup X G 0}
    (h : ∀ x : X, singularCohomologyZeroEvalG x u = singularCohomologyZeroEvalG x v) : u = v := by
  refine (singularCohomologyKroneckerMod_bijective_zero (k := ℤ) (X := X)
    (M := ModuleCat.of ℤ G)).1 (TauCeti.singularHomology₀_hom_ext (X := TopCat.of X) _ fun x ↦ ?_)
  ext; exact h x

/-- Every function $f : X \to G$ constant on path components arises from a class in $H^0(X; G)$. -/
theorem exists_singularCohomologyZeroEvalG_eq (f : X → G)
    (hf : ∀ ⦃x y : X⦄, Joined x y → f x = f y) :
    ∃ u : SingularCohomologyGroup X G 0, ∀ x : X, singularCohomologyZeroEvalG x u = f x := by
  let v : X → (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ G) :=
    fun x ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ G (f x))
  have hv : ∀ ⦃x y : X⦄, Path x y → v x = v y := fun x y γ ↦ by dsimp only [v]; rw [hf ⟨γ⟩]
  obtain ⟨u, hu⟩ := (singularCohomologyKroneckerMod_bijective_zero (k := ℤ) (X := X)
    (M := ModuleCat.of ℤ G)).2
    (TauCeti.singularHomology₀Desc (X := TopCat.of X) (ModuleCat.of ℤ ℤ) v hv)
  refine ⟨u, fun x ↦ ?_⟩
  simp only [singularCohomologyZeroEvalG, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hu,
    TauCeti.singularHomology₀Section_singularHomology₀Desc]
  exact one_smul ℤ (f x)

variable (G) in
/-- Canonical universal degree-$0$ class $\iota_0 \in H^0(G; G)$ on discrete $G$, sending
$g \mapsto g$. -/
noncomputable def universalClassZero [TopologicalSpace G] [DiscreteTopology G] :
    SingularCohomologyGroup G G 0 :=
  (exists_singularCohomologyZeroEvalG_eq (X := G) (G := G) id
    fun _ _ h ↦ h.eq_of_totallyDisconnectedSpace).choose

/-- Evaluating `universalClassZero G` at any point $g \in G$ returns $g$. -/
@[simp] lemma singularCohomologyZeroEvalG_universalClassZero [TopologicalSpace G]
    [DiscreteTopology G] (g : G) :
    singularCohomologyZeroEvalG g (universalClassZero G) = g :=
  (exists_singularCohomologyZeroEvalG_eq (X := G) (G := G) id
    fun _ _ h ↦ h.eq_of_totallyDisconnectedSpace).choose_spec g

/-- Pulling back `universalClassZero G` along $f : C(X, G)$ evaluates to $f(x)$ at $x \in X$. -/
lemma singularCohomologyZeroEvalG_pullback_universalClassZero [TopologicalSpace G]
    [DiscreteTopology G] (f : C(X, G)) (x : X) :
    singularCohomologyZeroEvalG x
      (singularCohomologyPullback 0 f (universalClassZero G)) = f x := by
  rw [singularCohomologyZeroEvalG_naturality, singularCohomologyZeroEvalG_universalClassZero]

/-- Pulling back `universalClassZero G` is an additive homomorphism $[X, G] \to H^0(X; G)$. -/
@[expose] noncomputable def cohomologyPullbackEvalAddHomZero (X G : Type) [TopologicalSpace X]
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    HomotopyClasses X G →+ SingularCohomologyGroup X G 0 where
  toFun := cohomologyPullbackEval 0 (universalClassZero G)
  map_zero' := singularCohomologyZeroEvalG_ext fun x ↦ by
    change singularCohomologyZeroEvalG x
      (singularCohomologyPullback 0 (0 : C(X, G)) (universalClassZero G)) = _
    rw [singularCohomologyZeroEvalG_pullback_universalClassZero, map_zero]; rfl
  map_add' a b := by
    induction a using HomotopyClasses.ind with | h f =>
    induction b using HomotopyClasses.ind with | h g =>
    exact singularCohomologyZeroEvalG_ext fun x ↦ by
      change singularCohomologyZeroEvalG x
        (singularCohomologyPullback 0 (f + g) (universalClassZero G)) = _
      simp [map_add]

/-- **Degree-$0$ Cohomology Representability Theorem**: for every discrete abelian group $G$
(the Eilenberg–Mac Lane space $K(G, 0)$), $(G, \iota_0)$ represents $H^0(-; G)$ on all locally
path-connected spaces (`LocallyPathConnectedSpace`). -/
theorem isRepresentableCohomology_zero (G : Type) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsRepresentableCohomology G 0 (fun Z ↦ LocallyPathConnectedSpace Z) G
      (universalClassZero G) := by
  intro Z _ hZ; refine ⟨fun c₁ c₂ hc ↦ ?_, fun u ↦ ?_⟩
  · induction c₁ using HomotopyClasses.ind with | h f₁ =>
    induction c₂ using HomotopyClasses.ind with | h f₂ =>
    apply congrArg HomotopyClasses.mk; ext x
    simpa [cohomologyPullbackEval_mk] using congrArg (singularCohomologyZeroEvalG x) hc
  · have hcont : Continuous fun z : Z ↦ singularCohomologyZeroEvalG z u := by
      rw [continuous_discrete_rng]; intro g; rw [isOpen_iff_mem_nhds]; intro z hz
      filter_upwards [(IsOpen.pathComponent z).mem_nhds (mem_pathComponent_self z)] with y hy
      change singularCohomologyZeroEvalG y u = g
      rw [← singularCohomologyZeroEvalG_eq_of_joined hy u]; exact hz
    refine ⟨HomotopyClasses.mk ⟨fun z ↦ singularCohomologyZeroEvalG z u, hcont⟩,
      singularCohomologyZeroEvalG_ext fun z ↦ ?_⟩
    rw [cohomologyPullbackEval_mk, singularCohomologyZeroEvalG_pullback_universalClassZero]; rfl

/-- Canonical additive isomorphism $[X, G] \simeq_+ H^0(X; G)$ for locally path-connected $X$
and discrete abelian $G$. -/
@[expose] noncomputable def cohomologyPullbackEvalAddEquivZero (X G : Type) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    HomotopyClasses X G ≃+ SingularCohomologyGroup X G 0 :=
  AddEquiv.ofBijective (cohomologyPullbackEvalAddHomZero X G)
    (isRepresentableCohomology_zero G X inferInstance)

/-- Non-tautology witness: for nontrivial $G$ and any space $K$, $(K, 0)$ does not represent
$H^0(-; G)$. -/
theorem not_isRepresentableCohomology_zero_class (G : Type) [AddCommGroup G] [Nontrivial G]
    (K : Type) [TopologicalSpace K] :
    ¬ IsRepresentableCohomology G 0 (fun Z ↦ LocallyPathConnectedSpace Z) K 0 := by
  intro h; obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨u, hu⟩ := exists_singularCohomologyZeroEvalG_eq (X := PUnit) (G := G)
    (fun _ ↦ g) (fun _ _ _ ↦ rfl)
  obtain ⟨c, hc⟩ := (h PUnit inferInstance).surjective u
  induction c using HomotopyClasses.ind with | h f =>
  rw [cohomologyPullbackEval_mk, map_zero] at hc
  have h0 := hu PUnit.unit; rw [← hc, map_zero] at h0; exact hg h0.symm

/-- Non-tautology witness: for nontrivial $G$, `PUnit` cannot represent $H^0(-; G)$ with any
class $\iota$. -/
theorem not_isRepresentableCohomology_punit (G : Type) [AddCommGroup G] [Nontrivial G]
    (ι : SingularCohomologyGroup PUnit G 0) :
    ¬ IsRepresentableCohomology G 0 (fun Z ↦ LocallyPathConnectedSpace Z) PUnit ι := by
  intro h; obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨u₁, hu₁⟩ := exists_singularCohomologyZeroEvalG_eq (X := PUnit) (G := G)
    (fun _ ↦ 0) (fun _ _ _ ↦ rfl)
  obtain ⟨u₂, hu₂⟩ := exists_singularCohomologyZeroEvalG_eq (X := PUnit) (G := G)
    (fun _ ↦ g) (fun _ _ _ ↦ rfl)
  obtain ⟨c₁, hc₁⟩ := (h PUnit inferInstance).surjective u₁
  obtain ⟨c₂, hc₂⟩ := (h PUnit inferInstance).surjective u₂
  have hc12 : c₁ = c₂ := by
    induction c₁ using HomotopyClasses.ind with | h f₁ =>
    induction c₂ using HomotopyClasses.ind with | h f₂ =>
    apply congrArg HomotopyClasses.mk; ext x
  have h0 := hu₁ PUnit.unit
  rw [show u₁ = u₂ by rw [← hc₁, ← hc₂, hc12], hu₂ PUnit.unit] at h0; exact hg h0
end DegreeZeroRepresentability

section HigherFundamentalClass
open scoped Topology.Homotopy

private lemma projective_of_isZero {Z : ModuleCat.{0} ℤ} (hZ : Limits.IsZero Z) : Projective Z :=
  ⟨fun _ _ _ ↦ ⟨0, hZ.eq_of_src _ _⟩⟩

variable {K G : Type} [TopologicalSpace K] {k₀ : K} [PathConnectedSpace K]
  [Subsingleton (π_ 1 K k₀)] [AddCommGroup G] {m : ℕ}
  {ι : G →+ ReducedAbelianizedHomotopyGroup K k₀ (m + 2)}
  {ρ : ReducedAbelianizedHomotopyGroup K k₀ (m + 2) →+ G}

/-- **Existence and uniqueness of the universal fundamental cohomology class** via the Hurewicz
and Universal Coefficient theorems: for a path-connected, simply connected space $(K, k_0)$ whose
`ReducedAbelianizedHomotopyGroup` carries a graded $K(G, m + 2)$ structure $(\iota, \rho)$, there
exists a unique class $u \in H^{m+2}(K; G)$ whose Kronecker pairing with the integral Hurewicz map
$h_{m+2} : \pi_{m+2}(K, k_0) \to H_{m+2}(K; \mathbb{Z})$ equals $\rho$. -/
theorem IsEilenbergMacLaneGraded.existsUnique_fundamentalClass
    (h : IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup K k₀) ι ρ) :
    ∃! u : SingularCohomologyGroup K G (m + 2),
      ∀ a : ReducedAbelianizedHomotopyGroup K k₀ (m + 2),
        (singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) (m + 2) u).hom
          (HomotopyGroup.hurewiczIntHom K k₀ (m + 1) a) = ρ a := by
  have hK : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) K k₀) := fun k hk ↦ by
    match k with
    | 0 => exact (subsingleton_homotopyGroup_zero_iff_pathConnectedSpace K k₀).mpr inferInstance
    | 1 => exact inferInstance
    | r + 2 =>
      have : Subsingleton (ReducedAbelianizedHomotopyGroup K k₀ (r + 2)) :=
        h.subsingleton_of_ne (by omega)
      exact (reducedAbelianizedHomotopyGroupAddTwoMulEquiv K k₀ r).symm.injective.subsingleton
  have : Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of K)) :=
    projective_of_isZero (TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
      (X := TopCat.of K) hK ℤ (Nat.succ_ne_zero m) (Nat.lt_succ_self (m + 1)))
  have hbij : Function.Bijective
      (singularCohomologyKroneckerMod (k := ℤ) (X := K) (M := ModuleCat.of ℤ G) (m + 2)) :=
    (TopCat.of K).singularKronecker_bijective_succ_of_projective_homology
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ G) (m + 1)
  let hur := HomotopyGroup.hurewiczAddEquiv hK
  let H : ModuleCat.{0} ℤ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
    (m + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of K)
  let φ : H →+ G := ρ.comp hur.symm.toAddMonoidHom
  let f : H →ₗ[ℤ] G :=
    { toFun := φ, map_add' := φ.map_add
      map_smul' := fun r x ↦
        (congrArg φ (int_smul_eq_zsmul H.isModule r x)).trans (map_zsmul φ r x) }
  obtain ⟨u, hu⟩ := hbij.surjective (ModuleCat.ofHom f)
  refine ⟨u, fun a ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hu]; change ρ (hur.symm (HomotopyGroup.hurewiczIntHom K k₀ (m + 1) a)) = ρ a
    rw [← HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom hK a]
    exact congrArg ρ (hur.symm_apply_apply a)
  · apply hbij.injective; rw [hu]; ext z; obtain ⟨a, rfl⟩ := hur.surjective z
    have hza := hv a; rw [← HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom hK a] at hza
    rw [hza]; change ρ a = ρ (hur.symm (hur a)); rw [hur.symm_apply_apply]

/-- The canonical universal fundamental class $\iota_{m+2} \in H^{m+2}(K; G)$ of a topological
$K(G, m + 2)$ space $(K, k_0)$. -/
noncomputable def IsEilenbergMacLaneGraded.fundamentalClass
    (h : IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup K k₀) ι ρ) :
    SingularCohomologyGroup K G (m + 2) := h.existsUnique_fundamentalClass.choose

/-- Pairing `IsEilenbergMacLaneGraded.fundamentalClass` with the Hurewicz class of $a$ gives
$\rho(a)$. -/
theorem IsEilenbergMacLaneGraded.kronecker_fundamentalClass_hurewicz
    (h : IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup K k₀) ι ρ)
    (a : ReducedAbelianizedHomotopyGroup K k₀ (m + 2)) :
    (singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) (m + 2)
      h.fundamentalClass).hom (HomotopyGroup.hurewiczIntHom K k₀ (m + 1) a) = ρ a :=
  h.existsUnique_fundamentalClass.choose_spec.1 a

/-- Naturality of the universal fundamental class under pullback: for any based map
$f : (X, x_0) \to (K, k_0)$, pairing $f^*(\iota_{m+2})$ with $h_{m+2}(a)$ equals $\rho(f_*(a))$. -/
theorem IsEilenbergMacLaneGraded.kronecker_pullback_fundamentalClass_hurewicz
    {X : Type} [TopologicalSpace X] {x₀ : X}
    (h : IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup K k₀) ι ρ)
    (f : C(X, K)) (hf : f x₀ = k₀) (a : HomotopyGroup (Fin (m + 2)) X x₀) :
    (singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) (m + 2)
      (singularCohomologyPullback (m + 2) f h.fundamentalClass)).hom
        (HomotopyGroup.hurewiczIntHom X x₀ (m + 1) (Additive.ofMul a)) =
      ρ (Additive.ofMul (HomotopyGroup.map f hf a)) := by
  change (singularCohomologyKroneckerMod (k := ℤ) (M := ModuleCat.of ℤ G) (m + 2)
    (singularCohomologyPullbackMod (k := ℤ) (M := ModuleCat.of ℤ G) (m + 2) f
      h.fundamentalClass)).hom (HomotopyGroup.hurewiczIntHom X x₀ (m + 1) (Additive.ofMul a)) = _
  rw [singularCohomologyKroneckerMod_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← HomotopyGroup.hurewiczIntHom_map f hf a]
  exact h.kronecker_fundamentalClass_hurewicz (Additive.ofMul (HomotopyGroup.map f hf a))
end HigherFundamentalClass

end CohomologyRepresentability

section ShortExactAddHom

variable {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]

/-- A pair of composable additive homomorphisms $f : A \to B$ and $g : B \to C$ forms a short
exact sequence if $f$ is injective, $g$ is surjective, and $(f, g)$ is exact at $B$ in the sense of
`Function.Exact`. -/
@[expose]
def IsShortExactAddHom (f : A →+ B) (g : B →+ C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

/-- Definitional characterization of `IsShortExactAddHom`. -/
@[grind =]
lemma isShortExactAddHom_iff (f : A →+ B) (g : B →+ C) :
    IsShortExactAddHom f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g :=
  Iff.rfl

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the left map $f$ is injective. -/
lemma IsShortExactAddHom.injective {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Injective f :=
  h.1

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the right map $g$ is surjective. -/
lemma IsShortExactAddHom.surjective {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Surjective g :=
  h.2.1

/-- In a short exact sequence `IsShortExactAddHom` for $(f, g)$, the pair $(f, g)$ is exact at the
middle term. -/
lemma IsShortExactAddHom.exact {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Function.Exact f g :=
  h.2.2

/-- Pointwise vanishing $g(f(a)) = 0$ in a short exact sequence `IsShortExactAddHom` for
$(f, g)$. -/
@[grind =]
lemma IsShortExactAddHom.apply_apply_eq_zero {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) (a : A) : g (f a) = 0 :=
  h.exact.apply_apply_eq_zero a

/-- In a short exact sequence of additive homomorphisms $(f, g)$ satisfying `IsShortExactAddHom`,
the composite $g \circ f$ (`AddMonoidHom.comp`) is the zero homomorphism. -/
theorem IsShortExactAddHom.comp_eq_zero {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : g.comp f = 0 :=
  AddMonoidHom.ext h.apply_apply_eq_zero

/-- In a short exact sequence of additive homomorphisms $(f, g)$ satisfying `IsShortExactAddHom`,
the set-theoretic range (`Set.range`) of $f$ equals $\{b \in B \mid g(b) = 0\}$. -/
theorem IsShortExactAddHom.set_range_eq {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : Set.range f = {b : B | g b = 0} :=
  Set.ext fun b ↦ (h.exact b).symm

end ShortExactAddHom

section ShortExactAddGroup

variable {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]

/-- For additive group homomorphisms $f : A \to B$ and $g : B \to C$ satisfying
`IsShortExactAddHom` for $(f, g)$, the additive range subgroup `AddMonoidHom.range` of $f$ equals
the kernel subgroup `AddMonoidHom.ker` of $g$. -/
theorem IsShortExactAddHom.range_eq_ker {f : A →+ B} {g : B →+ C}
    (h : IsShortExactAddHom f g) : f.range = g.ker :=
  h.exact.addMonoidHom_ker_eq.symm

/-- Over additive groups, `IsShortExactAddHom` holds for $f$ and $g$ if and only if $f$ is
injective, $g$ is surjective, and the `AddMonoidHom.range` of $f$ equals the `AddMonoidHom.ker` of
$g$ as additive subgroups of $B$. -/
theorem isShortExactAddHom_iff_range_eq_ker (f : A →+ B) (g : B →+ C) :
    IsShortExactAddHom f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker := by
  rw [isShortExactAddHom_iff, AddMonoidHom.exact_iff, eq_comm]

end ShortExactAddGroup

end PaperLib.AlgebraicTopology
