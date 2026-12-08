module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Interactive, One-Way, and Streaming Communication Protocols and Combinatorial Rectangles

Foundational structural and lower-bound theory of two-player deterministic communication complexity
across interactive blackboard protocols, one-way protocols, and two-stage and token streaming
algorithms: combinatorial rectangles and cross-closure, fooling sets, Kushilevitz--Nisan transcript
rectangle partitions, fooling-set and Mehlhorn--Schmidt matrix rank bounds, canonical one-way and
streaming reductions, equality/index/parity benchmarks, and `[Nontrivial]` witnesses.

## Main declarations

- `IsCombRectangle`, `IsCrossClosed`, `isCombRectangle_iff_isCrossClosed`, `IsMonochromatic`,
  `IsFoolingSetForVal`, `IsFoolingSet`, `subsingleton_inter_of_isCombRectangle_of_isFoolingSet`.
- `InteractiveProtocol`, `prefixTranscript`, `InteractiveProtocol.transcriptFiber`,
  `InteractiveProtocol.isCombRectangle_transcriptFiber`,
  `InteractiveProtocol.iUnion_transcriptFiber`,
  `InteractiveProtocol.pairwise_disjoint_transcriptFiber`,
  `InteractiveProtocol.run_eq_out_of_mem_transcriptFiber`,
  `InteractiveProtocol.isMonochromatic_transcriptFiber`,
  `InteractiveProtocol.card_foolingSet_le_two_pow`, `InteractiveProtocol.rank_run_le_two_pow`,
  `InteractiveProtocol.rank_le_two_pow_of_computes`.
- `OneWayProtocol`, `StreamingAlgorithm`, `TokenStreamingAlgorithm`,
  `StreamingAlgorithm.toOneWayProtocol`, `TokenStreamingAlgorithm.toStreamingAlgorithm`,
  `OneWayProtocol.card_foolingSet_le_card`, `StreamingAlgorithm.card_foolingSet_le_card`,
  `TokenStreamingAlgorithm.card_foolingSet_le_card`.
- `eqFun`, `eqBitString`, `diagFinset`, `InteractiveProtocol.le_of_computes_eqBitString`,
  `indexFunGen`, `indexFun`, `OneWayProtocol.injective_enc_of_computes_indexFunGen`,
  `OneWayProtocol.card_le_of_computes_indexFunGen`, `OneWayProtocol.card_le_of_computes_indexFun`,
  `streamParity`, `parityTokenStreamingAlgorithm`.
-/

@[expose] public section

namespace CommunicationComplexity

/-! ### Combinatorial Rectangles, Cross-Closure, Monochromaticity, and Fooling Sets -/

section CombinatorialRectangles

variable {X Y Z : Type*}

/-- A subset $R \subseteq X \times Y$ is a combinatorial rectangle if $R = A \times B$ for some
$A \subseteq X$ and $B \subseteq Y$. -/
def IsCombRectangle (R : Set (X × Y)) : Prop := ∃ (A : Set X) (B : Set Y), R = A ×ˢ B

/-- Definitional equality unfolding `IsCombRectangle`. -/
lemma isCombRectangle_def (R : Set (X × Y)) :
    IsCombRectangle R = ∃ (A : Set X) (B : Set Y), R = A ×ˢ B := rfl

/-- Characterization of `IsCombRectangle` as existence of factor sets $A \subseteq X$ and
$B \subseteq Y$ with $R = A \times B$. -/
@[simp, grind =] lemma isCombRectangle_iff {R : Set (X × Y)} :
    IsCombRectangle R ↔ ∃ (A : Set X) (B : Set Y), R = A ×ˢ B := Iff.rfl

/-- Every Cartesian product $A \times B \subseteq X \times Y$ is a combinatorial rectangle. -/
lemma isCombRectangle_prod (A : Set X) (B : Set Y) : IsCombRectangle (A ×ˢ B) := ⟨A, B, rfl⟩

/-- The empty subset $\emptyset \subseteq X \times Y$ is a combinatorial rectangle. -/
lemma isCombRectangle_empty : IsCombRectangle (∅ : Set (X × Y)) := ⟨∅, ∅, by simp⟩

/-- The full product space $X \times Y$ is a combinatorial rectangle. -/
lemma isCombRectangle_univ : IsCombRectangle (Set.univ : Set (X × Y)) :=
  ⟨Set.univ, Set.univ, by simp⟩

/-- Combinatorial rectangles in $X \times Y$ are closed under binary intersection. -/
lemma IsCombRectangle.inter {R₁ R₂ : Set (X × Y)}
    (h₁ : IsCombRectangle R₁) (h₂ : IsCombRectangle R₂) : IsCombRectangle (R₁ ∩ R₂) := by
  rcases h₁ with ⟨A₁, B₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, rfl⟩
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, Set.prod_inter_prod⟩

/-- A subset $R \subseteq X \times Y$ is cross-closed if $(x_1, y_1) \in R$ and $(x_2, y_2) \in R$
always imply $(x_1, y_2) \in R$. -/
def IsCrossClosed (R : Set (X × Y)) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄ ⦃y₁ y₂ : Y⦄, (x₁, y₁) ∈ R → (x₂, y₂) ∈ R → (x₁, y₂) ∈ R

/-- Definitional equality unfolding `IsCrossClosed`. -/
lemma isCrossClosed_def (R : Set (X × Y)) :
    IsCrossClosed R = ∀ ⦃x₁ x₂ : X⦄ ⦃y₁ y₂ : Y⦄, (x₁, y₁) ∈ R → (x₂, y₂) ∈ R → (x₁, y₂) ∈ R :=
  rfl

/-- Characterization of `IsCrossClosed` by the cross-closure implication on pairs. -/
@[simp, grind =] lemma isCrossClosed_iff {R : Set (X × Y)} :
    IsCrossClosed R ↔
      ∀ ⦃x₁ x₂ : X⦄ ⦃y₁ y₂ : Y⦄, (x₁, y₁) ∈ R → (x₂, y₂) ∈ R → (x₁, y₂) ∈ R := Iff.rfl

/-- Every cross-closed subset $R \subseteq X \times Y$ equals the product of its first and second
coordinate projections $(\pi_1(R)) \times (\pi_2(R))$. -/
lemma IsCrossClosed.eq_prod_image {R : Set (X × Y)} (hR : IsCrossClosed R) :
    R = (Prod.fst '' R) ×ˢ (Prod.snd '' R) := by
  ext ⟨x, y⟩
  refine ⟨fun hxy ↦ ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩, ?_⟩
  rintro ⟨⟨⟨_, _⟩, h₁, rfl⟩, ⟨⟨_, _⟩, h₂, rfl⟩⟩
  exact hR h₁ h₂

/-- A subset $R \subseteq X \times Y$ is a combinatorial rectangle iff it is cross-closed. -/
theorem isCombRectangle_iff_isCrossClosed {R : Set (X × Y)} :
    IsCombRectangle R ↔ IsCrossClosed R :=
  ⟨by rintro ⟨A, B, rfl⟩ _ _ _ _ h₁ h₂; exact ⟨h₁.1, h₂.2⟩,
    fun hR ↦ ⟨Prod.fst '' R, Prod.snd '' R, hR.eq_prod_image⟩⟩

/-- A subset $R \subseteq X \times Y$ is $f$-monochromatic if $f(p_1) = f(p_2)$ for all
$p_1, p_2 \in R$. -/
def IsMonochromatic (f : X × Y → Z) (R : Set (X × Y)) : Prop :=
  ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ R → p₂ ∈ R → f p₁ = f p₂

/-- Definitional equality unfolding `IsMonochromatic`. -/
lemma isMonochromatic_def (f : X × Y → Z) (R : Set (X × Y)) :
    IsMonochromatic f R = ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ R → p₂ ∈ R → f p₁ = f p₂ := rfl

/-- Characterization of `IsMonochromatic` by constancy of $f$ on pairs in $R$. -/
@[simp, grind =] lemma isMonochromatic_iff {f : X × Y → Z} {R : Set (X × Y)} :
    IsMonochromatic f R ↔ ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ R → p₂ ∈ R → f p₁ = f p₂ := Iff.rfl

/-- Monochromaticity is downward-closed under subset inclusion. -/
lemma IsMonochromatic.mono {f : X × Y → Z} {R₁ R₂ : Set (X × Y)}
    (h : IsMonochromatic f R₂) (hsub : R₁ ⊆ R₂) : IsMonochromatic f R₁ :=
  fun _ _ hp₁ hp₂ ↦ h (hsub hp₁) (hsub hp₂)

/-- A subset $F \subseteq X \times Y$ is a fooling set for $f : X \times Y \to Z$ with witness
value $z_0 \in Z$ if $f(p) = z_0$ for all $p \in F$ and every distinct pair $p_1 \ne p_2$ in $F$
satisfies $f(p_{1,1}, p_{2,2}) \ne z_0$ or $f(p_{2,1}, p_{1,2}) \ne z_0$. -/
def IsFoolingSetForVal (f : X × Y → Z) (z₀ : Z) (F : Set (X × Y)) : Prop := (∀ p ∈ F, f p = z₀) ∧
    ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → f (p₁.1, p₂.2) ≠ z₀ ∨ f (p₂.1, p₁.2) ≠ z₀

/-- Definitional equality unfolding `IsFoolingSetForVal`. -/
lemma isFoolingSetForVal_def (f : X × Y → Z) (z₀ : Z) (F : Set (X × Y)) :
    IsFoolingSetForVal f z₀ F =
      ((∀ p ∈ F, f p = z₀) ∧
        ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → f (p₁.1, p₂.2) ≠ z₀ ∨ f (p₂.1, p₁.2) ≠ z₀) := rfl

/-- Characterization of `IsFoolingSetForVal` by constant evaluation at $z_0$ and cross-pair
separation. -/
@[simp, grind =] lemma isFoolingSetForVal_iff {f : X × Y → Z} {z₀ : Z} {F : Set (X × Y)} :
    IsFoolingSetForVal f z₀ F ↔
      (∀ p ∈ F, f p = z₀) ∧
        ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → f (p₁.1, p₂.2) ≠ z₀ ∨ f (p₂.1, p₁.2) ≠ z₀ := Iff.rfl

/-- Subsets of a fooling set with witness value $z_0$ remain fooling sets at $z_0$. -/
lemma IsFoolingSetForVal.mono {f : X × Y → Z} {z₀ : Z} {F₁ F₂ : Set (X × Y)}
    (hF : IsFoolingSetForVal f z₀ F₂) (hsub : F₁ ⊆ F₂) : IsFoolingSetForVal f z₀ F₁ :=
  ⟨fun p hp ↦ hF.1 p (hsub hp), fun p₁ hp₁ p₂ hp₂ hne ↦ hF.2 p₁ (hsub hp₁) p₂ (hsub hp₂) hne⟩

/-- A subset $F \subseteq X \times Y$ is a fooling set for $f : X \times Y \to Z$ if there exists a
witness value $z_0 \in Z$ for which $F$ is a fooling set with witness value $z_0$. -/
def IsFoolingSet (f : X × Y → Z) (F : Set (X × Y)) : Prop := ∃ z₀ : Z, IsFoolingSetForVal f z₀ F

/-- Definitional equality unfolding `IsFoolingSet`. -/
lemma isFoolingSet_def (f : X × Y → Z) (F : Set (X × Y)) :
    IsFoolingSet f F = ∃ z₀ : Z, IsFoolingSetForVal f z₀ F := rfl

/-- Characterization of `IsFoolingSet` as existence of a witness value $z_0 \in Z$ satisfying
`IsFoolingSetForVal`. -/
@[simp, grind =] lemma isFoolingSet_iff {f : X × Y → Z} {F : Set (X × Y)} :
    IsFoolingSet f F ↔ ∃ z₀ : Z, IsFoolingSetForVal f z₀ F := Iff.rfl

/-- Any fooling set for $f$ with witness value $z_0 \in Z$ is a fooling set for $f$. -/
lemma IsFoolingSetForVal.isFoolingSet {f : X × Y → Z} {z₀ : Z} {F : Set (X × Y)}
    (hF : IsFoolingSetForVal f z₀ F) : IsFoolingSet f F := ⟨z₀, hF⟩

/-- Any subset of a fooling set for $f$ is again a fooling set for $f$. -/
lemma IsFoolingSet.mono {f : X × Y → Z} {F₁ F₂ : Set (X × Y)}
    (hF : IsFoolingSet f F₂) (hsub : F₁ ⊆ F₂) : IsFoolingSet f F₁ :=
  let ⟨z₀, hz₀⟩ := hF; ⟨z₀, hz₀.mono hsub⟩

/-- Every $f$-monochromatic combinatorial rectangle $R \subseteq X \times Y$ intersects any fooling
set $F \subseteq X \times Y$ for $f$ in at most one point. -/
theorem subsingleton_inter_of_isCombRectangle_of_isFoolingSet {f : X × Y → Z}
    {R F : Set (X × Y)} (hR : IsCombRectangle R) (hmono : IsMonochromatic f R)
    (hF : IsFoolingSet f F) : (R ∩ F).Subsingleton := by
  have hcc : IsCrossClosed R := isCombRectangle_iff_isCrossClosed.mp hR
  rcases hF with ⟨z₀, hval, hsep⟩
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  have hf₁ : f (p₁.1, p₂.2) = z₀ := (hmono (hcc hp₁.1 hp₂.1) hp₁.1).trans (hval p₁ hp₁.2)
  have hf₂ : f (p₂.1, p₁.2) = z₀ := (hmono (hcc hp₂.1 hp₁.1) hp₁.1).trans (hval p₁ hp₁.2)
  exact (hsep p₁ hp₁.2 p₂ hp₂.2 hne).elim (· hf₁) (· hf₂)

/-- Non-vacuity witness: every product type $X \times Y$ admits a combinatorial rectangle. -/
lemma exists_isCombRectangle : ∃ R : Set (X × Y), IsCombRectangle R :=
  ⟨Set.univ, isCombRectangle_univ⟩

/-- Non-vacuity witness: on any nontrivial type $\alpha$, there exists a nonempty proper
combinatorial rectangle $\{u\} \times \{u\} \subsetneq \alpha \times \alpha$. -/
lemma exists_proper_isCombRectangle {α : Type*} [Nontrivial α] :
    ∃ R : Set (α × α), R.Nonempty ∧ R ≠ Set.univ ∧ IsCombRectangle R := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨({u} : Set α) ×ˢ ({u} : Set α), ⟨(u, u), rfl, rfl⟩, fun hU ↦ ?_,
    isCombRectangle_prod {u} {u}⟩
  have hvu : (v, u) ∈ ({u} : Set α) ×ˢ ({u} : Set α) := hU ▸ Set.mem_univ _
  exact hne.symm hvu.1

/-- Non-tautology witness: on any nontrivial type $\alpha$, the diagonal $\Delta_\alpha$ is not
cross-closed. -/
lemma exists_not_isCrossClosed {α : Type*} [Nontrivial α] :
    ∃ R : Set (α × α), ¬ IsCrossClosed R := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  exact ⟨Set.diagonal α, fun h ↦ hne (h (rfl : u = u) (rfl : v = v))⟩

/-- Non-vacuity witness: on any nontrivial type $\alpha$, there exists a nonempty proper
cross-closed subset of $\alpha \times \alpha$. -/
lemma exists_proper_isCrossClosed {α : Type*} [Nontrivial α] :
    ∃ R : Set (α × α), R.Nonempty ∧ R ≠ Set.univ ∧ IsCrossClosed R := by
  obtain ⟨R, hne, hneU, hR⟩ := exists_proper_isCombRectangle (α := α)
  exact ⟨R, hne, hneU, isCombRectangle_iff_isCrossClosed.mp hR⟩

/-- Non-tautology witness: on any nontrivial type $\alpha$, the diagonal $\Delta_\alpha$ is not a
combinatorial rectangle. -/
lemma exists_not_isCombRectangle_nontrivial {α : Type*} [Nontrivial α] :
    ∃ R : Set (α × α), ¬ IsCombRectangle R := by
  obtain ⟨R, hR⟩ := exists_not_isCrossClosed (α := α)
  exact ⟨R, fun h ↦ hR (isCombRectangle_iff_isCrossClosed.mp h)⟩

/-- Non-tautology witness: $\mathrm{Bool} \times \mathrm{Bool}$ has a non-rectangle subset. -/
lemma exists_not_isCombRectangle : ∃ R : Set (Bool × Bool), ¬ IsCombRectangle R :=
  exists_not_isCombRectangle_nontrivial

/-- Non-tautology witness: on any nontrivial type $\alpha$, $\alpha \times \alpha$ is not
monochromatic for `Prod.fst`. -/
lemma exists_not_isMonochromatic_nontrivial {α : Type*} [Nontrivial α] :
    ∃ R : Set (α × α), ¬ IsMonochromatic Prod.fst R := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  exact ⟨Set.univ, fun h ↦ hne (h (Set.mem_univ (u, u)) (Set.mem_univ (v, u)))⟩

/-- Non-tautology witness: $\mathrm{Bool} \times \mathrm{Bool}$ is not `Prod.fst`-monochromatic. -/
lemma exists_not_isMonochromatic : ∃ R : Set (Bool × Bool), ¬ IsMonochromatic Prod.fst R :=
  exists_not_isMonochromatic_nontrivial

/-- Non-tautology witness: on any nontrivial type $\alpha$, $\alpha \times \alpha$ is not a fooling
set for a constant function. -/
lemma exists_not_isFoolingSet_nontrivial {α : Type*} [Nontrivial α] :
    ∃ F : Set (α × α), ¬ IsFoolingSet (fun _ : α × α ↦ true) F := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨Set.univ, fun ⟨z₀, hval, hsep⟩ ↦ ?_⟩
  have hz₀ : true = z₀ := hval (u, u) trivial
  have hne_pair : ((u, u) : α × α) ≠ (v, u) := fun h ↦ hne (Prod.mk.inj h).1
  exact (hsep (u, u) trivial (v, u) trivial hne_pair).elim (· hz₀) (· hz₀)

/-- Non-tautology witness: $\mathrm{Bool}^2$ is not a fooling set for a constant function. -/
lemma exists_not_isFoolingSet :
    ∃ F : Set (Bool × Bool), ¬ IsFoolingSet (fun _ : Bool × Bool ↦ true) F :=
  exists_not_isFoolingSet_nontrivial

end CombinatorialRectangles

/-! ### Interactive Protocols, Transcript Rectangle Partition, Fooling-Set, and Rank Bounds -/

section InteractiveProtocols

/-- A $c$-bit two-player deterministic interactive blackboard protocol on input domains $X, Y$ and
output codomain $Z$, with adaptive speaker selection depending on the prior transcript. -/
@[ext] structure InteractiveProtocol (X Y Z : Type*) (c : ℕ) where
  /-- Adaptive speaker indicator at round $t$: `Bool.true` if Alice speaks, `Bool.false` if Bob
  speaks, given the prior $t$-bit transcript. -/
  aliceSpeaks : ∀ t : Fin c, (Fin t.1 → Bool) → Bool
  /-- Alice's next-bit function at round $t$ given her input in $X$ and prior transcript. -/
  aliceBit : ∀ t : Fin c, X → (Fin t.1 → Bool) → Bool
  /-- Bob's next-bit function at round $t$ given his input in $Y$ and prior transcript. -/
  bobBit : ∀ t : Fin c, Y → (Fin t.1 → Bool) → Bool
  /-- Output decoding function from the complete $c$-bit transcript to $Z$. -/
  out : (Fin c → Bool) → Z

variable {X Y Z : Type*} {c : ℕ}

/-- Prefix projection $\tau_{< r} : \mathrm{Fin}\,r \to \mathrm{Bool}$ of length $r \le m$ of a
transcript $\tau : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def prefixTranscript {m r : ℕ} (hr : r ≤ m) (τ : Fin m → Bool) : Fin r → Bool :=
  fun i ↦ τ (Fin.castLE hr i)

/-- Definitional equality unfolding `prefixTranscript`. -/
lemma prefixTranscript_def {m r : ℕ} (hr : r ≤ m) (τ : Fin m → Bool) :
    prefixTranscript hr τ = fun i ↦ τ (Fin.castLE hr i) := rfl

/-- Coordinatewise evaluation of `prefixTranscript` at index $i : \mathrm{Fin}\,r$. -/
@[simp, grind =] lemma prefixTranscript_apply {m r : ℕ} (hr : r ≤ m) (τ : Fin m → Bool)
    (i : Fin r) : prefixTranscript hr τ i = τ ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := rfl

/-- Function-composition form of `prefixTranscript` via `Fin.castLE`. -/
lemma prefixTranscript_eq_comp_castLE {m r : ℕ} (hr : r ≤ m) (τ : Fin m → Bool) :
    prefixTranscript hr τ = τ ∘ Fin.castLE hr := rfl

/-- Evaluation of `prefixTranscript` at $i : \mathrm{Fin}\,r$ written using `Fin.castLE`. -/
lemma prefixTranscript_apply_castLE {m r : ℕ} (hr : r ≤ m) (τ : Fin m → Bool) (i : Fin r) :
    prefixTranscript hr τ i = τ (Fin.castLE hr i) := rfl

/-- Single-round bit generation of an interactive protocol $P$ at round $t < c$ given inputs
$(x, y)$ and prior transcript `hist`. -/
def InteractiveProtocol.stepBit (P : InteractiveProtocol X Y Z c) (x : X) (y : Y)
    (t : Fin c) (hist : Fin t.1 → Bool) : Bool :=
  if P.aliceSpeaks t hist then P.aliceBit t x hist else P.bobBit t y hist

/-- Unfolding formula for `InteractiveProtocol.stepBit` selecting Alice's or Bob's next bit. -/
@[simp, grind =] lemma InteractiveProtocol.stepBit_eq (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) (t : Fin c) (hist : Fin t.1 → Bool) :
    P.stepBit x y t hist =
      if P.aliceSpeaks t hist then P.aliceBit t x hist else P.bobBit t y hist := rfl

/-- Partial transcript of length $m \le c$ produced recursively by $P$ on inputs
$(x, y) \in X \times Y$. -/
def InteractiveProtocol.partialTranscript (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    ∀ (m : ℕ), m ≤ c → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := P.partialTranscript x y m (Nat.le_of_succ_le hm)
    let nextBit := P.stepBit x y ⟨m, hm⟩ prev
    fun i ↦ if hi : i.1 < m then prev ⟨i.1, hi⟩ else nextBit

/-- The length-$0$ partial transcript is the unique empty tuple `Fin.elim0`. -/
@[simp] lemma InteractiveProtocol.partialTranscript_zero (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) (h0 : 0 ≤ c) : P.partialTranscript x y 0 h0 = Fin.elim0 := rfl

/-- Recursive step equation for `InteractiveProtocol.partialTranscript` at length $m + 1 \le c$. -/
lemma InteractiveProtocol.partialTranscript_succ (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c) (i : Fin (m + 1)) :
    P.partialTranscript x y (m + 1) hm i =
      if hi : i.1 < m then P.partialTranscript x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
      else P.stepBit x y ⟨m, hm⟩ (P.partialTranscript x y m (Nat.le_of_succ_le hm)) := rfl

/-- Entries at indices $i < m$ of the length-$(m + 1)$ partial transcript agree with the length-$m$
partial transcript. -/
@[simp] lemma InteractiveProtocol.partialTranscript_succ_lt (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c) {i : Fin (m + 1)} (hi : i.1 < m) :
    P.partialTranscript x y (m + 1) hm i =
      P.partialTranscript x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩ := by
  simp [InteractiveProtocol.partialTranscript_succ, hi]

/-- The last bit (at index $m$) of the length-$(m + 1)$ partial transcript is the round-$m$ step
bit applied to the length-$m$ partial transcript. -/
@[simp] lemma InteractiveProtocol.partialTranscript_succ_self (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) (m : ℕ) (hm : m + 1 ≤ c) :
    P.partialTranscript x y (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      P.stepBit x y ⟨m, hm⟩ (P.partialTranscript x y m (Nat.le_of_succ_le hm)) := by
  simp [InteractiveProtocol.partialTranscript_succ]

/-- Complete $c$-bit transcript $\tau_P(x, y) : \mathrm{Fin}\,c \to \mathrm{Bool}$ generated by an
interactive protocol $P$ on inputs $(x, y)$. -/
def InteractiveProtocol.transcript (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    Fin c → Bool :=
  P.partialTranscript x y c le_rfl

/-- Definitional equality relating `InteractiveProtocol.transcript` to `partialTranscript` at
length $c$. -/
lemma InteractiveProtocol.transcript_eq (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    P.transcript x y = P.partialTranscript x y c le_rfl := rfl

/-- Output value produced by an interactive protocol $P$ on inputs $(x, y) \in X \times Y$. -/
def InteractiveProtocol.run (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) : Z :=
  P.out (P.transcript x y)

/-- Evaluation formula for `InteractiveProtocol.run` via `P.out` and `P.transcript`. -/
@[simp, grind =] lemma InteractiveProtocol.run_eq (P : InteractiveProtocol X Y Z c) (x : X)
    (y : Y) : P.run x y = P.out (P.transcript x y) := rfl

/-- An interactive protocol $P$ computes $f : X \times Y \to Z$ if $P(x, y) = f(x, y)$ for all
$(x, y) \in X \times Y$. -/
def InteractiveProtocol.Computes (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) : Prop :=
  ∀ x y, P.run x y = f (x, y)

/-- Definitional equality unfolding `InteractiveProtocol.Computes`. -/
lemma InteractiveProtocol.computes_def (P : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    P.Computes f = ∀ x y, P.run x y = f (x, y) := rfl

/-- Pointwise characterization of `InteractiveProtocol.Computes`. -/
@[simp, grind =] lemma InteractiveProtocol.computes_iff {P : InteractiveProtocol X Y Z c}
    {f : X × Y → Z} : P.Computes f ↔ ∀ x y, P.run x y = f (x, y) := Iff.rfl

/-- The transcript fiber $R_\tau := \{(x, y) \in X \times Y \mid \tau_P(x, y) = \tau\}$ associated
to a $c$-bit transcript $\tau$. -/
def InteractiveProtocol.transcriptFiber (P : InteractiveProtocol X Y Z c)
    (τ : Fin c → Bool) : Set (X × Y) :=
  {p : X × Y | P.transcript p.1 p.2 = τ}

/-- Definitional equality unfolding `InteractiveProtocol.transcriptFiber`. -/
lemma InteractiveProtocol.transcriptFiber_def (P : InteractiveProtocol X Y Z c)
    (τ : Fin c → Bool) : P.transcriptFiber τ = {p : X × Y | P.transcript p.1 p.2 = τ} := rfl

/-- Membership characterization of `InteractiveProtocol.transcriptFiber`. -/
@[simp, grind =] lemma InteractiveProtocol.mem_transcriptFiber {P : InteractiveProtocol X Y Z c}
    {τ : Fin c → Bool} {p : X × Y} :
    p ∈ P.transcriptFiber τ ↔ P.transcript p.1 p.2 = τ := Iff.rfl

/-- **Kushilevitz--Nisan Partial Transcript Cross-Closure Lemma**: for every length $m \le c$ and
every partial transcript $\sigma : \mathrm{Fin}\,m \to \mathrm{Bool}$, the fiber of inputs
producing partial transcript $\sigma$ is cross-closed. -/
theorem InteractiveProtocol.isCrossClosed_partialTranscript_eq
    (P : InteractiveProtocol X Y Z c) (m : ℕ) (hm : m ≤ c) (σ : Fin m → Bool) :
    IsCrossClosed {p : X × Y | P.partialTranscript p.1 p.2 m hm = σ} := by
  induction m with
  | zero =>
    intro x₁ _ _ y₂ h₁ _
    change P.partialTranscript x₁ y₂ 0 hm = σ
    simpa using h₁
  | succ m ih =>
    intro x₁ x₂ y₁ y₂ h₁ h₂
    change P.partialTranscript x₁ y₁ (m + 1) hm = σ at h₁
    change P.partialTranscript x₂ y₂ (m + 1) hm = σ at h₂
    change P.partialTranscript x₁ y₂ (m + 1) hm = σ
    let hm' : m ≤ c := Nat.le_of_succ_le hm
    let σPrev : Fin m → Bool := fun j ↦ σ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    have h₁Prev : P.partialTranscript x₁ y₁ m hm' = σPrev := by
      ext j
      have hj := congr_fun h₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      rw [P.partialTranscript_succ_lt x₁ y₁ m hm (i := ⟨j.1, Nat.lt_succ_of_lt j.2⟩) j.2] at hj
      exact hj
    have h₂Prev : P.partialTranscript x₂ y₂ m hm' = σPrev := by
      ext j
      have hj := congr_fun h₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      rw [P.partialTranscript_succ_lt x₂ y₂ m hm (i := ⟨j.1, Nat.lt_succ_of_lt j.2⟩) j.2] at hj
      exact hj
    have h₁₂Prev : P.partialTranscript x₁ y₂ m hm' = σPrev := ih hm' σPrev h₁Prev h₂Prev
    ext i
    by_cases hi : i.1 < m
    · rw [P.partialTranscript_succ_lt x₁ y₂ m hm hi, h₁₂Prev]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [P.partialTranscript_succ_self x₁ y₂ m hm, h₁₂Prev]
      cases hspeak : P.aliceSpeaks ⟨m, hm⟩ σPrev
      · have hb := congr_fun h₂ ⟨m, Nat.lt_succ_self m⟩
        rw [P.partialTranscript_succ_self x₂ y₂ m hm, h₂Prev] at hb
        simpa [InteractiveProtocol.stepBit_eq, hspeak] using hb
      · have ha := congr_fun h₁ ⟨m, Nat.lt_succ_self m⟩
        rw [P.partialTranscript_succ_self x₁ y₁ m hm, h₁Prev] at ha
        simpa [InteractiveProtocol.stepBit_eq, hspeak] using ha

/-- Every complete transcript fiber of an interactive protocol is cross-closed. -/
theorem InteractiveProtocol.isCrossClosed_transcriptFiber
    (P : InteractiveProtocol X Y Z c) (τ : Fin c → Bool) :
    IsCrossClosed (P.transcriptFiber τ) :=
  P.isCrossClosed_partialTranscript_eq c le_rfl τ

/-- **Kushilevitz--Nisan Transcript Rectangle Theorem**: every transcript fiber of an interactive
protocol is a combinatorial rectangle in $X \times Y$. -/
theorem InteractiveProtocol.isCombRectangle_transcriptFiber
    (P : InteractiveProtocol X Y Z c) (τ : Fin c → Bool) :
    IsCombRectangle (P.transcriptFiber τ) :=
  isCombRectangle_iff_isCrossClosed.mpr (P.isCrossClosed_transcriptFiber τ)

/-- Transcript fibers of an interactive protocol $P$ cover the full input space $X \times Y$. -/
theorem InteractiveProtocol.iUnion_transcriptFiber (P : InteractiveProtocol X Y Z c) :
    (⋃ τ : Fin c → Bool, P.transcriptFiber τ) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ⟨P.transcript p.1 p.2, rfl⟩

/-- Distinct transcript fibers of an interactive protocol $P$ are pairwise disjoint. -/
theorem InteractiveProtocol.pairwise_disjoint_transcriptFiber (P : InteractiveProtocol X Y Z c) :
    Pairwise (Function.onFun Disjoint P.transcriptFiber) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- An interactive protocol $P$ evaluates constantly to `P.out τ` on `P.transcriptFiber τ`. -/
theorem InteractiveProtocol.run_eq_out_of_mem_transcriptFiber
    {P : InteractiveProtocol X Y Z c} {τ : Fin c → Bool} {p : X × Y}
    (hp : p ∈ P.transcriptFiber τ) : P.run p.1 p.2 = P.out τ := by
  rw [run_eq, mem_transcriptFiber.mp hp]

/-- Whenever an interactive protocol $P$ computes $f : X \times Y \to Z$, every transcript fiber of
$P$ is $f$-monochromatic. -/
theorem InteractiveProtocol.isMonochromatic_transcriptFiber
    {P : InteractiveProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f) (τ : Fin c → Bool) :
    IsMonochromatic f (P.transcriptFiber τ) :=
  fun p₁ p₂ hp₁ hp₂ ↦ (hP p₁.1 p₁.2).symm.trans <|
    (P.run_eq_out_of_mem_transcriptFiber hp₁).trans <|
      (P.run_eq_out_of_mem_transcriptFiber hp₂).symm.trans (hP p₂.1 p₂.2)

/-- **Fooling-Set Lower Bound for Interactive Protocols**: if a $c$-bit deterministic interactive
protocol $P$ computes $f : X \times Y \to Z$ and $F \subseteq X \times Y$ is a finite fooling set
for $f$, then $|F| \le 2^c$. -/
theorem InteractiveProtocol.card_foolingSet_le_two_pow
    {P : InteractiveProtocol X Y Z c} {f : X × Y → Z} (hP : P.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) : F.card ≤ 2 ^ c := by
  classical
  have hinj : Set.InjOn (fun p : X × Y ↦ P.transcript p.1 p.2) (F : Set (X × Y)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact subsingleton_inter_of_isCombRectangle_of_isFoolingSet
      (P.isCombRectangle_transcriptFiber (P.transcript p₁.1 p₁.2))
      (P.isMonochromatic_transcriptFiber hP (P.transcript p₁.1 p₁.2)) hF
      ⟨rfl, hp₁⟩ ⟨heq.symm, hp₂⟩
  calc
    F.card = (F.image (fun p : X × Y ↦ P.transcript p.1 p.2)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin c → Bool) := Finset.card_le_univ _
    _ = 2 ^ c := by simp

/-- **Mehlhorn--Schmidt Protocol Rank Bound**: for any $c$-bit deterministic interactive protocol
$P$ with values in a commutative semiring $R$ satisfying the strong rank condition over a finite
column domain $Y$, the communication matrix $(x, y) \mapsto P(x, y)$ has rank at most $2^c$. -/
theorem InteractiveProtocol.rank_run_le_two_pow
    {X Y R : Type*} [Fintype Y] [CommSemiring R] [StrongRankCondition R] {c : ℕ}
    (P : InteractiveProtocol X Y R c) :
    (Matrix.of (fun x y ↦ P.run x y)).rank ≤ 2 ^ c := by
  classical
  let A : (Fin c → Bool) → Set X := fun τ ↦ Prod.fst '' P.transcriptFiber τ
  let C : (Fin c → Bool) → Set Y := fun τ ↦ Prod.snd '' P.transcriptFiber τ
  let L : Matrix X (Fin c → Bool) R := Matrix.of fun x τ ↦ if x ∈ A τ then P.out τ else 0
  let B : Matrix (Fin c → Bool) Y R := Matrix.of fun τ y ↦ if y ∈ C τ then 1 else 0
  have hfac : Matrix.of (fun x y ↦ P.run x y) = L * B := by
    ext x y
    have hmem : ∀ τ : Fin c → Bool, (x ∈ A τ ∧ y ∈ C τ) ↔ P.transcript x y = τ := fun τ ↦ by
      change (x, y) ∈ A τ ×ˢ C τ ↔ (x, y) ∈ P.transcriptFiber τ
      rw [← (P.isCrossClosed_transcriptFiber τ).eq_prod_image]
    simp only [Matrix.of_apply, Matrix.mul_apply, L, B]
    have hterm : ∀ τ : Fin c → Bool,
        (if x ∈ A τ then P.out τ else 0) * (if y ∈ C τ then (1 : R) else 0) =
          if P.transcript x y = τ then P.out τ else 0 := fun τ ↦ by
      by_cases hx : x ∈ A τ <;> by_cases hy : y ∈ C τ
      · simp [hx, hy, (hmem τ).mp ⟨hx, hy⟩]
      · simp [hx, hy, show P.transcript x y ≠ τ from fun h ↦ hy ((hmem τ).mpr h).2]
      · simp [hx, hy, show P.transcript x y ≠ τ from fun h ↦ hx ((hmem τ).mpr h).1]
      · simp [hx, hy, show P.transcript x y ≠ τ from fun h ↦ hx ((hmem τ).mpr h).1]
    simp_rw [hterm]
    simp [InteractiveProtocol.run_eq]
  rw [hfac]
  exact (Matrix.rank_mul_le_left L B).trans ((Matrix.rank_le_card_width L).trans (by simp))

/-- **Mehlhorn--Schmidt Log-Rank Bound**: if a $c$-bit deterministic interactive protocol computes
$f : X \times Y \to R$ over a commutative semiring $R$ satisfying the strong rank condition and a
finite column domain $Y$, then the communication matrix of $f$ has rank at most $2^c$. -/
theorem InteractiveProtocol.rank_le_two_pow_of_computes
    {X Y R : Type*} [Fintype Y] [CommSemiring R] [StrongRankCondition R] {c : ℕ}
    {P : InteractiveProtocol X Y R c} {f : X × Y → R} (hP : P.Computes f) :
    (Matrix.of (Function.curry f)).rank ≤ 2 ^ c := by
  have heq : Matrix.of (Function.curry f) = Matrix.of (fun x y ↦ P.run x y) :=
    Matrix.ext fun x y ↦ (hP x y).symm
  rw [heq]
  exact P.rank_run_le_two_pow

end InteractiveProtocols

/-! ### One-Way, Two-Stage Streaming, and Token Streaming Protocols -/

section OneWayAndStreamingProtocols

/-- Two-player deterministic one-way communication protocol from $X$ to $Y$ with message space $M$
and output space $Z$. -/
@[ext] structure OneWayProtocol (X Y Z M : Type*) where
  /-- Alice's message encoding map $X \to M$. -/
  enc : X → M
  /-- Bob's output decoding map $M \times Y \to Z$. -/
  dec : M × Y → Z

/-- Two-stage streaming algorithm processing $x \in X$ followed by $y \in Y$ through memory state
space $S$ to produce an output in $Z$. -/
@[ext] structure StreamingAlgorithm (X Y Z S : Type*) where
  /-- Initial memory state in $S$. -/
  initState : S
  /-- State transition after reading the first stream stage $x \in X$. -/
  processFirst : S → X → S
  /-- State transition after reading the second stream stage $y \in Y$. -/
  processSecond : S → Y → S
  /-- Final output map from the terminal memory state in $S$ to $Z$. -/
  output : S → Z

/-- Single-pass token-by-token streaming algorithm over token alphabet `Token` with state space $S$
and output space $Z$. -/
@[ext] structure TokenStreamingAlgorithm (Token Z S : Type*) where
  /-- Initial memory state in $S$. -/
  initState : S
  /-- Single-token state transition function $S \to \mathrm{Token} \to S$. -/
  step : S → Token → S
  /-- Final output map from the terminal memory state in $S$ to $Z$. -/
  output : S → Z

variable {X Y Z M S : Type*}

/-- Output of a one-way protocol $P = (\mathrm{enc}, \mathrm{dec})$ on inputs $(x, y)$. -/
def OneWayProtocol.run (P : OneWayProtocol X Y Z M) (x : X) (y : Y) : Z := P.dec (P.enc x, y)

/-- Evaluation formula for `OneWayProtocol.run` via `P.enc` and `P.dec`. -/
@[simp, grind =] lemma OneWayProtocol.run_eq (P : OneWayProtocol X Y Z M) (x : X) (y : Y) :
    P.run x y = P.dec (P.enc x, y) := rfl

/-- A one-way protocol $P$ computes $f : X \times Y \to Z$ if $P(x, y) = f(x, y)$ for all
$(x, y) \in X \times Y$. -/
def OneWayProtocol.Computes (P : OneWayProtocol X Y Z M) (f : X × Y → Z) : Prop :=
  ∀ x y, P.run x y = f (x, y)

/-- Definitional equality unfolding `OneWayProtocol.Computes`. -/
lemma OneWayProtocol.computes_def (P : OneWayProtocol X Y Z M) (f : X × Y → Z) :
    P.Computes f = ∀ x y, P.run x y = f (x, y) := rfl

/-- Pointwise characterization of `OneWayProtocol.Computes`. -/
@[simp, grind =] lemma OneWayProtocol.computes_iff {P : OneWayProtocol X Y Z M} {f : X × Y → Z} :
    P.Computes f ↔ ∀ x y, P.run x y = f (x, y) := Iff.rfl

/-- **Fooling-Set Bound for One-Way Protocols**: if a deterministic one-way protocol $P$ with finite
message space $M$ computes $f : X \times Y \to Z$, then every finite fooling set $F$ for $f$ has
cardinality at most $|M|$. -/
theorem OneWayProtocol.card_foolingSet_le_card
    {P : OneWayProtocol X Y Z M} [Fintype M] {f : X × Y → Z} (hP : P.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) :
    F.card ≤ Fintype.card M := by
  classical
  rcases hF with ⟨z₀, hval, hsep⟩
  have hinj : Set.InjOn (fun p : X × Y ↦ P.enc p.1) (F : Set (X × Y)) := by
    intro p₁ hp₁ p₂ hp₂ henc
    dsimp at henc
    by_contra hne
    have hf₁ : f (p₁.1, p₂.2) = z₀ := by
      rw [← hP p₁.1 p₂.2, run_eq, henc, ← run_eq, hP p₂.1 p₂.2, hval p₂ hp₂]
    have hf₂ : f (p₂.1, p₁.2) = z₀ := by
      rw [← hP p₂.1 p₁.2, run_eq, ← henc, ← run_eq, hP p₁.1 p₁.2, hval p₁ hp₁]
    exact (hsep p₁ hp₁ p₂ hp₂ hne).elim (· hf₁) (· hf₂)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_univ _)

/-- Output of a two-stage streaming algorithm $A$ on inputs $(x, y) \in X \times Y$. -/
def StreamingAlgorithm.run (A : StreamingAlgorithm X Y Z S) (x : X) (y : Y) : Z :=
  A.output (A.processSecond (A.processFirst A.initState x) y)

/-- Evaluation formula for `StreamingAlgorithm.run` via `initState`, `processFirst`,
`processSecond`, and `output`. -/
@[simp, grind =] lemma StreamingAlgorithm.run_eq (A : StreamingAlgorithm X Y Z S) (x : X) (y : Y) :
    A.run x y = A.output (A.processSecond (A.processFirst A.initState x) y) := rfl

/-- A two-stage streaming algorithm $A$ computes $f : X \times Y \to Z$ if $A(x, y) = f(x, y)$ for
all $(x, y) \in X \times Y$. -/
def StreamingAlgorithm.Computes (A : StreamingAlgorithm X Y Z S) (f : X × Y → Z) : Prop :=
  ∀ x y, A.run x y = f (x, y)

/-- Definitional equality unfolding `StreamingAlgorithm.Computes`. -/
lemma StreamingAlgorithm.computes_def (A : StreamingAlgorithm X Y Z S) (f : X × Y → Z) :
    A.Computes f = ∀ x y, A.run x y = f (x, y) := rfl

/-- Pointwise characterization of `StreamingAlgorithm.Computes`. -/
@[simp, grind =] lemma StreamingAlgorithm.computes_iff {A : StreamingAlgorithm X Y Z S}
    {f : X × Y → Z} : A.Computes f ↔ ∀ x y, A.run x y = f (x, y) := Iff.rfl

/-- Canonical one-way communication protocol induced by a two-stage streaming algorithm $A$, in
which Alice transmits the intermediate memory state $s_1 = \varphi_1(s_0, x) \in S$ to Bob. -/
def StreamingAlgorithm.toOneWayProtocol (A : StreamingAlgorithm X Y Z S) :
    OneWayProtocol X Y Z S where
  enc x := A.processFirst A.initState x
  dec p := A.output (A.processSecond p.1 p.2)

/-- Definitional equality unfolding `StreamingAlgorithm.toOneWayProtocol`. -/
lemma StreamingAlgorithm.toOneWayProtocol_def (A : StreamingAlgorithm X Y Z S) :
    A.toOneWayProtocol =
      ⟨fun x ↦ A.processFirst A.initState x, fun p ↦ A.output (A.processSecond p.1 p.2)⟩ := rfl

/-- Encoding map of `StreamingAlgorithm.toOneWayProtocol`. -/
@[simp, grind =] lemma StreamingAlgorithm.toOneWayProtocol_enc (A : StreamingAlgorithm X Y Z S)
    (x : X) : A.toOneWayProtocol.enc x = A.processFirst A.initState x := rfl

/-- Decoding map of `StreamingAlgorithm.toOneWayProtocol`. -/
@[simp, grind =] lemma StreamingAlgorithm.toOneWayProtocol_dec (A : StreamingAlgorithm X Y Z S)
    (p : S × Y) : A.toOneWayProtocol.dec p = A.output (A.processSecond p.1 p.2) := rfl

/-- The canonical one-way reduction `StreamingAlgorithm.toOneWayProtocol` preserves outputs. -/
@[grind =] lemma StreamingAlgorithm.toOneWayProtocol_run (A : StreamingAlgorithm X Y Z S)
    (x : X) (y : Y) : A.toOneWayProtocol.run x y = A.run x y := rfl

/-- A two-stage streaming algorithm computes $f$ iff its canonical one-way reduction computes
$f$. -/
@[grind =] lemma StreamingAlgorithm.computes_toOneWayProtocol_iff
    {A : StreamingAlgorithm X Y Z S} {f : X × Y → Z} :
    A.toOneWayProtocol.Computes f ↔ A.Computes f := Iff.rfl

/-- **Fooling-Set State-Space Bound for Streaming Algorithms**: if a two-stage streaming algorithm
$A$ with finite state space $S$ computes $f : X \times Y \to Z$, then every finite fooling set $F$
for $f$ satisfies $|F| \le |S|$. -/
theorem StreamingAlgorithm.card_foolingSet_le_card
    {A : StreamingAlgorithm X Y Z S} [Fintype S] {f : X × Y → Z} (hA : A.Computes f)
    {F : Finset (X × Y)} (hF : IsFoolingSet f (F : Set (X × Y))) :
    F.card ≤ Fintype.card S :=
  A.toOneWayProtocol.card_foolingSet_le_card hA hF

/-- Output of a token streaming algorithm $A$ on $\sigma : \mathrm{List}\,\mathrm{Token}$. -/
def TokenStreamingAlgorithm.runStream {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (σ : List Token) : Z :=
  A.output (σ.foldl A.step A.initState)

/-- Evaluation formula for `TokenStreamingAlgorithm.runStream` via `List.foldl`. -/
lemma TokenStreamingAlgorithm.runStream_eq {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (σ : List Token) :
    A.runStream σ = A.output (σ.foldl A.step A.initState) := rfl

/-- Evaluating a token streaming algorithm on the empty stream returns `A.output A.initState`. -/
@[simp] lemma TokenStreamingAlgorithm.runStream_nil {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) : A.runStream [] = A.output A.initState := rfl

/-- Evaluating a token streaming algorithm on `a :: σ` advances the initial state by `A.step` on
`a` and runs on `σ`. -/
@[simp] lemma TokenStreamingAlgorithm.runStream_cons {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (a : Token) (σ : List Token) :
    A.runStream (a :: σ) =
      (TokenStreamingAlgorithm.mk (A.step A.initState a) A.step A.output).runStream σ := rfl

/-- Evaluating a token streaming algorithm on a concatenated stream `xs ++ ys` folds `xs` into the
state and continues on `ys`. -/
@[simp] lemma TokenStreamingAlgorithm.runStream_append {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (xs ys : List Token) :
    A.runStream (xs ++ ys) =
      (TokenStreamingAlgorithm.mk (xs.foldl A.step A.initState) A.step A.output).runStream ys := by
  simp [TokenStreamingAlgorithm.runStream_eq, List.foldl_append]

/-- A `CommunicationComplexity.TokenStreamingAlgorithm` computes a two-stream function
$f : \mathrm{List}\,\mathrm{Token} \times \mathrm{List}\,\mathrm{Token} \to Z$ if running $A$ on
every concatenated stream $xs \mathbin{++} ys$ outputs $f(xs, ys)$. -/
def TokenStreamingAlgorithm.Computes {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (f : List Token × List Token → Z) : Prop :=
  ∀ xs ys, A.runStream (xs ++ ys) = f (xs, ys)

/-- Definitional equality unfolding `TokenStreamingAlgorithm.Computes`. -/
lemma TokenStreamingAlgorithm.computes_def {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (f : List Token × List Token → Z) :
    A.Computes f = ∀ xs ys, A.runStream (xs ++ ys) = f (xs, ys) := rfl

/-- Pointwise characterization of `TokenStreamingAlgorithm.Computes`. -/
@[simp, grind =] lemma TokenStreamingAlgorithm.computes_iff {Token : Type*}
    {A : TokenStreamingAlgorithm Token Z S} {f : List Token × List Token → Z} :
    A.Computes f ↔ ∀ xs ys, A.runStream (xs ++ ys) = f (xs, ys) := Iff.rfl

/-- Canonical two-stage streaming algorithm induced by a single-pass token streaming algorithm $A$,
obtained by folding `A.step` across the first token list and then across the second token list. -/
def TokenStreamingAlgorithm.toStreamingAlgorithm {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) :
    StreamingAlgorithm (List Token) (List Token) Z S where
  initState := A.initState
  processFirst s xs := xs.foldl A.step s
  processSecond s ys := ys.foldl A.step s
  output := A.output

/-- Definitional equality unfolding `TokenStreamingAlgorithm.toStreamingAlgorithm`. -/
lemma TokenStreamingAlgorithm.toStreamingAlgorithm_def {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) :
    A.toStreamingAlgorithm =
      ⟨A.initState, fun s xs ↦ xs.foldl A.step s, fun s ys ↦ ys.foldl A.step s, A.output⟩ := rfl

/-- Initial state of `TokenStreamingAlgorithm.toStreamingAlgorithm`. -/
@[simp, grind =] lemma TokenStreamingAlgorithm.toStreamingAlgorithm_initState {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) : A.toStreamingAlgorithm.initState = A.initState := rfl

/-- First-stage transition of `TokenStreamingAlgorithm.toStreamingAlgorithm`. -/
@[simp, grind =] lemma TokenStreamingAlgorithm.toStreamingAlgorithm_processFirst {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (s : S) (xs : List Token) :
    A.toStreamingAlgorithm.processFirst s xs = xs.foldl A.step s := rfl

/-- Second-stage transition of `TokenStreamingAlgorithm.toStreamingAlgorithm`. -/
@[simp, grind =] lemma TokenStreamingAlgorithm.toStreamingAlgorithm_processSecond {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (s : S) (ys : List Token) :
    A.toStreamingAlgorithm.processSecond s ys = ys.foldl A.step s := rfl

/-- Output map of `TokenStreamingAlgorithm.toStreamingAlgorithm`. -/
@[simp, grind =] lemma TokenStreamingAlgorithm.toStreamingAlgorithm_output {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) : A.toStreamingAlgorithm.output = A.output := rfl

/-- The canonical two-stage reduction `TokenStreamingAlgorithm.toStreamingAlgorithm` evaluates
identically to `A.runStream (xs ++ ys)`. -/
@[grind =] lemma TokenStreamingAlgorithm.toStreamingAlgorithm_run {Token : Type*}
    (A : TokenStreamingAlgorithm Token Z S) (xs ys : List Token) :
    A.toStreamingAlgorithm.run xs ys = A.runStream (xs ++ ys) := by
  simp [StreamingAlgorithm.run_eq, TokenStreamingAlgorithm.runStream_eq, List.foldl_append]

/-- A token streaming algorithm computes $f$ iff its canonical two-stage reduction computes $f$. -/
@[grind =] lemma TokenStreamingAlgorithm.computes_toStreamingAlgorithm_iff {Token : Type*}
    {A : TokenStreamingAlgorithm Token Z S} {f : List Token × List Token → Z} :
    A.toStreamingAlgorithm.Computes f ↔ A.Computes f := by
  simp_rw [StreamingAlgorithm.computes_iff, TokenStreamingAlgorithm.computes_iff,
    TokenStreamingAlgorithm.toStreamingAlgorithm_run]

/-- **Fooling-Set State-Space Bound for Token Streaming Algorithms**: if a single-pass token
streaming algorithm $A$ with finite state space $S$ computes
$f : \mathrm{List}\,\mathrm{Token} \times \mathrm{List}\,\mathrm{Token} \to Z$, then every finite
fooling set $F$ for $f$ satisfies $|F| \le |S|$. -/
theorem TokenStreamingAlgorithm.card_foolingSet_le_card {Token : Type*}
    {A : TokenStreamingAlgorithm Token Z S} [Fintype S]
    {f : List Token × List Token → Z} (hA : A.Computes f)
    {F : Finset (List Token × List Token)}
    (hF : IsFoolingSet f (F : Set (List Token × List Token))) : F.card ≤ Fintype.card S :=
  A.toStreamingAlgorithm.card_foolingSet_le_card (A.computes_toStreamingAlgorithm_iff.mpr hA) hF

end OneWayAndStreamingProtocols

/-! ### Communication Benchmarks, Sharp Lower Bounds, and Protocol Witnesses -/

section BenchmarkFunctionsAndWitnesses

/-- The Boolean equality predicate $\mathsf{EQ}_\alpha : \alpha \times \alpha \to \mathrm{Bool}$. -/
def eqFun (α : Type*) [DecidableEq α] (p : α × α) : Bool := decide (p.1 = p.2)

/-- Definitional equality unfolding `eqFun`. -/
lemma eqFun_def (α : Type*) [DecidableEq α] (p : α × α) : eqFun α p = decide (p.1 = p.2) := rfl

/-- Evaluation of `eqFun` on a pair $(x, y) \in \alpha \times \alpha$. -/
@[simp, grind =] lemma eqFun_apply (α : Type*) [DecidableEq α] (x y : α) :
    eqFun α (x, y) = decide (x = y) := rfl

/-- The $n$-bit equality function
$\mathsf{EQ}_n : (\mathrm{Fin}\,n \to \mathrm{Bool}) \times (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathrm{Bool}$. -/
def eqBitString (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool := eqFun (Fin n → Bool)

/-- Definitional equality expressing `eqBitString` in terms of `eqFun`. -/
lemma eqBitString_def (n : ℕ) : eqBitString n = eqFun (Fin n → Bool) := rfl

/-- Evaluation of `eqBitString` on a pair of $n$-bit strings. -/
@[simp, grind =] lemma eqBitString_apply (n : ℕ) (x y : Fin n → Bool) :
    eqBitString n (x, y) = decide (x = y) := rfl

/-- For any type $\alpha$ with decidable equality, the diagonal $\Delta_\alpha$ is
$\mathsf{EQ}_\alpha$-monochromatic. -/
lemma isMonochromatic_diagSet (α : Type*) [DecidableEq α] :
    IsMonochromatic (eqFun α) (Set.diagonal α) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ (rfl : x₁ = y₁) (rfl : x₂ = y₂); simp

/-- The diagonal $\Delta_\alpha = \{(x, x) \mid x \in \alpha\}$ is a fooling set for
$\mathsf{EQ}_\alpha$ with witness value `Bool.true`. -/
theorem isFoolingSetForVal_diagSet (α : Type*) [DecidableEq α] :
    IsFoolingSetForVal (eqFun α) true (Set.diagonal α) := by
  refine ⟨by rintro ⟨x, y⟩ (rfl : x = y); simp, ?_⟩
  rintro ⟨x₁, y₁⟩ (rfl : x₁ = y₁) ⟨x₂, y₂⟩ (rfl : x₂ = y₂) hne
  exact Or.inl (by simpa [Prod.ext_iff] using hne)

/-- The diagonal $\Delta_\alpha = \{(x, x) \mid x \in \alpha\}$ is a fooling set for
$\mathsf{EQ}_\alpha$. -/
theorem isFoolingSet_diagSet (α : Type*) [DecidableEq α] :
    IsFoolingSet (eqFun α) (Set.diagonal α) :=
  (isFoolingSetForVal_diagSet α).isFoolingSet

/-- Non-tautology witness: on any nontrivial type $\alpha$ with decidable equality,
$\alpha \times \alpha$ is not a fooling set with witness value `Bool.true` for
$\mathsf{EQ}_\alpha$. -/
lemma exists_not_isFoolingSetForVal {α : Type*} [DecidableEq α] [Nontrivial α] :
    ∃ F : Set (α × α), ¬ IsFoolingSetForVal (eqFun α) true F := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨Set.univ, fun h ↦ ?_⟩
  have huv := h.1 (u, v) (Set.mem_univ _)
  simp [hne] at huv

/-- Finite diagonal $\Delta^{\mathrm{fin}}_\alpha = \{(x, x) \mid x \in \alpha\}$ of $\alpha$. -/
def diagFinset (α : Type*) [Fintype α] : Finset (α × α) := (Finset.univ : Finset α).diag

/-- Definitional equality unfolding `diagFinset`. -/
lemma diagFinset_def (α : Type*) [Fintype α] : diagFinset α = (Finset.univ : Finset α).diag := rfl

/-- Membership characterization of `diagFinset`: a pair lies in `diagFinset α` iff its coordinates
agree. -/
@[simp, grind =] lemma mem_diagFinset {α : Type*} [Fintype α] {p : α × α} :
    p ∈ diagFinset α ↔ p.1 = p.2 := by simp [diagFinset]

/-- Coercion of `diagFinset α` to `Set (α × α)` equals `Set.diagonal α`. -/
@[simp] lemma coe_diagFinset (α : Type*) [Fintype α] :
    (diagFinset α : Set (α × α)) = Set.diagonal α := by ext ⟨x, y⟩; simp

/-- Cardinality of `diagFinset α` equals `Fintype.card α`. -/
@[simp, grind =] lemma card_diagFinset (α : Type*) [Fintype α] :
    (diagFinset α).card = Fintype.card α := by simp [diagFinset]

/-- On $\mathrm{Fin}\,n \to \mathrm{Bool}$, `diagFinset` has cardinality $2^n$. -/
lemma card_diagFinset_fin_bool (n : ℕ) : (diagFinset (Fin n → Bool)).card = 2 ^ n := by simp

/-- **Deterministic Communication Lower Bound for $n$-Bit Equality**: any $c$-bit deterministic
interactive protocol computing $\mathsf{EQ}_n$ on $(\mathrm{Fin}\,n \to \mathrm{Bool})^2$ requires
at least $n$ bits ($n \le c$). -/
theorem InteractiveProtocol.le_of_computes_eqBitString {n c : ℕ}
    {P : InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool c}
    (hP : P.Computes (eqBitString n)) : n ≤ c := by
  have hF : IsFoolingSet (eqBitString n) (diagFinset (Fin n → Bool) : Set _) := by
    rw [coe_diagFinset, eqBitString_def]
    exact isFoolingSet_diagSet (Fin n → Bool)
  have hpow : 2 ^ n ≤ 2 ^ c := by
    simpa [card_diagFinset_fin_bool] using P.card_foolingSet_le_two_pow hP hF
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- The generalized index function $\mathsf{INDEX}_{I, \Sigma}(x, i) := x(i)$ over an arbitrary
index type $I$ and alphabet `Alph`. -/
def indexFunGen (I Alph : Type*) (p : (I → Alph) × I) : Alph := p.1 p.2

/-- Definitional equality unfolding `indexFunGen`. -/
lemma indexFunGen_def (I Alph : Type*) (p : (I → Alph) × I) : indexFunGen I Alph p = p.1 p.2 := rfl

/-- Evaluation of `indexFunGen` on a function-index pair $(x, i)$. -/
@[simp, grind =] lemma indexFunGen_apply (I Alph : Type*) (x : I → Alph) (i : I) :
    indexFunGen I Alph (x, i) = x i := rfl

/-- The $n$-coordinate index function $\mathsf{INDEX}_{n, \Sigma}(x, i) := x(i)$, specializing
`CommunicationComplexity.indexFunGen` to $I = \mathrm{Fin}\,n$. -/
def indexFun (n : ℕ) (Alph : Type*) (p : (Fin n → Alph) × Fin n) : Alph :=
  indexFunGen (Fin n) Alph p

/-- Pointwise definitional equality relating `indexFun` to `indexFunGen`. -/
lemma indexFun_def (n : ℕ) (Alph : Type*) (p : (Fin n → Alph) × Fin n) :
    indexFun n Alph p = indexFunGen (Fin n) Alph p := rfl

/-- Function-level equality identifying `indexFun n Alph` with `indexFunGen (Fin n) Alph`. -/
lemma indexFun_eq_indexFunGen (n : ℕ) (Alph : Type*) :
    indexFun n Alph = indexFunGen (Fin n) Alph := rfl

/-- Evaluation of `indexFun` on a vector-index pair $(x, i)$. -/
@[simp, grind =] lemma indexFun_apply (n : ℕ) (Alph : Type*) (x : Fin n → Alph) (i : Fin n) :
    indexFun n Alph (x, i) = x i := rfl

/-- Any deterministic one-way protocol computing the generalized index function
$\mathsf{INDEX}_{I, \Sigma}$ has an injective message encoding map $(I \to \mathrm{Alph}) \to M$. -/
theorem OneWayProtocol.injective_enc_of_computes_indexFunGen {I Alph M : Type*}
    {P : OneWayProtocol (I → Alph) I Alph M} (hP : P.Computes (indexFunGen I Alph)) :
    Function.Injective P.enc := by
  intro x₁ x₂ h
  ext i
  exact (hP x₁ i).symm.trans ((congr_arg (fun m ↦ P.dec (m, i)) h).trans (hP x₂ i))

/-- **Sharp One-Way Message Lower Bound for the Generalized Index Function**: if a deterministic
one-way protocol $P$ with finite message space $M$ computes $\mathsf{INDEX}_{I, \Sigma}$ over finite
types $I$ and `Alph`, then $|\mathrm{Alph}|^{|I|} \le |M|$. -/
theorem OneWayProtocol.card_le_of_computes_indexFunGen
    {I Alph M : Type*} [Fintype I] [Fintype Alph] [Fintype M]
    {P : OneWayProtocol (I → Alph) I Alph M} (hP : P.Computes (indexFunGen I Alph)) :
    Fintype.card Alph ^ Fintype.card I ≤ Fintype.card M := by
  classical
  exact Fintype.card_fun.symm.trans_le
    (Fintype.card_le_of_injective P.enc (P.injective_enc_of_computes_indexFunGen hP))

/-- **Sharp One-Way Message Lower Bound for the $n$-Coordinate Index Function**: if a deterministic
one-way protocol $P$ with finite message space $M$ computes $\mathsf{INDEX}_{n, \Sigma}$ over a
finite alphabet `Alph`, then $|\mathrm{Alph}|^n \le |M|$. -/
theorem OneWayProtocol.card_le_of_computes_indexFun {n : ℕ} {Alph M : Type*}
    [Fintype Alph] [Fintype M] {P : OneWayProtocol (Fin n → Alph) (Fin n) Alph M}
    (hP : P.Computes (indexFun n Alph)) : Fintype.card Alph ^ n ≤ Fintype.card M := by
  simpa using P.card_le_of_computes_indexFunGen (I := Fin n) hP

private lemma fin_two_bool_decide_eq (x y : Fin 2 → Bool) :
    (decide (x 0 = y 0) && decide (x 1 = y 1)) = decide (x = y) := by
  rw [← Bool.decide_and, decide_eq_decide]
  exact (funext_iff.trans Fin.forall_fin_two).symm

/-- Non-vacuity witness: a $4$-bit interactive protocol on $(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$
computing $2$-bit equality $\mathsf{EQ}_2$. -/
lemma exists_interactiveProtocol_computes :
    ∃ P : InteractiveProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool 4,
      P.Computes (eqBitString 2) :=
  ⟨⟨fun t _ ↦ decide (t.1 < 2), fun t x _ ↦ if t.1 = 0 then x 0 else x 1,
    fun t y _ ↦ if t.1 = 2 then y 0 else y 1,
    fun τ ↦ decide (τ 0 = τ 2 ∧ τ 1 = τ 3)⟩, fun x y ↦ by
    simp [InteractiveProtocol.transcript_eq, InteractiveProtocol.partialTranscript_succ,
      fin_two_bool_decide_eq]⟩

/-- Non-tautology witness: a $1$-bit interactive protocol on $(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$
that fails to compute $\mathsf{EQ}_2$. -/
lemma exists_not_interactiveProtocol_computes :
    ∃ P : InteractiveProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool 1,
      ¬ P.Computes (eqBitString 2) := by
  refine ⟨⟨fun _ _ ↦ true, fun _ x _ ↦ x 0, fun _ y _ ↦ y 0, fun _ ↦ false⟩, fun h ↦ ?_⟩
  have hf := h (fun _ ↦ false) (fun _ ↦ false)
  simp at hf

/-- Non-vacuity witness: a one-way protocol on $(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$ with
bitwise-complement encoding that computes $\mathsf{EQ}_2$. -/
lemma exists_oneWayProtocol_computes :
    ∃ P : OneWayProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool (Fin 2 → Bool),
      P.Computes (eqBitString 2) :=
  ⟨⟨fun x i ↦ !x i, fun p ↦ decide (p.1 0 = !p.2 0 ∧ p.1 1 = !p.2 1)⟩, fun x y ↦ by
    simp [fin_two_bool_decide_eq]⟩

/-- Non-tautology witness: a one-way protocol on $(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$ that fails
to compute $\mathsf{EQ}_2$. -/
lemma exists_not_oneWayProtocol_computes :
    ∃ P : OneWayProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool (Fin 2 → Bool),
      ¬ P.Computes (eqBitString 2) := by
  refine ⟨⟨fun x i ↦ !x i, fun _ ↦ false⟩, fun h ↦ ?_⟩
  have hf := h (fun _ ↦ false) (fun _ ↦ false)
  simp at hf

/-- Non-vacuity witness: a two-stage streaming algorithm on $(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$
with coordinatewise exclusive-or transitions that computes $\mathsf{EQ}_2$. -/
lemma exists_streamingAlgorithm_computes :
    ∃ A : StreamingAlgorithm (Fin 2 → Bool) (Fin 2 → Bool) Bool (Fin 2 → Bool),
      A.Computes (eqBitString 2) := by
  refine ⟨⟨fun _ ↦ true, fun s x i ↦ bne (s i) (x i), fun s y i ↦ bne (s i) (y i),
    fun s ↦ s 0 && s 1⟩, fun x y ↦ ?_⟩
  have hbool : ∀ a b : Bool, (!a != b) = decide (a = b) := by decide
  simp [hbool, fin_two_bool_decide_eq]

/-- Non-tautology witness: a two-stage streaming algorithm on
$(\mathrm{Fin}\,2 \to \mathrm{Bool})^2$ that fails to compute $\mathsf{EQ}_2$. -/
lemma exists_not_streamingAlgorithm_computes :
    ∃ A : StreamingAlgorithm (Fin 2 → Bool) (Fin 2 → Bool) Bool (Fin 2 → Bool),
      ¬ A.Computes (eqBitString 2) := by
  refine ⟨⟨fun _ ↦ true, fun s x i ↦ bne (s i) (x i), fun s y i ↦ bne (s i) (y i),
    fun _ ↦ false⟩, fun h ↦ ?_⟩
  have hf := h (fun _ ↦ false) (fun _ ↦ false)
  simp at hf

/-- Boolean parity of the concatenated token stream $xs \mathbin{++} ys$ on `Bool` lists. -/
def streamParity (p : List Bool × List Bool) : Bool := (p.1 ++ p.2).foldr bne false

/-- Definitional equality unfolding `streamParity`. -/
lemma streamParity_def (p : List Bool × List Bool) :
    streamParity p = (p.1 ++ p.2).foldr bne false := rfl

/-- Evaluation of `streamParity` on a pair of `Bool` token streams `(xs, ys)`. -/
@[simp, grind =] lemma streamParity_apply (xs ys : List Bool) :
    streamParity (xs, ys) = (xs ++ ys).foldr bne false := rfl

/-- Non-constancy of `CommunicationComplexity.streamParity` on pairs of `Bool` token lists. -/
lemma exists_ne_streamParity : ∃ p q, streamParity p ≠ streamParity q :=
  ⟨([true], []), ([], []), by decide⟩

/-- Single-pass token streaming algorithm over `Bool` tokens with counter state in $\mathbb{N}$ that
counts `Bool.true` tokens and outputs whether the accumulated count is odd. -/
def parityTokenStreamingAlgorithm : TokenStreamingAlgorithm Bool Bool ℕ where
  initState := 0
  step s b := if b then s + 1 else s
  output s := decide (s % 2 = 1)

/-- Definitional equality unfolding `parityTokenStreamingAlgorithm`. -/
lemma parityTokenStreamingAlgorithm_def : parityTokenStreamingAlgorithm =
    ⟨0, fun s b ↦ if b then s + 1 else s, fun s ↦ decide (s % 2 = 1)⟩ := rfl

/-- Initial counter state of `parityTokenStreamingAlgorithm` is $0$. -/
@[simp, grind =] lemma initState_parityTokenStreamingAlgorithm :
    parityTokenStreamingAlgorithm.initState = 0 := rfl

/-- Single-token transition of `parityTokenStreamingAlgorithm` increments the counter on `true`. -/
@[simp, grind =] lemma step_parityTokenStreamingAlgorithm (s : ℕ) (b : Bool) :
    parityTokenStreamingAlgorithm.step s b = if b then s + 1 else s := rfl

/-- Output map of `parityTokenStreamingAlgorithm` tests whether the counter is odd. -/
@[simp, grind =] lemma output_parityTokenStreamingAlgorithm (s : ℕ) :
    parityTokenStreamingAlgorithm.output s = decide (s % 2 = 1) := rfl

/-- The $\mathbb{N}$-counter algorithm `parityTokenStreamingAlgorithm` computes `streamParity`. -/
theorem computes_parityTokenStreamingAlgorithm :
    parityTokenStreamingAlgorithm.Computes streamParity := by
  have hcount : ∀ (zs : List Bool) (s : ℕ),
      zs.foldl parityTokenStreamingAlgorithm.step s = s + zs.count true := by
    intro zs
    induction zs with
    | nil => simp
    | cons b zs ih =>
      intro s
      cases b
      · simp [ih]
      · simp only [List.foldl_cons, step_parityTokenStreamingAlgorithm, ↓reduceIte, ih,
          List.count_cons_self]
        omega
  have hpar : ∀ zs : List Bool, decide (zs.count true % 2 = 1) = zs.foldr bne false := by
    intro zs
    induction zs with
    | nil => rfl
    | cons b zs ih =>
      rw [List.foldr_cons, ← ih]
      cases b
      · simp
      · rw [List.count_cons_self, Bool.true_bne, Bool.eq_iff_iff, Bool.not_eq_true',
          decide_eq_true_iff, decide_eq_false_iff_not]
        omega
  intro xs ys
  rw [TokenStreamingAlgorithm.runStream_eq, initState_parityTokenStreamingAlgorithm, hcount,
    zero_add, output_parityTokenStreamingAlgorithm, streamParity_apply, hpar]

/-- Non-vacuity witness: a single-pass token streaming algorithm over `Bool` tokens computing a
non-constant target function on pairs of `Bool` lists. -/
lemma exists_tokenStreamingAlgorithm_computes :
    ∃ (A : TokenStreamingAlgorithm Bool Bool ℕ) (f : List Bool × List Bool → Bool),
      (∃ p q, f p ≠ f q) ∧ A.Computes f :=
  ⟨parityTokenStreamingAlgorithm, streamParity, exists_ne_streamParity,
    computes_parityTokenStreamingAlgorithm⟩

/-- Non-tautology witness: a single-pass token streaming algorithm over `Bool` tokens that fails to
compute `CommunicationComplexity.streamParity`. -/
lemma exists_not_tokenStreamingAlgorithm_computes :
    ∃ A : TokenStreamingAlgorithm Bool Bool ℕ, ¬ A.Computes streamParity := by
  refine ⟨⟨0, fun s _ ↦ s, fun _ ↦ false⟩, fun h ↦ ?_⟩
  have ht := h [true] []
  simp at ht

end BenchmarkFunctionsAndWitnesses

end CommunicationComplexity
