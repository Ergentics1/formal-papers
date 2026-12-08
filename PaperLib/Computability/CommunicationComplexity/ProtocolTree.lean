module

public import PaperLib.Computability.CommunicationComplexity.TreeProtocol
public import Mathlib.Data.Nat.Log

/-!
# Deterministic Two-Party Protocol Trees and Kushilevitz--Nisan Rebalancing

Foundational theory of deterministic two-party binary communication trees (`CommTree` from
`TreeProtocol`) over arbitrary input domains $X, Y$ and output codomain $Z$: path communication
cost (`CommTree.cost`), leftmost default output (`CommTree.defaultOut`), depth-vs-leaf structural
bounds (`CommTree.depth_lt_numLeaves`, `CommTree.depth_le_two_of_numLeaves_le_three`), sequential
tree composition (`CommTree.bind`), multi-bit one-way and finite-domain communication trees
(`CommTree.ofAliceBits`, `CommTree.ofBobBits`, `CommTree.ofAliceFun`, `CommTree.ofBobFun`,
`CommTree.ofFiniteFun`), round-oblivious interactive protocol simulation (`InteractiveProtocol.pad`,
`CommTree.toInteractiveProtocol`), and **Kushilevitz--Nisan Protocol Tree Rebalancing**
(rebalancing any communication tree of $L$ leaves to depth at most $8 \lfloor \log_2 L \rfloor + 2$
while preserving `CommTree.reachLabel`).

## Main declarations

- `CommTree.cost`, `CommTree.defaultOut`: path communication cost and leftmost leaf output on a
  canonical `CommTree`.
- `CommTree.cost_le_depth`, `CommTree.depth_lt_numLeaves`,
  `CommTree.depth_le_two_of_numLeaves_le_three`: structural path-cost and depth-vs-leaf bounds.
- `CommTree.bind`, `CommTree.reachLabel_bind`, `CommTree.depth_bind_le`: sequential tree
  composition and additive depth bound.
- `CommTree.ofAliceBits`, `CommTree.ofBobBits`, `CommTree.bitsToNat`, `CommTree.ofAliceFun`,
  `CommTree.ofBobFun`, `CommTree.ofFiniteFun`: multi-bit transmission and finite-domain
  communication trees with logarithmic depth bounds.
- `InteractiveProtocol.pad`, `CommTree.toInteractiveProtocol`,
  `CommTree.toInteractiveProtocol_run`: round padding and exact $2d$-round oblivious simulation of
  communication trees by interactive blackboard protocols.
- `CommTree.extractCentroid`, `CommTree.rebalance`, `CommTree.rebalance_reachLabel`,
  `CommTree.rebalance_depth_le`, `CommTree.exists_interactiveProtocol_rebalance`:
  Kushilevitz--Nisan centroid extraction and $O(\log_2 L)$-depth communication tree rebalancing.
- `exists_commTree_rebalance_witness`: non-vacuity and sharpness witness on a linear-chain
  communication tree of depth $n$ and $n + 1$ leaves.
-/

public section

namespace CommunicationComplexity

namespace CommTree

section CoreInvariants

variable {X Y Z : Type*}

/-- Number of bits communicated along the execution path of $T$ on inputs
$(x, y) \in X \times Y$. -/
def cost : CommTree X Y Z → X → Y → ℕ
  | .leaf _, _, _ => 0
  | .alice bit zero one, x, y => 1 + if bit x then one.cost x y else zero.cost x y
  | .bob bit zero one, x, y => 1 + if bit y then one.cost x y else zero.cost x y

/-- Definitional unfolding of `CommTree.cost`. -/
lemma cost_def (T : CommTree X Y Z) (x : X) (y : Y) :
    T.cost x y =
      match T with
      | .leaf _ => 0
      | .alice bit zero one => 1 + if bit x then one.cost x y else zero.cost x y
      | .bob bit zero one => 1 + if bit y then one.cost x y else zero.cost x y := by
  cases T <;> rfl

/-- Communication cost at a leaf is $0$. -/
@[simp, grind =] lemma cost_leaf (label : Z) (x : X) (y : Y) :
    (leaf label : CommTree X Y Z).cost x y = 0 := by rfl

/-- Communication cost at an Alice node adds $1$ to the selected subtree's cost. -/
@[simp, grind =] lemma cost_alice (bit : X → Bool) (zero one : CommTree X Y Z)
    (x : X) (y : Y) :
    (alice bit zero one).cost x y = 1 + if bit x then one.cost x y else zero.cost x y := by rfl

/-- Communication cost at a Bob node adds $1$ to the selected subtree's cost. -/
@[simp, grind =] lemma cost_bob (bit : Y → Bool) (zero one : CommTree X Y Z)
    (x : X) (y : Y) :
    (bob bit zero one).cost x y = 1 + if bit y then one.cost x y else zero.cost x y := by rfl

/-- Leftmost leaf output of a communication tree $T$, providing a canonical element of $Z$ without
requiring `[Inhabited Z]`. -/
def defaultOut : CommTree X Y Z → Z
  | .leaf label => label
  | .alice _ zero _ => zero.defaultOut
  | .bob _ zero _ => zero.defaultOut

/-- Definitional unfolding of `CommTree.defaultOut`. -/
lemma defaultOut_def (T : CommTree X Y Z) :
    T.defaultOut =
      match T with
      | .leaf label => label
      | .alice _ zero _ => zero.defaultOut
      | .bob _ zero _ => zero.defaultOut := by
  cases T <;> rfl

/-- Leftmost leaf output of a leaf is its label. -/
@[simp, grind =] lemma defaultOut_leaf (label : Z) :
    (leaf label : CommTree X Y Z).defaultOut = label := by rfl

/-- Leftmost leaf output of an Alice node is that of its `false` child. -/
@[simp, grind =] lemma defaultOut_alice (bit : X → Bool) (zero one : CommTree X Y Z) :
    (alice bit zero one).defaultOut = zero.defaultOut := by rfl

/-- Leftmost leaf output of a Bob node is that of its `false` child. -/
@[simp, grind =] lemma defaultOut_bob (bit : Y → Bool) (zero one : CommTree X Y Z) :
    (bob bit zero one).defaultOut = zero.defaultOut := by rfl

/-- On every input pair $(x, y)$, the communication cost of $T$ is at most its depth. -/
theorem cost_le_depth (T : CommTree X Y Z) (x : X) (y : Y) : T.cost x y ≤ T.depth := by
  induction T with
  | leaf _ => simp
  | alice bit z o ihz iho =>
    simp only [cost_alice, depth_alice]
    split_ifs <;> omega
  | bob bit z o ihz iho =>
    simp only [cost_bob, depth_bob]
    split_ifs <;> omega

/-- The depth of any binary communication tree is strictly less than its number of leaves. -/
theorem depth_lt_numLeaves (T : CommTree X Y Z) : T.depth < T.numLeaves := by
  induction T with
  | leaf _ => simp
  | alice _ z o ihz iho => simp only [depth_alice, numLeaves_alice]; omega
  | bob _ z o ihz iho => simp only [depth_bob, numLeaves_bob]; omega

/-- Any binary communication tree with at most $3$ leaves has depth at most $2$. -/
theorem depth_le_two_of_numLeaves_le_three {T : CommTree X Y Z} (h : T.numLeaves ≤ 3) :
    T.depth ≤ 2 := by
  have hlt := T.depth_lt_numLeaves
  omega

end CoreInvariants

section CompositionAndFiniteDomains

variable {X Y Z : Type*}

/-- Sequential composition `T.bind k`, replacing each leaf `leaf z` of $T$ by the continuation
communication tree `k z`. -/
def bind {W : Type*} : CommTree X Y Z → (Z → CommTree X Y W) → CommTree X Y W
  | .leaf label, k => k label
  | .alice bit zero one, k => .alice bit (zero.bind k) (one.bind k)
  | .bob bit zero one, k => .bob bit (zero.bind k) (one.bind k)

/-- Definitional unfolding of `CommTree.bind`. -/
lemma bind_def {W : Type*} (T : CommTree X Y Z) (k : Z → CommTree X Y W) :
    T.bind k =
      match T with
      | .leaf label => k label
      | .alice bit zero one => .alice bit (zero.bind k) (one.bind k)
      | .bob bit zero one => .bob bit (zero.bind k) (one.bind k) := by
  cases T <;> rfl

/-- Binding a leaf applies the continuation directly to the leaf output. -/
@[simp, grind =] lemma bind_leaf {W : Type*} (label : Z) (k : Z → CommTree X Y W) :
    (leaf label : CommTree X Y Z).bind k = k label := by rfl

/-- Binding an Alice node pushes the continuation into both subtrees. -/
@[simp, grind =] lemma bind_alice {W : Type*} (bit : X → Bool)
    (zero one : CommTree X Y Z) (k : Z → CommTree X Y W) :
    (alice bit zero one).bind k = alice bit (zero.bind k) (one.bind k) := by rfl

/-- Binding a Bob node pushes the continuation into both subtrees. -/
@[simp, grind =] lemma bind_bob {W : Type*} (bit : Y → Bool)
    (zero one : CommTree X Y Z) (k : Z → CommTree X Y W) :
    (bob bit zero one).bind k = bob bit (zero.bind k) (one.bind k) := by rfl

/-- Evaluating a sequentially composed communication tree `T.bind k` reaches the leaf of `T` to
obtain `z` and then evaluates `k z`. -/
@[simp, grind =] theorem reachLabel_bind {W : Type*} (T : CommTree X Y Z)
    (k : Z → CommTree X Y W) (x : X) (y : Y) :
    (T.bind k).reachLabel x y = (k (T.reachLabel x y)).reachLabel x y := by
  induction T with
  | leaf _ => rfl
  | alice bit z o ihz iho =>
    simp only [bind_alice, reachLabel_alice]
    cases bit x <;> simp [ihz, iho]
  | bob bit z o ihz iho =>
    simp only [bind_bob, reachLabel_bob]
    cases bit y <;> simp [ihz, iho]

/-- Sequential composition adds at most the uniform continuation depth bound $d$ to `T.depth`. -/
theorem depth_bind_le {W : Type*} (T : CommTree X Y Z) (k : Z → CommTree X Y W)
    {d : ℕ} (hk : ∀ z, (k z).depth ≤ d) :
    (T.bind k).depth ≤ T.depth + d := by
  induction T with
  | leaf label => simpa using hk label
  | alice _ z o ihz iho => simp only [bind_alice, depth_alice]; omega
  | bob _ z o ihz iho => simp only [bind_bob, depth_bob]; omega

/-- Communication tree in which Alice transmits $k$ bits `bits x : Fin k → Bool` sequentially before
continuing with `cont (bits x)`. -/
def ofAliceBits :
    (k : ℕ) → (X → Fin k → Bool) → ((Fin k → Bool) → CommTree X Y Z) → CommTree X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, bits, cont =>
    .alice (fun x ↦ bits x 0)
      (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons false bs)))
      (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons true bs)))

/-- Definitional unfolding of `CommTree.ofAliceBits`. -/
lemma ofAliceBits_def :
    @ofAliceBits X Y Z =
      fun k bits cont ↦
        match k with
        | 0 => cont Fin.elim0
        | k + 1 =>
          .alice (fun x ↦ bits x 0)
            (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons false bs)))
            (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons true bs))) := by
  funext k bits cont
  cases k <;> rfl

/-- Zero Alice bits immediately invoke `cont Fin.elim0`. -/
@[simp, grind =] lemma ofAliceBits_zero (bits : X → Fin 0 → Bool)
    (cont : (Fin 0 → Bool) → CommTree X Y Z) :
    ofAliceBits 0 bits cont = cont Fin.elim0 := by rfl

/-- Unfolding `ofAliceBits` at $k + 1$ bits. -/
@[simp, grind =] lemma ofAliceBits_succ (k : ℕ) (bits : X → Fin (k + 1) → Bool)
    (cont : (Fin (k + 1) → Bool) → CommTree X Y Z) :
    ofAliceBits (k + 1) bits cont =
      alice (fun x ↦ bits x 0)
        (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons false bs)))
        (ofAliceBits k (fun x ↦ Fin.tail (bits x)) (fun bs ↦ cont (Fin.cons true bs))) := by rfl

private lemma fin_cons_head_tail {k : ℕ} (v : Fin (k + 1) → Bool) :
    Fin.cons (v 0) (Fin.tail v) = v := by
  ext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Evaluating `ofAliceBits k bits cont` on $(x, y)$ evaluates the continuation `cont (bits x)`. -/
@[simp, grind =] theorem reachLabel_ofAliceBits (k : ℕ) (bits : X → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree X Y Z) (x : X) (y : Y) :
    (ofAliceBits k bits cont).reachLabel x y = (cont (bits x)).reachLabel x y := by
  induction k with
  | zero =>
    have h0 : bits x = Fin.elim0 := by
      ext i
      exact i.elim0
    rw [ofAliceBits_zero, h0]
  | succ k ih =>
    rw [ofAliceBits_succ, reachLabel_alice]
    cases hx : bits x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hcons : Fin.cons false (Fin.tail (bits x)) = bits x := by
        rw [← hx]
        exact fin_cons_head_tail (bits x)
      rw [hcons]
    · simp only [↓reduceIte, ih]
      have hcons : Fin.cons true (Fin.tail (bits x)) = bits x := by
        rw [← hx]
        exact fin_cons_head_tail (bits x)
      rw [hcons]

/-- Transmitting $k$ bits from Alice followed by continuations of depth at most $d$ yields depth
at most $k + d$. -/
theorem depth_ofAliceBits_le {k d : ℕ} {bits : X → Fin k → Bool}
    {cont : (Fin k → Bool) → CommTree X Y Z} (hk : ∀ b, (cont b).depth ≤ d) :
    (ofAliceBits k bits cont).depth ≤ k + d := by
  induction k with
  | zero => simpa using hk Fin.elim0
  | succ k ih =>
    rw [ofAliceBits_succ, depth_alice]
    have hfalse : (ofAliceBits k (fun x ↦ Fin.tail (bits x))
        (fun bs ↦ cont (Fin.cons false bs))).depth ≤ k + d :=
      ih fun bs ↦ hk (Fin.cons false bs)
    have htrue : (ofAliceBits k (fun x ↦ Fin.tail (bits x))
        (fun bs ↦ cont (Fin.cons true bs))).depth ≤ k + d :=
      ih fun bs ↦ hk (Fin.cons true bs)
    omega

/-- Communication tree in which Bob transmits $k$ bits `bits y : Fin k → Bool` sequentially before
continuing with `cont (bits y)`. -/
def ofBobBits :
    (k : ℕ) → (Y → Fin k → Bool) → ((Fin k → Bool) → CommTree X Y Z) → CommTree X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, bits, cont =>
    .bob (fun y ↦ bits y 0)
      (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons false bs)))
      (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons true bs)))

/-- Definitional unfolding of `CommTree.ofBobBits`. -/
lemma ofBobBits_def :
    @ofBobBits X Y Z =
      fun k bits cont ↦
        match k with
        | 0 => cont Fin.elim0
        | k + 1 =>
          .bob (fun y ↦ bits y 0)
            (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons false bs)))
            (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons true bs))) := by
  funext k bits cont
  cases k <;> rfl

/-- Zero Bob bits immediately invoke `cont Fin.elim0`. -/
@[simp, grind =] lemma ofBobBits_zero (bits : Y → Fin 0 → Bool)
    (cont : (Fin 0 → Bool) → CommTree X Y Z) :
    ofBobBits 0 bits cont = cont Fin.elim0 := by rfl

/-- Unfolding `ofBobBits` at $k + 1$ bits. -/
@[simp, grind =] lemma ofBobBits_succ (k : ℕ) (bits : Y → Fin (k + 1) → Bool)
    (cont : (Fin (k + 1) → Bool) → CommTree X Y Z) :
    ofBobBits (k + 1) bits cont =
      bob (fun y ↦ bits y 0)
        (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons false bs)))
        (ofBobBits k (fun y ↦ Fin.tail (bits y)) (fun bs ↦ cont (Fin.cons true bs))) := by rfl

/-- Evaluating `ofBobBits k bits cont` on $(x, y)$ evaluates the continuation `cont (bits y)`. -/
@[simp, grind =] theorem reachLabel_ofBobBits (k : ℕ) (bits : Y → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree X Y Z) (x : X) (y : Y) :
    (ofBobBits k bits cont).reachLabel x y = (cont (bits y)).reachLabel x y := by
  induction k with
  | zero =>
    have h0 : bits y = Fin.elim0 := by
      ext i
      exact i.elim0
    rw [ofBobBits_zero, h0]
  | succ k ih =>
    rw [ofBobBits_succ, reachLabel_bob]
    cases hy : bits y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hcons : Fin.cons false (Fin.tail (bits y)) = bits y := by
        rw [← hy]
        exact fin_cons_head_tail (bits y)
      rw [hcons]
    · simp only [↓reduceIte, ih]
      have hcons : Fin.cons true (Fin.tail (bits y)) = bits y := by
        rw [← hy]
        exact fin_cons_head_tail (bits y)
      rw [hcons]

/-- Transmitting $k$ bits from Bob followed by continuations of depth at most $d$ yields depth
at most $k + d$. -/
theorem depth_ofBobBits_le {k d : ℕ} {bits : Y → Fin k → Bool}
    {cont : (Fin k → Bool) → CommTree X Y Z} (hk : ∀ b, (cont b).depth ≤ d) :
    (ofBobBits k bits cont).depth ≤ k + d := by
  induction k with
  | zero => simpa using hk Fin.elim0
  | succ k ih =>
    rw [ofBobBits_succ, depth_bob]
    have hfalse : (ofBobBits k (fun y ↦ Fin.tail (bits y))
        (fun bs ↦ cont (Fin.cons false bs))).depth ≤ k + d :=
      ih fun bs ↦ hk (Fin.cons false bs)
    have htrue : (ofBobBits k (fun y ↦ Fin.tail (bits y))
        (fun bs ↦ cont (Fin.cons true bs))).depth ≤ k + d :=
      ih fun bs ↦ hk (Fin.cons true bs)
    omega

/-- Little-endian binary decoding of a $k$-bit tuple `Fin k → Bool` into $\mathbb{N}$. -/
def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, bs => (if bs 0 then 1 else 0) + 2 * bitsToNat (Fin.tail bs)

/-- Definitional unfolding of `CommTree.bitsToNat`. -/
lemma bitsToNat_def {k : ℕ} (bs : Fin k → Bool) :
    bitsToNat bs =
      match k, bs with
      | 0, _ => 0
      | _ + 1, bs => (if bs 0 then 1 else 0) + 2 * bitsToNat (Fin.tail bs) := by
  cases k <;> rfl

private lemma bitsToNat_testBit {k n : ℕ} (hn : n < 2 ^ k) :
    bitsToNat (fun i : Fin k ↦ Nat.testBit n i.1) = n := by
  induction k generalizing n with
  | zero =>
    simp only [bitsToNat]
    omega
  | succ k ih =>
    simp only [bitsToNat]
    have htail :
        Fin.tail (fun i : Fin (k + 1) ↦ Nat.testBit n i.1) =
          fun j : Fin k ↦ Nat.testBit (n / 2) j.1 := by
      ext j
      simp [Fin.tail, Nat.testBit_succ]
    rw [htail, ih (by rw [pow_succ'] at hn; omega)]
    simp only [Fin.val_zero, Nat.testBit_zero]
    by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-- Canonical communication tree of depth at most $\lceil \log_2 |X| \rceil$ evaluating any
function $g : X \to Z$ of Alice's input alone by transmitting the binary bits of
`Fintype.equivFin X x`. -/
noncomputable def ofAliceFun [Fintype X] [Nonempty Z] (g : X → Z) :
    CommTree X Y Z :=
  let k := Nat.clog 2 (Fintype.card X)
  ofAliceBits k (fun x i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) fun bs ↦
    let m := bitsToNat bs
    if hm : m < Fintype.card X then
      .leaf (g ((Fintype.equivFin X).symm ⟨m, hm⟩))
    else
      .leaf (Classical.arbitrary Z)

/-- Definitional unfolding of `CommTree.ofAliceFun`. -/
lemma ofAliceFun_def [Fintype X] [Nonempty Z] (g : X → Z) :
    (ofAliceFun g : CommTree X Y Z) =
      let k := Nat.clog 2 (Fintype.card X)
      ofAliceBits k (fun x i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) fun bs ↦
        let m := bitsToNat bs
        if hm : m < Fintype.card X then
          .leaf (g ((Fintype.equivFin X).symm ⟨m, hm⟩))
        else
          .leaf (Classical.arbitrary Z) := by rfl

/-- Evaluating `ofAliceFun g` on $(x, y)$ returns $g(x)$. -/
@[simp, grind =] theorem reachLabel_ofAliceFun [Fintype X] [Nonempty Z]
    (g : X → Z) (x : X) (y : Y) :
    (ofAliceFun g : CommTree X Y Z).reachLabel x y = g x := by
  dsimp only [ofAliceFun]
  rw [reachLabel_ofAliceBits]
  have hlt : (Fintype.equivFin X x).1 < 2 ^ Nat.clog 2 (Fintype.card X) :=
    lt_of_lt_of_le (Fintype.equivFin X x).2 (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  have hm : bitsToNat (fun i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) =
      (Fintype.equivFin X x).1 := bitsToNat_testBit hlt
  simp only [hm, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, reachLabel_leaf]

/-- The depth of `ofAliceFun g` is at most $\lceil \log_2 |X| \rceil$. -/
theorem depth_ofAliceFun_le [Fintype X] [Nonempty Z] (g : X → Z) :
    (ofAliceFun g : CommTree X Y Z).depth ≤ Nat.clog 2 (Fintype.card X) := by
  dsimp only [ofAliceFun]
  refine (depth_ofAliceBits_le (d := 0) fun bs ↦ ?_).trans (by omega)
  split_ifs <;> simp

/-- Canonical communication tree of depth at most $\lceil \log_2 |Y| \rceil$ evaluating any
function $g : Y \to Z$ of Bob's input alone by transmitting the binary bits of
`Fintype.equivFin Y y`. -/
noncomputable def ofBobFun [Fintype Y] [Nonempty Z] (g : Y → Z) :
    CommTree X Y Z :=
  let k := Nat.clog 2 (Fintype.card Y)
  ofBobBits k (fun y i ↦ Nat.testBit (Fintype.equivFin Y y).1 i.1) fun bs ↦
    let m := bitsToNat bs
    if hm : m < Fintype.card Y then
      .leaf (g ((Fintype.equivFin Y).symm ⟨m, hm⟩))
    else
      .leaf (Classical.arbitrary Z)

/-- Definitional unfolding of `CommTree.ofBobFun`. -/
lemma ofBobFun_def [Fintype Y] [Nonempty Z] (g : Y → Z) :
    (ofBobFun g : CommTree X Y Z) =
      let k := Nat.clog 2 (Fintype.card Y)
      ofBobBits k (fun y i ↦ Nat.testBit (Fintype.equivFin Y y).1 i.1) fun bs ↦
        let m := bitsToNat bs
        if hm : m < Fintype.card Y then
          .leaf (g ((Fintype.equivFin Y).symm ⟨m, hm⟩))
        else
          .leaf (Classical.arbitrary Z) := by rfl

/-- Evaluating `ofBobFun g` on $(x, y)$ returns $g(y)$. -/
@[simp, grind =] theorem reachLabel_ofBobFun [Fintype Y] [Nonempty Z]
    (g : Y → Z) (x : X) (y : Y) :
    (ofBobFun g : CommTree X Y Z).reachLabel x y = g y := by
  dsimp only [ofBobFun]
  rw [reachLabel_ofBobBits]
  have hlt : (Fintype.equivFin Y y).1 < 2 ^ Nat.clog 2 (Fintype.card Y) :=
    lt_of_lt_of_le (Fintype.equivFin Y y).2 (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  have hm : bitsToNat (fun i ↦ Nat.testBit (Fintype.equivFin Y y).1 i.1) =
      (Fintype.equivFin Y y).1 := bitsToNat_testBit hlt
  simp only [hm, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, reachLabel_leaf]

/-- The depth of `ofBobFun g` is at most $\lceil \log_2 |Y| \rceil$. -/
theorem depth_ofBobFun_le [Fintype Y] [Nonempty Z] (g : Y → Z) :
    (ofBobFun g : CommTree X Y Z).depth ≤ Nat.clog 2 (Fintype.card Y) := by
  dsimp only [ofBobFun]
  refine (depth_ofBobBits_le (d := 0) fun bs ↦ ?_).trans (by omega)
  split_ifs <;> simp

/-- Canonical communication tree of depth at most $\lceil \log_2 |X| \rceil + \lceil \log_2 |Y|
\rceil$ evaluating an arbitrary function $g : X \to Y \to Z$ on finite input domains $X$ and $Y$. -/
noncomputable def ofFiniteFun [Fintype X] [Fintype Y] [Nonempty Z]
    (g : X → Y → Z) : CommTree X Y Z :=
  let k := Nat.clog 2 (Fintype.card X)
  ofAliceBits k (fun x i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) fun bs ↦
    let m := bitsToNat bs
    if hm : m < Fintype.card X then
      ofBobFun (g ((Fintype.equivFin X).symm ⟨m, hm⟩))
    else
      .leaf (Classical.arbitrary Z)

/-- Definitional unfolding of `CommTree.ofFiniteFun`. -/
lemma ofFiniteFun_def [Fintype X] [Fintype Y] [Nonempty Z]
    (g : X → Y → Z) :
    (ofFiniteFun g : CommTree X Y Z) =
      let k := Nat.clog 2 (Fintype.card X)
      ofAliceBits k (fun x i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) fun bs ↦
        let m := bitsToNat bs
        if hm : m < Fintype.card X then
          ofBobFun (g ((Fintype.equivFin X).symm ⟨m, hm⟩))
        else
          .leaf (Classical.arbitrary Z) := by rfl

/-- Evaluating `ofFiniteFun g` on $(x, y)$ returns $g(x, y)$. -/
@[simp, grind =] theorem reachLabel_ofFiniteFun [Fintype X] [Fintype Y]
    [Nonempty Z] (g : X → Y → Z) (x : X) (y : Y) :
    (ofFiniteFun g : CommTree X Y Z).reachLabel x y = g x y := by
  dsimp only [ofFiniteFun]
  rw [reachLabel_ofAliceBits]
  have hlt : (Fintype.equivFin X x).1 < 2 ^ Nat.clog 2 (Fintype.card X) :=
    lt_of_lt_of_le (Fintype.equivFin X x).2 (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  have hm : bitsToNat (fun i ↦ Nat.testBit (Fintype.equivFin X x).1 i.1) =
      (Fintype.equivFin X x).1 := bitsToNat_testBit hlt
  simp only [hm, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, reachLabel_ofBobFun]

/-- The depth of `ofFiniteFun g` is at most
$\lceil \log_2 |X| \rceil + \lceil \log_2 |Y| \rceil$. -/
theorem depth_ofFiniteFun_le [Fintype X] [Fintype Y]
    [Nonempty Z] (g : X → Y → Z) :
    (ofFiniteFun g : CommTree X Y Z).depth ≤
      Nat.clog 2 (Fintype.card X) + Nat.clog 2 (Fintype.card Y) := by
  dsimp only [ofFiniteFun]
  refine depth_ofAliceBits_le fun bs ↦ ?_
  split_ifs
  · exact depth_ofBobFun_le _
  · simp

end CompositionAndFiniteDomains

end CommTree

section InteractiveEquivalence

variable {X Y Z : Type*}

/-- Pads a $c_1$-bit deterministic interactive protocol to $c_2 \ge c_1$ rounds by sending dummy
`false` bits in rounds $t \ge c_1$ and decoding the length-$c_1$ transcript prefix. -/
def InteractiveProtocol.pad {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (P : InteractiveProtocol X Y Z c₁) : InteractiveProtocol X Y Z c₂ where
  aliceSpeaks t hist :=
    if ht : t.1 < c₁ then P.aliceSpeaks ⟨t.1, ht⟩ (fun i ↦ hist ⟨i.1, i.2⟩) else true
  aliceBit t x hist :=
    if ht : t.1 < c₁ then P.aliceBit ⟨t.1, ht⟩ x (fun i ↦ hist ⟨i.1, i.2⟩) else false
  bobBit t y hist :=
    if ht : t.1 < c₁ then P.bobBit ⟨t.1, ht⟩ y (fun i ↦ hist ⟨i.1, i.2⟩) else false
  out τ := P.out (prefixTranscript hc τ)

/-- Definitional unfolding of `InteractiveProtocol.pad`. -/
lemma InteractiveProtocol.pad_def {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (P : InteractiveProtocol X Y Z c₁) :
    P.pad hc =
      { aliceSpeaks := fun t hist ↦
          if ht : t.1 < c₁ then P.aliceSpeaks ⟨t.1, ht⟩ (fun i ↦ hist ⟨i.1, i.2⟩) else true
        aliceBit := fun t x hist ↦
          if ht : t.1 < c₁ then P.aliceBit ⟨t.1, ht⟩ x (fun i ↦ hist ⟨i.1, i.2⟩) else false
        bobBit := fun t y hist ↦
          if ht : t.1 < c₁ then P.bobBit ⟨t.1, ht⟩ y (fun i ↦ hist ⟨i.1, i.2⟩) else false
        out := fun τ ↦ P.out (prefixTranscript hc τ) } := by rfl

private lemma partialTranscript_eq_of_le {c : ℕ} (P : InteractiveProtocol X Y Z c)
    (x : X) (y : Y) :
    ∀ {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ c) (i : Fin m₁),
      P.partialTranscript x y m₂ hm₂ ⟨i.1, lt_of_lt_of_le i.2 h12⟩ =
        P.partialTranscript x y m₁ (le_trans h12 hm₂) i
  | m₁, 0, h12, _, i => by
    have hm₁ : m₁ = 0 := Nat.le_zero.mp h12
    subst hm₁
    exact i.elim0
  | m₁, m₂ + 1, h12, hm₂, i => by
    by_cases hlt : m₁ < m₂ + 1
    · have hle : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      have hi : (⟨i.1, lt_of_lt_of_le i.2 h12⟩ : Fin (m₂ + 1)).1 < m₂ :=
        lt_of_lt_of_le i.2 hle
      rw [P.partialTranscript_succ_lt x y m₂ hm₂ hi]
      exact partialTranscript_eq_of_le P x y hle (Nat.le_of_succ_le hm₂) i
    · have heq : m₁ = m₂ + 1 := Nat.le_antisymm h12 (Nat.not_lt.mp hlt)
      subst heq
      rfl

private lemma partialTranscript_pad {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (P : InteractiveProtocol X Y Z c₁) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ c₁),
      (P.pad hc).partialTranscript x y m (le_trans hm hc) = P.partialTranscript x y m hm
  | 0, _ => by
    rw [InteractiveProtocol.partialTranscript_zero, InteractiveProtocol.partialTranscript_zero]
  | m + 1, hm => by
    have hm' : m ≤ c₁ := Nat.le_of_succ_le hm
    have ih := partialTranscript_pad hc P x y m hm'
    ext i
    by_cases hi : i.1 < m
    · rw [InteractiveProtocol.partialTranscript_succ_lt _ x y m _ hi,
        InteractiveProtocol.partialTranscript_succ_lt _ x y m _ hi, ih]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [InteractiveProtocol.partialTranscript_succ_self (P.pad hc) x y m (le_trans hm hc),
        InteractiveProtocol.partialTranscript_succ_self P x y m hm, ih]
      have hm_lt : m < c₁ := Nat.lt_of_succ_le hm
      simp only [InteractiveProtocol.stepBit_eq, InteractiveProtocol.pad, hm_lt, ↓reduceDIte,
        Fin.eta]

/-- Padding an interactive protocol to $c_2 \ge c_1$ rounds preserves its output on every input. -/
@[grind =] theorem InteractiveProtocol.pad_run {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (P : InteractiveProtocol X Y Z c₁) (x : X) (y : Y) :
    (P.pad hc).run x y = P.run x y := by
  rw [InteractiveProtocol.run_eq, InteractiveProtocol.run_eq]
  refine congrArg P.out (funext fun i ↦ ?_)
  rw [prefixTranscript_apply, InteractiveProtocol.transcript_eq, InteractiveProtocol.transcript_eq,
    partialTranscript_eq_of_le (P.pad hc) x y hc le_rfl i]
  exact congr_fun (partialTranscript_pad hc P x y c₁ le_rfl) i

/-- Subtree of $T$ reached after following $k$ pairs of `(aliceBit, bobBit)` decisions. -/
private def nodeAt : CommTree X Y Z → (k : ℕ) → (Fin (2 * k) → Bool) → CommTree X Y Z
  | T, 0, _ => T
  | .leaf label, _ + 1, _ => .leaf label
  | .alice _ zero one, k + 1, τ =>
    nodeAt (if τ ⟨0, by omega⟩ then one else zero) k (fun i ↦ τ ⟨i.1 + 2, by omega⟩)
  | .bob _ zero one, k + 1, τ =>
    nodeAt (if τ ⟨1, by omega⟩ then one else zero) k (fun i ↦ τ ⟨i.1 + 2, by omega⟩)

private lemma fin_foldl_commTree_leaf {k : ℕ} (label : Z) (b₀ b₁ : Fin k → Bool) :
    Fin.foldl k
      (fun (U : CommTree X Y Z) (j : Fin k) ↦
        match U with
        | .leaf l => .leaf l
        | .alice _ l r => if b₀ j then r else l
        | .bob _ l r => if b₁ j then r else l)
      (.leaf label) = .leaf label := by
  induction k with
  | zero => exact Fin.foldl_zero _ _
  | succ k ih =>
    rw [Fin.foldl_succ]
    exact ih _ _

private lemma nodeAt_eq_foldl :
    ∀ (k : ℕ) (T : CommTree X Y Z) (τ : Fin (2 * k) → Bool),
      nodeAt T k τ =
        Fin.foldl k
          (fun U j ↦ match U with
            | .leaf l => .leaf l
            | .alice _ l r => if τ ⟨2 * j.1, by omega⟩ then r else l
            | .bob _ l r => if τ ⟨2 * j.1 + 1, by omega⟩ then r else l)
          T
  | 0, T, _ => by simp [nodeAt, Fin.foldl_zero]
  | k + 1, .leaf label, τ => by
    simp only [nodeAt]
    exact (fin_foldl_commTree_leaf label
      (fun j : Fin (k + 1) ↦ τ ⟨2 * j.1, by omega⟩)
      (fun j : Fin (k + 1) ↦ τ ⟨2 * j.1 + 1, by omega⟩)).symm
  | k + 1, .alice _ zero one, τ => by
    rw [Fin.foldl_succ]
    simp only [nodeAt]
    have h0 : τ ⟨2 * (0 : Fin (k + 1)).1, by omega⟩ = τ ⟨0, by omega⟩ := rfl
    rw [h0, nodeAt_eq_foldl k _ (fun i ↦ τ ⟨i.1 + 2, by omega⟩)]
    congr 1
  | k + 1, .bob _ zero one, τ => by
    rw [Fin.foldl_succ]
    simp only [nodeAt]
    have h1 : τ ⟨2 * (0 : Fin (k + 1)).1 + 1, by omega⟩ = τ ⟨1, by omega⟩ := rfl
    rw [h1, nodeAt_eq_foldl k _ (fun i ↦ τ ⟨i.1 + 2, by omega⟩)]
    congr 1

private def appendPair {k : ℕ} (σ : Fin (2 * k) → Bool) (a b : Bool) : Fin (2 * (k + 1)) → Bool :=
  fun i ↦ if hi : i.1 < 2 * k then σ ⟨i.1, hi⟩ else if i.1 = 2 * k then a else b

private lemma nodeAt_appendPair (T : CommTree X Y Z) (k : ℕ) (σ : Fin (2 * k) → Bool)
    (a b : Bool) :
    nodeAt T (k + 1) (appendPair σ a b) =
      match nodeAt T k σ with
      | .leaf label => .leaf label
      | .alice _ l r => if a then r else l
      | .bob _ l r => if b then r else l := by
  induction k generalizing T with
  | zero =>
    cases T with
    | leaf label => rfl
    | alice _ l r =>
      have h0 : appendPair σ a b ⟨0, by omega⟩ = a := by dsimp [appendPair]
      dsimp only [nodeAt]
      rw [h0]
    | bob _ l r =>
      have h1 : appendPair σ a b ⟨1, by omega⟩ = b := by dsimp [appendPair]
      dsimp only [nodeAt]
      rw [h1]
  | succ k ih =>
    have hshift :
        (fun i : Fin (2 * (k + 1)) ↦ appendPair σ a b ⟨i.1 + 2, by omega⟩) =
          appendPair (fun j : Fin (2 * k) ↦ σ ⟨j.1 + 2, by omega⟩) a b := by
      ext i
      dsimp only [appendPair]
      by_cases hi : i.1 < 2 * k
      · have hi2 : i.1 + 2 < 2 * (k + 1) := by omega
        simp only [hi, hi2, ↓reduceDIte]
      · by_cases heq : i.1 = 2 * k
        · have hi2 : ¬ (i.1 + 2 < 2 * (k + 1)) := by omega
          have heq2 : i.1 + 2 = 2 * (k + 1) := by omega
          simp only [hi, hi2, ↓reduceDIte]
          rw [ite_eq_left heq2, ite_eq_left heq]
        · have hi2 : ¬ (i.1 + 2 < 2 * (k + 1)) := by omega
          have heq2 : ¬ (i.1 + 2 = 2 * (k + 1)) := by omega
          simp only [hi, hi2, ↓reduceDIte]
          simp only [heq, heq2, ↓reduceIte]
    cases T with
    | leaf label => rfl
    | alice _ l r =>
      have h0 : appendPair σ a b ⟨0, by omega⟩ = σ ⟨0, by omega⟩ := by
        dsimp only [appendPair]
        exact dite_eq_left (Nat.zero_lt_succ _)
      dsimp only [nodeAt]
      rw [h0, hshift, ih]
    | bob _ l r =>
      have h1 : appendPair σ a b ⟨1, by omega⟩ = σ ⟨1, by omega⟩ := by
        have hlt : 1 < 2 * (k + 1) := by omega
        dsimp only [appendPair]
        exact dite_eq_left hlt
      dsimp only [nodeAt]
      rw [h1, hshift, ih]

private lemma nodeAt_prefix (T : CommTree X Y Z) {m k : ℕ} (hk : m / 2 = k)
    (hist : Fin m → Bool) (σ : Fin (2 * k) → Bool)
    (hσ : ∀ i : Fin (2 * k), hist ⟨i.1, by omega⟩ = σ i) :
    nodeAt T (m / 2) (fun i ↦ hist ⟨i.1, by omega⟩) = nodeAt T k σ := by
  subst hk
  congr 1
  ext i
  exact hσ i

/-- Converts a communication tree $T$ into a round-oblivious deterministic interactive protocol of
$2 \cdot \mathrm{depth}(T)$ rounds by alternating Alice and Bob at each tree level. -/
def CommTree.toInteractiveProtocol (T : CommTree X Y Z) :
    InteractiveProtocol X Y Z (2 * T.depth) where
  aliceSpeaks t _ := decide (t.1 % 2 = 0)
  aliceBit t x hist :=
    match nodeAt T (t.1 / 2) (fun i ↦ hist ⟨i.1, by omega⟩) with
    | .alice bit _ _ => bit x
    | _ => false
  bobBit t y hist :=
    match nodeAt T (t.1 / 2) (fun i ↦ hist ⟨i.1, by omega⟩) with
    | .bob bit _ _ => bit y
    | _ => false
  out τ := (nodeAt T T.depth τ).defaultOut

/-- Definitional unfolding of `CommTree.toInteractiveProtocol`. -/
lemma CommTree.toInteractiveProtocol_def (T : CommTree X Y Z) :
    T.toInteractiveProtocol =
      { aliceSpeaks := fun t _ ↦ decide (t.1 % 2 = 0)
        aliceBit := fun t x hist ↦
          match Fin.foldl (t.1 / 2)
              (fun U j ↦ match U with
                | .leaf l => .leaf l
                | .alice _ l r => if hist ⟨2 * j.1, by omega⟩ then r else l
                | .bob _ l r => if hist ⟨2 * j.1 + 1, by omega⟩ then r else l)
              T with
          | .alice bit _ _ => bit x
          | _ => false
        bobBit := fun t y hist ↦
          match Fin.foldl (t.1 / 2)
              (fun U j ↦ match U with
                | .leaf l => .leaf l
                | .alice _ l r => if hist ⟨2 * j.1, by omega⟩ then r else l
                | .bob _ l r => if hist ⟨2 * j.1 + 1, by omega⟩ then r else l)
              T with
          | .bob bit _ _ => bit y
          | _ => false
        out := fun τ ↦
          (Fin.foldl T.depth
            (fun U j ↦ match U with
              | .leaf l => .leaf l
              | .alice _ l r => if τ ⟨2 * j.1, by omega⟩ then r else l
              | .bob _ l r => if τ ⟨2 * j.1 + 1, by omega⟩ then r else l)
            T).defaultOut } := by
  dsimp only [CommTree.toInteractiveProtocol]
  congr 1
  · funext t x hist
    rw [nodeAt_eq_foldl]; rfl
  · funext t y hist
    rw [nodeAt_eq_foldl]; rfl
  · funext τ
    rw [nodeAt_eq_foldl]

private lemma aliceBit_toInteractiveProtocol (T : CommTree X Y Z)
    (t : Fin (2 * T.depth)) (x : X) (hist : Fin t.1 → Bool) :
    T.toInteractiveProtocol.aliceBit t x hist =
      match nodeAt T (t.1 / 2) (fun i ↦ hist ⟨i.1, by omega⟩) with
      | .alice bit _ _ => bit x
      | _ => false := rfl

private lemma bobBit_toInteractiveProtocol (T : CommTree X Y Z)
    (t : Fin (2 * T.depth)) (y : Y) (hist : Fin t.1 → Bool) :
    T.toInteractiveProtocol.bobBit t y hist =
      match nodeAt T (t.1 / 2) (fun i ↦ hist ⟨i.1, by omega⟩) with
      | .bob bit _ _ => bit y
      | _ => false := rfl

private lemma out_toInteractiveProtocol (T : CommTree X Y Z) (τ : Fin (2 * T.depth) → Bool) :
    T.toInteractiveProtocol.out τ = (nodeAt T T.depth τ).defaultOut := rfl

private lemma toInteractiveProtocol_invariant (T : CommTree X Y Z) (x : X) (y : Y) :
    ∀ (k : ℕ) (hk : k ≤ T.depth),
      let σ := T.toInteractiveProtocol.partialTranscript x y (2 * k) (by omega)
      (nodeAt T k σ).depth + k ≤ T.depth ∧ (nodeAt T k σ).reachLabel x y = T.reachLabel x y
  | 0, _ => ⟨le_rfl, rfl⟩
  | k + 1, hk => by
    have ih := toInteractiveProtocol_invariant T x y k (Nat.le_of_succ_le hk)
    dsimp only at ih ⊢
    let P := T.toInteractiveProtocol
    let σ₀ : Fin (2 * k) → Bool := P.partialTranscript x y (2 * k) (by omega)
    let a : Bool :=
      match nodeAt T k σ₀ with
      | .alice bit _ _ => bit x
      | _ => false
    let b : Bool :=
      match nodeAt T k σ₀ with
      | .bob bit _ _ => bit y
      | _ => false
    have hσ₁_lt : ∀ (i : Fin (2 * k + 1)) (hi : i.1 < 2 * k),
        P.partialTranscript x y (2 * k + 1) (by omega) i = σ₀ ⟨i.1, hi⟩ :=
      fun i hi ↦ P.partialTranscript_succ_lt x y (2 * k) (by omega) hi
    have hσ₁_self :
        P.partialTranscript x y (2 * k + 1) (by omega) ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ = a := by
      rw [P.partialTranscript_succ_self x y (2 * k) (by omega), InteractiveProtocol.stepBit_eq]
      have hsp :
          P.aliceSpeaks ⟨2 * k, by omega⟩
            (P.partialTranscript x y (2 * k) (by omega)) = true := by
        simp [P, CommTree.toInteractiveProtocol]
      simp only [hsp, ↓reduceIte]
      change T.toInteractiveProtocol.aliceBit ⟨2 * k, by omega⟩ x σ₀ = a
      rw [aliceBit_toInteractiveProtocol,
        nodeAt_prefix T (by omega : (2 * k) / 2 = k) _ σ₀ (fun _ ↦ rfl)]
    have hσ₂_self :
        P.partialTranscript x y (2 * (k + 1)) (by omega)
          ⟨2 * k + 1, Nat.lt_succ_self (2 * k + 1)⟩ = b := by
      change P.partialTranscript x y ((2 * k + 1) + 1) (by omega)
        ⟨2 * k + 1, Nat.lt_succ_self (2 * k + 1)⟩ = b
      rw [P.partialTranscript_succ_self x y (2 * k + 1) (by omega),
        InteractiveProtocol.stepBit_eq]
      have hsp :
          P.aliceSpeaks ⟨2 * k + 1, by omega⟩
            (P.partialTranscript x y (2 * k + 1) (by omega)) = false := by
        simp [P, CommTree.toInteractiveProtocol]
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      change T.toInteractiveProtocol.bobBit ⟨2 * k + 1, by omega⟩ y
        (P.partialTranscript x y (2 * k + 1) (by omega)) = b
      rw [bobBit_toInteractiveProtocol, nodeAt_prefix T (by omega : (2 * k + 1) / 2 = k) _ σ₀
        (fun i ↦ hσ₁_lt ⟨i.1, by omega⟩ i.2)]
    have hσ₂_app :
        P.partialTranscript x y (2 * (k + 1)) (by omega) = appendPair σ₀ a b := by
      ext i
      dsimp only [appendPair]
      by_cases hi : i.1 < 2 * k
      · have h0 := partialTranscript_eq_of_le P x y (by omega : 2 * k ≤ 2 * (k + 1))
          (by omega : 2 * (k + 1) ≤ 2 * T.depth) ⟨i.1, hi⟩
        simpa [hi] using h0
      · by_cases heq : i.1 = 2 * k
        · have hi' : i.1 < 2 * k + 1 := by omega
          have h1 := partialTranscript_eq_of_le P x y (by omega : 2 * k + 1 ≤ 2 * (k + 1))
            (by omega : 2 * (k + 1) ≤ 2 * T.depth) ⟨i.1, hi'⟩
          have him : (⟨i.1, hi'⟩ : Fin (2 * k + 1)) = ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ :=
            Fin.ext heq
          have him' : i = ⟨2 * k, by omega⟩ := Fin.ext heq
          rw [him, hσ₁_self] at h1
          rw [him']
          simpa [hi] using h1
        · have him : i = ⟨2 * k + 1, Nat.lt_succ_self (2 * k + 1)⟩ :=
            Fin.ext (by dsimp; omega)
          subst him
          rw [hσ₂_self]
          simp [hi]
    have hnode : nodeAt T (k + 1) (P.partialTranscript x y (2 * (k + 1)) (by omega)) =
        match nodeAt T k σ₀ with
        | .leaf label => .leaf label
        | .alice _ l r => if a then r else l
        | .bob _ l r => if b then r else l := by
      rw [hσ₂_app, nodeAt_appendPair]
    rcases ih with ⟨hdep, hev⟩
    cases hcur : nodeAt T k σ₀ with
    | leaf label =>
      rw [hcur] at hnode hev
      rw [hnode]
      exact ⟨by simp; omega, hev⟩
    | alice bit l r =>
      rw [hcur] at hnode hdep hev
      have ha : a = bit x := by simp [a, hcur]
      rw [hnode, ha]
      simp only [CommTree.depth_alice] at hdep
      simp only [CommTree.reachLabel_alice] at hev
      cases hbx : bit x <;> simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      · exact ⟨by omega, hev⟩
      · exact ⟨by omega, hev⟩
    | bob bit l r =>
      rw [hcur] at hnode hdep hev
      have hb : b = bit y := by simp [b, hcur]
      rw [hnode, hb]
      simp only [CommTree.depth_bob] at hdep
      simp only [CommTree.reachLabel_bob] at hev
      cases hby : bit y <;> simp only [hby, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      · exact ⟨by omega, hev⟩
      · exact ⟨by omega, hev⟩

/-- Simulating a communication tree $T$ via `T.toInteractiveProtocol` produces `T.reachLabel x y`
on all inputs $(x, y) \in X \times Y$. -/
@[grind =] theorem CommTree.toInteractiveProtocol_run (T : CommTree X Y Z)
    (x : X) (y : Y) :
    T.toInteractiveProtocol.run x y = T.reachLabel x y := by
  have hinv := toInteractiveProtocol_invariant T x y T.depth le_rfl
  dsimp only at hinv
  rcases hinv with ⟨hdep, hev⟩
  rw [InteractiveProtocol.run_eq, out_toInteractiveProtocol, InteractiveProtocol.transcript_eq]
  cases hln : nodeAt T T.depth
      (T.toInteractiveProtocol.partialTranscript x y (2 * T.depth) le_rfl) with
  | leaf label =>
    rw [hln] at hev
    exact hev
  | alice _ _ _ =>
    rw [hln, CommTree.depth_alice] at hdep
    omega
  | bob _ _ _ =>
    rw [hln, CommTree.depth_bob] at hdep
    omega

end InteractiveEquivalence

section Rebalancing

variable {X Y Z : Type*}

/-- Kushilevitz--Nisan centroid extraction on a communication tree $T$ with leaf-count parameter $L$
and fallback leaf label $z_0$, returning `(inA, inB, sub, pruned)` where `sub` is a subtree of
$T$ with $L / 3 < \mathrm{numLeaves}(\mathrm{sub}) \le 2L / 3$ (whenever $2 \le L$ and
$2L < 3\,\mathrm{numLeaves}(T)$) and `pruned` replaces `sub` by a leaf labeled $z_0$. -/
def CommTree.extractCentroid :
    CommTree X Y Z → ℕ → Z →
      (X → Bool) × (Y → Bool) × CommTree X Y Z × CommTree X Y Z
  | .leaf out, _, z₀ => (fun _ ↦ true, fun _ ↦ true, .leaf out, .leaf z₀)
  | .alice bit l r, L, z₀ =>
    if r.numLeaves ≤ l.numLeaves then
      if 3 * l.numLeaves ≤ 2 * L then
        (fun x ↦ !bit x, fun _ ↦ true, l, .alice bit (.leaf z₀) r)
      else
        let res := l.extractCentroid L z₀
        (fun x ↦ !bit x && res.1 x, res.2.1, res.2.2.1, .alice bit res.2.2.2 r)
    else
      if 3 * r.numLeaves ≤ 2 * L then
        (fun x ↦ bit x, fun _ ↦ true, r, .alice bit l (.leaf z₀))
      else
        let res := r.extractCentroid L z₀
        (fun x ↦ bit x && res.1 x, res.2.1, res.2.2.1, .alice bit l res.2.2.2)
  | .bob bit l r, L, z₀ =>
    if r.numLeaves ≤ l.numLeaves then
      if 3 * l.numLeaves ≤ 2 * L then
        (fun _ ↦ true, fun y ↦ !bit y, l, .bob bit (.leaf z₀) r)
      else
        let res := l.extractCentroid L z₀
        (res.1, fun y ↦ !bit y && res.2.1 y, res.2.2.1, .bob bit res.2.2.2 r)
    else
      if 3 * r.numLeaves ≤ 2 * L then
        (fun _ ↦ true, fun y ↦ bit y, r, .bob bit l (.leaf z₀))
      else
        let res := r.extractCentroid L z₀
        (res.1, fun y ↦ bit y && res.2.1 y, res.2.2.1, .bob bit l res.2.2.2)

/-- Definitional unfolding of `CommTree.extractCentroid`. -/
lemma CommTree.extractCentroid_def (T : CommTree X Y Z) (L : ℕ) (z₀ : Z) :
    T.extractCentroid L z₀ =
      match T with
      | .leaf out => (fun _ ↦ true, fun _ ↦ true, .leaf out, .leaf z₀)
      | .alice bit l r =>
        if r.numLeaves ≤ l.numLeaves then
          if 3 * l.numLeaves ≤ 2 * L then
            (fun x ↦ !bit x, fun _ ↦ true, l, .alice bit (.leaf z₀) r)
          else
            let res := l.extractCentroid L z₀
            (fun x ↦ !bit x && res.1 x, res.2.1, res.2.2.1, .alice bit res.2.2.2 r)
        else
          if 3 * r.numLeaves ≤ 2 * L then
            (fun x ↦ bit x, fun _ ↦ true, r, .alice bit l (.leaf z₀))
          else
            let res := r.extractCentroid L z₀
            (fun x ↦ bit x && res.1 x, res.2.1, res.2.2.1, .alice bit l res.2.2.2)
      | .bob bit l r =>
        if r.numLeaves ≤ l.numLeaves then
          if 3 * l.numLeaves ≤ 2 * L then
            (fun _ ↦ true, fun y ↦ !bit y, l, .bob bit (.leaf z₀) r)
          else
            let res := l.extractCentroid L z₀
            (res.1, fun y ↦ !bit y && res.2.1 y, res.2.2.1, .bob bit res.2.2.2 r)
        else
          if 3 * r.numLeaves ≤ 2 * L then
            (fun _ ↦ true, fun y ↦ bit y, r, .bob bit l (.leaf z₀))
          else
            let res := r.extractCentroid L z₀
            (res.1, fun y ↦ bit y && res.2.1 y, res.2.2.1, .bob bit l res.2.2.2) := by
  cases T <;> rfl

/-- Evaluation decomposition of `CommTree.extractCentroid`: on inputs satisfying
`inA x && inB y`, `T` agrees with `sub`, and otherwise `T` agrees with `pruned`. -/
theorem CommTree.reachLabel_extractCentroid (T : CommTree X Y Z) (L : ℕ) (z₀ : Z)
    (x : X) (y : Y) :
    let res := T.extractCentroid L z₀
    T.reachLabel x y =
      if (res.1 x && res.2.1 y) then res.2.2.1.reachLabel x y else res.2.2.2.reachLabel x y := by
  induction T with
  | leaf _ => rfl
  | alice bit l r ihl ihr =>
    dsimp only [CommTree.extractCentroid]
    by_cases hlr : r.numLeaves ≤ l.numLeaves
    · simp only [hlr, ↓reduceIte]
      by_cases h3 : 3 * l.numLeaves ≤ 2 * L
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_alice, Bool.and_true]
        cases bit x <;> rfl
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_alice, Bool.and_assoc]
        rw [ihl]; cases bit x <;> rfl
    · simp only [hlr, ↓reduceIte]
      by_cases h3 : 3 * r.numLeaves ≤ 2 * L
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_alice, Bool.and_true]
        cases bit x <;> rfl
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_alice, Bool.and_assoc]
        rw [ihr]; cases bit x <;> rfl
  | bob bit l r ihl ihr =>
    dsimp only [CommTree.extractCentroid]
    by_cases hlr : r.numLeaves ≤ l.numLeaves
    · simp only [hlr, ↓reduceIte]
      by_cases h3 : 3 * l.numLeaves ≤ 2 * L
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_bob, Bool.true_and]
        cases bit y <;> rfl
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_bob]
        rw [ihl]; cases bit y <;> simp
    · simp only [hlr, ↓reduceIte]
      by_cases h3 : 3 * r.numLeaves ≤ 2 * L
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_bob, Bool.true_and]
        cases bit y <;> rfl
      · simp only [h3, ↓reduceIte, CommTree.reachLabel_bob]
        rw [ihr]; cases bit y <;> simp

/-- Leaf-count conservation for `CommTree.extractCentroid`: replacing `sub` by a single leaf
in `pruned` yields `pruned.numLeaves + sub.numLeaves = T.numLeaves + 1`. -/
theorem CommTree.numLeaves_extractCentroid (T : CommTree X Y Z) (L : ℕ) (z₀ : Z) :
    let res := T.extractCentroid L z₀
    res.2.2.2.numLeaves + res.2.2.1.numLeaves = T.numLeaves + 1 := by
  induction T with
  | leaf _ => rfl
  | alice _ l r ihl ihr =>
    dsimp only [CommTree.extractCentroid]
    split_ifs <;> dsimp only <;>
      simp only [CommTree.numLeaves_alice, CommTree.numLeaves_leaf] at * <;> omega
  | bob _ l r ihl ihr =>
    dsimp only [CommTree.extractCentroid]
    split_ifs <;> dsimp only <;>
      simp only [CommTree.numLeaves_bob, CommTree.numLeaves_leaf] at * <;> omega

/-- Centroid size bounds for `CommTree.extractCentroid`: whenever $2 \le L$ and
$2L < 3\,\mathrm{numLeaves}(T)$, the extracted subtree satisfies
$3\,\mathrm{numLeaves}(\mathrm{sub}) \le 2L < 6\,\mathrm{numLeaves}(\mathrm{sub})$. -/
theorem CommTree.extractCentroid_numLeaves_bounds (T : CommTree X Y Z) {L : ℕ}
    (hL : 2 ≤ L) (hT : 2 * L < 3 * T.numLeaves) (z₀ : Z) :
    let res := T.extractCentroid L z₀
    3 * res.2.2.1.numLeaves ≤ 2 * L ∧ 2 * L < 6 * res.2.2.1.numLeaves := by
  induction T with
  | leaf _ =>
    simp only [CommTree.numLeaves_leaf] at hT
    omega
  | alice _ l r ihl ihr =>
    simp only [CommTree.numLeaves_alice] at hT
    dsimp only [CommTree.extractCentroid]
    split_ifs with hlr h3 h3 <;> dsimp only
    · exact ⟨h3, by omega⟩
    · exact ihl (by omega)
    · exact ⟨h3, by omega⟩
    · exact ihr (by omega)
  | bob _ l r ihl ihr =>
    simp only [CommTree.numLeaves_bob] at hT
    dsimp only [CommTree.extractCentroid]
    split_ifs with hlr h3 h3 <;> dsimp only
    · exact ⟨h3, by omega⟩
    · exact ihl (by omega)
    · exact ⟨h3, by omega⟩
    · exact ihr (by omega)

/-- For any tree $T$ with at least $4$ leaves, extracting a centroid at $L = \mathrm{numLeaves}(T)$
reduces the leaf counts of both `sub` and `pruned` by at least a factor of $4/5$. -/
theorem CommTree.extractCentroid_numLeaves_le_of_four_le (T : CommTree X Y Z) (z₀ : Z)
    (h4 : 4 ≤ T.numLeaves) :
    let res := T.extractCentroid T.numLeaves z₀
    5 * res.2.2.1.numLeaves ≤ 4 * T.numLeaves ∧
      5 * res.2.2.2.numLeaves ≤ 4 * T.numLeaves ∧
      res.2.2.1.numLeaves < T.numLeaves ∧
      res.2.2.2.numLeaves < T.numLeaves := by
  have hb := T.extractCentroid_numLeaves_bounds (by omega : 2 ≤ T.numLeaves) (by omega) z₀
  have hsum := T.numLeaves_extractCentroid T.numLeaves z₀
  have hpos_sub := (T.extractCentroid T.numLeaves z₀).2.2.1.one_le_numLeaves
  have hpos_pruned := (T.extractCentroid T.numLeaves z₀).2.2.2.one_le_numLeaves
  dsimp only at hb hsum ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Kushilevitz--Nisan balanced communication tree: whenever $4 \le \mathrm{numLeaves}(T)$,
extracts a centroid rectangle `(inA, inB, sub, pruned)` and branches on `inA x` and `inB y` before
recursively rebalancing `pruned` and `sub`. -/
def CommTree.rebalance (T : CommTree X Y Z) : CommTree X Y Z :=
  if T.numLeaves ≤ 3 then
    T
  else
    let res := T.extractCentroid T.numLeaves T.defaultOut
    .alice res.1 (rebalance res.2.2.2)
      (.bob res.2.1 (rebalance res.2.2.2) (rebalance res.2.2.1))
termination_by T.numLeaves
decreasing_by
  · exact (extractCentroid_numLeaves_le_of_four_le T T.defaultOut (by omega)).2.2.2
  · exact (extractCentroid_numLeaves_le_of_four_le T T.defaultOut (by omega)).2.2.1

/-- Definitional unfolding of `CommTree.rebalance`. -/
lemma CommTree.rebalance_def (T : CommTree X Y Z) :
    T.rebalance =
      if T.numLeaves ≤ 3 then
        T
      else
        let res := T.extractCentroid T.numLeaves T.defaultOut
        .alice res.1 res.2.2.2.rebalance
          (.bob res.2.1 res.2.2.2.rebalance res.2.2.1.rebalance) := by
  rw [CommTree.rebalance]

/-- Kushilevitz--Nisan rebalancing preserves communication tree evaluation on all inputs
`(x, y)`. -/
@[simp, grind =] theorem CommTree.rebalance_reachLabel (T : CommTree X Y Z) (x : X) (y : Y) :
    T.rebalance.reachLabel x y = T.reachLabel x y := by
  rw [CommTree.rebalance_def]
  split_ifs with h
  · rfl
  · set res := T.extractCentroid T.numLeaves T.defaultOut
    have h4 : 4 ≤ T.numLeaves := by omega
    have hpruned : res.2.2.2.numLeaves < T.numLeaves :=
      (extractCentroid_numLeaves_le_of_four_le T T.defaultOut h4).2.2.2
    have hsub : res.2.2.1.numLeaves < T.numLeaves :=
      (extractCentroid_numLeaves_le_of_four_le T T.defaultOut h4).2.2.1
    rw [CommTree.reachLabel_alice, CommTree.reachLabel_bob,
      rebalance_reachLabel res.2.2.2 x y, rebalance_reachLabel res.2.2.1 x y,
      reachLabel_extractCentroid T T.numLeaves T.defaultOut x y]
    cases res.1 x <;> cases res.2.1 y <;> rfl
termination_by T.numLeaves

private def leafPotential (n : ℕ) : ℕ :=
  let k := Nat.log 2 n
  let p := 2 ^ k
  4 * k + if 4 * n < 5 * p then 0
    else if 16 * n < 25 * p then 1
    else if 64 * n < 125 * p then 2
    else 3

private lemma leafPotential_le (n : ℕ) : leafPotential n ≤ 4 * Nat.log 2 n + 3 := by
  dsimp only [leafPotential]
  split_ifs <;> omega

private lemma sixteen_le_two_mul_leafPotential {n : ℕ} (hn : 4 ≤ n) :
    16 ≤ 2 * leafPotential n := by
  have hlog : 2 ≤ Nat.log 2 n := by
    have hpow : 2 ^ 2 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hpow
  dsimp only [leafPotential]
  omega

private lemma leafPotential_step {m n : ℕ} (hm : 1 ≤ m) (hmn : 5 * m ≤ 4 * n) :
    leafPotential m + 1 ≤ leafPotential n := by
  have hle : m ≤ n := by omega
  have hlog_le : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hle
  by_cases hlt : Nat.log 2 m < Nat.log 2 n
  · dsimp only [leafPotential]
    split_ifs <;> omega
  · have heq : Nat.log 2 m = Nat.log 2 n := Nat.le_antisymm hlog_le (Nat.not_lt.mp hlt)
    have hp_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ'] at hn_lt
    dsimp only [leafPotential]
    rw [← heq] at hn_lt ⊢
    split_ifs <;> omega

private lemma rebalance_depth_aux (T : CommTree X Y Z) :
    T.rebalance.depth + 6 ≤ max 8 (2 * leafPotential T.numLeaves) := by
  rw [CommTree.rebalance_def]
  split_ifs with h
  · have hd := T.depth_le_two_of_numLeaves_le_three h
    exact le_trans (by omega) (le_max_left _ _)
  · set res := T.extractCentroid T.numLeaves T.defaultOut
    have h4 : 4 ≤ T.numLeaves := by omega
    have hspec := CommTree.extractCentroid_numLeaves_le_of_four_le T T.defaultOut h4
    have hpruned_lt : res.2.2.2.numLeaves < T.numLeaves := hspec.2.2.2
    have hsub_lt : res.2.2.1.numLeaves < T.numLeaves := hspec.2.2.1
    have ih_pruned := rebalance_depth_aux res.2.2.2
    have ih_sub := rebalance_depth_aux res.2.2.1
    have hpot_pruned : leafPotential res.2.2.2.numLeaves + 1 ≤ leafPotential T.numLeaves :=
      leafPotential_step res.2.2.2.one_le_numLeaves hspec.2.1
    have hpot_sub : leafPotential res.2.2.1.numLeaves + 1 ≤ leafPotential T.numLeaves :=
      leafPotential_step res.2.2.1.one_le_numLeaves hspec.1
    have hpot_T : 16 ≤ 2 * leafPotential T.numLeaves := sixteen_le_two_mul_leafPotential h4
    rw [CommTree.depth_alice, CommTree.depth_bob,
      max_eq_right (by omega : 8 ≤ 2 * leafPotential T.numLeaves)]
    have h1 : res.2.2.2.rebalance.depth + 8 ≤ 2 * leafPotential T.numLeaves := by
      rcases le_max_iff.mp ih_pruned with hle8 | hlepot <;> omega
    have h2 : res.2.2.1.rebalance.depth + 8 ≤ 2 * leafPotential T.numLeaves := by
      rcases le_max_iff.mp ih_sub with hle8 | hlepot <;> omega
    omega
termination_by T.numLeaves

/-- **Kushilevitz--Nisan Protocol Tree Rebalancing Theorem**: any deterministic binary
communication tree $T$ can be rebalanced into an equivalent communication tree of depth at most
$8 \lfloor \log_2 \mathrm{numLeaves}(T) \rfloor + 2$. -/
theorem CommTree.rebalance_depth_le (T : CommTree X Y Z) :
    T.rebalance.depth ≤ 8 * Nat.log 2 T.numLeaves + 2 := by
  have hbound := rebalance_depth_aux T
  have hpot := leafPotential_le T.numLeaves
  have hmax : max 8 (2 * leafPotential T.numLeaves) ≤ (8 * Nat.log 2 T.numLeaves + 2) + 6 := by
    apply max_le <;> omega
  omega

/-- Every deterministic binary communication tree $T$ is computed by a round-oblivious interactive
blackboard protocol of $2 (8 \lfloor \log_2 \mathrm{numLeaves}(T) \rfloor + 2)$ rounds. -/
theorem CommTree.exists_interactiveProtocol_rebalance (T : CommTree X Y Z) :
    ∃ P : InteractiveProtocol X Y Z (2 * (8 * Nat.log 2 T.numLeaves + 2)),
      ∀ x y, P.run x y = T.reachLabel x y := by
  have hc : 2 * T.rebalance.depth ≤ 2 * (8 * Nat.log 2 T.numLeaves + 2) :=
    Nat.mul_le_mul_left 2 T.rebalance_depth_le
  refine ⟨T.rebalance.toInteractiveProtocol.pad hc, fun x y ↦ ?_⟩
  rw [InteractiveProtocol.pad_run, CommTree.toInteractiveProtocol_run,
    CommTree.rebalance_reachLabel]

end Rebalancing

section Witnesses

private def linearChainTree : (n : ℕ) → CommTree (Fin n → Bool) Unit Bool
  | 0 => .leaf false
  | n + 1 => .alice (fun x ↦ x 0) ((linearChainTree n).restrict Fin.tail id) (.leaf true)

private lemma linearChainTree_numLeaves (n : ℕ) : (linearChainTree n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [linearChainTree, CommTree.numLeaves_restrict, ih]

private lemma linearChainTree_depth (n : ℕ) : (linearChainTree n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linearChainTree, CommTree.depth_alice, CommTree.depth_restrict,
      CommTree.depth_leaf, ih]
    omega

/-- Non-vacuity and sharpness witness: for every $n \in \mathbb{N}$, there exists a linear-chain
communication tree $T$ on $(\mathrm{Fin}\,n \to \mathrm{Bool}) \times \mathrm{Unit}$ with $n + 1$
leaves and depth $n$ whose rebalanced tree `T.rebalance` has depth at most
$8 \lfloor \log_2(n + 1) \rfloor + 2$ while preserving `reachLabel` on all inputs. -/
theorem exists_commTree_rebalance_witness (n : ℕ) :
    ∃ T : CommTree (Fin n → Bool) Unit Bool,
      T.numLeaves = n + 1 ∧
      T.depth = n ∧
      T.rebalance.depth ≤ 8 * Nat.log 2 (n + 1) + 2 ∧
      ∀ x y, T.rebalance.reachLabel x y = T.reachLabel x y :=
  ⟨linearChainTree n, linearChainTree_numLeaves n, linearChainTree_depth n,
    by simpa [linearChainTree_numLeaves n] using (linearChainTree n).rebalance_depth_le,
    (linearChainTree n).rebalance_reachLabel⟩

end Witnesses

end CommunicationComplexity
