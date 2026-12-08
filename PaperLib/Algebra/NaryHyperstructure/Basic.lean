module

public import PaperLib.Algebra.NaryHyperstructure.Defs

/-!
# Morphisms, Bijection Transport, and `(m, n)`-Hypermodules

Building on the `(m, n)`-ary hyperoperations and commutative Krasner `(m, n)`-hyperrings in
`PaperLib.Algebra.NaryHyperstructure.Defs`, this module develops bundled morphisms,
isomorphisms, bijection transport, and `(m, n)`-hypermodules:

1. **Unital good homomorphisms (`NaryHyper.KrasnerMnHom`)**: bundled maps preserving `0`, `1`,
   `haddN` (as exact image equality), and `nmul`, with `FunLike`, `@[ext]`, identity,
   composition, setwise compatibility (`image_haddNSet`, `image_nmulSet`), automatic negation
   preservation (`map_neg`), preservation of `nmulBin`, `nmulPow`, and `iterNmul`, and the kernel
   injectivity criterion (`injective_iff_ker_eq_zero`).
2. **Isomorphisms and bijection transport (`NaryHyper.KrasnerMnEquiv`,
   `Equiv.commKrasnerMnHyperring`)**: bundled equivalences extending `G₁ ≃ G₂` with `EquivLike`,
   `refl`, `symm`, `trans`, derived-operation preservation, pushforward of
   `NaryHyper.CommKrasnerMnHyperring` along any bijection `e : G ≃ G'`, and the induced
   isomorphism `Equiv.krasnerMnEquiv`.
3. **`(m, n)`-hypermodules (`NaryHyper.NaryHypermodule`)**: canonical `m`-ary hypergroups `M`
   equipped with a nonempty, doubly distributive, `nmul`-associative, zero-absorbing external
   `(n - 1)`-ary hyperaction `smulN : (Fin (n - 1) → G) → M → Set M`, setwise hyperactions
   `smulSetN` and `smulBinSet`, derived binary hyperaction `smulBin` with mixed associativity
   (`smulBin_nmulBin_assoc`) and iteration/nilpotency collapse (`smulBinSet_nmulBin_iterate`,
   `eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero`), unitality (`NaryHypermodule.IsUnital`),
   and the regular hypermodule `NaryHypermodule.self`.

## Main declarations
- `NaryHyper.KrasnerMnHom`, `NaryHyper.KrasnerMnHom.id`, `NaryHyper.KrasnerMnHom.comp`,
  `NaryHyper.KrasnerMnHom.map_neg`, `NaryHyper.KrasnerMnHom.image_haddNSet`,
  `NaryHyper.KrasnerMnHom.map_nmulBin`, `NaryHyper.KrasnerMnHom.map_nmulPow`,
  `NaryHyper.KrasnerMnHom.map_iterNmul`, `NaryHyper.KrasnerMnHom.image_nmulBinSet`,
  `NaryHyper.KrasnerMnHom.image_nmulBinSetPow`, `NaryHyper.KrasnerMnHom.injective_iff_ker_eq_zero`,
  `NaryHyper.KrasnerMnHom.surjective_exists`, `NaryHyper.KrasnerMnHom.mem_haddN_map_iff`
- `NaryHyper.KrasnerMnEquiv`, `NaryHyper.KrasnerMnEquiv.toKrasnerMnHom`,
  `NaryHyper.KrasnerMnEquiv.refl`, `NaryHyper.KrasnerMnEquiv.symm`,
  `NaryHyper.KrasnerMnEquiv.trans`
- `Equiv.naryHyperAdd`, `Equiv.canonicalNaryHypergroup`, `Equiv.naryMul`, `Equiv.narySemigroup`,
  `Equiv.commKrasnerMnHyperring`, `Equiv.krasnerMnEquiv`
- `NaryHyper.CommKrasnerMnHyperring.nmulBinSet`, `NaryHyper.CommKrasnerMnHyperring.nmulBinSetPow`
- `NaryHyper.NaryHypermodule`, `NaryHyper.NaryHypermodule.smulSetN`,
  `NaryHyper.NaryHypermodule.smulBin`, `NaryHyper.NaryHypermodule.smulBinSet`,
  `NaryHyper.NaryHypermodule.smulBin_nmulBin_assoc`, `NaryHyper.NaryHypermodule.smulBinSet_assoc`,
  `NaryHyper.NaryHypermodule.smulBin_zero_left`,
  `NaryHyper.NaryHypermodule.smulBinSet_zero_left`,
  `NaryHyper.NaryHypermodule.smulBinSet_nmulBin_iterate`,
  `NaryHyper.NaryHypermodule.eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero`,
  `NaryHyper.NaryHypermodule.IsUnital`, `NaryHyper.NaryHypermodule.smulN_perm`,
  `NaryHyper.NaryHypermodule.self`, `NaryHyper.NaryHypermodule.self_smulBin_eq`
-/

@[expose] public section

namespace NaryHyper

/-! ### Section 1: Unital Good Homomorphisms (`KrasnerMnHom`) -/

/-- Bundled unital good homomorphism of Krasner `(m, n)`-hyperrings: preserves `0` and `1`,
satisfies the exact image law `ψ '' haddN v = haddN (ψ ∘ v)`, and preserves `nmul`. -/
@[ext] structure KrasnerMnHom (G₁ G₂ : Type*) (m n : ℕ)
    [NaryHyperAdd G₁ m] [Zero G₁] [One G₁] [NaryMul G₁ n]
    [NaryHyperAdd G₂ m] [Zero G₂] [One G₂] [NaryMul G₂ n] where
  /-- Underlying function of a unital good Krasner `(m, n)`-hyperring homomorphism. -/
  toFun : G₁ → G₂
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the scalar multiplicative identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Exact setwise preservation `ψ '' haddN v = haddN (ψ ∘ v)`. -/
  image_haddN' : ∀ v : Fin m → G₁,
    toFun '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (toFun ∘ v)
  /-- Preservation of `n`-ary multiplication `ψ (nmul v) = nmul (ψ ∘ v)`. -/
  map_nmul' : ∀ v : Fin n → G₁, toFun (NaryMul.nmul v) = NaryMul.nmul (toFun ∘ v)

namespace KrasnerMnHom

/-- Identity unital good Krasner `(m, n)`-hyperring homomorphism on `G`. -/
protected def id (G : Type*) (m n : ℕ) [NaryHyperAdd G m] [Zero G] [One G] [NaryMul G n] :
    KrasnerMnHom G G m n where
  toFun := id
  map_zero' := rfl
  map_one' := rfl
  image_haddN' _ := by simp
  map_nmul' _ := rfl

section Basic
variable {G₁ G₂ G₃ : Type*} {m n : ℕ}
  [NaryHyperAdd G₁ m] [Zero G₁] [One G₁] [NaryMul G₁ n]
  [NaryHyperAdd G₂ m] [Zero G₂] [One G₂] [NaryMul G₂ n]
  [NaryHyperAdd G₃ m] [Zero G₃] [One G₃] [NaryMul G₃ n]

/-- `FunLike` coercion for `KrasnerMnHom`. -/
instance instFunLike : FunLike (KrasnerMnHom G₁ G₂ m n) G₁ G₂ where
  coe ψ := ψ.toFun
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; congr

/-- A unital good Krasner `(m, n)`-hyperring homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (ψ : KrasnerMnHom G₁ G₂ m n) : ψ 0 = 0 := ψ.map_zero'

/-- A unital good Krasner `(m, n)`-hyperring homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (ψ : KrasnerMnHom G₁ G₂ m n) : ψ 1 = 1 := ψ.map_one'

/-- Evaluation of the identity homomorphism `KrasnerMnHom.id`. -/
@[simp, grind =] theorem id_apply (x : G₁) : KrasnerMnHom.id G₁ m n x = x := rfl

/-- Exact setwise preservation `ψ '' haddN v = haddN (ψ ∘ v)` for `KrasnerMnHom`. -/
@[simp, grind =] theorem image_haddN (ψ : KrasnerMnHom G₁ G₂ m n) (v : Fin m → G₁) :
    ψ '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (ψ ∘ v) := ψ.image_haddN' v

/-- Preservation of `n`-ary multiplication `ψ (nmul v) = nmul (ψ ∘ v)` for `KrasnerMnHom`. -/
@[simp, grind =] theorem map_nmul (ψ : KrasnerMnHom G₁ G₂ m n) (v : Fin n → G₁) :
    ψ (NaryMul.nmul v) = NaryMul.nmul (ψ ∘ v) := ψ.map_nmul' v

/-- Elementwise forward membership compatibility `z ∈ haddN v → ψ z ∈ haddN (ψ ∘ v)`. -/
theorem mem_haddN_map (ψ : KrasnerMnHom G₁ G₂ m n) {v : Fin m → G₁} {z : G₁}
    (hz : z ∈ NaryHyperAdd.haddN v) : ψ z ∈ NaryHyperAdd.haddN (ψ ∘ v) :=
  ψ.image_haddN v ▸ ⟨z, hz, rfl⟩

/-- Membership characterization for `haddN (ψ ∘ v)`: elements of `haddN (ψ ∘ v)` are precisely
images under `ψ` of elements of `haddN v`. -/
theorem mem_haddN_map_iff (ψ : KrasnerMnHom G₁ G₂ m n) {v : Fin m → G₁} {y : G₂} :
    y ∈ NaryHyperAdd.haddN (ψ ∘ v) ↔ ∃ z ∈ NaryHyperAdd.haddN v, ψ z = y := by
  rw [← ψ.image_haddN v, Set.mem_image]

/-- Lifting a tuple of elements across a surjective `KrasnerMnHom`. -/
theorem surjective_exists (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ) {k : ℕ}
    (w : Fin k → G₂) : ∃ v : Fin k → G₁, ψ ∘ v = w := by
  classical
  exact ⟨fun i ↦ Classical.choose (hψ (w i)), funext fun i ↦ Classical.choose_spec (hψ (w i))⟩

/-- A `KrasnerMnHom` commutes with setwise `m`-ary hyperaddition `haddNSet`. -/
theorem image_haddNSet (ψ : KrasnerMnHom G₁ G₂ m n) (S : Fin m → Set G₁) :
    ψ '' haddNSet S = haddNSet (fun j ↦ ψ '' S j) := by
  ext y; simp only [Set.mem_image, mem_haddNSet_iff]; constructor
  · rintro ⟨z, ⟨v, hv, hzv⟩, rfl⟩
    exact ⟨ψ ∘ v, fun j ↦ ⟨v j, hv j, rfl⟩, ψ.mem_haddN_map hzv⟩
  · rintro ⟨w, hw, hyw⟩
    choose v hv hvw using hw
    have hwv : ψ ∘ v = w := funext hvw
    rw [← hwv, ψ.mem_haddN_map_iff] at hyw
    rcases hyw with ⟨z, hzv, hzy⟩
    exact ⟨z, ⟨v, hv, hzv⟩, hzy⟩

/-- A `KrasnerMnHom` commutes with setwise `n`-ary multiplication `nmulSet`. -/
theorem image_nmulSet (ψ : KrasnerMnHom G₁ G₂ m n) (S : Fin n → Set G₁) :
    ψ '' nmulSet S = nmulSet (fun j ↦ ψ '' S j) := by
  ext y; simp only [Set.mem_image, mem_nmulSet_iff]; constructor
  · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨ψ ∘ v, fun j ↦ ⟨v j, hv j, rfl⟩, (ψ.map_nmul v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    choose v hv hvw using hw
    have hwv : ψ ∘ v = w := funext hvw
    exact ⟨NaryMul.nmul v, ⟨v, hv, rfl⟩, by rw [ψ.map_nmul, hwv]⟩

/-- Composition of unital good Krasner `(m, n)`-hyperring homomorphisms. -/
protected def comp (ψ₂ : KrasnerMnHom G₂ G₃ m n) (ψ₁ : KrasnerMnHom G₁ G₂ m n) :
    KrasnerMnHom G₁ G₃ m n where
  toFun := ψ₂ ∘ ψ₁
  map_zero' := by simp
  map_one' := by simp
  image_haddN' v := by rw [Set.image_comp, ψ₁.image_haddN, ψ₂.image_haddN]; rfl
  map_nmul' v := by
    change ψ₂ (ψ₁ (NaryMul.nmul v)) = NaryMul.nmul (ψ₂ ∘ ψ₁ ∘ v)
    rw [ψ₁.map_nmul, ψ₂.map_nmul]

/-- Evaluation of a composite `KrasnerMnHom`. -/
@[simp, grind =] theorem comp_apply (ψ₂ : KrasnerMnHom G₂ G₃ m n) (ψ₁ : KrasnerMnHom G₁ G₂ m n)
    (x : G₁) : ψ₂.comp ψ₁ x = ψ₂ (ψ₁ x) := rfl

/-- Composition with `KrasnerMnHom.id` on the left is the identity. -/
@[simp] theorem id_comp (ψ : KrasnerMnHom G₁ G₂ m n) : (KrasnerMnHom.id G₂ m n).comp ψ = ψ :=
  by ext; rfl

/-- Composition with `KrasnerMnHom.id` on the right is the identity. -/
@[simp] theorem comp_id (ψ : KrasnerMnHom G₁ G₂ m n) : ψ.comp (KrasnerMnHom.id G₁ m n) = ψ :=
  by ext; rfl

/-- Preservation of the derived binary multiplication `nmulBin` under `KrasnerMnHom`. -/
@[simp, grind =] theorem map_nmulBin (ψ : KrasnerMnHom G₁ G₂ m n) (x y : G₁) :
    ψ (CommKrasnerMnHyperring.nmulBin (n := n) x y) =
      CommKrasnerMnHyperring.nmulBin (n := n) (ψ x) (ψ y) := by
  rw [CommKrasnerMnHyperring.nmulBin_def, CommKrasnerMnHyperring.nmulBin_def,
    ψ.map_nmul, NaryHyper.comp_pairPad, ψ.map_one]

/-- Preservation of the binary-iterated `n`-ary power `nmulPow` under `KrasnerMnHom`. -/
@[simp, grind =] theorem map_nmulPow (ψ : KrasnerMnHom G₁ G₂ m n) (x : G₁) (r : ℕ) :
    ψ (CommKrasnerMnHyperring.nmulPow (n := n) x r) =
      CommKrasnerMnHyperring.nmulPow (n := n) (ψ x) r := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih]

/-- Preservation of the `l`-fold iterated `n`-ary product `iterNmul` under `KrasnerMnHom`. -/
@[simp, grind =] theorem map_iterNmul (ψ : KrasnerMnHom G₁ G₂ m n) (l : ℕ)
    (v : Fin (l * (n - 1) + 1) → G₁) :
    ψ (CommKrasnerMnHyperring.iterNmul (n := n) l v) =
      CommKrasnerMnHyperring.iterNmul (n := n) l (ψ ∘ v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [CommKrasnerMnHyperring.iterNmul_succ, CommKrasnerMnHyperring.iterNmul_succ, ψ.map_nmul]
    congr 1; ext j; simp only [Function.comp_apply]
    split_ifs
    · exact ih _
    · rfl

end Basic

section CanonicalHypergroup
variable {G₁ G₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup G₁ m] [One G₁] [NaryMul G₁ n]
  [CanonicalNaryHypergroup G₂ m] [One G₂] [NaryMul G₂ n]

/-- Every `KrasnerMnHom` between canonical `m`-ary hypergroup carriers automatically preserves
negation. -/
@[simp, grind =] theorem map_neg (ψ : KrasnerMnHom G₁ G₂ m n) (x : G₁) : ψ (-x) = -ψ x := by
  have h0 : ψ 0 ∈ NaryHyperAdd.haddN (ψ ∘ NaryHyper.pairPad (n := m) 0 x (-x)) :=
    ψ.mem_haddN_map (CanonicalNaryHypergroup.zero_mem_haddN_neg x)
  rwa [ψ.map_zero, NaryHyper.comp_pairPad, ψ.map_zero,
    CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff] at h0

/-- A good homomorphism `KrasnerMnHom` between canonical `m`-ary hypergroup carriers is injective
if and only if its kernel `{x | ψ x = 0}` is `{0}`. -/
theorem injective_iff_ker_eq_zero (ψ : KrasnerMnHom G₁ G₂ m n) :
    Function.Injective ψ ↔ ∀ x : G₁, ψ x = 0 → x = 0 := by
  refine ⟨fun hinj x hx ↦ hinj (hx.trans ψ.map_zero.symm), fun hker x y hxy ↦ ?_⟩
  have h0 : (0 : G₂) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (ψ x) (-ψ y)) := by
    rw [hxy]; exact CanonicalNaryHypergroup.zero_mem_haddN_neg (ψ y)
  have hpad : NaryHyper.pairPad (n := m) (0 : G₂) (ψ x) (-ψ y) =
      ψ ∘ NaryHyper.pairPad (n := m) 0 x (-y) := by
    rw [NaryHyper.comp_pairPad, ψ.map_zero, ψ.map_neg]
  rw [hpad, ψ.mem_haddN_map_iff] at h0
  rcases h0 with ⟨z, hz, hzx⟩
  rw [hker z hzx, CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff] at hz
  have hneg := congrArg Neg.neg hz
  rwa [CanonicalNaryHypergroup.neg_neg, CanonicalNaryHypergroup.neg_neg, eq_comm] at hneg

end CanonicalHypergroup
end KrasnerMnHom

/-! ### Section 2: Isomorphisms (`KrasnerMnEquiv`) and Bijection Transport -/

/-- Bundled isomorphism of unital Krasner `(m, n)`-hyperrings: a bijection `G₁ ≃ G₂` preserving
`0`, `1`, `haddN` (as set equality), and `nmul`. -/
@[ext] structure KrasnerMnEquiv (G₁ G₂ : Type*) (m n : ℕ)
    [NaryHyperAdd G₁ m] [Zero G₁] [One G₁] [NaryMul G₁ n]
    [NaryHyperAdd G₂ m] [Zero G₂] [One G₂] [NaryMul G₂ n]
    extends G₁ ≃ G₂ where
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the scalar multiplicative identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Exact setwise preservation `e '' haddN v = haddN (e ∘ v)`. -/
  image_haddN' : ∀ v : Fin m → G₁,
    toFun '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (toFun ∘ v)
  /-- Preservation of `n`-ary multiplication `e (nmul v) = nmul (e ∘ v)`. -/
  map_nmul' : ∀ v : Fin n → G₁, toFun (NaryMul.nmul v) = NaryMul.nmul (toFun ∘ v)

namespace KrasnerMnEquiv

/-- Identity Krasner `(m, n)`-hyperring isomorphism on `G`. -/
protected def refl (G : Type*) (m n : ℕ) [NaryHyperAdd G m] [Zero G] [One G] [NaryMul G n] :
    KrasnerMnEquiv G G m n :=
  ⟨Equiv.refl G, rfl, rfl, fun _ ↦ by simp, fun _ ↦ rfl⟩

section Basic
variable {G₁ G₂ G₃ : Type*} {m n : ℕ}
  [NaryHyperAdd G₁ m] [Zero G₁] [One G₁] [NaryMul G₁ n]
  [NaryHyperAdd G₂ m] [Zero G₂] [One G₂] [NaryMul G₂ n]
  [NaryHyperAdd G₃ m] [Zero G₃] [One G₃] [NaryMul G₃ n]

/-- `EquivLike` instance on `KrasnerMnEquiv`. -/
instance instEquivLike : EquivLike (KrasnerMnEquiv G₁ G₂ m n) G₁ G₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ _ _ _ =>
    cases e₂ with | mk e₂ _ _ _ _ =>
    congr; exact Equiv.ext (congrFun h₁)

/-- Underlying unital good homomorphism of a `KrasnerMnEquiv`. -/
def toKrasnerMnHom (e : KrasnerMnEquiv G₁ G₂ m n) : KrasnerMnHom G₁ G₂ m n :=
  ⟨e, e.map_zero', e.map_one', e.image_haddN', e.map_nmul'⟩

/-- Coercion of `toEquiv` agrees with the underlying function. -/
@[simp, grind =] theorem coe_toEquiv (e : KrasnerMnEquiv G₁ G₂ m n) : ⇑e.toEquiv = e := rfl

/-- Coercion of `toKrasnerMnHom` agrees with the underlying function. -/
@[simp, grind =] theorem coe_toKrasnerMnHom (e : KrasnerMnEquiv G₁ G₂ m n) :
    ⇑e.toKrasnerMnHom = e := rfl

/-- A Krasner `(m, n)`-hyperring isomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (e : KrasnerMnEquiv G₁ G₂ m n) : e 0 = 0 := e.map_zero'

/-- A Krasner `(m, n)`-hyperring isomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (e : KrasnerMnEquiv G₁ G₂ m n) : e 1 = 1 := e.map_one'

/-- Evaluation of the identity isomorphism `KrasnerMnEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : G₁) : KrasnerMnEquiv.refl G₁ m n x = x := rfl

/-- Exact setwise preservation `e '' haddN v = haddN (e ∘ v)` for `KrasnerMnEquiv`. -/
@[simp, grind =] theorem image_haddN (e : KrasnerMnEquiv G₁ G₂ m n) (v : Fin m → G₁) :
    e '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (e ∘ v) := e.image_haddN' v

/-- Preservation of `n`-ary multiplication `e (nmul v) = nmul (e ∘ v)` for `KrasnerMnEquiv`. -/
@[simp, grind =] theorem map_nmul (e : KrasnerMnEquiv G₁ G₂ m n) (v : Fin n → G₁) :
    e (NaryMul.nmul v) = NaryMul.nmul (e ∘ v) := e.map_nmul' v

/-- A `KrasnerMnEquiv` commutes with setwise `m`-ary hyperaddition `haddNSet`. -/
theorem image_haddNSet (e : KrasnerMnEquiv G₁ G₂ m n) (S : Fin m → Set G₁) :
    e '' haddNSet S = haddNSet (fun j ↦ e '' S j) :=
  e.toKrasnerMnHom.image_haddNSet S

/-- A `KrasnerMnEquiv` commutes with setwise `n`-ary multiplication `nmulSet`. -/
theorem image_nmulSet (e : KrasnerMnEquiv G₁ G₂ m n) (S : Fin n → Set G₁) :
    e '' nmulSet S = nmulSet (fun j ↦ e '' S j) :=
  e.toKrasnerMnHom.image_nmulSet S

/-- Inverse Krasner `(m, n)`-hyperring isomorphism `G₂ ≃ G₁`. -/
protected def symm (e : KrasnerMnEquiv G₁ G₂ m n) : KrasnerMnEquiv G₂ G₁ m n where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.symm_apply_eq.mpr e.map_zero.symm
  map_one' := e.toEquiv.symm_apply_eq.mpr e.map_one.symm
  image_haddN' v' := by
    have himg : NaryHyperAdd.haddN v' =
        ⇑e '' NaryHyperAdd.haddN (⇑e.toEquiv.symm ∘ v') := by
      rw [e.image_haddN]; congr 1; ext i; exact (e.toEquiv.apply_symm_apply _).symm
    change ⇑e.toEquiv.symm '' NaryHyperAdd.haddN v' =
      NaryHyperAdd.haddN (⇑e.toEquiv.symm ∘ v')
    rw [himg, ← coe_toEquiv]; exact e.toEquiv.symm_image_image _
  map_nmul' v' := by
    apply EquivLike.injective e
    have hcomp : ⇑e ∘ (⇑e.toEquiv.symm ∘ v') = v' := funext fun i ↦ e.toEquiv.apply_symm_apply _
    change e (e.toEquiv.symm (NaryMul.nmul v')) =
      e (NaryMul.nmul (⇑e.toEquiv.symm ∘ v'))
    rw [e.map_nmul, hcomp, ← coe_toEquiv, e.toEquiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e x) = x` for `KrasnerMnEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : KrasnerMnEquiv G₁ G₂ m n) (x : G₁) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y` for `KrasnerMnEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : KrasnerMnEquiv G₁ G₂ m n) (y : G₂) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Transitive composition of Krasner `(m, n)`-hyperring isomorphisms. -/
protected def trans (e₁ : KrasnerMnEquiv G₁ G₂ m n) (e₂ : KrasnerMnEquiv G₂ G₃ m n) :
    KrasnerMnEquiv G₁ G₃ m n where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero' := by change e₂ (e₁ 0) = 0; simp
  map_one' := by change e₂ (e₁ 1) = 1; simp
  image_haddN' v := by
    change (e₂ ∘ e₁) '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (e₂ ∘ e₁ ∘ v)
    rw [Set.image_comp, e₁.image_haddN, e₂.image_haddN]
  map_nmul' v := by
    change e₂ (e₁ (NaryMul.nmul v)) = NaryMul.nmul (e₂ ∘ e₁ ∘ v)
    rw [e₁.map_nmul, e₂.map_nmul]

/-- Evaluation of a transitive composition of Krasner `(m, n)`-hyperring isomorphisms. -/
@[simp, grind =] theorem trans_apply (e₁ : KrasnerMnEquiv G₁ G₂ m n)
    (e₂ : KrasnerMnEquiv G₂ G₃ m n) (x : G₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Preservation of `nmulBin` under `KrasnerMnEquiv`. -/
@[simp, grind =] theorem map_nmulBin (e : KrasnerMnEquiv G₁ G₂ m n) (x y : G₁) :
    e (CommKrasnerMnHyperring.nmulBin (n := n) x y) =
      CommKrasnerMnHyperring.nmulBin (n := n) (e x) (e y) :=
  e.toKrasnerMnHom.map_nmulBin x y

/-- Preservation of `nmulPow` under `KrasnerMnEquiv`. -/
@[simp, grind =] theorem map_nmulPow (e : KrasnerMnEquiv G₁ G₂ m n) (x : G₁) (r : ℕ) :
    e (CommKrasnerMnHyperring.nmulPow (n := n) x r) =
      CommKrasnerMnHyperring.nmulPow (n := n) (e x) r :=
  e.toKrasnerMnHom.map_nmulPow x r

/-- Preservation of `iterNmul` under `KrasnerMnEquiv`. -/
@[simp, grind =] theorem map_iterNmul (e : KrasnerMnEquiv G₁ G₂ m n) (l : ℕ)
    (v : Fin (l * (n - 1) + 1) → G₁) :
    e (CommKrasnerMnHyperring.iterNmul (n := n) l v) =
      CommKrasnerMnHyperring.iterNmul (n := n) l (e ∘ v) :=
  e.toKrasnerMnHom.map_iterNmul l v

end Basic

section CanonicalHypergroup
variable {G₁ G₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup G₁ m] [One G₁] [NaryMul G₁ n]
  [CanonicalNaryHypergroup G₂ m] [One G₂] [NaryMul G₂ n]

/-- Every `KrasnerMnEquiv` between canonical `m`-ary hypergroup carriers preserves negation. -/
@[simp, grind =] theorem map_neg (e : KrasnerMnEquiv G₁ G₂ m n) (x : G₁) : e (-x) = -e x :=
  e.toKrasnerMnHom.map_neg x

end CanonicalHypergroup
end KrasnerMnEquiv
end NaryHyper

/-! #### Structure Transport Along `Equiv` -/

section EquivTransport
open NaryHyper

/-- Pushforward of an `NaryHyperAdd` structure along a bijection `e : G ≃ G'`. -/
@[reducible] def Equiv.naryHyperAdd {G G' : Type*} {m : ℕ} [NaryHyperAdd G m] (e : G ≃ G') :
    NaryHyperAdd G' m where
  haddN v' := e '' NaryHyperAdd.haddN (e.symm ∘ v')

/-- Definitional formula for `m`-ary hyperaddition in the pushforward `e.naryHyperAdd`. -/
lemma Equiv.naryHyperAdd_haddN {G G' : Type*} {m : ℕ} [NaryHyperAdd G m] (e : G ≃ G')
    (v' : Fin m → G') :
    @NaryHyperAdd.haddN G' m e.naryHyperAdd v' = e '' NaryHyperAdd.haddN (e.symm ∘ v') := rfl

/-- Pushforward of a `CanonicalNaryHypergroup` structure along a bijection `e : G ≃ G'`. -/
@[reducible] def Equiv.canonicalNaryHypergroup {G G' : Type*} {m : ℕ}
    [CanonicalNaryHypergroup G m] (e : G ≃ G') : CanonicalNaryHypergroup G' m where
  toNaryHyperAdd := e.naryHyperAdd
  zero := e 0
  neg := fun x' ↦ e (-e.symm x')
  two_le_m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  haddN_nonempty v' := (CanonicalNaryHypergroup.haddN_nonempty (e.symm ∘ v')).image e
  haddN_assoc i j v' := by
    have hside : ∀ p : Fin m,
        (⋃ x' ∈ e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.innerSlice m p v'),
          e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.outerSlice m p x' v')) =
          e '' ⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m p (e.symm ∘ v')),
            NaryHyperAdd.haddN (NaryHyper.outerSlice m p x (e.symm ∘ v')) := fun p ↦ by
      ext z'; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; constructor
      · rintro ⟨x', ⟨x, hx, rfl⟩, z, hz, rfl⟩
        rw [NaryHyper.comp_innerSlice] at hx
        rw [NaryHyper.comp_outerSlice, e.symm_apply_apply] at hz
        exact ⟨z, ⟨x, hx, hz⟩, rfl⟩
      · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
        refine ⟨e x, ⟨x, ?_, rfl⟩, z, ?_, rfl⟩
        · rwa [NaryHyper.comp_innerSlice]
        · rwa [NaryHyper.comp_outerSlice, e.symm_apply_apply]
    change (⋃ x' ∈ e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.innerSlice m i v'),
        e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.outerSlice m i x' v')) =
      (⋃ y' ∈ e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.innerSlice m j v'),
        e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.outerSlice m j y' v'))
    rw [hside i, hside j, CanonicalNaryHypergroup.haddN_assoc i j (e.symm ∘ v')]
  haddN_zero a' := by
    change e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.singlePad (e 0) a') = {a'}
    rw [NaryHyper.comp_singlePad, e.symm_apply_apply, CanonicalNaryHypergroup.haddN_zero,
      Set.image_singleton, e.apply_symm_apply]
  zero_mem_haddN_neg a' := by
    change e 0 ∈ e '' NaryHyperAdd.haddN (e.symm ∘ NaryHyper.pairPad (e 0) a' (e (-e.symm a')))
    rw [NaryHyper.comp_pairPad, e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg (e.symm a'), rfl⟩
  neg_zero := by change e (-e.symm (e 0)) = e 0; simp
  mem_haddN_rev {v' z'} hz' i := by
    change z' ∈ e '' NaryHyperAdd.haddN (e.symm ∘ v') at hz'
    rcases hz' with ⟨z, hz, rfl⟩
    have hrev := CanonicalNaryHypergroup.mem_haddN_rev hz i
    change v' i ∈ e '' NaryHyperAdd.haddN
      (e.symm ∘ NaryHyper.revVec i (e z) (fun j ↦ e (-e.symm (v' j))))
    have hneg : e.symm ∘ (fun j ↦ e (-e.symm (v' j))) = fun j ↦ -e.symm (v' j) :=
      funext fun j ↦ e.symm_apply_apply _
    rw [NaryHyper.comp_revVec, e.symm_apply_apply, hneg]
    exact ⟨e.symm (v' i), hrev, e.apply_symm_apply _⟩

/-- Pushforward of an `NaryMul` structure along a bijection `e : G ≃ G'`. -/
@[reducible] def Equiv.naryMul {G G' : Type*} {n : ℕ} [NaryMul G n] (e : G ≃ G') :
    NaryMul G' n where
  nmul v' := e (NaryMul.nmul (e.symm ∘ v'))

/-- Definitional formula for `n`-ary multiplication in the pushforward `e.naryMul`. -/
lemma Equiv.naryMul_nmul {G G' : Type*} {n : ℕ} [NaryMul G n] (e : G ≃ G') (v' : Fin n → G') :
    @NaryMul.nmul G' n e.naryMul v' = e (NaryMul.nmul (e.symm ∘ v')) := rfl

/-- Pushforward of an `NarySemigroup` structure along a bijection `e : G ≃ G'`. -/
@[reducible] def Equiv.narySemigroup {G G' : Type*} {n : ℕ} [NarySemigroup G n] (e : G ≃ G') :
    NarySemigroup G' n where
  toNaryMul := e.naryMul
  nmul_assoc i j v' := by
    change e (NaryMul.nmul (e.symm ∘ NaryHyper.outerSlice n i
        (e (NaryMul.nmul (e.symm ∘ NaryHyper.innerSlice n i v'))) v')) =
      e (NaryMul.nmul (e.symm ∘ NaryHyper.outerSlice n j
        (e (NaryMul.nmul (e.symm ∘ NaryHyper.innerSlice n j v'))) v'))
    simp only [NaryHyper.comp_outerSlice, NaryHyper.comp_innerSlice, e.symm_apply_apply]
    rw [NarySemigroup.nmul_assoc i j (e.symm ∘ v')]

/-- Pushforward of a `CommKrasnerMnHyperring` structure along a bijection `e : G ≃ G'`. -/
@[reducible] def Equiv.commKrasnerMnHyperring {G G' : Type*} {m n : ℕ}
    [CommKrasnerMnHyperring G m n] (e : G ≃ G') : CommKrasnerMnHyperring G' m n :=
  { e.canonicalNaryHypergroup, e.narySemigroup with
    one := e 1
    two_le_n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    nmul_one := fun i a' ↦ by
      change e (NaryMul.nmul (e.symm ∘ Function.update (fun _ ↦ e 1) i a')) = a'
      have hcomp : e.symm ∘ Function.update (fun _ ↦ e 1) i a' =
          Function.update (fun _ ↦ (1 : G)) i (e.symm a') := by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [hcomp, NaryMonoidWithZero.nmul_one, e.apply_symm_apply]
    nmul_eq_zero_of_eq_zero := fun {v' i} hi ↦ by
      change v' i = e 0 at hi
      change e (NaryMul.nmul (e.symm ∘ v')) = e 0
      have hi' : (e.symm ∘ v') i = 0 := by change e.symm (v' i) = 0; rw [hi, e.symm_apply_apply]
      rw [NaryMonoidWithZero.nmul_eq_zero_of_eq_zero hi']
    nmul_perm := fun v' σ ↦ by
      change e (NaryMul.nmul (e.symm ∘ (v' ∘ σ))) = e (NaryMul.nmul (e.symm ∘ v'))
      rw [show e.symm ∘ (v' ∘ σ) = (e.symm ∘ v') ∘ σ from rfl, CommNarySemigroup.nmul_perm]
    nmul_haddN := fun v' u' ↦ by
      have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
      let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      change (fun x' ↦ e (NaryMul.nmul (e.symm ∘ Function.update v' i₀ x'))) ''
          (e '' NaryHyperAdd.haddN (e.symm ∘ u')) =
        e '' NaryHyperAdd.haddN (e.symm ∘ fun j ↦
          e (NaryMul.nmul (e.symm ∘ Function.update v' i₀ (u' j))))
      have hcomp_upd : ∀ x : G, e.symm ∘ Function.update v' i₀ (e x) =
          Function.update (e.symm ∘ v') i₀ x := fun x ↦ by
        ext k; by_cases hk : k = i₀
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      have hlhs : (fun x ↦ e (NaryMul.nmul (e.symm ∘ Function.update v' i₀ (e x)))) =
          fun x ↦ e (NaryMul.nmul (Function.update (e.symm ∘ v') i₀ x)) := by
        funext x; rw [hcomp_upd]
      have hrhs : (e.symm ∘ fun j ↦ e (NaryMul.nmul (e.symm ∘ Function.update v' i₀ (u' j)))) =
          fun j ↦ NaryMul.nmul (Function.update (e.symm ∘ v') i₀ ((e.symm ∘ u') j)) := by
        ext j; rw [Function.comp_apply, e.symm_apply_apply]; congr 2; ext k
        by_cases hk : k = i₀
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [Set.image_image, hlhs, hrhs]
      calc
        (fun x ↦ e (NaryMul.nmul (Function.update (e.symm ∘ v') i₀ x))) ''
            NaryHyperAdd.haddN (e.symm ∘ u')
          = e '' ((fun x ↦ NaryMul.nmul (Function.update (e.symm ∘ v') i₀ x)) ''
              NaryHyperAdd.haddN (e.symm ∘ u')) := (Set.image_image _ _ _).symm
        _ = e '' NaryHyperAdd.haddN
              (fun j ↦ NaryMul.nmul (Function.update (e.symm ∘ v') i₀ ((e.symm ∘ u') j))) := by
            rw [CommKrasnerMnHyperring.nmul_haddN] }

/-- A bijection `e : G ≃ G'` forms a `KrasnerMnEquiv` onto `e.commKrasnerMnHyperring`. -/
def Equiv.krasnerMnEquiv {G G' : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    (e : G ≃ G') :
    @KrasnerMnEquiv G G' m n _ _ _ _
      (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryHyperAdd
      (e.commKrasnerMnHyperring (m := m) (n := n)).toZero
      (e.commKrasnerMnHyperring (m := m) (n := n)).toOne
      (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryMul :=
  @KrasnerMnEquiv.mk G G' m n _ _ _ _
    (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryHyperAdd
    (e.commKrasnerMnHyperring (m := m) (n := n)).toZero
    (e.commKrasnerMnHyperring (m := m) (n := n)).toOne
    (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryMul e rfl rfl
    (fun v ↦ by
      change e '' NaryHyperAdd.haddN v = e '' NaryHyperAdd.haddN (e.symm ∘ (e ∘ v))
      have hcomp : e.symm ∘ (e ∘ v) = v := funext fun i ↦ e.symm_apply_apply (v i)
      rw [hcomp])
    (fun v ↦ by
      change e (NaryMul.nmul v) = e (NaryMul.nmul (e.symm ∘ (e ∘ v)))
      have hcomp : e.symm ∘ (e ∘ v) = v := funext fun i ↦ e.symm_apply_apply (v i)
      rw [hcomp])

/-- Forward evaluation of the transported isomorphism `e.krasnerMnEquiv`. -/
@[simp, grind =] theorem Equiv.krasnerMnEquiv_apply {G G' : Type*} {m n : ℕ}
    [CommKrasnerMnHyperring G m n] (e : G ≃ G') (x : G) :
    (e.krasnerMnEquiv (m := m) (n := n)) x = e x := rfl

/-- Inverse evaluation of the transported isomorphism `e.krasnerMnEquiv`. -/
@[simp, grind =] theorem Equiv.krasnerMnEquiv_symm_apply {G G' : Type*} {m n : ℕ}
    [CommKrasnerMnHyperring G m n] (e : G ≃ G') (x' : G') :
    @KrasnerMnEquiv.symm G G' m n _ _ _ _
      (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryHyperAdd
      (e.commKrasnerMnHyperring (m := m) (n := n)).toZero
      (e.commKrasnerMnHyperring (m := m) (n := n)).toOne
      (e.commKrasnerMnHyperring (m := m) (n := n)).toNaryMul
      (e.krasnerMnEquiv (m := m) (n := n)) x' = e.symm x' := rfl

end EquivTransport

namespace NaryHyper

/-! ### Section 3: Setwise Binary Multiplication and Powers (`nmulBinSet`, `nmulBinSetPow`) -/

namespace CommKrasnerMnHyperring

section BinaryMulSet
variable {G : Type*} {n : ℕ}

/-- Setwise binary multiplication `nmulBinSet A B = {nmulBin a b | a ∈ A, b ∈ B}`. -/
def nmulBinSet [NaryMul G n] [One G] (A B : Set G) : Set G :=
  { z | ∃ a ∈ A, ∃ b ∈ B, nmulBin (n := n) a b = z }

/-- Definitional unfolding of `CommKrasnerMnHyperring.nmulBinSet`. -/
lemma nmulBinSet_def [NaryMul G n] [One G] (A B : Set G) :
    nmulBinSet (n := n) A B = { z | ∃ a ∈ A, ∃ b ∈ B, nmulBin (n := n) a b = z } := rfl

/-- Membership characterization for `CommKrasnerMnHyperring.nmulBinSet`. -/
@[simp, grind =] lemma mem_nmulBinSet_iff [NaryMul G n] [One G] {A B : Set G} {z : G} :
    z ∈ nmulBinSet (n := n) A B ↔ ∃ a ∈ A, ∃ b ∈ B, nmulBin (n := n) a b = z := Iff.rfl

/-- Evaluating `nmulBinSet` on singletons recovers `{nmulBin a b}`. -/
@[simp] lemma nmulBinSet_singleton [NaryMul G n] [One G] (a b : G) :
    nmulBinSet (n := n) {a} {b} = {nmulBin (n := n) a b} := by
  ext z; simp [eq_comm]

/-- Monotonicity of `nmulBinSet` in both arguments. -/
lemma nmulBinSet_mono [NaryMul G n] [One G] {A₁ A₂ B₁ B₂ : Set G} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) : nmulBinSet (n := n) A₁ B₁ ⊆ nmulBinSet (n := n) A₂ B₂ :=
  fun _ ⟨a, ha, b, hb, h⟩ ↦ ⟨a, hA ha, b, hB hb, h⟩

/-- `k`-fold setwise binary power `nmulBinSetPow A k`, sending `0` to `{1}` and `k + 1` to
`nmulBinSet (nmulBinSetPow A k) A`. -/
def nmulBinSetPow [NaryMul G n] [One G] (A : Set G) : ℕ → Set G
  | 0 => {1}
  | k + 1 => nmulBinSet (n := n) (nmulBinSetPow A k) A

/-- Zero exponent `nmulBinSetPow A 0 = {1}`. -/
@[simp, grind =] theorem nmulBinSetPow_zero [NaryMul G n] [One G] (A : Set G) :
    nmulBinSetPow (n := n) A 0 = {1} := rfl

/-- Successor exponent `nmulBinSetPow A (k + 1) = nmulBinSet (nmulBinSetPow A k) A`. -/
@[simp, grind =] theorem nmulBinSetPow_succ [NaryMul G n] [One G] (A : Set G) (k : ℕ) :
    nmulBinSetPow (n := n) A (k + 1) = nmulBinSet (n := n) (nmulBinSetPow (n := n) A k) A := rfl

section BinarySetMonoid
variable [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]

/-- Commutativity of `nmulBinSet`. -/
theorem nmulBinSet_comm (A B : Set G) :
    nmulBinSet (n := n) A B = nmulBinSet (n := n) B A := by
  ext z; simp only [mem_nmulBinSet_iff]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (nmulBin_comm b a).trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (nmulBin_comm a b).trans h⟩⟩

/-- Associativity of `nmulBinSet`. -/
theorem nmulBinSet_assoc (A B C : Set G) :
    nmulBinSet (n := n) (nmulBinSet (n := n) A B) C =
      nmulBinSet (n := n) A (nmulBinSet (n := n) B C) := by
  ext z; simp only [mem_nmulBinSet_iff]; constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, nmulBin b c, ⟨b, hb, c, hc, rfl⟩, (nmulBin_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨nmulBin a b, ⟨a, ha, b, hb, rfl⟩, c, hc, nmulBin_assoc a b c⟩

/-- Left identity `{1}` for `nmulBinSet`. -/
@[simp] theorem one_nmulBinSet (A : Set G) : nmulBinSet (n := n) {1} A = A := by
  ext z; simp

omit [CommNarySemigroup G n] in
/-- Right identity `{1}` for `nmulBinSet`. -/
@[simp] theorem nmulBinSet_one (A : Set G) : nmulBinSet (n := n) A {1} = A := by
  ext z; simp

/-- First setwise binary power `nmulBinSetPow A 1 = A`. -/
theorem nmulBinSetPow_one (A : Set G) : nmulBinSetPow (n := n) A 1 = A := by
  rw [nmulBinSetPow_succ, nmulBinSetPow_zero, one_nmulBinSet]

private lemma list_foldr_nmulBin_snoc (l : List G) (a : G) :
    (l ++ [a]).foldr (nmulBin (n := n)) 1 =
      nmulBin (n := n) (l.foldr (nmulBin (n := n)) 1) a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, nmulBin_assoc]

/-- Membership in `nmulBinSetPow A k` corresponds to `List.foldr nmulBin 1` over `k`-tuples in `A`.
-/
theorem mem_nmulBinSetPow_iff_foldr (A : Set G) (k : ℕ) (c : G) :
    c ∈ nmulBinSetPow (n := n) A k ↔
      ∃ v : Fin k → G, (∀ i, v i ∈ A) ∧ (List.ofFn v).foldr (nmulBin (n := n)) 1 = c := by
  induction k generalizing c with
  | zero =>
    simp only [nmulBinSetPow_zero, Set.mem_singleton_iff, List.ofFn_zero, List.foldr_nil]
    exact ⟨fun hc ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hc.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
  | succ k ih =>
    rw [nmulBinSetPow_succ, mem_nmulBinSet_iff]; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases (ih a).mp ha with ⟨u, hu, rfl⟩
      refine ⟨Fin.snoc u b, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using hb
        · intro j; simpa using hu j
      · rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append,
          list_foldr_nmulBin_snoc]
        simp [Fin.snoc_castSucc]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(List.ofFn (Fin.init v)).foldr (nmulBin (n := n)) 1,
        (ih _).mpr ⟨Fin.init v, fun i ↦ hv i.castSucc, rfl⟩,
        v (Fin.last k), hv (Fin.last k), ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, list_foldr_nmulBin_snoc]; rfl

/-- Membership in `nmulBinSetPow A (l * (n - 1) + 1)` corresponds to `iterNmul l v` over tuples
in `A`. -/
theorem mem_nmulBinSetPow_iff_iterNmul (A : Set G) (l : ℕ) (c : G) :
    c ∈ nmulBinSetPow (n := n) A (l * (n - 1) + 1) ↔
      ∃ v : Fin (l * (n - 1) + 1) → G,
        (∀ i, v i ∈ A) ∧ iterNmul (n := n) l v = c := by
  rw [mem_nmulBinSetPow_iff_foldr]; constructor
  · rintro ⟨v, hv, hfold⟩; exact ⟨v, hv, (iterNmul_eq_list_foldr l v).trans hfold⟩
  · rintro ⟨v, hv, hiter⟩; exact ⟨v, hv, (iterNmul_eq_list_foldr l v).symm.trans hiter⟩

end BinarySetMonoid
end BinaryMulSet
end CommKrasnerMnHyperring

section HomBinaryMulSet
variable {G₁ G₂ : Type*} {m n : ℕ}
  [NaryHyperAdd G₁ m] [Zero G₁] [One G₁] [NaryMul G₁ n]
  [NaryHyperAdd G₂ m] [Zero G₂] [One G₂] [NaryMul G₂ n]

/-- A `KrasnerMnHom` commutes with setwise binary multiplication `nmulBinSet`. -/
theorem KrasnerMnHom.image_nmulBinSet (ψ : KrasnerMnHom G₁ G₂ m n) (A B : Set G₁) :
    ψ '' CommKrasnerMnHyperring.nmulBinSet (n := n) A B =
      CommKrasnerMnHyperring.nmulBinSet (n := n) (ψ '' A) (ψ '' B) := by
  ext y; simp only [Set.mem_image, CommKrasnerMnHyperring.mem_nmulBinSet_iff]; constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨ψ a, ⟨a, ha, rfl⟩, ψ b, ⟨b, hb, rfl⟩, (ψ.map_nmulBin a b).symm⟩
  · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨CommKrasnerMnHyperring.nmulBin (n := n) a b, ⟨a, ha, b, hb, rfl⟩,
      ψ.map_nmulBin a b⟩

/-- A `KrasnerMnHom` commutes with setwise binary powers `nmulBinSetPow`. -/
theorem KrasnerMnHom.image_nmulBinSetPow (ψ : KrasnerMnHom G₁ G₂ m n) (A : Set G₁) (k : ℕ) :
    ψ '' CommKrasnerMnHyperring.nmulBinSetPow (n := n) A k =
      CommKrasnerMnHyperring.nmulBinSetPow (n := n) (ψ '' A) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [CommKrasnerMnHyperring.nmulBinSetPow_succ, ψ.image_nmulBinSet, ih,
      CommKrasnerMnHyperring.nmulBinSetPow_succ]

end HomBinaryMulSet

/-! ### Section 4: `(m, n)`-Hypermodules (`NaryHypermodule`) -/

/-- An `(m, n)`-hypermodule over a commutative Krasner `(m, n)`-hyperring `G`: a canonical
`m`-ary hypergroup `(M, haddN, 0, -)` equipped with a nonempty, doubly distributive,
`nmul`-associative, zero-absorbing external `(n - 1)`-ary hyperaction `smulN`. -/
class NaryHypermodule (G M : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n]
    [CanonicalNaryHypergroup M m] where
  /-- External `(n - 1)`-ary scalar hyperaction `G^{n-1} × M → P^*(M)`. -/
  smulN : (Fin (n - 1) → G) → M → Set M
  /-- Nonemptiness of the external scalar hyperaction. -/
  smulN_nonempty : ∀ (a : Fin (n - 1) → G) (x : M), (smulN a x).Nonempty
  /-- Distributivity of `smulN` over `m`-ary hyperaddition in `M`. -/
  smulN_haddN : ∀ (a : Fin (n - 1) → G) (u : Fin m → M),
    (⋃ x ∈ NaryHyperAdd.haddN u, smulN a x) = haddNSet (fun j ↦ smulN a (u j))
  /-- Distributivity of `smulN` over `m`-ary hyperaddition in scalar slot `i : Fin (n - 1)`. -/
  haddN_smulN : ∀ (i : Fin (n - 1)) (a : Fin (n - 1) → G) (u : Fin m → G) (x : M),
    (⋃ b ∈ NaryHyperAdd.haddN u, smulN (Function.update a i b) x) =
      haddNSet (fun j ↦ smulN (Function.update a i (u j)) x)
  /-- Mixed `n`-ary associativity between `nmul` on `G` and `smulN`. -/
  nmul_smulN : ∀ (i : Fin (n - 1)) (a : Fin (2 * (n - 1)) → G) (x : M),
    smulN (fun k : Fin (n - 1) ↦
      if k.val < i.val then a ⟨k.val, by have := i.isLt; omega⟩
      else if k.val = i.val then
        NaryMul.nmul (fun l : Fin n ↦ a ⟨i.val + l.val, by have := i.isLt; have := l.isLt; omega⟩)
      else a ⟨k.val + (n - 1), by have := k.isLt; omega⟩) x =
      ⋃ y ∈ smulN (fun k : Fin (n - 1) ↦ a ⟨(n - 1) + k.val, by have := k.isLt; omega⟩) x,
        smulN (fun k : Fin (n - 1) ↦ a ⟨k.val, by have := k.isLt; omega⟩) y
  /-- Zero absorption in every scalar slot `i : Fin (n - 1)`. -/
  smulN_zero_left : ∀ {a : Fin (n - 1) → G} (i : Fin (n - 1)) (x : M),
    a i = 0 → smulN a x = {0}

namespace NaryHypermodule

section Basic
variable {G M : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
  [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n]

/-- Updating any scalar slot `i : Fin (n - 1)` to `0` yields `{0}` under `smulN`. -/
@[simp] theorem smulN_update_zero (a : Fin (n - 1) → G) (i : Fin (n - 1)) (x : M) :
    smulN m (Function.update a i 0) x = ({0} : Set M) :=
  smulN_zero_left i x (Function.update_self i 0 a)

/-- Acting by the all-zero scalar tuple yields `{0}`. -/
@[simp] theorem smulN_const_zero (x : M) :
    smulN m (fun _ : Fin (n - 1) ↦ (0 : G)) x = ({0} : Set M) :=
  have hn : 0 < n - 1 := by have := NaryMonoidWithZero.two_le_n (G := G) (n := n); omega
  smulN_zero_left ⟨0, hn⟩ x rfl

/-- Zero absorption in the module argument: `smulN m a 0 = {0}`. -/
@[simp] theorem smulN_zero_right (a : Fin (n - 1) → G) :
    smulN m a (0 : M) = ({0} : Set M) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let c : Fin (2 * (n - 1)) → G := fun r ↦ if hr : r.val < n - 1 then a ⟨r.val, hr⟩ else 0
  have hnmul := nmul_smulN (M := M) (m := m) i₀ c (0 : M)
  have hrhs_zero : (fun k : Fin (n - 1) ↦ c ⟨(n - 1) + k.val, by have := k.isLt; omega⟩) =
      fun _ ↦ (0 : G) := by
    ext k; dsimp [c]; split_ifs with hlt
    · omega
    · rfl
  have hrhs_a : (fun k : Fin (n - 1) ↦ c ⟨k.val, by have := k.isLt; omega⟩) = a := by
    ext k; simp [c, k.isLt]
  have hlhs_zero : (fun k : Fin (n - 1) ↦
      if k.val < i₀.val then c ⟨k.val, by have := i₀.isLt; omega⟩
      else if k.val = i₀.val then
        NaryMul.nmul (fun l : Fin n ↦
          c ⟨i₀.val + l.val, by have := i₀.isLt; have := l.isLt; omega⟩)
      else c ⟨k.val + (n - 1), by have := k.isLt; omega⟩) i₀ = 0 := by
    simp only [i₀, lt_self_iff_false, ↓reduceIte, Nat.zero_add]
    exact NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (i := ⟨n - 1, by omega⟩) (by simp [c])
  rw [hrhs_zero, smulN_const_zero, Set.biUnion_singleton, hrhs_a,
    smulN_zero_left i₀ (0 : M) hlhs_zero] at hnmul
  exact hnmul.symm

/-- Setwise `(n - 1)`-ary scalar hyperaction `smulSetN A S`. -/
def smulSetN (A : Fin (n - 1) → Set G) (S : Set M) : Set M :=
  { z | ∃ a : Fin (n - 1) → G, (∀ i, a i ∈ A i) ∧ ∃ x ∈ S, z ∈ smulN m a x }

/-- Definitional unfolding of `NaryHypermodule.smulSetN`. -/
lemma smulSetN_def (A : Fin (n - 1) → Set G) (S : Set M) :
    smulSetN (m := m) A S =
      { z | ∃ a : Fin (n - 1) → G, (∀ i, a i ∈ A i) ∧ ∃ x ∈ S, z ∈ smulN m a x } := rfl

/-- Membership characterization for `NaryHypermodule.smulSetN`. -/
@[simp, grind =] lemma mem_smulSetN_iff {A : Fin (n - 1) → Set G} {S : Set M} {z : M} :
    z ∈ smulSetN (m := m) A S ↔
      ∃ a : Fin (n - 1) → G, (∀ i, a i ∈ A i) ∧ ∃ x ∈ S, z ∈ smulN m a x := Iff.rfl

/-- Evaluating `smulSetN` on singletons recovers `smulN m a x`. -/
@[simp] lemma smulSetN_singleton (a : Fin (n - 1) → G) (x : M) :
    smulSetN (m := m) (fun i ↦ {a i}) {x} = smulN m a x := by
  ext z; simp only [mem_smulSetN_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨a', ha', y, hy, hz⟩ ↦ (funext ha' ▸ hy ▸ hz),
    fun hz ↦ ⟨a, fun _ ↦ rfl, x, rfl, hz⟩⟩

/-- Monotonicity of `NaryHypermodule.smulSetN` in both arguments. -/
lemma smulSetN_mono {A₁ A₂ : Fin (n - 1) → Set G} {S₁ S₂ : Set M}
    (hA : ∀ i, A₁ i ⊆ A₂ i) (hS : S₁ ⊆ S₂) :
    smulSetN (m := m) A₁ S₁ ⊆ smulSetN (m := m) A₂ S₂ :=
  fun _ ⟨a, ha, x, hx, hz⟩ ↦ ⟨a, fun i ↦ hA i (ha i), x, hS hx, hz⟩

/-- If any scalar subset `A i` is empty, `smulSetN A S` is empty. -/
lemma smulSetN_eq_empty_of_eq_empty_left {A : Fin (n - 1) → Set G} {i : Fin (n - 1)}
    (h : A i = ∅) (S : Set M) : smulSetN (m := m) A S = ∅ := by
  ext z; simp only [mem_smulSetN_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro a ha; exact absurd (h ▸ ha i) (Set.notMem_empty _)

/-- Setwise scalar hyperaction on `∅` is `∅`. -/
@[simp] lemma smulSetN_empty_right (A : Fin (n - 1) → Set G) :
    smulSetN (m := m) A (∅ : Set M) = ∅ := by ext z; simp

/-- Derived binary scalar hyperaction `smulBin a x := smulN m (a, 1, ..., 1) x`. -/
def smulBin (a : G) (x : M) : Set M :=
  smulN m (NaryHyper.singlePad (n := n - 1) 1 a) x

/-- Definitional unfolding of `NaryHypermodule.smulBin`. -/
lemma smulBin_def (a : G) (x : M) :
    smulBin (m := m) (n := n) a x = smulN m (NaryHyper.singlePad (n := n - 1) 1 a) x := rfl

/-- Nonemptiness of the derived binary scalar hyperaction `smulBin`. -/
theorem smulBin_nonempty (a : G) (x : M) : (smulBin (m := m) (n := n) a x).Nonempty :=
  smulN_nonempty _ x

/-- Distributivity of `smulBin a` over `m`-ary hyperaddition in `M`. -/
theorem smulBin_haddN (a : G) (u : Fin m → M) :
    (⋃ x ∈ NaryHyperAdd.haddN u, smulBin (m := m) (n := n) a x) =
      haddNSet (fun j ↦ smulBin (m := m) (n := n) a (u j)) :=
  smulN_haddN (NaryHyper.singlePad (n := n - 1) 1 a) u

/-- Distributivity of `smulBin · x` over `m`-ary hyperaddition in `G`. -/
theorem haddN_smulBin (u : Fin m → G) (x : M) :
    (⋃ b ∈ NaryHyperAdd.haddN u, smulBin (m := m) (n := n) b x) =
      haddNSet (fun j ↦ smulBin (m := m) (n := n) (u j) x) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hupd : ∀ c : G, NaryHyper.singlePad (n := n - 1) (1 : G) c =
      Function.update (fun _ : Fin (n - 1) ↦ (1 : G)) i₀ c := fun c ↦ by
    ext k; by_cases hk : k = i₀
    · subst hk; simp [i₀]
    · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [Function.update_of_ne hk, hk0]
  simp_rw [smulBin_def, hupd]
  exact haddN_smulN i₀ (fun _ ↦ 1) u x

private lemma pairPad_comp_swap_one_last {α : Type*} {n : ℕ} (hn : 2 ≤ n) (e a b : α) :
    NaryHyper.pairPad (n := n) e a b ∘ Equiv.swap ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
      fun k : Fin n ↦ if k.val = 0 then a else if k.val = n - 1 then b else e := by
  ext k; simp only [Function.comp_apply, NaryHyper.pairPad_apply]
  by_cases hk1 : k = ⟨1, by omega⟩
  · rw [hk1, Equiv.swap_apply_left]; split_ifs <;> dsimp at * <;> omega
  · by_cases hkn : k = ⟨n - 1, by omega⟩
    · rw [hkn, Equiv.swap_apply_right]; split_ifs <;> dsimp at * <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hk1 hkn]
      have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      have hknv : k.val ≠ n - 1 := fun h ↦ hkn (Fin.ext h)
      simp [hk1v, hknv]

/-- Mixed associativity between `CommKrasnerMnHyperring.nmulBin` and `smulBin`:
`smulBin (nmulBin a b) x = ⋃ y ∈ smulBin b x, smulBin a y`. -/
theorem smulBin_nmulBin_assoc (a b : G) (x : M) :
    smulBin (m := m) (n := n) (CommKrasnerMnHyperring.nmulBin (n := n) a b) x =
      ⋃ y ∈ smulBin (m := m) (n := n) b x, smulBin (m := m) (n := n) a y := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let c : Fin (2 * (n - 1)) → G := fun r ↦
    if r.val = 0 then a else if r.val = n - 1 then b else 1
  have hnmul := nmul_smulN (M := M) (m := m) i₀ c x
  have hrhs_b : (fun k : Fin (n - 1) ↦ c ⟨(n - 1) + k.val, by have := k.isLt; omega⟩) =
      NaryHyper.singlePad (n := n - 1) 1 b := by
    ext k; by_cases hk : k.val = 0 <;> simp [c, hk]; omega
  have hrhs_a : (fun k : Fin (n - 1) ↦ c ⟨k.val, by have := k.isLt; omega⟩) =
      NaryHyper.singlePad (n := n - 1) 1 a := by
    ext k; have hk := k.isLt; by_cases hk0 : k.val = 0 <;> simp [c, hk0]; omega
  have hlhs_nmul : NaryMul.nmul (fun l : Fin n ↦
        c ⟨i₀.val + l.val, by have := i₀.isLt; have := l.isLt; omega⟩) =
      CommKrasnerMnHyperring.nmulBin (n := n) a b := by
    rw [CommKrasnerMnHyperring.nmulBin_def,
      ← CommNarySemigroup.nmul_swap (NaryHyper.pairPad (n := n) 1 a b)
        ⟨1, by omega⟩ ⟨n - 1, by omega⟩, pairPad_comp_swap_one_last hn]
    congr 1; ext l; simp [i₀, c]
  have hlhs : (fun k : Fin (n - 1) ↦
      if k.val < i₀.val then c ⟨k.val, by have := i₀.isLt; omega⟩
      else if k.val = i₀.val then
        NaryMul.nmul (fun l : Fin n ↦
          c ⟨i₀.val + l.val, by have := i₀.isLt; have := l.isLt; omega⟩)
      else c ⟨k.val + (n - 1), by have := k.isLt; omega⟩) =
      NaryHyper.singlePad (n := n - 1) 1 (CommKrasnerMnHyperring.nmulBin (n := n) a b) := by
    ext k; by_cases hk0 : k.val = 0
    · simp only [i₀, hk0, lt_self_iff_false, ↓reduceIte, NaryHyper.singlePad_apply]
      exact hlhs_nmul
    · simp [i₀, hk0, c]
  rw [hlhs, hrhs_b, hrhs_a] at hnmul
  exact hnmul

/-- Zero absorption on the left for `smulBin`: `smulBin 0 x = {0}`. -/
@[simp] theorem smulBin_zero_left (x : M) :
    smulBin (m := m) (n := n) (0 : G) x = ({0} : Set M) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  exact smulN_zero_left ⟨0, by omega⟩ x (by simp)

/-- Zero absorption on the right for `smulBin`: `smulBin a 0 = {0}`. -/
@[simp] theorem smulBin_zero_right (a : G) :
    smulBin (m := m) (n := n) a (0 : M) = ({0} : Set M) :=
  smulN_zero_right _

/-- Setwise derived binary scalar hyperaction `smulBinSet A S = ⋃ a ∈ A, ⋃ x ∈ S, smulBin a x`.
-/
def smulBinSet (A : Set G) (S : Set M) : Set M :=
  ⋃ a ∈ A, ⋃ x ∈ S, smulBin (m := m) (n := n) a x

/-- Definitional unfolding of `NaryHypermodule.smulBinSet`. -/
lemma smulBinSet_def (A : Set G) (S : Set M) :
    smulBinSet (m := m) (n := n) A S = ⋃ a ∈ A, ⋃ x ∈ S, smulBin (m := m) (n := n) a x := rfl

/-- Membership characterization for `NaryHypermodule.smulBinSet`. -/
@[simp, grind =] lemma mem_smulBinSet_iff {A : Set G} {S : Set M} {z : M} :
    z ∈ smulBinSet (m := m) (n := n) A S ↔
      ∃ a ∈ A, ∃ x ∈ S, z ∈ smulBin (m := m) (n := n) a x := by
  simp [smulBinSet_def]

/-- Evaluating `smulBinSet` on singletons recovers `smulBin a x`. -/
@[simp] lemma smulBinSet_singleton (a : G) (x : M) :
    smulBinSet (m := m) (n := n) {a} {x} = smulBin (m := m) (n := n) a x := by
  ext z; simp

/-- Monotonicity of `smulBinSet` in both arguments. -/
lemma smulBinSet_mono {A₁ A₂ : Set G} {S₁ S₂ : Set M} (hA : A₁ ⊆ A₂) (hS : S₁ ⊆ S₂) :
    smulBinSet (m := m) (n := n) A₁ S₁ ⊆ smulBinSet (m := m) (n := n) A₂ S₂ := by
  intro z hz; rw [mem_smulBinSet_iff] at hz ⊢
  rcases hz with ⟨a, ha, x, hx, hzx⟩
  exact ⟨a, hA ha, x, hS hx, hzx⟩

/-- Setwise binary hyperaction with `∅` on the left is `∅`. -/
@[simp] lemma smulBinSet_empty_left (S : Set M) :
    smulBinSet (m := m) (n := n) (∅ : Set G) S = ∅ := by ext z; simp

/-- Setwise binary hyperaction with `∅` on the right is `∅`. -/
@[simp] lemma smulBinSet_empty_right (A : Set G) :
    smulBinSet (m := m) (n := n) A (∅ : Set M) = ∅ := by ext z; simp

/-- `smulSetN` evaluated on `(A, {1}, ..., {1})` and `S` coincides with `smulBinSet A S`. -/
theorem smulSetN_singlePad (A : Set G) (S : Set M) :
    smulSetN (m := m) (NaryHyper.singlePad (n := n - 1) {1} A) S =
      smulBinSet (m := m) (n := n) A S := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  ext z; simp only [mem_smulSetN_iff, mem_smulBinSet_iff]; constructor
  · rintro ⟨a, ha, x, hx, hzx⟩
    have ha' : a = NaryHyper.singlePad (n := n - 1) 1 (a ⟨0, by omega⟩) := by
      ext j; by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        simp [hj0]
      · simpa [hj] using ha j
    refine ⟨a ⟨0, by omega⟩, by simpa using ha ⟨0, by omega⟩, x, hx, ?_⟩
    rwa [smulBin_def, ← ha']
  · rintro ⟨a, ha, x, hx, hzx⟩
    refine ⟨NaryHyper.singlePad (n := n - 1) 1 a, fun i ↦ ?_, x, hx, hzx⟩
    by_cases hi : i.val = 0 <;> simp [hi, ha]

/-- Mixed setwise associativity `smulBinSet A (smulBinSet B S) = smulBinSet (nmulBinSet A B) S`.
-/
theorem smulBinSet_assoc (A B : Set G) (S : Set M) :
    smulBinSet (m := m) (n := n) A (smulBinSet (m := m) (n := n) B S) =
      smulBinSet (m := m) (n := n) (CommKrasnerMnHyperring.nmulBinSet (n := n) A B) S := by
  ext z; simp only [mem_smulBinSet_iff, CommKrasnerMnHyperring.mem_nmulBinSet_iff]; constructor
  · rintro ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hz⟩
    refine ⟨CommKrasnerMnHyperring.nmulBin (n := n) a b, ⟨a, ha, b, hb, rfl⟩, x, hx, ?_⟩
    rw [smulBin_nmulBin_assoc]; exact Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, x, hx, hz⟩
    rw [smulBin_nmulBin_assoc, Set.mem_iUnion₂] at hz
    rcases hz with ⟨y, hy, hzy⟩
    exact ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hzy⟩

/-- If `A ⊆ {0}`, then `smulBinSet A S ⊆ {0}`. -/
theorem smulBinSet_subset_zero_of_subset_zero {A : Set G} (hA : A ⊆ {0}) (S : Set M) :
    smulBinSet (m := m) (n := n) A S ⊆ ({0} : Set M) := by
  intro z hz; rw [mem_smulBinSet_iff] at hz
  rcases hz with ⟨a, ha, x, _, hzx⟩
  rw [hA ha, smulBin_zero_left] at hzx
  exact hzx

/-- Setwise binary zero absorption on the left for nonempty `S`: `smulBinSet {0} S = {0}`. -/
theorem smulBinSet_zero_left {S : Set M} (hS : S.Nonempty) :
    smulBinSet (m := m) (n := n) ({0} : Set G) S = ({0} : Set M) := by
  refine Set.Subset.antisymm (smulBinSet_subset_zero_of_subset_zero Set.Subset.rfl S) ?_
  intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  rcases hS with ⟨x, hx⟩
  exact mem_smulBinSet_iff.mpr ⟨0, rfl, x, hx, by simp⟩

/-- Setwise binary zero absorption on the right for nonempty `A`: `smulBinSet A {0} = {0}`. -/
theorem smulBinSet_zero_right {A : Set G} (hA : A.Nonempty) :
    smulBinSet (m := m) (n := n) A ({0} : Set M) = ({0} : Set M) := by
  ext z; simp only [mem_smulBinSet_iff, Set.mem_singleton_iff, exists_eq_left]; constructor
  · rintro ⟨a, -, hz⟩; simpa using hz
  · rintro rfl; rcases hA with ⟨a, ha⟩; exact ⟨a, ha, by simp⟩

/-- Iterating a fixed-point inclusion `S ⊆ smulBinSet A S` across powers `nmulBinSetPow A k`
for `1 ≤ k`. -/
theorem subset_smulBinSet_nmulBinSetPow {A : Set G} {S : Set M}
    (hS : S ⊆ smulBinSet (m := m) (n := n) A S) :
    ∀ {k : ℕ}, 1 ≤ k →
      S ⊆ smulBinSet (m := m) (n := n) (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A k) S
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using hS
  | k + 2, _ => by
    have ih := subset_smulBinSet_nmulBinSetPow hS (k := k + 1) (by omega)
    refine hS.trans ((smulBinSet_mono Set.Subset.rfl ih).trans ?_)
    rw [smulBinSet_assoc, CommKrasnerMnHyperring.nmulBinSet_comm]
    exact Set.Subset.rfl

/-- Iterating a fixed-point equality `S = smulBinSet A S` across powers `nmulBinSetPow A k`
for `1 ≤ k`. -/
theorem smulBinSet_nmulBin_iterate {A : Set G} {S : Set M}
    (hS : S = smulBinSet (m := m) (n := n) A S) :
    ∀ {k : ℕ}, 1 ≤ k →
      S = smulBinSet (m := m) (n := n) (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A k) S
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using hS
  | k + 2, _ => by
    have ih := smulBinSet_nmulBin_iterate hS (k := k + 1) (by omega)
    calc
      S = smulBinSet (m := m) (n := n) A S := hS
      _ = smulBinSet (m := m) (n := n) A
            (smulBinSet (m := m) (n := n)
              (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A (k + 1)) S) := by rw [← ih]
      _ = smulBinSet (m := m) (n := n)
            (CommKrasnerMnHyperring.nmulBinSet (n := n)
              (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A (k + 1)) A) S := by
          rw [smulBinSet_assoc, CommKrasnerMnHyperring.nmulBinSet_comm]
      _ = smulBinSet (m := m) (n := n)
            (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A (k + 2)) S := rfl

/-- If `(Set.univ : Set M) ⊆ smulBinSet A Set.univ` and `nmulBinSetPow A k ⊆ {0}` for some
`1 ≤ k`, then every element of `M` is `0`. -/
theorem eq_zero_of_univ_subset_smulBinSet_of_pow_subset_zero {A : Set G}
    (hM : (Set.univ : Set M) ⊆ smulBinSet (m := m) (n := n) A Set.univ) {k : ℕ} (hk : 1 ≤ k)
    (hpow : CommKrasnerMnHyperring.nmulBinSetPow (n := n) A k ⊆ {0}) (x : M) : x = 0 := by
  have hx : x ∈ smulBinSet (m := m) (n := n)
      (CommKrasnerMnHyperring.nmulBinSetPow (n := n) A k) Set.univ :=
    subset_smulBinSet_nmulBinSetPow hM hk (Set.mem_univ x)
  exact Set.mem_singleton_iff.mp (smulBinSet_subset_zero_of_subset_zero hpow Set.univ hx)

/-- Nakayama-style collapse for `(m, n)`-hypermodules: if `Set.univ = smulBinSet A Set.univ`
and every `(s * (n - 1) + 1)`-fold product from `A` vanishes under `iterNmul s`, then every
element of `M` is `0`. -/
theorem eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero {A : Set G}
    (hM : (Set.univ : Set M) = smulBinSet (m := m) (n := n) A Set.univ) (s : ℕ)
    (hiter : ∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ A) → CommKrasnerMnHyperring.iterNmul (n := n) s v = 0) (x : M) : x = 0 := by
  refine eq_zero_of_univ_subset_smulBinSet_of_pow_subset_zero hM.subset
    (k := s * (n - 1) + 1) (Nat.le_add_left 1 (s * (n - 1))) (fun c hc ↦ ?_) x
  rcases (CommKrasnerMnHyperring.mem_nmulBinSetPow_iff_iterNmul A s c).mp hc with ⟨v, hv, rfl⟩
  exact Set.mem_singleton_iff.mpr (hiter v hv)

/-- Subsingleton form of `eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero`. -/
theorem subsingleton_of_univ_eq_smulBinSet_of_iterNmul_eq_zero {A : Set G}
    (hM : (Set.univ : Set M) = smulBinSet (m := m) (n := n) A Set.univ) (s : ℕ)
    (hiter : ∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ A) → CommKrasnerMnHyperring.iterNmul (n := n) s v = 0) : Subsingleton M :=
  ⟨fun x y ↦ (eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero hM s hiter x).trans
    (eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero hM s hiter y).symm⟩

end Basic

/-! #### Unital `(m, n)`-Hypermodules -/

/-- Typeclass mixin asserting that an `(m, n)`-hypermodule over `G` is unital:
`smulN m (1, ..., 1) x = {x}` for all `x : M`. -/
class IsUnital (G M : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n]
    [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n] : Prop where
  /-- Scalar identity law `smulN m (1, ..., 1) x = {x}`. -/
  smulN_one : ∀ x : M, smulN m (fun _ : Fin (n - 1) ↦ (1 : G)) x = {x}

section Unital
variable {G M : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
  [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n] [IsUnital G M m n]

/-- Scalar identity law for `smulBin`: `smulBin 1 x = {x}`. -/
@[simp] theorem smulBin_one (x : M) : smulBin (G := G) (m := m) (n := n) 1 x = {x} := by
  rw [smulBin_def, NaryHyper.singlePad_self, IsUnital.smulN_one]

/-- Acting by `-1` negates elements in a unital `(m, n)`-hypermodule:
`smulBin (-1) x = {-x}`. -/
@[simp] theorem smulBin_neg_one (x : M) :
    smulBin (G := G) (m := m) (n := n) (-1 : G) x = {-x} := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := M) (m := m)
  have hmem_neg : ∀ y : M, -y ∈ smulBin (G := G) (m := m) (n := n) (-1 : G) y := fun y ↦ by
    have h0 : (0 : M) ∈ ⋃ b ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (1 : G) (-1)),
        smulBin (m := m) (n := n) b y :=
      Set.mem_iUnion₂.mpr ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg (1 : G), by simp⟩
    rw [haddN_smulBin, mem_haddNSet_iff] at h0
    rcases h0 with ⟨v, hv, hv0⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hv_eq : v = NaryHyper.pairPad (n := m) 0 y (v i₁) := by
      ext j; by_cases hj0 : j.val = 0
      · have hj := hv j; simp only [NaryHyper.pairPad_apply, hj0, ↓reduceIte,
          smulBin_one, Set.mem_singleton_iff] at hj
        simp [hj0, hj]
      · by_cases hj1 : j.val = 1
        · have hj_eq : j = i₁ := Fin.ext hj1; subst hj_eq; simp [i₁]
        · have hj := hv j; simp only [NaryHyper.pairPad_apply, hj0, hj1, ↓reduceIte,
            smulBin_zero_left, Set.mem_singleton_iff] at hj
          simp [hj0, hj1, hj]
    rw [hv_eq, CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff] at hv0
    have hv1 := hv i₁
    simp only [i₁, NaryHyper.pairPad_apply, one_ne_zero, ↓reduceIte] at hv1
    rwa [← hv0]
  have hsq : (⋃ y ∈ smulBin (G := G) (m := m) (n := n) (-1 : G) x,
      smulBin (G := G) (m := m) (n := n) (-1 : G) y) = {x} := by
    rw [← smulBin_nmulBin_assoc, CommKrasnerMnHyperring.nmulBin_neg,
      CommKrasnerMnHyperring.neg_nmulBin, CanonicalNaryHypergroup.neg_neg,
      CommKrasnerMnHyperring.nmulBin_one, smulBin_one]
  ext z; simp only [Set.mem_singleton_iff]; constructor
  · intro hz
    have hneg_z : -z ∈ ({x} : Set M) := hsq ▸ Set.mem_iUnion₂.mpr ⟨z, hz, hmem_neg z⟩
    rw [Set.mem_singleton_iff] at hneg_z
    rw [← CanonicalNaryHypergroup.neg_neg (m := m) z, hneg_z]
  · rintro rfl; exact hmem_neg x

/-- In a unital `(m, n)`-hypermodule, `smulN m a x` equals `smulBin (nmul (a, ..., 1)) x`. -/
theorem smulN_eq_smulBin_nmul (a : Fin (n - 1) → G) (x : M) :
    smulN m a x = smulBin (m := m) (n := n) (NaryMul.nmul fun k : Fin n ↦
      if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1) x := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let c : Fin (2 * (n - 1)) → G := fun r ↦ if hr : r.val < n - 1 then a ⟨r.val, hr⟩ else 1
  have hnmul := nmul_smulN (M := M) (m := m) i₀ c x
  have hrhs_one : (fun k : Fin (n - 1) ↦ c ⟨(n - 1) + k.val, by have := k.isLt; omega⟩) =
      fun _ ↦ (1 : G) := by
    ext k; dsimp [c]; split_ifs <;> first | rfl | omega
  have hrhs_a : (fun k : Fin (n - 1) ↦ c ⟨k.val, by have := k.isLt; omega⟩) = a := by
    ext k; simp [c, k.isLt]
  have hlhs : (fun k : Fin (n - 1) ↦
      if k.val < i₀.val then c ⟨k.val, by have := i₀.isLt; omega⟩
      else if k.val = i₀.val then
        NaryMul.nmul (fun l : Fin n ↦
          c ⟨i₀.val + l.val, by have := i₀.isLt; have := l.isLt; omega⟩)
      else c ⟨k.val + (n - 1), by have := k.isLt; omega⟩) =
      NaryHyper.singlePad (n := n - 1) 1 (NaryMul.nmul fun k : Fin n ↦
        if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1) := by
    ext k; by_cases hk0 : k.val = 0
    · simp only [i₀, hk0, lt_self_iff_false, ↓reduceIte, Nat.zero_add, NaryHyper.singlePad_apply]
      congr 1
    · simp only [i₀, hk0, ↓reduceIte, NaryHyper.singlePad_apply]
      dsimp [c]; split_ifs <;> first | rfl | omega
  rw [hrhs_one, IsUnital.smulN_one, Set.biUnion_singleton, hrhs_a, hlhs, ← smulBin_def] at hnmul
  exact hnmul.symm

/-- Left sign law for `smulBin`: `smulBin (-a) x = (- ·) '' smulBin a x`. -/
theorem smulBin_neg_left (a : G) (x : M) :
    smulBin (m := m) (n := n) (-a) x = (- ·) '' smulBin (m := m) (n := n) a x := by
  have hneg : -a = CommKrasnerMnHyperring.nmulBin (n := n) (-1 : G) a := by
    rw [CommKrasnerMnHyperring.neg_nmulBin, CommKrasnerMnHyperring.one_nmulBin]
  rw [hneg, smulBin_nmulBin_assoc]
  ext z; simp only [Set.mem_iUnion, exists_prop, smulBin_neg_one, Set.mem_singleton_iff,
    Set.mem_image]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz.symm⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz.symm⟩⟩

/-- Right sign law for `smulBin`: `smulBin a (-x) = (- ·) '' smulBin a x`. -/
theorem smulBin_neg_right (a : G) (x : M) :
    smulBin (m := m) (n := n) a (-x) = (- ·) '' smulBin (m := m) (n := n) a x := by
  rw [show smulBin (m := m) (n := n) a (-x) =
      ⋃ y ∈ ({-x} : Set M), smulBin (m := m) (n := n) a y from
        (Set.biUnion_singleton (-x) _).symm,
    ← smulBin_neg_one (G := G) (m := m) (n := n) x, ← smulBin_nmulBin_assoc,
    CommKrasnerMnHyperring.nmulBin_comm a (-1), smulBin_nmulBin_assoc]
  ext z; simp only [Set.mem_iUnion, exists_prop, smulBin_neg_one, Set.mem_singleton_iff,
    Set.mem_image]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz.symm⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz.symm⟩⟩

private lemma appendLast_update {G : Type*} {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (a : Fin (n - 1) → G) (b x : G) :
    (fun k : Fin n ↦
        if hk : k.val < n - 1 then Function.update a i b ⟨k.val, hk⟩ else x) =
      Function.update (fun k : Fin n ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x)
        ⟨i.val, by have := i.isLt; omega⟩ b := by
  ext k; by_cases hk : k.val < n - 1
  · by_cases hki : k.val = i.val
    · have hke : k = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext hki
      rw [hke]; simp
    · have hke : k ≠ ⟨i.val, by have := i.isLt; omega⟩ := fun h ↦ hki (congrArg Fin.val h)
      have hkie : (⟨k.val, hk⟩ : Fin (n - 1)) ≠ i := fun h ↦ hki (congrArg Fin.val h)
      simp [hk, Function.update_of_ne hkie, Function.update_of_ne hke]
  · have hke : k ≠ ⟨i.val, by have := i.isLt; omega⟩ := fun h ↦ hk (h ▸ i.isLt)
    simp [hk, Function.update_of_ne hke]

/-- Negating any scalar slot `i : Fin (n - 1)` of `smulN` negates the resulting subset. -/
theorem smulN_neg_at (i : Fin (n - 1)) (a : Fin (n - 1) → G) (x : M) :
    smulN m (Function.update a i (-a i)) x = (- ·) '' smulN m a x := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  rw [smulN_eq_smulBin_nmul, smulN_eq_smulBin_nmul]
  let w : Fin n → G := fun k ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1
  let i' : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  have hwi : -w i' = -a i := by simp [w, i', i.isLt]
  rw [appendLast_update hn i a (-a i) 1, ← hwi, CommKrasnerMnHyperring.nmul_neg_at i' w,
    smulBin_neg_left]

/-- Negating the module element negates the resulting subset under `smulN`:
`smulN m a (-x) = (- ·) '' smulN m a x`. -/
theorem smulN_neg_right (a : Fin (n - 1) → G) (x : M) :
    smulN m a (-x) = (- ·) '' smulN m a x := by
  rw [smulN_eq_smulBin_nmul, smulN_eq_smulBin_nmul, smulBin_neg_right]

/-- Decomposition of `smulN m a x` as a right fold of `smulBin` along `List.ofFn a`. -/
theorem smulN_eq_foldr_smulBin (a : Fin (n - 1) → G) (x : M) :
    smulN m a x =
      (List.ofFn a).foldr (fun r S ↦ ⋃ y ∈ S, smulBin (m := m) (n := n) r y) {x} := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let w : Fin n → G := fun k ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1
  have hnmul : NaryMul.nmul w =
      (List.ofFn a).foldr (CommKrasnerMnHyperring.nmulBin (n := n)) 1 := by
    rw [CommKrasnerMnHyperring.nmul_eq_list_foldr]
    have hof : List.ofFn w = List.ofFn a ++ [1] := by
      rw [List.ofFn_congr (by omega : n = (n - 1) + 1) w, List.ofFn_succ', List.concat_eq_append]
      refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun k ↦ ?_)) ?_
      · simp [w, k.isLt]
      · simp [w]
    rw [hof, CommKrasnerMnHyperring.list_foldr_nmulBin_snoc, CommKrasnerMnHyperring.nmulBin_one]
  have hfold : ∀ l : List G,
      smulBin (m := m) (n := n) (l.foldr (CommKrasnerMnHyperring.nmulBin (n := n)) 1) x =
        l.foldr (fun r S ↦ ⋃ y ∈ S, smulBin (m := m) (n := n) r y) {x} := fun l ↦ by
    induction l with
    | nil => simp
    | cons r rs ih => simp only [List.foldr_cons, smulBin_nmulBin_assoc, ih]
  rw [smulN_eq_smulBin_nmul, show (fun k : Fin n ↦
    if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1) = w from rfl, hnmul, hfold]

/-- Permutation invariance of `smulN` in a unital `(m, n)`-hypermodule. -/
theorem smulN_perm (a : Fin (n - 1) → G) (σ : Equiv.Perm (Fin (n - 1))) (x : M) :
    smulN m (a ∘ σ) x = smulN m a x := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  rw [smulN_eq_smulBin_nmul, smulN_eq_smulBin_nmul]
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ if hk : k.val < n - 1 then ⟨(σ ⟨k.val, hk⟩).val, by omega⟩ else k
      invFun := fun k ↦ if hk : k.val < n - 1 then ⟨(σ.symm ⟨k.val, hk⟩).val, by omega⟩ else k
      left_inv := fun k ↦ by
        by_cases hk : k.val < n - 1
        · simp [hk, (σ ⟨k.val, hk⟩).isLt]
        · simp [hk]
      right_inv := fun k ↦ by
        by_cases hk : k.val < n - 1
        · simp [hk, (σ.symm ⟨k.val, hk⟩).isLt]
        · simp [hk] }
  have hcomp : (fun k : Fin n ↦ if hk : k.val < n - 1 then (a ∘ σ) ⟨k.val, hk⟩ else 1) =
      (fun k : Fin n ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 1) ∘ τ := by
    ext k; by_cases hk : k.val < n - 1
    · simp [τ, hk, (σ ⟨k.val, hk⟩).isLt]
    · simp [τ, hk]
  rw [hcomp, CommNarySemigroup.nmul_perm]

end Unital

/-! #### Regular `(m, n)`-Hypermodule `NaryHypermodule.self` -/

private lemma biUnion_singleton_eq_image {α : Type*} (s : Set α) (f : α → α) :
    (⋃ x ∈ s, ({f x} : Set α)) = f '' s := by
  ext y; simp [eq_comm]

/-- The regular `(m, n)`-hypermodule of a `CommKrasnerMnHyperring G m n` acting on itself via
singleton `n`-ary multiplication `smulN a x = {nmul (a₀, ..., aₙ₋₂, x)}`. -/
instance self (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    NaryHypermodule G G m n where
  smulN a x := {NaryMul.nmul fun k : Fin n ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x}
  smulN_nonempty _ _ := Set.singleton_nonempty _
  smulN_haddN a u := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let last : Fin n := ⟨n - 1, by omega⟩
    let w : Fin n → G := fun k ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else 0
    have hupd : ∀ x : G, (fun k : Fin n ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x) =
        Function.update w last x := fun x ↦ by
      ext k; have hk := k.isLt; by_cases hlt : k.val < n - 1
      · have hne : k ≠ last := fun h ↦ by have hv := congrArg Fin.val h; dsimp [last] at hv; omega
        simp [w, hlt, Function.update_of_ne hne]
      · have heq : k = last := Fin.ext (by dsimp [last]; omega)
        subst heq; simp [last]
    simp_rw [hupd]
    rw [biUnion_singleton_eq_image, haddNSet_singleton]
    exact CommKrasnerMnHyperring.nmul_haddN_at last w u
  haddN_smulN i a u x := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let w : Fin n → G := fun k ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x
    let i' : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    simp_rw [appendLast_update hn i a _ x]
    rw [biUnion_singleton_eq_image, haddNSet_singleton]
    exact CommKrasnerMnHyperring.nmul_haddN_at i' w u
  nmul_smulN i a x := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let v : Fin (n + (n - 1)) → G := fun r ↦
      if hr : r.val < 2 * (n - 1) then a ⟨r.val, hr⟩ else x
    have hin_i : NaryHyper.innerSlice n ⟨i.val, by have := i.isLt; omega⟩ v =
        fun l : Fin n ↦ a ⟨i.val + l.val, by have := i.isLt; have := l.isLt; omega⟩ := by
      ext l; simp [v, show i.val + l.val < 2 * (n - 1) by
        have := i.isLt; have := l.isLt; omega]
    have hout_i : ∀ y : G, NaryHyper.outerSlice n ⟨i.val, by have := i.isLt; omega⟩ y v =
        fun k : Fin n ↦ if hk : k.val < n - 1 then
          if k.val < i.val then a ⟨k.val, by have := i.isLt; omega⟩
          else if k.val = i.val then y
          else a ⟨k.val + (n - 1), by omega⟩
        else x := fun y ↦ by
      ext k; have hk := k.isLt; have hi := i.isLt
      simp only [NaryHyper.outerSlice_apply, v]
      split_ifs <;> first | rfl | omega
    have hin_last : NaryHyper.innerSlice n ⟨n - 1, by omega⟩ v =
        fun l : Fin n ↦ if hl : l.val < n - 1 then
          a ⟨(n - 1) + l.val, by omega⟩
        else x := by
      ext l; have hl := l.isLt; simp only [NaryHyper.innerSlice_apply, v]
      split_ifs <;> first | rfl | omega
    have hout_last : ∀ z : G, NaryHyper.outerSlice n ⟨n - 1, by omega⟩ z v =
        fun k : Fin n ↦ if hk : k.val < n - 1 then
          a ⟨k.val, by omega⟩
        else z := fun z ↦ by
      ext k; have hk := k.isLt; simp only [NaryHyper.outerSlice_apply, v]
      split_ifs <;> first | rfl | omega
    have hassoc := NarySemigroup.nmul_assoc
      ⟨i.val, by have := i.isLt; omega⟩ ⟨n - 1, by omega⟩ v
    rw [hin_i, hout_i, hin_last, hout_last] at hassoc
    rw [Set.biUnion_singleton]
    exact congrArg singleton hassoc
  smulN_zero_left {a} i x hi := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    congr 1
    exact NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (i := ⟨i.val, by have := i.isLt; omega⟩)
      (by simp [i.isLt, hi])

/-- Evaluation of `smulN` on the regular `(m, n)`-hypermodule `NaryHypermodule.self G m n`. -/
theorem self_smulN_eq {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    (a : Fin (n - 1) → G) (x : G) :
    smulN (M := G) m a x =
      {NaryMul.nmul fun k : Fin n ↦ if hk : k.val < n - 1 then a ⟨k.val, hk⟩ else x} := rfl

/-- Evaluation of `smulBin` on `NaryHypermodule.self G m n`: `smulBin a x = {nmulBin a x}`. -/
theorem self_smulBin_eq {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n] (a x : G) :
    smulBin (M := G) (m := m) (n := n) a x =
      {CommKrasnerMnHyperring.nmulBin (n := n) a x} := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  rw [smulBin_def, self_smulN_eq, CommKrasnerMnHyperring.nmulBin_def,
    ← CommNarySemigroup.nmul_swap (NaryHyper.pairPad (n := n) 1 a x)
      ⟨1, by omega⟩ ⟨n - 1, by omega⟩, pairPad_comp_swap_one_last hn]
  refine congrArg singleton (congrArg NaryMul.nmul (funext fun k ↦ ?_))
  by_cases hk : k.val < n - 1
  · simp [hk, NaryHyper.singlePad_apply, show k.val ≠ n - 1 by omega]
  · have hkn : k.val = n - 1 := by have := k.isLt; omega
    simp [hkn, show n - 1 ≠ 0 by omega]

/-- The regular `(m, n)`-hypermodule `NaryHypermodule.self G m n` is unital. -/
instance self_isUnital (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    IsUnital G G m n where
  smulN_one x := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [self_smulN_eq]
    have hupd : (fun k : Fin n ↦ if _ : k.val < n - 1 then (1 : G) else x) =
        Function.update (fun _ ↦ (1 : G)) last x := by
      ext k; have hk := k.isLt; split_ifs with hlt
      · have hne : k ≠ last := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [last] at hv; omega
        simp [Function.update_of_ne hne]
      · have heq : k = last := Fin.ext (by dsimp [last]; omega)
        subst heq; simp
    rw [hupd, CommKrasnerMnHyperring.nmul_one_at]

end NaryHypermodule
end NaryHyper

end
