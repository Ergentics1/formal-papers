module

public import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.Closure
public import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.ConstructibleBound

/-!
# Jensen's $J$-Hierarchy, the Lévy Hierarchy, and $\Sigma_n$-Projecta
Ronald Jensen's fine-structural constructible hierarchy $(J_\alpha)_{\alpha \in \mathrm{On}}$, its
inner-model theorem, the recursive Lévy $\Sigma_n / \Pi_n$ syntactic hierarchy, boldface
$\boldsymbol{\Sigma}_n(M)$ / $\boldsymbol{\Pi}_n(M)$ / $\boldsymbol{\Delta}_n(M)$ definability, and
Jensen's $\Sigma_n$-projecta $\rho_n(M)$ over `ZFSet.{u}` and `ZFClass.{u}`:
1. **Jensen's hierarchy (`ZFSet.jensen`, `ZFSet.jensenClass`)**: ordinal recursion with
   $J_0 = \emptyset$, $J_{\alpha + 1} = \mathrm{rud}(J_\alpha \cup \{J_\alpha\})$, limit unions,
   and $J = \bigcup_{\alpha \in \mathrm{On}} J_\alpha$.
2. **Stage calculus, cardinalities, reflection, and inner-model theorem**: transitivity,
   `IsRudClosedSet` for $\alpha > 0$, cumulative filtration, $J_1 = V_\omega = L_\omega$, ordinal
   trace and rank $\omega \cdot \alpha$, $|J_\alpha| = \max(\aleph_0, |\alpha|)$,
   $J_2 \subsetneq V_{\omega + \omega}$, club reflection, and `ZFSet.isInnerModel_jensenClass`.
3. **Recursive Lévy hierarchy and $\Sigma_n$-projecta**: `IsLevySigma` / `IsLevyPi`, boldface
   definability `IsBoldfaceSigmaDef` / `IsBoldfacePiDef` / `IsBoldfaceDeltaDef`, `sigmaProjectum`,
   antitonicity, amenability criteria, $\rho_0(J_\alpha) = \omega \cdot \alpha$,
   $\rho_n(J_1) = \omega$, and $\rho_0(\omega + 1) \le 2 < \omega + 1$.

## Main declarations
* `ZFSet.jensen`, `ZFSet.jensen_def`, `ZFSet.jensen_zero`, `ZFSet.jensen_add_one`,
  `ZFSet.jensen_of_isSuccLimit`, `ZFSet.jensenClass`, `ZFSet.jensenClass_def`,
  `ZFSet.mem_jensenClass_iff`.
* `ZFSet.isTransitive_jensen`, `ZFSet.isRudClosedSet_jensen_of_pos`, `ZFSet.jensen_mem_of_lt`,
  `ZFSet.jensen_subset_of_le`, `ZFSet.jensen_strictMono`, `ZFSet.jensen_injective`,
  `ZFSet.isCumulativeFiltration_jensen`, `ZFSet.jensen_one`,
  `ZFSet.jensen_one_eq_constructible_omega0`, `ZFSet.sep_isOrdinal_jensen`,
  `ZFSet.toZFSet_mem_jensen_iff`, `ZFSet.rank_jensen`, `ZFSet.card_jensen_of_pos`,
  `ZFSet.card_jensen_of_omega0_le`, `ZFSet.jensen_two_ssubset_vonNeumann_omega0_add_omega0`,
  `ZFSet.exists_isSuccLimit_gt_reflectsFormulas_jensen`, `ZFSet.isClub_reflectsFormulas_jensen`,
  `ZFSet.isTransitiveClass_jensenClass`, `ZFSet.isAlmostUniversal_jensenClass`,
  `ZFSet.isRudimentaryClosed_jensenClass`, `ZFSet.satisfiesComprehension_jensenClass`,
  `ZFSet.satisfiesPowerset_jensenClass`, `ZFSet.satisfiesReplacement_jensenClass`,
  `ZFSet.isZFModel_jensenClass`, `ZFSet.isInnerModel_jensenClass`,
  `ZFSet.jensenClass_notCMem_univ`, `ZFSet.not_isInnerModel_jensen`.
* `PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma`,
  `PaperLib.SetTheory.FineStructureDeterminacy.IsLevyPi`,
  `PaperLib.SetTheory.FineStructureDeterminacy.isLevySigma_zero_iff`,
  `PaperLib.SetTheory.FineStructureDeterminacy.isLevyPi_zero_iff`,
  `PaperLib.SetTheory.FineStructureDeterminacy.isLevySigma_one_iff`,
  `PaperLib.SetTheory.FineStructureDeterminacy.isLevyPi_one_iff`,
  `PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma.mono`,
  `PaperLib.SetTheory.FineStructureDeterminacy.IsLevyPi.mono`.
* `ZFSet.IsBoldfaceSigmaDef`, `ZFSet.IsBoldfacePiDef`, `ZFSet.IsBoldfaceDeltaDef`,
  `ZFSet.IsBoldfaceSigmaDef.mono`, `ZFSet.sigmaProjectum`, `ZFSet.sigmaProjectum_def`,
  `ZFSet.sigmaProjectum_le_rank`, `ZFSet.sigmaProjectum_anti`, `ZFSet.sigmaProjectum_eq_rank_iff`,
  `ZFSet.sigmaProjectum_eq_rank_iff_of_isTransitive`,
  `ZFSet.sigmaProjectum_zero_jensen`, `ZFSet.sigmaProjectum_jensen_one`,
  `ZFSet.sigmaProjectum_zero_omega0_add_one_le_two`,
  `ZFSet.sigmaProjectum_zero_omega0_add_one_lt_rank`.
-/

@[expose] public section

universe u u'

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 1. Jensen's Hierarchy, Stage Calculus, and Inner-Model Theorem -/

namespace ZFSet

open scoped ZFClass

/-- *Jensen's constructible hierarchy* `jensen o` ($J_o$), defined by ordinal recursion with
$J_0 = \emptyset$, $J_{\alpha + 1} = \mathrm{rud}(J_\alpha \cup \{J_\alpha\})$, and
$J_\lambda = \bigcup_{\beta < \lambda} J_\beta$ at limit ordinals $\lambda$. -/
noncomputable def jensen (o : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn o ∅ (fun _ Jα ↦ rudClosure (insert Jα Jα))
    (fun a _ IH ↦ ⋃ b : Set.Iio a, IH b.1 b.2)

/-- Definitional formula for `ZFSet.jensen`. -/
theorem jensen_def (o : Ordinal.{u}) :
    jensen o =
      Ordinal.limitRecOn o ∅ (fun _ Jα ↦ rudClosure (insert Jα Jα))
        (fun a _ IH ↦ ⋃ b : Set.Iio a, IH b.1 b.2) := rfl

/-- Stage `0` of Jensen's hierarchy is empty: $J_0 = \emptyset$. -/
@[simp] theorem jensen_zero : jensen (0 : Ordinal.{u}) = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor stage of Jensen's hierarchy:
$J_{o + 1} = \mathrm{rud}(J_o \cup \{J_o\})$. -/
@[simp] theorem jensen_add_one (o : Ordinal.{u}) :
    jensen (o + 1) = rudClosure (insert (jensen o) (jensen o)) :=
  Ordinal.limitRecOn_add_one o _ _ _

/-- Limit stage of Jensen's hierarchy: $J_o = \bigcup_{b < o} J_b$ for any limit ordinal `o`. -/
theorem jensen_of_isSuccLimit {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    jensen o = ⋃ b : Set.Iio o, jensen b.1 :=
  Ordinal.limitRecOn_limit o _ _ _ ho

/-- *Jensen's constructible universe* `jensenClass` ($J = \bigcup_{o \in \mathrm{On}} J_o$),
viewed as a `ZFClass.{u}`. -/
noncomputable def jensenClass : ZFClass.{u} :=
  ⋃ o : Ordinal.{u}, (jensen o : ZFClass.{u})

/-- Definitional formula for `ZFSet.jensenClass`. -/
theorem jensenClass_def :
    jensenClass.{u} = ⋃ o : Ordinal.{u}, (jensen o : ZFClass.{u}) := rfl

/-- Membership in `ZFSet.jensenClass` holds iff the set belongs to `jensen o` for some ordinal
`o`. -/
@[simp, grind =] theorem mem_jensenClass_iff {x : ZFSet.{u}} :
    x ∈ jensenClass.{u} ↔ ∃ o : Ordinal.{u}, x ∈ jensen o := Set.mem_iUnion

/-- Every stage `jensen α` of Jensen's hierarchy is transitive. -/
theorem isTransitive_jensen (α : Ordinal.{u}) : (jensen α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one _ ih => rw [jensen_add_one]; exact ih.isTransitive_rudClosure_insert
  | limit _ hγ ih => rw [jensen_of_isSuccLimit hγ]; exact IsTransitive.iUnion fun b ↦ ih b.1 b.2

/-- Strict stage membership: if `α < β`, then `jensen α ∈ jensen β`. -/
@[gcongr] theorem jensen_mem_of_lt {α β : Ordinal.{u}} (h : α < β) : jensen α ∈ jensen β := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (not_lt_bot h).elim
  | add_one _ ih =>
    rw [jensen_add_one]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp h) with hlt | rfl
    · exact subset_rudClosure _ (mem_insert_of_mem _ (ih hlt))
    · exact subset_rudClosure _ (mem_insert _ _)
  | limit γ hγ ih =>
    rw [jensen_of_isSuccLimit hγ]
    exact mem_iUnion.mpr ⟨⟨α + 1, hγ.succ_lt h⟩,
      ih (α + 1) (hγ.succ_lt h) (lt_add_of_pos_right α zero_lt_one)⟩

/-- Stage monotonicity: if `α ≤ β`, then `jensen α ⊆ jensen β`. -/
@[gcongr] theorem jensen_subset_of_le {α β : Ordinal.{u}} (h : α ≤ β) : jensen α ⊆ jensen β := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact subset_rfl
  · exact (isTransitive_jensen β).subset_of_mem (jensen_mem_of_lt hlt)

/-- Every nonzero stage `jensen α` (`0 < α`) is rudimentarily closed (`IsRudClosedSet`). -/
theorem isRudClosedSet_jensen_of_pos {α : Ordinal.{u}} (hα : 0 < α) :
    (jensen α).IsRudClosedSet := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl 0 hα).elim
  | add_one _ _ => rw [jensen_add_one]; exact isRudClosedSet_rudClosure _
  | limit γ hγ ih =>
    refine isRudClosedSet_iff.mpr fun n c xs hxs ↦ ?_
    have hmem : ∀ i : Fin n, ∃ b : Set.Iio γ, xs i ∈ jensen b.1 := fun i ↦ by
      have hi := hxs i; rw [jensen_of_isSuccLimit hγ, mem_iUnion] at hi; exact hi
    choose bs hbs using hmem
    have h1lt : (1 : Ordinal.{u}) < γ := by simpa [Order.succ_eq_add_one] using hγ.succ_lt hα
    let β : Ordinal.{u} := max 1 (Finset.univ.sup fun i ↦ (bs i).1)
    have hβ_lt : β < γ := max_lt h1lt
      ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hα.ne')).mpr fun i _ ↦ (bs i).2)
    have hβ_pos : 0 < β := zero_lt_one.trans_le (le_max_left _ _)
    have hxs_β : ∀ i : Fin n, xs i ∈ jensen β := fun i ↦
      jensen_subset_of_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) (hbs i)
    rw [jensen_of_isSuccLimit hγ]
    exact mem_iUnion.mpr ⟨⟨β, hβ_lt⟩, isRudClosedSet_iff.mp (ih β hβ_lt hβ_pos) c xs hxs_β⟩

/-- Strict subset inclusion: if `α < β`, then `jensen α ⊂ jensen β`. -/
theorem jensen_ssubset_of_lt {α β : Ordinal.{u}} (h : α < β) : jensen α ⊂ jensen β :=
  ssubset_iff_subset_ne.mpr ⟨jensen_subset_of_le h.le, fun heq ↦ by
    have hm := jensen_mem_of_lt h; rw [heq] at hm; exact mem_irrefl _ hm⟩

/-- Strict monotonicity of `ZFSet.jensen` with respect to subset inclusion. -/
theorem jensen_strictMono : StrictMono jensen.{u} := fun _ _ h ↦ jensen_ssubset_of_lt h

/-- Injectivity of `ZFSet.jensen`. -/
theorem jensen_injective : Function.Injective jensen.{u} := jensen_strictMono.injective

/-- Equality of Jensen stages reduces to equality of their ordinal indices. -/
@[simp] theorem jensen_inj {α β : Ordinal.{u}} : jensen α = jensen β ↔ α = β :=
  jensen_injective.eq_iff

/-- `jensen α ⊆ jensen β` holds if and only if `α ≤ β`. -/
@[simp] theorem jensen_subset_jensen_iff {α β : Ordinal.{u}} :
    jensen α ⊆ jensen β ↔ α ≤ β := jensen_strictMono.le_iff_le

/-- `jensen α ∈ jensen β` holds if and only if `α < β`. -/
@[simp] theorem jensen_mem_jensen_iff {α β : Ordinal.{u}} :
    jensen α ∈ jensen β ↔ α < β := by
  refine ⟨fun h ↦ lt_of_not_ge fun hba ↦ ?_, jensen_mem_of_lt⟩
  exact mem_irrefl (jensen α) (jensen_subset_of_le hba h)

/-- Every stage `jensen α` is an element of `jensenClass`. -/
theorem jensen_mem_jensenClass (α : Ordinal.{u}) : jensen α ∈ jensenClass.{u} :=
  mem_jensenClass_iff.mpr ⟨α + 1, jensen_mem_of_lt (lt_add_of_pos_right α zero_lt_one)⟩

/-- `ZFSet.jensen` is a continuous cumulative filtration of `ZFSet.jensenClass`. -/
theorem isCumulativeFiltration_jensen :
    ZFClass.IsCumulativeFiltration jensen.{u} jensenClass.{u} :=
  ZFClass.isCumulativeFiltration_iff.mpr ⟨jensen_strictMono.monotone,
    fun _ ho ↦ jensen_of_isSuccLimit ho, jensenClass_def.symm⟩

/-- Stage `1` of Jensen's hierarchy equals `vonNeumann Ordinal.omega0` ($J_1 = V_\omega$). -/
@[simp] theorem jensen_one : jensen (1 : Ordinal.{u}) = vonNeumann Ordinal.omega0 := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, jensen_add_one, jensen_zero]
  have hsub : insert (∅ : ZFSet.{u}) ∅ ⊆ vonNeumann Ordinal.omega0 := fun z hz ↦ by
    rcases mem_insert_iff.mp hz with rfl | hz'
    · exact isRudClosedSet_vonNeumann_omega0.empty_mem
    · exact (notMem_empty z hz').elim
  exact subset_antisymm (rudClosure_subset isRudClosedSet_vonNeumann_omega0 hsub)
    (rudClosure_empty ▸ rudClosure_mono (empty_subset _))

/-- Stage `1` of Jensen's hierarchy also coincides with `constructible Ordinal.omega0`
($J_1 = L_\omega$). -/
theorem jensen_one_eq_constructible_omega0 :
    jensen (1 : Ordinal.{u}) = constructible Ordinal.omega0 := by
  rw [jensen_one, constructible_omega0]

private lemma rank_le_and_toZFSet_subset_jensen (α : Ordinal.{u}) :
    (jensen α).rank ≤ Ordinal.omega0 * α ∧
      (Ordinal.omega0 * α).toZFSet ⊆ jensen α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    obtain ⟨hrk, hsub⟩ := ih
    have hmul : Ordinal.omega0 * (γ + 1) = Ordinal.omega0 * γ + Ordinal.omega0 := by
      rw [mul_add, mul_one]
    have hrk' : (jensen (γ + 1)).rank ≤ Ordinal.omega0 * (γ + 1) := by
      rw [jensen_add_one, hmul, rank_le_iff]
      intro z hz
      obtain ⟨_, c, xs, hxs, rfl⟩ := mem_rudClosure_iff_exists_rudCode.mp hz
      have hxs_rk : ∀ i, (xs i).rank ≤ Ordinal.omega0 * γ := fun i ↦
        (mem_insert_iff.mp (hxs i)).elim (fun h ↦ h ▸ hrk) fun h ↦ (rank_lt_of_mem h).le.trans hrk
      exact (c.eval_rank_le hxs_rk).trans_lt
        ((add_lt_add_iff_left (Ordinal.omega0 * γ)).mpr (Ordinal.natCast_lt_omega0 c.rankBound))
    refine ⟨hrk', ?_⟩
    have hsep_eq : (jensen γ).sep IsOrdinal = (Ordinal.omega0 * γ).toZFSet := by
      ext z; rw [mem_sep]
      refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨hsub hz, (isOrdinal_toZFSet _).mem hz⟩⟩
      rw [← hord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((rank_lt_of_mem hz).trans_le hrk)
    have hord_mem : (Ordinal.omega0 * γ).toZFSet ∈ jensen (γ + 1) := by
      have heq : (jensen γ).sep (fun z ↦ thetaOrd.Realize Empty.elim (Fin.cons z finZeroElim)) =
          (Ordinal.omega0 * γ).toZFSet := by
        rw [← hsep_eq]; ext z; simp only [mem_sep]
        exact and_congr_right fun _ ↦ realize_thetaOrd_zfSet_iff z
      rw [← heq, jensen_add_one]
      exact (isRudClosedSet_rudClosure _).sep_mem_of_isDelta0
        (subset_rudClosure _ (mem_insert _ _)) (fun i ↦ i.elim0) isDelta0_thetaOrd
    have hnat_mem : ∀ k : ℕ, (Ordinal.omega0 * γ + k).toZFSet ∈ jensen (γ + 1) := fun k ↦ by
      induction k with
      | zero => simpa using hord_mem
      | succ k ihk =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Ordinal.toZFSet_add_one]
        exact (isRudClosedSet_jensen_of_pos (lt_add_of_le_of_pos zero_le zero_lt_one)).succ_mem ihk
    intro z hz
    rw [hmul, Ordinal.mem_toZFSet_iff] at hz
    obtain ⟨ξ, hξ, rfl⟩ := hz
    obtain ⟨d, hd, hle⟩ := (Ordinal.lt_add_iff Ordinal.omega0_pos.ne').mp hξ
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hd
    have hlt_succ : ξ < Ordinal.omega0 * γ + ((k + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact hle.trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact (isTransitive_jensen (γ + 1)).mem_trans
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt_succ) (hnat_mem (k + 1))
  | limit γ hγ ih =>
    refine ⟨?_, ?_⟩
    · rw [jensen_of_isSuccLimit hγ, rank_le_iff]
      intro z hz; obtain ⟨b, hzb⟩ := mem_iUnion.mp hz
      exact (rank_lt_of_mem hzb).trans_le
        (((ih b.1 b.2).1).trans ((isNormal_mul_right Ordinal.omega0_pos).monotone b.2.le))
    · intro z hz; obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨β, hβγ, hξβ⟩ :=
        ((isNormal_mul_right Ordinal.omega0_pos).lt_iff_exists_lt hγ).mp hξ
      rw [jensen_of_isSuccLimit hγ]
      exact mem_iUnion.mpr ⟨⟨β, hβγ⟩, (ih β hβγ).2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξβ)⟩

/-- For every ordinal `α`, `(Ordinal.omega0 * α).toZFSet` is a subset of `jensen α`. -/
theorem toZFSet_mul_omega0_subset_jensen (α : Ordinal.{u}) :
    (Ordinal.omega0 * α).toZFSet ⊆ jensen α :=
  (rank_le_and_toZFSet_subset_jensen α).2

/-- The foundation rank of `jensen α` is `Ordinal.omega0 * α` ($\mathrm{rk}(J_\alpha) = \omega \cdot
\alpha$). -/
@[simp] theorem rank_jensen (α : Ordinal.{u}) : (jensen α).rank = Ordinal.omega0 * α :=
  le_antisymm (rank_le_and_toZFSet_subset_jensen α).1
    (by simpa using rank_mono (toZFSet_mul_omega0_subset_jensen α))

/-- Every stage `jensen α` lies inside `vonNeumann (Ordinal.omega0 * α)`. -/
theorem jensen_subset_vonNeumann (α : Ordinal.{u}) :
    jensen α ⊆ vonNeumann (Ordinal.omega0 * α) :=
  subset_vonNeumann.mpr (rank_jensen α).le

/-- Separating von Neumann ordinals inside `jensen α` recovers `(Ordinal.omega0 * α).toZFSet`:
$J_\alpha \cap \mathrm{On} = \omega \cdot \alpha$. -/
@[simp] theorem sep_isOrdinal_jensen (α : Ordinal.{u}) :
    (jensen α).sep IsOrdinal = (Ordinal.omega0 * α).toZFSet := by
  ext z; rw [mem_sep]
  refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨toZFSet_mul_omega0_subset_jensen α hz,
    (isOrdinal_toZFSet _).mem hz⟩⟩
  rw [← hord.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_jensen α ▸ rank_lt_of_mem hz)

/-- A von Neumann ordinal `ξ.toZFSet` belongs to `jensen α` iff `ξ < Ordinal.omega0 * α`. -/
@[simp] theorem toZFSet_mem_jensen_iff {ξ α : Ordinal.{u}} :
    ξ.toZFSet ∈ jensen α ↔ ξ < Ordinal.omega0 * α :=
  ⟨fun h ↦ by simpa [rank_jensen] using rank_lt_of_mem h,
    fun h ↦ toZFSet_mul_omega0_subset_jensen α (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)⟩

/-- Every von Neumann ordinal `α.toZFSet` belongs to `jensenClass` ($\mathrm{On} \subseteq J$). -/
theorem toZFSet_mem_jensenClass (α : Ordinal.{u}) : α.toZFSet ∈ jensenClass.{u} := by
  refine mem_jensenClass_iff.mpr ⟨α + 1, toZFSet_mem_jensen_iff.mpr ?_⟩
  calc α ≤ Ordinal.omega0 * α := (isNormal_mul_right Ordinal.omega0_pos).strictMono.id_le α
    _ < Ordinal.omega0 * (α + 1) :=
      (isNormal_mul_right Ordinal.omega0_pos).strictMono (lt_add_of_pos_right α zero_lt_one)

/-- `ZFSet.omega` belongs to `jensen 2` ($\omega \in J_2$). -/
theorem omega_mem_jensen_two : (omega : ZFSet.{u}) ∈ jensen (2 : Ordinal.{u}) := by
  rw [omega_eq_toZFSet_omega0, toZFSet_mem_jensen_iff,
    show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
  exact lt_add_of_pos_right _ Ordinal.omega0_pos

/-- `ZFSet.omega` belongs to `jensenClass` ($\omega \in J$). -/
theorem omega_mem_jensenClass : (omega : ZFSet.{u}) ∈ jensenClass.{u} :=
  mem_jensenClass_iff.mpr ⟨2, omega_mem_jensen_two⟩

/-- **Stage Cardinality of Jensen's Hierarchy**: for every ordinal `α > 0`,
`(jensen α).card = max ℵ₀ α.card`. -/
theorem card_jensen_of_pos {α : Ordinal.{u}} (hα : 0 < α) :
    (jensen α).card = max Cardinal.aleph0 α.card := by
  refine le_antisymm ?_ ?_
  · induction α using Ordinal.limitRecOn with
    | zero => exact (lt_irrefl 0 hα).elim
    | add_one γ ih =>
      rcases eq_or_lt_of_le (zero_le : 0 ≤ γ) with rfl | hγ_pos
      · rw [zero_add, jensen_one, card_vonNeumann, preBeth_omega]
        exact le_max_left _ _
      · have hcard_succ : max ℵ₀ (γ + 1).card = max ℵ₀ γ.card := by
          rw [Ordinal.card_add_one]
          rcases lt_or_ge γ.card ℵ₀ with hfin | hinf
          · rw [max_eq_left hfin.le,
              max_eq_left (add_lt_aleph0 hfin (by simp : (1 : Cardinal.{u}) < ℵ₀)).le]
          · rw [Cardinal.add_one_eq hinf]
        rw [jensen_add_one, hcard_succ]
        have hins : (insert (jensen γ) (jensen γ)).card ≤ max ℵ₀ γ.card :=
          card_insert_le.trans ((add_le_add_left (ih hγ_pos) 1).trans_eq
            (Cardinal.add_one_eq (le_max_left _ _)))
        exact (card_rudClosure_le _).trans (max_le (le_max_left _ _) hins)
    | limit γ hγ ih =>
      rw [jensen_of_isSuccLimit hγ]
      let g : Shrink.{u} (Set.Iio γ) → ZFSet.{u} :=
        fun i ↦ jensen ((equivShrink.{u} (Set.Iio γ)).symm i).1
      have hiU : (⋃ b : Set.Iio γ, jensen b.1) = ⋃ i, g i := by
        ext z; simp only [g, mem_iUnion]
        exact ⟨fun ⟨b, hb⟩ ↦ ⟨equivShrink.{u} (Set.Iio γ) b, by simpa using hb⟩,
          fun ⟨i, hi⟩ ↦ ⟨(equivShrink.{u} (Set.Iio γ)).symm i, hi⟩⟩
      rw [hiU]
      have hshrink : #(Shrink.{u} (Set.Iio γ)) = γ.card := by
        rw [← Cardinal.lift_inj.{u, u + 1}, lift_mk_shrink'', Ordinal.cardinalMk_Iio]
      let κ : Cardinal.{u} := max ℵ₀ γ.card
      have hκ_inf : ℵ₀ ≤ κ := le_max_left _ _
      have hbound : ∀ i, (g i).card ≤ κ := fun i ↦ by
        let β := ((equivShrink.{u} (Set.Iio γ)).symm i).1
        have hβγ : β < γ := ((equivShrink.{u} (Set.Iio γ)).symm i).2
        change (jensen β).card ≤ κ
        rcases eq_or_lt_of_le (zero_le : 0 ≤ β) with h0 | hβ_pos
        · rw [← h0, jensen_zero]; simp
        · exact (ih β hβγ hβ_pos).trans (max_le hκ_inf
            ((Ordinal.card_le_card hβγ.le).trans (le_max_right _ _)))
      refine (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u} (f := g)).trans ?_
      have hsum : (Cardinal.sum fun i ↦ (g i).card) ≤ #(Shrink.{u} (Set.Iio γ)) * κ := by
        simpa [Cardinal.sum_const'] using Cardinal.sum_le_sum (fun i ↦ (g i).card)
          (fun _ ↦ κ) hbound
      refine hsum.trans ?_
      rw [hshrink]
      exact (mul_le_mul' (le_max_right _ _) le_rfl).trans (Cardinal.mul_eq_self hκ_inf).le
  · have hsub := card_mono (toZFSet_mul_omega0_subset_jensen α)
    rw [Ordinal.card_toZFSet, Ordinal.card_mul, Ordinal.card_omega0,
      Cardinal.mul_eq_max_of_aleph0_le_left le_rfl (mt Ordinal.card_eq_zero.mp hα.ne')] at hsub
    exact hsub

/-- For every infinite ordinal `α ≥ ω`, `(jensen α).card = α.card`. -/
theorem card_jensen_of_omega0_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    (jensen α).card = α.card := by
  rw [card_jensen_of_pos (Ordinal.omega0_pos.trans_le hα),
    max_eq_right (Ordinal.aleph0_le_card.mpr hα)]

/-- Strict separation of $J_2$ from $V_{\omega + \omega}$:
`jensen 2 ⊂ vonNeumann (Ordinal.omega0 + Ordinal.omega0)`. -/
theorem jensen_two_ssubset_vonNeumann_omega0_add_omega0 :
    jensen (2 : Ordinal.{u}) ⊂ vonNeumann (Ordinal.omega0 + Ordinal.omega0) := by
  have hmul2 : Ordinal.omega0 * (2 : Ordinal.{u}) = Ordinal.omega0 + Ordinal.omega0 := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
  refine ssubset_iff_subset_ne.mpr ⟨hmul2 ▸ jensen_subset_vonNeumann 2, fun heq ↦ ?_⟩
  have hcard_j2 : (jensen (2 : Ordinal.{u})).card = ℵ₀ := by
    rw [card_jensen_of_pos zero_lt_two, max_eq_left]
    simp
  have hlt : (2 : Cardinal.{u}) ^ ℵ₀ ≤ (vonNeumann (Ordinal.omega0 + Ordinal.omega0)).card := by
    have hsub : vonNeumann (Ordinal.omega0 + 1) ⊆ vonNeumann (Ordinal.omega0 + Ordinal.omega0) :=
      vonNeumann_subset_of_le (add_le_add_right (one_le_iff_pos.mpr Ordinal.omega0_pos) _)
    have hpow : (vonNeumann (Ordinal.omega0 + 1)).card = (2 : Cardinal.{u}) ^ ℵ₀ := by
      rw [vonNeumann_add_one, card_powerset, card_vonNeumann, preBeth_omega]
    exact hpow ▸ card_mono hsub
  exact (Cardinal.cantor ℵ₀).not_ge (hlt.trans_eq (heq ▸ hcard_j2))

/-- **Montague–Lévy Reflection in $J$ (Limit Form)**: for any finite list `Φ` of bounded
$\mathcal{L}_{\in}$-formulas and `β : Ordinal.{u}`, there exists a limit ordinal `α > β` such that
`jensen α` reflects `Φ` in `jensenClass`. -/
theorem exists_isSuccLimit_gt_reflectsFormulas_jensen
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ZFClass.ReflectsFormulas Φ (isCumulativeFiltration_jensen.coe_subset α) :=
  isCumulativeFiltration_jensen.exists_isSuccLimit_gt_reflectsFormulas Φ β

/-- **Club Montague–Lévy Reflection in $J$**: `Φ`-reflecting stages along `jensen` form a club in
`Ordinal.{u}`. -/
theorem isClub_reflectsFormulas_jensen
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) : IsClub {α : Ordinal.{u} |
      ZFClass.ReflectsFormulas Φ (isCumulativeFiltration_jensen.coe_subset α)} :=
  isCumulativeFiltration_jensen.isClub_reflectsFormulas Φ

/-- Jensen's universe `jensenClass` is a transitive class. -/
theorem isTransitiveClass_jensenClass : ZFClass.IsTransitiveClass jensenClass.{u} :=
  ZFClass.isTransitiveClass_of_filtration isTransitive_jensen jensenClass_def.symm

/-- Jensen's universe `jensenClass` is almost universal. -/
theorem isAlmostUniversal_jensenClass : ZFClass.IsAlmostUniversal jensenClass.{u} :=
  ZFClass.isAlmostUniversal_of_filtration isCumulativeFiltration_jensen.monotone
    isCumulativeFiltration_jensen.iUnion_eq jensen_mem_jensenClass

/-- Jensen's universe `jensenClass` is rudimentarily closed as a class. -/
theorem isRudimentaryClosed_jensenClass : ZFClass.IsRudimentaryClosed jensenClass.{u} := by
  have hboth : ∀ {x y : ZFSet.{u}}, x ∈ jensenClass.{u} → y ∈ jensenClass.{u} →
      ∃ α : Ordinal.{u}, 0 < α ∧ x ∈ jensen α ∧ y ∈ jensen α := fun hx hy ↦ by
    obtain ⟨a, hxa⟩ := mem_jensenClass_iff.mp hx; obtain ⟨b, hyb⟩ := mem_jensenClass_iff.mp hy
    let α := max 1 (max a b)
    exact ⟨α, zero_lt_one.trans_le (le_max_left _ _),
      jensen_subset_of_le ((le_max_left a b).trans (le_max_right _ _)) hxa,
      jensen_subset_of_le ((le_max_right a b).trans (le_max_right _ _)) hyb⟩
  refine ZFClass.isRudimentaryClosed_iff.mpr
    ⟨mem_jensenClass_iff.mpr ⟨1, (isRudClosedSet_jensen_of_pos zero_lt_one).empty_mem⟩,
      omega_mem_jensenClass, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy; obtain ⟨α, hα, hxα, hyα⟩ := hboth hx hy
    exact mem_jensenClass_iff.mpr ⟨α, (isRudClosedSet_jensen_of_pos hα).upair_mem hxα hyα⟩
  · intro x hx; obtain ⟨a, hxa⟩ := mem_jensenClass_iff.mp hx
    exact mem_jensenClass_iff.mpr ⟨max 1 a, (isRudClosedSet_jensen_of_pos
      (zero_lt_one.trans_le (le_max_left _ _))).sUnion_mem
      (jensen_subset_of_le (le_max_right _ _) hxa)⟩
  · intro x y hx hy; obtain ⟨α, hα, hxα, hyα⟩ := hboth hx hy
    exact mem_jensenClass_iff.mpr ⟨α, (isRudClosedSet_jensen_of_pos hα).sdiff_mem hxα hyα⟩
  · intro x y hx hy; obtain ⟨α, hα, hxα, hyα⟩ := hboth hx hy
    exact mem_jensenClass_iff.mpr ⟨α, (isRudClosedSet_jensen_of_pos hα).prod_mem hxα hyα⟩

/-- **Relativized Comprehension in $J$**: `jensenClass` satisfies Comprehension. -/
theorem satisfiesComprehension_jensenClass : ZFClass.SatisfiesComprehension jensenClass.{u} := by
  refine ZFClass.satisfiesComprehension_iff.mpr fun x hx φ ↦ ?_
  obtain ⟨β, hxβ⟩ := mem_jensenClass_iff.mp hx
  obtain ⟨γ, hβγ, _, φ_γ, hφ_γ⟩ :=
    isCumulativeFiltration_jensen.exists_gt_restrict_formula_reflects φ (max 1 β)
  have hγ_pos : 0 < γ := (zero_lt_one.trans_le (le_max_left 1 β)).trans hβγ
  have hxγ : x ∈ jensen γ := jensen_subset_of_le ((le_max_right 1 β).trans hβγ.le) hxβ
  have hx_sub : x ⊆ jensen γ := (isTransitive_jensen γ).subset_of_mem hxγ
  let y_φ : ZFSet.{u} := (jensen γ).sep fun z ↦
    ∃ hz : z ∈ jensen γ, φ_γ.Realize (Sum.elim id ![⟨z, hz⟩])
  have hy_φ : y_φ ∈ (jensen γ).definablePowerset :=
    mem_definablePowerset_iff.mpr ⟨sep_subset, φ_γ, fun _ ↦ by simp [y_φ]⟩
  have hy_next : y_φ ∈ jensen (γ + 1) := by
    rw [jensen_add_one]; exact definablePowerset_subset_rudClosure_insert (jensen γ) hy_φ
  have hinter : x ∩ y_φ ∈ jensen (γ + 1) :=
    (isRudClosedSet_jensen_of_pos (hγ_pos.trans_le le_self_add)).inter_mem
      (jensen_subset_of_le le_self_add hxγ) hy_next
  have heq : x.sep (fun z ↦ ∃ hz : z ∈ jensenClass.{u},
      φ.Realize (Sum.elim id ![⟨z, hz⟩])) = x ∩ y_φ := by
    ext z; rw [mem_sep, mem_inter]; refine and_congr_right fun hzx ↦ ?_
    have hzγ : z ∈ jensen γ := hx_sub hzx
    have hzJ : z ∈ jensenClass.{u} := isCumulativeFiltration_jensen.mem_class hzγ
    have hincl : Set.inclusion (isCumulativeFiltration_jensen.coe_subset γ) ∘
        ![⟨z, hzγ⟩] = ![⟨z, hzJ⟩] := funext (Fin.forall_fin_one.mpr rfl)
    simp only [y_φ, mem_sep, hzγ, hzJ, exists_true_left, true_and, hφ_γ ![⟨z, hzγ⟩], hincl]
  exact mem_jensenClass_iff.mpr ⟨γ + 1, heq ▸ hinter⟩

/-- **Relativized Power Set in $J$**: `jensenClass` satisfies `ZFClass.SatisfiesPowerset`. -/
theorem satisfiesPowerset_jensenClass : ZFClass.SatisfiesPowerset jensenClass.{u} :=
  isAlmostUniversal_jensenClass.satisfiesPowerset isTransitiveClass_jensenClass
    satisfiesComprehension_jensenClass

/-- **Relativized Replacement in $J$**: `jensenClass` satisfies `ZFClass.SatisfiesReplacement`. -/
theorem satisfiesReplacement_jensenClass : ZFClass.SatisfiesReplacement jensenClass.{u} :=
  isAlmostUniversal_jensenClass.satisfiesReplacement satisfiesComprehension_jensenClass

/-- **Jensen's Theorem ($\mathrm{ZF}$-Model Form)**: `jensenClass` satisfies `ZFClass.IsZFModel`. -/
theorem isZFModel_jensenClass : ZFClass.IsZFModel jensenClass.{u} :=
  ZFClass.isZFModel_of_isAlmostUniversal isTransitiveClass_jensenClass
    isRudimentaryClosed_jensenClass isAlmostUniversal_jensenClass
    satisfiesComprehension_jensenClass

/-- **Jensen's Inner-Model Theorem**: `jensenClass` ($J$) is an inner model of $\mathrm{ZF}$. -/
theorem isInnerModel_jensenClass : ZFClass.IsInnerModel jensenClass.{u} :=
  ⟨isZFModel_jensenClass, isAlmostUniversal_jensenClass, toZFSet_mem_jensenClass⟩

/-- Jensen's constructible universe `jensenClass` is a proper class (not set-sized in `V`). -/
theorem jensenClass_notCMem_univ : jensenClass.{u} ᶜ∉ (.univ : ZFClass.{u}) :=
  isInnerModel_jensenClass.notCMem_univ

/-- No individual Jensen stage `(jensen o : ZFClass.{u})` is an inner model of $\mathrm{ZF}$. -/
@[simp] theorem not_isInnerModel_jensen (o : Ordinal.{u}) :
    ¬ ZFClass.IsInnerModel (jensen o : ZFClass.{u}) :=
  fun h ↦ (lt_irrefl (Ordinal.omega0 * o))
    (toZFSet_mem_jensen_iff.mp (h.toZFSet_mem (Ordinal.omega0 * o)))

end ZFSet

/-! ### 2. Recursive Lévy $\Sigma_n / \Pi_n$ Syntactic Hierarchy -/

namespace PaperLib.SetTheory.FineStructureDeterminacy

open FirstOrder.Language.BoundedFormula

/-- Positive existential bounded-quantifier closure step generating $\Sigma_{k+1}$ from $\Pi_k$. -/
inductive IsLevySigmaStep {α : Type u'} (P : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop) :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  /-- Every formula satisfying the base predicate `P` belongs to `IsLevySigmaStep P`. -/
  | of_base {n : ℕ} {φ : Language.set.BoundedFormula α n} : P φ → IsLevySigmaStep P φ
  /-- Closure under conjunction `φ₁ ⊓ φ₂`. -/
  | inf {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsLevySigmaStep P φ₁ → IsLevySigmaStep P φ₂ → IsLevySigmaStep P (φ₁ ⊓ φ₂)
  /-- Closure under disjunction `φ₁ ⊔ φ₂`. -/
  | sup {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsLevySigmaStep P φ₁ → IsLevySigmaStep P φ₂ → IsLevySigmaStep P (φ₁ ⊔ φ₂)
  /-- Closure under bounded universal quantification `bdAll b ψ`. -/
  | bdAll {n : ℕ} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevySigmaStep P ψ → IsLevySigmaStep P (bdAll b ψ)
  /-- Closure under bounded existential quantification `bdEx b ψ`. -/
  | bdEx {n : ℕ} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevySigmaStep P ψ → IsLevySigmaStep P (bdEx b ψ)
  /-- Closure under unbounded existential quantification `ψ.ex`. -/
  | ex {n : ℕ} {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevySigmaStep P ψ → IsLevySigmaStep P ψ.ex

/-- Positive universal bounded-quantifier closure step generating $\Pi_{k+1}$ from $\Sigma_k$. -/
inductive IsLevyPiStep {α : Type u'} (P : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop) :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  /-- Every formula satisfying the base predicate `P` belongs to `IsLevyPiStep P`. -/
  | of_base {n : ℕ} {φ : Language.set.BoundedFormula α n} : P φ → IsLevyPiStep P φ
  /-- Closure under conjunction `φ₁ ⊓ φ₂`. -/
  | inf {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsLevyPiStep P φ₁ → IsLevyPiStep P φ₂ → IsLevyPiStep P (φ₁ ⊓ φ₂)
  /-- Closure under disjunction `φ₁ ⊔ φ₂`. -/
  | sup {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsLevyPiStep P φ₁ → IsLevyPiStep P φ₂ → IsLevyPiStep P (φ₁ ⊔ φ₂)
  /-- Closure under bounded universal quantification `bdAll b ψ`. -/
  | bdAll {n : ℕ} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevyPiStep P ψ → IsLevyPiStep P (bdAll b ψ)
  /-- Closure under bounded existential quantification `bdEx b ψ`. -/
  | bdEx {n : ℕ} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevyPiStep P ψ → IsLevyPiStep P (bdEx b ψ)
  /-- Closure under unbounded universal quantification `ψ.all`. -/
  | all {n : ℕ} {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsLevyPiStep P ψ → IsLevyPiStep P ψ.all

/-- Monotonicity of `IsLevySigmaStep` in the base formula predicate `P`. -/
theorem IsLevySigmaStep.mono {α : Type u'}
    {P Q : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop}
    (hPQ : ∀ {n} {φ : Language.set.BoundedFormula α n}, P φ → Q φ)
    {n : ℕ} {φ : Language.set.BoundedFormula α n} (h : IsLevySigmaStep P φ) :
    IsLevySigmaStep Q φ := by
  induction h with
  | of_base hp => exact .of_base (hPQ hp)
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | bdAll b _ ih => exact .bdAll b ih
  | bdEx b _ ih => exact .bdEx b ih
  | ex _ ih => exact .ex ih

/-- Monotonicity of `IsLevyPiStep` in the base formula predicate `P`. -/
theorem IsLevyPiStep.mono {α : Type u'}
    {P Q : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop}
    (hPQ : ∀ {n} {φ : Language.set.BoundedFormula α n}, P φ → Q φ)
    {n : ℕ} {φ : Language.set.BoundedFormula α n} (h : IsLevyPiStep P φ) :
    IsLevyPiStep Q φ := by
  induction h with
  | of_base hp => exact .of_base (hPQ hp)
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | bdAll b _ ih => exact .bdAll b ih
  | bdEx b _ ih => exact .bdEx b ih
  | all _ ih => exact .all ih

mutual
/-- Recursive Lévy $\Sigma_k$ syntactic class on `Language.set.BoundedFormula α n`. -/
def IsLevySigma {α : Type u'} (k : ℕ) {n : ℕ} (φ : Language.set.BoundedFormula α n) : Prop :=
  match k with
  | 0 => φ.IsDelta0
  | m + 1 => IsLevySigmaStep (fun ψ ↦ IsLevyPi m ψ) φ

/-- Recursive Lévy $\Pi_k$ syntactic class on `Language.set.BoundedFormula α n`. -/
def IsLevyPi {α : Type u'} (k : ℕ) {n : ℕ} (φ : Language.set.BoundedFormula α n) : Prop :=
  match k with
  | 0 => φ.IsDelta0
  | m + 1 => IsLevyPiStep (fun ψ ↦ IsLevySigma m ψ) φ
end

/-- At level `0`, `IsLevySigma 0` coincides with `IsDelta0`. -/
@[simp, grind =] theorem isLevySigma_zero_iff {α : Type u'} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} : IsLevySigma 0 φ ↔ φ.IsDelta0 := Iff.rfl

/-- At level `0`, `IsLevyPi 0` coincides with `IsDelta0`. -/
@[simp, grind =] theorem isLevyPi_zero_iff {α : Type u'} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} : IsLevyPi 0 φ ↔ φ.IsDelta0 := Iff.rfl

/-- Recursive unfolding of `IsLevySigma (k + 1)`. -/
theorem isLevySigma_succ_iff {α : Type u'} {k n : ℕ} {φ : Language.set.BoundedFormula α n} :
    IsLevySigma (k + 1) φ ↔ IsLevySigmaStep (fun ψ ↦ IsLevyPi k ψ) φ := Iff.rfl

/-- Recursive unfolding of `IsLevyPi (k + 1)`. -/
theorem isLevyPi_succ_iff {α : Type u'} {k n : ℕ} {φ : Language.set.BoundedFormula α n} :
    IsLevyPi (k + 1) φ ↔ IsLevyPiStep (fun ψ ↦ IsLevySigma k ψ) φ := Iff.rfl

/-- At level `1`, `IsLevySigma 1` coincides with `IsSigma1`. -/
@[simp] theorem isLevySigma_one_iff {α : Type u'} {n : ℕ} {φ : Language.set.BoundedFormula α n} :
    IsLevySigma 1 φ ↔ φ.IsSigma1 := by
  rw [isLevySigma_succ_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_base hp => exact hp.isSigma1
    | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
    | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
    | bdAll b _ ih => exact .bdAll b ih
    | bdEx b _ ih => exact .bdEx b ih
    | ex _ ih => exact .ex ih
  · induction h with
    | of_isDelta0 h0 => exact .of_base h0
    | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
    | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
    | bdAll b _ ih => exact .bdAll b ih
    | bdEx b _ ih => exact .bdEx b ih
    | ex _ ih => exact .ex ih

/-- At level `1`, `IsLevyPi 1` coincides with `IsPi1`. -/
@[simp] theorem isLevyPi_one_iff {α : Type u'} {n : ℕ} {φ : Language.set.BoundedFormula α n} :
    IsLevyPi 1 φ ↔ φ.IsPi1 := by
  rw [isLevyPi_succ_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_base hs => exact hs.isPi1
    | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
    | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
    | bdAll b _ ih => exact .bdAll b ih
    | bdEx b _ ih => exact .bdEx b ih
    | all _ ih => exact .all ih
  · induction h with
    | of_isDelta0 h0 => exact .of_base h0
    | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
    | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
    | bdAll b _ ih => exact .bdAll b ih
    | bdEx b _ ih => exact .bdEx b ih
    | all _ ih => exact .all ih

/-- Every `IsLevyPi k` formula is `IsLevySigma (k + 1)`. -/
theorem IsLevyPi.isLevySigma_succ {α : Type u'} {k n : ℕ} {φ : Language.set.BoundedFormula α n}
    (h : IsLevyPi k φ) : IsLevySigma (k + 1) φ := .of_base h

/-- Every `IsLevySigma k` formula is `IsLevyPi (k + 1)`. -/
theorem IsLevySigma.isLevyPi_succ {α : Type u'} {k n : ℕ} {φ : Language.set.BoundedFormula α n}
    (h : IsLevySigma k φ) : IsLevyPi (k + 1) φ := .of_base h

/-- Closure of `IsLevySigma k` under conjunction `⊓` for every `k : ℕ`. -/
theorem IsLevySigma.inf {α : Type u'} {k n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    (h₁ : IsLevySigma k φ₁) (h₂ : IsLevySigma k φ₂) : IsLevySigma k (φ₁ ⊓ φ₂) := by
  cases k; exacts [IsDelta0.inf h₁ h₂, IsLevySigmaStep.inf h₁ h₂]

/-- Closure of `IsLevySigma k` under disjunction `⊔` for every `k : ℕ`. -/
theorem IsLevySigma.sup {α : Type u'} {k n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    (h₁ : IsLevySigma k φ₁) (h₂ : IsLevySigma k φ₂) : IsLevySigma k (φ₁ ⊔ φ₂) := by
  cases k; exacts [IsDelta0.sup h₁ h₂, IsLevySigmaStep.sup h₁ h₂]

/-- Closure of `IsLevySigma k` under bounded universal quantification `bdAll` for every `k : ℕ`. -/
theorem IsLevySigma.bdAll {α : Type u'} {k n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : IsLevySigma k ψ) :
    IsLevySigma k (BoundedFormula.bdAll b ψ) := by
  cases k; exacts [IsDelta0.bdAll b hψ, IsLevySigmaStep.bdAll b hψ]

/-- Closure of `IsLevySigma k` under bounded existential quantification `bdEx` for every `k : ℕ`. -/
theorem IsLevySigma.bdEx {α : Type u'} {k n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : IsLevySigma k ψ) :
    IsLevySigma k (BoundedFormula.bdEx b ψ) := by
  cases k; exacts [IsDelta0.bdEx b hψ, IsLevySigmaStep.bdEx b hψ]

/-- Closure of `IsLevySigma (k + 1)` under unbounded existential quantification `ex`. -/
theorem IsLevySigma.ex {α : Type u'} {k n : ℕ} {ψ : Language.set.BoundedFormula α (n + 1)}
    (hψ : IsLevySigma (k + 1) ψ) : IsLevySigma (k + 1) ψ.ex := IsLevySigmaStep.ex hψ

/-- Closure of `IsLevyPi k` under conjunction `⊓` for every `k : ℕ`. -/
theorem IsLevyPi.inf {α : Type u'} {k n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    (h₁ : IsLevyPi k φ₁) (h₂ : IsLevyPi k φ₂) : IsLevyPi k (φ₁ ⊓ φ₂) := by
  cases k; exacts [IsDelta0.inf h₁ h₂, IsLevyPiStep.inf h₁ h₂]

/-- Closure of `IsLevyPi k` under disjunction `⊔` for every `k : ℕ`. -/
theorem IsLevyPi.sup {α : Type u'} {k n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    (h₁ : IsLevyPi k φ₁) (h₂ : IsLevyPi k φ₂) : IsLevyPi k (φ₁ ⊔ φ₂) := by
  cases k; exacts [IsDelta0.sup h₁ h₂, IsLevyPiStep.sup h₁ h₂]

/-- Closure of `IsLevyPi k` under bounded universal quantification `bdAll` for every `k : ℕ`. -/
theorem IsLevyPi.bdAll {α : Type u'} {k n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : IsLevyPi k ψ) :
    IsLevyPi k (BoundedFormula.bdAll b ψ) := by
  cases k; exacts [IsDelta0.bdAll b hψ, IsLevyPiStep.bdAll b hψ]

/-- Closure of `IsLevyPi k` under bounded existential quantification `bdEx` for every `k : ℕ`. -/
theorem IsLevyPi.bdEx {α : Type u'} {k n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : IsLevyPi k ψ) :
    IsLevyPi k (BoundedFormula.bdEx b ψ) := by
  cases k; exacts [IsDelta0.bdEx b hψ, IsLevyPiStep.bdEx b hψ]

/-- Closure of `IsLevyPi (k + 1)` under unbounded universal quantification `all`. -/
theorem IsLevyPi.all {α : Type u'} {k n : ℕ} {ψ : Language.set.BoundedFormula α (n + 1)}
    (hψ : IsLevyPi (k + 1) ψ) : IsLevyPi (k + 1) ψ.all := IsLevyPiStep.all hψ

private lemma isLevySigma_and_pi_succ {α : Type u'} :
    ∀ k : ℕ, (∀ {n : ℕ} {φ : Language.set.BoundedFormula α n},
        IsLevySigma k φ → IsLevySigma (k + 1) φ) ∧
      (∀ {n : ℕ} {φ : Language.set.BoundedFormula α n},
        IsLevyPi k φ → IsLevyPi (k + 1) φ)
  | 0 => ⟨fun h ↦ .of_base h, fun h ↦ .of_base h⟩
  | k + 1 =>
    let ⟨ihS, ihP⟩ := isLevySigma_and_pi_succ k
    ⟨fun h ↦ IsLevySigmaStep.mono ihP h, fun h ↦ IsLevyPiStep.mono ihS h⟩

/-- Monotonicity of `IsLevySigma`: if `m ≤ n`, every $\Sigma_m$ formula is $\Sigma_n$. -/
theorem IsLevySigma.mono {α : Type u'} {m n k : ℕ} (hmn : m ≤ n)
    {φ : Language.set.BoundedFormula α k} (hφ : IsLevySigma m φ) : IsLevySigma n φ := by
  induction hmn with
  | refl => exact hφ
  | @step l _ ih => exact (isLevySigma_and_pi_succ l).1 ih

/-- Monotonicity of `IsLevyPi`: if `m ≤ n`, every $\Pi_m$ formula is $\Pi_n$. -/
theorem IsLevyPi.mono {α : Type u'} {m n k : ℕ} (hmn : m ≤ n)
    {φ : Language.set.BoundedFormula α k} (hφ : IsLevyPi m φ) : IsLevyPi n φ := by
  induction hmn with
  | refl => exact hφ
  | @step l _ ih => exact (isLevySigma_and_pi_succ l).2 ih

end PaperLib.SetTheory.FineStructureDeterminacy

namespace FirstOrder.Language.BoundedFormula

/-- Every `IsDelta0` formula belongs to `IsLevySigma k` for every `k : ℕ`. -/
theorem IsDelta0.isLevySigma {α : Type u'} {n : ℕ} {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (k : ℕ) : PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma k φ :=
  PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma.mono (Nat.zero_le k) hφ

/-- Every `IsDelta0` formula belongs to `IsLevyPi k` for every `k : ℕ`. -/
theorem IsDelta0.isLevyPi {α : Type u'} {n : ℕ} {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (k : ℕ) : PaperLib.SetTheory.FineStructureDeterminacy.IsLevyPi k φ :=
  PaperLib.SetTheory.FineStructureDeterminacy.IsLevyPi.mono (Nat.zero_le k) hφ

end FirstOrder.Language.BoundedFormula

/-! ### 3. Boldface $\boldsymbol{\Sigma}_n(M)$ Definability and Jensen's $\Sigma_n$-Projecta -/

namespace ZFSet

open PaperLib.SetTheory.FineStructureDeterminacy

/-- A subset `A ⊆ M` is *boldface $\boldsymbol{\Sigma}_n(M)$-definable* (`IsBoldfaceSigmaDef n M A`)
if it is defined over `(M, ∈)` by a Lévy $\Sigma_n$ formula `φ` with parameters in `M`. -/
def IsBoldfaceSigmaDef (n : ℕ) (M A : ZFSet.{u}) : Prop :=
  A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
    (φ : Language.set.BoundedFormula Empty (k + 1)),
    IsLevySigma n φ ∧ ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps)

/-- Definitional unfolding of `ZFSet.IsBoldfaceSigmaDef`. -/
theorem isBoldfaceSigmaDef_def (n : ℕ) (M A : ZFSet.{u}) :
    IsBoldfaceSigmaDef n M A = (A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
      (φ : Language.set.BoundedFormula Empty (k + 1)),
      IsLevySigma n φ ∧
        ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps)) :=
  rfl

/-- Characterization of `ZFSet.IsBoldfaceSigmaDef`. -/
@[simp, grind =] theorem isBoldfaceSigmaDef_iff {n : ℕ} {M A : ZFSet.{u}} :
    IsBoldfaceSigmaDef n M A ↔ A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
      (φ : Language.set.BoundedFormula Empty (k + 1)),
      IsLevySigma n φ ∧
        ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps) :=
  Iff.rfl

/-- A subset `A ⊆ M` is *boldface $\boldsymbol{\Pi}_n(M)$-definable* (`IsBoldfacePiDef n M A`)
if it is defined over `(M, ∈)` by a Lévy $\Pi_n$ formula `φ` with parameters in `M`. -/
def IsBoldfacePiDef (n : ℕ) (M A : ZFSet.{u}) : Prop :=
  A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
    (φ : Language.set.BoundedFormula Empty (k + 1)),
    IsLevyPi n φ ∧ ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps)

/-- Definitional unfolding of `ZFSet.IsBoldfacePiDef`. -/
theorem isBoldfacePiDef_def (n : ℕ) (M A : ZFSet.{u}) :
    IsBoldfacePiDef n M A = (A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
      (φ : Language.set.BoundedFormula Empty (k + 1)),
      IsLevyPi n φ ∧
        ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps)) := rfl

/-- Characterization of `ZFSet.IsBoldfacePiDef`. -/
@[simp, grind =] theorem isBoldfacePiDef_iff {n : ℕ} {M A : ZFSet.{u}} :
    IsBoldfacePiDef n M A ↔ A ⊆ M ∧ ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
      (φ : Language.set.BoundedFormula Empty (k + 1)),
      IsLevyPi n φ ∧ ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps) :=
  Iff.rfl

/-- A subset `A ⊆ M` is *boldface $\boldsymbol{\Delta}_n(M)$-definable* (`IsBoldfaceDeltaDef n M A`)
if it is both $\boldsymbol{\Sigma}_n(M)$-definable and $\boldsymbol{\Pi}_n(M)$-definable. -/
def IsBoldfaceDeltaDef (n : ℕ) (M A : ZFSet.{u}) : Prop :=
  IsBoldfaceSigmaDef n M A ∧ IsBoldfacePiDef n M A

/-- Definitional unfolding of `ZFSet.IsBoldfaceDeltaDef`. -/
theorem isBoldfaceDeltaDef_def (n : ℕ) (M A : ZFSet.{u}) :
    IsBoldfaceDeltaDef n M A = (IsBoldfaceSigmaDef n M A ∧ IsBoldfacePiDef n M A) := rfl

/-- Characterization of `ZFSet.IsBoldfaceDeltaDef`. -/
@[simp, grind =] theorem isBoldfaceDeltaDef_iff {n : ℕ} {M A : ZFSet.{u}} :
    IsBoldfaceDeltaDef n M A ↔ IsBoldfaceSigmaDef n M A ∧ IsBoldfacePiDef n M A := Iff.rfl

/-- Monotonicity of `IsBoldfaceSigmaDef` in the hierarchy level `n`. -/
theorem IsBoldfaceSigmaDef.mono {m n : ℕ} (hmn : m ≤ n) {M A : ZFSet.{u}}
    (hA : IsBoldfaceSigmaDef m M A) : IsBoldfaceSigmaDef n M A :=
  let ⟨hsub, k, ps, φ, hφ, hrel⟩ := hA; ⟨hsub, k, ps, φ, hφ.mono hmn, hrel⟩

/-- Monotonicity of `IsBoldfacePiDef` in the hierarchy level `n`. -/
theorem IsBoldfacePiDef.mono {m n : ℕ} (hmn : m ≤ n) {M A : ZFSet.{u}}
    (hA : IsBoldfacePiDef m M A) : IsBoldfacePiDef n M A :=
  let ⟨hsub, k, ps, φ, hφ, hrel⟩ := hA; ⟨hsub, k, ps, φ, hφ.mono hmn, hrel⟩

/-- Monotonicity of `IsBoldfaceDeltaDef` in the hierarchy level `n`. -/
theorem IsBoldfaceDeltaDef.mono {m n : ℕ} (hmn : m ≤ n) {M A : ZFSet.{u}}
    (hA : IsBoldfaceDeltaDef m M A) : IsBoldfaceDeltaDef n M A :=
  ⟨hA.1.mono hmn, hA.2.mono hmn⟩

/-- The empty set is $\boldsymbol{\Sigma}_n(M)$-definable over every set `M` and level `n`. -/
theorem isBoldfaceSigmaDef_empty (n : ℕ) (M : ZFSet.{u}) : IsBoldfaceSigmaDef n M ∅ :=
  ⟨empty_subset M, 0, finZeroElim, ⊥, BoundedFormula.isDelta0_bot.isLevySigma n, fun _ ↦ by simp⟩

/-- **Jensen's $\Sigma_n$-projectum** $\rho_n(M)$ of a ZFC set `M`, defined as the least ordinal in
`{M.rank} ∪ {ρ ≤ M.rank | ∃ A ⊆ ρ.toZFSet, IsBoldfaceSigmaDef n M A ∧ A ∉ M}`. -/
noncomputable def sigmaProjectum (n : ℕ) (M : ZFSet.{u}) : Ordinal.{u} :=
  sInf ({M.rank} ∪ {ρ : Ordinal.{u} |
    ρ ≤ M.rank ∧ ∃ A : ZFSet.{u}, A ⊆ ρ.toZFSet ∧ IsBoldfaceSigmaDef n M A ∧ A ∉ M})

/-- Definitional formula for `ZFSet.sigmaProjectum`. -/
theorem sigmaProjectum_def (n : ℕ) (M : ZFSet.{u}) :
    sigmaProjectum n M =
      sInf ({M.rank} ∪ {ρ : Ordinal.{u} |
        ρ ≤ M.rank ∧ ∃ A : ZFSet.{u}, A ⊆ ρ.toZFSet ∧ IsBoldfaceSigmaDef n M A ∧ A ∉ M}) := rfl

private noncomputable def projectumCandidates (n : ℕ) (M : ZFSet.{u}) : Set Ordinal.{u} :=
  {M.rank} ∪ {ρ : Ordinal.{u} |
    ρ ≤ M.rank ∧ ∃ A : ZFSet.{u}, A ⊆ ρ.toZFSet ∧ IsBoldfaceSigmaDef n M A ∧ A ∉ M}

private lemma rank_mem_projectumCandidates (n : ℕ) (M : ZFSet.{u}) :
    M.rank ∈ projectumCandidates n M := Set.mem_union_left _ rfl

/-- The $\Sigma_n$-projectum never exceeds the foundation rank: `sigmaProjectum n M ≤ M.rank`. -/
theorem sigmaProjectum_le_rank (n : ℕ) (M : ZFSet.{u}) : sigmaProjectum n M ≤ M.rank :=
  csInf_le (OrderBot.bddBelow _) (rank_mem_projectumCandidates n M)

/-- Upper-bound witness rule for `sigmaProjectum`: if `ρ ≤ M.rank` admits a
$\boldsymbol{\Sigma}_n(M)$-definable subset `A ⊆ ρ.toZFSet` with `A ∉ M`, then
`sigmaProjectum n M ≤ ρ`. -/
theorem sigmaProjectum_le_of_witness {n : ℕ} {M A : ZFSet.{u}} {ρ : Ordinal.{u}}
    (hρ : ρ ≤ M.rank) (hAρ : A ⊆ ρ.toZFSet) (hdef : IsBoldfaceSigmaDef n M A) (hnotMem : A ∉ M) :
    sigmaProjectum n M ≤ ρ :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ ⟨hρ, A, hAρ, hdef, hnotMem⟩)

/-- **Antitonicity of $\Sigma_n$-Projecta**: whenever `m ≤ n`,
`sigmaProjectum n M ≤ sigmaProjectum m M`. -/
theorem sigmaProjectum_anti {m n : ℕ} (hmn : m ≤ n) (M : ZFSet.{u}) :
    sigmaProjectum n M ≤ sigmaProjectum m M := by
  refine le_csInf ⟨M.rank, rank_mem_projectumCandidates m M⟩ fun ρ hρ ↦ ?_
  rcases hρ with rfl | ⟨hρ_le, A, hAρ, hdef, hnot⟩
  · exact sigmaProjectum_le_rank n M
  · exact sigmaProjectum_le_of_witness hρ_le hAρ (hdef.mono hmn) hnot

/-- **Projectum Full-Rank Criterion**: for any ZFC set `M`, `sigmaProjectum n M = M.rank` holds iff
every $\boldsymbol{\Sigma}_n(M)$-definable subset `A ⊆ γ.toZFSet` (`γ < M.rank`) belongs to `M`. -/
theorem sigmaProjectum_eq_rank_iff {n : ℕ} {M : ZFSet.{u}} :
    sigmaProjectum n M = M.rank ↔
      ∀ γ < M.rank, ∀ A : ZFSet.{u}, A ⊆ γ.toZFSet → IsBoldfaceSigmaDef n M A → A ∈ M := by
  refine ⟨fun heq γ hγ A hAγ hdef ↦ ?_, fun hall ↦ le_antisymm (sigmaProjectum_le_rank n M) ?_⟩
  · by_contra hnot
    exact hγ.not_ge (heq ▸ sigmaProjectum_le_of_witness hγ.le hAγ hdef hnot)
  · rcases csInf_mem ⟨M.rank, rank_mem_projectumCandidates n M⟩ with heq | ⟨hle, A, hAρ, hdef, hnot⟩
    · exact heq.ge
    · exact (lt_or_eq_of_le hle).elim (fun hlt ↦ (hnot (hall _ hlt A hAρ hdef)).elim) Eq.ge

/-- **Ordinal Amenability Criterion on Transitive Sets**: for a transitive set `M` with
`M.sep IsOrdinal = M.rank.toZFSet`, `sigmaProjectum n M = M.rank` holds iff for every `γ < M.rank`
and every `A ⊆ γ.toZFSet` definable over `(M, ∈)` by a $\Sigma_n$ formula with parameters in `M`,
one has `A ∈ M`. -/
theorem sigmaProjectum_eq_rank_iff_of_isTransitive {n : ℕ} {M : ZFSet.{u}}
    (hM : M.IsTransitive) (hOrd : M.sep IsOrdinal = M.rank.toZFSet) :
    sigmaProjectum n M = M.rank ↔
      ∀ γ < M.rank, ∀ A : ZFSet.{u}, A ⊆ γ.toZFSet →
        (∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u})) (φ : Language.set.BoundedFormula Empty (k + 1)),
          IsLevySigma n φ ∧
            ∀ x : (M : ZFClass.{u}), x.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons x ps)) →
        A ∈ M := by
  rw [sigmaProjectum_eq_rank_iff]
  refine forall₂_congr fun γ hγ ↦ forall₂_congr fun A hAγ ↦ ?_
  have hγM : γ.toZFSet ∈ M :=
    (mem_sep.mp (hOrd.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ)).1
  exact ⟨fun h hdef ↦ h ⟨hAγ.trans (hM.subset_of_mem hγM), hdef⟩, fun h ⟨_, hdef⟩ ↦ h hdef⟩

/-- **$\Sigma_0$-Amenability of Jensen Stages**: for every ordinal `α`,
`sigmaProjectum 0 (jensen α) = Ordinal.omega0 * α`. -/
@[simp] theorem sigmaProjectum_zero_jensen (α : Ordinal.{u}) :
    sigmaProjectum 0 (jensen α) = Ordinal.omega0 * α := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hα_pos
  · have hle := sigmaProjectum_le_rank 0 (jensen (0 : Ordinal.{u}))
    rw [rank_jensen, mul_zero] at hle
    rw [mul_zero]
    exact le_antisymm hle zero_le
  · rw [← rank_jensen α]
    refine sigmaProjectum_eq_rank_iff.mpr fun γ hγ A hAγ hdef ↦ ?_
    rw [rank_jensen] at hγ
    have hγ_mem : γ.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr hγ
    have hγ_sub : γ.toZFSet ⊆ jensen α := (isTransitive_jensen α).subset_of_mem hγ_mem
    obtain ⟨_, k, ps, φ, hφ_sigma0, hrel⟩ := hdef
    have hφ_d0 : φ.IsDelta0 := isLevySigma_zero_iff.mp hφ_sigma0
    have htrans_cls : ZFClass.IsTransitiveClass (jensen α : ZFClass.{u}) :=
      ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen α)
    have hA_eq : A = γ.toZFSet.sep
        (fun z ↦ φ.Realize Empty.elim (Fin.cons z (Subtype.val ∘ ps))) := by
      ext z; rw [mem_sep]
      refine ⟨fun hzA ↦ ?_, fun ⟨hzγ, hzφ⟩ ↦ ?_⟩
      · have hzγ : z ∈ γ.toZFSet := hAγ hzA
        let zJ : (jensen α : ZFClass.{u}) := ⟨z, hγ_sub hzγ⟩
        have habs := hφ_d0.realize_subtype_iff htrans_cls Empty.elim (Fin.cons zJ ps)
        rw [show Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim from
          funext fun e ↦ e.elim,
          show Subtype.val ∘ Fin.cons zJ ps = Fin.cons z (Subtype.val ∘ ps) from
          funext (Fin.cases rfl fun _ ↦ rfl)] at habs
        exact ⟨hzγ, habs.mpr ((hrel zJ).mp hzA)⟩
      · let zJ : (jensen α : ZFClass.{u}) := ⟨z, hγ_sub hzγ⟩
        have habs := hφ_d0.realize_subtype_iff htrans_cls Empty.elim (Fin.cons zJ ps)
        rw [show Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim from
          funext fun e ↦ e.elim,
          show Subtype.val ∘ Fin.cons zJ ps = Fin.cons z (Subtype.val ∘ ps) from
          funext (Fin.cases rfl fun _ ↦ rfl)] at habs
        exact (hrel zJ).mpr (habs.mp hzφ)
    rw [hA_eq]
    exact (isRudClosedSet_jensen_of_pos hα_pos).sep_mem_of_isDelta0 hγ_mem
      (fun i ↦ (ps i).2) hφ_d0

/-- **Full Projectum Stability on $V_\omega$**: `sigmaProjectum n (vonNeumann ω) = ω`. -/
@[simp] theorem sigmaProjectum_vonNeumann_omega0 (n : ℕ) :
    sigmaProjectum n (vonNeumann (Ordinal.omega0 : Ordinal.{u})) = Ordinal.omega0 := by
  refine (sigmaProjectum_eq_rank_iff.mpr fun γ hγ A hAγ _ ↦ mem_vonNeumann.mpr ?_).trans
    (rank_vonNeumann Ordinal.omega0)
  rw [rank_vonNeumann] at hγ; exact (rank_mono hAγ).trans_lt (by simpa using hγ)

/-- **Full Projectum Stability at $J_1 = V_\omega$**: `sigmaProjectum n (jensen 1) = ω`. -/
theorem sigmaProjectum_jensen_one (n : ℕ) :
    sigmaProjectum n (jensen (1 : Ordinal.{u})) = Ordinal.omega0 := by
  rw [jensen_one, sigmaProjectum_vonNeumann_omega0]

/-- **Strict Projectum Collapse on $\omega + 1$**:
`sigmaProjectum 0 ((Ordinal.omega0 + 1).toZFSet) ≤ 2`. -/
theorem sigmaProjectum_zero_omega0_add_one_le_two :
    sigmaProjectum 0 (((Ordinal.omega0 : Ordinal.{u}) + 1).toZFSet) ≤ 2 := by
  let M : ZFSet.{u} := ((Ordinal.omega0 : Ordinal.{u}) + 1).toZFSet
  let oneSet : ZFSet.{u} := (1 : Ordinal.{u}).toZFSet
  have h2_le_rk : (2 : Ordinal.{u}) ≤ M.rank :=
    Ordinal.rank_toZFSet _ ▸ (Ordinal.natCast_lt_omega0 2).le.trans le_self_add
  have h1_mem_M : oneSet ∈ M := Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((by simp : (1 : Ordinal.{u}) < Ordinal.omega0).trans_le le_self_add)
  have hA_def : IsBoldfaceSigmaDef 0 M {oneSet} :=
    ⟨fun _ hz ↦ mem_singleton.mp hz ▸ h1_mem_M, 1, ![⟨oneSet, h1_mem_M⟩],
      (Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr (1 : Fin 2))),
      BoundedFormula.IsDelta0.equal _ _, fun _ ↦ by simp [Subtype.ext_iff]⟩
  have hA_notMem : ({oneSet} : ZFSet.{u}) ∉ M := fun hAM ↦ by
    have h0_mem := (((isOrdinal_toZFSet _).mem hAM).isTransitive).mem_trans
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one : (0 : Ordinal.{u}).toZFSet ∈ oneSet)
      (mem_singleton.mpr rfl)
    exact (zero_ne_one : (0 : Ordinal.{u}) ≠ 1)
      (by simpa [oneSet] using congrArg rank (mem_singleton.mp h0_mem))
  exact sigmaProjectum_le_of_witness h2_le_rk
    (fun _ hz ↦ mem_singleton.mp hz ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr one_lt_two)
    hA_def hA_notMem

/-- Strict projectum collapse inequality:
`sigmaProjectum 0 ((Ordinal.omega0 + 1).toZFSet) < ((Ordinal.omega0 + 1).toZFSet).rank`. -/
theorem sigmaProjectum_zero_omega0_add_one_lt_rank :
    sigmaProjectum 0 (((Ordinal.omega0 : Ordinal.{u}) + 1).toZFSet) <
      (((Ordinal.omega0 : Ordinal.{u}) + 1).toZFSet).rank := by
  rw [Ordinal.rank_toZFSet]
  exact sigmaProjectum_zero_omega0_add_one_le_two.trans_lt
    ((Ordinal.natCast_lt_omega0 2).trans_le le_self_add)

/-- Non-vacuity witness: there exists a nonempty $\boldsymbol{\Sigma}_0(J_1)$-definable subset of
`jensen 1` (`{∅}`). -/
theorem exists_nonempty_isBoldfaceSigmaDef :
    ∃ M A : ZFSet.{u}, A.Nonempty ∧ IsBoldfaceSigmaDef 0 M A := by
  let M := jensen (1 : Ordinal.{u})
  have h0M : (∅ : ZFSet.{u}) ∈ M := (isRudClosedSet_jensen_of_pos zero_lt_one).empty_mem
  refine ⟨M, {∅}, singleton_nonempty ∅, fun _ hz ↦ (mem_singleton.mp hz) ▸ h0M, 1, ![⟨∅, h0M⟩],
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1)), BoundedFormula.IsDelta0.equal _ _,
    fun x ↦ ?_⟩
  simp [Subtype.ext_iff]

/-- Non-tautology witness: on `jensen 2`, `ZFSet.omega.powerset` is not
$\boldsymbol{\Sigma}_n(J_2)$-definable for any `n : ℕ`. -/
theorem exists_not_isBoldfaceSigmaDef (n : ℕ) :
    ∃ M A : ZFSet.{u}, ¬ IsBoldfaceSigmaDef n M A := by
  refine ⟨jensen 2, (ZFSet.omega : ZFSet.{u}).powerset, fun hdef ↦ ?_⟩
  have hcard : (jensen (2 : Ordinal.{u})).card = ℵ₀ := by
    rw [card_jensen_of_pos zero_lt_two, max_eq_left]
    simp
  have hle : (ZFSet.omega : ZFSet.{u}).powerset.card ≤ ℵ₀ := hcard ▸ card_mono hdef.1
  have hω : (ZFSet.omega : ZFSet.{u}).card = ℵ₀ := by
    rw [omega_eq_toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]
  rw [card_powerset, hω] at hle
  exact (Cardinal.cantor ℵ₀).not_ge hle

end ZFSet
