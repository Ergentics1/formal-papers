module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.GleasonMetric

/-!
# Gleason Data, Unique Square Roots, and Norm on One-Parameter Subgroups

Using the Gleason subadditive norm and bilinear commutator contraction from `GleasonMetric.lean`,
this module bundles the NSS Gleason norm data and develops the norm and uniqueness properties on
`Group.OneParam G` for a topological group `G` with no small subgroups:

* `Group.GleasonFrame` and `Group.exists_gleasonFrame`: bundled NSS Gleason norm data and its
  existence for locally compact Hausdorff NSS groups.
* `Group.GleasonFrame.exists_unique_sqrt`: local uniqueness of square roots via commutator
  contraction.
* `Group.oneParamNorm` and `Group.GleasonFrame.gleasonNorm_ge_mul_oneParamNorm`: positively
  homogeneous norm on `OneParam G`, two-sidedly comparable to `gleasonNorm` at small times.
* `Group.GleasonFrame.oneParam_eq_of_sub_o`: first-order uniqueness of one-parameter subgroups.
* `Group.GleasonFrame.oneParam_eq_of_eval_one_eq`: local injectivity of `γ ↦ γ 1` on `OneParam G`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-- Dyadic floor approximation `⌊t * 2 ^ k⌋ / 2 ^ k → t` as `k → ∞`. -/
theorem tendsto_dyadic_floor (t : ℝ) :
    Tendsto (fun k : ℕ ↦ ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl := Int.floor_le (t * (2 : ℝ) ^ k)
  have hlt := Int.lt_floor_add_one (t * (2 : ℝ) ^ k)
  have habs : |((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k - t| < 1 / (2 : ℝ) ^ k := by
    rw [abs_lt]
    constructor
    · have h1 : (t * (2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k <
          ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right (by linarith) h2k
      have h2 : (t * (2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k = t - 1 / (2 : ℝ) ^ k := by
        field_simp [ne_of_gt h2k]
      linarith
    · have h1 : ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k ≤
          (t * (2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hfl (le_of_lt h2k)
      have h2 : (t * (2 : ℝ) ^ k) / (2 : ℝ) ^ k = t := by field_simp [ne_of_gt h2k]
      linarith [one_div_pos.mpr h2k]
  have hpow_gt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h1 : 1 / ε < (2 : ℝ) ^ k :=
    lt_of_lt_of_le hN (le_trans (by exact_mod_cast hk) (le_of_lt hpow_gt))
  have h2 : 1 / (2 : ℝ) ^ k < ε := by
    rwa [div_lt_iff₀ h2k, mul_comm, ← div_lt_iff₀ hε]
  exact lt_trans habs h2

/-! ### Bundled Gleason Data and Unique Square Roots -/

section GleasonFrame

/-- Bundled Gleason metric package on a topological group `G` with no small subgroups. -/
structure GleasonFrame (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Compact symmetric identity neighborhood. -/
  U₀ : Set G
  /-- Variable-size escape threshold `δ > 0`. -/
  δ : ℝ
  /-- Uniform conjugation constant `C_conj ≥ 1` on `U₀`. -/
  cConj : ℝ
  /-- Bilinear commutator contraction constant `C_comm > 0` on `U₀ × U₀`. -/
  cComm : ℝ
  /-- Compactness of `U₀`. -/
  isCompact_U₀ : IsCompact U₀
  /-- `U₀` is a neighborhood of `1`. -/
  mem_nhds_U₀ : U₀ ∈ 𝓝 (1 : G)
  /-- Symmetry of `U₀`. -/
  inv_U₀ : U₀⁻¹ = U₀
  /-- `U₀ ^ 4` contains no nontrivial subgroup of `G`. -/
  nss4 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 4 → H = ⊥
  /-- Positivity of `δ`. -/
  δ_pos : 0 < δ
  /-- Variable-size escape bound: list products with total `escapeNorm` `< δ` lie in `U₀`. -/
  escape_sum : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀
  /-- Lower bound `1 ≤ cConj`. -/
  one_le_cConj : 1 ≤ cConj
  /-- Conjugation Lipschitz bound on `U₀`. -/
  conj_le : ∀ k ∈ U₀, ∀ g : G, gleasonNorm U₀ (k * g * k⁻¹) ≤ cConj * gleasonNorm U₀ g
  /-- Positivity of `cComm`. -/
  cComm_pos : 0 < cComm
  /-- Bilinear commutator contraction on `U₀ × U₀`. -/
  comm_le : ∀ g ∈ U₀, ∀ h ∈ U₀,
    gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm U₀ g * gleasonNorm U₀ h

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Existence of `GleasonFrame G` for any locally compact Hausdorff NSS group `G`. -/
theorem exists_gleasonFrame [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hnss : TopologicalGroup.HasNoSmallSubgroups G) :
    Nonempty (GleasonFrame G) := by
  obtain ⟨U₀, δ, C_conj, C_comm, hU₀c, hU₀nhds, hU₀inv, hnss4, hδpos, hδ,
    hCconj1, hCconj, hCcomm_pos, hCcomm⟩ := exists_gleasonNorm_data hnss
  exact ⟨⟨U₀, δ, C_conj, C_comm, hU₀c, hU₀nhds, hU₀inv, hnss4, hδpos, hδ,
    hCconj1, hCconj, hCcomm_pos, hCcomm⟩⟩

namespace GleasonFrame

variable (D : GleasonFrame G)

theorem one_mem : (1 : G) ∈ D.U₀ := mem_of_mem_nhds D.mem_nhds_U₀

theorem nss2 : ∀ H : Subgroup G, (H : Set G) ⊆ D.U₀ ^ 2 → H = ⊥ := fun H hH ↦
  D.nss4 H (hH.trans (Set.pow_subset_pow_right D.one_mem (by decide)))

theorem nss1 : ∀ H : Subgroup G, (H : Set G) ⊆ D.U₀ → H = ⊥ := fun H hH ↦
  D.nss2 H (hH.trans fun x hx ↦ by rw [pow_two]; exact ⟨x, hx, 1, D.one_mem, mul_one x⟩)

theorem mem_of_norm_lt {g : G} (hg : gleasonNorm D.U₀ g < D.δ) : g ∈ D.U₀ :=
  mem_of_gleasonNorm_lt D.escape_sum hg

theorem norm_eq_zero_iff (g : G) : gleasonNorm D.U₀ g = 0 ↔ g = 1 :=
  gleasonNorm_eq_zero_iff D.one_mem D.inv_U₀ D.nss1 D.δ_pos D.escape_sum g

theorem escape_le_mul_norm (g : G) :
    escapeNorm D.U₀ g ≤ (2 / D.δ) * gleasonNorm D.U₀ g :=
  escapeNorm_le_mul_gleasonNorm D.one_mem D.δ_pos D.escape_sum g

theorem cConj_pos : 0 < D.cConj := lt_of_lt_of_le zero_lt_one D.one_le_cConj

/-- Telescoping bound for `u ^ N * (v ^ N)⁻¹` when all powers `u ^ j` (`j < N`) lie in `U₀`. -/
theorem norm_pow_mul_inv_pow_le {u v : G} {N : ℕ} (hu : ∀ j : ℕ, j < N → u ^ j ∈ D.U₀) :
    gleasonNorm D.U₀ (u ^ N * (v ^ N)⁻¹) ≤ (N : ℝ) * D.cConj * gleasonNorm D.U₀ (u * v⁻¹) := by
  induction N with
  | zero => simp [gleasonNorm_one]
  | succ k ih =>
    have hid : u ^ (k + 1) * (v ^ (k + 1))⁻¹ =
        (u ^ k * (u * v⁻¹) * (u ^ k)⁻¹) * (u ^ k * (v ^ k)⁻¹) := by
      rw [pow_succ, pow_succ, mul_inv_rev]
      group
    rw [hid, Nat.cast_succ]
    have h1 := gleasonNorm_mul_le D.U₀ (u ^ k * (u * v⁻¹) * (u ^ k)⁻¹) (u ^ k * (v ^ k)⁻¹)
    have h2 := D.conj_le (u ^ k) (hu k (Nat.lt_succ_self k)) (u * v⁻¹)
    have h3 := ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
    linarith

/-- Symmetric `zpow` telescoping bound when all `u ^ j` (`j ≤ k.natAbs`) lie in `U₀`. -/
theorem norm_zpow_mul_inv_zpow_le {u v : G} {k : ℤ}
    (hu : ∀ j : ℕ, j ≤ k.natAbs → u ^ j ∈ D.U₀) :
    gleasonNorm D.U₀ (u ^ k * (v ^ k)⁻¹) ≤
      |(k : ℝ)| * D.cConj ^ 2 * gleasonNorm D.U₀ (u * v⁻¹) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp only [zpow_natCast, Int.cast_natCast, Nat.abs_cast]
    have h1 := D.norm_pow_mul_inv_pow_le (u := u) (v := v) (N := n)
      fun j hj ↦ hu j (by simpa using le_of_lt hj)
    have hC : D.cConj ≤ D.cConj ^ 2 := by nlinarith [D.one_le_cConj]
    calc gleasonNorm D.U₀ (u ^ n * (v ^ n)⁻¹)
        ≤ (n : ℝ) * D.cConj * gleasonNorm D.U₀ (u * v⁻¹) := h1
      _ ≤ (n : ℝ) * D.cConj ^ 2 * gleasonNorm D.U₀ (u * v⁻¹) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)) (gleasonNorm_nonneg D.U₀ _)
  · simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [gleasonNorm_one]
    · have h1 := D.norm_pow_mul_inv_pow_le (u := u⁻¹) (v := v⁻¹) (N := n) fun j hj ↦ by
        rw [inv_pow, ← Set.mem_inv, D.inv_U₀]
        exact hu j (by simpa using le_of_lt hj)
      rw [← inv_pow, ← inv_pow]
      have hinv_step : gleasonNorm D.U₀ (u⁻¹ * v⁻¹⁻¹) ≤ D.cConj * gleasonNorm D.U₀ (u * v⁻¹) := by
        have hu1 : u⁻¹ ∈ D.U₀ := by
          rw [← D.inv_U₀, Set.inv_mem_inv]
          simpa using hu 1 (by simpa using Nat.succ_le_of_lt hn)
        have heq : u⁻¹ * v⁻¹⁻¹ = u⁻¹ * (v * u⁻¹) * (u⁻¹)⁻¹ := by group
        rw [heq]
        have hconj := D.conj_le u⁻¹ hu1 (v * u⁻¹)
        have hsym : gleasonNorm D.U₀ (v * u⁻¹) = gleasonNorm D.U₀ (u * v⁻¹) := by
          rw [← gleasonNorm_inv D.inv_U₀ (u * v⁻¹), mul_inv_rev, inv_inv]
        rwa [hsym] at hconj
      calc gleasonNorm D.U₀ ((u⁻¹) ^ n * ((v⁻¹) ^ n)⁻¹)
          ≤ (n : ℝ) * D.cConj * gleasonNorm D.U₀ (u⁻¹ * v⁻¹⁻¹) := h1
        _ ≤ (n : ℝ) * D.cConj * (D.cConj * gleasonNorm D.U₀ (u * v⁻¹)) :=
            mul_le_mul_of_nonneg_left hinv_step
              (mul_nonneg (Nat.cast_nonneg n) (le_of_lt D.cConj_pos))
        _ = (n : ℝ) * D.cConj ^ 2 * gleasonNorm D.U₀ (u * v⁻¹) := by ring

/-- **Local Uniqueness of Square Roots**: on an NSS group, sufficiently small elements have unique
square roots. -/
theorem exists_unique_sqrt [IsTopologicalGroup G] [T2Space G] :
    ∃ r_sq : ℝ, 0 < r_sq ∧ r_sq ≤ D.δ / 2 ∧
      ∀ x y : G, gleasonNorm D.U₀ x < r_sq → gleasonNorm D.U₀ y < r_sq →
        x ^ 2 = y ^ 2 → x = y := by
  have hU2c : IsCompact (D.U₀ ^ 2) := by rw [pow_two]; exact D.isCompact_U₀.mul D.isCompact_U₀
  have h1U2 : (1 : G) ∈ D.U₀ ^ 2 := by
    rw [pow_two]; exact ⟨1, D.one_mem, 1, D.one_mem, one_mul 1⟩
  have hU2inv : (D.U₀ ^ 2)⁻¹ = D.U₀ ^ 2 := by
    ext x
    simp only [Set.mem_inv, pow_two, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      refine ⟨b⁻¹, by rwa [← D.inv_U₀, Set.inv_mem_inv], a⁻¹,
        by rwa [← D.inv_U₀, Set.inv_mem_inv], ?_⟩
      rw [← mul_inv_rev, h, inv_inv]
    · rintro ⟨a, ha, b, hb, h⟩
      refine ⟨b⁻¹, by rwa [← D.inv_U₀, Set.inv_mem_inv], a⁻¹,
        by rwa [← D.inv_U₀, Set.inv_mem_inv], ?_⟩
      rw [← mul_inv_rev, h]
  obtain ⟨C₂, hC₂1, hC₂⟩ :=
    exists_escapeNorm_le_mul_of_nss hU2c h1U2 hU2inv D.nss2 D.mem_nhds_U₀
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂1
  let r_sq : ℝ := min (D.δ / 2) (D.δ / (2 * C₂ * D.cComm))
  have hrpos : 0 < r_sq := lt_min (by linarith [D.δ_pos]) (by positivity [D.δ_pos, D.cComm_pos])
  refine ⟨r_sq, hrpos, min_le_left _ _, fun x y hx hy hsq ↦ ?_⟩
  let z : G := x * y⁻¹
  have hxU : x ∈ D.U₀ := D.mem_of_norm_lt (lt_of_lt_of_le hx (le_trans (min_le_left _ _)
    (by linarith [D.δ_pos])))
  have hz_lt : gleasonNorm D.U₀ z < D.δ := by
    have htri := gleasonNorm_mul_le D.U₀ x y⁻¹
    rw [gleasonNorm_inv D.inv_U₀] at htri
    have hr1 : r_sq ≤ D.δ / 2 := min_le_left _ _
    linarith
  have hzU : z ∈ D.U₀ := D.mem_of_norm_lt hz_lt
  have hsq_id : (x * z * x⁻¹ * z⁻¹) * z ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by
    dsimp [z]; rw [pow_two, pow_two, pow_two]; group
  have hz2_eq : z ^ 2 = (x * z * x⁻¹ * z⁻¹)⁻¹ := by
    rw [hsq, mul_inv_cancel] at hsq_id
    exact eq_inv_of_mul_eq_one_right hsq_id
  have hz2_le : gleasonNorm D.U₀ (z ^ 2) ≤ D.cComm * gleasonNorm D.U₀ x * gleasonNorm D.U₀ z := by
    rw [hz2_eq, gleasonNorm_inv D.inv_U₀]
    exact D.comm_le x hxU z hzU
  have hesc_half : escapeNorm (D.U₀ ^ 2) z ≤ (1 / 2 : ℝ) * escapeNorm D.U₀ (z ^ 2) := by
    rcases eq_or_lt_of_le (escapeNorm_nonneg D.U₀ (z ^ 2)) with h0 | hpos
    · have hpow2 : ∀ k : ℕ, (z ^ 2) ^ k ∈ D.U₀ :=
        (escapeNorm_eq_zero_iff D.one_mem (z ^ 2)).mp h0.symm
      have hpowU2 : ∀ j : ℕ, z ^ j ∈ D.U₀ ^ 2 := fun j ↦ by
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : z ^ (k + k) = (z ^ 2) ^ k := by rw [← pow_mul, two_mul]
          rw [heq, pow_two]
          exact ⟨(z ^ 2) ^ k, hpow2 k, 1, D.one_mem, mul_one _⟩
        · have heq : z ^ (2 * k + 1) = (z ^ 2) ^ k * z := by rw [pow_succ, ← pow_mul]
          rw [heq, pow_two]
          exact ⟨(z ^ 2) ^ k, hpow2 k, z, hzU, rfl⟩
      rw [(escapeNorm_eq_zero_iff h1U2 z).mpr hpowU2, ← h0, mul_zero]
    · obtain ⟨N, hNge1, hNeq, -, -⟩ := exists_escapeTime_of_escapeNorm_pos D.one_mem hpos
      have hNpos : 0 < N := hNge1
      have hmem_lt : ∀ k : ℕ, k < N → (z ^ 2) ^ k ∈ D.U₀ := fun k hk ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa using D.one_mem
        · have hlt : escapeNorm D.U₀ (z ^ 2) < (1 : ℝ) / (k : ℝ) := by
            rw [hNeq]
            exact one_div_lt_one_div_of_lt (by exact_mod_cast hkpos) (by exact_mod_cast hk)
          exact pow_mem_of_escapeNorm_lt D.one_mem hkpos hlt k le_rfl
      have h2N : ∀ j : ℕ, j < 2 * N → z ^ j ∈ D.U₀ ^ 2 := fun j hj ↦ by
        have hq : j / 2 < N := Nat.div_lt_of_lt_mul hj
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk : k < N := by omega
          have heq : z ^ (k + k) = (z ^ 2) ^ k := by rw [← pow_mul, two_mul]
          rw [heq, pow_two]
          exact ⟨(z ^ 2) ^ k, hmem_lt k hk, 1, D.one_mem, mul_one _⟩
        · have hk : k < N := by omega
          have heq : z ^ (2 * k + 1) = (z ^ 2) ^ k * z := by rw [pow_succ, ← pow_mul]
          rw [heq, pow_two]
          exact ⟨(z ^ 2) ^ k, hmem_lt k hk, z, hzU, rfl⟩
      have hle := escapeNorm_le_inv_of_forall_lt (by omega : 0 < 2 * N) h2N
      rw [hNeq]
      have heq : (1 : ℝ) / ((2 * N : ℕ) : ℝ) = (1 / 2 : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
        push_cast; ring
      rwa [heq] at hle
  have hcontr : gleasonNorm D.U₀ z ≤
      (C₂ * D.cComm / D.δ) * gleasonNorm D.U₀ x * gleasonNorm D.U₀ z := by
    calc gleasonNorm D.U₀ z ≤ escapeNorm D.U₀ z := gleasonNorm_le_escapeNorm D.U₀ z
      _ ≤ C₂ * escapeNorm (D.U₀ ^ 2) z := hC₂ z
      _ ≤ C₂ * ((1 / 2 : ℝ) * escapeNorm D.U₀ (z ^ 2)) :=
          mul_le_mul_of_nonneg_left hesc_half (le_of_lt hC₂pos)
      _ ≤ C₂ * ((1 / 2 : ℝ) * ((2 / D.δ) * gleasonNorm D.U₀ (z ^ 2))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (D.escape_le_mul_norm (z ^ 2)) (by norm_num))
            (le_of_lt hC₂pos)
      _ = (C₂ / D.δ) * gleasonNorm D.U₀ (z ^ 2) := by ring
      _ ≤ (C₂ / D.δ) * (D.cComm * gleasonNorm D.U₀ x * gleasonNorm D.U₀ z) :=
          mul_le_mul_of_nonneg_left hz2_le (div_nonneg (le_of_lt hC₂pos) (le_of_lt D.δ_pos))
      _ = (C₂ * D.cComm / D.δ) * gleasonNorm D.U₀ x * gleasonNorm D.U₀ z := by ring
  have hfac_lt : (C₂ * D.cComm / D.δ) * gleasonNorm D.U₀ x < 1 / 2 := by
    have hxr : gleasonNorm D.U₀ x < D.δ / (2 * C₂ * D.cComm) :=
      lt_of_lt_of_le hx (min_le_right _ _)
    have hpos : 0 < C₂ * D.cComm / D.δ := by positivity [D.δ_pos, D.cComm_pos]
    calc (C₂ * D.cComm / D.δ) * gleasonNorm D.U₀ x
        < (C₂ * D.cComm / D.δ) * (D.δ / (2 * C₂ * D.cComm)) :=
          mul_lt_mul_of_pos_left hxr hpos
      _ = 1 / 2 := by
          field_simp [ne_of_gt D.δ_pos, ne_of_gt hC₂pos, ne_of_gt D.cComm_pos]
  have hz0 : gleasonNorm D.U₀ z = 0 := by
    by_contra hne
    have hpos : 0 < gleasonNorm D.U₀ z := lt_of_le_of_ne (gleasonNorm_nonneg D.U₀ z) (Ne.symm hne)
    have hlt : (C₂ * D.cComm / D.δ) * gleasonNorm D.U₀ x * gleasonNorm D.U₀ z <
        (1 / 2 : ℝ) * gleasonNorm D.U₀ z := mul_lt_mul_of_pos_right hfac_lt hpos
    linarith
  have hz1 : z = 1 := (D.norm_eq_zero_iff z).mp hz0
  exact mul_inv_eq_one.mp hz1

end GleasonFrame

end GleasonFrame

/-! ### Vector-Space Norm and First-Order Uniqueness on `OneParam G` -/

section OneParamNorm

variable {G : Type*} [Group G] [TopologicalSpace G]

@[ext] theorem OneParam.ext {α β : OneParam G} (h : ∀ t : ℝ, α t = β t) : α = β :=
  DFunLike.ext α β h

/-- The trivial (constant `1`) continuous one-parameter subgroup. -/
def OneParam.trivial : OneParam G where
  toFun _ := 1
  map_add' _ _ := by simp
  continuous' := continuous_const

@[simp] theorem OneParam.trivial_apply (t : ℝ) : (OneParam.trivial : OneParam G) t = 1 := rfl

/-- Exact positively homogeneous norm on `OneParam G` induced by `gleasonNorm U₀`. -/
noncomputable def oneParamNorm (U₀ : Set G) (γ : OneParam G) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, t ≠ 0 ∧ r = gleasonNorm U₀ (γ t) / |t|}

theorem oneParamNorm_set_nonempty (U₀ : Set G) (γ : OneParam G) :
    {r : ℝ | ∃ t : ℝ, t ≠ 0 ∧ r = gleasonNorm U₀ (γ t) / |t|}.Nonempty :=
  ⟨gleasonNorm U₀ (γ 1) / |(1 : ℝ)|, 1, one_ne_zero, rfl⟩

/-- Escape-time upper bound for `oneParamNorm`: if `γ s ∈ U₀` for all `|s| ≤ r` (`r > 0`), then
`oneParamNorm U₀ γ ≤ 1 / r` (and the defining set is bounded above by `1 / r`). -/
theorem oneParamNorm_mem_le_inv_of_forall_mem {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀)
    {γ : OneParam G} {r : ℝ} (hr : 0 < r) (hmem : ∀ s : ℝ, |s| ≤ r → γ s ∈ U₀)
    {t : ℝ} (ht : t ≠ 0) :
    gleasonNorm U₀ (γ t) / |t| ≤ 1 / r := by
  have htpos : 0 < |t| := abs_pos.mpr ht
  by_cases hbig : r ≤ |t|
  · calc gleasonNorm U₀ (γ t) / |t| ≤ 1 / |t| :=
          div_le_div_of_nonneg_right (gleasonNorm_le_one h1U₀ _) (le_of_lt htpos)
      _ ≤ 1 / r := one_div_le_one_div_of_le hr hbig
  · push Not at hbig
    let m : ℕ := Nat.floor (r / |t|)
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, one_le_div htpos]; exact le_of_lt hbig)
    have hpow : ∀ j : ℕ, j < m + 1 → (γ t) ^ j ∈ U₀ := fun j hj ↦ by
      rw [← γ.map_nat_mul]
      refine hmem ((j : ℝ) * t) ?_
      rw [abs_mul, Nat.abs_cast]
      have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
      have hmle : (m : ℝ) ≤ r / |t| := Nat.floor_le (by positivity)
      calc (j : ℝ) * |t| ≤ (m : ℝ) * |t| := mul_le_mul_of_nonneg_right hjle (le_of_lt htpos)
        _ ≤ (r / |t|) * |t| := mul_le_mul_of_nonneg_right hmle (le_of_lt htpos)
        _ = r := div_mul_cancel₀ r (ne_of_gt htpos)
    have hesc := escapeNorm_le_inv_of_forall_lt (Nat.succ_pos m) hpow
    have hgt : r / |t| < ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r / |t|)
    have hinv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ |t| / r := by
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hm1pos hr]
      have := (div_lt_iff₀ htpos).mp hgt
      linarith
    calc gleasonNorm U₀ (γ t) / |t| ≤ escapeNorm U₀ (γ t) / |t| :=
          div_le_div_of_nonneg_right (gleasonNorm_le_escapeNorm U₀ _) (le_of_lt htpos)
      _ ≤ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) / |t| :=
          div_le_div_of_nonneg_right hesc (le_of_lt htpos)
      _ ≤ (|t| / r) / |t| := div_le_div_of_nonneg_right hinv (le_of_lt htpos)
      _ = 1 / r := by field_simp [ne_of_gt htpos]

theorem oneParamNorm_set_bddAbove {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) (γ : OneParam G) :
    BddAbove {r : ℝ | ∃ t : ℝ, t ≠ 0 ∧ r = gleasonNorm U₀ (γ t) / |t|} := by
  have hpre : γ ⁻¹' U₀ ∈ 𝓝 (0 : ℝ) :=
    γ.continuous.continuousAt.preimage_mem_nhds (by simpa using hU₀)
  obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨1 / (r / 2), ?_⟩
  rintro x ⟨t, ht, rfl⟩
  refine oneParamNorm_mem_le_inv_of_forall_mem (mem_of_mem_nhds hU₀) (by positivity)
    (fun s hs ↦ hrball ?_) ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

theorem oneParamNorm_le_inv_of_forall_mem {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀)
    {γ : OneParam G} {r : ℝ} (hr : 0 < r) (hmem : ∀ s : ℝ, |s| ≤ r → γ s ∈ U₀) :
    oneParamNorm U₀ γ ≤ 1 / r :=
  csSup_le (oneParamNorm_set_nonempty U₀ γ) fun _ ⟨_, ht, hreq⟩ ↦
    hreq ▸ oneParamNorm_mem_le_inv_of_forall_mem h1U₀ hr hmem ht

theorem oneParamNorm_nonneg {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) (γ : OneParam G) :
    0 ≤ oneParamNorm U₀ γ :=
  le_trans (div_nonneg (gleasonNorm_nonneg U₀ _) (abs_nonneg _))
    (le_csSup (oneParamNorm_set_bddAbove hU₀ γ) ⟨1, one_ne_zero, rfl⟩)

theorem gleasonNorm_le_oneParamNorm_mul {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G))
    (γ : OneParam G) (t : ℝ) :
    gleasonNorm U₀ (γ t) ≤ oneParamNorm U₀ γ * |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [gleasonNorm_one]
  · have htpos : 0 < |t| := abs_pos.mpr ht
    have hle : gleasonNorm U₀ (γ t) / |t| ≤ oneParamNorm U₀ γ :=
      le_csSup (oneParamNorm_set_bddAbove hU₀ γ) ⟨t, ht, rfl⟩
    exact (div_le_iff₀ htpos).mp hle

theorem oneParamNorm_le {U₀ : Set G} {γ : OneParam G} {C : ℝ}
    (hC : ∀ t : ℝ, gleasonNorm U₀ (γ t) ≤ C * |t|) :
    oneParamNorm U₀ γ ≤ C :=
  csSup_le (oneParamNorm_set_nonempty U₀ γ) fun _ ⟨t, ht, hreq⟩ ↦ by
    rw [hreq, div_le_iff₀ (abs_pos.mpr ht)]
    exact hC t

@[simp] theorem oneParamNorm_trivial (U₀ : Set G) :
    oneParamNorm U₀ (OneParam.trivial : OneParam G) = 0 := by
  apply le_antisymm
  · exact oneParamNorm_le fun t ↦ by simp [gleasonNorm_one]
  · refine le_csSup ⟨0, ?_⟩ ⟨1, one_ne_zero, by simp [gleasonNorm_one]⟩
    rintro _ ⟨t, -, rfl⟩
    simp [gleasonNorm_one]

/-- Exact positive homogeneity of `oneParamNorm` under rescaling. -/
theorem oneParamNorm_scale {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) (γ : OneParam G) (c : ℝ) :
    oneParamNorm U₀ (γ.scale c) = |c| * oneParamNorm U₀ γ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have htriv : γ.scale 0 = OneParam.trivial := by ext t; simp
    rw [htriv, oneParamNorm_trivial, abs_zero, zero_mul]
  · apply le_antisymm
    · refine oneParamNorm_le fun t ↦ ?_
      have h := gleasonNorm_le_oneParamNorm_mul hU₀ γ (c * t)
      rw [abs_mul] at h
      simpa [OneParam.scale_apply, mul_assoc, mul_left_comm] using h
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine oneParamNorm_le fun s ↦ ?_
      have h := gleasonNorm_le_oneParamNorm_mul hU₀ (γ.scale c) (s / c)
      simp only [OneParam.scale_apply, mul_div_cancel₀ s hc, abs_div] at h
      calc gleasonNorm U₀ (γ s) ≤ oneParamNorm U₀ (γ.scale c) * (|s| / |c|) := h
        _ = oneParamNorm U₀ (γ.scale c) / |c| * |s| := by ring

theorem GleasonFrame.oneParamNorm_eq_zero_iff (D : GleasonFrame G) (γ : OneParam G) :
    oneParamNorm D.U₀ γ = 0 ↔ γ = OneParam.trivial := by
  constructor
  · intro h0
    ext t
    have hle := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ γ t
    rw [h0, zero_mul] at hle
    exact (D.norm_eq_zero_iff (γ t)).mp (le_antisymm hle (gleasonNorm_nonneg D.U₀ _))
  · rintro rfl; exact oneParamNorm_trivial D.U₀

/-- **Small-time lower bound for `gleasonNorm` along a one-parameter subgroup**: whenever
`oneParamNorm D.U₀ γ * |t| ≤ D.δ / 2`, we have
`(D.δ / 2) * oneParamNorm D.U₀ γ * |t| ≤ gleasonNorm D.U₀ (γ t)`. -/
theorem GleasonFrame.gleasonNorm_ge_mul_oneParamNorm (D : GleasonFrame G) (γ : OneParam G) {t : ℝ}
    (ht : oneParamNorm D.U₀ γ * |t| ≤ D.δ / 2) :
    (D.δ / 2) * oneParamNorm D.U₀ γ * |t| ≤ gleasonNorm D.U₀ (γ t) := by
  by_cases hγ : γ = OneParam.trivial
  · subst hγ; simp [gleasonNorm_one]
  by_cases ht0 : t = 0
  · subst ht0; simp [gleasonNorm_one]
  suffices hpos : ∀ s : ℝ, 0 < s → oneParamNorm D.U₀ γ * s ≤ D.δ / 2 →
      (D.δ / 2) * oneParamNorm D.U₀ γ * s ≤ gleasonNorm D.U₀ (γ s) by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos_t
    · have h := hpos (-t) (neg_pos.mpr hneg) (by simpa [abs_of_neg hneg] using ht)
      rw [OneParam.map_neg, gleasonNorm_inv D.inv_U₀] at h
      simpa [abs_of_neg hneg] using h
    · simpa [abs_of_pos hpos_t] using hpos t hpos_t (by simpa [abs_of_pos hpos_t] using ht)
  intro s hspos hsle
  let S : Set ℝ := {u : ℝ | 0 < u ∧ γ u ∉ D.U₀}
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ u : ℝ, γ u ∈ D.U₀ := fun u ↦ by
      rcases lt_trichotomy u 0 with hneg | rfl | hpos
      · have hnot : -u ∉ S := by rw [hemp]; exact Set.notMem_empty _
        have hmem : γ (-u) ∈ D.U₀ := by
          by_contra hm; exact hnot ⟨neg_pos.mpr hneg, hm⟩
        rw [OneParam.map_neg, ← Set.mem_inv, D.inv_U₀] at hmem
        exact hmem
      · simpa using D.one_mem
      · have hnot : u ∉ S := by rw [hemp]; exact Set.notMem_empty _
        by_contra hm; exact hnot ⟨hpos, hm⟩
    let H : Subgroup G :=
      { carrier := Set.range γ
        one_mem' := ⟨0, γ.map_zero⟩
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, γ.map_add a b⟩
        inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, γ.map_neg a⟩ }
    have hHbot : H = ⊥ := D.nss1 H (by rintro _ ⟨u, rfl⟩; exact hall u)
    apply hγ
    ext u
    have : γ u ∈ (⊥ : Subgroup G) := hHbot ▸ ⟨u, rfl⟩
    exact Subgroup.mem_bot.mp this
  have hSbdd : BddBelow S := ⟨0, fun u hu ↦ le_of_lt hu.1⟩
  let T : ℝ := sInf S
  have hTpos : 0 < T := by
    have hpre : γ ⁻¹' D.U₀ ∈ 𝓝 (0 : ℝ) :=
      γ.continuous.continuousAt.preimage_mem_nhds (by simpa using D.mem_nhds_U₀)
    obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.mp hpre
    refine lt_of_lt_of_le hrpos (le_csInf hSne fun u hu ↦ ?_)
    by_contra hlt
    push Not at hlt
    exact hu.2 (hrball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hlt))
  have hmem_lt : ∀ u : ℝ, |u| < T → γ u ∈ D.U₀ := fun u hu ↦ by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hnot : -u ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hSbdd hmem) (by
        simpa [abs_of_neg hneg] using hu)
      have hmem : γ (-u) ∈ D.U₀ := by by_contra hm; exact hnot ⟨neg_pos.mpr hneg, hm⟩
      rwa [OneParam.map_neg, ← Set.mem_inv, D.inv_U₀] at hmem
    · simpa using D.one_mem
    · have hnot : u ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hSbdd hmem) (by
        simpa [abs_of_pos hpos] using hu)
      by_contra hm; exact hnot ⟨hpos, hm⟩
  have hTnorm : T * oneParamNorm D.U₀ γ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hnn : 0 ≤ oneParamNorm D.U₀ γ := oneParamNorm_nonneg D.mem_nhds_U₀ γ
    have hpos : 0 < oneParamNorm D.U₀ γ := by nlinarith
    let r : ℝ := (T + 1 / oneParamNorm D.U₀ γ) / 2
    have hr_lt_T : r < T := by
      have hlt : 1 / oneParamNorm D.U₀ γ < T := (div_lt_iff₀ hpos).mpr (by linarith)
      dsimp [r]; linarith
    have hr_gt : 1 / oneParamNorm D.U₀ γ < r := by
      have hlt : 1 / oneParamNorm D.U₀ γ < T := (div_lt_iff₀ hpos).mpr (by linarith)
      dsimp [r]; linarith
    have hrpos : 0 < r := lt_trans (by positivity) hr_gt
    have hle := oneParamNorm_le_inv_of_forall_mem D.one_mem hrpos fun u hu ↦
      hmem_lt u (lt_of_le_of_lt hu hr_lt_T)
    have h1 : r * oneParamNorm D.U₀ γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hrpos)
      rwa [mul_one_div_cancel (ne_of_gt hrpos)] at this
    have h2 : 1 < r * oneParamNorm D.U₀ γ := by
      have := mul_lt_mul_of_pos_right hr_gt hpos
      rwa [one_div_mul_cancel (ne_of_gt hpos)] at this
    linarith
  have hs0_bound : ∀ u ∈ S, (D.δ / 2) * s ≤ u * gleasonNorm D.U₀ (γ s) := fun u hu ↦ by
    have hge_δ : D.δ ≤ gleasonNorm D.U₀ (γ u) := by
      by_contra hlt; exact hu.2 (D.mem_of_norm_lt (lt_of_not_ge hlt))
    let n : ℕ := Nat.floor (u / s)
    let r : ℝ := u - (n : ℝ) * s
    have hnle : (n : ℝ) ≤ u / s := Nat.floor_le (div_nonneg (le_of_lt hu.1) (le_of_lt hspos))
    have hrnn : 0 ≤ r := by
      dsimp [r]; have := (le_div_iff₀ hspos).mp hnle; linarith
    have hrlt : r < s := by
      dsimp [r]
      have hlt : u / s < (n : ℝ) + 1 := Nat.lt_floor_add_one (u / s)
      have := (div_lt_iff₀ hspos).mp hlt
      linarith
    have hsplit : γ u = (γ s) ^ n * γ r := by
      rw [← γ.map_nat_mul, ← γ.map_add]; congr 1; dsimp [r]; ring
    have htri : gleasonNorm D.U₀ (γ u) ≤
        (n : ℝ) * gleasonNorm D.U₀ (γ s) + gleasonNorm D.U₀ (γ r) := by
      rw [hsplit]
      exact le_trans (gleasonNorm_mul_le D.U₀ ((γ s) ^ n) (γ r))
        (add_le_add (gleasonNorm_pow_le D.U₀ (γ s) n) le_rfl)
    have hr_norm : gleasonNorm D.U₀ (γ r) ≤ D.δ / 2 := by
      calc gleasonNorm D.U₀ (γ r) ≤ oneParamNorm D.U₀ γ * |r| :=
            gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ γ r
        _ = oneParamNorm D.U₀ γ * r := by rw [abs_of_nonneg hrnn]
        _ ≤ oneParamNorm D.U₀ γ * s :=
            mul_le_mul_of_nonneg_left (le_of_lt hrlt) (oneParamNorm_nonneg D.mem_nhds_U₀ γ)
        _ ≤ D.δ / 2 := hsle
    have hhalf : D.δ / 2 ≤ (u / s) * gleasonNorm D.U₀ (γ s) := by
      have h1 : D.δ / 2 ≤ (n : ℝ) * gleasonNorm D.U₀ (γ s) := by linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hnle (gleasonNorm_nonneg D.U₀ _))
    have hmul := mul_le_mul_of_nonneg_right hhalf (le_of_lt hspos)
    have hcancel : (u / s) * gleasonNorm D.U₀ (γ s) * s = u * gleasonNorm D.U₀ (γ s) := by
      field_simp [ne_of_gt hspos]
    linarith
  have hgs_pos : 0 < gleasonNorm D.U₀ (γ s) := by
    obtain ⟨u, hu⟩ := hSne
    have hb := hs0_bound u hu
    by_contra hle
    have h0 : gleasonNorm D.U₀ (γ s) = 0 :=
      le_antisymm (le_of_not_gt hle) (gleasonNorm_nonneg D.U₀ _)
    rw [h0, mul_zero] at hb
    nlinarith [D.δ_pos]
  have hTbound : (D.δ / 2) * s ≤ T * gleasonNorm D.U₀ (γ s) := by
    rw [← div_le_iff₀ hgs_pos]
    exact le_csInf hSne fun u hu ↦ (div_le_iff₀ hgs_pos).mpr (hs0_bound u hu)
  have hnn : 0 ≤ oneParamNorm D.U₀ γ := oneParamNorm_nonneg D.mem_nhds_U₀ γ
  calc (D.δ / 2) * oneParamNorm D.U₀ γ * s
      = oneParamNorm D.U₀ γ * ((D.δ / 2) * s) := by ring
    _ ≤ oneParamNorm D.U₀ γ * (T * gleasonNorm D.U₀ (γ s)) :=
        mul_le_mul_of_nonneg_left hTbound hnn
    _ = (T * oneParamNorm D.U₀ γ) * gleasonNorm D.U₀ (γ s) := by ring
    _ ≤ 1 * gleasonNorm D.U₀ (γ s) :=
        mul_le_mul_of_nonneg_right hTnorm (gleasonNorm_nonneg D.U₀ _)
    _ = gleasonNorm D.U₀ (γ s) := one_mul _

/-- **First-order uniqueness**: if `gleasonNorm D.U₀ (α t * (β t)⁻¹) = o(|t|)` as `t → 0`, then
`α = β`. -/
theorem GleasonFrame.oneParam_eq_of_sub_o (D : GleasonFrame G) {α β : OneParam G}
    (ho : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < |t| → |t| < r →
      gleasonNorm D.U₀ (α t * (β t)⁻¹) ≤ ε * |t|) :
    α = β := by
  let M : ℝ := max (oneParamNorm D.U₀ α) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t₀ : ℝ := D.δ / (2 * M)
  have ht₀pos : 0 < t₀ := by positivity [D.δ_pos]
  have heq_small : ∀ t : ℝ, |t| ≤ t₀ → α t = β t := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | htne
    · simp
    have htpos : 0 < |t| := abs_pos.mpr htne
    have hnorm0 : gleasonNorm D.U₀ (α t * (β t)⁻¹) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (gleasonNorm_nonneg D.U₀ _)
      rw [zero_add]
      let ε' : ℝ := ε / (D.cConj * |t|)
      have hε'pos : 0 < ε' := by positivity [D.cConj_pos]
      obtain ⟨r, hrpos, hr⟩ := ho ε' hε'pos
      obtain ⟨N, hN⟩ := exists_nat_gt (|t| / r)
      let m : ℕ := N + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hstep_pos : 0 < |t / (m : ℝ)| := by
        rw [abs_div, abs_of_pos hmpos]; exact div_pos htpos hmpos
      have hstep_lt : |t / (m : ℝ)| < r := by
        rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
        have hlt : |t| / r < (m : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
        have := (div_lt_iff₀ hrpos).mp hlt
        linarith
      have hpow_mem : ∀ j : ℕ, j < m → (α (t / (m : ℝ))) ^ j ∈ D.U₀ := fun j hj ↦ by
        rw [← α.map_nat_mul]
        refine D.mem_of_norm_lt ?_
        have h1 := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α ((j : ℝ) * (t / (m : ℝ)))
        rw [abs_mul, Nat.abs_cast, abs_div, abs_of_pos hmpos] at h1
        have hjle : (j : ℝ) / (m : ℝ) ≤ 1 :=
          (div_le_one hmpos).mpr (by exact_mod_cast le_of_lt hj)
        have hαM : oneParamNorm D.U₀ α ≤ M := le_max_left _ _
        have hstep1 : oneParamNorm D.U₀ α * ((j : ℝ) * (|t| / (m : ℝ))) ≤ M * |t| := by
          have heq : (j : ℝ) * (|t| / (m : ℝ)) = ((j : ℝ) / (m : ℝ)) * |t| := by ring
          rw [heq]
          calc oneParamNorm D.U₀ α * (((j : ℝ) / (m : ℝ)) * |t|)
              ≤ M * (1 * |t|) := mul_le_mul hαM
                (mul_le_mul_of_nonneg_right hjle (le_of_lt htpos))
                (by positivity) (le_of_lt hMpos)
            _ = M * |t| := by rw [one_mul]
        have hstep2 : M * |t| ≤ D.δ / 2 := by
          have := mul_le_mul_of_nonneg_left ht (le_of_lt hMpos)
          have hcancel : M * t₀ = D.δ / 2 := by dsimp [t₀]; field_simp [ne_of_gt hMpos]
          linarith
        linarith [D.δ_pos]
      have hαeq : α t = (α (t / (m : ℝ))) ^ m := by
        rw [← α.map_nat_mul, mul_div_cancel₀ t (ne_of_gt hmpos)]
      have hβeq : β t = (β (t / (m : ℝ))) ^ m := by
        rw [← β.map_nat_mul, mul_div_cancel₀ t (ne_of_gt hmpos)]
      rw [hαeq, hβeq]
      calc gleasonNorm D.U₀ ((α (t / (m : ℝ))) ^ m * ((β (t / (m : ℝ))) ^ m)⁻¹)
          ≤ (m : ℝ) * D.cConj * gleasonNorm D.U₀ (α (t / (m : ℝ)) * (β (t / (m : ℝ)))⁻¹) :=
            D.norm_pow_mul_inv_pow_le hpow_mem
        _ ≤ (m : ℝ) * D.cConj * (ε' * |t / (m : ℝ)|) :=
            mul_le_mul_of_nonneg_left (hr _ hstep_pos hstep_lt)
              (mul_nonneg (le_of_lt hmpos) (le_of_lt D.cConj_pos))
        _ = ε := by
            rw [abs_div, abs_of_pos hmpos]
            dsimp [ε']
            field_simp [ne_of_gt hmpos, ne_of_gt D.cConj_pos, ne_of_gt htpos]
    exact mul_inv_eq_one.mp ((D.norm_eq_zero_iff _).mp hnorm0)
  ext t
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / t₀)
  let m : ℕ := k + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsmall : |t / (m : ℝ)| ≤ t₀ := by
    rw [abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
    have hlt : |t| / t₀ < (m : ℝ) := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
    have := (div_lt_iff₀ ht₀pos).mp hlt
    linarith
  have h1 : α (t / (m : ℝ)) = β (t / (m : ℝ)) := heq_small _ hsmall
  have hα : α t = (α (t / (m : ℝ))) ^ m := by
    rw [← α.map_nat_mul, mul_div_cancel₀ t (ne_of_gt hmpos)]
  have hβ : β t = (β (t / (m : ℝ))) ^ m := by
    rw [← β.map_nat_mul, mul_div_cancel₀ t (ne_of_gt hmpos)]
  rw [hα, hβ, h1]

/-- **Local injectivity of `exp`** (`γ ↦ γ 1`) on the open ball of radius `r_sq` in `OneParam G`. -/
theorem GleasonFrame.oneParam_eq_of_eval_one_eq [IsTopologicalGroup G] [T2Space G]
    (D : GleasonFrame G) :
    ∃ r_inj : ℝ, 0 < r_inj ∧ r_inj ≤ D.δ / 2 ∧
      ∀ α β : OneParam G, oneParamNorm D.U₀ α < r_inj → oneParamNorm D.U₀ β < r_inj →
        α 1 = β 1 → α = β := by
  obtain ⟨r_sq, hrpos, hrle, hsq⟩ := D.exists_unique_sqrt
  refine ⟨r_sq, hrpos, hrle, fun α β hα hβ h1 ↦ ?_⟩
  have hdyad : ∀ k : ℕ, α ((1 : ℝ) / (2 : ℝ) ^ k) = β ((1 : ℝ) / (2 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      refine hsq _ _ ?_ ?_ ?_
      · calc gleasonNorm D.U₀ (α (1 / 2 ^ (k + 1)))
            ≤ oneParamNorm D.U₀ α * |1 / (2 : ℝ) ^ (k + 1)| :=
              gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α _
          _ ≤ oneParamNorm D.U₀ α * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (oneParamNorm_nonneg D.mem_nhds_U₀ α)
              rw [abs_of_pos (by positivity)]
              exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
          _ < r_sq := by linarith
      · calc gleasonNorm D.U₀ (β (1 / 2 ^ (k + 1)))
            ≤ oneParamNorm D.U₀ β * |1 / (2 : ℝ) ^ (k + 1)| :=
              gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β _
          _ ≤ oneParamNorm D.U₀ β * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (oneParamNorm_nonneg D.mem_nhds_U₀ β)
              rw [abs_of_pos (by positivity)]
              exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
          _ < r_sq := by linarith
      · rw [← α.map_nat_mul, ← β.map_nat_mul]
        have hmul : ((2 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) = 1 / (2 : ℝ) ^ k := by
          push_cast; rw [pow_succ]; field_simp
        rw [hmul, ih]
  have hdyad_int : ∀ (k : ℕ) (p : ℤ),
      α ((p : ℝ) / (2 : ℝ) ^ k) = β ((p : ℝ) / (2 : ℝ) ^ k) := fun k p ↦ by
    have heq : (p : ℝ) / (2 : ℝ) ^ k = (p : ℝ) * (1 / (2 : ℝ) ^ k) := by ring
    rw [heq, α.map_int_mul, β.map_int_mul, hdyad k]
  ext t
  have hlim := tendsto_dyadic_floor t
  have hαlim := α.continuous.continuousAt.tendsto.comp hlim
  have hβlim := β.continuous.continuousAt.tendsto.comp hlim
  have hβlim' : Tendsto (fun k : ℕ ↦ α (((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k))
      atTop (𝓝 (β t)) := hβlim.congr fun k ↦ (hdyad_int k _).symm
  exact tendsto_nhds_unique hαlim hβlim'

end OneParamNorm

end Group
