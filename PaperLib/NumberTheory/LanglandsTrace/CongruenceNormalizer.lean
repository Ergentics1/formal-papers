module

public import PaperLib.NumberTheory.LanglandsTrace.SelbergScattering
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-!
# Congruence Normalizer Structure

Structure theory for the determinant-one normalizer `normSL N` of $\Gamma_0(N)$ inside
$\mathrm{GL}_2(\mathbb{R})$ and cofinite one-cusp Fuchsian groups $\Gamma$ lying between
$\Gamma_0(N)$ ($N \ge 1$) and its normalizer:

- `level_decomp_of_oneCusp`: Exact level decomposition $N = h^2 Q$ with $h \mid 24$ and $Q$
  squarefree for every cofinite one-cusp group between $\Gamma_0(N)$ and its normalizer.
- `mem_normSL_iff_explicit`: Explicit matrix characterization of `normSL (h ^ 2 * Q)` for
  $h \mid 24$ and squarefree $Q > 0$ in terms of divisors $e \mid Q$ and integer parameters.
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

section CongruenceNormalizerHelpers

open Complex Filter Matrix Matrix.SpecialLinearGroup OnePoint Real Set Subgroup
open scoped MatrixGroups ArithmeticFunction.Moebius

private abbrev gamma0GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))

private lemma mem_gamma0GL_iff {N : ℕ} {g : GL (Fin 2) ℝ} :
    g ∈ gamma0GL N ↔ ∃ γ : SL(2, ℤ), (N : ℤ) ∣ γ 1 0 ∧ mapGL ℝ γ = g := by
  change g ∈ Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 N) ↔ _
  simp only [Subgroup.mem_map, CongruenceSubgroup.Gamma0_mem]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mpr hγ, rfl⟩

private lemma gamma0GL_le_SL2Z (N : ℕ) : gamma0GL N ≤ 𝒮ℒ := by
  intro g hg
  obtain ⟨γ, _, rfl⟩ := mem_gamma0GL_iff.mp hg
  exact ⟨γ, rfl⟩

private lemma neg_one_mem_gamma0GL (N : ℕ) : (-1 : GL (Fin 2) ℝ) ∈ gamma0GL N := by
  rw [mem_gamma0GL_iff]
  refine ⟨-1, by simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma upperRightHom_int_mem_gamma0GL (N : ℕ) (k : ℤ) :
    Matrix.GeneralLinearGroup.upperRightHom (k : ℝ) ∈ gamma0GL N := by
  rw [mem_gamma0GL_iff]
  refine ⟨ModularGroup.T ^ k, ?_, ?_⟩
  · simp [ModularGroup.coe_T_zpow]
  · ext i j
    simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe,
      Int.coe_castRingHom, Matrix.map_apply, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom]

private lemma mkSL2Z {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), γ 0 0 = a ∧ γ 0 1 = b ∧ γ 1 0 = c ∧ γ 1 1 = d := by
  refine ⟨⟨Matrix.of ![![a, b], ![c, d]], ?_⟩, rfl, rfl, rfl, rfl⟩
  rw [Matrix.det_fin_two]
  simpa using h

private lemma exists_gamma0_of_coprime (N : ℕ) {x : ℤ} (hx : IsCoprime x (N : ℤ)) :
    ∃ γ : SL(2, ℤ), (N : ℤ) ∣ γ 1 0 ∧ γ 0 0 = x ∧ (N : ℤ) ∣ γ 0 0 * γ 1 1 - 1 := by
  obtain ⟨w, y, hxy⟩ := hx
  obtain ⟨γ, h00, _, h10, h11⟩ := mkSL2Z (a := x) (b := -y) (c := (N : ℤ)) (d := w)
    (by linear_combination hxy)
  refine ⟨γ, by rw [h10], h00, ?_⟩
  refine ⟨-y, ?_⟩
  rw [h00, h11]
  linear_combination hxy

private lemma mapGL_entry_eq {γ : SL(2, ℤ)} {g : GL (Fin 2) ℝ} (h : mapGL ℝ γ = g)
    (i j : Fin 2) : (γ i j : ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have hm : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (g : Matrix (Fin 2) (Fin 2) ℝ) i j := by rw [h]
  simpa [mapGL_coe_matrix] using hm

private lemma gl_inv_entries {g : GL (Fin 2) ℝ} (hdet : g.det = 1) :
    ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 1 1 ∧
    ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -g 0 1 ∧
    ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -g 1 0 ∧
    ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = g 0 0 := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := congrArg Units.val hdet
  have hmat : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := Matrix.coe_units_inv g
  rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two] at hmat
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congr_fun (congr_fun hmat 0) 0
  · simpa using congr_fun (congr_fun hmat 0) 1
  · simpa using congr_fun (congr_fun hmat 1) 0
  · simpa using congr_fun (congr_fun hmat 1) 1

private lemma gl_det_fin_two {g : GL (Fin 2) ℝ} (hdet : g.det = 1) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := congrArg Units.val hdet
  rwa [Matrix.det_fin_two] at hd

private lemma conj_entries_of_det_one {g : GL (Fin 2) ℝ} (hdet : g.det = 1)
    (γ : SL(2, ℤ)) :
    let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
    let x : ℝ := γ 0 0; let y : ℝ := γ 0 1; let z : ℝ := γ 1 0; let w : ℝ := γ 1 1
    (g * mapGL ℝ γ * g⁻¹ : GL (Fin 2) ℝ) 0 0 =
      a * d * x - b * c * w + b * d * z - a * c * y ∧
    (g * mapGL ℝ γ * g⁻¹ : GL (Fin 2) ℝ) 0 1 =
      a * b * (w - x) + a ^ 2 * y - b ^ 2 * z ∧
    (g * mapGL ℝ γ * g⁻¹ : GL (Fin 2) ℝ) 1 0 =
      c * d * (x - w) - c ^ 2 * y + d ^ 2 * z ∧
    (g * mapGL ℝ γ * g⁻¹ : GL (Fin 2) ℝ) 1 1 =
      a * d * w - b * c * x - b * d * z + a * c * y := by
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl_inv_entries hdet
  have hmul : ∀ i j : Fin 2,
      (g * mapGL ℝ γ * g⁻¹ : GL (Fin 2) ℝ) i j =
        ∑ k : Fin 2, (∑ l : Fin 2, g i l * (γ l k : ℝ)) *
          ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) k j := by
    intro i j
    change ((g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
    simp [Matrix.mul_apply, mapGL_coe_matrix]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hmul]
      simp only [Fin.sum_univ_two, hi00, hi01, hi10, hi11]
      ring

/-- Determinant-one normalizer of $\Gamma_0(N)$ inside $\mathrm{GL}_2(\mathbb{R})$. -/
def normSL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ | g.det = 1 ∧
    g ∈ Subgroup.normalizer
      ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ))}
  mul_mem' {g₁ g₂} h₁ h₂ := ⟨by simp [h₁.1, h₂.1], Subgroup.mul_mem _ h₁.2 h₂.2⟩
  one_mem' := ⟨by simp, Subgroup.one_mem _⟩
  inv_mem' {g} hg := ⟨by simp [hg.1], Subgroup.inv_mem _ hg.2⟩

@[simp]
lemma mem_normSL_iff {N : ℕ} {g : GL (Fin 2) ℝ} :
    g ∈ normSL N ↔
      g.det = 1 ∧ g ∈ Subgroup.normalizer
        ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) :=
  Iff.rfl

lemma le_normSL {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    Γ ≤ normSL N := fun _ hg ↦ ⟨hΓ.hasDetOne.det_eq hg, hcong.le_normalizer hg⟩

private lemma conj_mem_gamma0GL_of_mem_normSL {N : ℕ} {g : GL (Fin 2) ℝ} (hg : g ∈ normSL N)
    {γ : SL(2, ℤ)} (hγ : (N : ℤ) ∣ γ 1 0) :
    g * mapGL ℝ γ * g⁻¹ ∈ gamma0GL N := by
  have hmem : mapGL ℝ γ ∈ (gamma0GL N : Set (GL (Fin 2) ℝ)) :=
    mem_gamma0GL_iff.mpr ⟨γ, hγ, rfl⟩
  exact (Subgroup.mem_normalizer_iff.mp hg.2 (mapGL ℝ γ)).mp hmem

private lemma int_of_sq_int_and_diff_one {u v : ℝ} {U V : ℤ}
    (hu : u ^ 2 = U) (hv : v ^ 2 = V) (hsub : u - v = 1) :
    (∃ k : ℤ, u = k) ∧ (∃ l : ℤ, v = l) := by
  set m : ℤ := U + 1 - V
  have h2u : 2 * u = (m : ℝ) := by
    dsimp [m]; push_cast
    nlinarith [hu, hv, hsub]
  have h4 : m ^ 2 = 4 * U := by
    have h4R : (m : ℝ) ^ 2 = (4 * U : ℤ) := by
      push_cast
      rw [← h2u, ← hu]; ring
    exact_mod_cast h4R
  have hm_even : (2 : ℤ) ∣ m := by
    have h2 : (2 : ℤ) ∣ m ^ 2 := ⟨2 * U, by linarith⟩
    exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2) |>.elim id id
  obtain ⟨k, hk⟩ := hm_even
  have huk : u = (k : ℝ) := by
    have : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    linarith
  exact ⟨⟨k, huk⟩, ⟨k - 1, by push_cast; linarith⟩⟩

private lemma normSL_integrality {N : ℕ} (hN : 1 ≤ N) {g : GL (Fin 2) ℝ} (hg : g ∈ normSL N) :
    (∃ A : ℤ, (g 0 0) ^ 2 = A) ∧
    (∃ D : ℤ, (g 1 1) ^ 2 = D) ∧
    (∃ B : ℤ, (N : ℝ) * (g 0 1) ^ 2 = B) ∧
    (∃ C : ℤ, (g 1 0) ^ 2 = (N : ℝ) * C) ∧
    (∃ E : ℤ, g 0 0 * g 1 0 = E) ∧
    (∃ F : ℤ, (N : ℝ) * g 0 1 * g 1 1 = F) ∧
    (∃ P : ℤ, g 0 0 * g 1 1 = P) ∧
    (∃ Q : ℤ, g 0 1 * g 1 0 = Q) ∧
    (∀ γ : SL(2, ℤ), (N : ℤ) ∣ γ 1 0 →
      (∃ k : ℤ, g 0 0 * g 0 1 * ((γ 1 1 - γ 0 0 : ℤ) : ℝ) = k) ∧
      (∃ k : ℤ, g 1 0 * g 1 1 * ((γ 0 0 - γ 1 1 : ℤ) : ℝ) = (N : ℝ) * k)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  -- Conjugate T = [[1, 1], [0, 1]]
  have hT_mem :=
    conj_mem_gamma0GL_of_mem_normSL hg (γ := ModularGroup.T) (by simp [ModularGroup.coe_T])
  obtain ⟨γT, hγTdvd, hγTeq⟩ := mem_gamma0GL_iff.mp hT_mem
  have hT_ent := conj_entries_of_det_one hg.1 ModularGroup.T
  have hT00 : (γT 0 0 : ℝ) = g 0 0 * g 1 1 - g 0 1 * g 1 0 - g 0 0 * g 1 0 := by
    rw [mapGL_entry_eq hγTeq 0 0, hT_ent.1]; simp [ModularGroup.coe_T]
  have hT01 : (γT 0 1 : ℝ) = (g 0 0) ^ 2 := by
    rw [mapGL_entry_eq hγTeq 0 1, hT_ent.2.1]; simp [ModularGroup.coe_T]
  have hT10 : (γT 1 0 : ℝ) = -(g 1 0) ^ 2 := by
    rw [mapGL_entry_eq hγTeq 1 0, hT_ent.2.2.1]; simp [ModularGroup.coe_T]
  obtain ⟨cT, hcT⟩ := hγTdvd
  have hA : ∃ A : ℤ, (g 0 0) ^ 2 = A := ⟨γT 0 1, hT01.symm⟩
  have hC : ∃ C : ℤ, (g 1 0) ^ 2 = (N : ℝ) * C := ⟨-cT, by
    have : (γT 1 0 : ℝ) = (N : ℝ) * (cT : ℝ) := by exact_mod_cast hcT
    push_cast; linarith⟩
  have hE : ∃ E : ℤ, g 0 0 * g 1 0 = E := ⟨1 - γT 0 0, by
    have hdet := gl_det_fin_two hg.1
    push_cast; linarith⟩
  -- Conjugate U = [[1, 0], [N, 1]]
  obtain ⟨U, hU00, hU01, hU10, hU11⟩ := mkSL2Z (a := 1) (b := 0) (c := (N : ℤ)) (d := 1) (by ring)
  have hU_mem := conj_mem_gamma0GL_of_mem_normSL hg (γ := U) (by rw [hU10])
  obtain ⟨γU, hγUdvd, hγUeq⟩ := mem_gamma0GL_iff.mp hU_mem
  have hU_ent := conj_entries_of_det_one hg.1 U
  have hU00_eq : (γU 0 0 : ℝ) = g 0 0 * g 1 1 - g 0 1 * g 1 0 + g 0 1 * g 1 1 * (N : ℝ) := by
    rw [mapGL_entry_eq hγUeq 0 0, hU_ent.1, hU00, hU01, hU10, hU11]; push_cast; ring
  have hU01_eq : (γU 0 1 : ℝ) = -(g 0 1) ^ 2 * (N : ℝ) := by
    rw [mapGL_entry_eq hγUeq 0 1, hU_ent.2.1, hU00, hU01, hU10, hU11]; push_cast; ring
  have hU10_eq : (γU 1 0 : ℝ) = (g 1 1) ^ 2 * (N : ℝ) := by
    rw [mapGL_entry_eq hγUeq 1 0, hU_ent.2.2.1, hU00, hU01, hU10, hU11]; push_cast; ring
  obtain ⟨cU, hcU⟩ := hγUdvd
  have hD : ∃ D : ℤ, (g 1 1) ^ 2 = D := ⟨cU, by
    have : (γU 1 0 : ℝ) = (N : ℝ) * (cU : ℝ) := by exact_mod_cast hcU
    apply mul_right_cancel₀ hNne; linarith⟩
  have hB : ∃ B : ℤ, (N : ℝ) * (g 0 1) ^ 2 = B := ⟨-γU 0 1, by push_cast; linarith⟩
  have hF : ∃ F : ℤ, (N : ℝ) * g 0 1 * g 1 1 = F := ⟨γU 0 0 - 1, by
    have hdet := gl_det_fin_two hg.1
    push_cast; linarith⟩
  obtain ⟨A, hAeq⟩ := hA
  obtain ⟨D, hDeq⟩ := hD
  obtain ⟨B, hBeq⟩ := hB
  obtain ⟨C, hCeq⟩ := hC
  have hPQ := int_of_sq_int_and_diff_one (u := g 0 0 * g 1 1) (v := g 0 1 * g 1 0)
    (U := A * D) (V := B * C)
    (by push_cast; rw [← hAeq, ← hDeq]; ring)
    (by push_cast; rw [← hBeq, show (C : ℝ) = (g 1 0) ^ 2 / (N : ℝ) by
      rw [eq_div_iff hNne]; linarith]; field_simp [hNne])
    (gl_det_fin_two hg.1)
  refine ⟨⟨A, hAeq⟩, ⟨D, hDeq⟩, ⟨B, hBeq⟩, ⟨C, hCeq⟩, hE, hF, hPQ.1, hPQ.2, ?_⟩
  intro γ hγdvd
  obtain ⟨z0, hz0⟩ := hγdvd
  have hmem := conj_mem_gamma0GL_of_mem_normSL hg (γ := γ) ⟨z0, hz0⟩
  obtain ⟨γ', hγ'dvd, hγ'eq⟩ := mem_gamma0GL_iff.mp hmem
  obtain ⟨c', hc'⟩ := hγ'dvd
  have hent := conj_entries_of_det_one hg.1 γ
  have h01 : (γ' 0 1 : ℝ) = g 0 0 * g 0 1 * ((γ 1 1 : ℝ) - (γ 0 0 : ℝ)) +
      (g 0 0) ^ 2 * (γ 0 1 : ℝ) - (g 0 1) ^ 2 * (γ 1 0 : ℝ) := by
    rw [mapGL_entry_eq hγ'eq 0 1, hent.2.1]
  have h10 : (γ' 1 0 : ℝ) = g 1 0 * g 1 1 * ((γ 0 0 : ℝ) - (γ 1 1 : ℝ)) -
      (g 1 0) ^ 2 * (γ 0 1 : ℝ) + (g 1 1) ^ 2 * (γ 1 0 : ℝ) := by
    rw [mapGL_entry_eq hγ'eq 1 0, hent.2.2.1]
  have hz0R : (γ 1 0 : ℝ) = (N : ℝ) * (z0 : ℝ) := by exact_mod_cast hz0
  have hc'R : (γ' 1 0 : ℝ) = (N : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
  refine ⟨⟨γ' 0 1 - A * γ 0 1 + B * z0, ?_⟩, ⟨c' + C * γ 0 1 - D * z0, ?_⟩⟩
  · push_cast
    rw [h01, hAeq, hz0R]
    have : (g 0 1) ^ 2 * ((N : ℝ) * (z0 : ℝ)) = (B : ℝ) * (z0 : ℝ) := by
      rw [← hBeq]; ring
    linarith
  · push_cast
    have hmul1 : (N : ℝ) * ((c' : ℝ) + (C : ℝ) * (γ 0 1 : ℝ) - (D : ℝ) * (z0 : ℝ)) =
        (γ' 1 0 : ℝ) + (g 1 0) ^ 2 * (γ 0 1 : ℝ) - (g 1 1) ^ 2 * (γ 1 0 : ℝ) := by
      rw [hc'R, hz0R, hCeq, hDeq]; ring
    linarith [h10, hmul1]

lemma isCusp_of_rat_gamma0GL {N : ℕ} (hN : 1 ≤ N) (c : OnePoint ℝ)
    (hc : IsCusp c 𝒮ℒ) : IsCusp c (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  have hfin : (CongruenceSubgroup.Gamma0 N).FiniteIndex := inferInstance
  have hrel : (gamma0GL N).relIndex 𝒮ℒ ≠ 0 := by
    have hidx : (gamma0GL N).relIndex 𝒮ℒ = (CongruenceSubgroup.Gamma0 N).index := by
      have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := by
        intro a b hab
        ext i j
        have := mapGL_entry_eq hab i j
        simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe,
          Int.coe_castRingHom, map_apply] at this
        exact_mod_cast this
      rw [Subgroup.relIndex, gamma0GL, show 𝒮ℒ = (mapGL ℝ).range from rfl,
        ← Subgroup.index_comap_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]
      congr 1
      ext x
      simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hinj hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [hidx]
    exact hfin.index_ne_zero
  exact (isCusp_iff_of_relIndex_ne_zero (gamma0GL_le_SL2Z N) hrel c).mpr hc

private lemma isCusp_mono {H₁ H₂ : Subgroup (GL (Fin 2) ℝ)} (h : H₁ ≤ H₂) {c : OnePoint ℝ}
    (hc : IsCusp c H₁) : IsCusp c H₂ := by
  obtain ⟨g, hg, hpar, hfix⟩ := hc
  exact ⟨g, h hg, hpar, hfix⟩

private lemma exists_mem_normSL_smul_infty_eq_inv_nat {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ g ∈ normSL N, g 1 0 ≠ 0 ∧ g 1 0 = (q : ℝ) * g 0 0 := by
  obtain ⟨γ, h00, _, h10, _⟩ := mkSL2Z (a := 1) (b := 0) (c := (q : ℤ)) (d := 1) (by ring)
  have hcSL : IsCusp (mapGL ℝ γ • (∞ : OnePoint ℝ)) 𝒮ℒ :=
    isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
  have hcΓ : IsCusp (mapGL ℝ γ • (∞ : OnePoint ℝ)) Γ :=
    isCusp_mono hcong.gamma0_le (isCusp_of_rat_gamma0GL hcong.one_le _ hcSL)
  obtain ⟨g₀, hg₀, hg₀_eq⟩ := hΓ.isSingleCuspAtInfty.exists_smul_eq_infty hcΓ
  refine ⟨g₀⁻¹, le_normSL hΓ hcong (Γ.inv_mem hg₀), ?_⟩
  have hsmul : g₀⁻¹ • (∞ : OnePoint ℝ) = mapGL ℝ γ • (∞ : OnePoint ℝ) := by
    calc g₀⁻¹ • (∞ : OnePoint ℝ) = g₀⁻¹ • (g₀ • (mapGL ℝ γ • (∞ : OnePoint ℝ))) := by rw [hg₀_eq]
      _ = mapGL ℝ γ • (∞ : OnePoint ℝ) := inv_smul_smul g₀ _
  rw [smul_infty_eq_ite, smul_infty_eq_ite] at hsmul
  have hγ10 : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (q : ℝ) := by
    simp [mapGL_coe_matrix, h10]
  have hγ00 : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
    simp [mapGL_coe_matrix, h00]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hγ10, hγ00, ite_eq_right_iff.mpr (fun h ↦ absurd h hqne)] at hsmul
  by_cases hc0 : ((g₀⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
  · simp [hc0] at hsmul
  · simp only [hc0, ↓reduceIte] at hsmul
    have hval : ((g₀⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 /
        ((g₀⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / (q : ℝ) :=
      OnePoint.coe_eq_coe.mp hsmul
    refine ⟨hc0, ?_⟩
    rw [div_eq_div_iff hc0 hqne] at hval
    linarith

private lemma prime_factorization_bound_of_oneCusp {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    {p : ℕ} (hp : p.Prime) {x w : ℤ} {γ : SL(2, ℤ)} (hγ : (N : ℤ) ∣ γ 1 0)
    (h00 : γ 0 0 = x) (h11 : γ 1 1 = w) (hux : x ≠ w) :
    N.factorization p / 2 ≤ (Int.natAbs (x - w)).factorization p := by
  set e := N.factorization p
  set r := e / 2
  by_cases hr : r = 0
  · rw [hr]; exact Nat.zero_le _
  have hNne : N ≠ 0 := by have := hcong.one_le; omega
  have hr_pos : 1 ≤ r := by omega
  have hq_pos : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  obtain ⟨g, hg, hc0, hca⟩ := exists_mem_normSL_smul_infty_eq_inv_nat hΓ hcong (p ^ r) hq_pos
  obtain ⟨⟨A, hA⟩, ⟨D, hD⟩, ⟨B, hB⟩, ⟨C, hC⟩, _, _, ⟨P, hP⟩, ⟨Q0, hQ0⟩, hxw⟩ :=
    normSL_integrality hcong.one_le hg
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hxw γ hγ
  rw [h00, h11] at hk₁ hk₂
  have hApos : 0 < A := by
    have ha0 : g 0 0 ≠ 0 := fun h ↦ hc0 (by rw [hca, h, mul_zero])
    have : (0 : ℝ) < (A : ℝ) := by rw [← hA]; positivity
    exact_mod_cast this
  have hBnn : 0 ≤ B := by
    have : (0 : ℝ) ≤ (B : ℝ) := by rw [← hB]; positivity
    exact_mod_cast this
  have hCnn : 0 ≤ C := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmul : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) := by rw [← hC]; positivity
    have : (0 : ℝ) ≤ (C : ℝ) := nonneg_of_mul_nonneg_right hmul hNpos
    exact_mod_cast this
  have hDnn : 0 ≤ D := by
    have : (0 : ℝ) ≤ (D : ℝ) := by rw [← hD]; positivity
    exact_mod_cast this
  set An : ℕ := A.toNat
  set Bn : ℕ := B.toNat
  set Cn : ℕ := C.toNat
  set Dn : ℕ := D.toNat
  have hAn_eq : (An : ℤ) = A := Int.toNat_of_nonneg hApos.le
  have hBn_eq : (Bn : ℤ) = B := Int.toNat_of_nonneg hBnn
  have hCn_eq : (Cn : ℤ) = C := Int.toNat_of_nonneg hCnn
  have hDn_eq : (Dn : ℤ) = D := Int.toNat_of_nonneg hDnn
  have hAn_ne : An ≠ 0 := by omega
  have hAnR : (An : ℝ) = (g 0 0) ^ 2 := by rw [hA]; exact_mod_cast hAn_eq
  have hBnR : (Bn : ℝ) = (N : ℝ) * (g 0 1) ^ 2 := by rw [hB]; exact_mod_cast hBn_eq
  have hCnR_mul : (N : ℝ) * (Cn : ℝ) = (g 1 0) ^ 2 := by
    rw [show (Cn : ℝ) = (C : ℝ) by exact_mod_cast hCn_eq, ← hC]
  have hDnR : (Dn : ℝ) = (g 1 1) ^ 2 := by rw [hD]; exact_mod_cast hDn_eq
  -- Key integer identities:
  -- 1) (p^r)^2 * An = N * Cn
  have hNC : (p ^ r) ^ 2 * An = N * Cn := by
    have hR : ((p ^ r : ℕ) : ℝ) ^ 2 * (An : ℝ) = (N : ℝ) * (Cn : ℝ) := by
      rw [hAnR, hCnR_mul, hca]; ring
    exact_mod_cast hR
  have hCn_ne : Cn ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hNC
    exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero)) hAn_ne hNC
  -- 2) P - Q0 = 1, P^2 = An * Dn, Q0^2 = Bn * Cn
  have hPQ1 : P - Q0 = 1 := by
    have hR : ((P - Q0 : ℤ) : ℝ) = 1 := by push_cast; rw [← hP, ← hQ0]; exact gl_det_fin_two hg.1
    exact_mod_cast hR
  have hP2 : P ^ 2 = (An : ℤ) * (Dn : ℤ) := by
    have hR : (P : ℝ) ^ 2 = (An : ℝ) * (Dn : ℝ) := by
      rw [← hP, hAnR, hDnR]; ring
    exact_mod_cast hR
  have hQ02 : Q0 ^ 2 = (Bn : ℤ) * (Cn : ℤ) := by
    have hNneR : (N : ℝ) ≠ 0 := by exact_mod_cast hNne
    have hR : (Q0 : ℝ) ^ 2 = (Bn : ℝ) * (Cn : ℝ) := by
      have hCnR : (Cn : ℝ) = (g 1 0) ^ 2 / (N : ℝ) := by
        rw [eq_div_iff hNneR]; linarith [hCnR_mul]
      rw [← hQ0, hBnR, hCnR]; field_simp [hNneR]
    exact_mod_cast hR
  -- 3) N ∣ An * Bn * u^2 and N^2 ∣ (p^r)^2 * An * Dn * u^2 where u = |x - w|
  set u : ℕ := Int.natAbs (x - w)
  have hu_ne : u ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hux)
  have hdiv1 : N ∣ An * Bn * u ^ 2 := by
    refine ⟨Int.natAbs k₁ ^ 2, ?_⟩
    have hR : ((An * Bn * u ^ 2 : ℕ) : ℝ) = ((N * Int.natAbs k₁ ^ 2 : ℕ) : ℝ) := by
      have huR : (u : ℝ) ^ 2 = ((w - x : ℤ) : ℝ) ^ 2 := by
        have : (u : ℤ) ^ 2 = (w - x) ^ 2 := by
          rw [show (u : ℤ) ^ 2 = (x - w) ^ 2 from Int.natAbs_sq (x - w)]; ring
        exact_mod_cast this
      have hk1R : (Int.natAbs k₁ : ℝ) ^ 2 = (k₁ : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      push_cast; rw [hAnR, hBnR, huR, hk1R, ← hk₁]; ring
    exact_mod_cast hR
  have hdiv2 : N ^ 2 ∣ (p ^ r) ^ 2 * An * Dn * u ^ 2 := by
    refine ⟨Int.natAbs k₂ ^ 2, ?_⟩
    have hR : (((p ^ r) ^ 2 * An * Dn * u ^ 2 : ℕ) : ℝ) =
        ((N ^ 2 * Int.natAbs k₂ ^ 2 : ℕ) : ℝ) := by
      have huR : (u : ℝ) ^ 2 = ((x - w : ℤ) : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      have hk2R : (Int.natAbs k₂ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      push_cast; rw [hAnR, hDnR, huR, hk2R]
      have hsq : ((N : ℝ) * (k₂ : ℝ)) ^ 2 = (g 1 0 * g 1 1 * ((x - w : ℤ) : ℝ)) ^ 2 := by rw [hk₂]
      rw [hca] at hsq
      push_cast at hsq ⊢
      nlinarith [hsq]
    exact_mod_cast hR
  -- Valuation of hNC: 2 * r + v_p(An) = e + v_p(Cn)
  have hvNC : 2 * r + An.factorization p = e + Cn.factorization p := by
    have h := congrArg (fun n : ℕ ↦ n.factorization p) hNC
    rw [Nat.factorization_mul (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero)) hAn_ne,
      Nat.factorization_mul hNne hCn_ne, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      hp.factorization_self] at h
    simpa [e] using h
  -- Case split on whether p ∣ An * Dn
  by_cases hpAD : p ∣ An * Dn
  · -- Then p ∣ P^2 ⇒ p ∣ P ⇒ ¬ p ∣ Q0 ⇒ ¬ p ∣ Bn * Cn
    have hpP : (p : ℤ) ∣ P := by
      have hpP2 : (p : ℤ) ∣ P ^ 2 := by rw [hP2]; exact_mod_cast hpAD
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpP2
    have hpNotQ : ¬ (p : ℤ) ∣ Q0 := fun hpQ ↦ by
      have h1 : (p : ℤ) ∣ 1 := by rw [← hPQ1]; exact dvd_sub hpP hpQ
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      exact hp.not_dvd_one this
    have hpNotBC : ¬ p ∣ Bn * Cn := fun hBC ↦ by
      have hpQ2 : (p : ℤ) ∣ Q0 ^ 2 := by rw [hQ02]; exact_mod_cast hBC
      exact hpNotQ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpQ2)
    have hBn_ne : Bn ≠ 0 := fun h0 ↦ hpNotBC (by simp [h0])
    have hvB : Bn.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hpNotBC (dvd_mul_of_dvd_left h Cn)
    have hvC : Cn.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hpNotBC (dvd_mul_of_dvd_right h Bn)
    -- From hdiv1: e ≤ v_p(An) + v_p(Bn) + 2 * v_p(u)
    have hle1 : e ≤ (An * Bn * u ^ 2).factorization p :=
      (Nat.factorization_le_iff_dvd hNne (mul_ne_zero (mul_ne_zero hAn_ne hBn_ne)
        (pow_ne_zero 2 hu_ne))).mpr hdiv1 p
    rw [Nat.factorization_mul (mul_ne_zero hAn_ne hBn_ne) (pow_ne_zero 2 hu_ne),
      Nat.factorization_mul hAn_ne hBn_ne, Nat.factorization_pow] at hle1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hvB] at hle1
    omega
  · -- ¬ p ∣ An * Dn ⇒ Dn ≠ 0, v_p(An) = 0, v_p(Dn) = 0
    have hDn_ne : Dn ≠ 0 := fun h0 ↦ hpAD (by simp [h0])
    have hvA : An.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hpAD (dvd_mul_of_dvd_left h Dn)
    have hvD : Dn.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hpAD (dvd_mul_of_dvd_right h An)
    have hle2 : (N ^ 2).factorization p ≤ ((p ^ r) ^ 2 * An * Dn * u ^ 2).factorization p :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hNne)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero)) hAn_ne)
          hDn_ne) (pow_ne_zero 2 hu_ne))).mpr hdiv2 p
    rw [Nat.factorization_pow,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero))
        hAn_ne) hDn_ne) (pow_ne_zero 2 hu_ne),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero)) hAn_ne) hDn_ne,
      Nat.factorization_mul (pow_ne_zero 2 (pow_ne_zero r hp.ne_zero)) hAn_ne,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      at hle2
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self,
      hvA, hvD] at hle2
    -- Note 2*r = e + v_p(Cn) ≥ e, and r = e/2 ⇒ e = 2*r ⇒ e - r = r!
    omega

private lemma exists_crt_unit (N p : ℕ) (hp : p.Prime) (hN : 1 ≤ N) (a : ℤ)
    (ha : IsCoprime a (p : ℤ)) :
    ∃ x : ℤ, IsCoprime x (N : ℤ) ∧ ((p ^ N.factorization p : ℕ) : ℤ) ∣ x - a := by
  set e := N.factorization p
  set M := N / p ^ e
  have hNne : N ≠ 0 := by omega
  have hpe_dvd : p ^ e ∣ N := Nat.ordProj_dvd N p
  have hNM : p ^ e * M = N := Nat.mul_div_cancel' hpe_dvd
  have hcop_peM : Nat.Coprime (p ^ e) M := by
    have hnot : ¬ p ∣ M := by
      intro hpM
      have : p ^ (e + 1) ∣ N := by
        obtain ⟨k, hk⟩ := hpM
        exact ⟨k, by rw [← hNM, hk, pow_succ]; ring⟩
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero (e + 1) hp.ne_zero) hNne).mpr this p
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self] at hle
      simp only [smul_eq_mul, mul_one] at hle
      omega
    exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_peM
  set x : ℤ := a * ((M : ℤ) * v) + 1 * ((p ^ e : ℕ) * u)
  have hxa : ((p ^ e : ℕ) : ℤ) ∣ x - a := by
    refine ⟨u - a * u, ?_⟩
    have h1 : (M : ℤ) * v = 1 - ((p ^ e : ℕ) : ℤ) * u := by
      push_cast at huv ⊢; linear_combination huv
    dsimp [x]; push_cast at h1 ⊢; rw [h1]; ring
  have hxM : (M : ℤ) ∣ x - 1 := by
    refine ⟨a * v - v, ?_⟩
    have h1 : ((p ^ e : ℕ) : ℤ) * u = 1 - (M : ℤ) * v := by
      push_cast at huv ⊢; linear_combination huv
    dsimp [x]; push_cast at h1 ⊢; rw [h1]; ring
  have hx_pe : IsCoprime x ((p ^ e : ℕ) : ℤ) := by
    have hcop_a : IsCoprime a ((p ^ e : ℕ) : ℤ) := by
      push_cast; exact ha.pow_right
    obtain ⟨k, hk⟩ := hxa
    have hxeq : x = a + ((p ^ e : ℕ) : ℤ) * k := by linarith
    rw [hxeq]
    exact hcop_a.add_mul_left_left k
  have hx_M : IsCoprime x (M : ℤ) := by
    obtain ⟨k, hk⟩ := hxM
    have hxeq : x = 1 + (M : ℤ) * k := by linarith
    rw [hxeq]
    exact isCoprime_one_left.add_mul_left_left k
  refine ⟨x, ?_, hxa⟩
  rw [← hNM, Nat.cast_mul]
  exact hx_pe.mul_right hx_M

private lemma level_prime_factorization_bounds {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    N.factorization 2 ≤ 7 ∧ N.factorization 3 ≤ 3 ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → N.factorization p ≤ 1 := by
  have hstep : ∀ (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : IsCoprime a (p : ℤ)) (k : ℕ),
      (¬ (p ^ (k + 1) : ℕ) ∣ Int.natAbs (a ^ 2 - 1)) →
      N.factorization p < 2 * (k + 1) := by
    intro p hp a ha k hndvd
    by_contra hge
    push Not at hge
    have he_ge : k + 1 ≤ N.factorization p := by omega
    obtain ⟨x, hx_cop, hxa⟩ := exists_crt_unit N p hp hcong.one_le a ha
    obtain ⟨γ, hγdvd, h00, hxwN⟩ := exists_gamma0_of_coprime N hx_cop
    set w := γ 1 1
    have hpe_dvd_N : ((p ^ N.factorization p : ℕ) : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p)
    have hpk_dvd_pe : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ N.factorization p : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow p he_ge)
    have hpk_dvd_xw1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x * w - 1 :=
      (hpk_dvd_pe.trans hpe_dvd_N).trans (by rwa [← h00])
    have hpk_dvd_xa : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x - a := hpk_dvd_pe.trans hxa
    have haxw : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a * (x - w) - (a ^ 2 - 1) := by
      obtain ⟨t₁, ht₁⟩ := hpk_dvd_xa
      obtain ⟨t₂, ht₂⟩ := hpk_dvd_xw1
      refine ⟨(a + w) * t₁ - t₂, ?_⟩
      have : a * (x - w) - (a ^ 2 - 1) = (x - a) * (a + w) - (x * w - 1) := by ring
      rw [this, ht₁, ht₂]; ring
    have hpk_not_xw : ¬ ((p ^ (k + 1) : ℕ) : ℤ) ∣ (x - w) := fun hd ↦ by
      have hd' : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a ^ 2 - 1 := by
        have := dvd_sub (dvd_mul_of_dvd_right hd a) haxw
        simpa using this
      exact hndvd (Int.natCast_dvd.mp hd')
    have hux : x ≠ w := fun heq ↦ hpk_not_xw (by rw [heq, sub_self]; exact dvd_zero _)
    have hbd := prime_factorization_bound_of_oneCusp hΓ hcong hp hγdvd h00 rfl hux
    have hlt : (Int.natAbs (x - w)).factorization p < k + 1 := by
      by_contra hge'
      push Not at hge'
      have : p ^ (k + 1) ∣ Int.natAbs (x - w) :=
        (pow_dvd_pow p hge').trans (Nat.ordProj_dvd _ p)
      exact hpk_not_xw (Int.natCast_dvd.mpr this)
    dsimp [w] at hlt
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h2 := hstep 2 Nat.prime_two 3 (by decide) 3 (by decide)
    omega
  · have h3 := hstep 3 Nat.prime_three 2 (by decide) 1 (by decide)
    omega
  · intro p hp hp5
    have ha : IsCoprime (2 : ℤ) (p : ℤ) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Nat.isCoprime_iff_coprime]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ by
        rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p with rfl; omega)
    have hnd : ¬ p ^ 1 ∣ Int.natAbs ((2 : ℤ) ^ 2 - 1) := by
      simp only [pow_one]
      have : Int.natAbs ((2 : ℤ) ^ 2 - 1) = 3 := by decide
      rw [this]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hp_lt := hstep p hp 2 ha 0 hnd
    omega

private lemma level_decomp_of_bounds {N : ℕ} (hN : 1 ≤ N)
    (h2 : N.factorization 2 ≤ 7) (h3 : N.factorization 3 ≤ 3)
    (h5 : ∀ p : ℕ, p.Prime → 5 ≤ p → N.factorization p ≤ 1) :
    ∃ h Q : ℕ, 0 < h ∧ h ∣ 24 ∧ 0 < Q ∧ Squarefree Q ∧ N = h ^ 2 * Q := by
  let h : ℕ := 2 ^ (N.factorization 2 / 2) * 3 ^ (N.factorization 3 / 2)
  have hh_pos : 0 < h := by positivity
  have hh_dvd24 : h ∣ 24 := by
    have h2' : 2 ^ (N.factorization 2 / 2) ∣ 2 ^ 3 := pow_dvd_pow 2 (by omega)
    have h3' : 3 ^ (N.factorization 3 / 2) ∣ 3 ^ 1 := pow_dvd_pow 3 (by omega)
    have : h ∣ 2 ^ 3 * 3 ^ 1 := mul_dvd_mul h2' h3'
    simpa using this
  have hh2_dvd : h ^ 2 ∣ N := by
    have hNne : N ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hh_pos.ne') hNne]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        rw [Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
        omega
      · by_cases hp3 : p = 3
        · subst hp3
          rw [Nat.prime_three.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦
              hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd),
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦
              hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)]
          simp
    · rw [Nat.factorization_eq_zero_of_not_prime 2 hp,
        Nat.factorization_eq_zero_of_not_prime 3 hp]
      simp
  set Q := N / h ^ 2
  have hNQ : N = h ^ 2 * Q := (Nat.mul_div_cancel' hh2_dvd).symm
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hNQ; omega
  have hQ_sq : Squarefree Q := by
    rw [Nat.squarefree_iff_factorization_le_one hQ_pos.ne']
    intro p
    by_cases hp : p.Prime
    · have hfac : N.factorization p = 2 * h.factorization p + Q.factorization p := by
        have := congrArg (fun n : ℕ ↦ n.factorization p) hNQ
        rw [Nat.factorization_mul (pow_ne_zero 2 hh_pos.ne') hQ_pos.ne',
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
        exact this
      have hhfac : h.factorization p =
          (N.factorization 2 / 2) * (2 : ℕ).factorization p +
          (N.factorization 3 / 2) * (3 : ℕ).factorization p := by
        rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hp2 : p = 2
      · subst hp2
        rw [Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)] at hhfac
        omega
      · by_cases hp3 : p = 3
        · subst hp3
          rw [Nat.prime_three.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)] at hhfac
          omega
        · have hp5 : 5 ≤ p := by
            have := hp.two_le
            have hne4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
            omega
          have := h5 p hp hp5
          omega
    · rw [Nat.factorization_eq_zero_of_not_prime Q hp]
      exact Nat.zero_le 1
  exact ⟨h, Q, hh_pos, hh_dvd24, hQ_pos, hQ_sq, hNQ⟩

/-! ### Explicit characterization of `normSL (h^2 * Q)` -/

private lemma dvd_sub_of_dvd_24 {h : ℕ} (hh : h ∣ 24) {x w : ℤ}
    (hxw : ((h ^ 2 : ℕ) : ℤ) ∣ x * w - 1) : (h : ℤ) ∣ w - x := by
  have h24 : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 6 ∨ h = 8 ∨ h = 12 ∨ h = 24 := by
    have hle : h ≤ 24 := Nat.le_of_dvd (by decide) hh
    have hpos : 0 < h := Nat.pos_of_dvd_of_pos hh (by decide)
    interval_cases h <;> simp_all
  have hstep : ∀ d : ℕ, (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 8) →
      ((d ^ 2 : ℕ) : ℤ) ∣ x * w - 1 → (d : ℤ) ∣ w - x := by
    intro d hd hdiv
    have hcop : IsCoprime x (d : ℤ) := by
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨w, -(d : ℤ) * k, ?_⟩
      push_cast at hk
      linear_combination hk
    have hodd_of : IsCoprime x (2 : ℤ) → x % 2 = 1 := fun h2 ↦ by
      have hne : x % 2 ≠ 0 := fun h0 ↦ by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
        obtain ⟨a, b, hab⟩ := h2
        have h1 : (2 : ℤ) ∣ 1 := ⟨a * k + b, by linear_combination -hab⟩
        exact absurd h1 (by norm_num)
      omega
    have hd_dvd_x2 : (d : ℤ) ∣ x ^ 2 - 1 := by
      rcases hd with rfl | rfl | rfl | rfl
      · have h1 := hodd_of hcop
        set q := x / 2
        have h2 : x = 2 * q + 1 := by omega
        refine ⟨q * (2 * q + 2), ?_⟩
        rw [h2]; ring
      · have hne : x % 3 ≠ 0 := fun h0 ↦ by
          obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
          obtain ⟨a, b, hab⟩ := hcop
          have h1 : (3 : ℤ) ∣ 1 := ⟨a * k + b, by linear_combination -hab⟩
          exact absurd h1 (by norm_num)
        set q := x / 3
        have h2 : x = 3 * q + x % 3 := by omega
        have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hcases with h1 | h1
        · refine ⟨3 * q ^ 2 + 2 * q, ?_⟩; rw [h2, h1]; ring
        · refine ⟨3 * q ^ 2 + 4 * q + 1, ?_⟩; rw [h2, h1]; ring
      · have h1 := hodd_of (hcop.of_isCoprime_of_dvd_right (by norm_num))
        set q := x / 2
        have hx : x = 2 * q + 1 := by omega
        refine ⟨q * (q + 1), ?_⟩; rw [hx]; ring
      · have h1 := hodd_of (hcop.of_isCoprime_of_dvd_right (by norm_num))
        set q := x / 2
        have hx : x = 2 * q + 1 := by omega
        have heven : (2 : ℤ) ∣ q * (q + 1) := by
          rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (q + 1), by rw [hk]; ring⟩
          · exact ⟨q * (k + 1), by rw [hk]; ring⟩
        obtain ⟨m, hm⟩ := heven
        exact ⟨m, by rw [hx]; linear_combination 4 * hm⟩
    have hd_dvd_mul : (d : ℤ) ∣ x * (w - x) := by
      have hd_dvd_d2 : (d : ℤ) ∣ ((d ^ 2 : ℕ) : ℤ) := by
        push_cast; exact dvd_pow_self _ (by norm_num)
      have h1 : (d : ℤ) ∣ (x * w - 1) - (x ^ 2 - 1) := dvd_sub (hd_dvd_d2.trans hdiv) hd_dvd_x2
      convert h1 using 1; ring
    exact hcop.symm.dvd_of_dvd_mul_left hd_dvd_mul
  rcases h24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact hstep 2 (Or.inl rfl) hxw
  · exact hstep 3 (Or.inr (Or.inl rfl)) hxw
  · exact hstep 4 (Or.inr (Or.inr (Or.inl rfl))) hxw
  · have h2 := hstep 2 (Or.inl rfl)
      (dvd_trans (by norm_num : ((2 ^ 2 : ℕ) : ℤ) ∣ (6 ^ 2 : ℕ)) hxw)
    have h3 := hstep 3 (Or.inr (Or.inl rfl))
      (dvd_trans (by norm_num : ((3 ^ 2 : ℕ) : ℤ) ∣ (6 ^ 2 : ℕ)) hxw)
    exact IsCoprime.mul_dvd ⟨-1, 1, by ring⟩ h2 h3
  · exact hstep 8 (Or.inr (Or.inr (Or.inr rfl))) hxw
  · have h4 := hstep 4 (Or.inr (Or.inr (Or.inl rfl)))
      (dvd_trans (by norm_num : ((4 ^ 2 : ℕ) : ℤ) ∣ (12 ^ 2 : ℕ)) hxw)
    have h3 := hstep 3 (Or.inr (Or.inl rfl))
      (dvd_trans (by norm_num : ((3 ^ 2 : ℕ) : ℤ) ∣ (12 ^ 2 : ℕ)) hxw)
    exact IsCoprime.mul_dvd ⟨1, -1, by ring⟩ h4 h3
  · have h8 := hstep 8 (Or.inr (Or.inr (Or.inr rfl)))
      (dvd_trans (by norm_num : ((8 ^ 2 : ℕ) : ℤ) ∣ (24 ^ 2 : ℕ)) hxw)
    have h3 := hstep 3 (Or.inr (Or.inl rfl))
      (dvd_trans (by norm_num : ((3 ^ 2 : ℕ) : ℤ) ∣ (24 ^ 2 : ℕ)) hxw)
    exact IsCoprime.mul_dvd ⟨-1, 3, by ring⟩ h8 h3

private lemma isSquare_of_even_factorization {m : ℕ} (hm : m ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → Even (m.factorization p)) : ∃ k : ℕ, m = k ^ 2 := by
  let k := m.factorization.prod fun p e ↦ p ^ (e / 2)
  refine ⟨k, ?_⟩
  have hm_eq := (Nat.prod_factorization_pow_eq_self hm).symm
  rw [sq, ← Finsupp.prod_mul]
  conv_lhs => rw [hm_eq]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr⟩ := heven p hp_prime
  rw [hr, show (r + r) / 2 = r by omega, ← pow_add]

private lemma exists_sq_of_mul_sq_aux {h Q d X Y Z : ℕ}
    (hh : 0 < h) (hQ : 0 < Q) (hQsq : Squarefree Q)
    (hd_dvd : d ∣ Q) (hd_pos : 0 < d)
    (hZ2 : Z ^ 2 = h ^ 2 * Q * X * Y)
    (hcop : Nat.Coprime X Y)
    (hY0 : Y = 0 → d = 1 ∧ X = 1)
    (hdY : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ Y)
    (hndX : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p ∣ d → ¬ p ∣ X) :
    ∃ u : ℕ, d * X = u ^ 2 := by
  by_cases hX0 : X = 0
  · exact ⟨0, by simp [hX0]⟩
  by_cases hY0' : Y = 0
  · obtain ⟨rfl, rfl⟩ := hY0 hY0'
    exact ⟨1, by norm_num⟩
  refine isSquare_of_even_factorization (mul_ne_zero hd_pos.ne' hX0) fun p hp ↦ ?_
  rw [Nat.factorization_mul hd_pos.ne' hX0, Finsupp.add_apply]
  have hZev : Even ((h ^ 2 * Q * X * Y).factorization p) := by
    rw [← hZ2, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact even_two_mul _
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hh.ne') hQ.ne') hX0) hY0',
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hh.ne') hQ.ne') hX0,
    Nat.factorization_mul (pow_ne_zero 2 hh.ne') hQ.ne', Nat.factorization_pow] at hZev
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hZev
  by_cases hpQ : p ∣ Q
  · have hQ1 : Q.factorization p = 1 := by
      have hle := (Nat.squarefree_iff_factorization_le_one hQ.ne').mp hQsq p
      have hpos := hp.factorization_pos_of_dvd hQ.ne' hpQ
      omega
    by_cases hpd : p ∣ d
    · have hd1 : d.factorization p = 1 := by
        have hle := (Nat.squarefree_iff_factorization_le_one hd_pos.ne').mp
          (hQsq.squarefree_of_dvd hd_dvd) p
        have hpos := hp.factorization_pos_of_dvd hd_pos.ne' hpd
        omega
      have hY0p : Y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hdY p hp hpd)
      rw [hQ1, hY0p] at hZev
      rw [hd1]
      obtain ⟨t, ht⟩ := hZev
      exact ⟨t - h.factorization p, by omega⟩
    · have hd0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
      have hX0p : X.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hndX p hp hpQ hpd)
      rw [hd0, hX0p]
      exact Even.zero
  · have hQ0p : Q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpQ
    have hd0 : d.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h' ↦ hpQ (h'.trans hd_dvd)
    rw [hd0, zero_add]
    by_cases hpX : p ∣ X
    · have hpNotY : ¬ p ∣ Y := fun hpY ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpX hpY)
      have hY0p : Y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpNotY
      rw [hQ0p, hY0p] at hZev
      obtain ⟨t, ht⟩ := hZev
      exact ⟨t - h.factorization p, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpX]
      exact Even.zero

private lemma mem_normSL_mp {h Q : ℕ} (hh : 0 < h)
    (hQ : 0 < Q) (hQsq : Squarefree Q) {g : GL (Fin 2) ℝ} (hg : g ∈ normSL (h ^ 2 * Q)) :
    ∃ e : ℕ, e ∣ Q ∧ 0 < e ∧ ∃ α β γ δ : ℤ,
      (e : ℤ) * α * δ - ((Q / e : ℕ) : ℤ) * β * γ = 1 ∧
      g 0 0 = Real.sqrt e * α ∧
      g 0 1 = β / ((h : ℝ) * Real.sqrt e) ∧
      g 1 0 = (h : ℝ) * (Q : ℝ) * γ / Real.sqrt e ∧
      g 1 1 = Real.sqrt e * δ := by
  have hNpos : 1 ≤ h ^ 2 * Q :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hh.ne') hQ.ne')
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨⟨A, hA⟩, ⟨D, hD⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ⟨F, hF⟩, ⟨P, hP⟩, ⟨Q0, hQ0⟩, _⟩ :=
    normSL_integrality hNpos hg
  have hAnn : 0 ≤ A := by
    have : (0 : ℝ) ≤ (A : ℝ) := by rw [← hA]; positivity
    exact_mod_cast this
  have hDnn : 0 ≤ D := by
    have : (0 : ℝ) ≤ (D : ℝ) := by rw [← hD]; positivity
    exact_mod_cast this
  have hBnn : 0 ≤ B := by
    have : (0 : ℝ) ≤ (B : ℝ) := by rw [← hB]; positivity
    exact_mod_cast this
  have hCnn : 0 ≤ C := by
    have hNposR : (0 : ℝ) < ((h ^ 2 * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h ^ 2 * Q)
    have hmul : (0 : ℝ) ≤ ((h ^ 2 * Q : ℕ) : ℝ) * (C : ℝ) := by rw [← hC]; positivity
    have : (0 : ℝ) ≤ (C : ℝ) := nonneg_of_mul_nonneg_right hmul hNposR
    exact_mod_cast this
  set An := A.toNat; set Dn := D.toNat; set Bn := B.toNat; set Cn := C.toNat
  have hAn : (An : ℤ) = A := Int.toNat_of_nonneg hAnn
  have hDn : (Dn : ℤ) = D := Int.toNat_of_nonneg hDnn
  have hBn : (Bn : ℤ) = B := Int.toNat_of_nonneg hBnn
  have hCn : (Cn : ℤ) = C := Int.toNat_of_nonneg hCnn
  have hPQ1 : P - Q0 = 1 := by
    have : ((P - Q0 : ℤ) : ℝ) = 1 := by push_cast; rw [← hP, ← hQ0]; exact gl_det_fin_two hg.1
    exact_mod_cast this
  have hAnR : (An : ℝ) = (g 0 0) ^ 2 := by rw [hA]; exact_mod_cast hAn
  have hDnR : (Dn : ℝ) = (g 1 1) ^ 2 := by rw [hD]; exact_mod_cast hDn
  have hBnR : (Bn : ℝ) = ((h ^ 2 * Q : ℕ) : ℝ) * (g 0 1) ^ 2 := by
    rw [hB]; exact_mod_cast hBn
  have hCnR_mul : ((h ^ 2 * Q : ℕ) : ℝ) * (Cn : ℝ) = (g 1 0) ^ 2 := by
    rw [show (Cn : ℝ) = (C : ℝ) by exact_mod_cast hCn, ← hC]
  have hP2 : Int.natAbs P ^ 2 = An * Dn := by
    have hR : ((Int.natAbs P ^ 2 : ℕ) : ℝ) = ((An * Dn : ℕ) : ℝ) := by
      have hPR : (Int.natAbs P : ℝ) ^ 2 = (P : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      push_cast; rw [hPR, ← hP, hAnR, hDnR]; ring
    exact_mod_cast hR
  have hQ02 : Int.natAbs Q0 ^ 2 = Bn * Cn := by
    have hNR : ((h ^ 2 * Q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ^ 2 * Q ≠ 0)
    have hR : ((Int.natAbs Q0 ^ 2 : ℕ) : ℝ) = ((Bn * Cn : ℕ) : ℝ) := by
      have hQR' : (Int.natAbs Q0 : ℝ) ^ 2 = (Q0 : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      have hCnR : (Cn : ℝ) = (g 1 0) ^ 2 / ((h ^ 2 * Q : ℕ) : ℝ) := by
        rw [eq_div_iff hNR]; linarith [hCnR_mul]
      push_cast; rw [hQR', ← hQ0, hBnR, hCnR]; field_simp [hNR]
    exact_mod_cast hR
  have hE2 : Int.natAbs E ^ 2 = h ^ 2 * Q * An * Cn := by
    have hR : ((Int.natAbs E ^ 2 : ℕ) : ℝ) = ((h ^ 2 * Q * An * Cn : ℕ) : ℝ) := by
      have hER : (Int.natAbs E : ℝ) ^ 2 = (E : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      push_cast at hCnR_mul ⊢; rw [hER, ← hE, hAnR]
      linear_combination -(g 0 0) ^ 2 * hCnR_mul
    exact_mod_cast hR
  have hF2 : Int.natAbs F ^ 2 = h ^ 2 * Q * Bn * Dn := by
    have hR : ((Int.natAbs F ^ 2 : ℕ) : ℝ) = ((h ^ 2 * Q * Bn * Dn : ℕ) : ℝ) := by
      have hFR : (Int.natAbs F : ℝ) ^ 2 = (F : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      push_cast at hBnR ⊢; rw [hFR, ← hF, hDnR, hBnR]; push_cast; ring
    exact_mod_cast hR
  have hcop_AD_BC : Nat.Coprime (An * Dn) (Bn * Cn) := by
    rw [← hP2, ← hQ02]
    have hcopPQ : IsCoprime P Q0 := ⟨1, -1, by linear_combination hPQ1⟩
    exact (Nat.coprime_iff_gcd_eq_one.mpr (Int.isCoprime_iff_gcd_eq_one.mp hcopPQ)).pow 2 2
  set e := Nat.gcd Q (Int.natAbs P)
  have he_dvd : e ∣ Q := Nat.gcd_dvd_left Q _
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left _ hQ
  set Q' := Q / e
  have hQeq : e * Q' = Q := Nat.mul_div_cancel' he_dvd
  have hQ'_dvd : Q' ∣ Q := ⟨e, by rw [mul_comm, hQeq]⟩
  have hQ'_pos : 0 < Q' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hQeq; omega
  have hcop_eQ' : Nat.Coprime e Q' := Nat.coprime_of_squarefree_mul (hQeq.symm ▸ hQsq)
  have hp_e_iff : ∀ {p : ℕ}, p.Prime → p ∣ Q → (p ∣ e ↔ p ∣ An * Dn) := by
    intro p hp hpQ
    rw [← hP2, hp.prime.dvd_pow_iff_dvd (by norm_num : 2 ≠ 0)]
    exact ⟨fun h ↦ h.trans (Nat.gcd_dvd_right Q _), fun h ↦ Nat.dvd_gcd hpQ h⟩
  have hAD_one_of_BC0 : Bn * Cn = 0 → e = 1 ∧ An * Dn = 1 := by
    intro hBC0
    have hQ0z : Q0 = 0 := Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hQ02, hBC0]))
    have hP1 : Int.natAbs P = 1 := by
      have hP1' : P = 1 := by linarith
      rw [hP1']; rfl
    exact ⟨by dsimp [e]; rw [hP1]; simp, by rw [← hP2, hP1]; norm_num⟩
  have hBC_one_of_AD0 : An * Dn = 0 → Q' = 1 ∧ Bn * Cn = 1 := by
    intro hAD0
    have hPz : P = 0 := Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hP2, hAD0]))
    have hQ01 : Int.natAbs Q0 = 1 := by
      have hQ01' : Q0 = -1 := by linarith
      rw [hQ01']; rfl
    have heQ : e = Q := by dsimp [e]; rw [hPz]; simp
    exact ⟨by dsimp [Q']; rw [heQ, Nat.div_self hQ], by rw [← hQ02, hQ01]; norm_num⟩
  have hsq_eA : ∃ a0 : ℕ, e * An = a0 ^ 2 :=
    exists_sq_of_mul_sq_aux hh hQ hQsq he_dvd he_pos hE2
      ((hcop_AD_BC.coprime_dvd_left (dvd_mul_right An Dn)).coprime_dvd_right
        (dvd_mul_left Cn Bn))
      (fun hC0 ↦ by
        obtain ⟨he1, hAD1⟩ := hAD_one_of_BC0 (by simp [hC0])
        exact ⟨he1, Nat.eq_one_of_mul_eq_one_right hAD1⟩)
      (fun p hp hpe hpC ↦
        hp.not_dvd_one (hcop_AD_BC ▸ Nat.dvd_gcd ((hp_e_iff hp (hpe.trans he_dvd)).mp hpe)
          (dvd_mul_of_dvd_right hpC Bn)))
      (fun p hp hpQ hne hpA ↦
        hne ((hp_e_iff hp hpQ).mpr (dvd_mul_of_dvd_left hpA Dn)))
  have hsq_eD : ∃ d0 : ℕ, e * Dn = d0 ^ 2 :=
    exists_sq_of_mul_sq_aux hh hQ hQsq he_dvd he_pos (by rw [hF2]; ring)
      ((hcop_AD_BC.coprime_dvd_left (dvd_mul_left Dn An)).coprime_dvd_right
        (dvd_mul_right Bn Cn))
      (fun hB0 ↦ by
        obtain ⟨he1, hAD1⟩ := hAD_one_of_BC0 (by simp [hB0])
        exact ⟨he1, Nat.eq_one_of_mul_eq_one_left hAD1⟩)
      (fun p hp hpe hpB ↦
        hp.not_dvd_one (hcop_AD_BC ▸ Nat.dvd_gcd ((hp_e_iff hp (hpe.trans he_dvd)).mp hpe)
          (dvd_mul_of_dvd_left hpB Cn)))
      (fun p hp hpQ hne hpD ↦
        hne ((hp_e_iff hp hpQ).mpr (dvd_mul_of_dvd_right hpD An)))
  have hsq_QB : ∃ b0 : ℕ, Q' * Bn = b0 ^ 2 :=
    exists_sq_of_mul_sq_aux hh hQ hQsq hQ'_dvd hQ'_pos hF2
      ((hcop_AD_BC.symm.coprime_dvd_left (dvd_mul_right Bn Cn)).coprime_dvd_right
        (dvd_mul_left Dn An))
      (fun hD0 ↦ by
        obtain ⟨hQ'1, hBC1⟩ := hBC_one_of_AD0 (by simp [hD0])
        exact ⟨hQ'1, Nat.eq_one_of_mul_eq_one_right hBC1⟩)
      (fun p hp hpQ' hpD ↦ by
        have hne : ¬ p ∣ e := fun h' ↦ hp.not_dvd_one (hcop_eQ' ▸ Nat.dvd_gcd h' hpQ')
        exact hne ((hp_e_iff hp (hpQ'.trans hQ'_dvd)).mpr (dvd_mul_of_dvd_right hpD An)))
      (fun p hp hpQ hnQ' hpB ↦ by
        have hpe : p ∣ e := (hp.dvd_mul.mp (hQeq.symm ▸ hpQ)).resolve_right hnQ'
        exact hp.not_dvd_one (hcop_AD_BC ▸ Nat.dvd_gcd ((hp_e_iff hp hpQ).mp hpe)
          (dvd_mul_of_dvd_left hpB Cn)))
  have hsq_QC : ∃ c0 : ℕ, Q' * Cn = c0 ^ 2 :=
    exists_sq_of_mul_sq_aux hh hQ hQsq hQ'_dvd hQ'_pos (by rw [hE2]; ring)
      ((hcop_AD_BC.symm.coprime_dvd_left (dvd_mul_left Cn Bn)).coprime_dvd_right
        (dvd_mul_right An Dn))
      (fun hA0 ↦ by
        obtain ⟨hQ'1, hBC1⟩ := hBC_one_of_AD0 (by simp [hA0])
        exact ⟨hQ'1, Nat.eq_one_of_mul_eq_one_left hBC1⟩)
      (fun p hp hpQ' hpA ↦ by
        have hne : ¬ p ∣ e := fun h' ↦ hp.not_dvd_one (hcop_eQ' ▸ Nat.dvd_gcd h' hpQ')
        exact hne ((hp_e_iff hp (hpQ'.trans hQ'_dvd)).mpr (dvd_mul_of_dvd_left hpA Dn)))
      (fun p hp hpQ hnQ' hpC ↦ by
        have hpe : p ∣ e := (hp.dvd_mul.mp (hQeq.symm ▸ hpQ)).resolve_right hnQ'
        exact hp.not_dvd_one (hcop_AD_BC ▸ Nat.dvd_gcd ((hp_e_iff hp hpQ).mp hpe)
          (dvd_mul_of_dvd_right hpC Bn)))
  obtain ⟨a0, ha0⟩ := hsq_eA
  obtain ⟨d0, hd0⟩ := hsq_eD
  obtain ⟨b0, hb0⟩ := hsq_QB
  obtain ⟨c0, hc0⟩ := hsq_QC
  have hsqfree_dvd : ∀ {d m k : ℕ}, 0 < d → Squarefree d → d * m = k ^ 2 → d ∣ k := by
    intro d m k hd hdsq hdm
    by_cases hk : k = 0
    · simp [hk]
    rw [← Nat.factorization_le_iff_dvd hd.ne' hk]
    intro p
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero 2 hk)).mpr ⟨m, hdm.symm⟩ p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
    have h1 := (Nat.squarefree_iff_factorization_le_one hd.ne').mp hdsq p
    omega
  obtain ⟨a1, rfl⟩ := hsqfree_dvd he_pos (hQsq.squarefree_of_dvd he_dvd) ha0
  obtain ⟨d1, rfl⟩ := hsqfree_dvd he_pos (hQsq.squarefree_of_dvd he_dvd) hd0
  obtain ⟨b1, rfl⟩ := hsqfree_dvd hQ'_pos (hQsq.squarefree_of_dvd hQ'_dvd) hb0
  obtain ⟨c1, rfl⟩ := hsqfree_dvd hQ'_pos (hQsq.squarefree_of_dvd hQ'_dvd) hc0
  have hAn_eq' : An = e * a1 ^ 2 := Nat.eq_of_mul_eq_mul_left he_pos (by linarith [ha0])
  have hDn_eq' : Dn = e * d1 ^ 2 := Nat.eq_of_mul_eq_mul_left he_pos (by linarith [hd0])
  have hBn_eq' : Bn = Q' * b1 ^ 2 := Nat.eq_of_mul_eq_mul_left hQ'_pos (by linarith [hb0])
  have hCn_eq' : Cn = Q' * c1 ^ 2 := Nat.eq_of_mul_eq_mul_left hQ'_pos (by linarith [hc0])
  have hene : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
  have hsqe_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast he_pos)).ne'
  have hsqe2 : Real.sqrt e ^ 2 = (e : ℝ) := Real.sq_sqrt (Nat.cast_nonneg e)
  have hQeqR : (e : ℝ) * (Q' : ℝ) = (Q : ℝ) := by exact_mod_cast hQeq
  have extract_sign : ∀ (x y : ℝ) (k : ℕ), x ^ 2 = (y * (k : ℝ)) ^ 2 →
      ∃ z : ℤ, x = y * (z : ℝ) := fun x y k hxy ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h1 | h2
    · exact ⟨(k : ℤ), by push_cast; exact h1⟩
    · exact ⟨-(k : ℤ), by push_cast; linarith⟩
  have ha_sq : (g 0 0) ^ 2 = (Real.sqrt e * (a1 : ℝ)) ^ 2 := by
    have : (An : ℝ) = (e : ℝ) * (a1 : ℝ) ^ 2 := by exact_mod_cast hAn_eq'
    rw [← hAnR, this, mul_pow, hsqe2]
  have hd_sq : (g 1 1) ^ 2 = (Real.sqrt e * (d1 : ℝ)) ^ 2 := by
    have : (Dn : ℝ) = (e : ℝ) * (d1 : ℝ) ^ 2 := by exact_mod_cast hDn_eq'
    rw [← hDnR, this, mul_pow, hsqe2]
  have hb_sq : (g 0 1) ^ 2 = (((h : ℝ) * Real.sqrt e)⁻¹ * (b1 : ℝ)) ^ 2 := by
    have hBn1 : ((h ^ 2 * Q : ℕ) : ℝ) * (g 0 1) ^ 2 = (Q' : ℝ) * (b1 : ℝ) ^ 2 := by
      have : (Bn : ℝ) = (Q' : ℝ) * (b1 : ℝ) ^ 2 := by exact_mod_cast hBn_eq'
      rw [← hBnR, this]
    have hQ'ne : (Q' : ℝ) ≠ 0 := by exact_mod_cast hQ'_pos.ne'
    push_cast at hBn1
    rw [← hQeqR] at hBn1
    have hBn2 : (h : ℝ) ^ 2 * (e : ℝ) * (g 0 1) ^ 2 = (b1 : ℝ) ^ 2 :=
      mul_left_cancel₀ hQ'ne (by linear_combination hBn1)
    rw [mul_pow, inv_pow, mul_pow, hsqe2]
    field_simp [hhR, hene]
    linear_combination hBn2
  have hc_sq : (g 1 0) ^ 2 = (((h : ℝ) * (Q : ℝ) / Real.sqrt e) * (c1 : ℝ)) ^ 2 := by
    have hCn1 : (g 1 0) ^ 2 = ((h ^ 2 * Q : ℕ) : ℝ) * ((Q' : ℝ) * (c1 : ℝ) ^ 2) := by
      have : (Cn : ℝ) = (Q' : ℝ) * (c1 : ℝ) ^ 2 := by exact_mod_cast hCn_eq'
      rw [← hCnR_mul, this]
    push_cast at hCn1
    rw [mul_pow, div_pow, mul_pow, hsqe2]
    field_simp [hene]
    rw [hCn1, ← hQeqR]; ring
  obtain ⟨α, hα⟩ := extract_sign (g 0 0) (Real.sqrt e) a1 ha_sq
  obtain ⟨δ, hδ⟩ := extract_sign (g 1 1) (Real.sqrt e) d1 hd_sq
  obtain ⟨β, hβ⟩ := extract_sign (g 0 1) (((h : ℝ) * Real.sqrt e)⁻¹) b1 hb_sq
  obtain ⟨γ, hγ⟩ := extract_sign (g 1 0) ((h : ℝ) * (Q : ℝ) / Real.sqrt e) c1 hc_sq
  refine ⟨e, he_dvd, he_pos, α, β, γ, δ, ?_, hα, ?_, ?_, hδ⟩
  · have hdet := gl_det_fin_two hg.1
    rw [hα, hδ, hβ, hγ] at hdet
    have hR : (((e : ℤ) * α * δ - ((Q / e : ℕ) : ℤ) * β * γ : ℤ) : ℝ) = 1 := by
      push_cast
      change (e : ℝ) * (α : ℝ) * (δ : ℝ) - (Q' : ℝ) * (β : ℝ) * (γ : ℝ) = 1
      have h1 : Real.sqrt e * (α : ℝ) * (Real.sqrt e * (δ : ℝ)) =
          (e : ℝ) * (α : ℝ) * (δ : ℝ) := by
        rw [mul_mul_mul_comm, ← sq, hsqe2]; ring
      have h2 : ((h : ℝ) * Real.sqrt e)⁻¹ * (β : ℝ) *
          ((h : ℝ) * (Q : ℝ) / Real.sqrt e * (γ : ℝ)) =
          (Q' : ℝ) * (β : ℝ) * (γ : ℝ) := by
        field_simp [hhR, hsqe_ne, hene]
        simp only [sq, Real.mul_self_sqrt (Nat.cast_nonneg e)]
        rw [← hQeqR]; ring
      linarith
    exact_mod_cast hR
  · rw [hβ, div_eq_inv_mul]
  · rw [hγ]; ring

private lemma det_eq_one_of_explicit {h Q e : ℕ} (hh : 0 < h) (he_dvd : e ∣ Q) (he_pos : 0 < e)
    {g₁ : GL (Fin 2) ℝ} {α₁ β₁ γ₁ δ₁ : ℤ}
    (hdet₁ : (e : ℤ) * α₁ * δ₁ - ((Q / e : ℕ) : ℤ) * β₁ * γ₁ = 1)
    (h100 : g₁ 0 0 = Real.sqrt e * α₁)
    (h101 : g₁ 0 1 = β₁ / ((h : ℝ) * Real.sqrt e))
    (h110 : g₁ 1 0 = (h : ℝ) * (Q : ℝ) * γ₁ / Real.sqrt e)
    (h111 : g₁ 1 1 = Real.sqrt e * δ₁) : g₁.det = 1 := by
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  apply Units.ext
  rw [show ((g₁.det : ℝˣ) : ℝ) = (g₁ : Matrix (Fin 2) (Fin 2) ℝ).det from rfl,
    Matrix.det_fin_two, h100, h101, h110, h111]
  set Q₁ := Q / e
  have hQ₁R : (e : ℝ) * (Q₁ : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' he_dvd
  have hsq1_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast he_pos)).ne'
  have hsq1_2 : Real.sqrt e ^ 2 = (e : ℝ) := Real.sq_sqrt (Nat.cast_nonneg e)
  have hdetR : (e : ℝ) * (α₁ : ℝ) * (δ₁ : ℝ) - (Q₁ : ℝ) * (β₁ : ℝ) * (γ₁ : ℝ) = 1 := by
    exact_mod_cast hdet₁
  have h1 : Real.sqrt e * (α₁ : ℝ) * (Real.sqrt e * (δ₁ : ℝ)) =
      (e : ℝ) * (α₁ : ℝ) * (δ₁ : ℝ) := by
    rw [mul_mul_mul_comm, ← sq, hsq1_2]; ring
  have h2 : (β₁ : ℝ) / ((h : ℝ) * Real.sqrt e) *
      ((h : ℝ) * (Q : ℝ) * (γ₁ : ℝ) / Real.sqrt e) =
      (Q₁ : ℝ) * (β₁ : ℝ) * (γ₁ : ℝ) := by
    have hene : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
    field_simp [hhR, hsq1_ne, hene]
    simp only [sq, Real.mul_self_sqrt (Nat.cast_nonneg e)]
    rw [← hQ₁R]; ring
  rw [h1, h2]; exact hdetR

private lemma conj_gamma0GL_of_explicit {h Q e : ℕ} (hh : 0 < h) (hh24 : h ∣ 24)
    (he_dvd : e ∣ Q) (he_pos : 0 < e) {g₁ : GL (Fin 2) ℝ} {α₁ β₁ γ₁ δ₁ : ℤ}
    (hdet₁ : (e : ℤ) * α₁ * δ₁ - ((Q / e : ℕ) : ℤ) * β₁ * γ₁ = 1)
    (h100 : g₁ 0 0 = Real.sqrt e * α₁)
    (h101 : g₁ 0 1 = β₁ / ((h : ℝ) * Real.sqrt e))
    (h110 : g₁ 1 0 = (h : ℝ) * (Q : ℝ) * γ₁ / Real.sqrt e)
    (h111 : g₁ 1 1 = Real.sqrt e * δ₁)
    {m : GL (Fin 2) ℝ} (hm : m ∈ gamma0GL (h ^ 2 * Q)) :
    g₁ * m * g₁⁻¹ ∈ gamma0GL (h ^ 2 * Q) := by
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hg₁det : g₁.det = 1 :=
    det_eq_one_of_explicit hh he_dvd he_pos hdet₁ h100 h101 h110 h111
  obtain ⟨M, hMdvd, rfl⟩ := mem_gamma0GL_iff.mp hm
  obtain ⟨z0, hz0⟩ := hMdvd
  set x := M 0 0; set y := M 0 1; set w := M 1 1
  have hMdet : x * w - y * ((h ^ 2 * Q : ℕ) * z0) = 1 := by
    have hd := M.det_coe; rw [Matrix.det_fin_two, hz0] at hd; exact hd
  have hh2_dvd : ((h ^ 2 : ℕ) : ℤ) ∣ x * w - 1 := by
    refine ⟨(Q : ℤ) * y * z0, ?_⟩; push_cast at hMdet ⊢; linear_combination hMdet
  obtain ⟨u, hu⟩ := dvd_sub_of_dvd_24 hh24 hh2_dvd
  set Q₁ := Q / e
  have hQ₁R : (e : ℝ) * (Q₁ : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' he_dvd
  have hsq1_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast he_pos)).ne'
  have hsq1_2 : Real.sqrt e ^ 2 = (e : ℝ) := Real.sq_sqrt (Nat.cast_nonneg e)
  have he1_ne : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
  have hent := conj_entries_of_det_one hg₁det M
  let A' : ℤ := (e : ℤ) * α₁ * δ₁ * x - (Q₁ : ℤ) * β₁ * γ₁ * w +
      (h : ℤ) * (Q : ℤ) * β₁ * δ₁ * z0 - (h : ℤ) * (Q : ℤ) * α₁ * γ₁ * y
  let B' : ℤ := α₁ * β₁ * u + (e : ℤ) * α₁ ^ 2 * y - (Q₁ : ℤ) * β₁ ^ 2 * z0
  let C' : ℤ := (h ^ 2 * Q : ℕ) *
      (-(γ₁ * δ₁ * u) - (Q₁ : ℤ) * γ₁ ^ 2 * y + (e : ℤ) * δ₁ ^ 2 * z0)
  let D' : ℤ := (e : ℤ) * α₁ * δ₁ * w - (Q₁ : ℤ) * β₁ * γ₁ * x -
      (h : ℤ) * (Q : ℤ) * β₁ * δ₁ * z0 + (h : ℤ) * (Q : ℤ) * α₁ * γ₁ * y
  have h_ad : (Real.sqrt e * (α₁ : ℝ)) * (Real.sqrt e * (δ₁ : ℝ)) =
      (e : ℝ) * (α₁ : ℝ) * (δ₁ : ℝ) := by
    rw [mul_mul_mul_comm, ← sq, hsq1_2]; ring
  have h_bc : ((β₁ : ℝ) / ((h : ℝ) * Real.sqrt e)) *
      ((h : ℝ) * (Q : ℝ) * (γ₁ : ℝ) / Real.sqrt e) =
      (Q₁ : ℝ) * (β₁ : ℝ) * (γ₁ : ℝ) := by
    field_simp [hhR, hsq1_ne, he1_ne]
    simp only [sq, Real.mul_self_sqrt (Nat.cast_nonneg e)]
    rw [← hQ₁R]; ring
  have h_bdz : ((β₁ : ℝ) / ((h : ℝ) * Real.sqrt e)) * (Real.sqrt e * (δ₁ : ℝ)) *
      ((h : ℝ) ^ 2 * (Q : ℝ) * (z0 : ℝ)) =
      (h : ℝ) * (Q : ℝ) * (β₁ : ℝ) * (δ₁ : ℝ) * (z0 : ℝ) := by
    field_simp [hhR, hsq1_ne]
  have h_ac : (Real.sqrt e * (α₁ : ℝ)) * ((h : ℝ) * (Q : ℝ) * (γ₁ : ℝ) / Real.sqrt e) =
      (h : ℝ) * (Q : ℝ) * (α₁ : ℝ) * (γ₁ : ℝ) := by
    field_simp [hsq1_ne]
  have huR : (w : ℝ) - (x : ℝ) = (h : ℝ) * (u : ℝ) := by exact_mod_cast hu
  have he00 : (g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ) 0 0 = A' := by
    rw [hent.1, h100, h101, h110, h111, hz0]
    dsimp [A', x, y, w]; push_cast
    linear_combination (M 0 0 : ℝ) * h_ad - (M 1 1 : ℝ) * h_bc + h_bdz - (M 0 1 : ℝ) * h_ac
  have he01 : (g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ) 0 1 = B' := by
    rw [hent.2.1, h100, h101, hz0]
    dsimp [B', x, y, w]; push_cast
    rw [huR]
    have h_ab : Real.sqrt e * (α₁ : ℝ) * ((β₁ : ℝ) / ((h : ℝ) * Real.sqrt e)) *
        ((h : ℝ) * (u : ℝ)) = (α₁ : ℝ) * (β₁ : ℝ) * (u : ℝ) := by
      field_simp [hhR, hsq1_ne]
    have h_a2 : (Real.sqrt e * (α₁ : ℝ)) ^ 2 = (e : ℝ) * (α₁ : ℝ) ^ 2 := by
      rw [mul_pow, hsq1_2]
    have h_b2z : ((β₁ : ℝ) / ((h : ℝ) * Real.sqrt e)) ^ 2 *
        ((h : ℝ) ^ 2 * (Q : ℝ) * (z0 : ℝ)) = (Q₁ : ℝ) * (β₁ : ℝ) ^ 2 * (z0 : ℝ) := by
      field_simp [hhR, hsq1_ne]
      rw [hsq1_2, ← hQ₁R]; ring
    linear_combination h_ab + (M 0 1 : ℝ) * h_a2 - h_b2z
  have he10 : (g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ) 1 0 = C' := by
    rw [hent.2.2.1, h110, h111, hz0]
    dsimp [C', x, y, w]; push_cast
    have h_xw : (M 0 0 : ℝ) - (M 1 1 : ℝ) = -((h : ℝ) * (u : ℝ)) := by linarith [huR]
    rw [h_xw]
    have h_cd : (h : ℝ) * (Q : ℝ) * (γ₁ : ℝ) / Real.sqrt e * (Real.sqrt e * (δ₁ : ℝ)) *
        -((h : ℝ) * (u : ℝ)) =
        -((h : ℝ) ^ 2 * (Q : ℝ) * ((γ₁ : ℝ) * (δ₁ : ℝ) * (u : ℝ))) := by
      field_simp [hsq1_ne]
    have h_c2 : ((h : ℝ) * (Q : ℝ) * (γ₁ : ℝ) / Real.sqrt e) ^ 2 =
        (h : ℝ) ^ 2 * (Q : ℝ) * ((Q₁ : ℝ) * (γ₁ : ℝ) ^ 2) := by
      field_simp [hsq1_ne]
      rw [hsq1_2, ← hQ₁R]; ring
    have h_d2 : (Real.sqrt e * (δ₁ : ℝ)) ^ 2 = (e : ℝ) * (δ₁ : ℝ) ^ 2 := by
      rw [mul_pow, hsq1_2]
    linear_combination
      h_cd - (M 0 1 : ℝ) * h_c2 + ((h : ℝ) ^ 2 * (Q : ℝ) * (z0 : ℝ)) * h_d2
  have he11 : (g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ) 1 1 = D' := by
    rw [hent.2.2.2, h100, h101, h110, h111, hz0]
    dsimp [D', x, y, w]; push_cast
    linear_combination
      (M 1 1 : ℝ) * h_ad - (M 0 0 : ℝ) * h_bc - h_bdz + (M 0 1 : ℝ) * h_ac
  have hdet_conj : A' * D' - B' * C' = 1 := by
    have hdetR :
        ((g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      have hd : (g₁ * mapGL ℝ M * g₁⁻¹ : GL (Fin 2) ℝ).det = 1 := by
        simp [hg₁det, Matrix.SpecialLinearGroup.det_mapGL]
      exact congrArg Units.val hd
    rw [Matrix.det_fin_two, he00, he01, he10, he11] at hdetR
    exact_mod_cast hdetR
  obtain ⟨M', hM'00, hM'01, hM'10, hM'11⟩ := mkSL2Z hdet_conj
  rw [mem_gamma0GL_iff]
  refine ⟨M', ?_, ?_⟩
  · rw [hM'10]
    exact ⟨-(γ₁ * δ₁ * u) - (Q₁ : ℤ) * γ₁ ^ 2 * y + (e : ℤ) * δ₁ ^ 2 * z0, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mapGL_coe_matrix, hM'00, hM'01, hM'10, hM'11, he00, he01, he10, he11]

/-- Explicit characterization of matrices in `normSL (h^2 * Q)` for `h ∣ 24` and
squarefree `Q > 0`. -/
theorem mem_normSL_iff_explicit {h Q : ℕ} (hh : 0 < h) (hh24 : h ∣ 24)
    (hQ : 0 < Q) (hQsq : Squarefree Q) (g : GL (Fin 2) ℝ) :
    g ∈ normSL (h ^ 2 * Q) ↔
      ∃ e : ℕ, e ∣ Q ∧ 0 < e ∧ ∃ α β γ δ : ℤ,
        (e : ℤ) * α * δ - ((Q / e : ℕ) : ℤ) * β * γ = 1 ∧
        g 0 0 = Real.sqrt e * α ∧
        g 0 1 = β / ((h : ℝ) * Real.sqrt e) ∧
        g 1 0 = (h : ℝ) * (Q : ℝ) * γ / Real.sqrt e ∧
        g 1 1 = Real.sqrt e * δ := by
  refine ⟨mem_normSL_mp hh hQ hQsq, ?_⟩
  rintro ⟨e, he_dvd, he_pos, α, β, γ, δ, hdet_int, hg00, hg01, hg10, hg11⟩
  have hgdet : g.det = 1 :=
    det_eq_one_of_explicit hh he_dvd he_pos hdet_int hg00 hg01 hg10 hg11
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl_inv_entries hgdet
  refine ⟨hgdet, Subgroup.mem_normalizer_iff.mpr fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · exact conj_gamma0GL_of_explicit hh hh24 he_dvd he_pos hdet_int hg00 hg01 hg10 hg11 hm
  · have h1 := conj_gamma0GL_of_explicit hh hh24 he_dvd he_pos
      (g₁ := g⁻¹) (α₁ := δ) (β₁ := -β) (γ₁ := -γ) (δ₁ := α)
      (by linear_combination hdet_int)
      (by rw [hi00, hg11])
      (by rw [hi01, hg01]; push_cast; ring)
      (by rw [hi10, hg10]; push_cast; ring)
      (by rw [hi11, hg00]) hm
    simpa [mul_assoc] using h1

/-- Every cofinite one-cusp group between $\Gamma_0(N)$ and its normalizer has level
$N = h^2 Q$ with $h \mid 24$ and $Q$ squarefree. -/
theorem level_decomp_of_oneCusp {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    ∃ h Q : ℕ, 0 < h ∧ h ∣ 24 ∧ 0 < Q ∧ Squarefree Q ∧ N = h ^ 2 * Q := by
  obtain ⟨h2, h3, h5⟩ := level_prime_factorization_bounds hΓ hcong
  exact level_decomp_of_bounds hcong.one_le h2 h3 h5

end CongruenceNormalizerHelpers

end AutomorphicForm
