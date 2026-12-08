module

public import PaperLib.Computability.Complexity.PromiseCSP.Basic
public import PaperLib.Computability.Complexity.PromiseCSP.ChainHardness
public import PaperLib.Meta.Megatheorem

import PaperLib.Computability.Complexity.KColoring
import PaperLib.Computability.Complexity.ThreeColoring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Gap Approximate Graph Coloring Promise CSPs

Formalizes canonical complete-graph relational templates
(`PaperLib.Computability.completeGraphRelStruct`),
the polynomial-gap $\mathrm{NP}$-hardness pillar for promise graph coloring
($\mathrm{PCSP}(K_n, K_m)$ for $n \le m \le n^k$ and sufficiently large $n$), and unconditional
standard-axiom boundary and structural theorems:

1. **Canonical complete-graph templates**: defines `PaperLib.Computability.completeGraphRelStruct n`
   ($t(0) \neq t(1)$ on `Fin n`), identifies $n = 2, 3$ with `k2RelStruct` and `k3RelStruct`, and
   proves homomorphic monotonicity and promise disjointness for $n \le m$.
2. **Polynomial-gap hardness pillar**: declares the peer-reviewed published pillar
   `PaperLib.Computability.khotHuangKowz_clique_pow_isPromiseNPHard` for $\mathrm{PCSP}(K_n, K_m)$
   ($n \le m \le n^k$) and derives
   `PaperLib.Computability.isPromiseNPHard_pcsp_completeGraphRelStruct_pow`.
3. **Unconditional standard-axiom theorems**: proves $\mathrm{NP}$-hardness for $n = m \ge 3$
   (`PaperLib.Computability.isPromiseNPHard_pcsp_completeGraphRelStruct_self`), polynomial-time
   tractability at $n = 2$ for all $k \ge 1$
   (`PaperLib.Computability.promiseInP_pcsp_completeGraphRelStruct_two_pow`), uniform
   $\mathrm{NP}$-membership of `pcspYes (completeGraphRelStruct n)`
   (`PaperLib.Computability.pcspYes_completeGraphRelStruct_inNP`), and non-disjointness at $k = 0$
   (`PaperLib.Computability.not_disjoint_completeGraphRelStruct_zero_pow`).

## Main declarations

- **Complete-graph templates**: `PaperLib.Computability.completeGraphRelStruct`,
  `PaperLib.Computability.completeGraphRelStruct_def`,
  `PaperLib.Computability.mem_completeGraphRelStruct_iff`,
  `PaperLib.Computability.completeGraphRelStruct_three_eq`,
  `PaperLib.Computability.completeGraphRelStruct_two_eq`,
  `PaperLib.Computability.hasRelHom_completeGraphRelStruct_of_le`,
  `PaperLib.Computability.disjoint_pcspYes_pcspNo_completeGraphRelStruct_of_le`.
- **Hardness pillar & corollary**:
  `PaperLib.Computability.khotHuangKowz_clique_pow_isPromiseNPHard`,
  `PaperLib.Computability.isPromiseNPHard_pcsp_completeGraphRelStruct_pow`.
- **Standard-axiom theorems**:
  `PaperLib.Computability.isPromiseNPHard_pcsp_completeGraphRelStruct_self`,
  `PaperLib.Computability.promiseInP_pcsp_completeGraphRelStruct_two_pow`,
  `PaperLib.Computability.pcspYes_completeGraphRelStruct_inNP`,
  `PaperLib.Computability.not_disjoint_completeGraphRelStruct_zero_pow`.

## Source correspondence

- Literature:
  - Subhash Khot, "Improved inapproximability results for MaxClique, chromatic number and
    approximate graph coloring", *Proc. 42nd IEEE Symp. Found. Comput. Sci. (FOCS)*, 2001,
    pp. 600–609, Theorem 1.2 (hardness of $K_n$ vs $K_{n^{(\log n)/25}}$ for sufficiently large
    $n$);
  - Sangxia Huang, "Improved hardness of approximating chromatic number", *APPROX-RANDOM 2013*,
    LNCS 8096, Springer, pp. 233–243, Theorem 1.1 (hardness of $K_n$ vs $K_{2^{\Omega(n^{1/3})}}$
    for sufficiently large $n$);
  - Andrei Krokhin, Jakub Opršal, Marcin Wrochna, and Stanislav Živný, "Topology and adjunction
    in promise constraint satisfaction", *SIAM J. Comput.* 52(1), 2023, pp. 37–79, Section 1 &
    Corollary 6.13.
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open _root_.PaperLib.Complexity.PromiseCSP

/-! ### Section 1: Canonical Complete-Graph Relational Templates -/

/-- Canonical complete-graph template $K_n$ as a binary `RelStruct (Fin n) 2` (`t 0 ≠ t 1`). -/
@[expose]
def completeGraphRelStruct (n : ℕ) : RelStruct (Fin n) 2 where
  rel := {t | t 0 ≠ t 1}

/-- Definitional unfolding of `PaperLib.Computability.completeGraphRelStruct`. -/
lemma completeGraphRelStruct_def (n : ℕ) :
    completeGraphRelStruct n = ⟨{t : Fin 2 → Fin n | t 0 ≠ t 1}⟩ := by rfl

/-- Membership characterization for `PaperLib.Computability.completeGraphRelStruct`. -/
@[simp, grind =]
lemma mem_completeGraphRelStruct_iff {n : ℕ} {t : Fin 2 → Fin n} :
    t ∈ (completeGraphRelStruct n).rel ↔ t 0 ≠ t 1 := Iff.rfl

/-- At palette size $3$, `completeGraphRelStruct 3` coincides definitionally with
`k3RelStruct`. -/
theorem completeGraphRelStruct_three_eq : completeGraphRelStruct 3 = k3RelStruct := rfl

/-- At palette size $2$, `completeGraphRelStruct 2` coincides definitionally with
`k2RelStruct`. -/
theorem completeGraphRelStruct_two_eq : completeGraphRelStruct 2 = k2RelStruct := rfl

/-- Monotonicity of complete-graph templates: whenever `n ≤ m`, `Fin.castLE hnm` is a
relational homomorphism `completeGraphRelStruct n → completeGraphRelStruct m`. -/
theorem hasRelHom_completeGraphRelStruct_of_le {n m : ℕ} (hnm : n ≤ m) :
    HasRelHom (completeGraphRelStruct n) (completeGraphRelStruct m) := by
  refine hasRelHom_iff.mpr ⟨Fin.castLE hnm, isRelHom_iff.mpr fun t ht heq ↦ ?_⟩
  have hval := congrArg Fin.val heq
  exact mem_completeGraphRelStruct_iff.mp ht (Fin.ext hval)

/-- Whenever `n ≤ m`, the yes- and no-sets of $\mathrm{PCSP}(K_n, K_m)$ are disjoint. -/
theorem disjoint_pcspYes_pcspNo_completeGraphRelStruct_of_le {n m : ℕ} (hnm : n ≤ m) :
    Disjoint (pcspYes (completeGraphRelStruct n)) (pcspNo (completeGraphRelStruct m)) :=
  disjoint_pcspYes_pcspNo (hasRelHom_completeGraphRelStruct_of_le hnm)

/-! ### Section 2: Polynomial-Gap Approximate Graph Coloring Hardness Pillar -/

/-- Polynomial-gap approximate graph coloring $\mathrm{NP}$-hardness pillar: for every
exponent $k \ge 1$, there exists a threshold $N \ge 3$ such that for all $N \le n \le m \le n^k$,
$\mathrm{PCSP}(K_n, K_m)$ is $\mathrm{NP}$-hard (`IsPromiseNPHard`).

Citations:
- Subhash Khot, "Improved inapproximability results for MaxClique, chromatic number and approximate
  graph coloring", *Proc. 42nd IEEE Symp. Found. Comput. Sci. (FOCS)*, 2001, pp. 600–609,
  Theorem 1.2 (hardness of $K_n$ vs $K_{n^{(\log n)/25}}$ for sufficiently large $n$);
- Sangxia Huang, "Improved hardness of approximating chromatic number", *APPROX-RANDOM 2013*,
  LNCS 8096, Springer, pp. 233–243, Theorem 1.1 (hardness of $K_n$ vs $K_{2^{\Omega(n^{1/3})}}$
  for sufficiently large $n$);
- Andrei Krokhin, Jakub Opršal, Marcin Wrochna, and Stanislav Živný, "Topology and adjunction in
  promise constraint satisfaction", *SIAM J. Comput.* 52(1), 2023, pp. 37–79,
  Section 1 & Corollary 6.13. -/
megatheorem khotHuangKowz_clique_pow_isPromiseNPHard {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m → m ≤ n ^ k →
      IsPromiseNPHard (encodeFinRelInstance 2)
        (pcspYes (completeGraphRelStruct n)) (pcspNo (completeGraphRelStruct m))

/-- Power-gap corollary of `khotHuangKowz_clique_pow_isPromiseNPHard`: for every $k \ge 1$,
there exists $N \ge 3$ such that $\mathrm{PCSP}(K_n, K_{n^k})$ is $\mathrm{NP}$-hard for all
$n \ge N$. -/
@[megatheorem_corollary]
theorem isPromiseNPHard_pcsp_completeGraphRelStruct_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      IsPromiseNPHard (encodeFinRelInstance 2)
        (pcspYes (completeGraphRelStruct n)) (pcspNo (completeGraphRelStruct (n ^ k))) := by
  obtain ⟨N, hN3, hN⟩ := khotHuangKowz_clique_pow_isPromiseNPHard hk
  exact ⟨N, hN3, fun n hn ↦ hN n (n ^ k) hn (Nat.le_self_pow (by omega : k ≠ 0) n) le_rfl⟩

/-! ### Section 3: Unconditional Standard-Axiom Results and Sharpness Boundaries -/

private noncomputable def finGraphToRelInstance (I : SimpleGraph.FinGraph) : FinRelInstance 2 where
  numVerts := I.1
  tuples :=
    let _ := Classical.decRel I.2.Adj
    (List.range I.1).flatMap fun u ↦ (List.range I.1).flatMap fun v ↦
      if hu : u < I.1 then if hv : v < I.1 then if u < v ∧ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ then
        [fun i ↦ if i = 0 then ⟨u, hu⟩ else ⟨v, hv⟩] else [] else [] else []

private lemma mem_finGraphToRelInstance_iff (n : ℕ) (I : SimpleGraph.FinGraph) :
    I ∈ kColorableLanguage n ↔ finGraphToRelInstance I ∈ pcspYes (completeGraphRelStruct n) := by
  classical
  rw [mem_kColorableLanguage_iff, mem_pcspYes_iff, hasRelHom_iff]
  constructor
  · rintro ⟨C⟩
    refine ⟨C, isRelHom_iff.mpr fun t ht ↦ ?_⟩
    rw [FinRelInstance.mem_toRelStruct_iff] at ht
    dsimp only [finGraphToRelInstance] at ht
    rcases List.mem_flatMap.mp ht with ⟨u, hu_mem, ht'⟩
    rcases List.mem_flatMap.mp ht' with ⟨v, hv_mem, ht''⟩
    have hu := List.mem_range.mp hu_mem
    have hv := List.mem_range.mp hv_mem
    simp only [hu, hv, ↓reduceDIte] at ht''
    split_ifs at ht'' with hadj
    · rcases List.mem_singleton.mp ht'' with rfl
      exact mem_completeGraphRelStruct_iff.mpr (C.valid hadj.2)
    · cases ht''
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have ht : (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ (finGraphToRelInstance I).tuples := by
        dsimp only [finGraphToRelInstance]
        exact List.mem_flatMap.mpr ⟨u.1, List.mem_range.mpr u.2,
          List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2, by simp [u.2, v.2, hlt, huv]⟩⟩
      exact mem_completeGraphRelStruct_iff.mp (isRelHom_iff.mp hc _ ht)
    · exact False.elim (I.2.loopless.irrefl u (Fin.ext heq ▸ huv))
    · have ht : (fun i : Fin 2 ↦ if i = 0 then v else u) ∈ (finGraphToRelInstance I).tuples := by
        dsimp only [finGraphToRelInstance]
        exact List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2,
          List.mem_flatMap.mpr ⟨u.1, List.mem_range.mpr u.2, by simp [v.2, u.2, hgt, huv.symm]⟩⟩
      exact (mem_completeGraphRelStruct_iff.mp (isRelHom_iff.mp hc _ ht)).symm

private lemma getD_encodeFinGraph_eq_decide (I : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  classical
  have hlen : u * I.1 + v < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]
    nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hf_len : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + v]'(by
        rw [List.length_flatMap, List.map_congr_left fun a _ ↦ hf_len a,
          List.map_const', List.sum_replicate, smul_eq_mul]
        nlinarith) =
        (f (L[k]'hk))[v]'(by rw [hf_len]; exact hv) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero => simpa using List.getElem_append_left (by rw [hf_len]; exact hv)
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf_len]; nlinarith)]
        have hsub : (k + 1) * I.1 + v - (f a).length = k * I.1 + v := by
          rw [hf_len, Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) u (by simp [hu])
  have heq : (SimpleGraph.encodeFinGraph I)[u * I.1 + v]'hlen =
      ((List.finRange I.1).flatMap f)[u * I.1 + v]'(hlen.trans_eq
        (congrArg List.length (SimpleGraph.encodeFinGraph_def I))) :=
    List.getElem_of_eq (SimpleGraph.encodeFinGraph_def I) _
  rw [heq, hres]
  simp [f, List.getElem_finRange]

private lemma computableInPolyTime_finGraphToRelInstance :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (encodeFinRelInstance 2)
      finGraphToRelInstance := by
  classical
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hN : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hI_uv := (computableInPolyTime_fst encU unaryUnit).comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit)
  have hu_uv := (computableInPolyTime_fst encU unaryUnit).comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit)
  have hv_uv := computableInPolyTime_snd encU unaryUnit
  have hadj_uv := ((hI_uv.comp hbits0).prodMk
    (((hu_uv.prodMk (hI_uv.comp hN)).comp computableInPolyTime_mul_unary |>.prodMk hv_uv).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
  have hcond_uv := ((hu_uv.prodMk hv_uv).comp computableInPolyTime_lt_unary).and hadj_uv
  have hpair_bits := ComputableInPolyTime.ite hcond_uv
    (((hu_uv.comp computableInPolyTime_encodeUnaryNat).prodMk
      (hv_uv.comp computableInPolyTime_encodeUnaryNat)).comp computableInPolyTime_list_append)
    (computableInPolyTime_const encUV (id : List Bool → List Bool) [])
  have hrow := ComputableInPolyTime.build_flatMap_bool
    ((computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit).comp hN) hpair_bits
  refine (((hN.comp computableInPolyTime_encodeUnaryNat).prodMk
    (ComputableInPolyTime.build_flatMap_bool hN hrow)).comp
      computableInPolyTime_list_append).of_encode_eq fun I ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeFinRelInstance_def]
  refine congrArg₂ (· ++ ·) rfl ?_
  change (finGraphToRelInstance I).tuples.flatMap
      (fun t ↦ (List.finRange 2).flatMap fun i ↦ encodeUnaryNat (t i).1) =
    (List.range I.1).flatMap fun u ↦ (List.range I.1).flatMap fun v ↦
      if (decide (u < v) &&
          (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false) = true then
        encodeUnaryNat u ++ encodeUnaryNat v else []
  dsimp only [finGraphToRelInstance]
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun u hu_mem ↦ ?_
  have hu : u < I.1 := List.mem_range.mp hu_mem
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun v hv_mem ↦ ?_
  have hv : v < I.1 := List.mem_range.mp hv_mem
  rw [getD_encodeFinGraph_eq_decide I hu hv]
  by_cases hc : u < v ∧ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ <;>
    simp [hu, hv, hc, decide_eq_true_eq, List.finRange_succ]

/-- Unconditional $k = 1$, $n \ge 3$ base case (standard Lean axioms only):
$\mathrm{PCSP}(K_n, K_n)$ is $\mathrm{NP}$-hard for every $n \ge 3$. -/
theorem isPromiseNPHard_pcsp_completeGraphRelStruct_self {n : ℕ} (hn : 3 ≤ n) :
    IsPromiseNPHard (encodeFinRelInstance 2)
      (pcspYes (completeGraphRelStruct n)) (pcspNo (completeGraphRelStruct n)) := by
  have hsat_kn : PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage (kColorableLanguage n) :=
    polyTimeManyOneReducible_threeSAT_threeColorable.trans
      (polyTimeManyOneReducible_threeColorable_kColorable hn)
  have hkn_pcsp : PolyTimePromiseReducible SimpleGraph.encodeFinGraph (encodeFinRelInstance 2)
      (kColorableLanguage n) (kColorableLanguage n)ᶜ
      (pcspYes (completeGraphRelStruct n)) (pcspNo (completeGraphRelStruct n)) :=
    polyTimePromiseReducible_iff.mpr
      ⟨finGraphToRelInstance, computableInPolyTime_finGraphToRelInstance,
        fun I hI ↦ (mem_finGraphToRelInstance_iff n I).mp hI,
        fun I hI ↦ mem_pcspNo_iff.mpr fun hhom ↦
          hI ((mem_finGraphToRelInstance_iff n I).mpr (mem_pcspYes_iff.mpr hhom))⟩
  exact IsPromiseNPHard.of_threeSAT_reducible
    (((polyTimePromiseReducible_compl_iff encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage (kColorableLanguage n)).mpr hsat_kn).trans hkn_pcsp)

/-- Sharpness at $n = 2$ (standard Lean axioms only): for every $k \ge 1$,
$\mathrm{PCSP}(K_2, K_{2^k})$ is solvable in deterministic polynomial time (`PromiseInP`). -/
theorem promiseInP_pcsp_completeGraphRelStruct_two_pow {k : ℕ} (hk : 1 ≤ k) :
    PromiseInP (encodeFinRelInstance 2)
      (pcspYes (completeGraphRelStruct 2)) (pcspNo (completeGraphRelStruct (2 ^ k))) := by
  have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega : k ≠ 0) 2
  have hAA' : HasRelHom (completeGraphRelStruct 2) k2RelStruct := by
    rw [completeGraphRelStruct_two_eq]
    exact HasRelHom.refl k2RelStruct
  have hB'B : HasRelHom k2RelStruct (completeGraphRelStruct (2 ^ k)) := by
    rw [← completeGraphRelStruct_two_eq]
    exact hasRelHom_completeGraphRelStruct_of_le h2k
  exact promiseInP_of_hom hAA' hB'B promiseInP_pcsp_k2RelStruct

/-- Uniform $\mathrm{NP}$-membership (standard Lean axioms only): for every $n \in \mathbb{N}$,
`pcspYes (completeGraphRelStruct n)` belongs to `InNP (encodeFinRelInstance 2)`. -/
theorem pcspYes_completeGraphRelStruct_inNP (n : ℕ) :
    InNP (encodeFinRelInstance 2) (pcspYes (completeGraphRelStruct n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hlang : pcspYes (completeGraphRelStruct 0) = {I : FinRelInstance 2 | I.numVerts = 0} := by
      ext I
      simp only [mem_pcspYes_iff, hasRelHom_iff, isRelHom_iff,
        FinRelInstance.mem_toRelStruct_iff, mem_completeGraphRelStruct_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c, _⟩
        by_contra hne
        exact Fin.elim0 (c ⟨0, Nat.pos_of_ne_zero hne⟩)
      · intro hV0
        refine ⟨fun v ↦ Fin.elim0 (hV0 ▸ v), fun t _ ↦ ?_⟩
        exact Fin.elim0 (hV0 ▸ t 0)
    rw [hlang]
    have hd : ComputableInPolyTime (encodeFinRelInstance 2) encodeBool
        (fun I ↦ decide (I.numVerts = 0)) :=
      ((computableInPolyTime_numVerts 2).prodMk
        (computableInPolyTime_const _ unaryUnit 0)).comp computableInPolyTime_eq_unary
    exact (inP_iff.mpr ⟨_, fun I ↦ by simp, hd⟩).inNP
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let enc := encodeProdList (encodeFinRelInstance 2) (id : List Bool → List Bool)
    let encU := encodeProdList enc unaryUnit
    let encUU := encodeProdList encU unaryUnit
    have hI : ComputableInPolyTime enc (encodeFinRelInstance 2)
        (fun p : FinRelInstance 2 × List Bool ↦ p.1) :=
      computableInPolyTime_fst _ _
    have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun p : FinRelInstance 2 × List Bool ↦ p.2) :=
      computableInPolyTime_snd _ _
    have hV : ComputableInPolyTime enc unaryUnit
        (fun p : FinRelInstance 2 × List Bool ↦ p.1.numVerts) :=
      hI.comp (computableInPolyTime_numVerts 2)
    have hE : ComputableInPolyTime enc unaryUnit
        (fun p : FinRelInstance 2 × List Bool ↦ p.1.tuples.length) :=
      hI.comp (computableInPolyTime_numTuples (by decide : 1 ≤ 2))
    have hwUU : ComputableInPolyTime encUU (id : List Bool → List Bool)
        (fun q : ((FinRelInstance 2 × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
      (computableInPolyTime_fst _ _).comp ((computableInPolyTime_fst _ _).comp hw)
    have hI_UU : ComputableInPolyTime encUU (encodeFinRelInstance 2)
        (fun q : ((FinRelInstance 2 × List Bool) × ℕ) × ℕ ↦ q.1.1.1) :=
      (computableInPolyTime_fst _ _).comp ((computableInPolyTime_fst _ _).comp hI)
    have hvUU : ComputableInPolyTime encUU unaryUnit
        (fun q : ((FinRelInstance 2 × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
    have hcUU : ComputableInPolyTime encUU unaryUnit
        (fun q : ((FinRelInstance 2 × List Bool) × ℕ) × ℕ ↦ q.2) :=
      computableInPolyTime_snd _ _
    have hcn : ComputableInPolyTime encUU unaryUnit (fun _ ↦ n) :=
      computableInPolyTime_const _ unaryUnit n
    have hhasBit : ComputableInPolyTime encUU encodeBool
        (fun q : ((FinRelInstance 2 × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD (q.1.2 * n + q.2) false) :=
      (hwUU.prodMk ((((hvUU.prodMk hcn).comp computableInPolyTime_mul_unary).prodMk hcUU).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hhasColor := hV.forall_lt
      ((computableInPolyTime_const encU unaryUnit n).exists_lt hhasBit)
    have hcoord0 := (hI_UU.prodMk hvUU).comp (computableInPolyTime_tupleCoord (r := 2) 0)
    have hcoord1 := (hI_UU.prodMk hvUU).comp (computableInPolyTime_tupleCoord (r := 2) 1)
    have hbit0 := (hwUU.prodMk
      ((((hcoord0.prodMk hcn).comp computableInPolyTime_mul_unary).prodMk hcUU).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hbit1 := (hwUU.prodMk
      ((((hcoord1.prodMk hcn).comp computableInPolyTime_mul_unary).prodMk hcUU).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hnoConflict := hE.forall_lt
      ((computableInPolyTime_const encU unaryUnit n).forall_lt (hbit0.and hbit1).not)
    refine inNP_iff.mpr ⟨Polynomial.C n * Polynomial.X, _, hhasColor.and hnoConflict, fun I ↦ ?_⟩
    simp only [mem_pcspYes_iff, hasRelHom_iff, isRelHom_iff,
      FinRelInstance.mem_toRelStruct_iff, mem_completeGraphRelStruct_iff,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Bool.and_eq_true,
      List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.and_eq_false_iff, Function.comp_apply]
    constructor
    · rintro ⟨col, hcol⟩
      let w : List Bool := (List.range (I.numVerts * n)).map fun idx ↦
        if hv : idx / n < I.numVerts then decide ((col ⟨idx / n, hv⟩).1 = idx % n) else false
      have hwlen : w.length = I.numVerts * n := by simp [w]
      have hwget : ∀ {v r : ℕ} (hv : v < I.numVerts) (hr : r < n),
          w.getD (v * n + r) false = decide ((col ⟨v, hv⟩).1 = r) := fun {v r} hv hr ↦ by
        have hlt : v * n + r < w.length := by rw [hwlen]; nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hdiv : (v * n + r) / n = v := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, add_zero]
        have hmod : (v * n + r) % n = r := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp [w, hdiv, hmod, hv]
      have hlen_le : w.length ≤ n * (encodeFinRelInstance 2 I).length := by
        rw [hwlen, Nat.mul_comm]
        exact Nat.mul_le_mul_left n
          ((Nat.le_add_right _ _).trans (numVerts_add_tuples_le_encode_length (by decide) I))
      refine ⟨w, hlen_le, ⟨fun v hv ↦ ?_, fun m hm r hr ↦ ?_⟩⟩
      · refine ⟨(col ⟨v, hv⟩).1, (col ⟨v, hv⟩).2, ?_⟩
        rw [hwget hv (col ⟨v, hv⟩).2, decide_eq_true_eq]
      · have ht := hcol I.tuples[m] (List.getElem_mem hm)
        rw [List.getElem?_eq_getElem hm]
        simp only [Option.map_some, Option.getD_some]
        rw [hwget (I.tuples[m] 0).2 hr, hwget (I.tuples[m] 1).2 hr]
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h0, h1⟩
        have hc0 : (col (I.tuples[m] 0)).1 = r := of_decide_eq_true (Bool.eq_true_of_ne_false h0)
        have hc1 : (col (I.tuples[m] 1)).1 = r := of_decide_eq_true (Bool.eq_true_of_ne_false h1)
        exact ht (Fin.ext (hc0.trans hc1.symm))
    · rintro ⟨w, _, ⟨hhas, hno⟩⟩
      let col (v : Fin I.numVerts) : Fin n :=
        ⟨Classical.choose (hhas v.1 v.2), (Classical.choose_spec (hhas v.1 v.2)).1⟩
      refine ⟨col, fun t ht heq ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
      let r := (col (I.tuples[m] 0)).1
      have hr : r < n := (col (I.tuples[m] 0)).2
      have h0 : w.getD ((I.tuples[m] 0).1 * n + r) false = true :=
        (Classical.choose_spec (hhas (I.tuples[m] 0).1 (I.tuples[m] 0).2)).2
      have h1 : w.getD ((I.tuples[m] 1).1 * n + r) false = true := by
        have hreq : r = (col (I.tuples[m] 1)).1 := congrArg Fin.val heq
        rw [hreq]
        exact (Classical.choose_spec (hhas (I.tuples[m] 1).1 (I.tuples[m] 1).2)).2
      have hconf := hno m hm r hr
      rw [List.getElem?_eq_getElem hm] at hconf
      simp only [Option.map_some, Option.getD_some, h0, h1] at hconf
      rcases hconf with h | h <;> exact Bool.noConfusion h

/-- Sharpness of `1 ≤ k` (standard Lean axioms only): for `k = 0` and any `n ≥ 2`,
`pcspYes (completeGraphRelStruct n)` and `pcspNo (completeGraphRelStruct (n ^ 0))` are not
disjoint, as witnessed by the single-edge $K_2$ instance. -/
theorem not_disjoint_completeGraphRelStruct_zero_pow {n : ℕ} (hn : 2 ≤ n) :
    ¬ Disjoint (pcspYes (completeGraphRelStruct n))
      (pcspNo (completeGraphRelStruct (n ^ 0))) := by
  let e : Fin 2 → Fin 2 := fun | 0 => 0 | 1 => 1
  let I : FinRelInstance 2 := ⟨2, [e]⟩
  refine Set.not_disjoint_iff.mpr ⟨I, ?_, ?_⟩
  · refine mem_pcspYes_iff.mpr (hasRelHom_iff.mpr
      ⟨fun v ↦ ⟨v.1, lt_of_lt_of_le v.2 hn⟩, isRelHom_iff.mpr fun t ht ↦ ?_⟩)
    rcases List.mem_singleton.mp (FinRelInstance.mem_toRelStruct_iff _ _ |>.mp ht) with rfl
    refine mem_completeGraphRelStruct_iff.mpr fun heq ↦ ?_
    have hv := congrArg (Fin.val (n := n)) heq
    dsimp only [e] at hv
    exact Nat.zero_ne_one hv
  · refine mem_pcspNo_iff.mpr fun hhom ↦ ?_
    rcases hasRelHom_iff.mp hhom with ⟨c, hc⟩
    have hne := mem_completeGraphRelStruct_iff.mp
      (isRelHom_iff.mp hc e ((FinRelInstance.mem_toRelStruct_iff _ _).mpr
        (List.mem_singleton.mpr rfl)))
    have hc0 : (c (e 0)).1 < 1 := (c (e 0)).2.trans_eq (Nat.pow_zero n)
    have hc1 : (c (e 1)).1 < 1 := (c (e 1)).2.trans_eq (Nat.pow_zero n)
    exact hne (Fin.ext (by omega))

end PaperLib.Computability
