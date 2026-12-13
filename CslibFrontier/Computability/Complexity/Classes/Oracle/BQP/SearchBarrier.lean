/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Bennett–Bernstein–Brassard–Vazirani quantum search barrier (`NP^A ⊈ BQP^A`)

Bennett, Bernstein, Brassard and Vazirani [BBBV1997] proved that unstructured `N`-item search
requires `Ω(√N)` quantum queries, and consequently there exists an oracle `A` relative to which
`NP^A ⊈ BQP^A` (`Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle`). Paired with the
`TQBF` collapse `BQP^TQBF = NP^TQBF` (`Cslib.Complexity.exists_BQPWithOracle_eq_NPWithOracle`), no
relativizing proof can resolve whether `NP ⊆ BQP` or `BQP = NP`
(`Cslib.Complexity.bbbv_relativization_barrier`).

**Proof outline.** For any base oracle `A₀ : Set (List Bool)`, inserting a single `n`-bit string
`y : Fin n → Bool` modifies `languageOracleTable` only on query registers whose `10*`-unframing
(`Cslib.Quantum.decodeQueryWord`) equals `some (List.ofFn y)`. Along the run of an `OracleCircuit`
with `T = codes.queryCount` oracle queries against `A₀`, each `.query` step moves the state for
`insert y A₀` away from the `A₀`-trajectory by at most `2` times the `L²` norm on the
`y`-querying basis subspace, while ordinary unitary gates preserve `L²` distance identically.
Summing squared distances over all `y ∈ {0, 1}^n` via Cauchy–Schwarz and disjointness of the
`y`-fibers gives

`∑_{y ∈ {0,1}^n} ‖ψ_y - ψ_∅‖² ≤ 4 T²`

and hence, via `abs_measureProb_sub_le_norm_sub`, `∑_{y ∈ {0,1}^n} (p_y - p_∅)² ≤ 4 T²`. When `A₀`
has no words of length `n` and `144 T² < 2^n`, either `p_∅ ≥ 1/2` (planting nothing defeats
soundness on `1^n ∉ unaryLengthLanguage A`) or some `y` satisfies `p_y < 2/3` (planting
`{List.ofFn y}` defeats completeness on `1^n ∈ unaryLengthLanguage A`). Spacing stage lengths `n_k`
past every earlier circuit's `queryWidth` diagonalizes against all uniform quantum oracle circuit
families simultaneously.

**Source mapping and model.** Bennett, Bernstein, Brassard and Vazirani [BBBV1997] formulate query
magnitude, the hybrid perturbation bound, the summed `L²` bound, and the oracle separation of `NP`
from bounded-query quantum time for oracle quantum Turing machines. Here we prove the deterministic
stage diagonalization `∃ A, NP^A ⊈ BQP^A` directly on the uniform fixed-gate oracle circuit model
`Cslib.Complexity.BQPWithOracle` with `10*`-delimited bit-queries, and combine it with the `TQBF`
collapse ([Baker, Gill and Solovay][BakerGillSolovay1975]; [Arora and Barak][AroraBarak09]).

## Main results

* `Cslib.Quantum.sum_sq_languageAcceptProb_plant_sub_le`: the BBBV `L²` query-magnitude sum bound
  `∑_y (p_y - p_∅)² ≤ 4 * queryCount²` for `UniformOracleCircuitFamily`.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_BQPWithOracle`: some oracle's unary length
  language lies outside `BQP` relative to it.
* `Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle`: `∃ A, NP^A ⊈ BQP^A`.
* `Cslib.Complexity.bbbv_relativization_barrier`: two-sided relativization barrier for `NP` vs
  `BQP`.

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Pure-state `L²` hybrid disturbance bound on `OracleCircuit` -/

/-- Basis states of `m` qubits whose prefix of `a` query wires decodes to `List.ofFn y`. -/
private noncomputable def queryHitSet {a b m n : ℕ} (hq : a + b ≤ m) (y : Fin n → Bool) :
    Finset (Fin m → Bool) :=
  univ.filter fun z =>
    decodeQueryWord (List.ofFn (queryRegisters (Fin.castLEEmb hq) z).1) = some (List.ofFn y)

private theorem disjoint_queryHitSet {a b m n : ℕ} (hq : a + b ≤ m) :
    ((univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
      (queryHitSet (m := m) hq) := by
  intro y₁ _ y₂ _ hne
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  simp only [queryHitSet, mem_filter, mem_univ, true_and] at hz₁ hz₂
  exact hne (List.ofFn_injective (Option.some.inj (hz₁.symm.trans hz₂)))

private theorem sum_measureProb_queryHitSet_le {a b m n : ℕ} (hq : a + b ≤ m) (φ : Qubits m) :
    ∑ y : Fin n → Bool, measureProb φ (queryHitSet hq y) ≤ ‖φ‖ ^ 2 := by
  unfold measureProb
  rw [← Finset.sum_biUnion (disjoint_queryHitSet hq), ← measureProb, ← measureProb_univ]
  exact measureProb_le_measureProb_univ φ _

private theorem norm_xorQuery_plant_sub_le {a b m n : ℕ} (hq : a + b ≤ m)
    (A₀ : Set (List Bool)) (y : Fin n → Bool) (φ : Qubits m) :
    ‖(xorQuery (languageOracleTable (insert (List.ofFn y) A₀) a b) (Fin.castLEEmb hq)).eval φ -
        (xorQuery (languageOracleTable A₀ a b) (Fin.castLEEmb hq)).eval φ‖ ≤
      2 * Real.sqrt (measureProb φ (queryHitSet hq y)) := by
  classical
  set G := languageOracleTable (insert (List.ofFn y) A₀) a b
  set H := languageOracleTable A₀ a b
  set S := queryHitSet hq y
  have hagree (q : Fin a → Bool)
      (hnot : decodeQueryWord (List.ofFn q) ≠ some (List.ofFn y)) : G q = H q := by
    funext i
    simp only [G, H, languageOracleTable, languageOracleBit]
    cases hdec : decodeQueryWord (List.ofFn q) with
    | none => rfl
    | some w =>
      have hne : w ≠ List.ofFn y := fun h => hnot (h ▸ hdec)
      simp only [Option.elim_some]
      congr 1
      exact decide_eq_decide.mpr
        ⟨fun h => (Set.mem_insert_iff.mp h).resolve_left hne, Set.mem_insert_of_mem _⟩
  -- Outside `S`, both queries apply the same response XOR, so the difference vanishes
  have hoff (z : Fin m → Bool) (hz : z ∉ S) :
      ((xorQuery G (Fin.castLEEmb hq)).eval φ -
        (xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z = 0 := by
    obtain ⟨⟨q, r, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hq)).symm.surjective z
    have hnot : decodeQueryWord (List.ofFn q) ≠ some (List.ofFn y) := by
      intro hdec
      apply hz
      simp only [S, queryHitSet, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact hdec
    rw [WithLp.ofLp_sub, Pi.sub_apply, xorQuery_eval_apply, xorQuery_eval_apply,
      hagree q hnot, sub_self]
  -- Reindexing the response register preserves membership in `S`
  have hpres (F : (Fin a → Bool) → Fin b → Bool) :
      ∑ z ∈ S, ‖((xorQuery F (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2 = measureProb φ S := by
    let perm : (Fin m → Bool) → Fin m → Bool := fun z =>
      let qrw := queryRegisters (Fin.castLEEmb hq) z
      (queryRegisters (Fin.castLEEmb hq)).symm (qrw.1, qrw.2.1 + F qrw.1, qrw.2.2)
    have hinv : ∀ z, perm (perm z) = z := by
      intro z
      obtain ⟨⟨q, r, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hq)).symm.surjective z
      have hadd : r + F q + F q = r := funext fun i => by
        simp only [Pi.add_apply]; cases r i <;> cases F q i <;> rfl
      dsimp only [perm]
      simp only [Equiv.apply_symm_apply, hadd]
    have hmem : ∀ z ∈ S, perm z ∈ S := by
      intro z hz
      obtain ⟨⟨q, r, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hq)).symm.surjective z
      dsimp only [perm]
      simpa only [S, queryHitSet, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] using hz
    rw [measureProb]
    refine Finset.sum_nbij' perm perm hmem hmem (fun z _ => hinv z) (fun z _ => hinv z)
      fun z _ => ?_
    obtain ⟨⟨q, r, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hq)).symm.surjective z
    dsimp only [perm]
    simp only [Equiv.apply_symm_apply, xorQuery_eval_apply]
  have hsq :
      ‖(xorQuery G (Fin.castLEEmb hq)).eval φ -
          (xorQuery H (Fin.castLEEmb hq)).eval φ‖ ^ 2 ≤ 4 * measureProb φ S := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (subset_univ S) fun z _ hz => by
      rw [hoff z hz, norm_zero, zero_pow two_ne_zero]]
    have hpt (z : Fin m → Bool) :
        ‖((xorQuery G (Fin.castLEEmb hq)).eval φ -
            (xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2 ≤
          2 * ‖((xorQuery G (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2 +
            2 * ‖((xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2 := by
      rw [WithLp.ofLp_sub, Pi.sub_apply]
      set u := ((xorQuery G (Fin.castLEEmb hq)).eval φ).ofLp z
      set v := ((xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z
      have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
      linarith
    calc
      ∑ z ∈ S, ‖((xorQuery G (Fin.castLEEmb hq)).eval φ -
          (xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2
          ≤ ∑ z ∈ S, (2 * ‖((xorQuery G (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2 +
              2 * ‖((xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2) :=
            Finset.sum_le_sum fun z _ => hpt z
      _ = 2 * (∑ z ∈ S, ‖((xorQuery G (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2) +
            2 * (∑ z ∈ S, ‖((xorQuery H (Fin.castLEEmb hq)).eval φ).ofLp z‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * measureProb φ S := by rw [hpres G, hpres H]; ring
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (measureProb φ S) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (measureProb_nonneg _ _)]
  linarith

/-- Pre-query states visited along `OracleCircuit.toCircuit m H codes` starting from `ψ`. -/
private noncomputable def preQueryStates {a b : ℕ} (m : ℕ)
    (H : (Fin a → Bool) → Fin b → Bool) : OracleCircuit → Qubits m → List (Qubits m)
  | [], _ => []
  | .gate c :: rest, ψ =>
    preQueryStates m H rest ((c.toPlacedGate? m).elim ψ fun pg => pg.eval ψ)
  | .query :: rest, ψ =>
    if hq : a + b ≤ m then
      ψ :: preQueryStates m H rest ((xorQuery H (Fin.castLEEmb hq)).eval ψ)
    else preQueryStates m H rest ψ

private theorem length_preQueryStates_le {a b : ℕ} (m : ℕ)
    (H : (Fin a → Bool) → Fin b → Bool) (codes : OracleCircuit) (ψ : Qubits m) :
    (preQueryStates m H codes ψ).length ≤ codes.queryCount := by
  induction codes generalizing ψ with
  | nil => simp [preQueryStates, OracleCircuit.queryCount]
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      simp only [preQueryStates, OracleCircuit.queryCount, List.countP_cons,
        OracleGateCode.isQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih _
    | query =>
      simp only [preQueryStates, OracleCircuit.queryCount, List.countP_cons,
        OracleGateCode.isQuery, ↓reduceIte]
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _)
      · exact (ih _).trans (Nat.le_succ _)

private theorem norm_mem_preQueryStates {a b : ℕ} (m : ℕ)
    (H : (Fin a → Bool) → Fin b → Bool) (codes : OracleCircuit) {ψ : Qubits m}
    (hψ : ‖ψ‖ = 1) : ∀ φ ∈ preQueryStates m H codes ψ, ‖φ‖ = 1 := by
  induction codes generalizing ψ with
  | nil => intro _ h; simp [preQueryStates] at h
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      simp only [preQueryStates]
      refine ih ?_
      cases c.toPlacedGate? m with
      | none => exact hψ
      | some pg => rw [Option.elim_some, LinearIsometryEquiv.norm_map, hψ]
    | query =>
      simp only [preQueryStates]
      split_ifs with hq
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hmem
        · exact hψ
        · exact ih (by rw [LinearIsometryEquiv.norm_map, hψ]) φ hmem
      · exact ih hψ

private theorem toCircuit_cons {a b m : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (inst : OracleGateCode) (rest : OracleCircuit) :
    OracleCircuit.toCircuit m H (inst :: rest) =
      (inst.toPlacedGate? m H).toList ++ OracleCircuit.toCircuit m H rest := by
  simp only [OracleCircuit.toCircuit, List.filterMap_cons]
  cases inst.toPlacedGate? m H <;> rfl

private theorem norm_eval_toCircuit_plant_sub_le {a b m n : ℕ}
    (A₀ : Set (List Bool)) (y : Fin n → Bool)
    (codes : OracleCircuit) (ψ₁ ψ₂ : Qubits m) :
    ‖Circuit.eval
        (OracleCircuit.toCircuit m (languageOracleTable (insert (List.ofFn y) A₀) a b) codes) ψ₁ -
      Circuit.eval (OracleCircuit.toCircuit m (languageOracleTable A₀ a b) codes) ψ₂‖ ≤
      ‖ψ₁ - ψ₂‖ +
        if hq : a + b ≤ m then
          2 * ((preQueryStates m (languageOracleTable A₀ a b) codes ψ₂).map
            fun φ => Real.sqrt (measureProb φ (queryHitSet hq y))).sum
        else 0 := by
  induction codes generalizing ψ₁ ψ₂ with
  | nil => simp [OracleCircuit.toCircuit, preQueryStates]
  | cons inst rest ih =>
    set G := languageOracleTable (insert (List.ofFn y) A₀) a b
    set H := languageOracleTable A₀ a b
    rw [toCircuit_cons, toCircuit_cons, Circuit.eval_append, Circuit.eval_append]
    cases inst with
    | gate c =>
      simp only [OracleGateCode.toPlacedGate?, preQueryStates]
      cases hc : c.toPlacedGate? m with
      | none => simpa only [Option.toList_none, Option.elim_none, Circuit.eval_nil] using ih ψ₁ ψ₂
      | some pg =>
        simp only [Option.toList_some, Option.elim_some, Circuit.eval_cons, Circuit.eval_nil]
        have hiso : ‖pg.eval ψ₁ - pg.eval ψ₂‖ = ‖ψ₁ - ψ₂‖ := by
          rw [← map_sub, LinearIsometryEquiv.norm_map]
        simpa only [hiso] using ih (pg.eval ψ₁) (pg.eval ψ₂)
    | query =>
      simp only [OracleGateCode.toPlacedGate?, preQueryStates]
      split_ifs with hq
      · simp only [Option.toList_some, Circuit.eval_cons, Circuit.eval_nil, List.map_cons,
          List.sum_cons, mul_add]
        have hstep := ih ((xorQuery G (Fin.castLEEmb hq)).eval ψ₁)
          ((xorQuery H (Fin.castLEEmb hq)).eval ψ₂)
        rw [dite_eq_left hq] at hstep
        have htri :
            ‖(xorQuery G (Fin.castLEEmb hq)).eval ψ₁ -
                (xorQuery H (Fin.castLEEmb hq)).eval ψ₂‖ ≤
              ‖ψ₁ - ψ₂‖ + 2 * Real.sqrt (measureProb ψ₂ (queryHitSet hq y)) := by
          calc
            ‖(xorQuery G (Fin.castLEEmb hq)).eval ψ₁ -
                (xorQuery H (Fin.castLEEmb hq)).eval ψ₂‖
                ≤ ‖(xorQuery G (Fin.castLEEmb hq)).eval ψ₁ -
                    (xorQuery G (Fin.castLEEmb hq)).eval ψ₂‖ +
                  ‖(xorQuery G (Fin.castLEEmb hq)).eval ψ₂ -
                    (xorQuery H (Fin.castLEEmb hq)).eval ψ₂‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖ψ₁ - ψ₂‖ +
                  ‖(xorQuery G (Fin.castLEEmb hq)).eval ψ₂ -
                    (xorQuery H (Fin.castLEEmb hq)).eval ψ₂‖ := by
                  rw [← map_sub, LinearIsometryEquiv.norm_map]
            _ ≤ ‖ψ₁ - ψ₂‖ + 2 * Real.sqrt (measureProb ψ₂ (queryHitSet hq y)) :=
                  add_le_add_right (norm_xorQuery_plant_sub_le hq A₀ y ψ₂) _
        linarith
      · simpa only [Option.toList_none, Circuit.eval_nil, dite_eq_right hq] using ih ψ₁ ψ₂

private theorem sq_list_sum_le (l : List ℝ) : l.sum ^ 2 ≤ l.length * (l.map (· ^ 2)).sum := by
  have hl : (List.ofFn fun i : Fin l.length => l[i]) = l := List.ofFn_getElem
  have hsum1 : (List.ofFn fun i : Fin l.length => l[i]).sum = ∑ i : Fin l.length, l[i] :=
    List.sum_ofFn
  have hsum2 : ((List.ofFn fun i : Fin l.length => l[i]).map (· ^ 2)).sum =
      ∑ i : Fin l.length, l[i] ^ 2 := by
    rw [List.map_ofFn]
    exact List.sum_ofFn
  rw [hl] at hsum1 hsum2
  rw [hsum1, hsum2]
  simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin l.length))) (f := fun i => l[i])

private theorem sum_map_measureProb_queryHitSet_le {a b m n : ℕ} (hq : a + b ≤ m)
    (L : List (Qubits m)) (hL : ∀ φ ∈ L, ‖φ‖ = 1) :
    ∑ y : Fin n → Bool, (L.map fun φ => measureProb φ (queryHitSet hq y)).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons φ rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have h1 : ∑ y : Fin n → Bool, measureProb φ (queryHitSet hq y) ≤ 1 := by
      have := sum_measureProb_queryHitSet_le (n := n) hq φ
      rwa [hL φ List.mem_cons_self, one_pow] at this
    linarith [ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)]

/-- **BBBV `L²` acceptance-probability hybrid bound** [Bennett, Bernstein, Brassard and
Vazirani][BBBV1997]: for every base oracle `A₀`, inserting a single `n`-bit string `y` changes
`F.languageAcceptProb` on `x` by `(p_y - p_∅)` satisfying
`∑_{y ∈ {0,1}^n} (p_y - p_∅)² ≤ 4 · queryCount²`, depending strictly on the number of oracle
queries (independent of non-query unitary gate count). -/
theorem sum_sq_languageAcceptProb_plant_sub_le (F : UniformOracleCircuitFamily)
    (A₀ : Set (List Bool)) (n : ℕ) (x : List Bool) :
    ∑ y : Fin n → Bool,
        (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2 ≤
      4 * ((F.description 0 x.length).instructions.queryCount : ℝ) ^ 2 := by
  set D := F.description 0 x.length
  set T := D.instructions.queryCount
  set ψ₀ : Qubits D.width := ket (inputState D.width (false :: x))
  have hp_le (y : Fin n → Bool) :
      (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2 ≤
        ‖F.languageRun (insert (List.ofFn y) A₀) x - F.languageRun A₀ x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (abs_measureProb_sub_le_norm_sub (F.norm_languageRun (insert (List.ofFn y) A₀) x)
        (F.norm_languageRun A₀ x) (accepting D.width)) 2
    rw [sq_abs] at hsq
    simpa only [F.languageAcceptProb_eq] using hsq
  by_cases hq : D.queryWidth + D.responseWidth ≤ D.width
  · set states := preQueryStates D.width (languageOracleTable A₀ D.queryWidth D.responseWidth)
      D.instructions ψ₀
    have hlen : (states.length : ℝ) ≤ T := by
      exact_mod_cast length_preQueryStates_le D.width
        (languageOracleTable A₀ D.queryWidth D.responseWidth) D.instructions ψ₀
    have hunit : ∀ φ ∈ states, ‖φ‖ = 1 := norm_mem_preQueryStates _ _ _ (norm_ket _)
    have hdist (y : Fin n → Bool) :
        ‖F.languageRun (insert (List.ofFn y) A₀) x - F.languageRun A₀ x‖ ^ 2 ≤
          4 * (T : ℝ) * (states.map fun φ => measureProb φ (queryHitSet hq y)).sum := by
      have hn := norm_eval_toCircuit_plant_sub_le (a := D.queryWidth) (b := D.responseWidth)
        (m := D.width) A₀ y D.instructions ψ₀ ψ₀
      rw [sub_self, norm_zero, zero_add, dite_eq_left hq, ← F.languageRun_eq,
        ← F.languageRun_eq] at hn
      have hcs := sq_list_sum_le (states.map fun φ => Real.sqrt (measureProb φ (queryHitSet hq y)))
      rw [List.length_map, List.map_map] at hcs
      have hmap_eq :
          (states.map ((fun r => r ^ 2) ∘ fun φ => Real.sqrt (measureProb φ (queryHitSet hq y)))) =
            states.map fun φ => measureProb φ (queryHitSet hq y) :=
        List.map_congr_left fun φ _ => Real.sq_sqrt (measureProb_nonneg _ _)
      rw [hmap_eq] at hcs
      have hsum_nn : 0 ≤ (states.map fun φ => measureProb φ (queryHitSet hq y)).sum :=
        List.sum_nonneg fun r hr => by
          obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hr
          exact measureProb_nonneg _ _
      calc
        ‖F.languageRun (insert (List.ofFn y) A₀) x - F.languageRun A₀ x‖ ^ 2
            ≤ (2 * (states.map fun φ =>
                Real.sqrt (measureProb φ (queryHitSet hq y))).sum) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 4 * (states.map fun φ => Real.sqrt (measureProb φ (queryHitSet hq y))).sum ^ 2 := by
            ring
        _ ≤ 4 * ((states.length : ℝ) *
              (states.map fun φ => measureProb φ (queryHitSet hq y)).sum) := by gcongr
        _ ≤ 4 * ((T : ℝ) * (states.map fun φ => measureProb φ (queryHitSet hq y)).sum) := by gcongr
        _ = 4 * (T : ℝ) * (states.map fun φ => measureProb φ (queryHitSet hq y)).sum := by ring
    calc
      ∑ y : Fin n → Bool,
          (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2
          ≤ ∑ y : Fin n → Bool,
              4 * (T : ℝ) * (states.map fun φ => measureProb φ (queryHitSet hq y)).sum :=
            Finset.sum_le_sum fun y _ => (hp_le y).trans (hdist y)
      _ = 4 * (T : ℝ) *
            ∑ y : Fin n → Bool, (states.map fun φ => measureProb φ (queryHitSet hq y)).sum := by
          simp only [← Finset.mul_sum]
      _ ≤ 4 * (T : ℝ) * (states.length : ℝ) := by
          gcongr; exact sum_map_measureProb_queryHitSet_le hq states hunit
      _ ≤ 4 * (T : ℝ) * (T : ℝ) := by gcongr
      _ = 4 * (T : ℝ) ^ 2 := by ring
  · have hn (y : Fin n → Bool) :
        ‖F.languageRun (insert (List.ofFn y) A₀) x - F.languageRun A₀ x‖ = 0 := by
      have hle := norm_eval_toCircuit_plant_sub_le (a := D.queryWidth) (b := D.responseWidth)
        (m := D.width) A₀ y D.instructions ψ₀ ψ₀
      rw [sub_self, norm_zero, zero_add, dite_eq_right hq, ← F.languageRun_eq,
        ← F.languageRun_eq] at hle
      exact le_antisymm hle (norm_nonneg _)
    calc
      ∑ y : Fin n → Bool,
          (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2
          ≤ ∑ y : Fin n → Bool,
              ‖F.languageRun (insert (List.ofFn y) A₀) x - F.languageRun A₀ x‖ ^ 2 :=
            Finset.sum_le_sum fun y _ => hp_le y
      _ = 0 := by simp [hn]
      _ ≤ 4 * (T : ℝ) ^ 2 := by positivity

/-- Changing an oracle only on words of length `≥ queryWidth` leaves `languageAcceptProb`
unchanged, because every `10*`-decoded query word has length strictly below `queryWidth`. -/
private theorem UniformOracleCircuitFamily.languageAcceptProb_congr_lt_queryWidth
    (F : UniformOracleCircuitFamily) {A B : Set (List Bool)} (x : List Bool)
    (hag : ∀ w, w.length < (F.description 0 x.length).queryWidth → (w ∈ A ↔ w ∈ B)) :
    F.languageAcceptProb A x = F.languageAcceptProb B x := by
  have htab :
      languageOracleTable A (F.description 0 x.length).queryWidth
          (F.description 0 x.length).responseWidth =
        languageOracleTable B (F.description 0 x.length).queryWidth
          (F.description 0 x.length).responseWidth := by
    funext q i
    simp only [languageOracleTable, languageOracleBit]
    cases hdec : decodeQueryWord (List.ofFn q) with
    | none => rfl
    | some w =>
      have hlt : w.length < (F.description 0 x.length).queryWidth := by
        simpa using length_lt_of_decodeQueryWord_eq_some hdec
      simp only [Option.elim_some]
      rw [decide_eq_decide.mpr (hag w hlt)]
  rw [F.languageAcceptProb_eq, F.languageAcceptProb_eq, F.languageRun_eq, F.languageRun_eq, htab]

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Filter Quantum _root_.Turing.MultiTapeTM

/-! ### Stagewise BBBV oracle construction -/

/-- Single-stage defeat: once `144 * queryCount² < 2^n` and `A₀` has no words of length `n`,
there is a subset `S ⊆ {w | w.length = n}` such that `F` fails to decide `unaryLengthLanguage` on
`1^n` relative to `A₀ ∪ S`. -/
private theorem exists_stage_defeat_bqp (F : UniformOracleCircuitFamily)
    {A₀ : Set (List Bool)} {n : ℕ} (hA₀ : ∀ w ∈ A₀, w.length ≠ n)
    (hgap : 144 * ((F.description 0 n).instructions.queryCount) ^ 2 < 2 ^ n) :
    ∃ S : Set (List Bool), (∀ w ∈ S, w.length = n) ∧
      ¬(((List.replicate n true ∈ unaryLengthLanguage (A₀ ∪ S) →
            2 / 3 ≤ F.languageAcceptProb (A₀ ∪ S) (List.replicate n true)) ∧
          (List.replicate n true ∉ unaryLengthLanguage (A₀ ∪ S) →
            F.languageAcceptProb (A₀ ∪ S) (List.replicate n true) ≤ 1 / 3))) := by
  classical
  set u := List.replicate n true
  have hu_len : u.length = n := List.length_replicate
  by_cases hp0 : 1 / 2 ≤ F.languageAcceptProb A₀ u
  · refine ⟨∅, fun _ h => by simp at h, fun ⟨_, hno⟩ => ?_⟩
    rw [Set.union_empty] at hno
    have hnot : u ∉ unaryLengthLanguage A₀ := by
      rw [replicate_mem_unaryLengthLanguage]
      rintro ⟨w, hw, hlen⟩
      exact hA₀ w hw hlen
    have hle := hno hnot
    linarith
  · push Not at hp0
    -- Not every `y : Fin n → Bool` can achieve `2 / 3 ≤ F.languageAcceptProb (insert y A₀) u`
    have hex : ∃ y : Fin n → Bool,
        F.languageAcceptProb (insert (List.ofFn y) A₀) u < 2 / 3 := by
      by_contra hall
      push Not at hall
      have hsum_bound := sum_sq_languageAcceptProb_plant_sub_le F A₀ n u
      rw [hu_len] at hsum_bound
      have hterm (y : Fin n → Bool) :
          (1 / 36 : ℝ) ≤
            (F.languageAcceptProb (insert (List.ofFn y) A₀) u -
              F.languageAcceptProb A₀ u) ^ 2 := by
        have hdiff : (1 / 6 : ℝ) ≤
            F.languageAcceptProb (insert (List.ofFn y) A₀) u - F.languageAcceptProb A₀ u := by
          linarith [hall y]
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6) hdiff 2
        linarith
      have hlow : (2 : ℝ) ^ n / 36 ≤
          ∑ y : Fin n → Bool,
            (F.languageAcceptProb (insert (List.ofFn y) A₀) u -
              F.languageAcceptProb A₀ u) ^ 2 := by
        have hs := Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset (Fin n → Bool))) => hterm y
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul] at hs
        cast_linarith
      cast_linarith
    obtain ⟨y, hy⟩ := hex
    refine ⟨{List.ofFn y}, fun w hw => by rw [Set.mem_singleton_iff.mp hw]; simp,
      fun ⟨hyes, _⟩ => ?_⟩
    have hunion : A₀ ∪ {List.ofFn y} = insert (List.ofFn y) A₀ := Set.union_singleton
    rw [hunion] at hyes
    have hmem : u ∈ unaryLengthLanguage (insert (List.ofFn y) A₀) :=
      replicate_mem_unaryLengthLanguage.mpr ⟨List.ofFn y, Set.mem_insert _ _, List.length_ofFn⟩
    linarith [hyes hmem]

private theorem eventually_144_mul_queryCount_sq_lt_two_pow (F : UniformOracleCircuitFamily) :
    ∀ᶠ n in atTop, 144 * ((F.description 0 n).instructions.queryCount) ^ 2 < 2 ^ n := by
  obtain ⟨c, d, hbound⟩ := F.exists_resource_bound
  have hpoly : PolynomiallyBounded
      (fun n => 144 * (c * (n + 2) ^ d) ^ 2) := by fun_prop
  refine (PolynomiallyBounded.eventually_lt_two_pow hpoly).mono fun n hn => ?_
  have hq : (F.description 0 n).instructions.queryCount ≤ c * (n + 2) ^ d := by
    have h0 : (F.description 0 n).instructions.queryCount ≤
        (F.description 0 n).instructions.length := List.countP_le_length
    have h1 := (F.description 0 n).width_add_length_le_encoding_length
    have h2 := hbound 0 n
    simp only [Nat.mul_zero, Nat.zero_add] at h2
    omega
  exact (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left hq 2)).trans_lt hn

/-- **Bennett–Bernstein–Brassard–Vazirani (1997)** [BBBV1997]: there exists an oracle language `A`
whose unary length language is not in `BQP` relative to `A`. -/
theorem exists_unaryLengthLanguage_notMem_BQPWithOracle :
    ∃ A : Set (List Bool), unaryLengthLanguage A ∉ BQPWithOracle A encBits := by
  classical
  let oracleOf (b : ℕ → Set (List Bool)) : Set (List Bool) := {w | w ∈ b w.length}
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := UniformOracleCircuitFamily)
    (Block := fun _ => Set (List Bool)) (fun _ => ∅)
    (fun F c => ∃ n,
      ¬((List.replicate n true ∈ unaryLengthLanguage (oracleOf c) →
            2 / 3 ≤ F.languageAcceptProb (oracleOf c) (List.replicate n true)) ∧
        (List.replicate n true ∉ unaryLengthLanguage (oracleOf c) →
            F.languageAcceptProb (oracleOf c) (List.replicate n true) ≤ 1 / 3)))
    fun F b m hbm => by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_144_mul_queryCount_sq_lt_two_pow F)
      set n := max m N + 1
      have hbn : b n = ∅ := hbm n (by omega)
      have hdisj : ∀ w ∈ oracleOf b, w.length ≠ n := fun w hw hl => by
        have : w ∈ b n := hl ▸ hw
        rwa [hbn] at this
      obtain ⟨S, hSlen, hdefeat⟩ := exists_stage_defeat_bqp F hdisj (hN n (by omega))
      have hupd_eq : oracleOf (Function.update b n S) = oracleOf b ∪ S := by
        ext w
        by_cases hl : w.length = n
        · simp [oracleOf, hl, hbn]
        · simp [oracleOf, hl, show w ∉ S from fun hw => hl (hSlen w hw)]
      set m' := max n (F.description 0 n).queryWidth
      refine ⟨m', Function.update b n S,
        fun k hk => (Function.update_of_ne (by omega) _ _).trans (hbm k (by omega)),
        fun k hk => Function.update_of_ne (by omega) _ _,
        fun c hc => ⟨n, fun hspec => ?_⟩⟩
      have hag (w : List Bool) (hw : w.length ≤ m') :
          w ∈ oracleOf c ↔ w ∈ oracleOf b ∪ S := by
        rw [← hupd_eq]
        change w ∈ c w.length ↔ w ∈ Function.update b n S w.length
        rw [hc w.length hw]
      have hmem_iff : List.replicate n true ∈ unaryLengthLanguage (oracleOf c) ↔
          List.replicate n true ∈ unaryLengthLanguage (oracleOf b ∪ S) := by
        simp only [replicate_mem_unaryLengthLanguage]
        exact exists_congr fun w => and_congr_left fun hl =>
          hag w (hl.le.trans (le_max_left _ _))
      have hprob_eq : F.languageAcceptProb (oracleOf c) (List.replicate n true) =
          F.languageAcceptProb (oracleOf b ∪ S) (List.replicate n true) :=
        F.languageAcceptProb_congr_lt_queryWidth _ fun w hw => by
          rw [List.length_replicate] at hw
          exact hag w (hw.le.trans (le_max_right _ _))
      rw [hmem_iff, hprob_eq] at hspec
      exact hdefeat hspec
  refine ⟨oracleOf b, fun hmemA => ?_⟩
  obtain ⟨F, hF⟩ := mem_BQPWithOracle.mp hmemA
  obtain ⟨n, hn⟩ := hb F
  exact hn (hF (List.replicate n true))

/-- **Bennett–Bernstein–Brassard–Vazirani (1997)** [BBBV1997]: there exists an oracle language `A`
relative to which `NP ⊈ BQP`. -/
theorem exists_NPWithOracle_not_subset_BQPWithOracle :
    ∃ A : Set (List Bool), ¬NPWithOracle A encBits ⊆ BQPWithOracle A encBits := by
  obtain ⟨A, hA⟩ := exists_unaryLengthLanguage_notMem_BQPWithOracle
  exact ⟨A, fun hsub => hA (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

/-- **The quantum search relativization barrier** [Baker, Gill and Solovay][BakerGillSolovay1975],
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997]: there is an oracle relative to which
`BQP = NP`, and another relative to which `NP ⊈ BQP`. -/
theorem bbbv_relativization_barrier :
    (∃ A : Set (List Bool), BQPWithOracle A encBits = NPWithOracle A encBits) ∧
      ∃ B : Set (List Bool), ¬NPWithOracle B encBits ⊆ BQPWithOracle B encBits :=
  ⟨exists_BQPWithOracle_eq_NPWithOracle, exists_NPWithOracle_not_subset_BQPWithOracle⟩

end Cslib.Complexity
