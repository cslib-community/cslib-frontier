/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# 1-Query `QMA^U` Verifier for the Unitary Marked-State Language

For any reflection oracle `U` (`Cslib.Quantum.IsReflectionOracle U`), the unary language
`unitaryMarkedLanguage U = {1^n | n ≥ 1 ∧ U n ≠ 1}` is verified in `QMAWithUnitaryOracle U` with
exact completeness `1` and exact soundness `0` using a single controlled-`U_n` query
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3.

On an input `x : List Bool` of length `n ≥ 1`, `Cslib.Quantum.markedStateVerifier` allocates
`3 * n + 3` qubits (`0, …, n - 1` for `x`; `n, …, 2n - 1` for the `n`-qubit quantum witness `|w⟩`;
`2n, …, 3n` for a running `Toffoli` chain computing `AND_{i < n} x_i` into wire `3n`; `3n + 1`
for the phase-kickback control qubit; `3n + 2` for the output bit) and executes:

1. `NOT` on `2n` followed by `n` Toffoli gates computing `x.all id` into qubit `3n`;
2. `H` on `3n + 1`, one controlled-`U_n` query controlled by `3n + 1` on wires `n, …, 2n - 1`,
   and `H` on `3n + 1`;
3. `Toffoli(3n, 3n + 1 → 3n + 2)` followed by `swapWireCodes 0 (3n + 2)`.

When `x = 1^n` and `U n = reflectGate ψ hψ`, supplying witness `ψ` kicks back phase `-1` onto
the `|1⟩` branch of `3n + 1`, so the second Hadamard rotates `|−⟩ ↦ |1⟩` and the verifier accepts
with probability `1`. When `x ≠ 1^n` or `U n = 1`, qubit `3n + 2` remains `0` on every basis
component of the final state before the swap, so the verifier accepts with probability `0` on every
unit witness state.

## Main definitions

* `Cslib.Quantum.markedStateVerifier`: the polynomial-time uniform 1-query `QMA^U` verifier family.

## Main results

* `Cslib.Quantum.markedStateVerifier_queryCount`: makes at most `1` query (`1` for `ℓ ≥ 1`,
  `0` for `ℓ = 0`).
* `Cslib.Quantum.markedStateVerifier_acceptProb_yes`: exact completeness `1` on `1^n` when
  `U n = reflectGate ψ hψ`.
* `Cslib.Quantum.markedStateVerifier_acceptProb_no_of_one`: exact soundness `0` on `1^n` when
  `U n = 1`.
* `Cslib.Quantum.markedStateVerifier_acceptProb_no_of_not_all_true`: exact soundness `0` on any
  input not of the form `1^n` (`n ≥ 1`).
* `Cslib.Complexity.unitaryMarkedLanguage_mem_QMAWithUnitaryOracle`:
  `IsReflectionOracle U → unitaryMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 3
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Circuit building blocks for the 1-query marked-state verifier -/

private def checkAllTrueCodes (n : ℕ) : List GateCode :=
  (false, 2 * n, []) ::
    (List.range n).map fun i => (false, 2 * n + i + 1, [i, 2 * n + i])

private def finishCheckCodes (n : ℕ) : List GateCode :=
  (false, 3 * n + 2, [3 * n, 3 * n + 1]) :: GateCode.swapWireCodes 0 (3 * n + 2)

private def witnessWireList (n : ℕ) : List ℕ :=
  (List.range n).map (· + n)

private def markedVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  (checkAllTrueCodes n).map (fun g => .gate (false, g)) ++
    [ .gate (false, (true, 3 * n + 1, [])),
      .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
      .gate (false, (true, 3 * n + 1, [])) ] ++
    (finishCheckCodes n).map (fun g => .gate (false, g))

private def markedVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else
    { width := 3 * ℓ + 3, witnessLength := ℓ, instructions := markedVerifierInstructions ℓ }

private theorem isClassical_checkAllTrueCodes (n : ℕ) :
    GateCode.IsClassical (3 * n + 3) (checkAllTrueCodes n) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hi
    refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega

private theorem isClassical_finishCheckCodes (n : ℕ) :
    GateCode.IsClassical (3 * n + 3) (finishCheckCodes n) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  · exact GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) g hg

private theorem witnessWireList_wellFormed (n : ℕ) :
    (UnitaryOracleQueryCode.mk false (some (3 * n + 1)) (witnessWireList n)).WellFormed
      (3 * n + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_range.map (fun _ _ h => by omega)
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hi
    omega
  · intro c hc
    cases hc
    refine ⟨by omega, fun hmem => ?_⟩
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hi
    omega

private theorem markedVerifierDesc_wellFormed (ℓ : ℕ) : (markedVerifierDesc ℓ).WellFormed ℓ := by
  unfold markedVerifierDesc
  split_ifs with h0
  · subst h0
    exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ h => by cases h⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    unfold markedVerifierInstructions at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · rcases List.mem_append.mp hg1 with hg1a | hg1b
      · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg1a
        exact (isClassical_checkAllTrueCodes ℓ gc hgc).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1b
        rcases hg1b with rfl | rfl | rfl
        · exact ⟨by omega, rfl⟩
        · exact witnessWireList_wellFormed ℓ
        · exact ⟨by omega, rfl⟩
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg2
      exact (isClassical_finishCheckCodes ℓ gc hgc).2

/-- **The 1-query polynomial-time uniform `QMA^U` verifier family** for
`unitaryMarkedLanguage U` [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3. -/
def markedStateVerifier : UniformUnitaryOracleVerifierFamily where
  description := markedVerifierDesc
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hcheck : ComputableInPolyTime checkAllTrueCodes encUnary (encList encGateCode) := by
      unfold checkAllTrueCodes
      fun_prop
    have hfin : ComputableInPolyTime finishCheckCodes encUnary (encList encGateCode) := by
      unfold finishCheckCodes GateCode.swapWireCodes
      fun_prop
    have hwires : ComputableInPolyTime witnessWireList encUnary (encList encUnary) := by
      unfold witnessWireList
      fun_prop
    have hmid : ComputableInPolyTime
        (fun n : ℕ =>
          [ UnitaryOracleGateCode.gate (false, (true, 3 * n + 1, [])),
            UnitaryOracleGateCode.query ⟨false, some (3 * n + 1), witnessWireList n⟩,
            UnitaryOracleGateCode.gate (false, (true, 3 * n + 1, [])) ])
        encUnary (encList encUnitaryOracleGateCode) := by
      fun_prop
    have hinst : ComputableInPolyTime markedVerifierInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold markedVerifierInstructions
      fun_prop
    have hcond : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 1))).of_enc_eq fun ℓ =>
        congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
    unfold markedVerifierDesc
    exact ComputableInPolyTime.ite_decide hcond (.const _) (by fun_prop)
  wellFormed := markedVerifierDesc_wellFormed

/-- `markedStateVerifier` makes `0` queries on empty inputs and `1` query on every input of
length `ℓ ≥ 1`. -/
theorem markedStateVerifier_queryCount (ℓ : ℕ) :
    (markedStateVerifier.description ℓ).instructions.queryCount = if ℓ = 0 then 0 else 1 := by
  change (markedVerifierDesc ℓ).instructions.queryCount = _
  unfold markedVerifierDesc
  split_ifs with h0
  · rfl
  · dsimp only
    unfold markedVerifierInstructions UnitaryOracleCircuit.queryCount
    rw [List.countP_append, List.countP_append, List.countP_map, List.countP_map]
    have h0a : ∀ l : List GateCode,
        l.countP (UnitaryOracleGateCode.isQuery ∘ fun g => .gate (false, g)) = 0 := fun l => by
      rw [List.countP_eq_zero]
      intro _ _
      simp [UnitaryOracleGateCode.isQuery]
    rw [h0a, h0a]
    rfl

/-! ### Exact classical prefix and suffix semantics -/

private theorem classicalRun_checkAllTrueCodes (n : ℕ) (x : List Bool) (hx : x.length = n) :
    let s := GateCode.classicalRun (checkAllTrueCodes n) (inputState (3 * n + 3) x)
    readBit s (3 * n) = x.all id ∧
    readBit s (3 * n + 1) = false ∧
    readBit s (3 * n + 2) = false ∧
    (∀ i < n, readBit s (n + i) = false) := by
  set W := 3 * n + 3
  set s₀ := inputState W x
  have hs₀_high (q : ℕ) (hq : n ≤ q) : readBit s₀ q = false :=
    readBit_inputState_of_le (hx ▸ hq)
  set s1 := GateCode.classicalStep (false, 2 * n, []) s₀
  have hs1_2n : readBit s1 (2 * n) = true := by
    rw [GateCode.readBit_classicalStep]
    simp [show 2 * n < W by omega, hs₀_high (2 * n) (by omega)]
  have hs1_ne (q : ℕ) (hq : q ≠ 2 * n) : readBit s1 q = readBit s₀ q := by
    rw [GateCode.readBit_classicalStep]
    simp [hq]
  suffices hchain : ∀ k ≤ n,
      let sk := GateCode.classicalRun
        ((List.range k).map fun i => (false, 2 * n + i + 1, [i, 2 * n + i])) s1
      readBit sk (2 * n + k) = (x.take k).all id ∧
      (∀ q, q < 2 * n → readBit sk q = readBit s₀ q) ∧
      (∀ q, 2 * n + k < q → readBit sk q = false) by
    obtain ⟨hall, hlow, hhigh⟩ := hchain n le_rfl
    have htake : x.take n = x := List.take_of_length_le (le_of_eq hx)
    rw [checkAllTrueCodes, GateCode.classicalRun_cons]
    refine ⟨?_, hhigh (3 * n + 1) (by omega), hhigh (3 * n + 2) (by omega), fun i hi => ?_⟩
    · simpa only [show 2 * n + n = 3 * n by omega, htake] using hall
    · rw [hlow (n + i) (by omega), hs₀_high (n + i) (by omega)]
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, fun q hq => hs1_ne q (by omega),
      fun q hq => (hs1_ne q (by omega)).trans (hs₀_high q (by omega))⟩
    simpa only [List.range_zero, List.map_nil, GateCode.classicalRun_nil, Nat.add_zero,
      List.take_zero, List.all_nil] using hs1_2n
  | succ k ih =>
    obtain ⟨hprev, hlow, hhigh⟩ := ih (Nat.le_of_succ_le hk)
    set sk := GateCode.classicalRun
      ((List.range k).map fun i => (false, 2 * n + i + 1, [i, 2 * n + i])) s1
    have hsplit : ((List.range (k + 1)).map fun i => (false, 2 * n + i + 1, [i, 2 * n + i])) =
        ((List.range k).map fun i => (false, 2 * n + i + 1, [i, 2 * n + i])) ++
          [(false, 2 * n + k + 1, [k, 2 * n + k])] := by
      simp [List.range_succ]
    rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    have hstep (q : ℕ) :
        readBit (GateCode.classicalStep (false, 2 * n + k + 1, [k, 2 * n + k]) sk) q =
          if q = 2 * n + k + 1 ∧ 2 * n + k + 1 < W then
            readBit sk q ^^ (readBit sk k && readBit sk (2 * n + k))
          else readBit sk q := by
      rw [GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      by_cases hcond : q = 2 * n + k + 1 ∧ 2 * n + k + 1 < W
      · rw [decide_eq_true hcond, ite_eq_left hcond, Bool.true_and]
      · rw [decide_eq_false hcond, ite_eq_right hcond, Bool.false_and, Bool.xor_false]
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [← Nat.add_assoc, hstep, ite_eq_left ⟨rfl, by omega⟩, hhigh (2 * n + k + 1) (by omega),
        Bool.false_xor, hlow k (by omega), hprev, readBit_inputState (by omega) k]
      have hklt : k < x.length := by omega
      rw [List.take_succ_eq_append_getElem hklt, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
        id_eq, Bool.and_comm]
    · rw [hstep, ite_eq_right (by omega), hlow q hq]
    · rw [hstep, ite_eq_right (by omega), hhigh q (by omega)]

private theorem readBit_finishCheckCodes_zero (n : ℕ) (z : Fin (3 * n + 3) → Bool)
    (hz2 : readBit z (3 * n + 2) = false) :
    (GateCode.classicalRun (finishCheckCodes n) z) ⟨0, by omega⟩ =
      (readBit z (3 * n) && readBit z (3 * n + 1)) := by
  rw [finishCheckCodes, GateCode.classicalRun_cons]
  set y := GateCode.classicalStep (false, 3 * n + 2, [3 * n, 3 * n + 1]) z
  have hy : readBit y (3 * n + 2) = (readBit z (3 * n) && readBit z (3 * n + 1)) := by
    rw [GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, show 3 * n + 2 < 3 * n + 3 by omega,
      and_true, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hz2,
      Bool.false_xor]
  have hswap := GateCode.readBit_classicalRun_swapWireCodes (by omega : 0 ≠ 3 * n + 2)
    (by omega : 0 < 3 * n + 3) (by omega : 3 * n + 2 < 3 * n + 3) y
  rw [readBit_of_lt _ (by omega : 0 < 3 * n + 3)] at hswap
  exact hswap.trans hy

/-! ### Phase-kickback calculation on the embedded witness -/

private def singleEmb {W : ℕ} (k : Fin W) : Fin 1 ↪ Fin W :=
  ⟨![k], fun i j _ => Subsingleton.elim i j⟩

/-- Action of a single Hadamard gate on qubit `k` on an embedded state whose `k`-th wire is
disjoint from `e`. -/
theorem eval_hadamard_embedState {n W : ℕ} (e : Fin n ↪ Fin W) (k : Fin W)
    (hk : ∀ i, e i ≠ k) (s : Fin W → Bool) (hsk : s k = false) (ψ : Qubits n) :
    (Circuit.ofCodes W [(true, k.val, [])]).eval (embedState e s ψ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e s ψ +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e (Function.update s k true) ψ := by
  have hklt : k.val < W := k.isLt
  have hcode : Circuit.ofCodes W [(true, k.val, [])] =
      [⟨1, Gate.hadamard, singleEmb k⟩] := by
    simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, GateCode.toPlacedGate?,
      dite_eq_left hklt]
    rfl
  have hket (b : Bool) (z : Fin W → Bool) (hz : z k = b) :
      (Circuit.ofCodes W [(true, k.val, [])]).eval (ket z) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update z k false) +
        (if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update z k true) := by
    ext y
    rw [hcode, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ket_apply,
      PlacedGate.matrix_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, singleEmb k i = j) → y j = z j
    · rw [ite_eq_left hoff]
      have hyz : ∀ j ≠ k, y j = z j := fun j hj => hoff j fun ⟨i, hi⟩ => by
        rw [Subsingleton.elim i 0] at hi
        exact hj hi.symm
      cases hyk : y k
      · have hyf : y = Function.update z k false := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [hyk]
          · simp [Function.update_of_ne hjk, hyz j hjk]
        have hyt : y ≠ Function.update z k true := by
          intro h
          have := congrFun h k
          simp [hyk] at this
        rw [ite_eq_left hyf, ite_eq_right hyt, mul_one, mul_zero, add_zero]
        have hcomp_y : (y ∘ singleEmb k) 0 = false := hyk
        have hcomp_z : (z ∘ singleEmb k) 0 = b := hz
        rw [Gate.hadamard_apply, hcomp_y, hcomp_z]
        cases b <;> simp
      · have hyt : y = Function.update z k true := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [hyk]
          · simp [Function.update_of_ne hjk, hyz j hjk]
        have hyf : y ≠ Function.update z k false := by
          intro h
          have := congrFun h k
          simp [hyk] at this
        rw [ite_eq_right hyf, ite_eq_left hyt, mul_zero, mul_one, zero_add]
        have hcomp_y : (y ∘ singleEmb k) 0 = true := hyk
        have hcomp_z : (z ∘ singleEmb k) 0 = b := hz
        rw [Gate.hadamard_apply, hcomp_y, hcomp_z]
        cases b <;> simp
    · rw [ite_eq_right hoff]
      have hne1 : y ≠ Function.update z k false := by
        intro h
        apply hoff
        intro j hj
        have hjk : j ≠ k := fun h' => hj ⟨0, h'.symm⟩
        rw [h, Function.update_of_ne hjk]
      have hne2 : y ≠ Function.update z k true := by
        intro h
        apply hoff
        intro j hj
        have hjk : j ≠ k := fun h' => hj ⟨0, h'.symm⟩
        rw [h, Function.update_of_ne hjk]
      simp [hne1, hne2]
  simp only [embedState_eq_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hzk : glue e z s k = false := by rw [glue_of_not _ _ _ hk, hsk]
  have hupd_f : Function.update (glue e z s) k false = glue e z s :=
    Function.update_eq_self_iff.mpr hzk.symm
  have hupd_t : Function.update (glue e z s) k true = glue e z (Function.update s k true) := by
    funext j
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self, glue_of_not _ _ _ hk, Function.update_self]
    · rw [Function.update_of_ne hjk]
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj; rw [glue_apply_emb, glue_apply_emb]
      · push Not at hj
        rw [glue_of_not _ _ _ hj, glue_of_not _ _ _ hj, Function.update_of_ne hjk]
  rw [map_smul, hket false _ hzk, hupd_f, hupd_t]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_add, smul_comm (ψ.ofLp z)]

/-- Action of a single Hadamard gate on `|−⟩_k ⊗ |ψ⟩_e` produces `|1⟩_k ⊗ |ψ⟩_e`. -/
theorem eval_hadamard_minus_embedState {n W : ℕ} (e : Fin n ↪ Fin W) (k : Fin W)
    (hk : ∀ i, e i ≠ k) (s : Fin W → Bool) (hsk : s k = false) (ψ : Qubits n) :
    (Circuit.ofCodes W [(true, k.val, [])]).eval
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e s ψ -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e (Function.update s k true) ψ) =
      embedState e (Function.update s k true) ψ := by
  have hklt : k.val < W := k.isLt
  have hwf : GateCode.WellFormed W (true, k.val, []) := ⟨hklt, rfl⟩
  have h1 := eval_hadamard_embedState e k hk s hsk ψ
  have hminus :
      (Circuit.ofCodes W [(true, k.val, [])]).eval (embedState e (Function.update s k true) ψ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e s ψ -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState e (Function.update s k true) ψ := by
    have hinv : (Circuit.ofCodes W [(true, k.val, [])]).eval
        ((Circuit.ofCodes W [(true, k.val, [])]).eval (embedState e s ψ)) = embedState e s ψ := by
      have hrev := Circuit.eval_ofCodes_reverse (m := W) (gs := [(true, k.val, [])])
        (fun g hg => by rw [List.mem_singleton.mp hg]; exact hwf) (embedState e s ψ)
      rw [List.reverse_singleton] at hrev
      exact hrev
    rw [h1, map_add, map_smul, map_smul, h1] at hinv
    set a : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have ha_ne : a ≠ 0 := by
      simp only [a, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'
    have ha2 : a * a = (2 : ℂ)⁻¹ := by
      simp only [a]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    have hstep : a • (Circuit.ofCodes W [(true, k.val, [])]).eval
          (embedState e (Function.update s k true) ψ) =
        (1 - a * a) • embedState e s ψ - (a * a) • embedState e (Function.update s k true) ψ := by
      have hlin : (a * a) • embedState e s ψ + (a * a) • embedState e (Function.update s k true) ψ +
          a • (Circuit.ofCodes W [(true, k.val, [])]).eval
            (embedState e (Function.update s k true) ψ) = embedState e s ψ := by
        simpa only [smul_add, smul_smul, add_assoc] using hinv
      calc
        a • (Circuit.ofCodes W [(true, k.val, [])]).eval
              (embedState e (Function.update s k true) ψ)
          = embedState e s ψ - ((a * a) • embedState e s ψ +
              (a * a) • embedState e (Function.update s k true) ψ) :=
            eq_sub_of_add_eq' hlin
        _ = (1 - a * a) • embedState e s ψ -
              (a * a) • embedState e (Function.update s k true) ψ := by
            rw [sub_smul, one_smul, sub_add_eq_sub_sub]
    have h1sub : (1 : ℂ) - a * a = a * a := by rw [ha2]; ring
    rw [h1sub] at hstep
    have hmul := congrArg (a⁻¹ • ·) hstep
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ha_ne, one_smul,
      inv_mul_cancel_left₀ ha_ne] at hmul
    exact hmul
  rw [← hminus]
  simpa [List.reverse_singleton] using
    Circuit.eval_ofCodes_reverse (m := W) (gs := [(true, k.val, [])])
      (fun g hg => by rw [List.mem_singleton.mp hg]; exact hwf)
      (embedState e (Function.update s k true) ψ)

/-- Controlled `reflectGate ψ hψ` acts as identity when control bit is `false`, and negates `ψ`
when control bit is `true`. -/
private theorem eval_controlled_reflectGate_embedState {n W : ℕ} (e : Fin n ↪ Fin W) (k : Fin W)
    (hk : ∀ i, e i ≠ k) (A' : Fin (n + 1) ↪ Fin W) (h0 : A' 0 = k) (hsucc : ∀ i, A' i.succ = e i)
    (s : Fin W → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) (embedState e s ψ) =
      (if s k then (-1 : ℂ) else 1) • embedState e s ψ := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    embedState_apply]
  by_cases hy : AgreeOff e y s
  · rw [ite_eq_left hy]
    have hyk : y k = s k := hy k hk
    have hsum :
        ∑ z : Fin W → Bool,
          (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) y z *
            (embedState e s ψ).ofLp z =
        ∑ x' : Fin n → Bool,
          (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) y (glue e x' s) *
            ψ.ofLp x' := by
      have hzero : ∀ z : Fin W → Bool, ¬AgreeOff e z s →
          (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) y z *
            (embedState e s ψ).ofLp z = 0 := fun z hz => by
        rw [embedState_apply, ite_eq_right hz, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun z => AgreeOff e z s))
        (fun z _ hz => hzero z (by simpa only [mem_filter, mem_univ, true_and] using hz))]
      refine Finset.sum_bij (fun z _ => z ∘ e) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [mem_filter, mem_univ, true_and] at hz₁ hz₂
        funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun heq i
        · push Not at hj; exact (hz₁ j hj).trans (hz₂ j hj).symm
      · intro x' _
        exact ⟨glue e x' s, mem_filter.mpr ⟨mem_univ _, agreeOff_glue e x' s⟩, glue_comp e x' s⟩
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        have hglue : glue e (z ∘ e) s = z := by
          funext j
          by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj; rw [glue_apply_emb, Function.comp_apply]
          · push Not at hj; rw [glue_of_not _ _ _ hj, hz j hj]
        rw [embedState_apply, ite_eq_left hz, hglue]
    rw [hsum]
    have hoff (x' : Fin n → Bool) :
        ∀ j, (¬∃ i, A' i = j) → y j = glue e x' s j := fun j hj => by
      have hje : ∀ i, e i ≠ j := fun i hi => hj ⟨i.succ, (hsucc i).trans hi⟩
      rw [hy j hje, glue_of_not _ _ _ hje]
    have hzk (x' : Fin n → Bool) : (glue e x' s ∘ A') 0 = s k := by
      simp only [Function.comp_apply, h0, glue_of_not _ _ _ hk]
    have hyk' : (y ∘ A') 0 = s k := by simp only [Function.comp_apply, h0, hyk]
    cases hsk : s k
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (y ∘ e)]
      · rw [place_apply, ite_eq_left (hoff _), Gate.controlledGate_apply, hyk', hzk, hsk]
        have hcomp : y ∘ A' = glue e (y ∘ e) s ∘ A' := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Function.comp_apply, h0, hyk, glue_of_not _ _ _ hk]
          · simp only [Function.comp_apply, hsucc, glue_apply_emb]
        simp [hcomp]
      · intro x' _ hx'
        rw [place_apply, ite_eq_left (hoff x'), Gate.controlledGate_apply, hyk', hzk, hsk]
        have hne : y ∘ A' ≠ glue e x' s ∘ A' := by
          intro h
          apply hx'
          funext i
          have := congrFun h i.succ
          simp only [Function.comp_apply, hsucc, glue_apply_emb] at this
          exact this.symm
        simp [hne]
      · intro hm; exact absurd (mem_univ _) hm
    · simp only [↓reduceIte, neg_one_mul]
      have hterm (x' : Fin n → Bool) :
          (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) y (glue e x' s) *
            ψ.ofLp x' =
          (reflectGate ψ hψ : Matrix _ _ ℂ) (y ∘ e) x' * ψ.ofLp x' := by
        rw [place_apply, ite_eq_left (hoff x'), Gate.controlledGate_apply, hyk', hzk, hsk]
        have hty : Fin.tail (y ∘ A') = y ∘ e := by
          funext i; simp only [Fin.tail, Function.comp_apply, hsucc]
        have htz : Fin.tail (glue e x' s ∘ A') = x' := by
          funext i; simp only [Fin.tail, Function.comp_apply, hsucc, glue_apply_emb]
        simp [hty, htz]
      simp_rw [hterm]
      have hself := congrArg (fun v : Qubits n => v.ofLp (y ∘ e))
        (unitaryEquiv_reflectGate_self ψ hψ)
      simpa only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_neg, Pi.neg_apply] using hself
  · rw [ite_eq_right hy, mul_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : AgreeOff e z s
    · rw [place_apply]
      split_ifs with hoff
      · rw [Gate.controlledGate_apply]
        have hyk_ne : y k ≠ s k := by
          intro hyk
          apply hy
          intro j hje
          by_cases hjk : j = k
          · exact hjk ▸ hyk
          · have hjA' : ¬∃ i, A' i = j := by
              rintro ⟨i, hi⟩
              refine Fin.cases (fun h0j => hjk (h0.symm.trans h0j).symm)
                (fun r hr => hje r ((hsucc r).symm.trans hr)) i hi
            exact (hoff j hjA').trans (hz j hje)
        have hzk : z k = s k := hz k hk
        have h0ne : (y ∘ A') 0 ≠ (z ∘ A') 0 := by
          simp only [Function.comp_apply, h0, hzk]
          exact hyk_ne
        rw [ite_eq_left h0ne, zero_mul]
      · rw [zero_mul]
    · rw [embedState_apply, ite_eq_right hz, mul_zero]

/-! ### Exact completeness `1` and soundness `0` of `markedStateVerifier` -/

private theorem markedStateVerifier_witnessLength_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (markedStateVerifier.description ℓ).witnessLength = ℓ := by
  change (markedVerifierDesc ℓ).witnessLength = ℓ
  unfold markedVerifierDesc
  rw [ite_eq_right (by omega)]

private theorem markedStateVerifier_acceptProb_eq_of_pos (U : UnitaryOracle)
    (x : List Bool) (hx : 1 ≤ x.length)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    let n := x.length
    let W := 3 * n + 3
    let ψ : Qubits n :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength_pos hx))
    markedStateVerifier.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) ψ))
        (accepting W) := by
  intro n W ψ
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState UniformUnitaryOracleVerifierFamily.witnessQubits
  have hne : x.length ≠ 0 := by omega
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription)
        (hD : D = { width := W, witnessLength := n, instructions := markedVerifierInstructions n })
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength)
        (hw' : ∀ z : Fin n → Bool, ψ.ofLp z = w'.ofLp (z ∘ Fin.cast (by rw [hD]))),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
            (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) ψ))
          (accepting W) := by
    intro D hD hwf w' hw'
    subst hD
    have hweq : w' = ψ := by
      ext z
      exact (hw' z).symm
    rw [hweq]
  exact haux (markedStateVerifier.description x.length)
    (by change markedVerifierDesc x.length = _; unfold markedVerifierDesc; rw [ite_eq_right hne])
    (markedStateVerifier.wellFormed x.length) w (fun _ => rfl)

/-- Exact completeness `= 1`: on `x = List.replicate n true` (`1 ≤ n`), if `U n = reflectGate ψ hψ`,
then `markedStateVerifier` accepts the quantum witness `ψ` with probability `1`. -/
theorem markedStateVerifier_acceptProb_yes {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (hUn : U n = reflectGate ψ hψ) :
    ∃ w : Qubits (markedStateVerifier.description (List.replicate n true).length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb U (List.replicate n true) w = 1 := by
  have hlen : (List.replicate n true).length = n := List.length_replicate
  have hlen1 : 1 ≤ (List.replicate n true).length := hlen.symm ▸ hn
  have hwlen : (markedStateVerifier.description (List.replicate n true).length).witnessLength = n :=
    (markedStateVerifier_witnessLength_pos hlen1).trans hlen
  let w : Qubits (markedStateVerifier.description (List.replicate n true).length).witnessLength :=
    WithLp.toLp 2 (fun z => ψ.ofLp (z ∘ Fin.cast hwlen.symm))
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv
        (Equiv.arrowCongr (Fin.castOrderIso hwlen).toEquiv (Equiv.refl Bool))
        (fun z => ‖w.ofLp z‖ ^ 2)
        (fun z => ‖ψ.ofLp z‖ ^ 2)
        (fun z => rfl)
    nlinarith [norm_nonneg w, hψ]
  refine ⟨w, hw_norm, ?_⟩
  rw [markedStateVerifier_acceptProb_eq_of_pos U (List.replicate n true) hlen1 w]
  have htransport :
      ∀ (m : ℕ) (hm : m = n) (x : List Bool) (hx : x.length = m) (hx1 : 1 ≤ x.length)
        (φ : Qubits m)
        (hφ : ∀ z : Fin m → Bool, φ.ofLp z = ψ.ofLp (z ∘ Fin.cast hm.symm)),
      measureProb
        ((UnitaryOracleCircuit.toCircuit (3 * m + 3) U (markedVerifierInstructions m)).eval
          (embedState (blockEmb m (by omega : m + m ≤ 3 * m + 3)) (inputState (3 * m + 3) x) φ))
        (accepting (3 * m + 3)) =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (3 * n + 3) U (markedVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + n ≤ 3 * n + 3)) (inputState (3 * n + 3) x) ψ))
        (accepting (3 * n + 3)) := by
    intro m hm x hx hx1 φ hφ
    subst hm
    have hφeq : φ = ψ := by ext z; exact hφ z
    rw [hφeq]
  rw [htransport (List.replicate n true).length hlen (List.replicate n true) rfl hlen1 _
    (fun z => by
      change ψ.ofLp ((z ∘ Fin.cast _) ∘ Fin.cast hwlen.symm) = ψ.ofLp (z ∘ Fin.cast hlen.symm)
      exact congrArg ψ.ofLp rfl)]
  let x := List.replicate n true
  let W := 3 * n + 3
  set e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
  set k : Fin W := ⟨3 * n + 1, by omega⟩
  set s₁ := GateCode.classicalRun (checkAllTrueCodes n) (inputState W x)
  obtain ⟨h3n, h3n1, h3n2, _⟩ := classicalRun_checkAllTrueCodes n x hlen
  have hall_true : x.all id = true := by simp [x]
  rw [hall_true] at h3n
  have hprefix_ht : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ≠ g.2.1 := by
    intro g hg i
    simp only [e, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · dsimp only; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj; dsimp only; omega
  have hprefix_hc : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ∉ g.2.2 := by
    intro g hg i
    simp only [e, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hstep1 :
      (Circuit.ofCodes W (checkAllTrueCodes n)).eval (embedState e (inputState W x) ψ) =
        embedState e s₁ ψ :=
    Circuit.eval_ofCodes_embedState (isClassical_checkAllTrueCodes n) e e
      (inputState W x) s₁ (fun z => GateCode.classicalRun_glue e hprefix_ht hprefix_hc z _) ψ
  have hk_disj : ∀ i : Fin n, e i ≠ k := fun i hi => by
    have := congrArg Fin.val hi
    simp only [e, blockEmb_apply_val, k] at this
    omega
  have hs₁k : s₁ k = false := by
    rwa [← readBit_of_lt s₁ (by omega : 3 * n + 1 < W)]
  have hqwf := witnessWireList_wellFormed n
  have hstep2_H1 := eval_hadamard_embedState e k hk_disj s₁ hs₁k ψ
  have hwl : (witnessWireList n).length = n := by simp [witnessWireList]
  set A' : Fin (n + 1) ↪ Fin W :=
    (Fin.castOrderIso (by simp [witnessWireList])).symm.toEmbedding.trans
      (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
  have hA'0 : A' 0 = k := Fin.ext rfl
  have hA'succ : ∀ i : Fin n, A' i.succ = e i := fun i => Fin.ext (by
    simp only [A', Function.Embedding.trans_apply, e, blockEmb_apply_val]
    change ((3 * n + 1) :: witnessWireList n)[i.val + 1]'(by simp [witnessWireList]) = i.val + n
    simp [witnessWireList])
  have hq_eval (φ : Qubits W) :
      (UnitaryOracleCircuit.toCircuit W U
        [.query ⟨false, some (3 * n + 1), witnessWireList n⟩]).eval φ =
        unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ := by
    rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
    simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, PlacedGate.eval,
      PlacedGate.matrix]
    have haux : ∀ (m : ℕ) (hm : m = n) (B : Fin (m + 1) ↪ Fin W)
        (hB : B = (Fin.castOrderIso (congrArg (· + 1) hm)).toEmbedding.trans A'),
        unitaryEquiv (place B (Gate.controlledGate (U m))) φ =
          unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ := by
      intro m hm B hB
      subst hm; subst hB
      rw [hUn]
      congr 2
    exact haux (witnessWireList n).length hwl
      (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
      (by ext i; simp [A'])
  have hstep2_Q1 := eval_controlled_reflectGate_embedState e k hk_disj A' hA'0 hA'succ s₁ ψ hψ
  have hstep2_Q2 := eval_controlled_reflectGate_embedState e k hk_disj A' hA'0 hA'succ
    (Function.update s₁ k true) ψ hψ
  rw [hs₁k, ite_eq_right Bool.false_ne_true, one_smul] at hstep2_Q1
  rw [Function.update_self, ite_eq_left rfl, neg_one_smul] at hstep2_Q2
  have hstep2_H2 := eval_hadamard_minus_embedState e k hk_disj s₁ hs₁k ψ
  have hstep2 :
      (UnitaryOracleCircuit.toCircuit W U
        [ .gate (false, (true, 3 * n + 1, [])),
          .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
          .gate (false, (true, 3 * n + 1, [])) ]).eval (embedState e s₁ ψ) =
        embedState e (Function.update s₁ k true) ψ := by
    have hsplit :
        ([ .gate (false, (true, 3 * n + 1, [])),
           .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
           .gate (false, (true, 3 * n + 1, [])) ] : UnitaryOracleCircuit) =
        ([.gate (false, (true, 3 * n + 1, []))] ++
          [.query ⟨false, some (3 * n + 1), witnessWireList n⟩]) ++
          [.gate (false, (true, 3 * n + 1, []))] := rfl
    rw [hsplit, UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
      Circuit.eval_append, Circuit.eval_append]
    have hH : UnitaryOracleCircuit.toCircuit W U [.gate (false, (true, 3 * n + 1, []))] =
        Circuit.ofCodes W [(true, 3 * n + 1, [])] :=
      UnitaryOracleCircuit.toCircuit_map_gateCode W U [(true, 3 * n + 1, [])]
    rw [hH, hstep2_H1, hq_eval, map_add, map_smul, map_smul, hstep2_Q1, hstep2_Q2, smul_neg,
      ← sub_eq_add_neg]
    exact hstep2_H2
  have hfull :
      (UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
          (embedState e (inputState W x) ψ) =
        (Circuit.ofCodes W (finishCheckCodes n)).eval
          (embedState e (Function.update s₁ k true) ψ) := by
    unfold markedVerifierInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
      Circuit.eval_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode, UnitaryOracleCircuit.toCircuit_map_gateCode,
      hstep1, hstep2]
  rw [hfull]
  set final := (Circuit.ofCodes W (finishCheckCodes n)).eval
    (embedState e (Function.update s₁ k true) ψ)
  have hnorm_final : ‖final‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ]
  have hvanish : ∀ y ∈ (accepting W)ᶜ, final.ofLp y = 0 := by
    intro y hy
    rw [Finset.mem_compl, mem_accepting (by omega : 0 < W)] at hy
    have hy0 : y ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hy
    rw [show final = ∑ z : Fin n → Bool, ψ.ofLp z •
        ket (GateCode.classicalRun (finishCheckCodes n)
          (glue e z (Function.update s₁ k true))) by
      dsimp only [final, W]
      rw [embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_finishCheckCodes n)]]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hbit0 :
        GateCode.classicalRun (finishCheckCodes n) (glue e z (Function.update s₁ k true))
          ⟨0, by omega⟩ = true := by
      have hz2 : readBit (glue e z (Function.update s₁ k true)) (3 * n + 2) = false := by
        rw [readBit_of_lt _ (by omega : 3 * n + 2 < W),
          glue_of_not _ _ _ (fun i hi => by
            have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [k] at this)]
        rwa [← readBit_of_lt s₁ (by omega : 3 * n + 2 < W)]
      rw [readBit_finishCheckCodes_zero n _ hz2]
      have hb3n : readBit (glue e z (Function.update s₁ k true)) (3 * n) = true := by
        rw [readBit_of_lt _ (by omega : 3 * n < W),
          glue_of_not _ _ _ (fun i hi => by
            have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [k] at this)]
        rwa [← readBit_of_lt s₁ (by omega : 3 * n < W)]
      have hb3n1 : readBit (glue e z (Function.update s₁ k true)) (3 * n + 1) = true := by
        rw [readBit_of_lt _ (by omega : 3 * n + 1 < W),
          glue_of_not _ _ _ hk_disj, Function.update_self]
      rw [hb3n, hb3n1]; rfl
    have hne_y : y ≠ GateCode.classicalRun (finishCheckCodes n)
        (glue e z (Function.update s₁ k true)) := by
      intro heq
      rw [heq, hbit0] at hy0
      cases hy0
    rw [ite_eq_right hne_y, mul_zero]
  have hcompl0 : measureProb final (accepting W)ᶜ = 0 := by
    unfold measureProb
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hvanish y hy, norm_zero, zero_pow two_ne_zero]
  have htot := measureProb_compl final (accepting W)
  rw [hnorm_final, one_pow, hcompl0] at htot
  linarith

/-- Exact soundness `= 0` when `U n = 1` (for any input of length `n ≥ 1` and any witness `w`). -/
theorem markedStateVerifier_acceptProb_no_of_one {U : UnitaryOracle} (x : List Bool)
    (hx : 1 ≤ x.length) (hUn : U x.length = 1)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  rw [markedStateVerifier_acceptProb_eq_of_pos U x hx w]
  let n := x.length
  let W := 3 * n + 3
  let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
  let ψ : Qubits n :=
    WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength_pos hx))
  set s₁ := GateCode.classicalRun (checkAllTrueCodes n) (inputState W x)
  obtain ⟨_, h3n1, h3n2, _⟩ := classicalRun_checkAllTrueCodes n x rfl
  have hprefix_ht : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ≠ g.2.1 := by
    intro g hg i
    simp only [e, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · dsimp only; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj; dsimp only; omega
  have hprefix_hc : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ∉ g.2.2 := by
    intro g hg i
    simp only [e, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hstep1 :
      (Circuit.ofCodes W (checkAllTrueCodes n)).eval (embedState e (inputState W x) ψ) =
        embedState e s₁ ψ :=
    Circuit.eval_ofCodes_embedState (isClassical_checkAllTrueCodes n) e e
      (inputState W x) s₁ (fun z => GateCode.classicalRun_glue e hprefix_ht hprefix_hc z _) ψ
  have hqwf := witnessWireList_wellFormed n
  have hq_id (φ : Qubits W) :
      (UnitaryOracleCircuit.toCircuit W U
        [.query ⟨false, some (3 * n + 1), witnessWireList n⟩]).eval φ = φ := by
    rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
    simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, PlacedGate.eval,
      PlacedGate.matrix]
    have hwl : (witnessWireList n).length = n := by simp [witnessWireList]
    have haux : ∀ (m : ℕ) (hm : m = n) (B : Fin (m + 1) ↪ Fin W),
        unitaryEquiv (place B (Gate.controlledGate (U m))) φ = φ := by
      intro m hm B
      subst hm
      rw [hUn, Gate.controlledGate_one, map_one, unitaryEquiv_one]
    exact haux (witnessWireList n).length hwl (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
  have hstep2 :
      (UnitaryOracleCircuit.toCircuit W U
        [ .gate (false, (true, 3 * n + 1, [])),
          .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
          .gate (false, (true, 3 * n + 1, [])) ]).eval (embedState e s₁ ψ) =
        embedState e s₁ ψ := by
    have hsplit :
        ([ .gate (false, (true, 3 * n + 1, [])),
           .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
           .gate (false, (true, 3 * n + 1, [])) ] : UnitaryOracleCircuit) =
        ([.gate (false, (true, 3 * n + 1, []))] ++
          [.query ⟨false, some (3 * n + 1), witnessWireList n⟩]) ++
          [.gate (false, (true, 3 * n + 1, []))] := rfl
    rw [hsplit, UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
      Circuit.eval_append, Circuit.eval_append]
    have hH : UnitaryOracleCircuit.toCircuit W U [.gate (false, (true, 3 * n + 1, []))] =
        Circuit.ofCodes W [(true, 3 * n + 1, [])] :=
      UnitaryOracleCircuit.toCircuit_map_gateCode W U [(true, 3 * n + 1, [])]
    rw [hH, hq_id]
    simpa [List.reverse_singleton] using
      Circuit.eval_ofCodes_reverse (m := W) (gs := [(true, 3 * n + 1, [])])
        (fun _ hg => (List.mem_singleton.mp hg) ▸ ⟨by omega, rfl⟩) (embedState e s₁ ψ)
  have hfull :
      (UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
          (embedState e (inputState W x) ψ) =
        (Circuit.ofCodes W (finishCheckCodes n)).eval (embedState e s₁ ψ) := by
    unfold markedVerifierInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
      Circuit.eval_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode, UnitaryOracleCircuit.toCircuit_map_gateCode,
      hstep1, hstep2]
  rw [hfull]
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [mem_accepting (by omega : 0 < W)] at hy
  have hvanish :
      ((Circuit.ofCodes W (finishCheckCodes n)).eval (embedState e s₁ ψ)).ofLp y = 0 := by
    rw [show (Circuit.ofCodes W (finishCheckCodes n)).eval (embedState e s₁ ψ) =
        ∑ z : Fin n → Bool,
          ψ.ofLp z • ket (GateCode.classicalRun (finishCheckCodes n) (glue e z s₁)) by
      dsimp only [W]
      rw [embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_finishCheckCodes n)]]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hz2 : readBit (glue e z s₁) (3 * n + 2) = false := by
      rw [readBit_of_lt _ (by omega : 3 * n + 2 < W),
        glue_of_not _ _ _ (fun i hi => by
          have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega)]
      rwa [← readBit_of_lt s₁ (by omega : 3 * n + 2 < W)]
    have hb3n1 : readBit (glue e z s₁) (3 * n + 1) = false := by
      rw [readBit_of_lt _ (by omega : 3 * n + 1 < W),
        glue_of_not _ _ _ (fun i hi => by
          have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega)]
      rwa [← readBit_of_lt s₁ (by omega : 3 * n + 1 < W)]
    have hbit0 :
        GateCode.classicalRun (finishCheckCodes n) (glue e z s₁) ⟨0, by omega⟩ = false := by
      rw [readBit_finishCheckCodes_zero n _ hz2, hb3n1, Bool.and_false]
    have hne_y : y ≠ GateCode.classicalRun (finishCheckCodes n) (glue e z s₁) := by
      intro heq; rw [heq, hbit0] at hy; cases hy
    rw [ite_eq_right hne_y, mul_zero]
  rw [hvanish, norm_zero, zero_pow two_ne_zero]

/-- Exact soundness `= 0` whenever `x` is not of the form `List.replicate n true` (`n ≥ 1`):
works for ANY unitary oracle `U` and ANY witness state `w`. -/
theorem markedStateVerifier_acceptProb_no_of_not_all_true (U : UnitaryOracle) (x : List Bool)
    (hx : x = [] ∨ x.all id = false)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  rcases hx with rfl | hall
  · unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
      UniformUnitaryOracleVerifierFamily.initialState
      UniformUnitaryOracleVerifierFamily.witnessQubits
    change measureProb
      ((UnitaryOracleCircuit.toCircuit 1 U []).eval
        (embedState (blockEmb 0 (by omega : 0 + 0 ≤ 1)) (inputState 1 [])
          (WithLp.toLp 2 fun z => w.ofLp z)))
      (accepting 1) = 0
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]
    unfold measureProb
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [mem_accepting Nat.one_pos] at hy
    have hnot : ¬AgreeOff (blockEmb 0 (by omega : 0 + 0 ≤ 1)) y (inputState 1 []) := by
      intro hagree
      have h0 := hagree ⟨0, Nat.one_pos⟩ (fun i => Fin.elim0 i)
      rw [hy] at h0
      simp [inputState] at h0
    rw [embedState_apply, ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
  · by_cases hx0 : x.length = 0
    · have hnil : x = [] := List.eq_nil_of_length_eq_zero hx0
      subst hnil
      simp at hall
    · have hx1 : 1 ≤ x.length := by omega
      rw [markedStateVerifier_acceptProb_eq_of_pos U x hx1 w]
      let n := x.length
      let W := 3 * n + 3
      let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
      let ψ : Qubits n :=
        WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength_pos hx1))
      set s₁ := GateCode.classicalRun (checkAllTrueCodes n) (inputState W x)
      obtain ⟨h3n, _, h3n2, _⟩ := classicalRun_checkAllTrueCodes n x rfl
      rw [hall] at h3n
      have hprefix_ht : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ≠ g.2.1 := by
        intro g hg i
        simp only [e, blockEmb_apply_val]
        rcases List.mem_cons.mp hg with rfl | hg
        · dsimp only; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj; dsimp only; omega
      have hprefix_hc : ∀ g ∈ checkAllTrueCodes n, ∀ i : Fin n, (e i : ℕ) ∉ g.2.2 := by
        intro g hg i
        simp only [e, blockEmb_apply_val]
        rcases List.mem_cons.mp hg with rfl | hg
        · simp
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
      have hstep1 :
          (Circuit.ofCodes W (checkAllTrueCodes n)).eval (embedState e (inputState W x) ψ) =
            embedState e s₁ ψ :=
        Circuit.eval_ofCodes_embedState (isClassical_checkAllTrueCodes n) e e
          (inputState W x) s₁ (fun z => GateCode.classicalRun_glue e hprefix_ht hprefix_hc z _) ψ
      set midC := UnitaryOracleCircuit.toCircuit W U
        [ .gate (false, (true, 3 * n + 1, [])),
          .query ⟨false, some (3 * n + 1), witnessWireList n⟩,
          .gate (false, (true, 3 * n + 1, [])) ]
      have hmid_avoid : ∀ q : Fin W, (q.val = 3 * n ∨ q.val = 3 * n + 2) →
          ∀ pg ∈ midC, ∀ i : Fin pg.arity, pg.wires i ≠ q := by
        intro q hq pg hpg i hi
        have hqwf : (UnitaryOracleQueryCode.mk false (some (3 * n + 1))
            (witnessWireList n)).WellFormed W := witnessWireList_wellFormed n
        have hHwf : (3 * n + 1 : ℕ) < W := by omega
        have hmid_eq : midC =
            [ ⟨1, Gate.hadamard, singleEmb ⟨3 * n + 1, hHwf⟩⟩,
              (UnitaryOracleQueryCode.mk false (some (3 * n + 1)) (witnessWireList n)).toPlacedGate
                U hqwf,
              ⟨1, Gate.hadamard, singleEmb ⟨3 * n + 1, hHwf⟩⟩ ] := by
          simp only [midC, UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
            UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?,
            GateCode.toPlacedGate?, hHwf, hqwf, ↓reduceDIte]
          rfl
        rw [hmid_eq] at hpg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
        rcases hpg with rfl | rfl | rfl
        · have hv := congrArg Fin.val hi
          rw [Subsingleton.elim i 0] at hv
          change 3 * n + 1 = q.val at hv
          omega
        · simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false] at hi
          have hv := congrArg Fin.val hi
          simp only [UnitaryOracleQueryCode.controlledEmb] at hv
          have hmem : q.val ∈ (3 * n + 1) :: witnessWireList n := hv ▸ List.getElem_mem i.isLt
          rcases List.mem_cons.mp hmem with h1 | h2
          · omega
          · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h2
            rw [List.mem_range] at hj
            omega
        · have hv := congrArg Fin.val hi
          rw [Subsingleton.elim i 0] at hv
          change 3 * n + 1 = q.val at hv
          omega
      have hmid_zero (z : Fin W → Bool)
          (hz : z ⟨3 * n, by omega⟩ = true ∨ z ⟨3 * n + 2, by omega⟩ = true) :
          (midC.eval (embedState e s₁ ψ)).ofLp z = 0 := by
        rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun z' _ => ?_
        by_cases hz' : AgreeOff e z' s₁
        · have hz'3n : z' ⟨3 * n, by omega⟩ = false := by
            rw [hz' ⟨3 * n, by omega⟩ (fun i hi => by
              have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega)]
            rwa [← readBit_of_lt s₁ (by omega : 3 * n < W)]
          have hz'3n2 : z' ⟨3 * n + 2, by omega⟩ = false := by
            rw [hz' ⟨3 * n + 2, by omega⟩ (fun i hi => by
              have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val] at this; omega)]
            rwa [← readBit_of_lt s₁ (by omega : 3 * n + 2 < W)]
          rcases hz with h1 | h2
          · rw [Circuit.matrix_eq_zero_of_ne (hmid_avoid ⟨3 * n, by omega⟩ (Or.inl rfl))
              (by rw [h1, hz'3n]; decide), zero_mul]
          · rw [Circuit.matrix_eq_zero_of_ne (hmid_avoid ⟨3 * n + 2, by omega⟩ (Or.inr rfl))
              (by rw [h2, hz'3n2]; decide), zero_mul]
        · rw [embedState_apply, ite_eq_right hz', mul_zero]
      have hfull :
          (UnitaryOracleCircuit.toCircuit W U (markedVerifierInstructions n)).eval
              (embedState e (inputState W x) ψ) =
            (Circuit.ofCodes W (finishCheckCodes n)).eval (midC.eval (embedState e s₁ ψ)) := by
        unfold markedVerifierInstructions
        rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
          Circuit.eval_append, Circuit.eval_append,
          UnitaryOracleCircuit.toCircuit_map_gateCode, UnitaryOracleCircuit.toCircuit_map_gateCode,
          hstep1]
      rw [hfull]
      unfold measureProb
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [mem_accepting (by omega : 0 < W)] at hy
      set midState := midC.eval (embedState e s₁ ψ)
      have hvanish : ((Circuit.ofCodes W (finishCheckCodes n)).eval midState).ofLp y = 0 := by
        rw [show (Circuit.ofCodes W (finishCheckCodes n)).eval midState =
            ∑ z : Fin W → Bool, midState.ofLp z •
              ket (GateCode.classicalRun (finishCheckCodes n) z) by
          dsimp only [W]
          conv_lhs => rw [← sum_smul_ket midState]
          rw [map_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_finishCheckCodes n)]]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
        by_cases hz : z ⟨3 * n, by omega⟩ = true ∨ z ⟨3 * n + 2, by omega⟩ = true
        · rw [hmid_zero z hz, zero_mul]
        · push Not at hz
          have hz3n : readBit z (3 * n) = false := by
            rw [readBit_of_lt _ (by omega : 3 * n < W)]
            exact Bool.eq_false_iff.mpr hz.1
          have hz3n2 : readBit z (3 * n + 2) = false := by
            rw [readBit_of_lt _ (by omega : 3 * n + 2 < W)]
            exact Bool.eq_false_iff.mpr hz.2
          have hbit0 : GateCode.classicalRun (finishCheckCodes n) z ⟨0, by omega⟩ = false := by
            rw [readBit_finishCheckCodes_zero n z hz3n2, hz3n, Bool.false_and]
          have hne_y : y ≠ GateCode.classicalRun (finishCheckCodes n) z := by
            intro heq; rw [heq, hbit0] at hy; cases hy
          rw [ite_eq_right hne_y, mul_zero]
      rw [hvanish, norm_zero, zero_pow two_ne_zero]

/-- Exact soundness `= 0` of `markedStateVerifier` on every non-member `x ∉ unitaryMarkedLanguage U`
and arbitrary witness `w`. -/
theorem markedStateVerifier_acceptProb_no_of_not_mem {U : UnitaryOracle} {x : List Bool}
    (hx : x ∉ unitaryMarkedLanguage U)
    (w : Qubits (markedStateVerifier.description x.length).witnessLength) :
    markedStateVerifier.acceptProb U x w = 0 := by
  by_cases hall : x = [] ∨ x.all id = false
  · exact markedStateVerifier_acceptProb_no_of_not_all_true U x hall w
  · push Not at hall
    have hlen_pos : 1 ≤ x.length := by
      cases x with
      | nil => exact absurd rfl hall.1
      | cons _ _ => simp
    have htrue : x.all id = true := Bool.eq_true_of_not_eq_false hall.2
    have hrep : x = List.replicate x.length true := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_replicate]
      exact List.all_eq_true.mp htrue x[i] (List.getElem_mem hi)
    have hUn : U x.length = 1 := by
      by_contra hne
      exact hx ⟨x.length, hlen_pos, hrep, hne⟩
    exact markedStateVerifier_acceptProb_no_of_one x hlen_pos hUn w

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- **1-Query `QMA^U` Upper Bound** [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3:
for every reflection oracle `U` (`IsReflectionOracle U`), `unitaryMarkedLanguage U` lies in
`QMAWithUnitaryOracle U encBits`, verified by `markedStateVerifier` with exact completeness `1`
and exact soundness `0`. -/
theorem unitaryMarkedLanguage_mem_QMAWithUnitaryOracle {U : UnitaryOracle}
    (hU : IsReflectionOracle U) :
    unitaryMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits := by
  refine ⟨markedStateVerifier, fun x => ⟨fun hx => ?_, fun hx w _ => ?_⟩⟩
  · obtain ⟨n, hn, rfl, hne⟩ := hx
    rcases hU n with h1 | ⟨ψ, hψ, hrefl⟩
    · exact absurd h1 hne
    · obtain ⟨w, hw, hacc⟩ := markedStateVerifier_acceptProb_yes hn hψ hrefl
      refine ⟨w, hw, ?_⟩
      change 2 / 3 ≤ markedStateVerifier.acceptProb U (List.replicate n true) w
      rw [hacc]
      norm_num
  · change markedStateVerifier.acceptProb U x w ≤ 1 / 3
    rw [markedStateVerifier_acceptProb_no_of_not_mem hx w]
    norm_num

end Cslib.Complexity
