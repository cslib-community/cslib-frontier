/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.NumberTheory.Divisors
import CslibFrontier.Algorithms.Quantum.KitaevRepeat
import CslibFrontier.Algorithms.Quantum.ShorSelect
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Shor's algorithm

**Shor's theorem**: a polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates factors integers with bounded error
(`Cslib.Quantum.exists_uniformCircuitFamily_factor`). On the binary numeral `x` (least
significant bit first) of a composite number `N`, the circuit leaves a divisor of `N` other than
`1` and `N` on the qubits `0, …, |x| - 1` with probability at least `2 / 3`.

The circuit for inputs of length `n` works on the register

`x | block 0 | … | block (k - 1) | n output qubits | Bennett ancillas | encoding qubit`

with `k = 24 n` blocks of `W + n` qubits. It runs in five stages.

1. **Preparation**: CNOT and NOT gates start every block on `|0…0⟩|N⟩|0…0⟩|1⟩`.
2. **Order finding**: in every block, order finding with a random base from Hadamard gates
   (`Cslib.Quantum.exists_kitaevRepeat_factor`, with `m = 2 n` and `K = 800 (n + 3)`) finds a
   divisor of `N` other than `1` and `N` with probability at least `1 / (12 n)` when `N` is not
   a prime power. Some block of the `24 n` succeeds with probability at least
   `1 - e ^ (-2) ≥ 2 / 3`.
3. **Selection**: Bennett's reversible simulation (`Cslib.Quantum.exists_reversibleXorFamily_param`)
   of the polynomial-time selection `Cslib.Quantum.shorOutput` writes `x ⊕ d` on the output qubits.
   Here `d` is the first divisor among the integer roots of `N` and the candidates of all blocks.
   The roots find a factor of every prime power that is not prime.
4. **Output**: CNOT gates add the output qubits onto the input, which leaves `d` there.
5. **Real encoding**: the phase gates `S` and `Λ(S)` of order finding become Hadamard, CNOT and
   Toffoli gates on one more qubit (`Cslib.Quantum.UniformPhaseCircuitFamily.realify`).

The proof follows the stages. Repeated order finding changes only its blocks
(`Cslib.Quantum.run_repeatCodes_apply_eq_zero`). So every outcome in its support still holds `x`
and zero output qubits, and the classical post-processing maps it to the selected divisor.

**Scope.** Step 5e of the Shor plan (issue 20506): factoring as a search problem, with an explicit
input encoding and success probability, and with no gate-approximation cost. The `BQP` decision
version and discrete logarithms are follow-ups.

## Main results

* `Cslib.Quantum.exists_uniformPhaseCircuitFamily_factor`: Shor's theorem with the phase gates
  `S` and `Λ(S)`.
* `Cslib.Quantum.exists_uniformCircuitFamily_factor`: Shor's theorem.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-! ### The layout of Kitaev's control qubits -/

private theorem kitaevLayout_symm_apply (m K : ℕ) (j : Fin (m * 2 * K)) :
    (kitaevLayout m K).symm j =
      ((⟨j / K / 2, by
          have := j.isLt
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp at this
          · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
            nlinarith⟩, decide (j / K % 2 = 1)),
        ⟨j % K, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · have := j.isLt
            simp at this
          · exact hK)⟩) := by
  rw [Equiv.symm_apply_eq]
  ext
  simp only [kitaevLayout, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    finProdFinEquiv_apply_val]
  have h2 : ((finTwoEquiv.symm (decide (j / K % 2 = 1)) : Fin 2) : ℕ) = j / K % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (j / K) with h | h <;> simp [h] <;> rfl
  rw [h2]
  have := Nat.div_add_mod (j / K) 2
  have := Nat.div_add_mod (j : ℕ) K
  nlinarith

private theorem kitaevExps_eq (m K : ℕ) :
    kitaevExps m K = (List.range (m * 2 * K)).map fun j => 2 ^ (j / K / 2) := by
  refine List.ext_getElem (by simp [kitaevExps]) fun i _ _ => ?_
  simp [kitaevExps, kitaevExp, kitaevLayout_symm_apply]

private theorem kitaevMask_eq (m K : ℕ) :
    kitaevMask m K = (List.range (m * 2 * K)).map fun j => decide (j / K % 2 = 1) := by
  refine List.ext_getElem (by simp [kitaevMask]) fun i _ _ => ?_
  simp [kitaevMask, kitaevLayout_symm_apply]

/-! ### Shor's circuit -/

/-- The input preparation for `k` blocks of `B` qubits from qubit `n` on: CNOT gates copy the `n`
input qubits onto the qubits `t, …, t + n - 1` of each block, and NOT gates set qubit `t + 2 n`
of each block. -/
private def shorPrepCodes (n B t k : ℕ) : List GateCode :=
  ((List.range k).flatMap fun j => (List.range n).map fun i => ⟨false, n + j * B + t + i, [i]⟩) ++
    (List.range k).map fun j => (⟨false, n + j * B + t + 2 * n, []⟩ : GateCode)

/-- The order-finding exponent list of Shor's circuit on inputs of length `n`. -/
private abbrev shorExps (n : ℕ) : List ℕ := kitaevExps (2 * n) (800 * (n + 3))

/-- The gates of one block of Shor's circuit: a random base on the `n` qubits after the
`t = 4 n · 800 (n + 3)` control qubits, followed by Kitaev's order finding. -/
private def shorBlockCodes (C : ℕ × List ℕ → List GateCode) (W n : ℕ) : List PhaseGateCode :=
  (randomBaseCodes W (2 * n * 2 * (800 * (n + 3)) + n) n).map (⟨false, ·⟩) ++
    kitaevCodes (2 * n * 2 * (800 * (n + 3))) (kitaevMask (2 * n) (800 * (n + 3)))
      (C (n, shorExps n))

/-- **Shor's circuit** on inputs of length `n`, for block width `W`: prepare `k = 24 n` blocks of
`W + n` qubits after the input, run order finding with a random base in each, compute the
selected factor XOR the input with the classical codes `R` into the `n` qubits after the blocks,
and XOR those onto the input. -/
private def shorGates (C : ℕ × List ℕ → List GateCode) (W : ℕ) (R : List GateCode) (n : ℕ) :
    List PhaseGateCode :=
  (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n)).map (⟨false, ·⟩) ++
    repeatCodes (W + n) n (24 * n) (shorBlockCodes C W n) ++
    (R ++ (List.range n).map fun i => (⟨false, i, [n + 24 * n * (W + n) + i]⟩ : GateCode)).map
      (⟨false, ·⟩)

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

private theorem shorPrepCodes_polyTime {n B t k : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hB : ComputableInPolyTime B enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => shorPrepCodes (n a) (B a) (t a) (k a)) enc
      (encList encGateCode) := by
  polytime [shorPrepCodes]

private theorem randomBaseCodes_polyTime {W o n : γ → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => randomBaseCodes (W a) (o a) (n a)) enc
      (encList encGateCode) := by
  have := computableInPolyTime_hadamardCodes hW hn
  polytime [randomBaseCodes]

private theorem repeatCodes_polyTime {W o k : γ → ℕ} {gs : γ → List PhaseGateCode}
    (hW : ComputableInPolyTime W enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encPhaseGateCode)) :
    ComputableInPolyTime (fun a => repeatCodes (W a) (o a) (k a) (gs a)) enc
      (encList encPhaseGateCode) := by
  polytime [repeatCodes, PhaseGateCode.relabel, GateCode.relabel]

private theorem kitaevCodes_polyTime {t : γ → ℕ} {mask : γ → List Bool}
    {C : γ → List GateCode} (ht : ComputableInPolyTime t enc encUnary)
    (hmask : ComputableInPolyTime mask enc (encList encBool))
    (hC : ComputableInPolyTime C enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => kitaevCodes (t a) (mask a) (C a)) enc
      (encList encPhaseGateCode) := by
  have := computableInPolyTime_hadamardCodes (ComputableInPolyTime.const (encIn := enc) 0) ht
  polytime [kitaevCodes, sCodes, sCode]

private theorem shorTail_polyTime {n o : γ → ℕ} {R : γ → List GateCode}
    (hn : ComputableInPolyTime n enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hR : ComputableInPolyTime R enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => (R a ++ (List.range (n a)).map fun i =>
      (⟨false, i, [o a + i]⟩ : GateCode)).map (⟨false, ·⟩ : GateCode → PhaseGateCode)) enc
      (encList encPhaseGateCode) := by
  polytime

end PolyTime

private theorem shorExps_polyTime : ComputableInPolyTime shorExps encUnary (encList encNat) := by
  change ComputableInPolyTime (fun n => kitaevExps (2 * n) (800 * (n + 3))) encUnary
    (encList encNat)
  simp only [kitaevExps_eq]
  polytime

open ComputableInPolyTime in
private theorem shorGates_polyTime {C : ℕ × List ℕ → List GateCode} {w : ℕ × List ℕ → ℕ}
    {R : ℕ → List GateCode}
    (hC : ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode))
    (hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary)
    (hR : ComputableInPolyTime R encUnary (encList encGateCode)) :
    ComputableInPolyTime (fun n => shorGates C (w (n, shorExps n)) (R n) n) encUnary
      (encList encPhaseGateCode) := by
  have hmask : ComputableInPolyTime (fun n => kitaevMask (2 * n) (800 * (n + 3))) encUnary
      (encList encBool) := by
    simp only [kitaevMask_eq]
    polytime
  have ht : ComputableInPolyTime (fun n => 2 * n * 2 * (800 * (n + 3))) encUnary encUnary := by
    polytime
  have hk : ComputableInPolyTime (fun n => 24 * n) encUnary encUnary := by
    polytime
  have hB := unary_add' hW id'
  have hblock : ComputableInPolyTime (fun n => shorBlockCodes C (w (n, shorExps n)) n) encUnary
      (encList encPhaseGateCode) := by
    have := randomBaseCodes_polyTime hW (unary_add' ht id') id'
    have := kitaevCodes_polyTime ht hmask (hC.comp (id'.prod shorExps_polyTime))
    polytime [shorBlockCodes]
  have := shorPrepCodes_polyTime id' hB ht hk
  have := repeatCodes_polyTime hB id' hk hblock
  have := shorTail_polyTime id' (unary_add' id' (unary_mul' hk hB)) hR
  polytime [shorGates]

/-! ### The input preparation -/

open GateCode

/-- Every preparation gate is a CNOT from input qubit `a - t` onto qubit `a` of a block, for
`t ≤ a < t + n`, or a NOT gate on qubit `t + 2 n` of a block. -/
private theorem mem_shorPrepCodes {n B t k : ℕ} {g : GateCode} (hg : g ∈ shorPrepCodes n B t k) :
    ∃ j < k, ∃ a, t ≤ a ∧ (a < t + n ∨ a = t + 2 * n) ∧
      g = ⟨false, n + j * B + a, if a < t + n then [a - t] else []⟩ := by
  simp only [shorPrepCodes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    at hg
  rcases hg with ⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨j, hj, t + i, by omega, by omega, ?_⟩
    simp only [show t + i < t + n by omega, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_assoc]
  · refine ⟨j, hj, t + 2 * n, by omega, by omega, ?_⟩
    simp only [show ¬ t + 2 * n < t + n by omega, ↓reduceIte, Nat.add_assoc]

/-- Positions in distinct blocks, or distinct positions in one block, differ. -/
private theorem blockPos_inj {n B j j' a a' : ℕ} (ha : a < B) (ha' : a' < B)
    (h : n + j * B + a = n + j' * B + a') : j = j' ∧ a = a' :=
  Nat.mul_add_inj_right ha ha' (by omega)

private theorem blockPos_lt {n B j k a : ℕ} (hj : j < k) (ha : a < B) : n + j * B + a < n + k * B :=
  by nlinarith

private theorem nodup_shorPrepCodes {n B t k : ℕ} (htB : t + 2 * n < B) :
    ((shorPrepCodes n B t k).map target).Nodup := by
  simp only [shorPrepCodes, List.map_append, List.map_flatMap, List.map_map]
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩, ?_, ?_⟩
  · exact List.nodup_range.map fun i i' h => by simpa [target] using h
  · refine List.nodup_range.pairwise_of_forall_ne fun j _ j' _ hjj' => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range,
      Function.comp_apply]
    rintro _ ⟨i, hi, rfl⟩ ⟨i', hi', h⟩
    exact hjj' (blockPos_inj (n := n) (B := B) (j := j') (j' := j) (a := t + i') (a' := t + i)
      (by omega) (by omega) (by omega)).1.symm
  · exact List.nodup_range.map fun j j' h =>
      (blockPos_inj (n := n) (B := B) (j := j) (j' := j') (a := t + 2 * n) (a' := t + 2 * n)
        (by omega) (by omega) (by simp only [Function.comp_apply] at h; omega)).1
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Function.comp_apply]
    rintro _ ⟨j, hj, i, hi, rfl⟩ _ ⟨j', hj', rfl⟩ h
    have := (blockPos_inj (n := n) (B := B) (j := j) (j' := j') (a := t + i) (a' := t + 2 * n)
      (by omega) (by omega) (by omega)).2
    omega

/-- **The input preparation**: started on the input `x` of length `n`, the preparation keeps the
qubits outside the blocks, and writes `x` on the qubits `t, …, t + n - 1` and a one on qubit
`t + 2 n` of each block, leaving its other qubits zero. -/
private theorem readBit_shorPrep {n B t k V : ℕ} (htB : t + 2 * n < B) (hV : n + k * B ≤ V)
    {x : List Bool} (hx : x.length = n) :
    (∀ q, (q < n ∨ n + k * B ≤ q) →
      readBit (classicalRun (shorPrepCodes n B t k) (inputState V x)) q =
        readBit (inputState V x) q) ∧
    ∀ j < k, ∀ a < B, readBit (classicalRun (shorPrepCodes n B t k) (inputState V x))
      (n + j * B + a) = if t ≤ a ∧ a < t + n then x.getD (a - t) false else decide (a = t + 2 * n)
    := by
  have hlt : ∀ g ∈ shorPrepCodes n B t k, target g < V := fun g hg => by
    obtain ⟨j, hj, a, -, ha, rfl⟩ := mem_shorPrepCodes hg
    have := blockPos_lt (n := n) hj (show a < B by omega)
    exact this.trans_le hV
  have hread : ∀ g ∈ shorPrepCodes n B t k, ∀ g' ∈ shorPrepCodes n B t k,
      target g ∉ controls g' := fun g hg g' hg' => by
    obtain ⟨j, -, a, ha, -, rfl⟩ := mem_shorPrepCodes hg
    obtain ⟨j', -, a', -, -, rfl⟩ := mem_shorPrepCodes hg'
    simp only
    split_ifs with h
    · simp only [List.mem_singleton]
      omega
    · exact List.not_mem_nil
  have hrun {g : GateCode} (hg : g ∈ shorPrepCodes n B t k) :=
    readBit_classicalRun_of_mem hlt (nodup_shorPrepCodes htB) hread (inputState V x) hg
  have hx0 : ∀ q, n ≤ q → readBit (inputState V x) q = false := fun q hq =>
    readBit_inputState_of_le (by omega)
  refine ⟨fun q hq => readBit_classicalRun_of_forall_ne (fun g hg => ?_) _, fun j hj a ha => ?_⟩
  · obtain ⟨j, hj, a, -, ha, rfl⟩ := mem_shorPrepCodes hg
    have := blockPos_lt (n := n) hj (show a < B by omega)
    simp only
    omega
  by_cases hmem : t ≤ a ∧ (a < t + n ∨ a = t + 2 * n)
  · have hg : (⟨false, n + j * B + a, if a < t + n then [a - t] else []⟩ : GateCode) ∈
        shorPrepCodes n B t k := by
      simp only [shorPrepCodes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      rcases hmem.2 with h | h
      · exact .inl ⟨j, hj, a - t, by omega, by
        simp only [h, ↓reduceIte, GateCode.mk.injEq, true_and, and_true]
        omega⟩
      · exact .inr ⟨j, hj, by
          simp only [h, show ¬ t + 2 * n < t + n by omega, ↓reduceIte, Nat.add_assoc]⟩
    rw [hrun hg]
    dsimp only
    rw [hx0 _ (by omega)]
    rcases hmem.2 with h | h
    · simp [h, hmem.1, readBit_inputState (x := x) (m := V) (by omega), List.getD_eq_getElem?_getD]
    · simp [h, show ¬ 2 * n < n by omega]
  · rw [readBit_classicalRun_of_forall_ne (fun g hg => ?_), hx0 _ (by omega)]
    · simp only [show ¬ (t ≤ a ∧ a < t + n) by omega, show a ≠ t + 2 * n by omega, ↓reduceIte,
        decide_false]
    obtain ⟨j', -, a', ha', ha'', rfl⟩ := mem_shorPrepCodes hg
    intro h
    have := blockPos_inj (n := n) (B := B) (by omega) ha h
    omega

/-- The start state of a block: zeros, `N` on the qubits `t, …, t + n - 1` and a one on qubit
`t + 2 n`. -/
private theorem readBit_blockInput {n t B N a : ℕ} (hn : 0 < n) (hB : t + 3 * n ≤ B) :
    readBit (inputState B (List.replicate t false ++ lowBits n N ++ lowBits n 0 ++ lowBits n 1)) a =
      if t ≤ a ∧ a < t + n then (lowBits n N).getD (a - t) false else decide (a = t + 2 * n) := by
  rw [readBit_inputState (by simp; omega), List.getD_eq_getElem?_getD]
  simp only [List.getElem?_append, List.length_append, List.length_replicate, length_lowBits]
  by_cases h1 : a < t
  · simp [h1, show a < t + n by omega, show a < t + n + n by omega, show ¬ t ≤ a by omega,
      show a ≠ t + 2 * n by omega]
  by_cases h2 : a < t + n
  · simp [h1, h2, show a < t + n + n by omega]
  have h1' : t ≤ a := by omega
  by_cases h3 : a < t + n + n
  · simp [h2, h3, lowBits, List.getElem?_range (show a - (t + n) < n by omega),
      show a ≠ t + 2 * n by omega]
  obtain ⟨d, rfl⟩ : ∃ d, a = t + n + n + d := ⟨a - (t + n + n), by omega⟩
  by_cases h4 : d < n
  · rcases d with _ | d
    · simp [lowBits, List.getElem?_range h4, two_mul, Nat.add_assoc]
    · simp [h2, lowBits, List.getElem?_range h4, Nat.testBit_succ]
      omega
  · simp [h2, List.getElem?_eq_none (show (lowBits n 1).length ≤ d by simp; omega)]
    omega

/-! ### The classical post-processing -/

/-- **The classical post-processing**: the reversible classical codes `R` add
`x ⊕ F (bits)` to the `n` zero qubits after the first `ℓ`, for the first `ℓ` measured bits `bits`
that begin with the input `x`. CNOT gates then add those qubits onto the input, which leaves
`F (bits)` on it. -/
private theorem ofFn_readBit_shorPost {V ℓ n : ℕ} (hnℓ : n ≤ ℓ) (hV : ℓ + n ≤ V)
    {R : List GateCode} (hR : IsClassical V R) {F : List Bool → List Bool}
    (hF : ∀ b, (F b).length = n)
    (hRrun : ∀ (b : BitString ℓ) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b)))))))
    (Y : Fin V → Bool) (hY : ∀ q, ℓ ≤ q → readBit Y q = false) :
    List.ofFn (fun i : Fin n => readBit (classicalRun (R ++
        (List.range n).map fun i => ⟨false, i, [ℓ + i]⟩) Y) i) =
      F (List.ofFn fun i : Fin ℓ => readBit Y i) := by
  set b : BitString ℓ := fun i => readBit Y i
  have hlen : (List.ofFn b ++ List.ofFn (0 : BitString n)).length ≤ V := by
    simp only [List.length_append, List.length_ofFn]
    omega
  have hYeq : Y = inputState V (List.ofFn b ++ List.ofFn (0 : BitString n)) :=
    funext_readBit fun q => by
      rw [readBit_inputState hlen, List.getD_eq_getElem?_getD]
      by_cases hq : q < ℓ
      · simp [List.getElem?_append_left (show q < (List.ofFn b).length by simpa), hq, b]
      · rw [hY q (by omega)]
        by_cases hq' : q < ℓ + n
        · simp only [List.getElem?_append_right (show (List.ofFn b).length ≤ q by simpa using hq),
            List.length_ofFn, List.getElem?_ofFn, show q - ℓ < n by omega]
          rfl
        · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_ofFn]; omega)]
          rfl
  set Z := inputState V (List.ofFn b ++ List.ofFn (Cslib.BitString.ofList n
    (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b)))))
  have hRY : classicalRun R Y = Z := by
    have h := (Circuit.eval_ofCodes_ket hR Y).symm.trans (hYeq ▸ hRrun b 0)
    have h1 := congrArg (fun ψ : Qubits V => ψ.ofLp (classicalRun R Y)) h
    simpa [ket_apply, eq_comm, Z] using h1
  have hcopy := (readBit_classicalRun_cnotCopy (m := V) (k := n) (fun i => i) (fun i => ℓ + i)
    (fun i hi => by omega) (fun i _ j _ h => h) (fun i hi j _ => by omega) Z).1
  have hZlen : (List.ofFn b ++ List.ofFn (Cslib.BitString.ofList n
      (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b))))).length ≤ V := by
    simp only [List.length_append, List.length_ofFn]
    omega
  refine List.ext_getElem (by simp [hF]) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_ofFn, classicalRun_append, hRY]
  rw [hcopy i hin, readBit_inputState hZlen, readBit_inputState hZlen,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, hin, hF, b,
    show i < ℓ by omega]

/-- A segment of the bits read from a register. -/
private theorem take_drop_ofFn_readBit {V ℓ a c : ℕ} (h : a + c ≤ ℓ) (Y : Fin V → Bool) :
    ((List.ofFn fun i : Fin ℓ => readBit Y i).drop a).take c =
      List.ofFn fun i : Fin c => readBit Y (a + i) := by
  refine List.ext_getElem (by simp; omega) fun i h₁ _ => ?_
  simp

/-- **The output of Shor's circuit is a factor** when `N` is a prime power that is not prime, or
when some block `j < k` of the measured bits gives one: `gcd (x_j, N)` or
`orderFactor N x_j φ_j`. -/
private theorem shorOutput_eq {n m K W k ℓ V : ℕ} (hℓ : n + k * (W + n) ≤ ℓ)
    (ht : m * 2 * K ≤ W) (Y : Fin V → Bool) {N : ℕ} (hN : N < 2 ^ n)
    (hYN : lsbValue (List.ofFn fun i : Fin n => readBit Y i) = N)
    (h : IsPrimePow N ∧ ¬ N.Prime ∨ ∃ j < k,
      Nat.gcd (lsbValue (List.ofFn fun i : Fin n =>
        readBit Y (n + j * (W + n) + (W + i)))) N ∈ N.properDivisors.erase 1 ∨
      orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit Y (n + j * (W + n) + (W + i))))
        (phaseDecodeBits m K (List.ofFn fun i : Fin (m * 2 * K) =>
          readBit Y (n + j * (W + n) + i))) ∈ N.properDivisors.erase 1) :
    lsbValue (shorOutput n m K W k (List.ofFn fun i : Fin ℓ => readBit Y i)) ∈
      N.properDivisors.erase 1 := by
  set bits := List.ofFn fun i : Fin ℓ => readBit Y i
  have hk : n ≤ ℓ := le_trans (Nat.le_add_right _ _) hℓ
  have hN' : lsbValue (bits.take n) = N := by
    rw [show bits.take n = (bits.drop 0).take n by rw [List.drop_zero],
      take_drop_ofFn_readBit (by omega)]
    simpa using hYN
  have hblock (j : ℕ) (hj : j < k) :
      blockBase n W j bits = lsbValue (List.ofFn fun i : Fin n =>
        readBit Y (n + j * (W + n) + (W + i))) ∧
      blockPhase n m K W j bits = phaseDecodeBits m K (List.ofFn fun i : Fin (m * 2 * K) =>
        readBit Y (n + j * (W + n) + i)) := by
    have : (j + 1) * (W + n) ≤ k * (W + n) := Nat.mul_le_mul_right _ hj
    refine ⟨?_, ?_⟩
    · rw [blockBase, take_drop_ofFn_readBit (by nlinarith)]
      simp only [Nat.add_assoc]
    · rw [blockPhase, take_drop_ofFn_readBit (by nlinarith)]
  have hsel := selectFactor_mem (cands := blockCands n m K W k N bits) (N := N) (by
    refine h.imp id fun ⟨j, hj, hj'⟩ => ?_
    obtain ⟨hb, hp⟩ := hblock j hj
    rcases hj' with hg | ho
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        hb ▸ hg⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        hb ▸ hp ▸ ho⟩)
  have hlt : selectFactor N (blockCands n m K W k N bits) < 2 ^ n :=
    (Nat.mem_properDivisors.mp (Finset.mem_of_mem_erase hsel)).2.trans hN
  rwa [shorOutput, hN', lsbValue_lowBits hlt]

/-! ### Probabilities -/

/-- A classical circuit reaches `E` at least as often as the state is in `G` when it maps every
outcome of `G` in the support into `E`. -/
private theorem measureProb_le_eval_ofCodes {V : ℕ} {T : List GateCode} (hT : IsClassical V T)
    (ψ : Qubits V) (G E : Finset (Fin V → Bool))
    (h : ∀ Y, ψ.ofLp Y ≠ 0 → Y ∈ G → classicalRun T Y ∈ E) :
    measureProb ψ G ≤ measureProb (Circuit.eval (Circuit.ofCodes V T) ψ) E := by
  rw [Circuit.measureProb_eval_ofCodes hT, measureProb, ← sum_filter]
  rw [← Finset.sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => by positivity
  obtain ⟨hYG, hY0⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨mem_univ _, h Y (fun h0 => hY0 (by simp [h0])) hYG⟩

/-! ### The run of Shor's circuit -/

private theorem isClassical_shorPrepCodes {n B t k V : ℕ} (htB : t + 2 * n < B)
    (hV : n + k * B ≤ V) : IsClassical V (shorPrepCodes n B t k) := fun g hg => by
  obtain ⟨j, hj, a, ha, ha', rfl⟩ := mem_shorPrepCodes hg
  have := blockPos_lt (n := n) hj (show a < B by omega)
  refine ⟨rfl, ?_⟩
  split_ifs with h
  · refine ⟨by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp, by simp; omega⟩

private theorem isClassical_shorTail {W n V : ℕ} {R : List GateCode}
    (hV : n + 24 * n * (W + n) + n ≤ V) (hRcl : IsClassical V R) :
    IsClassical V (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩) := by
  refine IsClassical.append.mpr ⟨hRcl, fun g hg => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi := List.mem_range.mp hi
  exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

/-- Shor's circuit is well formed. -/
private theorem wellFormed_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ}
    {R : List GateCode} {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R) : ∀ c ∈ shorGates C W R n, c.WellFormed V := by
  intro c hc
  simp only [shorGates, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [shorPrepCodes] at hg
    · exact (isClassical_shorPrepCodes (by omega) (by omega) g hg).2
  · exact wellFormed_repeatCodes (by omega) hblk c hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact (isClassical_shorTail hV hRcl g hg).2

/-- **Shor's circuit runs in three stages**: the classical input preparation, the repeated order
finding, and the classical post-processing. -/
private theorem run_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ} {R : List GateCode}
    {n V : ℕ} (htW : 2 * n * 2 * (800 * (n + 3)) + 2 * n < W)
    (hV : n + 24 * n * (W + n) ≤ V) (X : Fin V → Bool) :
    Circuit.run (Circuit.ofPhaseCodes V (shorGates C W R n)) X =
      Circuit.eval (Circuit.ofCodes V
          (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩))
        (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
            (shorBlockCodes C W n)))
          (classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n)) X)) := by
  simp only [shorGates, Circuit.run, Circuit.ofPhaseCodes, List.filterMap_append,
    Circuit.eval_append]
  rw [← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes,
    Circuit.ofPhaseCodes_map, Circuit.ofPhaseCodes_map,
    Circuit.eval_ofCodes_ket (isClassical_shorPrepCodes (by omega) hV)]

/-- **A successful block yields a factor**: an outcome `Y` of the repeated order finding on the
prepared input, in its support, is mapped by the post-processing to an outcome whose first `n`
bits are a divisor of `N` other than `1` and `N`, when `N` is a prime power that is not prime or
some block of `Y` finds one. -/
private theorem shorPost_mem {C : ℕ × List ℕ → List GateCode} {W : ℕ} {R : List GateCode}
    {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 2 * n < W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R)
    (hRrun : ∀ (b : BitString (n + 24 * n * (W + n))) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n)
            (shorOutput n (2 * n) (800 * (n + 3)) W (24 * n) (List.ofFn b)))))))
    {x : List Bool} (hx : x.length = n) (Y : Fin V → Bool)
    (hY : (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
      (shorBlockCodes C W n))) (classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3)))
        (24 * n)) (inputState V x))).ofLp Y ≠ 0)
    (h : IsPrimePow (lsbValue x) ∧ ¬ (lsbValue x).Prime ∨ ∃ j < 24 * n,
      Nat.gcd (lsbValue (List.ofFn fun i : Fin n =>
        readBit Y (n + j * (W + n) + (W + i)))) (lsbValue x) ∈
          (lsbValue x).properDivisors.erase 1 ∨
      orderFactor (lsbValue x)
          (lsbValue (List.ofFn fun i : Fin n => readBit Y (n + j * (W + n) + (W + i))))
        (phaseDecodeBits (2 * n) (800 * (n + 3)) (List.ofFn fun i : Fin (2 * n * 2 *
          (800 * (n + 3))) => readBit Y (n + j * (W + n) + i))) ∈
          (lsbValue x).properDivisors.erase 1) :
    classicalRun (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩) Y ∈
      univ.filter fun Z : Fin V → Bool =>
        lsbValue (List.ofFn fun i : Fin n => readBit Z i) ∈
          (lsbValue x).properDivisors.erase 1 := by
  have hprep := (readBit_shorPrep (n := n) (B := W + n) (t := 2 * n * 2 * (800 * (n + 3)))
    (k := 24 * n) (V := V) (by omega) (by omega) hx).1
  have hagree (q : ℕ) (hq : q < n ∨ n + 24 * n * (W + n) ≤ q) :
      readBit Y q = readBit (inputState V x) q := by
    rw [← hprep q hq]
    by_cases hqV : q < V
    · rw [readBit_of_lt _ hqV, readBit_of_lt _ hqV]
      by_contra hne
      exact hY (run_repeatCodes_apply_eq_zero (by omega) hblk _ Y ⟨q, hqV⟩ hq hne)
    · rw [readBit_of_le _ (not_lt.mp hqV), readBit_of_le _ (not_lt.mp hqV)]
  have hout := ofFn_readBit_shorPost (ℓ := n + 24 * n * (W + n))
    (F := shorOutput n (2 * n) (800 * (n + 3)) W (24 * n)) (Nat.le_add_right _ _) hV hRcl
    (fun b => length_lowBits _ _) hRrun Y fun q hq =>
      (hagree q (.inr hq)).trans (readBit_inputState_of_le (by omega))
  have hYN : lsbValue (List.ofFn fun i : Fin n => readBit Y i) = lsbValue x := by
    congr 1
    refine List.ext_getElem (by simp [hx]) fun i hi hi' => ?_
    simp only [List.getElem_ofFn, hagree i (.inl (by simpa using hi)),
      readBit_inputState (show x.length ≤ V by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  have hNlt : lsbValue x < 2 ^ n := hx ▸ lsbValue_lt x
  rw [mem_filter, hout]
  exact ⟨mem_univ _, shorOutput_eq le_rfl (by omega) Y hNlt hYN h⟩

/-- **Shor's circuit with phase gates finds a factor with probability at least `2 / 3`**, given
the guarantee of repeated order finding (`Cslib.Quantum.exists_kitaevRepeat_factor`) for its
blocks and the reversible classical post-processing `R`. -/
private theorem two_thirds_le_run_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ}
    {R : List GateCode} {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R)
    (hRrun : ∀ (b : BitString (n + 24 * n * (W + n))) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n)
            (shorOutput n (2 * n) (800 * (n + 3)) W (24 * n) (List.ofFn b)))))))
    {x : List Bool} (hx : x.length = n) (hN : 1 < lsbValue x) (hp : ¬ (lsbValue x).Prime)
    (hrep : ¬ IsPrimePow (lsbValue x) → ∀ X : Fin V → Bool,
      (∀ j < 24 * n, ∀ i < W + n, readBit X (n + j * (W + n) + i) =
        readBit (inputState (W + n) (List.replicate (2 * n * 2 * (800 * (n + 3))) false ++
          lowBits n (lsbValue x) ++ lowBits n 0 ++ lowBits n 1)) i) →
      1 - (1 - 1 / (6 * (n : ℝ)) * (1 - 4 * ((2 * n : ℕ) : ℝ) *
          exp (-((800 * (n + 3) : ℕ) : ℝ) / 800))) ^ (24 * n) ≤
        measureProb (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
          (shorBlockCodes C W n))) X)
          (univ.filter fun Y => ∃ j < 24 * n,
            Nat.gcd (lsbValue (List.ofFn fun i : Fin n =>
              readBit Y (n + j * (W + n) + (W + i)))) (lsbValue x) ∈
                (lsbValue x).properDivisors.erase 1 ∨
            orderFactor (lsbValue x)
                (lsbValue (List.ofFn fun i : Fin n => readBit Y (n + j * (W + n) + (W + i))))
              (phaseDecodeBits (2 * n) (800 * (n + 3)) (List.ofFn fun i : Fin (2 * n * 2 *
                (800 * (n + 3))) => readBit Y (n + j * (W + n) + i))) ∈
                (lsbValue x).properDivisors.erase 1)) :
    2 / 3 ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes V (shorGates C W R n))
      (inputState V x)) (univ.filter fun Y =>
        lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [List.length_eq_zero_iff.mp hx, lsbValue] at hN
    · exact hn
  have hT := isClassical_shorTail (W := W) hV hRcl
  rw [run_shorGates (by omega) (by omega)]
  set X₁ := classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n))
    (inputState V x)
  by_cases hpp : IsPrimePow (lsbValue x)
  · have h1 := measureProb_le_eval_ofCodes hT _ univ _
      fun Y hY _ => shorPost_mem hblk (by omega) hV hRcl hRrun hx Y hY (.inl ⟨hpp, hp⟩)
    rw [measureProb_univ, Circuit.norm_run, one_pow] at h1
    linarith
  refine (two_thirds_le_kitaevRepeat_bound hn).trans ((hrep hpp X₁ fun j hj i hi => ?_).trans
    (measureProb_le_eval_ofCodes hT _ _ _ fun Y hY hG => shorPost_mem hblk (by omega) hV hRcl
      hRrun hx Y hY (.inr (by simpa using hG))))
  rw [(readBit_shorPrep (show _ < W + n by omega) (by omega) hx).2 j hj i hi,
    readBit_blockInput hn (by omega), ← hx, lowBits_lsbValue]

/-! ### The uniform family -/

/-- The classical post-processing of Shor's circuit on inputs of length `n`, for the block width
`w (n, shorExps n)`: the measured bits' first `n` bits XOR the selected factor. -/
private def shorPost (w : ℕ × List ℕ → ℕ) (q : ℕ × List Bool) : List Bool :=
  List.zipWith xor (q.2.take q.1)
    (shorOutput q.1 (2 * q.1) (800 * (q.1 + 3)) (w (q.1, shorExps q.1)) (24 * q.1) q.2)

private theorem shorPost_polyTime {w : ℕ × List ℕ → ℕ}
    (hw : ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary) :
    ComputableInPolyTime (shorPost w) (encProd encUnary encBits) encBits := by
  have hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary :=
    hw.comp (ComputableInPolyTime.id'.prod shorExps_polyTime)
  have hout := shorOutput_polyTime (n := id) (m := fun n => 2 * n) (K := fun n => 800 * (n + 3))
    (k := fun n => 24 * n) ComputableInPolyTime.id' (by polytime) (by polytime) hW (by polytime)
  have htake : ComputableInPolyTime (fun q : ℕ × List Bool => q.2.take q.1)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _)
  unfold shorPost
  exact ComputableInPolyTime.bitsZipWithInput xor htake hout

/-- Reading the qubits of a register without its last one. -/
private theorem readBit_init {m : ℕ} (z : Fin (m + 1) → Bool) {i : ℕ} (hi : i < m) :
    readBit (Fin.init z) i = readBit z i := by
  rw [readBit_of_lt _ hi, readBit_of_lt _ (by omega)]
  rfl

/-- **Shor's theorem with phase gates**: a polynomial-time uniform family of quantum circuits
over the Hadamard, NOT, CNOT and Toffoli gates and the phase gates `S`, `Λ(S)` and their inverses
finds, for every input `x` that is the binary numeral (least significant bit first) of a
composite number `N`, a divisor of `N` other than `1` and `N` on its first `|x|` qubits with
probability at least `2 / 3`. -/
theorem exists_uniformPhaseCircuitFamily_factor :
    ∃ F : UniformPhaseCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes (F.width x.length)
          (F.gates x.length)) (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨w, C, -, hw, hC, hwle, -, hcl, hrep⟩ := exists_kitaevRepeat_factor
  have hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary :=
    hw.comp (ComputableInPolyTime.id'.prod shorExps_polyTime)
  have htW (n : ℕ) : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ w (n, shorExps n) := by
    have := hwle n (shorExps n)
    rw [show (shorExps n).length = 2 * n * 2 * (800 * (n + 3)) by simp [kitaevExps]] at this
    omega
  have hℓ : ComputableInPolyTime (fun n => n + 24 * n * (w (n, shorExps n) + n)) encUnary
      encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.unary_mul'
      (by polytime) (ComputableInPolyTime.unary_add' hW ComputableInPolyTime.id'))
  obtain ⟨wR, R, -, hwR, hR, hwRle, -, hRcl, hRrun⟩ := exists_reversibleXorFamily_param
    (enc := encUnary) (m := id) (F := shorPost w) hℓ ComputableInPolyTime.id' (shorPost_polyTime hw)
  have hblk (n : ℕ) : ∀ c ∈ shorBlockCodes C (w (n, shorExps n)) n,
      c.WellFormed (w (n, shorExps n) + n) :=
    wellFormed_randomBase_kitaevCodes (by have := htW n; omega) _ fun g hg => (hcl _ g hg).2
  have hV (n : ℕ) : n + 24 * n * (w (n, shorExps n) + n) + n ≤ wR n + 1 := by
    have := hwRle n
    simp only [id] at this
    omega
  have hRcl' (n : ℕ) : IsClassical (wR n + 1) (R n) := fun g hg =>
    ⟨(hRcl n g hg).1, (hRcl n g hg).2.mono (Nat.le_succ _)⟩
  let P : UniformPhaseCircuitFamily :=
    { width := fun n => wR n + 1
      gates := fun n => shorGates C (w (n, shorExps n)) (R n) n
      computableInPolyTime_width := by
        have := hwR
        fun_prop
      computableInPolyTime_gates := shorGates_polyTime hC hW hR
      le_width := fun n => by
        have := hV n
        omega
      width_pos := fun n => Nat.succ_pos _
      wellFormed := fun n => wellFormed_shorGates (hblk n) (htW n) (hV n) (hRcl' n) }
  refine ⟨P, fun x hN hp => ?_⟩
  set n := x.length
  refine two_thirds_le_run_shorGates (hblk n) (htW n) (hV n) (hRcl' n)
    (hRrun n (wR n + 1) (Nat.le_succ _)) rfl hN hp fun hpp X hX => ?_
  exact hrep n (2 * n) (800 * (n + 3)) _ le_rfl (by omega) _ hN hpp (lsbValue_lt x) (24 * n) n
    (wR n + 1) ((Nat.le_add_right _ _).trans (hV n)) X hX

/-- **Shor's theorem**: integer factoring is solved with bounded error in polynomial time on a
quantum computer. A polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates finds, for every input `x` that is the binary numeral (least significant
bit first) of a composite number `N`, a divisor of `N` other than `1` and `N` on its first `|x|`
qubits with probability at least `2 / 3`. -/
theorem exists_uniformCircuitFamily_factor :
    ∃ F : UniformCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨P, hP⟩ := exists_uniformPhaseCircuitFamily_factor
  refine ⟨P.realify, fun x hN hp => ?_⟩
  set n := x.length
  have hS : (univ.filter fun Y : Fin (P.width n + 1) → Bool =>
      lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈ (lsbValue x).properDivisors.erase 1) =
      univ.filter fun z : Fin (P.width n + 1) → Bool => Fin.init z ∈
        univ.filter fun Y : Fin (P.width n) → Bool =>
          lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈
            (lsbValue x).properDivisors.erase 1 := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    rw [show (List.ofFn fun i : Fin n => readBit (Fin.init z) i) =
        List.ofFn fun i : Fin n => readBit z i from
      congrArg List.ofFn (funext fun i => readBit_init z (by have := P.le_width n; omega))]
  dsimp only [UniformPhaseCircuitFamily.realify]
  refine le_of_le_of_eq ?_ (congrArg (measureProb _) hS).symm
  rw [PhaseGateCode.measureProb_run_toRealCodes (P.wellFormed n) (P.le_width n)]
  exact hP x hN hp

end Cslib.Quantum
