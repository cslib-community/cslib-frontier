/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specification and time envelope for `SYM ∘ AND_K ∘ THR` all-input evaluation

Defines the input structure `SymAndThrInstance`, its weight-counting binary encoding
`encSymAndThrInstance`, the exact all-input satisfied-AND count list `SymAndThrInstance.countList`,
the structural parameters `maxFanIn` and `maxWeightBits`, and the runtime envelope
`symAndThrEvalTime` for Williams's fast `SYM ∘ AND_K ∘ THR` evaluation algorithm
(Williams, STOC 2014, Section 3; [MurrayWilliams2018], Theorem 1.3).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance`, `.encSymAndThrInstance`: `SYM ∘ AND ∘ THR`
  evaluation instance and weight-counting binary-tape encoding.
* `Cslib.Circuits.Boolean.SymAnd.evalIntLTFCode`: total evaluation of an `IntLTFCode` on `n` bits.
* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance.count`, `.countList`: exact satisfied-AND count
  and all-`2 ^ n`-input count table.
* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance.maxFanIn`, `.maxWeightBits`,
  `Cslib.Circuits.Boolean.SymAnd.symAndThrEvalTime`: structural parameters and time/space envelope.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.evalIntLTFCode_code`: agreement between `evalIntLTFCode` and
  `IntLTF.eval`.
* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance.getElem_countList`: exact entrywise count
  specification across all `2 ^ x.n` inputs.
* `Cslib.Circuits.Boolean.SymAnd.symAndThrEvalTime_le_of_regime`: simplification of
  `symAndThrEvalTime` to `O((2 ^ n + 1) * (n + K + maxWeightBits + 1) ^ (c + 1))` in Williams's
  rectangular matrix-multiplication regime.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Input structure, encoding, specification, and complexity envelope -/

/-- Input instance for evaluating a `SYM ∘ AND ∘ THR` circuit on all `2 ^ n` inputs: the number of
Boolean inputs `n` together with the list of AND gates, each represented as a list of constituent
integer-weight linear threshold gate codes (`IntLTFCode`). -/
structure SymAndThrInstance where
  /-- Number of Boolean inputs to the circuit. -/
  n : ℕ
  /-- List of AND gates, each a list of integer-weight linear threshold gate codes. -/
  gates : List (List IntLTFCode)
  deriving DecidableEq

/-- Weight-counting binary-tape encoding of `SymAndThrInstance`: binary input arity `n` (`encNat`)
paired with the framed list of framed lists of binary-weight threshold gate codes
(`encList (encList encIntLTFCode)`). -/
enc_structure encSymAndThrInstance : SymAndThrInstance where
  n : encNat, gates : (encList (encList encIntLTFCode))

/-- Evaluate a serialized integer linear threshold gate code `L` on an `n`-bit input `x`, reading
missing weights as `0` and ignoring trailing weights beyond `n` (ties accept). -/
@[expose] def evalIntLTFCode (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide (L.threshold ≤ ∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0)

/-- Evaluating the serialized code `g.code` of `g : IntLTF n` agrees with `g.eval`. -/
@[simp] theorem evalIntLTFCode_code {n : ℕ} (g : IntLTF n) (x : Fin n → Bool) :
    evalIntLTFCode n g.code x = g.eval x := by
  simp only [evalIntLTFCode, IntLTF.eval, IntLTF.code]
  congr 1
  refine congrArg (g.threshold ≤ ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hi : i.val < (List.ofFn g.weights).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- Number of AND-of-threshold gates of `x` satisfied by `inp : Fin x.n → Bool`. -/
@[expose] def SymAndThrInstance.count (x : SymAndThrInstance) (inp : Fin x.n → Bool) : ℕ :=
  x.gates.countP fun g => g.all fun L => evalIntLTFCode x.n L inp

/-- Exact list of satisfied-AND counts of `x` across all `2 ^ x.n` inputs, in
`BitString.equivFin x.n` order `0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndThrInstance.countList (x : SymAndThrInstance) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ x.n) => x.count ((BitString.equivFin x.n).symm k)

/-- `x.countList` has length `2 ^ x.n`. -/
@[simp] theorem SymAndThrInstance.length_countList (x : SymAndThrInstance) :
    x.countList.length = 2 ^ x.n := by
  simp [SymAndThrInstance.countList]

/-- Entry `k` of `x.countList` equals `x.count` at `(BitString.equivFin x.n).symm k`. -/
theorem SymAndThrInstance.getElem_countList (x : SymAndThrInstance) (k : ℕ)
    (hk : k < x.countList.length) :
    x.countList[k] = x.count ((BitString.equivFin x.n).symm ⟨k, by simpa using hk⟩) := by
  simp [SymAndThrInstance.countList]

/-- Every entry of `x.countList` is at most the number of AND gates `x.gates.length`. -/
theorem SymAndThrInstance.countList_le_gates_length (x : SymAndThrInstance) {c : ℕ}
    (hc : c ∈ x.countList) : c ≤ x.gates.length := by
  rw [SymAndThrInstance.countList, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  exact List.countP_le_length

/-- Maximum AND-gate fan-in `K = max_{g ∈ x.gates} g.length` (`0` when `x.gates = []`). -/
@[expose] def SymAndThrInstance.maxFanIn (x : SymAndThrInstance) : ℕ :=
  listMax List.length x.gates

/-- Maximum binary sign-magnitude bit-width (`natAbs.size + 1`, matching `encIntBin`) across all
thresholds and weights of all linear threshold gates in `x.gates` (`0` when no LTFs exist). -/
@[expose] def SymAndThrInstance.maxWeightBits (x : SymAndThrInstance) : ℕ :=
  listMax (fun g => listMax (fun L : IntLTFCode =>
    max (L.threshold.natAbs.size + 1)
      (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)) g) x.gates

/-- Time and space envelope for `SymAndThrInstance.countList`: near-`2 ^ n` in Williams's
rectangular matrix-multiplication regime
`(4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n + 1) / 2)` with weight lengths `≤ n`, and brute-force
otherwise. -/
@[expose] def symAndThrEvalTime (c : ℕ) (x : SymAndThrInstance) : ℕ :=
  if (4 * x.gates.length *
        (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2) ∧
    (∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) then
    (2 ^ x.n + (encSymAndThrInstance x).length + 1) *
      (x.n + x.maxFanIn + x.maxWeightBits + (encSymAndThrInstance x).length.size + 1) ^ c
  else
    (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ c

private theorem two_mul_add_two_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h3 : 3 ≤ m
    · have := ih h3
      rw [pow_succ]
      omega
    · have hm2 : m = 2 := by omega
      subst hm2
      decide

private theorem length_encIntLTFCode_le_of_bounds {n W : ℕ} {L : IntLTFCode}
    (hlen : L.weights.length ≤ n)
    (ht : L.threshold.natAbs.size + 1 ≤ W)
    (hw : ∀ w ∈ L.weights, w.natAbs.size + 1 ≤ W) :
    (encIntLTFCode L).length ≤ (4 * n + 1) * (W + 1) := by
  have hws : (encList encIntBin L.weights).length ≤ n * (2 * W + 1) :=
    (length_encList_le encIntBin L.weights (b := W) fun w hmem => by
      rw [length_encIntBin]; exact hw w hmem).trans (Nat.mul_le_mul_right _ hlen)
  have hth : (encIntBin L.threshold).length ≤ W := by rw [length_encIntBin]; exact ht
  rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
  dsimp only
  nlinarith

private theorem length_encSymAndThrInstance_le_of_valid (x : SymAndThrInstance)
    (hw : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    (encSymAndThrInstance x).length ≤
      2 * x.n + 1 +
        21 * (x.gates.length * x.maxFanIn + x.gates.length) * (x.n + 1) *
          (x.maxWeightBits + 1) := by
  set W := x.maxWeightBits
  set K := x.maxFanIn
  have hgate : ∀ g ∈ x.gates,
      (encList encIntLTFCode g).length ≤ 10 * K * (x.n + 1) * (W + 1) := fun g hg => by
    have hgl : g.length ≤ K := le_listMax (f := List.length) hg
    have hW_g : listMax (fun L : IntLTFCode => max (L.threshold.natAbs.size + 1)
        (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)) g ≤ W :=
      le_listMax (f := fun g => listMax (fun L : IntLTFCode => max (L.threshold.natAbs.size + 1)
        (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)) g) hg
    have hL : ∀ L ∈ g, (encIntLTFCode L).length ≤ (4 * x.n + 1) * (W + 1) := fun L hLg => by
      have hWL := (le_listMax (f := fun L : IntLTFCode => max (L.threshold.natAbs.size + 1)
        (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)) hLg).trans hW_g
      exact length_encIntLTFCode_le_of_bounds (hw g hg L hLg)
        ((le_max_left _ _).trans hWL)
        (fun w hmw => ((le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hmw).trans
          (le_max_right _ _)).trans hWL)
    have h1 := (length_encList_le encIntLTFCode g hL).trans (Nat.mul_le_mul_right _ hgl)
    have h2 : 2 * ((4 * x.n + 1) * (W + 1)) + 1 ≤ 10 * (x.n + 1) * (W + 1) := by nlinarith
    calc (encList encIntLTFCode g).length ≤ K * (2 * ((4 * x.n + 1) * (W + 1)) + 1) := h1
      _ ≤ K * (10 * (x.n + 1) * (W + 1)) := Nat.mul_le_mul_left K h2
      _ = 10 * K * (x.n + 1) * (W + 1) := by ring
  have hlist := length_encList_le (encList encIntLTFCode) x.gates hgate
  have hnsz : (encNat x.n).length ≤ x.n := by
    rw [length_encNat_eq_size]; exact Nat.size_le_self x.n
  rw [encSymAndThrInstance_apply, encSymAndThrInstanceFields, length_encProd]
  dsimp only
  have hmul : x.gates.length * (2 * (10 * K * (x.n + 1) * (W + 1)) + 1) ≤
      21 * (x.gates.length * K + x.gates.length) * (x.n + 1) * (W + 1) := by
    have h1 : 1 ≤ (x.n + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    nlinarith
  omega

private theorem regime_params_le {n M K : ℕ}
    (hreg : (4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n + 1) / 2)) :
    M ≤ 2 ^ ((n + 1) / 2) ∧ M * K ≤ 2 ^ ((n + 1) / 2) ∧
      (1 ≤ M → 18 ≤ (n + 1) / 2 ∧ n + 1 ≤ 2 ^ (n / 2) ∧ K ≤ (n + 1) / 2) := by
  set n₁ := (n + 1) / 2
  set n₂ := n / 2
  set B := max 1 (M * K)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBK1 : 1 ≤ B ^ K := Nat.one_le_pow K B hB1
  have hbase_le : 4 * M * B ^ K ≤ 2 ^ n₁ :=
    (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans hreg
  have hM_le : M ≤ 2 ^ n₁ := by
    have : M ≤ 4 * M * B ^ K := by nlinarith
    exact this.trans hbase_le
  have hMK_le : M * K ≤ 2 ^ n₁ := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · have h1 : M * K ≤ B ^ K := (le_max_right 1 (M * K)).trans (Nat.le_self_pow hK.ne' B)
        have h2 : B ^ K ≤ 4 * M * B ^ K := Nat.le_mul_of_pos_left _ (by omega)
        exact (h1.trans h2).trans hbase_le
  refine ⟨hM_le, hMK_le, fun hM => ?_⟩
  have h2_18 : 2 ^ 18 ≤ 2 ^ n₁ := by
    calc 2 ^ 18 = 4 ^ 9 := by norm_num
      _ ≤ (4 * M * B ^ K) ^ 9 := Nat.pow_le_pow_left (by nlinarith) 9
      _ ≤ 2 ^ n₁ := hreg
  have hn1 : 18 ≤ n₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_18
  have hn2 : 17 ≤ n₂ := by dsimp only [n₁, n₂] at hn1 ⊢; omega
  have hn_le : n + 1 ≤ 2 ^ n₂ :=
    (by dsimp only [n₂]; omega : n + 1 ≤ 2 * n₂ + 2).trans (two_mul_add_two_le_two_pow (by omega))
  have hK_le : K ≤ n₁ := by
    by_cases hK2 : 2 ≤ K
    · have h2B : 2 ≤ B := (by nlinarith : 2 ≤ M * K).trans (le_max_right 1 (M * K))
      have h2K : 2 ^ K ≤ 2 ^ n₁ :=
        (Nat.pow_le_pow_left h2B K).trans
          ((Nat.le_mul_of_pos_left _ (by omega : 0 < 4 * M)).trans hbase_le)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2K
    · omega
  exact ⟨hn1, hn_le, hK_le⟩

/-- In Williams's rectangular matrix-multiplication regime with valid weight lengths `≤ x.n`,
`symAndThrEvalTime c x` simplifies to `O((2 ^ x.n + 1) * (x.n + K + maxWeightBits + 1) ^ (c + 1))`.
-/
theorem symAndThrEvalTime_le_of_regime (c : ℕ) {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length *
      (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤ 2 ^ ((x.n + 1) / 2))
    (hw : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    symAndThrEvalTime c x ≤
      46 * 11 ^ c * ((2 ^ x.n + 1) * (x.n + x.maxFanIn + x.maxWeightBits + 1) ^ (c + 1)) := by
  set M := x.gates.length
  set K := x.maxFanIn
  set W := x.maxWeightBits
  set E := (encSymAndThrInstance x).length
  set P := x.n + K + W + 1
  obtain ⟨hM_le, hMK_le, hpos⟩ := regime_params_le hreg
  have hE_raw := length_encSymAndThrInstance_le_of_valid x hw
  have hE_le : E ≤ 45 * (2 ^ x.n + 1) * P := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · have h0 : 21 * (M * K + M) * (x.n + 1) * (W + 1) = 0 := by simp [hM0]
      have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
      dsimp only [E, P] at hE_raw ⊢
      nlinarith
    · obtain ⟨_, hn_le, _⟩ := hpos hMpos
      have hsplit : 2 ^ ((x.n + 1) / 2) * 2 ^ (x.n / 2) = 2 ^ x.n := by
        rw [← pow_add]; congr 1; omega
      have hprod : (M * K + M) * (x.n + 1) ≤ 2 * 2 ^ x.n := by
        calc (M * K + M) * (x.n + 1) ≤ (2 * 2 ^ ((x.n + 1) / 2)) * 2 ^ (x.n / 2) :=
              Nat.mul_le_mul (by omega) hn_le
          _ = 2 * (2 ^ ((x.n + 1) / 2) * 2 ^ (x.n / 2)) := by ring
          _ = 2 * 2 ^ x.n := by rw [hsplit]
      have hterm : 21 * (M * K + M) * (x.n + 1) * (W + 1) ≤ 42 * 2 ^ x.n * (W + 1) := by
        have := Nat.mul_le_mul_right (W + 1) (Nat.mul_le_mul_left 21 hprod)
        nlinarith
      have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
      dsimp only [E, P] at hE_raw ⊢
      nlinarith
  have hE_sz : E.size ≤ 10 * P := by
    have h1 := (Nat.size_le_size hE_le).trans (Nat.size_mul_le _ _)
    have h2 := Nat.size_mul_le 45 (2 ^ x.n + 1)
    have h45 : (45 : ℕ).size = 6 := by decide
    have h2n_sz : (2 ^ x.n + 1).size ≤ x.n + 2 := Nat.size_le.mpr (by
      have := Nat.one_le_two_pow (n := x.n); rw [pow_succ, pow_succ]; omega)
    have hP_sz : P.size ≤ P := Nat.size_le_self P
    have hxn_le : x.n ≤ P := by dsimp only [P]; omega
    have hP1 : 1 ≤ P := by dsimp only [P]; omega
    omega
  have hW_le : x.n + K + W + E.size + 1 ≤ 11 * P := by dsimp only [P]; omega
  have hL_le : 2 ^ x.n + E + 1 ≤ 46 * (2 ^ x.n + 1) * P := by
    have hP1 : 1 ≤ P := by dsimp only [P]; omega
    nlinarith
  rw [symAndThrEvalTime, ite_eq_left ⟨hreg, hw⟩]
  calc (2 ^ x.n + E + 1) * (x.n + K + W + E.size + 1) ^ c
      ≤ (46 * (2 ^ x.n + 1) * P) * (11 * P) ^ c :=
        Nat.mul_le_mul hL_le (Nat.pow_le_pow_left hW_le c)
    _ = 46 * 11 ^ c * ((2 ^ x.n + 1) * P ^ (c + 1)) := by rw [Nat.mul_pow, pow_succ]; ring

/-! ### Checked concrete witness -/

private example :
    SymAndThrInstance.countList
      ⟨3, [ [⟨[2, -1, 3], 2⟩, ⟨[-2, 2, -1], -1⟩],
            [⟨[1, 1, -2], 0⟩, ⟨[-1, 3, 1], 1⟩] ]⟩ =
      [0, 0, 1, 1, 1, 0, 1, 2] := by
  decide

end Cslib.Circuits.Boolean.SymAnd
