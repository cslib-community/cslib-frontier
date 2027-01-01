/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.PCPPReduction
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.PropertyTesting.PCPP
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Long-Code PCPP reduction (O'Donnell Theorem 7.18)

Formalizes **Theorem 7.18** of [O'Donnell, *Analysis of Boolean Functions*, §7.2,
p. 183][ODonnell2014]: there exists a 3-query PCPP reduction for De Morgan Boolean circuits
with proof length `ℓ(c) = 2 ^ (2 ^ n)` (where `n` is the number of inputs of `c`), rejection rate
`1 / 1000`, and deterministic multi-tape Turing machine running time and space
`poly(|encCircuit 1 c|, 2 ^ (2 ^ n))`.

For a circuit `c` on `n > 0` inputs, let `N = 2 ^ n`, `ℓ = 2 ^ N`, and `B = 6 ^ N ≤ ℓ ^ 3`. The
reduction `Cslib.PCP.longCodePCPPDesc` explicitly constructs the 4 subtests of the Long-Code PCPP
system `Cslib.BitString.longCodePcppTest` (Theorem 7.16) as concrete 3-query checks with exact
multiplicities matching their mixture weights (`1 / 8` BLR, `1 / 8` NAE, `1 / 4` self-correction
at the circuit truth table `1_S`, `1 / 2` local-correction consistency with `w`), yielding exact
acceptance-probability equality and transferring `IsPCPP` directly from
`Cslib.BitString.isPCPP_longCodePcppTest`.

To achieve uniform deterministic multi-tape TM computability in time and space
`O((|encCircuit 1 c| + 2 ^ (2 ^ n) + 1) ^ D)`, the padded builder `longCodePCPPDescPadded` uses a
capped base-6 power `cappedPow6 (ℓ ^ 3) N` so it runs in polynomial time on all padded inputs
`((c, N), ℓ)` (with `N, ℓ` in unary), and is composed with two unary doubling stages
`c ↦ (c, 2 ^ n) ↦ ((c, 2 ^ n), 2 ^ (2 ^ n))` via `ComputableInOWithOutput.unary_two_pow`.

Combining Theorem 7.18 with Exercise 7.12 (`PCPPReduction.toThreeOR`) immediately yields a 3-query
exact-3-OR Long-Code PCPP reduction (`Cslib.PCP.longCodeThreeORPCPPReduction`).

## Main definitions

* `Cslib.PCP.longCodePCPPDesc`: explicit 3-query, length-`2^(2^n)` Long-Code PCPP description for
  a De Morgan Boolean circuit `c`.
* `Cslib.PCP.longCodePCPPReduction`: **Theorem 7.18** packaged as a
  `PCPPReduction 3 (fun c => 2 ^ (2 ^ c.1)) (1 / 1000)`.
* `Cslib.PCP.longCodeThreeORPCPPReduction`: exact-3-OR variant obtained via Exercise 7.12.

## Main results

* `Cslib.PCP.isPCPPFor_longCodePCPPDesc`: `longCodePCPPDesc c` is a valid PCPP system for
  `circuitProperty c` with rejection rate `1 / 1000`.
* `Cslib.PCP.computableInO_longCodePCPPDesc`: deterministic multi-tape TM time and space bound
  `O((|encCircuit 1 c| + 2 ^ (2 ^ c.1) + 1) ^ D)` for `longCodePCPPDesc`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.2 (Theorem 7.18, p. 183)][ODonnell2014]
-/

public section

namespace Cslib.PCP

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime
open Finset
open scoped BigOperators

/-! ### Fixed 3-query predicates and the 6 Condorcet vote triples -/

private def blrTable : List Bool :=
  [true, false, false, true, false, true, true, false]

private def naeTable : List Bool :=
  [false, true, true, true, true, true, true, false]

private def scTable : List Bool :=
  [false, true, true, false, false, true, true, false]

private theorem passesOn_blrTable (p₀ p₁ p₂ : ℕ) (σ : ℕ → Bool) :
    (⟨[p₀, p₁, p₂], blrTable⟩ : PCPPCheck).passesOn σ ↔ (σ p₀ ^^ σ p₁) = σ p₂ := by
  have hval : (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val =
      (σ p₀).toNat + 2 * (σ p₁).toNat + 4 * (σ p₂).toNat := by
    rw [BitString.val_equivFin_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
      pow_zero, pow_one, mul_one]
    ring
  change blrTable.getD
    (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val false = true ↔ _
  rw [hval]
  cases σ p₀ <;> cases σ p₁ <;> cases σ p₂ <;> decide

private theorem passesOn_naeTable (p₀ p₁ p₂ : ℕ) (σ : ℕ → Bool) :
    (⟨[p₀, p₁, p₂], naeTable⟩ : PCPPCheck).passesOn σ ↔ ¬(σ p₀ = σ p₁ ∧ σ p₁ = σ p₂) := by
  have hval : (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val =
      (σ p₀).toNat + 2 * (σ p₁).toNat + 4 * (σ p₂).toNat := by
    rw [BitString.val_equivFin_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
      pow_zero, pow_one, mul_one]
    ring
  change naeTable.getD
    (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val false = true ↔ _
  rw [hval]
  cases σ p₀ <;> cases σ p₁ <;> cases σ p₂ <;> decide

private theorem passesOn_scTable (p₀ p₁ p₂ : ℕ) (σ : ℕ → Bool) :
    (⟨[p₀, p₁, p₂], scTable⟩ : PCPPCheck).passesOn σ ↔ (σ p₀ ^^ σ p₁) = true := by
  have hval : (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val =
      (σ p₀).toNat + 2 * (σ p₁).toNat + 4 * (σ p₂).toNat := by
    rw [BitString.val_equivFin_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
      pow_zero, pow_one, mul_one]
    ring
  change scTable.getD
    (BitString.equivFin 3 fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)).val false = true ↔ _
  rw [hval]
  cases σ p₀ <;> cases σ p₁ <;> cases σ p₂ <;> decide

private def permOfFin6 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 2

private theorem bijective_permOfFin6 : Function.Bijective permOfFin6 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

private noncomputable def fin6EquivPerm : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective permOfFin6 bijective_permOfFin6

private def naeBit0 (d : ℕ) : Bool := (d == 0) || (d == 1) || (d == 3)
private def naeBit1 (d : ℕ) : Bool := (d == 0) || (d == 2) || (d == 4)
private def naeBit2 (d : ℕ) : Bool := (d == 3) || (d == 4) || (d == 5)

private theorem naeBit_eq_condorcet (c : Fin 3) (d : Fin 6) :
    (match c with | 0 => naeBit0 d.val | 1 => naeBit1 d.val | 2 => naeBit2 d.val) =
      decide (permOfFin6 d c < permOfFin6 d (c + 1)) := by
  fin_cases c <;> fin_cases d <;> decide

/-! ### Capped base-6 exponentiation and the Long-Code PCPP builder -/

private def cappedPow6 (cap N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc _ => min cap (6 * acc)) 1

private theorem min_mul6_step (cap acc : ℕ) :
    min cap (6 * min cap acc) = min cap (6 * acc) := by
  by_cases h : acc ≤ cap
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

private theorem cappedPow6_eq {cap : ℕ} (hcap : 1 ≤ cap) (N : ℕ) :
    cappedPow6 cap N = min cap (6 ^ N) := by
  induction N with
  | zero =>
    simp [cappedPow6, hcap]
  | succ N ih =>
    rw [cappedPow6, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change min cap (6 * cappedPow6 cap N) = min cap (6 ^ (N + 1))
    rw [ih, min_mul6_step, pow_succ']

private theorem cappedPow6_le (cap N : ℕ) : cappedPow6 cap N ≤ cap + 1 := by
  rcases Nat.eq_zero_or_pos cap with rfl | hcap
  · cases N with
    | zero => simp [cappedPow6]
    | succ N =>
      rw [cappedPow6, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp
  · rw [cappedPow6_eq hcap]
    exact (Nat.min_le_left _ _).trans (Nat.le_succ _)

private theorem cappedPow6_eq_pow (N : ℕ) : cappedPow6 ((2 ^ N) * (2 ^ N) * (2 ^ N)) N = 6 ^ N := by
  have hcap : 1 ≤ (2 ^ N) * (2 ^ N) * (2 ^ N) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos N) (Nat.two_pow_pos N)) (Nat.two_pow_pos N)
  rw [cappedPow6_eq hcap]
  have hle : 6 ^ N ≤ (2 ^ N) * (2 ^ N) * (2 ^ N) := by
    have h8 : (2 ^ N) * (2 ^ N) * (2 ^ N) = 8 ^ N := by
      rw [show (8 : ℕ) = 2 * 2 * 2 by rfl, Nat.mul_pow, Nat.mul_pow]
    rw [h8]
    exact Nat.pow_le_pow_left (by omega) N
  exact Nat.min_eq_right hle

private def blrChecksRaw (n ℓ : ℕ) : List PCPPCheck :=
  (List.range ℓ).flatMap fun x =>
    (List.range ℓ).map fun y => ⟨[n + x, n + y, n + (x ^^^ y)], blrTable⟩

private def naeChecksRaw (n N B : ℕ) : List PCPPCheck :=
  (List.range B).map fun idx =>
    let ds := Cslib.Radix.baseDigits 6 N idx
    let v0 := BitString.binaryValue (ds.map naeBit0).reverse
    let v1 := BitString.binaryValue (ds.map naeBit1).reverse
    let v2 := BitString.binaryValue (ds.map naeBit2).reverse
    ⟨[n + v0, n + v1, n + v2], naeTable⟩

private def circuitTruthTableNat (c : Σ n, Circuit signature n 1) (N : ℕ) : ℕ :=
  BitString.binaryValue
    ((List.range N).map fun k =>
      c.2.eval interpretation (BitString.ofList c.1 (BitString.lowBits c.1 k)) 0).reverse

private def scChecksRaw (c : Σ n, Circuit signature n 1) (N ℓ : ℕ) : List PCPPCheck :=
  let indS := circuitTruthTableNat c N
  (List.range ℓ).map fun y => ⟨[c.1 + y, c.1 + (indS ^^^ y), c.1 + y], scTable⟩

private def projNat (N j : ℕ) : ℕ :=
  BitString.binaryValue ((List.range N).map fun k => k.testBit j).reverse

private def lcChecksRaw (n N ℓ : ℕ) : List PCPPCheck :=
  (List.range n).flatMap fun j =>
    let pj := projNat N j
    (List.range ℓ).map fun y => ⟨[j, n + y, n + (pj ^^^ y)], blrTable⟩

private def longCodePCPPDescPadded (p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ) : PCPPDesc :=
  let c := p.1.1
  let n := c.1
  let N := p.1.2
  let ℓ := p.2
  if n = 0 then
    let out0 := c.2.eval interpretation (BitString.ofList c.1 []) 0
    ⟨0, 2, 3, [⟨[0, 0, 0], List.replicate 8 out0⟩]⟩
  else
    let B := cappedPow6 (ℓ * ℓ * ℓ) N
    let checks :=
      (blrChecksRaw n ℓ).flatMap (List.replicate (n * B)) ++
      (naeChecksRaw n N B).flatMap (List.replicate (n * (ℓ * ℓ))) ++
      (scChecksRaw c N ℓ).flatMap (List.replicate (2 * n * ℓ * B)) ++
      (lcChecksRaw n N ℓ).flatMap (List.replicate (4 * ℓ * B))
    ⟨n, ℓ, 3, checks⟩

/-- **Long-Code PCPP description** [O'Donnell, Theorem 7.18, p. 183][ODonnell2014]: explicit
3-query, proof-length-`2 ^ (2 ^ c.1)` PCPP description for a De Morgan Boolean circuit `c`,
realizing the Long-Code PCPP test (`Cslib.BitString.longCodePcppTest`) with exact weights. -/
def longCodePCPPDesc (c : Σ n, Circuit signature n 1) : PCPPDesc :=
  longCodePCPPDescPadded ((c, 2 ^ c.1), 2 ^ (2 ^ c.1))

/-! ### Structural properties and well-formedness -/

/-- `longCodePCPPDesc c` has `numInputs = c.1`. -/
@[simp]
theorem numInputs_longCodePCPPDesc (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).numInputs = c.1 := by
  unfold longCodePCPPDesc longCodePCPPDescPadded
  dsimp only
  split_ifs with h0
  · exact h0.symm
  · rfl

/-- `longCodePCPPDesc c` has `proofLen = 2 ^ (2 ^ c.1)`. -/
@[simp]
theorem proofLen_longCodePCPPDesc (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).proofLen = 2 ^ (2 ^ c.1) := by
  unfold longCodePCPPDesc longCodePCPPDescPadded
  dsimp only
  split_ifs with h0
  · have h2 : 2 ^ (2 ^ c.1) = 2 := by rw [h0]; rfl
    exact h2.symm
  · rfl

/-- `longCodePCPPDesc c` has `arity = 3`. -/
@[simp]
theorem arity_longCodePCPPDesc (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).arity = 3 := by
  unfold longCodePCPPDesc longCodePCPPDescPadded
  dsimp only
  split_ifs <;> rfl

private theorem length_blrChecksRaw (n ℓ : ℕ) : (blrChecksRaw n ℓ).length = ℓ * ℓ := by
  simp [blrChecksRaw, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem length_naeChecksRaw (n N B : ℕ) : (naeChecksRaw n N B).length = B := by
  simp [naeChecksRaw]

private theorem length_scChecksRaw (c : Σ n, Circuit signature n 1) (N ℓ : ℕ) :
    (scChecksRaw c N ℓ).length = ℓ := by
  simp [scChecksRaw]

private theorem length_lcChecksRaw (n N ℓ : ℕ) : (lcChecksRaw n N ℓ).length = n * ℓ := by
  simp [lcChecksRaw, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem length_flatMap_replicate {α : Type*} (l : List α) (k : ℕ) :
    (l.flatMap (List.replicate k)).length = l.length * k := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem countP_flatMap_replicate {α : Type*} (l : List α) (k : ℕ) (p : α → Bool) :
    (l.flatMap (List.replicate k)).countP p = k * l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_replicate, ih, List.countP_cons]
    cases p a
    · simp
    · simp; ring

private theorem binaryValue_reverse_lt {bs : List Bool} {N : ℕ} (h : bs.length = N) :
    BitString.binaryValue bs.reverse < 2 ^ N := by
  have := BitString.binaryValue_lt_two_pow bs.reverse
  rwa [List.length_reverse, h] at this

private theorem testBit_binaryValue_reverse {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    (BitString.binaryValue bs.reverse).testBit i = bs[i] := by
  set a := BitString.binaryValue bs.reverse
  have ha : a < 2 ^ bs.length := binaryValue_reverse_lt rfl
  have hbw : BitString.binaryWord bs.length a = bs.reverse := by
    apply BitString.binaryValue_injective_of_length_eq
    · rw [BitString.length_binaryWord ha, List.length_reverse]
    · rw [BitString.binaryValue_binaryWord]
  have hlow : BitString.lowBits bs.length a = bs := by
    rw [← BitString.binaryWord_reverse_eq_lowBits ha, hbw, List.reverse_reverse]
  have hget := congrArg (fun l => l[i]?) hlow
  simp only [BitString.lowBits, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, List.getElem?_eq_getElem hi, Option.some.injEq] at hget
  exact hget

private theorem wellFormed_longCodePCPPDesc_check (c : Σ n, Circuit signature n 1)
    {chk : PCPPCheck}
    (hchk : chk ∈
      (blrChecksRaw c.1 (2 ^ (2 ^ c.1))).flatMap (List.replicate (c.1 * 6 ^ (2 ^ c.1))) ++
      (naeChecksRaw c.1 (2 ^ c.1) (6 ^ (2 ^ c.1))).flatMap
        (List.replicate (c.1 * ((2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1))))) ++
      (scChecksRaw c (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (2 * c.1 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1))) ++
      (lcChecksRaw c.1 (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (4 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1)))) :
    chk.queries.length = 3 ∧
      (∀ p ∈ chk.queries, p < c.1 + 2 ^ (2 ^ c.1)) ∧
      chk.truthTable.length = 2 ^ 3 := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_replicate] at hchk
  rcases hchk with (((⟨chk', h1, _, rfl⟩ | ⟨chk', h2, _, rfl⟩) |
    ⟨chk', h3, _, rfl⟩) | ⟨chk', h4, _, rfl⟩)
  · obtain ⟨x, hx, h1⟩ := List.mem_flatMap.mp h1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
    have hxor : x ^^^ y < 2 ^ (2 ^ c.1) :=
      Nat.xor_lt_two_pow (List.mem_range.mp hx) (List.mem_range.mp hy)
    refine ⟨rfl, fun p hp => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    rcases hp with rfl | rfl | rfl <;> omega
  · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp h2
    have hlen : (Cslib.Radix.baseDigits 6 (2 ^ c.1) idx).length = 2 ^ c.1 :=
      Cslib.Radix.length_baseDigits 6 (2 ^ c.1) idx
    have hv0 : BitString.binaryValue
        ((Cslib.Radix.baseDigits 6 (2 ^ c.1) idx).map naeBit0).reverse < 2 ^ (2 ^ c.1) :=
      binaryValue_reverse_lt (by simp [hlen])
    have hv1 : BitString.binaryValue
        ((Cslib.Radix.baseDigits 6 (2 ^ c.1) idx).map naeBit1).reverse < 2 ^ (2 ^ c.1) :=
      binaryValue_reverse_lt (by simp [hlen])
    have hv2 : BitString.binaryValue
        ((Cslib.Radix.baseDigits 6 (2 ^ c.1) idx).map naeBit2).reverse < 2 ^ (2 ^ c.1) :=
      binaryValue_reverse_lt (by simp [hlen])
    refine ⟨rfl, fun p hp => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h3
    have hind : circuitTruthTableNat c (2 ^ c.1) < 2 ^ (2 ^ c.1) :=
      binaryValue_reverse_lt (by simp)
    have hxor : circuitTruthTableNat c (2 ^ c.1) ^^^ y < 2 ^ (2 ^ c.1) :=
      Nat.xor_lt_two_pow hind (List.mem_range.mp hy)
    refine ⟨rfl, fun p hp => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hy' := List.mem_range.mp hy
    rcases hp with rfl | rfl | rfl <;> omega
  · obtain ⟨j, hj, h4⟩ := List.mem_flatMap.mp h4
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h4
    have hpj : projNat (2 ^ c.1) j < 2 ^ (2 ^ c.1) := binaryValue_reverse_lt (by simp)
    have hxor : projNat (2 ^ c.1) j ^^^ y < 2 ^ (2 ^ c.1) :=
      Nat.xor_lt_two_pow hpj (List.mem_range.mp hy)
    refine ⟨rfl, fun p hp => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hj' := List.mem_range.mp hj
    have hy' := List.mem_range.mp hy
    rcases hp with rfl | rfl | rfl <;> omega

private theorem wellFormed_longCodePCPPDesc (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).WellFormed := by
  unfold longCodePCPPDesc longCodePCPPDescPadded
  dsimp only
  split_ifs with h0
  · refine ⟨by simp, fun chk hchk => ?_⟩
    rw [List.mem_singleton.mp hchk]
    refine ⟨rfl, fun p hp => ?_, by simp⟩
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  · have hB : cappedPow6 ((2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1))) (2 ^ c.1) =
        6 ^ (2 ^ c.1) := cappedPow6_eq_pow (2 ^ c.1)
    have hne : ((blrChecksRaw c.1 (2 ^ (2 ^ c.1))).flatMap (List.replicate (c.1 * 6 ^ (2 ^ c.1))) ++
        (naeChecksRaw c.1 (2 ^ c.1) (6 ^ (2 ^ c.1))).flatMap
          (List.replicate (c.1 * ((2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1))))) ++
        (scChecksRaw c (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
          (List.replicate (2 * c.1 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1))) ++
        (lcChecksRaw c.1 (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
          (List.replicate (4 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1)))) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_nil, length_flatMap_replicate,
        length_blrChecksRaw] at hlen
      have hpos : 0 < (2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1)) * (c.1 * 6 ^ (2 ^ c.1)) := by
        have hn_pos : 0 < c.1 := Nat.pos_of_ne_zero h0
        positivity
      omega
    refine ⟨hB.symm ▸ hne, fun chk hchk => ?_⟩
    rw [hB] at hchk
    exact wellFormed_longCodePCPPDesc_check c hchk

/-! ### Exact acceptance-probability equality with `longCodePcppTest` -/

private noncomputable def funcEquivFin (n : ℕ) :
    ((Fin n → Bool) → Bool) ≃ Fin (2 ^ (2 ^ n)) :=
  (Equiv.arrowCongr (BitString.equivFin n) (Equiv.refl Bool)).trans
    (BitString.equivFin (2 ^ n))

private theorem funcEquivFin_symm_apply (n : ℕ) (k : Fin (2 ^ (2 ^ n))) (x : Fin n → Bool) :
    (funcEquivFin n).symm k x = k.val.testBit (BitString.equivFin n x).val := by
  simp only [funcEquivFin, Equiv.symm_trans_apply]
  exact BitString.equivFin_symm_apply k (BitString.equivFin n x)

private theorem funcEquivFin_add (n : ℕ) (f g : (Fin n → Bool) → Bool) :
    (funcEquivFin n (f + g)).val = (funcEquivFin n f).val ^^^ (funcEquivFin n g).val := by
  have hlt : (funcEquivFin n f).val ^^^ (funcEquivFin n g).val < 2 ^ (2 ^ n) :=
    Nat.xor_lt_two_pow (funcEquivFin n f).isLt (funcEquivFin n g).isLt
  have hfin : funcEquivFin n (f + g) =
      ⟨(funcEquivFin n f).val ^^^ (funcEquivFin n g).val, hlt⟩ := by
    apply (funcEquivFin n).symm.injective
    rw [Equiv.symm_apply_apply]
    funext x
    rw [funcEquivFin_symm_apply, Nat.testBit_xor, Pi.add_apply, Bool.add_eq_xor]
    have hf := funcEquivFin_symm_apply n (funcEquivFin n f) x
    have hg := funcEquivFin_symm_apply n (funcEquivFin n g) x
    rw [Equiv.symm_apply_apply] at hf hg
    rw [hf, hg]
  exact congrArg Fin.val hfin

private theorem ofList_lowBits_eq (n k : ℕ) (hk : k < 2 ^ n) :
    BitString.ofList n (BitString.lowBits n k) = (BitString.equivFin n).symm ⟨k, hk⟩ := by
  funext i
  rw [BitString.equivFin_symm_apply, BitString.ofList, BitString.lowBits,
    List.getD_eq_getElem _ false (by simp), List.getElem_map, List.getElem_range]

private theorem funcEquivFin_symm_circuitTruthTable (c : Σ n, Circuit signature n 1) :
    (funcEquivFin c.1).symm ⟨circuitTruthTableNat c (2 ^ c.1),
      binaryValue_reverse_lt (by simp)⟩ =
      fun x => decide (x ∈ Finset.univ.filter fun w => c.2.eval interpretation w 0 = true) := by
  funext x
  rw [funcEquivFin_symm_apply]
  have hx : (BitString.equivFin c.1 x).val < 2 ^ c.1 := (BitString.equivFin c.1 x).isLt
  have htb := testBit_binaryValue_reverse
    (bs := (List.range (2 ^ c.1)).map fun k =>
      c.2.eval interpretation (BitString.ofList c.1 (BitString.lowBits c.1 k)) 0)
    (i := (BitString.equivFin c.1 x).val) (by simp [hx])
  simp only [circuitTruthTableNat, htb, List.getElem_map, List.getElem_range]
  rw [ofList_lowBits_eq c.1 _ hx, Equiv.symm_apply_apply]
  simp

private theorem funcEquivFin_symm_projNat (n : ℕ) (j : Fin n) :
    (funcEquivFin n).symm ⟨projNat (2 ^ n) j.val, binaryValue_reverse_lt (by simp)⟩ =
      fun x => x j := by
  funext x
  rw [funcEquivFin_symm_apply]
  have hx : (BitString.equivFin n x).val < 2 ^ n := (BitString.equivFin n x).isLt
  have htb := testBit_binaryValue_reverse
    (bs := (List.range (2 ^ n)).map fun k => k.testBit j.val)
    (i := (BitString.equivFin n x).val) (by simp [hx])
  simp only [projNat, htb, List.getElem_map, List.getElem_range]
  exact BitString.testBit_equivFin x j

private theorem evalPos_add (n ℓ : ℕ) (w : Fin n → Bool) (pf : Fin ℓ → Bool)
    {k : ℕ} (hk : k < ℓ) : evalPos w pf (n + k) = pf ⟨k, hk⟩ := by
  have h1 : ¬(n + k < n) := by omega
  have h2 : n + k - n < ℓ := by omega
  simp only [evalPos, h1, h2, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left n k)

private theorem countP_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β)
    (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

private theorem sum_list_range (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem countP_range_eq_sum_fin (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).countP p : ℝ) = ∑ i : Fin m, if p i.val = true then (1 : ℝ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    simp only [List.countP_cons, List.countP_nil, Fin.val_castSucc, Fin.val_last]
    by_cases h : p m = true
    · simp [h]
    · simp [h]

private theorem countP_blrChecksRaw (n : ℕ) (w : Fin n → Bool)
    (pf : Fin (2 ^ (2 ^ n)) → Bool) :
    ((blrChecksRaw n (2 ^ (2 ^ n))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) / ((2 ^ (2 ^ n)) * (2 ^ (2 ^ n))) =
      (HadamardTester.blrTest (Fin n → Bool)).acceptProb (pf ∘ funcEquivFin n) := by
  have hcount : ((blrChecksRaw n (2 ^ (2 ^ n))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) =
      ∑ x : Fin (2 ^ (2 ^ n)), ∑ y : Fin (2 ^ (2 ^ n)),
        if (pf x ^^ pf y) = pf ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩
        then (1 : ℝ) else 0 := by
    rw [blrChecksRaw, countP_flatMap_eq_sum, Nat.cast_list_sum, List.map_map]
    change ((List.range (2 ^ (2 ^ n))).map fun x =>
      (((List.range (2 ^ (2 ^ n))).map fun y =>
          (⟨[n + x, n + y, n + (x ^^^ y)], blrTable⟩ : PCPPCheck)).countP
        (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ)).sum = _
    rw [sum_list_range]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [List.countP_map, countP_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.comp_def, decide_eq_true_eq, passesOn_blrTable,
      evalPos_add n (2 ^ (2 ^ n)) w pf x.isLt, evalPos_add n (2 ^ (2 ^ n)) w pf y.isLt,
      evalPos_add n (2 ^ (2 ^ n)) w pf (Nat.xor_lt_two_pow x.isLt y.isLt)]
  rw [hcount, LocalTest.acceptProb, Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)) : ℝ) =
      ((2 ^ (2 ^ n) : ℕ) : ℝ) * ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_congr (funcEquivFin n), Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  push_cast
  congr 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.prodCongr (funcEquivFin n) (funcEquivFin n)) _ _ ?_).symm
  rintro ⟨f, g⟩
  simp only [LocalTest.Passes, HadamardTester.blrTest, Matrix.cons_val, Function.comp_apply,
    Equiv.prodCongr_apply, Prod.map_apply]
  have hadd : funcEquivFin n (f + g) =
      ⟨(funcEquivFin n f).val ^^^ (funcEquivFin n g).val,
        Nat.xor_lt_two_pow (funcEquivFin n f).isLt (funcEquivFin n g).isLt⟩ :=
    Fin.ext (funcEquivFin_add n f g)
  exact ite_congr (by rw [hadd]) (fun _ => rfl) (fun _ => rfl)

private noncomputable def base6Equiv (N : ℕ) : Fin (6 ^ N) ≃ (Fin N → Fin 6) :=
  Equiv.ofBijective
    (fun idx k => ⟨Cslib.Radix.digit 6 idx.val k.val, Cslib.Radix.digit_lt (by omega) _ _⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => Fin.ext (Nat.eq_of_div_pow_mod_eq a.isLt b.isLt fun i hi => ?_), ?_⟩
      · have h := congrArg (fun f => (f ⟨i, hi⟩).val) hab
        simpa only [Cslib.Radix.digit_eq_div_pow_mod] using h
      · simp)

private noncomputable def naeEquiv (n : ℕ) :
    Fin (6 ^ (2 ^ n)) ≃ ((Fin n → Bool) → Equiv.Perm (Fin 3)) :=
  (base6Equiv (2 ^ n)).trans (Equiv.arrowCongr (BitString.equivFin n).symm fin6EquivPerm)

private theorem funcEquivFin_condorcetVotes (n : ℕ) (idx : Fin (6 ^ (2 ^ n))) (c : Fin 3) :
    (funcEquivFin n (condorcetVotes (naeEquiv n idx) c)).val =
      BitString.binaryValue
        ((Cslib.Radix.baseDigits 6 (2 ^ n) idx.val).map
          (match c with | 0 => naeBit0 | 1 => naeBit1 | 2 => naeBit2)).reverse := by
  let ds := Cslib.Radix.baseDigits 6 (2 ^ n) idx.val
  have hds : ds.length = 2 ^ n := Cslib.Radix.length_baseDigits 6 (2 ^ n) idx.val
  let v := BitString.binaryValue
    (ds.map (match c with | 0 => naeBit0 | 1 => naeBit1 | 2 => naeBit2)).reverse
  have hv : v < 2 ^ (2 ^ n) := binaryValue_reverse_lt (by simp [hds])
  have hfin : funcEquivFin n (condorcetVotes (naeEquiv n idx) c) = ⟨v, hv⟩ := by
    apply (funcEquivFin n).symm.injective
    rw [Equiv.symm_apply_apply]
    funext x
    rw [funcEquivFin_symm_apply]
    let k := BitString.equivFin n x
    have hk : k.val < ds.length := hds.symm ▸ k.isLt
    have htb := testBit_binaryValue_reverse
      (bs := ds.map (match c with | 0 => naeBit0 | 1 => naeBit1 | 2 => naeBit2))
      (i := k.val) (by simp [hk])
    change condorcetVotes (naeEquiv n idx) c x = v.testBit k.val
    rw [htb, List.getElem_map]
    have hget : ds[k.val] = Cslib.Radix.digit 6 idx.val k.val := by
      rw [← List.getD_eq_getElem ds 0 hk, Cslib.Radix.getD_baseDigits k.isLt,
        Cslib.Radix.digit_eq_div_pow_mod]
    rw [hget]
    have hcond := naeBit_eq_condorcet c
      ⟨Cslib.Radix.digit 6 idx.val k.val, Cslib.Radix.digit_lt (by omega) _ _⟩
    have hrhs : (match c with | 0 => naeBit0 | 1 => naeBit1 | 2 => naeBit2)
        (Cslib.Radix.digit 6 idx.val k.val) =
        decide (permOfFin6 ⟨Cslib.Radix.digit 6 idx.val k.val,
          Cslib.Radix.digit_lt (by omega) _ _⟩ c <
          permOfFin6 ⟨Cslib.Radix.digit 6 idx.val k.val,
            Cslib.Radix.digit_lt (by omega) _ _⟩ (c + 1)) := by
      fin_cases c <;> exact hcond
    rw [hrhs]
    simp only [condorcetVotes, naeEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.symm_symm, base6Equiv, fin6EquivPerm, Equiv.ofBijective_apply, k]
  exact congrArg Fin.val hfin

private theorem countP_naeChecksRaw (n : ℕ) (w : Fin n → Bool)
    (pf : Fin (2 ^ (2 ^ n)) → Bool) :
    ((naeChecksRaw n (2 ^ n) (6 ^ (2 ^ n))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) / (6 ^ (2 ^ n)) =
      (naeTest (Fin n → Bool)).acceptProb (pf ∘ funcEquivFin n) := by
  rw [naeChecksRaw, List.countP_map, countP_range_eq_sum_fin, LocalTest.acceptProb,
    Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card ((Fin n → Bool) → Equiv.Perm (Fin 3)) : ℝ) = (6 ^ (2 ^ n) : ℝ) := by
    rw [← Fintype.card_congr (naeEquiv n), Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv (naeEquiv n) _ _ fun idx => ?_
  have hlen : (Cslib.Radix.baseDigits 6 (2 ^ n) idx.val).length = 2 ^ n :=
    Cslib.Radix.length_baseDigits 6 (2 ^ n) idx.val
  have hv0 : BitString.binaryValue
      ((Cslib.Radix.baseDigits 6 (2 ^ n) idx.val).map naeBit0).reverse < 2 ^ (2 ^ n) :=
    binaryValue_reverse_lt (by simp [hlen])
  have hv1 : BitString.binaryValue
      ((Cslib.Radix.baseDigits 6 (2 ^ n) idx.val).map naeBit1).reverse < 2 ^ (2 ^ n) :=
    binaryValue_reverse_lt (by simp [hlen])
  have hv2 : BitString.binaryValue
      ((Cslib.Radix.baseDigits 6 (2 ^ n) idx.val).map naeBit2).reverse < 2 ^ (2 ^ n) :=
    binaryValue_reverse_lt (by simp [hlen])
  simp only [Function.comp_def, decide_eq_true_eq, passesOn_naeTable,
    evalPos_add n (2 ^ (2 ^ n)) w pf hv0, evalPos_add n (2 ^ (2 ^ n)) w pf hv1,
    evalPos_add n (2 ^ (2 ^ n)) w pf hv2, LocalTest.Passes, naeTest, Matrix.cons_val]
  have h0 : ⟨_, hv0⟩ = funcEquivFin n (condorcetVotes (naeEquiv n idx) 0) :=
    Fin.ext (funcEquivFin_condorcetVotes n idx 0).symm
  have h1 : ⟨_, hv1⟩ = funcEquivFin n (condorcetVotes (naeEquiv n idx) 1) :=
    Fin.ext (funcEquivFin_condorcetVotes n idx 1).symm
  have h2 : ⟨_, hv2⟩ = funcEquivFin n (condorcetVotes (naeEquiv n idx) 2) :=
    Fin.ext (funcEquivFin_condorcetVotes n idx 2).symm
  by_cases ha : ¬(pf (funcEquivFin n (condorcetVotes (naeEquiv n idx) 0)) =
      pf (funcEquivFin n (condorcetVotes (naeEquiv n idx) 1)) ∧
    pf (funcEquivFin n (condorcetVotes (naeEquiv n idx) 1)) =
      pf (funcEquivFin n (condorcetVotes (naeEquiv n idx) 2)))
  · have ha' := ha
    rw [← h0, ← h1, ← h2] at ha'
    simp only [ha, ha']
  · have ha' := ha
    rw [← h0, ← h1, ← h2] at ha'
    simp only [ha, ha', ↓reduceIte]

private theorem countP_scChecksRaw (c : Σ n, Circuit signature n 1) (w : Fin c.1 → Bool)
    (pf : Fin (2 ^ (2 ^ c.1)) → Bool) :
    ((scChecksRaw c (2 ^ c.1) (2 ^ (2 ^ c.1))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) / (2 ^ (2 ^ c.1)) =
      (selfCorrectTrueTest fun x : Fin c.1 → Bool =>
        decide (x ∈ Finset.univ.filter fun u => c.2.eval interpretation u 0 = true)).acceptProb
        (pf ∘ funcEquivFin c.1) := by
  have hind : circuitTruthTableNat c (2 ^ c.1) < 2 ^ (2 ^ c.1) :=
    binaryValue_reverse_lt (by simp)
  rw [scChecksRaw, List.countP_map, countP_range_eq_sum_fin, LocalTest.acceptProb,
    Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card ((Fin c.1 → Bool) → Bool) : ℝ) = (2 ^ (2 ^ c.1) : ℝ) := by
    rw [Fintype.card_congr (funcEquivFin c.1), Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  congr 1
  refine (Fintype.sum_equiv (funcEquivFin c.1) _ _ fun y => ?_).symm
  simp only [Function.comp_def, decide_eq_true_eq, passesOn_scTable,
    evalPos_add c.1 (2 ^ (2 ^ c.1)) w pf (funcEquivFin c.1 y).isLt,
    evalPos_add c.1 (2 ^ (2 ^ c.1)) w pf (Nat.xor_lt_two_pow hind (funcEquivFin c.1 y).isLt),
    LocalTest.Passes, selfCorrectTrueTest, Matrix.cons_val]
  have hind_eq : funcEquivFin c.1 (fun x : Fin c.1 → Bool =>
      decide (x ∈ Finset.univ.filter fun u => c.2.eval interpretation u 0 = true)) =
      ⟨circuitTruthTableNat c (2 ^ c.1), hind⟩ := by
    rw [← funcEquivFin_symm_circuitTruthTable c, Equiv.apply_symm_apply]
  have hadd : funcEquivFin c.1 ((fun x : Fin c.1 → Bool =>
      decide (x ∈ Finset.univ.filter fun u => c.2.eval interpretation u 0 = true)) + y) =
      ⟨circuitTruthTableNat c (2 ^ c.1) ^^^ (funcEquivFin c.1 y).val,
        Nat.xor_lt_two_pow hind (funcEquivFin c.1 y).isLt⟩ := by
    apply Fin.ext
    rw [funcEquivFin_add, hind_eq]
  exact ite_congr (by rw [hadd]) (fun _ => rfl) (fun _ => rfl)

private theorem countP_lcChecksRaw (n : ℕ) (w : Fin n → Bool)
    (pf : Fin (2 ^ (2 ^ n)) → Bool) :
    ((lcChecksRaw n (2 ^ n) (2 ^ (2 ^ n))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) / (n * (2 ^ (2 ^ n))) =
      (localCorrectConsistencyTest (fun j (y : Fin n → Bool) => y j)).acceptProb
        (Sum.elim w (pf ∘ funcEquivFin n)) := by
  have hcount : ((lcChecksRaw n (2 ^ n) (2 ^ (2 ^ n))).countP
      (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) =
      ∑ j : Fin n, ∑ y : Fin (2 ^ (2 ^ n)),
        if (pf y ^^ pf ⟨projNat (2 ^ n) j.val ^^^ y.val,
            Nat.xor_lt_two_pow (binaryValue_reverse_lt (by simp)) y.isLt⟩) = w j
        then (1 : ℝ) else 0 := by
    rw [lcChecksRaw, countP_flatMap_eq_sum, Nat.cast_list_sum, List.map_map]
    change ((List.range n).map fun j =>
      (((List.range (2 ^ (2 ^ n))).map fun y =>
          (⟨[j, n + y, n + (projNat (2 ^ n) j ^^^ y)], blrTable⟩ : PCPPCheck)).countP
        (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ)).sum = _
    rw [sum_list_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.countP_map, countP_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpj : projNat (2 ^ n) j.val < 2 ^ (2 ^ n) := binaryValue_reverse_lt (by simp)
    have hxor : projNat (2 ^ n) j.val ^^^ y.val < 2 ^ (2 ^ n) := Nat.xor_lt_two_pow hpj y.isLt
    have hw : evalPos w pf j.val = w j := by simp only [evalPos, j.isLt, ↓reduceDIte]
    simp only [Function.comp_def, decide_eq_true_eq, passesOn_blrTable, hw,
      evalPos_add n (2 ^ (2 ^ n)) w pf y.isLt, evalPos_add n (2 ^ (2 ^ n)) w pf hxor]
    refine if_congr ?_ rfl rfl
    cases w j <;> cases pf y <;> cases pf ⟨projNat (2 ^ n) j.val ^^^ y.val, hxor⟩ <;> decide
  rw [hcount, LocalTest.acceptProb, Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (Fin n × ((Fin n → Bool) → Bool)) : ℝ) =
      (n : ℝ) * (2 ^ (2 ^ n) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (funcEquivFin n), Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin n)) (funcEquivFin n)) _ _ ?_).symm
  rintro ⟨j, y⟩
  simp only [LocalTest.Passes, localCorrectConsistencyTest, Matrix.cons_val,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply]
  have hproj : funcEquivFin n (fun z : Fin n → Bool => z j) =
      ⟨projNat (2 ^ n) j.val, binaryValue_reverse_lt (by simp)⟩ := by
    rw [← funcEquivFin_symm_projNat n j, Equiv.apply_symm_apply]
  have hadd : funcEquivFin n ((fun z : Fin n → Bool => z j) + y) =
      ⟨projNat (2 ^ n) j.val ^^^ (funcEquivFin n y).val,
        Nat.xor_lt_two_pow (binaryValue_reverse_lt (by simp)) (funcEquivFin n y).isLt⟩ := by
    apply Fin.ext
    rw [funcEquivFin_add, hproj]
  exact ite_congr (by rw [hadd]) (fun _ => rfl) (fun _ => rfl)

private theorem acceptProb_longCodePcppTest_decomp {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (S : Finset (ι → Bool)) (w : ι → Bool) (pf : ((ι → Bool) → Bool) → Bool) :
    (longCodePcppTest S).acceptProb (Sum.elim w pf) =
      (1 / 8 : ℝ) * (HadamardTester.blrTest (ι → Bool)).acceptProb pf +
      (1 / 8 : ℝ) * (naeTest (ι → Bool)).acceptProb pf +
      (1 / 4 : ℝ) * (selfCorrectTrueTest fun x => decide (x ∈ S)).acceptProb pf +
      (1 / 2 : ℝ) * (localCorrectConsistencyTest (fun j y => y j)).acceptProb (Sum.elim w pf) := by
  have h1 : (longCodePcppTest S).acceptProb (Sum.elim w pf) =
      ((dictatorSubclassTest S).acceptProb pf +
        (localCorrectConsistencyTest (fun j y => y j)).acceptProb (Sum.elim w pf)) / 2 := by
    rw [longCodePcppTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_snd]
    rw [LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_map]
    rfl
  have h2 : (dictatorSubclassTest S).acceptProb pf =
      ((blrPlusNaeTest (ι → Bool)).acceptProb pf +
        (selfCorrectTrueTest fun x => decide (x ∈ S)).acceptProb pf) / 2 := by
    rw [dictatorSubclassTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_padQueries]
  have h3 : (blrPlusNaeTest (ι → Bool)).acceptProb pf =
      ((HadamardTester.blrTest (ι → Bool)).acceptProb pf +
        (naeTest (ι → Bool)).acceptProb pf) / 2 := by
    rw [blrPlusNaeTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd]
  rw [h1, h2, h3]
  ring

private theorem acceptProb_longCodePCPPDesc_pos (c : Σ n, Circuit signature n 1) (hn : c.1 ≠ 0)
    (w : Fin c.1 → Bool) (pf : Fin (2 ^ (2 ^ c.1)) → Bool) :
    ((longCodePCPPDesc c).toLocalTest (wellFormed_longCodePCPPDesc c)).acceptProb
        (Sum.elim (w ∘ Fin.cast (numInputs_longCodePCPPDesc c))
          (pf ∘ Fin.cast (proofLen_longCodePCPPDesc c))) =
      (longCodePcppTest (Finset.univ.filter fun u : Fin c.1 → Bool =>
          c.2.eval interpretation u 0 = true)).acceptProb
        (Sum.elim w (pf ∘ funcEquivFin c.1)) := by
  have : Nonempty (Fin c.1) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hwf := wellFormed_longCodePCPPDesc c
  rw [acceptProb_toLocalTest_eq_countP _ hwf]
  have hchecks : (longCodePCPPDesc c).checks =
      (blrChecksRaw c.1 (2 ^ (2 ^ c.1))).flatMap (List.replicate (c.1 * 6 ^ (2 ^ c.1))) ++
      (naeChecksRaw c.1 (2 ^ c.1) (6 ^ (2 ^ c.1))).flatMap
        (List.replicate (c.1 * ((2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1))))) ++
      (scChecksRaw c (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (2 * c.1 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1))) ++
      (lcChecksRaw c.1 (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (4 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1))) := by
    simp only [longCodePCPPDesc, longCodePCPPDescPadded, hn, ↓reduceIte, cappedPow6_eq_pow]
  have heval : evalPos (w ∘ Fin.cast (numInputs_longCodePCPPDesc c))
      (pf ∘ Fin.cast (proofLen_longCodePCPPDesc c)) = evalPos w pf := by
    funext p
    simp only [evalPos, numInputs_longCodePCPPDesc, proofLen_longCodePCPPDesc,
      Function.comp_apply]
    split_ifs <;> rfl
  rw [hchecks, heval]
  have hlen : (((blrChecksRaw c.1 (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (c.1 * 6 ^ (2 ^ c.1))) ++
      (naeChecksRaw c.1 (2 ^ c.1) (6 ^ (2 ^ c.1))).flatMap
        (List.replicate (c.1 * ((2 ^ (2 ^ c.1)) * (2 ^ (2 ^ c.1))))) ++
      (scChecksRaw c (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (2 * c.1 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1))) ++
      (lcChecksRaw c.1 (2 ^ c.1) (2 ^ (2 ^ c.1))).flatMap
        (List.replicate (4 * (2 ^ (2 ^ c.1)) * 6 ^ (2 ^ c.1)))).length : ℝ) =
      8 * (c.1 : ℝ) * (2 ^ (2 ^ c.1) : ℝ) * (2 ^ (2 ^ c.1) : ℝ) * (6 ^ (2 ^ c.1) : ℝ) := by
    simp only [List.length_append, length_flatMap_replicate, length_blrChecksRaw,
      length_naeChecksRaw, length_scChecksRaw, length_lcChecksRaw]
    push_cast
    ring
  rw [hlen, List.countP_append, List.countP_append, List.countP_append,
    countP_flatMap_replicate, countP_flatMap_replicate, countP_flatMap_replicate,
    countP_flatMap_replicate]
  rw [acceptProb_longCodePcppTest_decomp, ← countP_blrChecksRaw c.1 w pf,
    ← countP_naeChecksRaw c.1 w pf, ← countP_scChecksRaw c w pf, ← countP_lcChecksRaw c.1 w pf]
  have hn_pos : (c.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hℓ_pos : (2 ^ (2 ^ c.1) : ℝ) ≠ 0 := by positivity
  have hB_pos : (6 ^ (2 ^ c.1) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem isPCPPFor_longCodePCPPDesc_zero (c : Σ n, Circuit signature n 1) (h0 : c.1 = 0) :
    (longCodePCPPDesc c).IsPCPPFor
      {w | w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm ∈ circuitProperty c} (1 / 1000) := by
  have hchecks : (longCodePCPPDesc c).checks =
      [⟨[0, 0, 0], List.replicate 8 (c.2.eval interpretation (BitString.ofList c.1 []) 0)⟩] := by
    simp only [longCodePCPPDesc, longCodePCPPDescPadded, h0, ↓reduceIte]
  refine ⟨wellFormed_longCodePCPPDesc c, ⟨by norm_num, ?_, ?_⟩⟩
  · intro w hw
    refine ⟨fun _ => false, ?_⟩
    rw [acceptProb_toLocalTest_eq_countP _ (wellFormed_longCodePCPPDesc c)]
    have hout : c.2.eval interpretation (BitString.ofList c.1 []) 0 = true := by
      have heq : BitString.ofList c.1 [] = w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm := by
        funext i
        have hi : i.val < c.1 := i.isLt
        omega
      rw [heq]
      exact hw
    rw [hchecks, hout]
    simp only [List.countP_cons, List.countP_nil, List.length_singleton, Nat.cast_one, div_one]
    have hpass : (⟨[0, 0, 0], List.replicate 8 true⟩ : PCPPCheck).passesOn
        (evalPos w (fun _ : Fin (longCodePCPPDesc c).proofLen => false)) := by
      change (List.replicate 8 true).getD _ false = true
      rw [List.getD_eq_getElem _ false (by simp)]
      simp only [List.getElem_replicate]
    simp only [hpass, decide_true, ↓reduceIte, Nat.zero_add, Nat.cast_one]
  · intro w pf ε hε0 hε1 hacc
    rw [acceptProb_toLocalTest_eq_countP _ (wellFormed_longCodePCPPDesc c)] at hacc
    by_cases hout : c.2.eval interpretation (BitString.ofList c.1 []) 0 = true
    · refine ⟨w, ?_, by simp [hε0]⟩
      have heq : w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm = BitString.ofList c.1 [] := by
        funext i
        have hi : i.val < c.1 := i.isLt
        omega
      change c.2.eval interpretation (w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm) 0 = true
      rw [heq]
      exact hout
    · have houtf : c.2.eval interpretation (BitString.ofList c.1 []) 0 = false :=
        Bool.eq_false_iff.mpr hout
      rw [hchecks, houtf] at hacc
      have hfail : ¬(⟨[0, 0, 0], List.replicate 8 false⟩ : PCPPCheck).passesOn (evalPos w pf) := by
        change (List.replicate 8 false).getD _ false ≠ true
        rw [List.getD_eq_getElem _ false (by simp)]
        simp only [List.getElem_replicate]
        decide
      simp only [List.countP_cons, List.countP_nil, hfail, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_singleton, Nat.cast_one] at hacc
      linarith

private theorem isPCPPFor_longCodePCPPDesc_sound_pos (c : Σ n, Circuit signature n 1)
    (h0 : c.1 ≠ 0) (w : Fin (longCodePCPPDesc c).numInputs → Bool)
    (pf : Fin (longCodePCPPDesc c).proofLen → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hacc : 1 - (1 / 1000 : ℝ) * ε ≤
      ((longCodePCPPDesc c).toLocalTest (wellFormed_longCodePCPPDesc c)).acceptProb
        (Sum.elim w pf)) :
    ∃ w' ∈ {w : Fin (longCodePCPPDesc c).numInputs → Bool |
        w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm ∈ circuitProperty c},
      (hammingDist w w' : ℝ) / Fintype.card (Fin (longCodePCPPDesc c).numInputs) ≤ ε := by
  have : Nonempty (Fin c.1) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
  set S : Finset (Fin c.1 → Bool) :=
    Finset.univ.filter fun u => c.2.eval interpretation u 0 = true
  have hPCPP := isPCPP_longCodePcppTest S
  let w₀ : Fin c.1 → Bool := w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm
  let pf₀ : Fin (2 ^ (2 ^ c.1)) → Bool := pf ∘ Fin.cast (proofLen_longCodePCPPDesc c).symm
  have hcomp := acceptProb_longCodePCPPDesc_pos c h0 w₀ pf₀
  have hcast_eq : Sum.elim (w₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c))
      (pf₀ ∘ Fin.cast (proofLen_longCodePCPPDesc c)) = Sum.elim w pf := by
    funext s
    cases s <;> rfl
  rw [hcast_eq] at hcomp
  rw [hcomp] at hacc
  obtain ⟨w'₀, hw'₀, hdist⟩ := hPCPP.sound w₀ (pf₀ ∘ funcEquivFin c.1) ε hε0 hε1 hacc
  refine ⟨w'₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c), ?_, ?_⟩
  · have hw'S : w'₀ ∈ S := hw'₀
    have hw'eval : c.2.eval interpretation w'₀ 0 = true := (Finset.mem_filter.mp hw'S).2
    have hcomp_w : (w'₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c)) ∘
        Fin.cast (numInputs_longCodePCPPDesc c).symm = w'₀ := by
      funext i
      rfl
    change c.2.eval interpretation
      ((w'₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c)) ∘
        Fin.cast (numInputs_longCodePCPPDesc c).symm) 0 = true
    rw [hcomp_w]
    exact hw'eval
  · have hhd : hammingDist w (w'₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c)) =
        hammingDist w₀ w'₀ := by
      simp only [hammingDist, w₀]
      refine Finset.card_bij (fun i _ => Fin.cast (numInputs_longCodePCPPDesc c) i)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi)
        (fun _ _ _ _ h => Fin.cast_injective _ h)
        (fun j hj => ⟨Fin.cast (numInputs_longCodePCPPDesc c).symm j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj, by simp⟩)
    rw [hhd, Fintype.card_fin, numInputs_longCodePCPPDesc]
    simpa only [Fintype.card_fin] using hdist

/-- **Correctness of `longCodePCPPDesc`** [O'Donnell, Theorem 7.18, p. 183][ODonnell2014]: for
every De Morgan Boolean circuit `c`, `longCodePCPPDesc c` is a valid 3-query, length-`2 ^ (2 ^ c.1)`
PCPP system for `circuitProperty c` with rejection rate `1 / 1000`. -/
theorem isPCPPFor_longCodePCPPDesc (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).IsPCPPFor
      {w | w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm ∈ circuitProperty c} (1 / 1000) := by
  by_cases h0 : c.1 = 0
  · exact isPCPPFor_longCodePCPPDesc_zero c h0
  · have : Nonempty (Fin c.1) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
    set S : Finset (Fin c.1 → Bool) :=
      Finset.univ.filter fun u => c.2.eval interpretation u 0 = true
    have hPCPP := isPCPP_longCodePcppTest S
    refine ⟨wellFormed_longCodePCPPDesc c, ⟨by norm_num, ?_, ?_⟩⟩
    · intro w hw
      let w₀ : Fin c.1 → Bool := w ∘ Fin.cast (numInputs_longCodePCPPDesc c).symm
      have hwS : w₀ ∈ (S : Set (Fin c.1 → Bool)) := by
        have hw' : c.2.eval interpretation w₀ 0 = true := hw
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hw'
      obtain ⟨pf', hacc'⟩ := hPCPP.complete w₀ hwS
      refine ⟨(pf' ∘ (funcEquivFin c.1).symm) ∘ Fin.cast (proofLen_longCodePCPPDesc c), ?_⟩
      have hcomp := acceptProb_longCodePCPPDesc_pos c h0 w₀ (pf' ∘ (funcEquivFin c.1).symm)
      have hw_eq : w₀ ∘ Fin.cast (numInputs_longCodePCPPDesc c) = w := by
        funext i
        rfl
      have hpf_eq : (pf' ∘ (funcEquivFin c.1).symm) ∘ funcEquivFin c.1 = pf' := by
        funext g
        simp
      rw [hw_eq, hpf_eq, hacc'] at hcomp
      exact hcomp
    · intro w pf ε hε0 hε1 hacc
      exact isPCPPFor_longCodePCPPDesc_sound_pos c h0 w pf hε0 hε1 hacc

/-! ### Polynomial-time computability on padded inputs and double-exponential TM bound -/

private theorem computableInPolyTime_cappedPow6 :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedPow6 p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => min q.1.1 (6 * q.1.2))
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
    polytime
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encUnary)
    (par := Prod.fst) (list := fun p => List.range p.2)
    (step := fun cap acc _ => min cap (6 * acc))
    (fst encUnary encUnary) (range.comp (snd encUnary encUnary)) (const 1) hstep
    (B := fun p => p.1 + 1)
    (by
      have h1 := (fst encUnary encUnary).polyBounded_length
      have hadd := h1.add (.const 1)
      simpa only [encUnary_apply, List.length_replicate] using hadd)
    (fun p i _ => by
      simp only [encUnary_apply, List.length_replicate]
      have htake : (List.range p.2).take i = List.range (min i p.2) := List.take_range
      rw [htake]
      exact cappedPow6_le p.1 (min i p.2))

private theorem computableInPolyTime_mkCheck3 {α : Type} {encIn : α ↪ List Bool}
    {p₀ p₁ p₂ : α → ℕ} {tbl : α → List Bool}
    (h0 : ComputableInPolyTime p₀ encIn encNat)
    (h1 : ComputableInPolyTime p₁ encIn encNat)
    (h2 : ComputableInPolyTime p₂ encIn encNat)
    (ht : ComputableInPolyTime tbl encIn encBits) :
    ComputableInPolyTime (fun x => (⟨[p₀ x, p₁ x, p₂ x], tbl x⟩ : PCPPCheck))
      encIn encPCPPCheck := by
  have hqs : ComputableInPolyTime (fun x => [p₀ x, p₁ x, p₂ x]) encIn (encList encNat) := by
    polytime
  exact (of_eq (f := fun p : List ℕ × List Bool => (⟨p.1, p.2⟩ : PCPPCheck))
    (encIn := encProd (encList encNat) encBits) (encOut := encPCPPCheck) fun _ => rfl).comp
    (hqs.prod ht)

private theorem computableInPolyTime_blrChecksRaw :
    ComputableInPolyTime (fun p : ℕ × ℕ => blrChecksRaw p.1 p.2)
      (encProd encUnary encUnary) (encList encPCPPCheck) := by
  let E := encProd encUnary encUnary
  let E1 := encProd E encNat
  let E2 := encProd E1 encNat
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2) E (encList encNat) :=
    range_binary' (snd encUnary encUnary)
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        (⟨[q.1.1.1 + q.1.2, q.1.1.1 + q.2, q.1.1.1 + (q.1.2 ^^^ q.2)], blrTable⟩ : PCPPCheck))
      E2 encPCPPCheck := by
    have hn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) E2 encNat :=
      unary_to_binary.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hx : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) E2 encNat :=
      (snd _ _).comp (fst _ _)
    have hy : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) E2 encNat := snd _ _
    have hxor : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 ^^^ q.2) E2 encNat :=
      binary_xor' hx hy
    exact computableInPolyTime_mkCheck3
      (binary_add' hn hx) (binary_add' hn hy) (binary_add' hn hxor) (const blrTable)
  have hrow := mapWithInput (f := fun (q : (ℕ × ℕ) × ℕ) (y : ℕ) =>
      (⟨[q.1.1 + q.2, q.1.1 + y, q.1.1 + (q.2 ^^^ y)], blrTable⟩ : PCPPCheck))
    (hrange.comp (fst E encNat)) hinner
  simpa only [blrChecksRaw, List.flatMap_def, Function.comp_def] using
    (ComputableInPolyTime.flatten encPCPPCheck).comp
      (mapWithInput (f := fun (p : ℕ × ℕ) (x : ℕ) =>
        (List.range p.2).map fun y =>
          (⟨[p.1 + x, p.1 + y, p.1 + (x ^^^ y)], blrTable⟩ : PCPPCheck))
        hrange hrow)

private theorem computableInPolyTime_naeChecksRaw :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => naeChecksRaw p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encPCPPCheck) := by
  let E := encProd (encProd encUnary encUnary) encUnary
  let E1 := encProd E encNat
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.range p.2) E (encList encNat) :=
    range_binary' (snd _ _)
  have hds : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits 6 q.1.1.2 q.2) E1 (encList encNat) :=
    baseDigits' (const 6) ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _)
  have hb0 : ComputableInPolyTime naeBit0 encNat encBool := by
    change ComputableInPolyTime (fun d : ℕ => (d == 0) || (d == 1) || (d == 3)) encNat encBool
    polytime
  have hb1 : ComputableInPolyTime naeBit1 encNat encBool := by
    change ComputableInPolyTime (fun d : ℕ => (d == 0) || (d == 2) || (d == 4)) encNat encBool
    polytime
  have hb2 : ComputableInPolyTime naeBit2 encNat encBool := by
    change ComputableInPolyTime (fun d : ℕ => (d == 3) || (d == 4) || (d == 5)) encNat encBool
    polytime
  have hv0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      BitString.binaryValue ((Cslib.Radix.baseDigits 6 q.1.1.2 q.2).map naeBit0).reverse)
      E1 encNat :=
    bitsBinaryValue.comp
      (bitsReverse.comp (listToBits.comp ((ComputableInPolyTime.map hb0).comp hds)))
  have hv1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      BitString.binaryValue ((Cslib.Radix.baseDigits 6 q.1.1.2 q.2).map naeBit1).reverse)
      E1 encNat :=
    bitsBinaryValue.comp
      (bitsReverse.comp (listToBits.comp ((ComputableInPolyTime.map hb1).comp hds)))
  have hv2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      BitString.binaryValue ((Cslib.Radix.baseDigits 6 q.1.1.2 q.2).map naeBit2).reverse)
      E1 encNat :=
    bitsBinaryValue.comp
      (bitsReverse.comp (listToBits.comp ((ComputableInPolyTime.map hb2).comp hds)))
  have hn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) E1 encNat :=
    unary_to_binary.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hstep := computableInPolyTime_mkCheck3
    (binary_add' hn hv0) (binary_add' hn hv1) (binary_add' hn hv2) (const naeTable)
  simpa only [naeChecksRaw, Function.comp_def] using
    mapWithInput (f := fun (p : (ℕ × ℕ) × ℕ) (idx : ℕ) =>
      let ds := Cslib.Radix.baseDigits 6 p.1.2 idx
      (⟨[p.1.1 + BitString.binaryValue (ds.map naeBit0).reverse,
         p.1.1 + BitString.binaryValue (ds.map naeBit1).reverse,
         p.1.1 + BitString.binaryValue (ds.map naeBit2).reverse], naeTable⟩ : PCPPCheck))
      hrange hstep

private theorem computableInPolyTime_scChecksRaw :
    ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        scChecksRaw p.1.1 p.1.2 p.2)
      (encProd (encProd (encCircuit 1) encUnary) encUnary) (encList encPCPPCheck) := by
  let E := encProd (encProd (encCircuit 1) encUnary) encUnary
  let E1 := encProd E encNat
  have hc : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1)
      E (encCircuit 1) := (fst _ _).comp (fst _ _)
  have hn_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1.1)
      E encUnary := (Boolean.computableInPolyTime_arity_code 1).fst'.comp hc
  have hN_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.2)
      E encUnary := (snd _ _).comp (fst _ _)
  have hrangeN : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
      List.range p.1.2) E (encList encNat) := range_binary' hN_u
  have hbits : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (List.range p.1.2).map fun k =>
          p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 (BitString.lowBits p.1.1.1 k)) 0)
      E encBits :=
    mapToBitsWithInput (f := fun (p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ) (k : ℕ) =>
        p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 (BitString.lowBits p.1.1.1 k)) 0)
      hrangeN
      (computableInPolyTime_evalCircuit (hc.comp (fst E encNat))
        (bitsLow (hn_u.comp (fst E encNat)) (snd E encNat)))
  have hindS : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => circuitTruthTableNat p.1.1 p.1.2)
      E encNat := bitsBinaryValue.comp (bitsReverse.comp hbits)
  have hstep : ComputableInPolyTime
      (fun q : (((Σ n, Circuit signature n 1) × ℕ) × ℕ) × ℕ =>
        (⟨[q.1.1.1.1 + q.2, q.1.1.1.1 + (circuitTruthTableNat q.1.1.1 q.1.1.2 ^^^ q.2),
          q.1.1.1.1 + q.2], scTable⟩ : PCPPCheck)) E1 encPCPPCheck := by
    have hn' : ComputableInPolyTime (fun q : (((Σ n, Circuit signature n 1) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1) E1 encNat := unary_to_binary.comp (hn_u.comp (fst E encNat))
    have hind' := hindS.comp (fst E encNat)
    have hy' : ComputableInPolyTime (fun q : (((Σ n, Circuit signature n 1) × ℕ) × ℕ) × ℕ =>
        q.2) E1 encNat := snd E encNat
    have hxor := binary_xor' hind' hy'
    exact computableInPolyTime_mkCheck3
      (binary_add' hn' hy') (binary_add' hn' hxor) (binary_add' hn' hy') (const scTable)
  simpa only [scChecksRaw, Function.comp_def] using
    mapWithInput (f := fun (p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ) (y : ℕ) =>
      (⟨[p.1.1.1 + y, p.1.1.1 + (circuitTruthTableNat p.1.1 p.1.2 ^^^ y), p.1.1.1 + y],
        scTable⟩ : PCPPCheck))
      (range_binary' (snd _ _)) hstep

private theorem computableInPolyTime_lcChecksRaw :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => lcChecksRaw p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encPCPPCheck) := by
  let E := encProd (encProd encUnary encUnary) encUnary
  let E1 := encProd E encNat
  let E2 := encProd E1 encNat
  have hrangen : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.range p.1.1) E
      (encList encNat) := range_binary' ((fst _ _).comp (fst _ _))
  have hrangeN : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => List.range q.1.1.2) E1
      (encList encNat) := range_binary' ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hprojBits : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (List.range q.1.1.2).map fun k => k.testBit q.2) E1 encBits :=
    mapToBitsWithInput (f := fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (k : ℕ) => k.testBit q.2) hrangeN
      (binary_testBit_binary (snd E1 encNat) ((snd E encNat).comp (fst E1 encNat)))
  have hproj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => projNat q.1.1.2 q.2)
      E1 encNat := bitsBinaryValue.comp (bitsReverse.comp hprojBits)
  have hinner : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (⟨[r.1.2, r.1.1.1.1 + r.2, r.1.1.1.1 + (projNat r.1.1.1.2 r.1.2 ^^^ r.2)],
          blrTable⟩ : PCPPCheck)) E2 encPCPPCheck := by
    have hn : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1) E2 encNat :=
      unary_to_binary.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hj : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.2) E2 encNat :=
      (snd _ _).comp (fst _ _)
    have hpj := hproj.comp (fst E1 encNat)
    have hy : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.2) E2 encNat := snd _ _
    have hxor := binary_xor' hpj hy
    exact computableInPolyTime_mkCheck3
      hj (binary_add' hn hy) (binary_add' hn hxor) (const blrTable)
  have hrow := mapWithInput (f := fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (y : ℕ) =>
      (⟨[q.2, q.1.1.1 + y, q.1.1.1 + (projNat q.1.1.2 q.2 ^^^ y)], blrTable⟩ : PCPPCheck))
    (range_binary' ((snd _ _).comp (fst E encNat))) hinner
  simpa only [lcChecksRaw, List.flatMap_def, Function.comp_def] using
    (ComputableInPolyTime.flatten encPCPPCheck).comp
      (mapWithInput (f := fun (p : (ℕ × ℕ) × ℕ) (j : ℕ) =>
        (List.range p.2).map fun y =>
          (⟨[j, p.1.1 + y, p.1.1 + (projNat p.1.2 j ^^^ y)], blrTable⟩ : PCPPCheck))
        hrangen hrow)

private theorem computableInPolyTime_repeatChecks {α : Type} {encIn : α ↪ List Bool}
    {chks : α → List PCPPCheck} {k : α → ℕ}
    (hchks : ComputableInPolyTime chks encIn (encList encPCPPCheck))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => (chks x).flatMap (List.replicate (k x)))
      encIn (encList encPCPPCheck) := by
  simpa only [List.flatMap_def, Function.comp_def] using
    (ComputableInPolyTime.flatten encPCPPCheck).comp
      (mapWithInput (f := fun x chk => List.replicate (k x) chk) hchks
        (ComputableInPolyTime.replicate (hk.comp (fst encIn encPCPPCheck))
          (snd encIn encPCPPCheck)))

private theorem computableInPolyTime_longCodePosChecks :
    ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (blrChecksRaw p.1.1.1 p.2).flatMap
            (List.replicate (p.1.1.1 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)) ++
        (naeChecksRaw p.1.1.1 p.1.2 (cappedPow6 (p.2 * p.2 * p.2) p.1.2)).flatMap
            (List.replicate (p.1.1.1 * (p.2 * p.2))) ++
        (scChecksRaw p.1.1 p.1.2 p.2).flatMap
            (List.replicate (2 * p.1.1.1 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)) ++
        (lcChecksRaw p.1.1.1 p.1.2 p.2).flatMap
            (List.replicate (4 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)))
      (encProd (encProd (encCircuit 1) encUnary) encUnary) (encList encPCPPCheck) := by
  let E := encProd (encProd (encCircuit 1) encUnary) encUnary
  have hc : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1)
      E (encCircuit 1) := (fst _ _).comp (fst _ _)
  have hn_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1.1)
      E encUnary := (Boolean.computableInPolyTime_arity_code 1).fst'.comp hc
  have hN_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.2)
      E encUnary := (snd _ _).comp (fst _ _)
  have hℓ_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.2)
      E encUnary := snd _ _
  have hcap : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.2 * p.2 * p.2) E encUnary := by polytime
  have hB : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => cappedPow6 (p.2 * p.2 * p.2) p.1.2)
      E encUnary := computableInPolyTime_cappedPow6.comp (hcap.prod hN_u)
  have hblr : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (blrChecksRaw p.1.1.1 p.2).flatMap
          (List.replicate (p.1.1.1 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)))
      E (encList encPCPPCheck) :=
    computableInPolyTime_repeatChecks
      (computableInPolyTime_blrChecksRaw.comp (hn_u.prod hℓ_u)) (by polytime)
  have hnae : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (naeChecksRaw p.1.1.1 p.1.2 (cappedPow6 (p.2 * p.2 * p.2) p.1.2)).flatMap
          (List.replicate (p.1.1.1 * (p.2 * p.2))))
      E (encList encPCPPCheck) :=
    computableInPolyTime_repeatChecks
      (computableInPolyTime_naeChecksRaw.comp ((hn_u.prod hN_u).prod hB)) (by polytime)
  have hsc : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (scChecksRaw p.1.1 p.1.2 p.2).flatMap
          (List.replicate (2 * p.1.1.1 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)))
      E (encList encPCPPCheck) :=
    computableInPolyTime_repeatChecks computableInPolyTime_scChecksRaw (by polytime)
  have hlc : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (lcChecksRaw p.1.1.1 p.1.2 p.2).flatMap
          (List.replicate (4 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)))
      E (encList encPCPPCheck) :=
    computableInPolyTime_repeatChecks
      (computableInPolyTime_lcChecksRaw.comp ((hn_u.prod hN_u).prod hℓ_u)) (by polytime)
  polytime

private theorem computableInPolyTime_longCodePCPPDescPadded :
    ComputableInPolyTime longCodePCPPDescPadded
      (encProd (encProd (encCircuit 1) encUnary) encUnary) encPCPPDesc := by
  let E := encProd (encProd (encCircuit 1) encUnary) encUnary
  have hc : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1)
      E (encCircuit 1) := (fst _ _).comp (fst _ _)
  have hn_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.1.1.1)
      E encUnary := (Boolean.computableInPolyTime_arity_code 1).fst'.comp hc
  have hℓ_u : ComputableInPolyTime (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => p.2)
      E encUnary := snd _ _
  have hpack : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List PCPPCheck) => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : PCPPDesc))
      (encProd (encProd encNat encNat) (encProd encNat (encList encPCPPCheck))) encPCPPDesc :=
    of_eq fun _ => rfl
  have hout0 : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 []) 0) E encBool :=
    computableInPolyTime_evalCircuit hc (const [])
  have hzero : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
        (⟨0, 2, 3, [⟨[0, 0, 0], List.replicate 8
          (p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 []) 0)⟩]⟩ : PCPPDesc))
      E encPCPPDesc := by
    have htt : ComputableInPolyTime
        (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
          List.replicate 8 (p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 []) 0))
        E encBits :=
      listToBits.comp (ComputableInPolyTime.replicate (const 8) hout0)
    have hchk := computableInPolyTime_mkCheck3 (const 0) (const 0) (const 0) htt
    have hlist : ComputableInPolyTime
        (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ =>
          [(⟨[0, 0, 0], List.replicate 8
            (p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 []) 0)⟩ : PCPPCheck)])
        E (encList encPCPPCheck) := by polytime
    exact hpack.comp (((const 0).prod (const 2)).prod ((const 3).prod hlist))
  have hpos := hpack.comp (((unary_to_binary.comp hn_u).prod (unary_to_binary.comp hℓ_u)).prod
    ((const 3).prod computableInPolyTime_longCodePosChecks))
  have hguard : ComputableInPolyTime
      (fun p : ((Σ n, Circuit signature n 1) × ℕ) × ℕ => decide (p.1.1.1 = 0)) E encBool := by
    polytime
  have hite := ComputableInPolyTime.ite hguard hzero hpos
  have heq : longCodePCPPDescPadded = fun p =>
      if decide (p.1.1.1 = 0) = true then
        ⟨0, 2, 3, [⟨[0, 0, 0], List.replicate 8
          (p.1.1.2.eval interpretation (BitString.ofList p.1.1.1 []) 0)⟩]⟩
      else
        ⟨p.1.1.1, p.2, 3,
          (blrChecksRaw p.1.1.1 p.2).flatMap
              (List.replicate (p.1.1.1 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)) ++
          (naeChecksRaw p.1.1.1 p.1.2 (cappedPow6 (p.2 * p.2 * p.2) p.1.2)).flatMap
              (List.replicate (p.1.1.1 * (p.2 * p.2))) ++
          (scChecksRaw p.1.1 p.1.2 p.2).flatMap
              (List.replicate (2 * p.1.1.1 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2)) ++
          (lcChecksRaw p.1.1.1 p.1.2 p.2).flatMap
              (List.replicate (4 * p.2 * cappedPow6 (p.2 * p.2 * p.2) p.1.2))⟩ := by
    funext p
    simp only [longCodePCPPDescPadded, decide_eq_true_eq]
  rw [heq]
  exact hite

private theorem double_pad_bound {L n t₁ e₁ t₂ e₂ t₃ c₁ d₁ c₂ d₂ c₃ d₃ D : ℕ}
    (ht₁ : t₁ ≤ c₁ * (L + 1) ^ d₁) (he₁ : e₁ ≤ (n + 1) * 2 ^ n)
    (ht₂ : t₂ ≤ c₂ * (2 * L + 1 + 2 ^ n + 1) ^ d₂) (he₂ : e₂ ≤ (2 ^ n + 1) * 2 ^ (2 ^ n))
    (ht₃ : t₃ ≤ c₃ * (2 * (2 * L + 1 + 2 ^ n) + 1 + 2 ^ (2 ^ n) + 1) ^ d₃)
    (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D) (hd₃ : d₃ ≤ D) (hD : 2 ≤ D) :
    (L + (t₁ + e₁)) + ((2 * L + 1 + 2 ^ n) + (t₂ + e₂)) + t₃ ≤
      (6 + c₁ + c₂ * 4 ^ D + c₃ * 8 ^ D) * (L + 2 ^ (2 ^ n) + 1) ^ D := by
  let M := L + 2 ^ (2 ^ n) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have h2n_lt : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
  have hMM : M * M ≤ M ^ D := pow_two M ▸ Nat.pow_le_pow_right hM1 hD
  have h1 : (L + 1) ^ d₁ ≤ M ^ D :=
    (Nat.pow_le_pow_left (by omega) d₁).trans (Nat.pow_le_pow_right hM1 hd₁)
  have h2 : (2 * L + 1 + 2 ^ n + 1) ^ d₂ ≤ 4 ^ D * M ^ D := by
    rw [← Nat.mul_pow]
    exact (Nat.pow_le_pow_left (by omega) d₂).trans (Nat.pow_le_pow_right (by omega) hd₂)
  have h3 : (2 * (2 * L + 1 + 2 ^ n) + 1 + 2 ^ (2 ^ n) + 1) ^ d₃ ≤ 8 ^ D * M ^ D := by
    rw [← Nat.mul_pow]
    exact (Nat.pow_le_pow_left (by omega) d₃).trans (Nat.pow_le_pow_right (by omega) hd₃)
  have he₁' : e₁ ≤ M * M := he₁.trans (Nat.mul_le_mul (by omega) (by omega))
  have he₂' : e₂ ≤ M * M := he₂.trans (Nat.mul_le_mul (by omega) (by omega))
  have hlin : L + (2 * L + 1 + 2 ^ n) ≤ 4 * M := by omega
  have ht₁' := ht₁.trans (Nat.mul_le_mul_left c₁ h1)
  have ht₂' := ht₂.trans (Nat.mul_le_mul_left c₂ h2)
  have ht₃' := ht₃.trans (Nat.mul_le_mul_left c₃ h3)
  have hmul : (6 + c₁ + c₂ * 4 ^ D + c₃ * 8 ^ D) * M ^ D =
      6 * M ^ D + c₁ * M ^ D + c₂ * (4 ^ D * M ^ D) + c₃ * (8 ^ D * M ^ D) := by ring
  rw [hmul]
  linarith

/-- **Uniform TM complexity of `longCodePCPPDesc`** [O'Donnell, Theorem 7.18, p. 183][ODonnell2014]:
`longCodePCPPDesc` is computable on a deterministic multi-tape Turing machine in time and space
`O((|encCircuit 1 c| + 2 ^ (2 ^ c.1) + 1) ^ D)`. -/
theorem computableInO_longCodePCPPDesc :
    ∃ C D : ℕ,
      ComputableInOWithOutput longCodePCPPDesc (encCircuit 1) encPCPPDesc
        (fun c => C * ((encCircuit 1 c).length + 2 ^ (2 ^ c.1) + 1) ^ D)
        (fun c => C * ((encCircuit 1 c).length + 2 ^ (2 ^ c.1) + 1) ^ D) := by
  let E0 := encCircuit 1
  let E1 := encProd E0 encUnary
  let E2 := encProd E1 encUnary
  obtain ⟨T₁, S₁, hT₁, hS₁, hO₁⟩ :=
    (Boolean.computableInPolyTime_arity_code 1).fst'.exists_computableInO
  obtain ⟨T₂, S₂, hT₂, hS₂, hO₂⟩ :=
    (ComputableInPolyTime.snd E0 encUnary).exists_computableInO
  obtain ⟨T₃, S₃, hT₃, hS₃, hO₃⟩ :=
    computableInPolyTime_longCodePCPPDescPadded.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hT₁.exists_le
  obtain ⟨c₁', d₁', h₁'⟩ := hS₁.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hT₂.exists_le
  obtain ⟨c₂', d₂', h₂'⟩ := hS₂.exists_le
  obtain ⟨c₃, d₃, h₃⟩ := hT₃.exists_le
  obtain ⟨c₃', d₃', h₃'⟩ := hS₃.exists_le
  have hpad1 :=
    (ComputableInOWithOutput.of_eq (f := fun c : Σ n, Circuit signature n 1 => c)
      (encMid := E0) fun _ => rfl).prod
      (ComputableInOWithOutput.unary_two_pow.comp hO₁)
  have hpad2 :=
    (ComputableInOWithOutput.of_eq (f := fun p : (Σ n, Circuit signature n 1) × ℕ => p)
      (encMid := E1) fun _ => rfl).prod
      (ComputableInOWithOutput.unary_two_pow.comp hO₂)
  have hcomp := hO₃.comp (hpad2.comp hpad1)
  set D := d₁ + d₁' + d₂ + d₂' + d₃ + d₃' + 2
  set C := (6 + c₁ + c₂ * 4 ^ D + c₃ * 8 ^ D) + (6 + c₁' + c₂' * 4 ^ D + c₃' * 8 ^ D)
  have hlen1 (c : Σ n, Circuit signature n 1) :
      (E1 (c, 2 ^ c.1)).length = 2 * (E0 c).length + 1 + 2 ^ c.1 := by
    simp only [E1, length_encProd, encUnary_apply, List.length_replicate]
  have hlen2 (c : Σ n, Circuit signature n 1) :
      (E2 ((c, 2 ^ c.1), 2 ^ (2 ^ c.1))).length =
        2 * (2 * (E0 c).length + 1 + 2 ^ c.1) + 1 + 2 ^ (2 ^ c.1) := by
    simp only [E2, length_encProd, hlen1, encUnary_apply, List.length_replicate]
  refine ⟨C, D, hcomp.mono_le (fun c => ?_) fun c => ?_⟩
  · have hb := double_pad_bound (L := (E0 c).length) (n := c.1) (D := D)
      (e₁ := (c.1 + 1) * 2 ^ c.1) (e₂ := (2 ^ c.1 + 1) * 2 ^ (2 ^ c.1))
      (h₁ c) le_rfl (hlen1 c ▸ h₂ (c, 2 ^ c.1)) le_rfl
      (hlen2 c ▸ h₃ ((c, 2 ^ c.1), 2 ^ (2 ^ c.1))) (by omega) (by omega) (by omega) (by omega)
    have hgoal : (E0 c).length + (T₁ c + (c.1 + 1) * 2 ^ c.1) +
        ((E1 (c, 2 ^ c.1)).length + (T₂ (c, 2 ^ c.1) + (2 ^ c.1 + 1) * 2 ^ (2 ^ c.1))) +
        T₃ ((c, 2 ^ c.1), 2 ^ (2 ^ c.1)) ≤ C * ((E0 c).length + 2 ^ (2 ^ c.1) + 1) ^ D := by
      rw [hlen1]
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    simpa only [Function.comp_def, Nat.add_assoc] using hgoal
  · have hb := double_pad_bound (L := (E0 c).length) (n := c.1) (D := D)
      (e₁ := 2 ^ c.1) (e₂ := 2 ^ (2 ^ c.1))
      (h₁' c) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (hlen1 c ▸ h₂' (c, 2 ^ c.1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (hlen2 c ▸ h₃' ((c, 2 ^ c.1), 2 ^ (2 ^ c.1))) (by omega) (by omega) (by omega) (by omega)
    have hgoal : (E0 c).length + (S₁ c + 2 ^ c.1) +
        ((E1 (c, 2 ^ c.1)).length + (S₂ (c, 2 ^ c.1) + 2 ^ (2 ^ c.1))) +
        S₃ ((c, 2 ^ c.1), 2 ^ (2 ^ c.1)) ≤ C * ((E0 c).length + 2 ^ (2 ^ c.1) + 1) ^ D := by
      rw [hlen1]
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    simpa only [Function.comp_def, Nat.add_assoc] using hgoal

/-! ### Theorem 7.18 packaged as a `PCPPReduction` -/

/-- **Theorem 7.18** [O'Donnell, §7.2, p. 183][ODonnell2014]: there exists a 3-query PCPP
reduction for De Morgan Boolean circuits with proof length `ℓ(c) = 2 ^ (2 ^ c.1)` and rejection
rate `1 / 1000`, computable in time and space `poly(|encCircuit 1 c|, 2 ^ (2 ^ c.1))`. -/
noncomputable def longCodePCPPReduction :
    PCPPReduction 3 (fun c => 2 ^ (2 ^ c.1)) (1 / 1000) where
  reduce := longCodePCPPDesc
  numInputs_eq := numInputs_longCodePCPPDesc
  arity_eq := arity_longCodePCPPDesc
  proofLen_le c := (proofLen_longCodePCPPDesc c).le
  isPCPP := isPCPPFor_longCodePCPPDesc
  computable := computableInO_longCodePCPPDesc

/-- The underlying reduction function of `longCodePCPPReduction` is `longCodePCPPDesc`. -/
@[simp]
theorem longCodePCPPReduction_reduce (c : Σ n, Circuit signature n 1) :
    longCodePCPPReduction.reduce c = longCodePCPPDesc c := by
  simp only [longCodePCPPReduction]

/-- **Exact-3-OR Long-Code PCPP reduction** (combining Theorem 7.18 and Exercise 7.12):
a 3-query PCPP reduction with every check a logical OR of exactly three literals. -/
noncomputable def longCodeThreeORPCPPReduction :
    PCPPReduction 3
      (fun c => 2 ^ (2 ^ c.1) + 3 * 2 ^ 3 * (longCodePCPPDesc c).checks.length)
      ((1 / 1000 : ℝ) / (3 * 2 ^ 3)) :=
  longCodePCPPReduction.toThreeOR (by omega)

/-- Every check emitted by `longCodeThreeORPCPPReduction` is a logical OR of 3 literals. -/
theorem longCodeThreeORPCPPReduction_allThreeOR (c : Σ n, Circuit signature n 1) :
    (longCodeThreeORPCPPReduction.reduce c).AllThreeOR :=
  longCodePCPPReduction.toThreeOR_allThreeOR (by omega) c

end Cslib.PCP
