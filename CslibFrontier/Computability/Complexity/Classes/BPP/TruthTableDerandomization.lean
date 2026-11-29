/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
public import CslibFrontier.Computability.Languages.Slice

import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truth-Table Derandomization of `BPP` from Exponential Circuit Lower Bounds

Establishes oracle/truth-table Impagliazzo–Wigderson derandomization for arbitrary languages:
if a binary language `B : Language Bool` requires De Morgan circuits of size `2 ^ (γ * n)` for all
sufficiently large slice lengths `n` (for some `γ > 0`), then every language in `BPP enc` is
polynomial-time truth-table reducible to `B`.

Unlike uniform `E`-based derandomization (`BPP_subset_P_of_isAverageCaseHard`), `B` need not be
decidable or lie in `E`: the reduction queries `B` non-adaptively on all `2 ^ (M * b)` bit strings
of logarithmic length `M * b = O(log |x|)`, reconstructs the Sudan–Trevisan–Vadhan low-degree
extension encoding from the oracle answer vector in polynomial time, and evaluates the
Nisan–Wigderson seed-enumeration decider over the greedy combinatorial design.

## Main results

* `Cslib.Complexity.BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard`: exponential
  worst-case De Morgan circuit lower bounds on `B` imply
  `PolyTimeTruthTableReducible enc encBits A B` for every `A ∈ BPP enc`.
-/

public section

namespace Cslib.Complexity

open Filter Finset Turing Turing.MultiTapeTM
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG.NisanWigderson Cslib.HardnessEncoding Cslib.BinaryField
open Cslib.AffineDisperser

/-! ### Auxiliary numerical bounds -/

private lemma two_pow_log_add_one_le (N : ℕ) : 2 ^ (Nat.log 2 N + 1) ≤ 2 * (N + 1) := by
  rw [pow_succ']
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have h := Nat.pow_log_le_self 2 hpos.ne'
    omega

private lemma two_pow_affine_log_le (A K N : ℕ) :
    2 ^ (A + K * (Nat.log 2 N + 1)) ≤ 2 ^ (A + K) * (N + 1) ^ K := by
  calc 2 ^ (A + K * (Nat.log 2 N + 1))
      = 2 ^ A * (2 ^ (Nat.log 2 N + 1)) ^ K := by rw [pow_add, mul_comm K, pow_mul]
    _ ≤ 2 ^ A * (2 * (N + 1)) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_log_add_one_le N) K)
    _ = 2 ^ A * (2 ^ K * (N + 1) ^ K) := by rw [Nat.mul_pow]
    _ = 2 ^ (A + K) * (N + 1) ^ K := by rw [← mul_assoc, ← pow_add]

private theorem nw_design_bounds {c m Tc τ : ℕ} (hc : 0 < c) (hτ3 : 3 ≤ τ)
    (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ τ) :
    m ≤ (greedyMasks ((2 ^ (8 * c + 1) + 1) * τ) (c * (4 * τ)) (τ - 1)).length ∧
    Tc + 2 + 1 + m * (2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1) + 1 ≤ 2 ^ (4 * τ) ∧
    (m : ℝ) < 1 / 6 * ((2 ^ (4 * τ) : ℕ) : ℝ) := by
  set b := 2 ^ (8 * c + 1) with hb
  set P := 2 ^ τ with hP
  have hP8 : 8 ≤ P := (Nat.pow_le_pow_right two_pos hτ3).trans_eq' rfl
  have hc4 : c * 4 ≤ b + 1 := by
    have h₁ : c < 2 ^ c := Nat.lt_two_pow_self
    have h₂ : 2 ^ c * 4 ≤ b := by
      rw [hb, show 2 ^ c * 4 = 2 ^ (c + 2) by rw [pow_add]; rfl]
      exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlen : m ≤ (greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).length := by
    refine le_length_greedyMasks (by omega) (by nlinarith) (by nlinarith) ?_
    calc 4 ^ (c * (4 * τ)) * m ≤ 4 ^ (c * (4 * τ)) * P := Nat.mul_le_mul_left _ (by omega)
      _ = b ^ τ := by
        rw [hb, hP, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]; ring_nf
  have hY : 2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1 ≤ P ^ 2 := by
    have hQ : 2 ^ (τ - 1) * 2 = P := by rw [hP, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have := Nat.lt_two_pow_self (n := τ - 1); have := @Nat.one_le_two_pow (τ - 1)
    rw [← hQ]; nlinarith
  have h₂ : 8 * (m * P ^ 2) ≤ P ^ 3 :=
    calc 8 * (m * P ^ 2) = 8 * m * P ^ 2 := by ring
      _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = P ^ 3 := by ring
  have h₃ : 8 * P ^ 3 ≤ P ^ 4 := by
    rw [pow_succ P 3, mul_comm (P ^ 3)]; exact Nat.mul_le_mul_right _ hP8
  have h₄ : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have h₁ := Nat.mul_le_mul_left m hY
  have h6m : 6 * m < 2 ^ (4 * τ) := by rw [mul_comm 4 τ, pow_mul, ← hP]; omega
  refine ⟨hlen, by rw [mul_comm 4 τ, pow_mul, ← hP]; omega, ?_⟩
  have h6m' : (6 * m : ℝ) < ((2 ^ (4 * τ) : ℕ) : ℝ) := by exact_mod_cast h6m
  linarith

/-! ### Oracle-table evaluation of the Sudan–Trevisan–Vadhan hardness encoding -/

/-- Evaluates the Sudan–Trevisan–Vadhan low-degree-extension encoding on input `y` using an
explicit truth-table answer vector `ans` for all `2 ^ (M * b)` bit strings of length `M * b`. -/
private def encodedFromTable (M b : ℕ) (ans y : List Bool) : Bool :=
  if b = 0 then false else
    traceBit ((y.drop (M * (4 * b))).take (4 * b))
      (ldeVal (fieldTable (4 * b)) (4 * b) b M (BitString.enumList b)
        (((List.range (2 ^ (M * b))).filter fun i => ans.getD i false).map fun i =>
          (BitString.enumList (M * b)).getD i [])
        ((List.range M).map fun i => (y.drop (i * (4 * b))).take (4 * b)))

private lemma filter_range_map_getD_eq_filter (L : List (List Bool)) (pred : List Bool → Bool) :
    let ans := (List.range L.length).map fun i => pred (L.getD i [])
    (((List.range L.length).filter fun i => ans.getD i false).map fun i => L.getD i []) =
      L.filter pred := by
  intro ans
  have hcongr :
      (List.range L.length).filter (fun i => ans.getD i false) =
        (List.range L.length).filter (fun i => pred (L.getD i [])) := by
    refine List.filter_congr fun i hi => ?_
    have hlt : i < L.length := List.mem_range.mp hi
    simp [ans, List.getD_eq_getElem?_getD, hlt]
  rw [hcongr]
  change ((List.range L.length).filter (pred ∘ fun i => L.getD i [])).map
      (fun i => L.getD i []) = _
  rw [← List.filter_map]
  have hmap : (List.range L.length).map (fun i => L.getD i []) = L := by
    refine List.ext_getElem (by simp) fun i _ hi' => ?_
    simp [List.getD_eq_getElem?_getD, hi']
  rw [hmap]

private lemma encodedFromTable_eq_encodedSlice (B : Language Bool) (M ℓ : ℕ)
    (y : Fin ℓ → Bool) :
    let b := blockLength M ℓ
    let ans := (List.range (2 ^ (M * b))).map fun i =>
      @decide ((BitString.enumList (M * b)).getD i [] ∈ B) (Classical.propDecidable _)
    encodedFromTable M b ans (List.ofFn y) = encodedSlice B M ℓ y := by
  classical
  intro b ans
  have henum_len : (BitString.enumList (M * b)).length = 2 ^ (M * b) := by
    simp [BitString.enumList]
  have hpts :
      (((List.range (2 ^ (M * b))).filter fun i => ans.getD i false).map fun i =>
        (BitString.enumList (M * b)).getD i []) =
      (BitString.enumList (M * b)).filter
        (fun z => decide (z.take (M * b) ∈ B)) := by
    have h1 := filter_range_map_getD_eq_filter (BitString.enumList (M * b))
      (fun z => decide (z ∈ B))
    rw [henum_len] at h1
    rw [h1]
    refine List.filter_congr fun z hz => ?_
    have hzlen : z.length = M * b := BitString.length_of_mem_enumList hz
    rw [List.take_of_length_le hzlen.le]
  have heq : encodedFromTable M b ans (List.ofFn y) =
      encodedProgram M (fun z => decide (z ∈ B)) (List.ofFn y) ℓ := by
    simp only [encodedFromTable, encodedProgram, encodedProgramAt, b]
    by_cases hb : blockLength M ℓ = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      rw [hpts]
  rw [heq]
  have hlen : (List.ofFn y).length = ℓ := List.length_ofFn
  have hprog := encodedProgram_eq (L := B) (gL := fun z => decide (z ∈ B)) (fun _ => by simp)
    M (List.ofFn y)
  have hcast : encodedSlice B M (List.ofFn y).length (fun i => (List.ofFn y)[i]) =
      encodedSlice B M ℓ y := by
    have hfn : ∀ (n : ℕ) (h : n = ℓ) (v : List Bool) (hv : v.length = n)
        (hget : ∀ i : Fin ℓ, v[i.val]'(by omega) = y i),
        encodedSlice B M n (fun i : Fin n => v[i.val]'(by omega)) =
          encodedSlice B M ℓ y := by
      rintro _ rfl v hv hget
      congr 1
      funext i
      exact hget i
    exact hfn (List.ofFn y).length hlen (List.ofFn y) rfl (fun i => by simp)
  simpa only [hlen] using hprog.trans hcast

private theorem computableInPolyTime_encodedFromTable {γ : Type} {encIn : γ ↪ List Bool}
    (M : ℕ) {b : γ → ℕ} {ans y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hans : ComputableInPolyTime ans encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hpowM : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (M * b x))
    (hpow4 : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (4 * b x + 1)) :
    ComputableInPolyTime (fun x => encodedFromTable M (b x) (ans x) (y x)) encIn encBool := by
  open ComputableInPolyTime in
  have hMb : ComputableInPolyTime (fun x => M * b x) encIn encUnary :=
    unary_mul.comp ((const M).prod hb)
  have h4b : ComputableInPolyTime (fun x => 4 * b x) encIn encUnary :=
    unary_mul.comp ((const 4).prod hb)
  have hM4b : ComputableInPolyTime (fun x => M * (4 * b x)) encIn encUnary :=
    unary_mul.comp ((const M).prod h4b)
  have hpow_b : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ b x :=
    hpow4.mono fun x => Nat.pow_le_pow_right two_pos (by omega)
  have hE : ComputableInPolyTime (fun x => BitString.enumList (b x)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hb hpow_b
  have hEn : ComputableInPolyTime (fun x => BitString.enumList (M * b x))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hMb hpowM
  obtain ⟨CM, dM, hCM⟩ := hpowM.exists_le
  have h2Mb_bound : ComputableInPolyTime (fun x => CM * ((encIn x).length + 1) ^ dM)
      encIn encUnary := by
    have hlen := encoding_length encIn
    fun_prop
  have h2Mb : ComputableInPolyTime (fun x => 2 ^ (M * b x)) encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hMb) h2Mb_bound hCM
  have hrange : ComputableInPolyTime (fun x => List.range (2 ^ (M * b x)))
      encIn (encList encUnary) := range.comp h2Mb
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (2 ^ (M * b x))).filter fun i => (ans x).getD i false)
      encIn (encList encUnary) := by
    refine filterWithInput hrange ?_
    have hans' : ComputableInPolyTime (fun p : γ × ℕ => ans p.1)
        (encPair encIn encUnary) encBits := hans.comp (fst encIn encUnary)
    have hi' : ComputableInPolyTime (fun p : γ × ℕ => p.2)
        (encPair encIn encUnary) encUnary := snd encIn encUnary
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (ans p.1)[p.2]?)
        (encPair encIn encUnary) (encOption encBool) := bitsGetElem? hans' hi'
    have hgetD : ComputableInPolyTime (fun p : γ × ℕ => ((ans p.1)[p.2]?).getD false)
        (encPair encIn encUnary) encBool :=
      optionGetDWithInput hget (const false)
    refine hgetD.of_enc_eq fun p => ?_
    simp [List.getD_eq_getElem?_getD]
  have hpts : ComputableInPolyTime
      (fun x => ((List.range (2 ^ (M * b x))).filter fun i => (ans x).getD i false).map fun i =>
        (BitString.enumList (M * b x)).getD i []) encIn (encList encBits) :=
    mapWithInput hfilt
      (listGetDWithInput (hEn.comp (fst encIn encUnary)) (snd encIn encUnary) [])
  obtain ⟨C4, d4, hC4⟩ := hpow4.exists_le
  have h24b_bound : ComputableInPolyTime (fun x => C4 * ((encIn x).length + 1) ^ d4)
      encIn encUnary := by
    have hlen := encoding_length encIn
    fun_prop
  have h4b1 : ComputableInPolyTime (fun x => 4 * b x + 1) encIn encUnary :=
    unary_add.comp (h4b.prod (const 1))
  have hpow4_u : ComputableInPolyTime (fun x => 2 ^ (4 * b x + 1)) encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp h4b1) h24b_bound hC4
  have hmod : ComputableInPolyTime (fun x => modulusBits (4 * b x)) encIn encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow4_u.prod h4b))
  have htab : ComputableInPolyTime (fun x => fieldTable (4 * b x)) encIn encTable := by
    unfold fieldTable
    exact computableInPolyTime_powerMulTable.comp hmod
  have hxs : ComputableInPolyTime
      (fun x => (List.range M).map fun i => ((y x).drop (i * (4 * b x))).take (4 * b x))
      encIn (encList encBits) := by
    have h4bp : ComputableInPolyTime (fun p : γ × ℕ => 4 * b p.1)
        (encPair encIn encUnary) encUnary := h4b.comp (fst encIn encUnary)
    have hyp : ComputableInPolyTime (fun p : γ × ℕ => y p.1)
        (encPair encIn encUnary) encBits := hy.comp (fst encIn encUnary)
    exact mapWithInput (const (List.range M))
      (bitsTakeWithInput
        (bitsDropWithInput hyp (unary_mul.comp ((snd encIn encUnary).prod h4bp))) h4bp)
  have hlde := computableInPolyTime_ldeVal' htab h4b hb (const M) hE hpts hxs
  have hsel := bitsTakeWithInput (bitsDropWithInput hy hM4b) h4b
  have helse := computableInPolyTime_traceBit' hsel hlde
  unfold encodedFromTable
  exact ite_decide (decide_eq' hb (const 0)) (const false) helse

/-! ### Main truth-table Impagliazzo–Wigderson derandomization theorem -/

/-- **Non-uniform / truth-table Impagliazzo–Wigderson derandomization**: if a language
`B : Language Bool` requires De Morgan circuits of size `2 ^ (γ * n)` for all sufficiently large
`n` (for some `γ > 0`), then every language `A ∈ BPP enc` polynomial-time truth-table reduces to
`B`. -/
theorem BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard
    {B : Language Bool} {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (B.slice n)))
    {α : Type} (enc : α ↪ List Bool) {A : Set α} (hA : A ∈ BPP enc) :
    PolyTimeTruthTableReducible enc encBits A B := by
  classical
  open ComputableInPolyTime in
  obtain ⟨p, V, hV, hdec⟩ := hA
  set M := blockFactor γ with hM_def
  set c := hardnessDivisor γ with hc_def
  have hc : 0 < c := by
    simp only [hc_def, hardnessDivisor, blockFactor]; positivity
  obtain ⟨n₀, hn₀⟩ :=
    eventually_atTop.1 (eventually_isAverageCaseHard_encodedSlice hγ hard)
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  set Bbound : ℕ → ℕ := fun N => p.eval N + Tc N + 5 with hBbound
  have hBpoly : PolynomiallyBounded Bbound := by simp only [hBbound]; fun_prop
  obtain ⟨e, he⟩ := hBpoly.exists_clog_le_mul_log
  set τ : ℕ → ℕ := fun N => n₀ + 3 + e * (Nat.log 2 N + 1) with hτ_def
  set bNW : ℕ := 2 ^ (8 * c + 1) with hbNW
  let seedLen (x : α) : ℕ := (bNW + 1) * τ (enc x).length
  let nwBlock (x : α) : ℕ := c * (4 * τ (enc x).length)
  let ov (x : α) : ℕ := τ (enc x).length - 1
  let outLen (x : α) : ℕ := p.eval (enc x).length
  let encBlk (x : α) : ℕ := blockLength M (nwBlock x)
  let qLen (x : α) : ℕ := M * encBlk x
  let r (x : α) : ℕ := 2 ^ qLen x
  let q (p' : α × ℕ) : List Bool := (BitString.enumList (qLen p'.1)).getD p'.2 []
  let gen (xa : α × List Bool) (z : List Bool) : List Bool :=
    listGenerator (fun y => encodedFromTable M (encBlk xa.1) xa.2 y) (nwBlock xa.1)
      ((greedyMasks (seedLen xa.1) (nwBlock xa.1) (ov xa.1)).take (outLen xa.1)) z
  let d (xa : α × List Bool) : Bool :=
    seedDecider (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2)) gen
      (fun xa' => seedLen xa'.1) xa
  have hpow_tau (K : ℕ) :
      PolyBounded (fun x => (enc x).length) fun x => 2 ^ (K * τ (enc x).length) := by
    refine PolyBounded.of_forall_le (2 ^ (K * (n₀ + 3) + K * e)) (K * e) fun x => ?_
    have heq :
        K * τ (enc x).length = K * (n₀ + 3) + (K * e) * (Nat.log 2 (enc x).length + 1) := by
      simp only [hτ_def]; ring
    rw [heq]
    exact two_pow_affine_log_le (K * (n₀ + 3)) (K * e) (enc x).length
  have hqLen_le (x : α) : qLen x ≤ nwBlock x := by
    dsimp only [qLen, encBlk, blockLength]
    have hdiv := Nat.div_mul_le_self (nwBlock x) (4 * (M + 1))
    calc M * (nwBlock x / (4 * (M + 1)))
        ≤ (4 * (M + 1)) * (nwBlock x / (4 * (M + 1))) := Nat.mul_le_mul_right _ (by omega)
      _ = (nwBlock x / (4 * (M + 1))) * (4 * (M + 1)) := Nat.mul_comm _ _
      _ ≤ nwBlock x := hdiv
  have h4blk_le (x : α) : 4 * encBlk x ≤ nwBlock x := by
    dsimp only [encBlk, blockLength]
    have hdiv := Nat.div_mul_le_self (nwBlock x) (4 * (M + 1))
    calc 4 * (nwBlock x / (4 * (M + 1)))
        ≤ (4 * (M + 1)) * (nwBlock x / (4 * (M + 1))) := Nat.mul_le_mul_right _ (by omega)
      _ = (nwBlock x / (4 * (M + 1))) * (4 * (M + 1)) := Nat.mul_comm _ _
      _ ≤ nwBlock x := hdiv
  have hpow_nw : PolyBounded (fun x => (enc x).length) fun x => 2 ^ nwBlock x := by
    simpa only [nwBlock, ← mul_assoc] using hpow_tau (c * 4)
  have hpow_qLen : PolyBounded (fun x => (enc x).length) fun x => 2 ^ qLen x :=
    hpow_nw.mono fun x => Nat.pow_le_pow_right two_pos (hqLen_le x)
  have hpow_seed : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seedLen x :=
    hpow_tau (bNW + 1)
  have hpow_4blk1 : PolyBounded (fun x => (enc x).length) fun x => 2 ^ (4 * encBlk x + 1) :=
    (hpow_nw.mul (.const 2)).mono fun x => by
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right two_pos (h4blk_le x))
  have hlog2 : ComputableInPolyTime (fun x : α => Nat.log 2 (enc x).length) enc encUnary :=
    binary_log_two.comp (unary_to_binary.comp (encoding_length enc))
  have hτ_pt : ComputableInPolyTime (fun x : α => τ (enc x).length) enc encUnary := by
    dsimp only [τ]; fun_prop
  have hseed_pt : ComputableInPolyTime seedLen enc encUnary :=
    unary_mul.comp ((const (bNW + 1)).prod hτ_pt)
  have hnw_pt : ComputableInPolyTime nwBlock enc encUnary :=
    unary_mul.comp ((const c).prod (unary_mul.comp ((const 4).prod hτ_pt)))
  have hov_pt : ComputableInPolyTime ov enc encUnary :=
    unary_sub.comp (hτ_pt.prod (const 1))
  have hout_pt : ComputableInPolyTime outLen enc encUnary := by
    dsimp only [outLen]; fun_prop
  have hblk_pt : ComputableInPolyTime encBlk enc encUnary :=
    (unary_div_const (4 * (M + 1))).comp hnw_pt
  have hqLen_pt : ComputableInPolyTime qLen enc encUnary :=
    unary_mul.comp ((const M).prod hblk_pt)
  have hr_pt : ComputableInPolyTime r enc encUnary := by
    obtain ⟨Cr, dr, hCr⟩ := hpow_qLen.exists_le
    have hbound : ComputableInPolyTime (fun x : α => Cr * ((enc x).length + 1) ^ dr)
        enc encUnary := by
      have hlen := encoding_length enc
      fun_prop
    exact binary_to_unary_bounded (binary_two_pow.comp hqLen_pt) hbound hCr
  have hq_pt : ComputableInPolyTime q (encPair enc encUnary) encBits :=
    listGetDWithInput
      ((bitsEnumList_of_polyBounded hqLen_pt hpow_qLen).comp (fst enc encUnary))
      (snd enc encUnary) []
  have hd_pt : ComputableInPolyTime d (encPair enc encBits) encBool := by
    let encXA := encPair enc encBits
    let encXAZ := encPair encXA encBits
    let encXAZY := encPair encXAZ encBits
    have hfst_xa : PolyBounded (fun xa : α × List Bool => (encXA xa).length)
        (fun xa => (enc xa.1).length) :=
      PolyBounded.self.mono fun xa => by simp [encXA, encBits_apply]; omega
    have hfst_xaz : PolyBounded (fun p' : (α × List Bool) × List Bool => (encXAZ p').length)
        (fun p' => (enc p'.1.1).length) :=
      hfst_xa.comp (PolyBounded.self.mono fun p' => by
        simp [encXAZ, encBits_apply]; omega)
    have hfst_xazy :
        PolyBounded (fun p' : ((α × List Bool) × List Bool) × List Bool => (encXAZY p').length)
          (fun p' => (enc p'.1.1.1).length) :=
      hfst_xaz.comp (PolyBounded.self.mono fun p' => by
        simp [encXAZY, encBits_apply]; omega)
    have hV' : ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
        encXAZ encBool :=
      hV.comp (((fst enc encBits).comp (fst encXA encBits)).prod (snd encXA encBits))
    have hseed_xa :
        ComputableInPolyTime (fun xa : α × List Bool => seedLen xa.1) encXA encUnary :=
      hseed_pt.comp (fst enc encBits)
    have hseed_xaz :
        ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => seedLen p'.1.1)
          encXAZ encUnary := hseed_xa.comp (fst encXA encBits)
    have hnw_xaz :
        ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => nwBlock p'.1.1)
          encXAZ encUnary := hnw_pt.comp ((fst enc encBits).comp (fst encXA encBits))
    have hov_xaz :
        ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => ov p'.1.1)
          encXAZ encUnary := hov_pt.comp ((fst enc encBits).comp (fst encXA encBits))
    have hout_xaz :
        ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => outLen p'.1.1)
          encXAZ encUnary := hout_pt.comp ((fst enc encBits).comp (fst encXA encBits))
    have hmasks_xaz : ComputableInPolyTime
        (fun p' : (α × List Bool) × List Bool =>
          (greedyMasks (seedLen p'.1.1) (nwBlock p'.1.1) (ov p'.1.1)).take (outLen p'.1.1))
        encXAZ (encList encBits) :=
      listTakeWithInput
        (computableInPolyTime_greedyMasks hseed_xaz hnw_xaz hov_xaz (hpow_seed.comp hfst_xaz))
        hout_xaz
    have hread : ComputableInPolyTime
        (fun p' : ((α × List Bool) × List Bool) × List Bool =>
          (restrictMask p'.2 p'.1.2).take (nwBlock p'.1.1.1)) encXAZY encBits := by
      have hrm : ComputableInPolyTime
          (fun p' : ((α × List Bool) × List Bool) × List Bool => restrictMask p'.2 p'.1.2)
          encXAZY encBits := by
        unfold restrictMask
        have hw : ComputableInPolyTime
            (fun p' : ((α × List Bool) × List Bool) × List Bool => p'.2) encXAZY encBits :=
          snd encXAZ encBits
        have hz : ComputableInPolyTime
            (fun p' : ((α × List Bool) × List Bool) × List Bool => p'.1.2) encXAZY encBits :=
          (snd encXA encBits).comp (fst encXAZ encBits)
        fun_prop
      exact bitsTakeWithInput hrm (hnw_xaz.comp (fst encXAZ encBits))
    have heval : ComputableInPolyTime
        (fun p' : ((α × List Bool) × List Bool) × List Bool =>
          encodedFromTable M (encBlk p'.1.1.1) p'.1.1.2
            ((restrictMask p'.2 p'.1.2).take (nwBlock p'.1.1.1))) encXAZY encBool :=
      computableInPolyTime_encodedFromTable M
        (hblk_pt.comp ((fst enc encBits).comp ((fst encXA encBits).comp (fst encXAZ encBits))))
        ((snd enc encBits).comp ((fst encXA encBits).comp (fst encXAZ encBits)))
        hread (hpow_qLen.comp hfst_xazy) (hpow_4blk1.comp hfst_xazy)
    have hgen : ComputableInPolyTime
        (fun p' : (α × List Bool) × List Bool => gen p'.1 p'.2) encXAZ encBits :=
      mapToBitsWithInput hmasks_xaz heval
    exact computableInPolyTime_seedDecider hV' hgen hseed_xa (hpow_seed.comp hfst_xa)
  refine ⟨r, q, d, ⟨hr_pt, hq_pt, hd_pt⟩, fun x => ?_⟩
  set N := (enc x).length
  set tVal := τ N with htVal
  set m := p.eval N
  have ht3 : n₀ + 3 ≤ tVal := by simp only [htVal, hτ_def]; omega
  have hBτ : 8 * Bbound N ≤ 2 ^ tVal := by
    rw [htVal, hτ_def, pow_add]
    exact Nat.mul_le_mul (by rw [pow_add]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      ((Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (he N)))
  obtain ⟨hlen, hs, hεs⟩ := nw_design_bounds hc (by omega) hBτ
  have hhard : IsAverageCaseHard (encodedSlice B M (c * (4 * tVal))) (2 ^ (4 * tVal)) := by
    have hle_n0 : n₀ ≤ c * (4 * tVal) :=
      calc n₀ ≤ tVal := by omega
        _ ≤ 4 * tVal := Nat.le_mul_of_pos_left tVal (by omega)
        _ ≤ c * (4 * tVal) := Nat.le_mul_of_pos_left _ hc
    have h := hn₀ (c * (4 * tVal)) hle_n0
    rwa [Nat.mul_div_cancel_left _ hc] at h
  set test : BooleanFunction m := fun w => V (x, List.ofFn w) with htest_def
  have htest : complexity interpretation (single test) ≤ Tc N + 2 := by
    have h := complexity_le_of_append_take L' (frame (enc x)) le_rfl (f := test) fun w => by
      rw [htest_def, List.take_of_length_le (by simp), hVL', encPair_apply, encBits_apply]
    rwa [length_frame] at h
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy _ _ _ _ hlen) hhard hs hεs test htest
  set ans := truthTableAnswers (q ⁻¹' B) r x with hans_def
  have hans_eq : ans = (List.range (2 ^ (M * encBlk x))).map fun i =>
      @decide ((BitString.enumList (M * encBlk x)).getD i [] ∈ B)
        (Classical.propDecidable _) := by
    rw [hans_def, truthTableAnswers_eq_map_range]
    rfl
  have hslice_eq : ∀ y : Fin (nwBlock x) → Bool,
      encodedFromTable M (encBlk x) ans (List.ofFn y) = encodedSlice B M (nwBlock x) y := by
    intro y
    rw [hans_eq]
    exact encodedFromTable_eq_encodedSlice B M (nwBlock x) y
  have hseeds :
      #{z : Fin (seedLen x) → Bool | V (x, gen (x, ans) (List.ofFn z)) = true} =
      #{z | test (generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
        (encodedSlice B M (c * (4 * tVal))) z) = true} := by
    refine congrArg _ (filter_congr fun z _ => ?_)
    dsimp only [gen, seedLen, nwBlock, ov, outLen]
    rw [htest_def, listGenerator_take_greedyMasks hlen]
    have hgen_eq :
        generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
          (fun y => encodedFromTable M (encBlk x) ans (List.ofFn y)) z =
        generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
          (encodedSlice B M (c * (4 * tVal))) z := by
      ext i
      exact hslice_eq _
    rw [hgen_eq]
  have hdec_iff :=
    seedDecider_eq_true_iff
      (A := {xa : α × List Bool | xa.1 ∈ A})
      (V := fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
      (x := (x, ans)) (m := m)
      (fun hx => boundedErrorAt_true_iff.mp ((hdec x).1 hx))
      (fun hx => boundedErrorAt_false_iff.mp ((hdec x).2 hx)) gen (fun xa' => seedLen xa'.1)
      (by
        have hacc : acceptCount (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
            (x, ans) m = acceptCount V x m := rfl
        rw [hacc]
        dsimp only
        rw [hseeds]
        exact hgap)
  exact hdec_iff.symm

end Cslib.Complexity
