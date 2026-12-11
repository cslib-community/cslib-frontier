/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeCutoff
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit-output quasilinear succinct 3-CNF reduction for `NTIME (2 ^ n)`

This module proves the circuit-output form of Williams's quasilinear succinct 3-SAT reduction
([Williams2014], Fact 3.1, p. 8 of the July 31, 2012 version) with a language-independent universal
constant `c > 0` (`Cslib.Complexity.CookLevin.Quasilinear.exists_circuitSuccinctReduction`).

For every language `L ∈ NTIME encBits (fun n => 2 ^ n)`, there exist polynomial-time computable
widths `q, r : List Bool → ℕ` (in unary) and a polynomial-time constructible family of De Morgan
circuits `C x : Circuit Boolean.signature (q x) (3 * (r x + 1))` such that:

* `q x ≤ |x| + c * log₂ (|x| + 2)` and `r x ≤ |x| + c * log₂ (|x| + 2)` (so the represented
  3-CNF formula `SuccinctVerifier.toCNF (C x)` has `2 ^ (q x) = 2 ^ |x| * poly(|x|)` clauses over
  `2 ^ (r x) = 2 ^ |x| * poly(|x|)` variables);
* `(C x).size ≤ c * (|x| + 1) ^ c + c` with the same universal `c` independent of `L`;
* `x ∈ L ↔ (SuccinctVerifier.toCNF (C x)).Satisfiable`.

## Architecture

1. **One universal `NTIME (2 ^ n)` language (`univLang`)**: using the `O(t log t)` windowed
   universal simulator (`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`), define a
   single language `univLang e ∈ NTIME encBits (fun n => 2 ^ n)` on words
   `delimit code ++ delimit pad ++ x` with `Diagonal.shortDesc` guarding the description length,
   certificate length `2 ^ (m - e * Nat.size (m + 1))`, and step budget
   `(2 * m + 2 + 2 ^ (m - e * Nat.size (m + 1))) * (Nat.size (m + 1) + 1)`.
   Padding `x` by `2 * (e + 1) * log₂ (|x| + 2)` bits embeds every `L ∈ NTIME (2 ^ n)` into
   `univLang e` for all sufficiently large `|x| ≥ N₀(L)` with only `O(log |x|)` length overhead.
2. **One fixed reduction and circuit compiler**: apply `exists_polySuccinctReduction` and
   `CircuitValue.exists_uniformCircuitFamily` once to `univLang e`, yielding a single uniform
   De Morgan decoder family `D_u` whose logarithmic slack and polynomial size exponent depend
   only on `univLang e` (hence are completely independent of `L`).
3. **Finite patching for short inputs**: for the finitely many inputs with `|x| < N₁(L)`, emit a
   constant-size `1`-input, `3`-output satisfiable or unsatisfiable 3-CNF circuit according to
   `x ∈ L`, computed in polynomial time via `Set.Finite.mem_P`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_circuitSuccinctReduction`: circuit-output
  quasilinear succinct 3-CNF reduction for `NTIME (2 ^ n)` with a universal constant `c > 0`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1 (p. 8 of the
  July 31, 2012 version).
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  Turing.MultiTapeTM.Universal Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Complexity Cslib.Logic.PL

/-! ### Arithmetic helpers -/

private theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    rw [pow_succ' 2 k]
    exact hlin.trans (Nat.mul_le_mul_left 2 ih)

private theorem mul_log_le_add_two {A n : ℕ} (hn : 2 ^ max A 4 ≤ n + 2) :
    A * Nat.log 2 (n + 2) ≤ n + 2 := by
  set m := Nat.log 2 (n + 2)
  have hm : max A 4 ≤ m := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have h1 : A * m ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right m ((le_max_left A 4).trans hm)
  exact (h1.trans (sq_le_two_pow ((le_max_right A 4).trans hm))).trans
    (Nat.pow_log_le_self 2 (by omega))

/-! ### One universal `NTIME (2 ^ n)` language -/

/-- Certificate length `2 ^ (m - e * Nat.size (m + 1))` for `univLang e` at input length `m`. -/
private def univCertLen (e m : ℕ) : ℕ :=
  2 ^ (m - e * Nat.size (m + 1))

/-- Step budget on an input of length `m`, dominating every linear multiple of `2 m + 2 + V`. -/
private def univBudget (e m : ℕ) : ℕ :=
  (2 * m + 2 + univCertLen e m) * (Nat.size (m + 1) + 1)

/-- Simulation step of `univVerifier`: decode `undelimit p.1`, extract `dropDelimited² p.1`,
and run `Universal.universal` for `univBudget e p.1.length` steps. -/
private def univSim (e : ℕ) (p : List Bool × List Bool) : Bool :=
  !Diagonal.verdict (universal
    (decodeDesc (undelimit p.1),
      (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
      univBudget e p.1.length))

/-- Verifier of the universal `NTIME (2 ^ n)` language: guards description size by `shortDesc`. -/
private def univVerifier (e : ℕ) (p : List Bool × List Bool) : Bool :=
  if Diagonal.shortDesc p.1 then univSim e p else false

/-- One fixed universal language in `NTIME (2 ^ n)`. -/
private def univLang (e : ℕ) : Set (List Bool) :=
  {y | ∃ v : List Bool, v.length = univCertLen e y.length ∧ univVerifier e (y, v) = true}

/-- Embed an instance `x` for a machine description `code` with `O(log |x|)` padding bits. -/
private def embed (e : ℕ) (code x : List Bool) : List Bool :=
  delimit code ++ delimit (List.replicate ((e + 1) * Nat.log 2 (x.length + 2)) false) ++ x

private theorem certExp_mul_univCertLen_le {e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    (m - e * Nat.size (m + 1) + 1) * univCertLen e m ≤ 2 ^ m := by
  unfold univCertLen
  by_cases h : e * Nat.size (m + 1) ≤ m
  · have h1 : m - e * Nat.size (m + 1) + 1 ≤ m + 1 := by omega
    have h2 : m + 1 < 2 ^ Nat.size (m + 1) := Nat.lt_size_self (m + 1)
    have h3 : 2 ^ Nat.size (m + 1) ≤ 2 ^ (e * Nat.size (m + 1)) :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_mul_of_pos_left _ he)
    calc (m - e * Nat.size (m + 1) + 1) * 2 ^ (m - e * Nat.size (m + 1))
        ≤ 2 ^ (e * Nat.size (m + 1)) * 2 ^ (m - e * Nat.size (m + 1)) :=
          Nat.mul_le_mul_right _ (h1.trans (h2.le.trans h3))
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le h]
  · have h0 : m - e * Nat.size (m + 1) = 0 := by omega
    rw [h0, zero_add, pow_zero, mul_one]
    exact Nat.one_le_two_pow

private theorem pow_mul_univCertLen_le {e d : ℕ} (hed : d ≤ e) (m : ℕ) :
    (m + 2) ^ d * univCertLen e m ≤ (m + 2) ^ d + 2 ^ m := by
  unfold univCertLen
  by_cases h : e * Nat.size (m + 1) ≤ m
  · have h1 : m + 2 ≤ 2 ^ Nat.size (m + 1) := Nat.lt_size_self (m + 1)
    have h2 : (m + 2) ^ d ≤ 2 ^ (e * Nat.size (m + 1)) :=
      calc (m + 2) ^ d ≤ (2 ^ Nat.size (m + 1)) ^ d := Nat.pow_le_pow_left h1 d
        _ = 2 ^ (d * Nat.size (m + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (e * Nat.size (m + 1)) :=
            Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_right _ hed)
    have h3 : (m + 2) ^ d * 2 ^ (m - e * Nat.size (m + 1)) ≤ 2 ^ m := by
      calc (m + 2) ^ d * 2 ^ (m - e * Nat.size (m + 1))
          ≤ 2 ^ (e * Nat.size (m + 1)) * 2 ^ (m - e * Nat.size (m + 1)) :=
            Nat.mul_le_mul_right _ h2
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le h]
    omega
  · have h0 : m - e * Nat.size (m + 1) = 0 := by omega
    rw [h0, pow_zero, mul_one]
    exact Nat.le_add_right _ _

private theorem computableInPolyTime_univCertExp (e : ℕ) :
    ComputableInPolyTime (fun y : List Bool => y.length - e * Nat.size (y.length + 1))
      encBits encUnary := by
  have hsz : ComputableInPolyTime (fun y : List Bool => Nat.size (y.length + 1))
      encBits encUnary :=
    binary_size.comp (unary_to_binary.comp (by fun_prop))
  fun_prop

private theorem computableInPolyTime_univBudget (e : ℕ) :
    ComputableInPolyTime (fun y : List Bool => univBudget e y.length) encBits encNat := by
  have hcert : ComputableInPolyTime (fun y : List Bool => univCertLen e y.length)
      encBits encNat :=
    binary_two_pow.comp (computableInPolyTime_univCertExp e)
  have hlin : ComputableInPolyTime (fun y : List Bool => 2 * y.length + 2) encBits encNat :=
    unary_to_binary.comp (by fun_prop)
  have hsz0 : ComputableInPolyTime (fun y : List Bool => Nat.size (y.length + 1))
      encBits encUnary :=
    binary_size.comp (unary_to_binary.comp (by fun_prop))
  have hsz : ComputableInPolyTime (fun y : List Bool => Nat.size (y.length + 1) + 1)
      encBits encNat :=
    unary_to_binary.comp (by fun_prop)
  unfold univBudget
  exact binary_mul' (binary_add' hlin hcert) hsz

/-- Pure arithmetic kernel bounding the `O(t log t)` simulation cost of `univSim`. -/
private theorem univSim_arith (ce cO N A B D dlen Mlen Nl Bl Y E : ℕ)
    (hDlen : dlen ≤ ce * D) (hM : Mlen ≤ 1) (hNl : Nl ≤ 6 * N) (hBl : Bl ≤ Y)
    (hYpos : 1 ≤ Y)
    (hE : E ≤ cO * (N + A + (2 * N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y) + 1)) :
    (N + A + (2 * N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y)) + E + 1 ≤
      (40 * (cO + 1) * (ce + 3) ^ 6 + 80) * (N + A + B + (D + 1) ^ 6 * Y + 1) := by
  set W := N + A + B + (D + 1) ^ 6 * Y
  set P := (ce + 3) ^ 6
  set U := P * (W + 1)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hceP : ce ≤ P := (by omega : ce ≤ ce + 3).trans (Nat.le_self_pow (by decide) _)
  have hDM : dlen + Mlen + 2 ≤ (ce + 3) * (D + 1) := by nlinarith
  have hUterm : (dlen + Mlen + 2) ^ 6 * Y ≤ P * ((D + 1) ^ 6 * Y) := by
    calc (dlen + Mlen + 2) ^ 6 * Y
        ≤ ((ce + 3) * (D + 1)) ^ 6 * Y := Nat.mul_le_mul_right Y (Nat.pow_le_pow_left hDM 6)
      _ = P * ((D + 1) ^ 6 * Y) := by rw [mul_pow, mul_assoc]
  have hD6Y : D ≤ (D + 1) ^ 6 * Y :=
    ((Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_right _ hYpos)
  have h2dlen : dlen ≤ U :=
    hDlen.trans ((Nat.mul_le_mul hceP hD6Y).trans (Nat.mul_le_mul_left P (by omega)))
  have hUterm' : (dlen + Mlen + 2) ^ 6 * Y ≤ U :=
    hUterm.trans (Nat.mul_le_mul_left P (by omega))
  have hBlW : Bl ≤ W := by
    have hYle : Y ≤ (D + 1) ^ 6 * Y :=
      Nat.le_mul_of_pos_left Y (Nat.pow_pos (show 0 < D + 1 by omega))
    omega
  have hWU : W + 1 ≤ U := Nat.le_mul_of_pos_left (W + 1) h1P
  have hCore : N + A + (2 * N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y) ≤ 27 * U := by omega
  have hE2 : E ≤ 27 * (cO * U) + cO := by
    have := hE.trans (Nat.mul_le_mul_left cO (by omega : _ ≤ 27 * U + 1))
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm cO 27, Nat.mul_assoc] at this
    exact this
  have hcOU : cO ≤ cO * U := Nat.le_mul_of_pos_right _ (Nat.mul_pos h1P (Nat.succ_pos W))
  have h4 : (40 * (cO + 1) * P + 80) * (W + 1) = 40 * (cO * U) + 40 * U + 80 * (W + 1) := by
    dsimp only [U]
    ring
  omega

/-- Single-step algebraic wrapper plugging concrete input-length bounds into `univSim_arith`. -/
private theorem univSim_mono_bound {dd ed db ce cO e : ℕ} (p : List Bool × List Bool)
    (hDlen : descLen (decodeDesc (undelimit p.1)) ≤ ce * ((undelimit p.1).length + 1) ^ ed)
    (hO : (eOut (universal (decodeDesc (undelimit p.1),
        (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
        univBudget e p.1.length))).length ≤
      cO * ((encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
        (((encProd encBits encBits p).length + (encProd encBits encBits p).length) +
          ((encProd encBits encBits p).length + (p.1.length + 1) ^ db)) +
        ((eIn (decodeDesc (undelimit p.1),
          (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
          univBudget e p.1.length)).length +
          (descLen (decodeDesc (undelimit p.1)) +
            listMax id ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit) + 2) ^ 6 *
            ((univBudget e p.1.length + 1) *
              (Nat.log 2 (univBudget e p.1.length + 1) + 1))) + 1)) :
    (encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
      (((encProd encBits encBits p).length + (encProd encBits encBits p).length) +
        ((encProd encBits encBits p).length + (p.1.length + 1) ^ db)) +
      ((eIn (decodeDesc (undelimit p.1),
        (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
        univBudget e p.1.length)).length +
        (descLen (decodeDesc (undelimit p.1)) +
          listMax id ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit) + 2) ^ 6 *
          ((univBudget e p.1.length + 1) *
            (Nat.log 2 (univBudget e p.1.length + 1) + 1))) +
      (eOut (universal (decodeDesc (undelimit p.1),
        (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
        univBudget e p.1.length))).length + 1 ≤
      (40 * (cO + 1) * (ce + 3) ^ 6 + 80) *
        ((encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
          (p.1.length + 1) ^ db +
          (((undelimit p.1).length + 1) ^ ed + 1) ^ 6 *
            ((univBudget e p.1.length + 1) *
              (Nat.log 2 (univBudget e p.1.length + 1) + 1)) + 1) := by
  have hM : listMax id ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit) ≤ 1 := by
    refine listMax_le fun a ha => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    cases b <;> decide
  have hNl : (encList encUnary
      ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit)).length ≤
      6 * (encProd encBits encBits p).length := by
    have h1 := length_encList_map_eBit_le (delimit (dropDelimited (dropDelimited p.1)) ++ p.2)
    have h2 := length_dropDelimited_le (dropDelimited p.1)
    have h3 := length_dropDelimited_le p.1
    enc_len at h1 h2 h3 ⊢
  have hBl : (encNat (univBudget e p.1.length)).length ≤
      (univBudget e p.1.length + 1) * (Nat.log 2 (univBudget e p.1.length + 1) + 1) :=
    (length_encNat_le_self _).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have heIn_eq :
      (eIn (decodeDesc (undelimit p.1),
        (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
        univBudget e p.1.length)).length =
      2 * descLen (decodeDesc (undelimit p.1)) + 1 +
        (2 * (encList encUnary
            ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit)).length + 1 +
          (encNat (univBudget e p.1.length)).length) := by
    simp only [eIn, length_encProd, descLen]
  rw [heIn_eq] at hO ⊢
  have hE : (eOut (universal (decodeDesc (undelimit p.1),
      (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
      univBudget e p.1.length))).length ≤
      cO * ((encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
        (2 * (encProd encBits encBits p).length +
          ((encProd encBits encBits p).length + (p.1.length + 1) ^ db)) +
        ((2 * descLen (decodeDesc (undelimit p.1)) + 1 +
            (2 * (encList encUnary
                ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit)).length + 1 +
              (encNat (univBudget e p.1.length)).length)) +
          (descLen (decodeDesc (undelimit p.1)) +
            listMax id ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit) + 2) ^ 6 *
            ((univBudget e p.1.length + 1) *
              (Nat.log 2 (univBudget e p.1.length + 1) + 1))) + 1) :=
    hO.trans (Nat.mul_le_mul_left cO (by omega))
  have hArith := univSim_arith ce cO (encProd encBits encBits p).length
    (((undelimit p.1).length + 1) ^ dd) ((p.1.length + 1) ^ db)
    (((undelimit p.1).length + 1) ^ ed)
    (descLen (decodeDesc (undelimit p.1)))
    (listMax id ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit))
    (encList encUnary
      ((delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit)).length
    (encNat (univBudget e p.1.length)).length
    ((univBudget e p.1.length + 1) * (Nat.log 2 (univBudget e p.1.length + 1) + 1))
    (eOut (universal (decodeDesc (undelimit p.1),
      (delimit (dropDelimited (dropDelimited p.1)) ++ p.2).map eBit,
      univBudget e p.1.length))).length
    hDlen hM hNl hBl (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hE
  omega

attribute [local irreducible] ComputableInO Universal.decodeDesc Universal.eDesc in
private theorem exists_computableInO_univSim :
    ∃ dd ed : ℕ, ∀ e : ℕ, ∃ db : ℕ,
      ComputableInO (univSim e) (encProd encBits encBits) encBool
        (fun p => (encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
          (p.1.length + 1) ^ db +
          (((undelimit p.1).length + 1) ^ ed + 1) ^ 6 *
            ((univBudget e p.1.length + 1) * (Nat.log 2 (univBudget e p.1.length + 1) + 1)))
        (fun p => (encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
          (p.1.length + 1) ^ db +
          (((undelimit p.1).length + 1) ^ ed + 1) ^ 6 *
            ((univBudget e p.1.length + 1) * (Nat.log 2 (univBudget e p.1.length + 1) + 1))) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  refine ⟨dd, ed, fun e => ?_⟩
  obtain ⟨db, _, hbud⟩ := (computableInPolyTime_univBudget e).exists_degree
  refine ⟨db, ?_⟩
  set encP := encProd encBits encBits
  have hfst := ComputableInO.fst encBits encBits
  have hsnd := ComputableInO.snd encBits encBits
  have hund : ComputableInO undelimit encBits encBits (fun y => y.length) (fun y => y.length) :=
    ComputableInO.of_linear (.of_undelimit fun _ => rfl)
  have hdrop : ComputableInO dropDelimited encBits encBits
      (fun y => y.length) (fun y => y.length) :=
    ComputableInO.of_linear (.of_dropDelimited fun _ => rfl)
  have hdesc := hdec.inO.comp (hund.comp_linear hfst)
  have hword : ComputableInO (fun p : List Bool × List Bool =>
      delimit (dropDelimited (dropDelimited p.1)) ++ p.2) encP encBits
      (fun p => (encP p).length + (encP p).length) (fun p => (encP p).length + (encP p).length) :=
    ((hdrop.comp_linear (hdrop.comp_linear hfst)).prod hsnd).of_enc_eq fun _ => rfl
  have hsym := Universal.computableInO_map_eBit.comp_linear hword
  have hclock := hbud.inO.comp hfst
  have hU := computableInO_universal_nlogn.comp (hdesc.prod (hsym.prod hclock))
  have hv := Diagonal.computableInO_verdict_linear.comp hU
  have hnot := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    (fun b : Bool => !b)).inO_one.comp hv
  obtain ⟨cO, hcO⟩ := hU.length_le
  refine (hnot.mono (40 * (cO + 1) * (ce + 3) ^ 6 + 80) (fun p => ?_) (fun p => ?_)).of_enc_eq
    fun _ => rfl
  all_goals
    have hDlen : descLen (decodeDesc (undelimit p.1)) ≤ ce * ((undelimit p.1).length + 1) ^ ed := by
      simpa only [descLen, encBits_apply] using hce (undelimit p.1)
    have hO := hcO p
    simp only [Function.comp_apply, encBits_apply, encBool_apply, List.length_singleton] at hO ⊢
    exact univSim_mono_bound p hDlen hO

/-- Bound the `univSim` cost on `(y, v)` when `shortDesc y = true` and `v.length = univCertLen`. -/
private theorem univSim_cost_le {dd ed db e Cdd Cdb Csim : ℕ}
    (he : 6 * ed + 3 ≤ e)
    (hCdd : ∀ m, (m + 1) ^ dd ≤ Cdd * 2 ^ m)
    (hCdb : ∀ m, (m + 1) ^ db ≤ Cdb * 2 ^ m)
    (hCsim : ∀ m, (m + 2) ^ (6 * ed + 3) ≤ Csim * 2 ^ m)
    {y v : List Bool} (hv : v.length = univCertLen e y.length)
    (hs : Diagonal.shortDesc y = true) :
    (encProd encBits encBits (y, v)).length + ((undelimit y).length + 1) ^ dd +
      (y.length + 1) ^ db +
      (((undelimit y).length + 1) ^ ed + 1) ^ 6 *
        ((univBudget e y.length + 1) * (Nat.log 2 (univBudget e y.length + 1) + 1)) ≤
      (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length := by
  set m := y.length with hm
  set V := univCertLen e m with hVdef
  have hV1 : 1 ≤ V := Nat.one_le_two_pow
  have hVle : V ≤ 2 ^ m := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)
  have hm2m : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hsh : 2 ^ (undelimit y).length ≤ m := of_decide_eq_true hs
  have hu_le : (undelimit y).length ≤ m := Nat.lt_two_pow_self.le.trans hsh
  have h1 : (encProd encBits encBits (y, v)).length ≤ 4 * 2 ^ m := by enc_len [hv, ← hm, ← hVdef]
  have h2 : ((undelimit y).length + 1) ^ dd ≤ Cdd * 2 ^ m :=
    (hCdd _).trans (Nat.mul_le_mul_left _ (hsh.trans (by omega)))
  have h3 : (m + 1) ^ db ≤ Cdb * 2 ^ m := hCdb m
  have hD6 : (((undelimit y).length + 1) ^ ed + 1) ^ 6 ≤ 64 * (m + 2) ^ (6 * ed) := by
    have hDed : ((undelimit y).length + 1) ^ ed + 1 ≤ 2 * (m + 2) ^ ed := by
      have hpow := Nat.pow_le_pow_left (show (undelimit y).length + 1 ≤ m + 2 by omega) ed
      have hpos : 1 ≤ (m + 2) ^ ed := Nat.one_le_pow _ _ (by omega)
      omega
    calc (((undelimit y).length + 1) ^ ed + 1) ^ 6
        ≤ (2 * (m + 2) ^ ed) ^ 6 := Nat.pow_le_pow_left hDed 6
      _ = 64 * (m + 2) ^ (6 * ed) := by
          rw [mul_pow, ← pow_mul, mul_comm ed 6]
          norm_num
  have hbud_le : univBudget e m + 1 ≤ 8 * (m + 2) ^ 2 * V := by
    have hsz : Nat.size (m + 1) + 1 ≤ 2 * (m + 2) := by
      have : Nat.size (m + 1) ≤ m + 1 := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have hlin : 2 * m + 2 + V ≤ 3 * (m + 2) * V := by
      have h3 : 2 * m + 2 ≤ 2 * (m + 2) * V :=
        (by omega : 2 * m + 2 ≤ 2 * (m + 2)).trans (Nat.le_mul_of_pos_right _ hV1)
      have h4 : V ≤ (m + 2) * V := Nat.le_mul_of_pos_left V (by omega)
      have : 3 * (m + 2) * V = 2 * (m + 2) * V + (m + 2) * V := by ring
      omega
    have hprod := Nat.mul_le_mul hlin hsz
    have hpos : 1 ≤ (m + 2) ^ 2 * V := Nat.mul_pos (Nat.pow_pos (by omega)) hV1
    have : 8 * (m + 2) ^ 2 * V = (3 * (m + 2) * V) * (2 * (m + 2)) + 2 * ((m + 2) ^ 2 * V) := by
      ring
    rw [univBudget, ← hVdef]
    omega
  have hlog_le : Nat.log 2 (univBudget e m + 1) + 1 ≤ 5 * (m + 2) := by
    have hpow8 : 8 * (m + 2) ^ 2 * V ≤ 2 ^ (3 * m + 8) := by nat_log
    have : Nat.log 2 (univBudget e m + 1) < 5 * (m + 2) := by nat_log
    omega
  have hmain : (((undelimit y).length + 1) ^ ed + 1) ^ 6 *
      ((univBudget e m + 1) * (Nat.log 2 (univBudget e m + 1) + 1)) ≤
      (2560 * Csim + 2560) * 2 ^ m := by
    have hprod := Nat.mul_le_mul hD6 (Nat.mul_le_mul hbud_le hlog_le)
    have hrw : 64 * (m + 2) ^ (6 * ed) * (8 * (m + 2) ^ 2 * V * (5 * (m + 2))) =
        2560 * ((m + 2) ^ (6 * ed + 3) * V) := by
      rw [show 6 * ed + 3 = 6 * ed + 2 + 1 by omega, pow_succ, pow_add]
      ring
    have hmulV := pow_mul_univCertLen_le (e := e) (d := 6 * ed + 3) he m
    calc _ ≤ 2560 * ((m + 2) ^ (6 * ed + 3) * V) := by rwa [← hrw]
      _ ≤ 2560 * ((m + 2) ^ (6 * ed + 3) + 2 ^ m) := Nat.mul_le_mul_left 2560 hmulV
      _ ≤ 2560 * (Csim * 2 ^ m + 2 ^ m) :=
          Nat.mul_le_mul_left 2560 (Nat.add_le_add_right (hCsim m) _)
      _ = (2560 * Csim + 2560) * 2 ^ m := by ring
  have heq : (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ m =
      4 * 2 ^ m + Cdd * 2 ^ m + Cdb * 2 ^ m + (2560 * Csim + 2560) * 2 ^ m := by ring
  omega

/-- **One fixed universal language lies in `NTIME (2 ^ n)`.** -/
private theorem exists_univLang_mem_NTIME :
    ∃ e : ℕ, 1 ≤ e ∧ univLang e ∈ NTIME encBits (fun n => 2 ^ n) := by
  obtain ⟨dd, ed, hsim_all⟩ := exists_computableInO_univSim
  set e := 6 * ed + 3
  obtain ⟨db, hsim⟩ := hsim_all e
  obtain ⟨Te, Se, hTe, hSe, hExpO⟩ := (computableInPolyTime_univCertExp e).exists_computableInO
  obtain ⟨CTe, hCTe⟩ := PolyBounded.exists_le_mul_two_pow hTe
  obtain ⟨CSe, hCSe⟩ := PolyBounded.exists_le_mul_two_pow hSe
  have hℓ : ComputableInO (fun y : List Bool => univCertLen e y.length) encBits encUnary
      (fun y => (CTe + 1) * 2 ^ y.length) (fun y => (CSe + 1) * 2 ^ y.length) := by
    refine ((ComputableInO.unary_two_pow.comp hExpO).mono_le (fun y => ?_) (fun y => ?_)).of_enc_eq
      fun _ => rfl
    · have h1 := hCTe y
      have h2 := certExp_mul_univCertLen_le (e := e) (by omega) y.length
      simp only [encBits_apply] at h1 ⊢
      unfold univCertLen at h2
      exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_one_mul CTe _).symm
    · have h1 := hCSe y
      have h2 : univCertLen e y.length ≤ 2 ^ y.length :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)
      simp only [encBits_apply] at h1 ⊢
      unfold univCertLen at h2
      exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_one_mul CSe _).symm
  have hc₀ := Diagonal.computableInO_shortDesc.comp_linear (ComputableInO.fst encBits encBits)
  have hV := hc₀.ite hsim (ComputableInO.const (encIn := encProd encBits encBits)
    (encMid := encBool) false)
  obtain ⟨Cdd, hCdd⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 1) ^ dd) (by fun_prop)
  obtain ⟨Cdb, hCdb⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 1) ^ db) (by fun_prop)
  obtain ⟨Csim, hCsim⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 2) ^ (6 * ed + 3)) (by fun_prop)
  refine ⟨e, by omega, setOf_exists_mem_NTIME hℓ hV
    (C := 1 + (CTe + 1) + 4 + (4 + Cdd + Cdb + 2560 * Csim + 2560)) fun y v hv => ?_⟩
  have hm2m : y.length + 1 ≤ 2 ^ y.length := Nat.lt_two_pow_self
  have hVle : v.length ≤ 2 ^ y.length :=
    hv.le.trans (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _))
  have hlen : (encProd encBits encBits (y, v)).length ≤ 4 * 2 ^ y.length := by enc_len
  simp only [encBits_apply, Function.comp_apply]
  have hsum : (1 + (CTe + 1) + 4 + (4 + Cdd + Cdb + 2560 * Csim + 2560)) * 2 ^ y.length =
      2 ^ y.length + (CTe + 1) * 2 ^ y.length + 4 * 2 ^ y.length +
        (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length := by ring
  split_ifs with hs
  · have hbound := univSim_cost_le (e := e) le_rfl hCdd hCdb hCsim hv hs
    omega
  · have h4g : 4 * 2 ^ y.length ≤ (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Universality of `univLang e` with `O(log |x|)` padding -/

private theorem length_embed (e : ℕ) (code x : List Bool) :
    (embed e code x).length =
      x.length + 2 * (e + 1) * Nat.log 2 (x.length + 2) + (2 * code.length + 2) := by
  simp only [embed, List.length_append, length_delimit, List.length_replicate]
  ring

private theorem computableInPolyTime_embed (e : ℕ) (code : List Bool) :
    ComputableInPolyTime (embed e code) encBits encBits := by
  have hsz : ComputableInPolyTime (fun x : List Bool => Nat.size (x.length + 2))
      encBits encUnary :=
    binary_size.comp (unary_to_binary.comp (by fun_prop))
  have hlog : ComputableInPolyTime (fun x : List Bool => Nat.log 2 (x.length + 2))
      encBits encUnary :=
    (ComputableInPolyTime.unary_sub.comp (hsz.prod (const 1))).of_enc_eq fun x => by
      simp only [Function.comp_apply]
      congr 1
      have := Nat.size_eq_log_two_add_one (by omega : x.length + 2 ≠ 0)
      omega
  have hpad : ComputableInPolyTime
      (fun x : List Bool => List.replicate ((e + 1) * Nat.log 2 (x.length + 2)) false)
      encBits encBits :=
    (bitsReplicate false).comp (by fun_prop)
  unfold embed
  exact bitsAppend (bitsAppend (const (delimit code)) (delimit.comp hpad)) id'

/-- On long inputs `x`, `univCertLen e (embed e code x).length` dominates `cL * 2 ^ |x| + cL`. -/
private theorem embed_certLen_ge {e cL : ℕ} {code x : List Bool}
    (h1 : 2 ^ max (2 * (e + 1)) 4 ≤ x.length + 2)
    (h2 : 2 * code.length + 2 ≤ x.length)
    (h3 : 2 ^ (3 * e + Nat.size (2 * cL + 2)) ≤ x.length + 2) :
    cL * 2 ^ x.length + cL ≤ univCertLen e (embed e code x).length := by
  set A := 2 * (e + 1)
  set y := embed e code x
  have hy_len : y.length = x.length + A * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
    length_embed e code x
  have hAlog : A * Nat.log 2 (x.length + 2) ≤ x.length + 2 := mul_log_le_add_two h1
  have hy_upper : y.length + 1 ≤ 4 * (x.length + 2) := by omega
  have hsize_y : Nat.size (y.length + 1) ≤ Nat.log 2 (x.length + 2) + 3 := by
    have hs1 := Nat.size_le_size hy_upper
    have hs2 := Nat.size_eq_log_two_add_one (by omega : 4 * (x.length + 2) ≠ 0)
    have hs3 : Nat.log 2 (4 * (x.length + 2)) = Nat.log 2 (x.length + 2) + 2 := by
      rw [show 4 * (x.length + 2) = (x.length + 2) * 2 * 2 by ring,
        Nat.log_mul_base Nat.one_lt_two (by omega),
        Nat.log_mul_base Nat.one_lt_two (by omega)]
    omega
  have hlog_ge : 3 * e + Nat.size (2 * cL + 2) ≤ Nat.log 2 (x.length + 2) :=
    Nat.le_log_of_pow_le Nat.one_lt_two h3
  have hexp : x.length + Nat.size (2 * cL + 2) ≤ y.length - e * Nat.size (y.length + 1) := by
    have hmul : e * Nat.size (y.length + 1) ≤ e * Nat.log 2 (x.length + 2) + 3 * e := by
      have := Nat.mul_le_mul_left e hsize_y
      rw [Nat.mul_add, Nat.mul_comm e 3] at this
      exact this
    have hA_ge : (e + 1) * Nat.log 2 (x.length + 2) ≤ A * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have : (e + 1) * Nat.log 2 (x.length + 2) =
        e * Nat.log 2 (x.length + 2) + Nat.log 2 (x.length + 2) := by ring
    omega
  have hpow := Nat.pow_le_pow_right Nat.one_lt_two.le hexp
  rw [pow_add] at hpow
  have hsz := Nat.lt_size_self (2 * cL + 2)
  have h2pow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hlin : cL * 2 ^ x.length + cL ≤ 2 ^ x.length * (2 * cL + 2) := by nlinarith
  exact hlin.trans ((Nat.mul_le_mul_left _ hsz.le).trans hpow)

/-- **Universality of `univLang e`**: every `L ∈ NTIME (2 ^ n)` embeds into `univLang e` on all
sufficiently long inputs via `embed e code`. -/
private theorem exists_embed_of_mem_NTIME (e : ℕ) {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits (fun n => 2 ^ n)) :
    ∃ (code : List Bool) (N₀ : ℕ), ∀ x : List Bool, N₀ ≤ x.length →
      (x ∈ L ↔ embed e code x ∈ univLang e) := by
  obtain ⟨V, cL, hV, hmem⟩ := exists_verifier_of_mem_NTIME hL
  obtain ⟨c', ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  set code := eDesc (desc eS eBit tm)
  set N₀ := max (2 ^ max (2 * (e + 1)) 4) (max (2 * code.length + 2)
    (max (2 ^ code.length) (max (2 ^ c') (2 ^ (3 * e + Nat.size (2 * cL + 2))))))
  refine ⟨code, N₀, fun x hx => ?_⟩
  set y := embed e code x
  have hy_ge : x.length ≤ y.length := by
    have : y.length =
        x.length + 2 * (e + 1) * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
      length_embed e code x
    omega
  have hcert_ge : cL * 2 ^ x.length + cL ≤ univCertLen e y.length :=
    embed_certLen_ge
      (by
        have : 2 ^ max (2 * (e + 1)) 4 ≤ N₀ := le_max_left _ _
        omega)
      (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx)
      (by
        have : 2 ^ (3 * e + Nat.size (2 * cL + 2)) ≤ N₀ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))
        omega)
  have hund : undelimit y = code := by
    simp [y, embed, List.append_assoc, undelimit_delimit_append]
  have hdrop : dropDelimited (dropDelimited y) = x := by
    simp [y, embed, List.append_assoc, dropDelimited_delimit_append]
  have hshort : Diagonal.shortDesc y = true := by
    rw [Diagonal.shortDesc, decide_eq_true_eq, hund]
    have : 2 ^ code.length ≤ N₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hc'_le : c' ≤ Nat.size (y.length + 1) + 1 := by
    have h2c' : 2 ^ c' ≤ y.length + 1 := by
      have : 2 ^ c' ≤ N₀ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      omega
    have := Nat.lt_size.mpr h2c'
    omega
  rw [hmem x (univCertLen e y.length) hcert_ge]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hbudget : c' * ((encProd encBits encBits (x, v)).length + 1) ≤ univBudget e y.length := by
    have hlen : (encProd encBits encBits (x, v)).length + 1 ≤
        2 * y.length + 2 + univCertLen e y.length := by enc_len [hv]
    rw [univBudget, Nat.mul_comm (2 * y.length + 2 + univCertLen e y.length)]
    exact Nat.mul_le_mul hc'_le hlen
  obtain ⟨hhalt, hout⟩ := (htm (x, v)).runFrom_of_le hbudget
  simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
  have hsim : univVerifier e (y, v) = V (x, v) := by
    simp only [univVerifier, hshort, ↓reduceIte, univSim, hund, hdrop, code,
      decodeDesc_eDesc, universal_desc, hout]
    simp only [List.map_cons, List.map_nil, Cfg.Halted] at hhalt ⊢
    rw [hhalt]
    cases V (x, v) <;> simp [Diagonal.verdict, eBit]
  rw [hsim]

/-! ### Bridging `PolySuccinctReduction` clauses to De Morgan `SuccinctVerifier` circuits -/

/-- Bit layout of a 3-CNF clause for `r`-bit variables: each literal is its `r`-bit big-endian
variable index followed by its sign bit. -/
private def clauseOutputBits (r : ℕ) (c : Clause ℕ) : List Bool :=
  c.flatMap fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]

private theorem computableInPolyTime_clauseOutputBits {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {c : α → Clause ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun z => clauseOutputBits (r z) (c z)) enc encBits :=
  listToBits.comp <| flatMapWithInput hc <| by
    have := bitsToList.comp <| Cslib.Complexity.binaryWord_polyTime
      (w := fun q : α × (ℕ × Bool) => r q.1) (a := fun q => q.2.1)
      (input := encProd enc (encProd encNat encBool)) (by polytime) (by polytime)
    polytime

private theorem getD_clauseOutputBits {r : ℕ} {c : Clause ℕ} (hcr : ∀ l ∈ c, l.1 < 2 ^ r)
    {j i : ℕ} (hj : j < c.length) (hi : i ≤ r) :
    (clauseOutputBits r c).getD (j * (r + 1) + i) false =
      (Cslib.BitString.binaryWord r c[j].1 ++ [c[j].2]).getD i false := by
  simp only [clauseOutputBits, List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add c (fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]) (r + 1)
    (fun l hl => by simp [Cslib.BitString.length_binaryWord (hcr l hl)]) hj (by omega)]

private theorem relabel_clause {q r : ℕ} (D : Circuit signature q (3 * (r + 1)))
    {c : Clause ℕ} (hc : c.length = 3) (hcr : ∀ l ∈ c, l.1 < 2 ^ r) (b : BitString q)
    (hD : ∀ w : Fin (3 * (r + 1)),
      D.eval interpretation b w = (clauseOutputBits r c).getD w false) :
    (SuccinctVerifier.clause D b).relabel (fun v => Cslib.BitString.binaryValue (List.ofFn v)) =
      c := by
  refine List.ext_getElem (by simp [SuccinctVerifier.clause, hc]) fun j h₁ h₂ => ?_
  have hj : j < 3 := by simpa [SuccinctVerifier.clause] using h₁
  have hl := hcr _ (List.getElem_mem h₂)
  have hlen := Cslib.BitString.length_binaryWord hl
  simp only [Clause.relabel, List.getElem_map, SuccinctVerifier.clause, List.getElem_ofFn, Prod.map]
  refine Prod.ext ?_ ?_
  · have hbits : (List.ofFn fun i : Fin r => D.eval interpretation b
        (SuccinctVerifier.addressWire r ⟨j, hj⟩ i)) = Cslib.BitString.binaryWord r c[j].1 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn, hD, SuccinctVerifier.addressWire]
      dsimp only
      have hi_le : i ≤ r := by
        simp only [List.length_ofFn] at hi₁
        omega
      rw [getD_clauseOutputBits hcr h₂ hi_le]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        List.getElem?_eq_getElem hi₂]
    rw [hbits, Cslib.BitString.binaryValue_binaryWord]
  · simp only [id]
    rw [hD, SuccinctVerifier.signWire]
    dsimp only
    rw [getD_clauseOutputBits hcr h₂ le_rfl,
      List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
    rfl

/-- If `D` outputs the bit layout of `R.clause` at every address, then `SuccinctVerifier.toCNF D`
is equisatisfiable with `R.formula y`. -/
private theorem satisfiable_toCNF_iff_formula {H : Set (List Bool)}
    (R : PolySuccinctReduction H) {y : List Bool}
    {D : Circuit signature (R.addressBits y) (3 * (R.variableBits y + 1))}
    (hD : ∀ (b : BitString (R.addressBits y)) (w : Fin (3 * (R.variableBits y + 1))),
      D.eval interpretation b w =
        (clauseOutputBits (R.variableBits y)
          (R.clause (y, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false) :
    (SuccinctVerifier.toCNF D).Satisfiable ↔ (R.formula y).Satisfiable := by
  have heval (τ : BitString (R.variableBits y) → Bool) :
      (SuccinctVerifier.toCNF D).eval τ = true ↔
        (R.formula y).eval (fun v => τ (Cslib.BitString.ofList _
          (Cslib.BitString.binaryWord (R.variableBits y) v))) = true := by
    have hcl (b : BitString (R.addressBits y)) :
        (SuccinctVerifier.clause D b).eval τ =
          (R.clause (y, Cslib.BitString.binaryValue (List.ofFn b))).eval
            (fun v => τ (Cslib.BitString.ofList _
              (Cslib.BitString.binaryWord (R.variableBits y) v))) := by
      rw [← relabel_clause D (R.length_clause _ _) (R.clause_lt _ _) b (hD b), Clause.eval_relabel]
      congr 1
      funext v
      have h := Cslib.BitString.binaryWord_binaryValue (List.ofFn v)
      rw [List.length_ofFn] at h
      simp only [Function.comp_apply, h, Cslib.BitString.ofList_ofFn]
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff, PolySuccinctReduction.formula,
      CNF.eval_map_eq_true_iff]
    simp only [hcl, List.mem_range]
    refine ⟨fun h i hi => ?_, fun h b => h _ ?_⟩
    · have h' := h (Cslib.BitString.ofList _ (Cslib.BitString.binaryWord (R.addressBits y) i))
      rwa [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hi),
        Cslib.BitString.binaryValue_binaryWord] at h'
    · simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn b)
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨_, (heval τ).1 hτ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => σ (Cslib.BitString.binaryValue (List.ofFn v)), (heval _).2 ?_⟩
    rw [← hσ]
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
    rw [PolySuccinctReduction.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hlt := R.clause_lt y i _ hvs
    rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
      Cslib.BitString.binaryValue_binaryWord]

/-! ### Constant-size trivial circuits and dimension casts for short inputs -/

/-- A `1`-input, `3`-output De Morgan circuit of size `1` whose represented 3-CNF has two clauses
`[(v, true), (v, true), (v, true)]` and is satisfiable. -/
private def satCircuit : Circuit signature 1 (3 * (0 + 1)) :=
  (Circuit.wiring signature (fun _ : Fin 3 => (0 : Fin 1))).comp
    ((Circuit.oneGate (σ := signature) (.const true) Fin.elim0).comp
      (Circuit.wiring signature Fin.elim0))

/-- A `1`-input, `3`-output De Morgan circuit of size `0` whose represented 3-CNF has the two
contradictory clauses `[(v, false), (v, false), (v, false)]` and `[(v, true), (v, true), (v, true)]`
and is unsatisfiable. -/
private def unsatCircuit : Circuit signature 1 (3 * (0 + 1)) :=
  Circuit.wiring signature (fun _ : Fin 3 => (0 : Fin 1))

private theorem size_satCircuit : satCircuit.size = 1 := by
  simp [satCircuit]

private theorem size_unsatCircuit : unsatCircuit.size = 0 := by
  simp [unsatCircuit]

private theorem satisfiable_toCNF_satCircuit : (SuccinctVerifier.toCNF satCircuit).Satisfiable := by
  refine ⟨fun _ => true, (SuccinctVerifier.eval_toCNF_eq_true_iff _ _).2 fun x => ?_⟩
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  refine ⟨0, ?_⟩
  simp [satCircuit, interpretation]

private theorem not_satisfiable_toCNF_unsatCircuit :
    ¬ (SuccinctVerifier.toCNF unsatCircuit).Satisfiable := by
  rintro ⟨a, ha⟩
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff] at ha
  obtain ⟨j₁, hj₁⟩ := (SuccinctVerifier.eval_clause_eq_true_iff _ _ _).1 (ha (fun _ => true))
  obtain ⟨j₂, hj₂⟩ := (SuccinctVerifier.eval_clause_eq_true_iff _ _ _).1 (ha (fun _ => false))
  simp only [unsatCircuit, Circuit.eval_wiring, Function.comp_apply] at hj₁ hj₂
  have heq : (fun _ : Fin 0 => true) = (fun _ : Fin 0 => false) := funext fun i => i.elim0
  rw [heq] at hj₁
  exact Bool.noConfusion (hj₁.symm.trans hj₂)

/-- Cast the input and variable-width dimensions of a succinct 3-CNF circuit without changing its
gate list, size, or satisfiability. -/
private def castCircuit {q₁ q₂ r₁ r₂ : ℕ} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (C : Circuit signature q₁ (3 * (r₁ + 1))) : Circuit signature q₂ (3 * (r₂ + 1)) :=
  hq ▸ hr ▸ C

private theorem code_castCircuit {q₁ q₂ r₁ r₂ : ℕ} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (C : Circuit signature q₁ (3 * (r₁ + 1))) :
    (castCircuit hq hr C).code = C.code := by
  subst hq
  subst hr
  rfl

private theorem size_castCircuit {q₁ q₂ r₁ r₂ : ℕ} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (C : Circuit signature q₁ (3 * (r₁ + 1))) :
    (castCircuit hq hr C).size = C.size := by
  subst hq
  subst hr
  rfl

private theorem satisfiable_toCNF_castCircuit {q₁ q₂ r₁ r₂ : ℕ} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (C : Circuit signature q₁ (3 * (r₁ + 1))) :
    (SuccinctVerifier.toCNF (castCircuit hq hr C)).Satisfiable ↔
      (SuccinctVerifier.toCNF C).Satisfiable := by
  subst hq
  subst hr
  rfl

/-! ### Inline boundary checks on `SuccinctVerifier.toCNF` -/

private example : (SuccinctVerifier.toCNF satCircuit).length = 2 ∧ satCircuit.size = 1 ∧
    (SuccinctVerifier.toCNF satCircuit).Satisfiable :=
  ⟨by simp, size_satCircuit, satisfiable_toCNF_satCircuit⟩

private example : (SuccinctVerifier.toCNF unsatCircuit).length = 2 ∧ unsatCircuit.size = 0 ∧
    ¬ (SuccinctVerifier.toCNF unsatCircuit).Satisfiable :=
  ⟨by simp, size_unsatCircuit, not_satisfiable_toCNF_unsatCircuit⟩

/-! ### Main theorem: Williams (2014), Fact 3.1 -/

/-- Length and slack bounds for `embed e code x` above the threshold `N₁`. -/
private theorem embed_width_bounds {e slack : ℕ} {code x : List Bool}
    (hN : max (2 ^ max (4 * (e + 1)) 4)
      (max (4 * code.length + 8) (2 ^ (2 * code.length + 7 + slack))) ≤ x.length) :
    (embed e code x).length + 1 ≤ 2 * (x.length + 1) ∧
    (embed e code x).length + 5 * Nat.log 2 ((embed e code x).length + 2) + slack ≤
      x.length + (2 * e + 8) * Nat.log 2 (x.length + 2) := by
  set A := 2 * (e + 1)
  have h1 : 2 ^ max (4 * (e + 1)) 4 ≤ x.length + 2 :=
    ((le_max_left _ _).trans hN).trans (Nat.le_add_right _ _)
  have h2 : 4 * code.length + 8 ≤ x.length :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h3 : 2 ^ (2 * code.length + 7 + slack) ≤ x.length + 2 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hN).trans (Nat.le_add_right _ _)
  have hlen : (embed e code x).length =
      x.length + A * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
    length_embed e code x
  have h2A : 2 * (A * Nat.log 2 (x.length + 2)) ≤ x.length + 2 := by
    have := mul_log_le_add_two h1
    have h4A : 4 * (e + 1) = 2 * A := by
      dsimp only [A]
      ring
    rwa [h4A, Nat.mul_assoc] at this
  have hy1 : (embed e code x).length + 1 ≤ 2 * (x.length + 1) := by omega
  have hy2 : (embed e code x).length + 2 ≤ 2 * (x.length + 2) := by omega
  have hlog_y : Nat.log 2 ((embed e code x).length + 2) ≤ Nat.log 2 (x.length + 2) + 1 := by
    calc Nat.log 2 ((embed e code x).length + 2)
        ≤ Nat.log 2 (2 * (x.length + 2)) := Nat.log_mono_right hy2
      _ = Nat.log 2 (x.length + 2) + 1 := by
          rw [mul_comm, Nat.log_mul_base Nat.one_lt_two (by omega)]
  have hslack : 2 * code.length + 7 + slack ≤ Nat.log 2 (x.length + 2) :=
    Nat.le_log_of_pow_le Nat.one_lt_two h3
  have hcoef : (2 * e + 8) * Nat.log 2 (x.length + 2) =
      A * Nat.log 2 (x.length + 2) + 5 * Nat.log 2 (x.length + 2) + Nat.log 2 (x.length + 2) := by
    dsimp only [A]
    ring
  exact ⟨hy1, by omega⟩

/-- Patch a fixed universal decoder `D` for `R : PolySuccinctReduction (univLang e)` to a given
language `L ∈ NTIME (2 ^ n)` using `embed e code` on long inputs and trivial circuits on short
inputs. -/
private theorem exists_patched_reduction {e cu du : ℕ} (R : PolySuccinctReduction (univLang e))
    (D : (y : List Bool) → Circuit signature (R.addressBits y) (3 * (R.variableBits y + 1)))
    (hDcode : ComputableInPolyTime (fun y => (D y).code) encBits encCode)
    (hDeval : ∀ y (b : BitString (R.addressBits y)) (w : Fin (3 * (R.variableBits y + 1))),
      (D y).eval interpretation b w =
        (clauseOutputBits (R.variableBits y)
          (R.clause (y, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false)
    (hDsize : ∀ y, (D y).size ≤ cu * (y.length + 1) ^ du)
    {L : Set (List Bool)} (hL : L ∈ NTIME encBits (fun n => 2 ^ n)) :
    let c := max (2 * e + 8) (max (cu * 2 ^ du) (max du 1))
    ∃ (q r : List Bool → ℕ)
      (C : (x : List Bool) → Circuit signature (q x) (3 * (r x + 1))),
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (C x).code) encBits encCode ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2)) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2)) ∧
      (∀ x, (C x).size ≤ c * (x.length + 1) ^ c + c) ∧
      (∀ x, x ∈ L ↔ (SuccinctVerifier.toCNF (C x)).Satisfiable) := by
  intro c
  obtain ⟨code, N₀, hembed⟩ := exists_embed_of_mem_NTIME e hL
  set M := max (2 ^ max (4 * (e + 1)) 4)
    (max (4 * code.length + 8) (2 ^ (2 * code.length + 7 + R.slack)))
  set N₁ := max N₀ M
  have hfin : ({x : List Bool | x ∈ L ∧ x.length < N₁}).Finite :=
    ((Set.finite_lt_nat N₁).biUnion fun k _ => List.finite_length_eq Bool k).subset
      fun _ hx => Set.mem_biUnion hx.2 rfl
  obtain ⟨fFin, hfFin_pt, hfFin_spec⟩ := hfin.mem_P (enc := encBits)
  let q : List Bool → ℕ := fun x => if x.length < N₁ then 1 else R.addressBits (embed e code x)
  let r : List Bool → ℕ := fun x => if x.length < N₁ then 0 else R.variableBits (embed e code x)
  let C : (x : List Bool) → Circuit signature (q x) (3 * (r x + 1)) := fun x =>
    if h : x.length < N₁ then
      castCircuit (by simp [q, h]) (by simp [r, h]) (if fFin x then satCircuit else unsatCircuit)
    else castCircuit (by simp [q, h]) (by simp [r, h]) (D (embed e code x))
  have hembed_pt := computableInPolyTime_embed e code
  have hlt_pt : ComputableInPolyTime (fun x : List Bool => decide (x.length < N₁))
      encBits encBool := by polytime
  have hC_pt : ComputableInPolyTime (fun x => (C x).code) encBits encCode :=
    (ite_decide hlt_pt (hfFin_pt.ite (const satCircuit.code) (const unsatCircuit.code))
      (hDcode.comp hembed_pt)).of_enc_eq fun x => congrArg encCode <| by
        dsimp only [C]
        split_ifs <;> exact code_castCircuit ..
  have hy_bound (x : List Bool) (hx : ¬ x.length < N₁) :=
    embed_width_bounds (e := e) (slack := R.slack) (code := code) (x := x)
      ((le_max_right N₀ M).trans (Nat.le_of_not_lt hx))
  have hwidth (x : List Bool) (hx : ¬ x.length < N₁) {v : ℕ}
      (hv : v ≤ (embed e code x).length + 5 * Nat.log 2 ((embed e code x).length + 2) + R.slack) :
      v ≤ x.length + c * Nat.log 2 (x.length + 2) := by
    have := (hy_bound x hx).2
    have hmul : (2 * e + 8) * Nat.log 2 (x.length + 2) ≤ c * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    omega
  refine ⟨q, r, C, ite_decide hlt_pt (const 1) (R.addressBits_polyTime.comp hembed_pt),
    ite_decide hlt_pt (const 0) (R.variableBits_polyTime.comp hembed_pt), hC_pt, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · dsimp only [q]
    split_ifs with hx
    · have h1c : 1 ≤ c := by omega
      have hlog : 1 ≤ Nat.log 2 (x.length + 2) :=
        Nat.log_pos Nat.one_lt_two (by omega : 2 ≤ x.length + 2)
      have : 1 * 1 ≤ c * Nat.log 2 (x.length + 2) := Nat.mul_le_mul h1c hlog
      omega
    · exact hwidth x hx (R.addressBits_le _)
  · dsimp only [r]
    split_ifs with hx
    · exact Nat.zero_le _
    · exact hwidth x hx (R.variableBits_le _)
  · dsimp only [C]
    split_ifs with hx hf
    · rw [size_castCircuit, size_satCircuit]
      omega
    · rw [size_castCircuit, size_unsatCircuit]
      exact Nat.zero_le _
    · rw [size_castCircuit]
      calc (D (embed e code x)).size
          ≤ cu * (2 * (x.length + 1)) ^ du :=
            (hDsize _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hy_bound x hx).1 du))
        _ = (cu * 2 ^ du) * (x.length + 1) ^ du := by rw [mul_pow, ← Nat.mul_assoc]
        _ ≤ c * (x.length + 1) ^ c := Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (Nat.pow_le_pow_right (Nat.succ_pos _)
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        _ ≤ c * (x.length + 1) ^ c + c := Nat.le_add_right _ _
  · dsimp only [C]
    split_ifs with hx hf
    · rw [satisfiable_toCNF_castCircuit]
      exact iff_of_true ((hfFin_spec x).2 hf).1 satisfiable_toCNF_satCircuit
    · rw [satisfiable_toCNF_castCircuit]
      exact iff_of_false (fun h => hf ((hfFin_spec x).1 ⟨h, hx⟩)) not_satisfiable_toCNF_unsatCircuit
    · rw [satisfiable_toCNF_castCircuit, satisfiable_toCNF_iff_formula R (hDeval _),
        PolySuccinctReduction.formula, ← R.mem_iff,
        ← hembed x ((le_max_left N₀ M).trans (Nat.le_of_not_lt hx))]

/-- **Circuit-output quasilinear succinct 3-CNF reduction for `NTIME (2 ^ n)`**
([Williams2014], Fact 3.1, p. 8 of the July 31, 2012 version): there is a universal constant
`c > 0` such that every `L ∈ NTIME encBits (fun n => 2 ^ n)` reduces in polynomial time to
succinct 3-SAT via a uniform De Morgan circuit family
`C x : Circuit Boolean.signature (q x) (3 * (r x + 1))` with
`q x ≤ |x| + c * log₂ (|x| + 2)`, `r x ≤ |x| + c * log₂ (|x| + 2)`,
`(C x).size ≤ c * (|x| + 1) ^ c + c`, and
`x ∈ L ↔ (SuccinctVerifier.toCNF (C x)).Satisfiable`. -/
public theorem exists_circuitSuccinctReduction :
    ∃ c : ℕ, 0 < c ∧
    ∀ {L : Set (List Bool)}, L ∈ NTIME encBits (fun n => 2 ^ n) →
      ∃ (q r : List Bool → ℕ)
        (C : (x : List Bool) → Circuit signature (q x) (3 * (r x + 1))),
        ComputableInPolyTime q encBits encUnary ∧
        ComputableInPolyTime r encBits encUnary ∧
        ComputableInPolyTime (fun x => (C x).code) encBits encCode ∧
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2)) ∧
        (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2)) ∧
        (∀ x, (C x).size ≤ c * (x.length + 1) ^ c + c) ∧
        (∀ x, x ∈ L ↔ (SuccinctVerifier.toCNF (C x)).Satisfiable) := by
  obtain ⟨e, -, hU⟩ := exists_univLang_mem_NTIME
  obtain ⟨R⟩ := exists_polySuccinctReduction hU
  have hJ : ComputableInPolyTime (fun y => 3 * (R.variableBits y + 1)) encBits encUnary := by
    have := R.variableBits_polyTime
    fun_prop
  have hF : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        clauseOutputBits (R.variableBits p.1) (R.clause (p.1, Cslib.BitString.binaryValue p.2)))
      (encProd encBits encBits) encBits :=
    computableInPolyTime_clauseOutputBits (by polytime) (by polytime)
  obtain ⟨D, hDcode, hDeval⟩ :=
    CircuitValue.exists_uniformCircuitFamily R.addressBits_polyTime hJ hF
  have hDsize_pt : ComputableInPolyTime (fun y => (D y).size) encBits encUnary := by
    convert (length_list encGate).comp hDcode.fst' using 1
    exact funext fun y => (Circuit.length_code_fst (D y)).symm
  obtain ⟨cu, du, hDsize⟩ := hDsize_pt.polyBounded_length.exists_le
  refine ⟨max (2 * e + 8) (max (cu * 2 ^ du) (max du 1)), by omega, fun hL => ?_⟩
  exact exists_patched_reduction R D hDcode hDeval
    (fun y => by simpa [encUnary_apply] using hDsize y) hL

end Cslib.Complexity.CookLevin.Quasilinear
