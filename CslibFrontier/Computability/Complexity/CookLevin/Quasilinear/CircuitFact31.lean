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
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineExpUniversalSim
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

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

## Representation deviations from the source

Williams ([Williams2014], Section 3, p. 8) defines `SUCCINCT 3SAT` using a single-output circuit
whose `2 ^ q`-bit truth table encodes a 3-CNF formula, and writes `n + c log n` and `c n ^ c + c`
for inputs of length `n`. Here `exists_circuitSuccinctReduction` outputs the equivalent
multi-output clause-decoder circuit `Circuit Boolean.signature (q x) (3 * (r x + 1))` interpreted
by `SuccinctVerifier.toCNF` (matching Williams p. 9's usage of `O(n)` circuit copies outputting
three `(r x)`-bit variable indices and three sign bits), and writes `Nat.log 2 (|x| + 2)` and
`(|x| + 1) ^ c` to handle all inputs including `|x| ≤ 1` without boundary degeneracies.

## Architecture

1. **One universal `NTIME (2 ^ n)` language**: import `FineExpLazyDiagonal.univLang` and its
   `O(log |x|)`-padded universality (`exists_univLang_mem_NTIME`, `exists_embed_of_mem_NTIME`,
   `embed_width_bounds`) from `FineExpUniversalSim`.
2. **One fixed reduction and circuit compiler**: apply `exists_polySuccinctReduction` and
   `CircuitValue.exists_uniformCircuitFamily` once to `univLang e`, fixing the logarithmic slack
   and polynomial size exponent uniformly across all `L`.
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
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Cslib.Complexity.FineExpLazyDiagonal Cslib.Logic.PL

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
  set N₁ := max N₀ (max (2 ^ max (4 * (e + 1)) 4)
    (max (4 * code.length + 8) (2 ^ (2 * code.length + 7 + R.slack))))
  obtain ⟨fFin, hfFin_pt, hfFin_spec⟩ := (((Set.finite_lt_nat N₁).biUnion fun k _ =>
      List.finite_length_eq Bool k).subset (t := {x : List Bool | x ∈ L ∧ x.length < N₁})
    fun _ h => Set.mem_biUnion h.2 rfl).mem_P (enc := encBits)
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
  have hy (x : List Bool) (hx : ¬ x.length < N₁) :=
    embed_width_bounds (e := e) (slack := R.slack) (code := code) (x := x) (by omega)
  have hwidth (x : List Bool) (hx : ¬ x.length < N₁) {v : ℕ}
      (hv : v ≤ (embed e code x).length + 5 * Nat.log 2 ((embed e code x).length + 2) + R.slack) :
      v ≤ x.length + c * Nat.log 2 (x.length + 2) := by
    have := (hy x hx).2
    have : (2 * e + 8) * Nat.log 2 (x.length + 2) ≤ c * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨q, r, C, ite_decide hlt_pt (const 1) (R.addressBits_polyTime.comp hembed_pt),
    ite_decide hlt_pt (const 0) (R.variableBits_polyTime.comp hembed_pt), hC_pt, fun x => ?_,
    fun x => if hx : x.length < N₁ then by simp [r, hx]
      else by simpa [r, hx] using hwidth x hx (R.variableBits_le _),
    fun x => ?_, fun x => ?_⟩
  · dsimp only [q]
    split_ifs with hx
    · have : 1 * 1 ≤ c * Nat.log 2 (x.length + 2) :=
        Nat.mul_le_mul (by omega) (Nat.log_pos Nat.one_lt_two (by omega : 2 ≤ x.length + 2))
      omega
    · exact hwidth x hx (R.addressBits_le _)
  · dsimp only [C]
    split_ifs with hx hf
    · rw [size_castCircuit, size_satCircuit]
      omega
    · simp [size_castCircuit, size_unsatCircuit]
    · rw [size_castCircuit]
      have h1 := (hDsize _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hy x hx).1 du))
      rw [mul_pow, ← Nat.mul_assoc] at h1
      have h2 : (cu * 2 ^ du) * (x.length + 1) ^ du ≤ c * (x.length + 1) ^ c :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      omega
  · dsimp only [C]
    split_ifs with hx hf
    · rw [satisfiable_toCNF_castCircuit]
      exact iff_of_true ((hfFin_spec x).2 hf).1 satisfiable_toCNF_satCircuit
    · rw [satisfiable_toCNF_castCircuit]
      exact iff_of_false (fun h => hf ((hfFin_spec x).1 ⟨h, hx⟩)) not_satisfiable_toCNF_unsatCircuit
    · rw [satisfiable_toCNF_castCircuit, satisfiable_toCNF_iff_formula R (hDeval _),
        PolySuccinctReduction.formula, ← R.mem_iff, ← hembed x (by omega)]

/-- **Circuit-output quasilinear succinct 3-CNF reduction for `NTIME (2 ^ n)`**
([Williams2014], Fact 3.1, p. 8 of the July 31, 2012 version): there is a universal constant
`c > 0` such that every `L ∈ NTIME encBits (fun n => 2 ^ n)` reduces in polynomial time to
succinct 3-SAT via a uniform De Morgan circuit family
`C x : Circuit Boolean.signature (q x) (3 * (r x + 1))` with
`q x ≤ |x| + c * log₂ (|x| + 2)`, `r x ≤ |x| + c * log₂ (|x| + 2)`,
`(C x).size ≤ c * (|x| + 1) ^ c + c`, and
`x ∈ L ↔ (SuccinctVerifier.toCNF (C x)).Satisfiable`.

Williams p. 8 states `SUCCINCT 3SAT` via a single-output truth-table circuit on `n + c log n`
inputs and size `c n ^ c + c`; this theorem outputs the equivalent multi-output clause-decoder
circuit interpreted by `SuccinctVerifier.toCNF` (matching Williams p. 9's usage of `O(n)` copies
emitting three `(r x)`-bit variable indices and three sign bits), with `Nat.log 2 (|x| + 2)` and
`(|x| + 1) ^ c` avoiding `|x| ≤ 1` boundary degeneracies. -/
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
  obtain ⟨D, hDcode, hDeval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  have hDsize_pt : ComputableInPolyTime (fun y => (D y).size) encBits encUnary := by
    convert (length_list encGate).comp hDcode.fst' using 1
    exact funext fun y => (Circuit.length_code_fst (D y)).symm
  obtain ⟨cu, du, hDsize⟩ := hDsize_pt.polyBounded_length.exists_le
  refine ⟨max (2 * e + 8) (max (cu * 2 ^ du) (max du 1)), by omega, fun hL => ?_⟩
  exact exists_patched_reduction R D hDcode hDeval
    (fun y => by simpa [encUnary_apply] using hDsize y) hL

end Cslib.Complexity.CookLevin.Quasilinear
