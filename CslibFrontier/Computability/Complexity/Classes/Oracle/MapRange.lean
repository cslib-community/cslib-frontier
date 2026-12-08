/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomially many bits computed with an oracle

If one bit `g (a, i)` is computable in polynomial time relative to an oracle language `A`, from
`a` and the index `i` in unary, then so is the word of the first `n a` such bits, for a count
`n a` computable in polynomial time in unary
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`). The program runs a loop of `n a`
rounds; round `i` appends `g (a, i)` to the word computed so far, so the requests of later rounds
may depend on the replies of earlier ones.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type} {A : Set (List Bool)} {input : α ↪ List Bool}

/-- The word built by `k` rounds, each appending the next bit, is the list of the first `k`
bits. -/
private theorem iterate_append_bit (g : ℕ → Bool) (k : ℕ) :
    (fun s : List Bool => s ++ [g s.length])^[k] [] = (List.range k).map g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append, List.length_map,
      List.length_range, List.map_singleton]

/-- **Polynomially many oracle bits.** If `g (a, i)` is computable in polynomial time relative to
`A`, with the index `i` in unary, and the count `n a` is computable in polynomial time in unary,
then the word `[g (a, 0), …, g (a, n a - 1)]` is computable in polynomial time relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.map_range {g : α × ℕ → Bool} {n : α → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g (encProd input encUnary) encBool)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTimeWithOracle A (fun a => (List.range (n a)).map fun i => g (a, i))
      input encBits := by
  obtain ⟨prog, hprogCert, hprog⟩ := hg
  let step : α → List Bool → WordQueryComp Unit (List Bool) := fun a s =>
    (fun b => s ++ [b]) <$> prog (a, s.length)
  have hstep : IsOraclePPTOn (encProd input encBits) encBits
      (fun pair => OracleComp.interpret ProbOracleComp.query (step pair.1 pair.2)) := by
    have hreq : ComputableInPolyTime (fun pair : α × List Bool => (pair.1, pair.2.length))
        (encProd input encBits) (encProd input encUnary) := by fun_prop
    have hpost : ComputableInPolyTime (fun p : (α × List Bool) × Bool => p.1.2 ++ [p.2])
        (encProd (encProd input encBits) encBool) encBits := by fun_prop
    simpa only [step, OracleComp.interpret_map] using
      (hprogCert.preprocess hreq).map_with (f := fun (pair : α × List Bool) b => pair.2 ++ [b])
        hpost
  have hsize : PolyBounded (fun a => (input a).length) (fun a => (encUnary (n a)).length) :=
    hn.polyBounded_length
  have hit := IsOraclePPTOn.iterateWith_spec (input := input) (stateEncoding := encBits)
    (count := n) (initial := fun _ => []) (step := fun a s =>
      OracleComp.interpret ProbOracleComp.query (step a s))
    hn (ComputableInPolyTime.const []) hstep (fun _ i s => s.length = i) (fun _ => rfl)
    (fun a i s _ hs next hnext => by
      simp only [step, OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [hs])
    hsize (fun a i s hi hs => by simpa [encUnary_apply, hs] using hi)
  refine ⟨fun a => OracleComp.iterate (n a) (step a) [], ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_iterate] using hit.1
  · rw [OracleComp.interpret_id_iterate]
    simp only [step, OracleComp.interpret_map, hprog]
    exact iterate_append_bit (fun i => g (a, i)) (n a)

end Cslib.Complexity
