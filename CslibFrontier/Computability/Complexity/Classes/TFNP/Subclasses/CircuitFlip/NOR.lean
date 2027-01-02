/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FixedPortNOR
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.CircuitFlip

/-!
# Uniform padded CircuitFlip NOR networks

Compile the complemented score and deterministic move through the existing exact De Morgan
compiler and fixed-port NOR lowering. Padding is independent of the graph reduction: the score
ignores added input bits, and the move keeps them unchanged.
-/

public section

namespace Cslib.Complexity.CircuitFlip

open Cslib.BitString Cslib.Circuits Turing.MultiTapeTM
open Cslib.Circuits.Boolean.FixedPortNOR

/-- Uniformly emit forward-order predecessor rows and reverse-order suffix taps for CircuitFlip.
The two zero ports are not part of the candidate word. The score is maximized; when the input is
wide enough, a stationary move projects to a CircuitFlip solution by `paddedMove_fixed_iff`. -/
theorem exists_uniformNOR {n s : CircuitFlipInstance → ℕ}
    (hn : ComputableInPolyTime n encCircuitFlip encUnary)
    (hs : ComputableInPolyTime s encCircuitFlip encUnary)
    (hscore : ∀ inst, inst.outputWidth ≤ s inst) :
    ∃ code : CircuitFlipInstance → List (ℕ × ℕ) × List ℕ,
      ComputableInPolyTime code encCircuitFlip
        (encProd (encList (encProd encNat encNat)) (encList encNat)) ∧
      ∀ inst,
        (code inst).2 = (List.range'
          (n inst + 2 + ((code inst).1.length - 2 * (s inst + n inst)))
            (2 * (s inst + n inst))).reverse ∧
        ∃ (k : ℕ) (p : Program signature (n inst + 2) k) (taps : List (Fin k)),
          p.code = (code inst).1.map (fun r => ((), [r.1, r.2])) ∧
          taps.map (fun i => n inst + 2 + i.val) = (code inst).2 ∧
          primaryReads p = List.ofFn id ∧ DistinctPorts p ∧
          ∀ x : Fin (n inst) → Bool, ∃ score : List Bool,
            let u := List.ofFn x
            let move := improve (inst, u.take inst.inputWidth) ++ u.drop inst.inputWidth
            score.length = s inst ∧
            binaryValue score + cost inst (u.take inst.inputWidth) + 1 = 2 ^ s inst ∧
            taps.map (p.eval interpretation (pin x)) =
              score.reverse ++ (score.map Bool.not).reverse ++ move ++ move := by
  obtain ⟨c, hc, hword⟩ := exists_uniformPaddedComplementedMove hn hs hscore
  obtain ⟨code, hcode, hnet⟩ := exists_uniformTapLowering c hn hc
  refine ⟨code, hcode, fun inst => ?_⟩
  obtain ⟨hsuffix, k, p, taps, hrows, htaps, hreads, hports, heval⟩ := hnet inst
  refine ⟨hsuffix, k, p, taps, hrows, htaps, hreads, hports, fun x => ?_⟩
  let values := evalCircuitOutputs (c inst).code (List.ofFn x)
  have hlen : values.length = s inst + n inst := by
    change (evalCircuitOutputs (c inst).code (List.ofFn x)).length = _
    rw [evalCircuitOutputs_code, List.length_ofFn]
  obtain ⟨hmove, hscoreValue⟩ := hword inst (List.ofFn x) List.length_ofFn
  refine ⟨values.take (s inst), ?_, hscoreValue, ?_⟩
  · rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right _ _)]
  · have h := heval x
    dsimp only at h
    rw [hmove] at h
    exact h

end Cslib.Complexity.CircuitFlip
