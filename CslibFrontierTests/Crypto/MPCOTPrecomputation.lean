/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation`

Ordinary-import regression tests instantiating the static semi-honest batched OT construction
(`otPrecompProtocol`) and ideal Random-OT dealer (`randomOTWorld`) over `ZMod 7` (`k = 2`),
checking the joint dealer-to-receiver pad coupling on distinct pads via `eval_randomOTWorld`,
online recovery (`5` and `1`), and negative boundary witnesses when the selected receiver pad is
changed.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCOTPrecomputation

open Cslib
open Cslib.Crypto.Protocols.MPC

def sampleM7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 5 else 2
  | ⟨1, _⟩, bit => if bit then 6 else 1

def sampleR7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 4 else 3
  | ⟨1, _⟩, bit => if bit then 2 else 5

def sampleC7 : Fin 2 → Bool := fun j => decide (j = 0)

def sampleB7 : Fin 2 → Bool := fun _ => true

/-- Concrete algebraic recovery and output values for `otPrecompRecover` over `ZMod 7` (`k = 2`). -/
theorem otPrecomp_zmod7_correct :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    let rb : Fin 2 → ZMod 7 := fun j => sampleR7 j (sampleB7 j)
    otPrecompRecover u sampleC7 rb = (fun j => sampleM7 j (sampleC7 j)) ∧
      otPrecompRecover u sampleC7 rb 0 = (5 : ZMod 7) ∧
      otPrecompRecover u sampleC7 rb 1 = (1 : ZMod 7) := by
  decide

/-- Dealer-coupling boundary witness via `eval_randomOTWorld`: `randomOTWorld 2 (ZMod 7)` places
`randomOTAnswer sampleR7 sampleB7` in its support with distinct sender pads per coordinate
(`3 ≠ 4` at `0` and `5 ≠ 2` at `1`), and any world answer agreeing on slot `0` and slot `1`'s
choice bits `(b, _)` must carry the selected receiver pads `(4, 2)` rather than the unchosen
pads, yielding outputs `5` and `1` through `otPrecompRecover`. -/
theorem randomOTWorld_zmod7_coupling :
    let w := ProbComp.eval (randomOTWorld 2 (ZMod 7) () (fun _ => ()))
    randomOTAnswer sampleR7 sampleB7 ∈ w.support ∧
      ∀ ans ∈ w.support, ans 0 = sampleR7 → (ans 1).fst = sampleB7 →
        ((ans 1).snd ≠ fun j => ans 0 j (!(ans 1).fst j)) ∧
          let u := otPrecompMaskPayload sampleM7 (ans 0)
            (otPrecompMaskChoice sampleC7 (ans 1).fst)
          otPrecompRecover u sampleC7 (ans 1).snd = (fun j => sampleM7 j (sampleC7 j)) ∧
            otPrecompRecover u sampleC7 (ans 1).snd 0 = (5 : ZMod 7) ∧
            otPrecompRecover u sampleC7 (ans 1).snd 1 = (1 : ZMod 7) := by
  intro w
  dsimp only [w]
  rw [eval_randomOTWorld]
  refine ⟨?_, ?_⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨(sampleR7, sampleB7), Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
  intro ans hans h0 h1
  rw [PMF.mem_support_map_iff] at hans
  obtain ⟨⟨r, b⟩, _, rfl⟩ := hans
  have hr : r = sampleR7 := by simpa [randomOTAnswer] using h0
  have hb : b = sampleB7 := by simpa [randomOTAnswer] using h1
  subst hr hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h0' : (randomOTAnswer sampleR7 sampleB7 1).snd 0 =
        sampleR7 0 (!(randomOTAnswer sampleR7 sampleB7 1).fst 0) :=
      congrFun heq 0
    revert h0'
    decide
  · decide
  · decide
  · decide

/-- Boundary witness: changing the selected receiver pad breaks `otPrecompRecover`, returning `2`
instead of `5` when zeroed (`0`) and `6` instead of `5` when replaced by the unchosen pad (`3`). -/
theorem otPrecomp_wrong_pad_boundary :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    otPrecompRecover u sampleC7 (fun _ => 0) 0 = (2 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun _ => 0) 0 ≠ sampleM7 0 (sampleC7 0) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 = (6 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 ≠
        sampleM7 0 (sampleC7 0) := by
  decide

end CslibFrontierTests.Crypto.MPCOTPrecomputation
