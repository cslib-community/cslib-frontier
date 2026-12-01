/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (checked client for CslibFrontier.Computability.MCSP.TwoCornerStructure)

import CslibFrontier.Computability.MCSP.TwoCornerStructure

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.TwoCornerStructure

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure

private def constTrueCircuit (n : ℕ) : Circuit signature n 1 where
  program := Program.empty.gate ⟨.const true, Fin.elim0⟩
  outputs _ := .gate 0

private theorem constTrue_computes (n : ℕ) :
    (constTrueCircuit n).Computes interpretation (single (fun _ => true)) := by
  intro x
  funext i
  fin_cases i
  rfl

example :
    (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) false).card +
      (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) true).card +
      slack (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) = 2 :=
  needInputs_add_slack_eq (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) rfl rfl

example {n B : ℕ} {f : BooleanFunction n} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single f)) (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    n ≤ (needInputs c.program (c.outputs 0) false).card + B ∧
      (otherBad c.program (c.outputs 0)).card ≤ 54 * slack c.program (c.outputs 0) ∧
      (dualOtherBad c.program (c.outputs 0)).card ≤
        2 * (badGates c.program (c.outputs 0)).card + 2 * shared c.program (c.outputs 0) := by
  have h0 : cornerValue c.program false (c.outputs 0) = true :=
    (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue c.program true (c.outputs 0) = true :=
    (congrFun (hc (fun _ => true)) 0).trans hf1
  exact ⟨card_needInputs_ge_of_sparse c hc hSparse false hf0,
    card_otherBad_le_slack _ _ h0 h1, card_dualOtherBad_le_tight _ _ h0 h1⟩

example {n g : ℕ} (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ otherBad p root) :
    (IsDual p root k ∧ k ∈ goodDual p root) ∨ IsPureAND1 p root k ∨ IsPureOR0 p root k :=
  not_otherBad_decomp h0 h1 hk

end Cslib.MCSP.Tests.TwoCornerStructure
