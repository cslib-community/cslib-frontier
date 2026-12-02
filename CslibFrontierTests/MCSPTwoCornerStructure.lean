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

example :
    (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) false).card +
      (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) true).card +
      slack (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) = 2 :=
  needInputs_add_slack_eq (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) rfl rfl

end Cslib.MCSP.Tests.TwoCornerStructure
