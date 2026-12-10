/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontierTests.KiCad.NetlistSubckt

/-! # The KiCad regressions in the test suite

`lake test` builds the test library `CslibFrontierTests`, which includes the KiCad regression
modules under `CslibFrontierTests.KiCad.*`. Import each new KiCad regression module here.
-/
