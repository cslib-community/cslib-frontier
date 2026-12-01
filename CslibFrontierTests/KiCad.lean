/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontierKiCadTests.NetlistSubckt

/-! # The KiCad regressions in the test suite

`lake test` builds the test library `CslibFrontierTests` only. This module imports the modules of
`CslibFrontierKiCadTests`, so every build of the tests builds and checks them too. They are a
separate library because they read committed KiCad files with `include_str`, and the library
`needs` those files in `lakefile.toml`: editing one rebuilds that library and this module, not
the rest of the tests. Import each new module of `CslibFrontierKiCadTests` here.
-/
