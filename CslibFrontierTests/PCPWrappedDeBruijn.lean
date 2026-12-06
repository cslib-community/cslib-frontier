/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

meta import CslibFrontier.Computability.PCP.WrappedDeBruijn

/-! Boundary checks for wrapped de Bruijn clock selection and vertex packing. -/

open Cslib.PCP

-- A zero request uses two layers, and three requested layers round up to four.
set_option linter.hashCommand false in
#guard wrappedDeBruijnClockCode 0 == 3 && wrappedDeBruijnClockCode 3 == 7

-- In the four-layer clock, X² reduces to X + 1. The same payload follows both layer words.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVertexWord [true, true] 0 [false, true] == [false, false, false, true] &&
  wrappedDeBruijnVertexWord [true, true] 3 [false, true] == [true, true, false, true]
