/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeEncode

/-!
# Reading a child label from a packed assignment counter

The interpolation caller supplies its actual binary loop limit and assignment counter. The
limit's binary size pays the zero-padded assignment word. A child label is a stored slice of that
word, with runtime stride, label width and child index. A slice never exceeds its stored source
word; a large binary width cannot allocate its numeric magnitude. No runtime power is
constructed here.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.AssignmentLabels

/-- Actual interpolation limit, assignment counter, padded child stride, label width and child
index. -/
structure Args where
  /-- Assignment limit whose binary storage pays for the padded source word. -/
  limit : ℕ
  /-- Current binary interpolation assignment. -/
  counter : ℕ
  /-- Padded number of bits between consecutive child labels. -/
  stride : ℕ
  /-- Number of bits requested from each child label. -/
  width : ℕ
  /-- Zero-based child index whose padded slice is read. -/
  child : ℕ
  deriving DecidableEq

/-- Read one label from the actual counter's padded binary word. -/
@[expose] def label (a : Args) : List Bool :=
  ((Turing.MultiTapePTM.BlockComputation.Encoding.NativeEncode.word a.limit a.counter).drop
    (a.child * a.stride)).take a.width

end Cslib.TreeEval.Ary.Packed.AssignmentLabels
