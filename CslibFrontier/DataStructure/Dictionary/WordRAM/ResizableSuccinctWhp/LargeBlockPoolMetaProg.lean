/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.BktTick
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.OwnerOf
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.TopClean

/-!
# Word-RAM Metadata Programs for `BlockPoolState`

Umbrella module re-exporting the packed six-region `BlockPoolLayout` (`Layout`), read-only
queries and initialization (`Queries`, `OwnerOf`), post-append (`Append`), two-stage pop-back
(`PopBack`), active-job stepping (`ActStep`), bucket-tick rebalancing (`BktTick`), and
top-boundary cleaning (`TopClean`) metadata programs together with their `Memory.FramedTriple` and
parameter-free `RealizesBounded .exact` certificates.

This umbrella supports the external hash-table dictionary targets (`#3167`, `#5356`), providing
the Word-RAM metadata layer adapting the abstract `BlockPoolState` specification to the packed
six-region `BlockPoolLayout` representation.
-/
