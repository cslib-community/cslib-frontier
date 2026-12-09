/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core

public section

namespace Cslib.Algorithms.Games.ParitySPM.Tests

/-- A simple 1-vertex parity game test instance. -/
def sampleGame : ParityGame 1 2 where
  owner := fun _ => .even
  prio := fun _ => ⟨0, by decide⟩
  edge := fun _ _ => true
  total := fun _ => ⟨0, by decide⟩

theorem sampleGame_outNeighbors : sampleGame.outNeighbors 0 = {0} := by
  ext w
  simp [ParityGame.mem_outNeighbors, sampleGame]
  rcases w with ⟨val, hval⟩
  have : val = 0 := by omega
  subst this
  rfl

theorem sampleGame_maxRank_le : sampleGame.maxRank ≤ 2 ^ 1 := by
  exact maxRank_le_two_pow sampleGame

end Cslib.Algorithms.Games.ParitySPM.Tests
