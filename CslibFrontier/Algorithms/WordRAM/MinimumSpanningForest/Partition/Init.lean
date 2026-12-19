/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `msf_part_simps` attribute set

Declares the domain simp set `msf_part_simps` for Word-RAM Minimum Spanning Forest partitioning
(`CslibFrontier/Algorithms/WordRAM/MinimumSpanningForest/Partition/`), in a file of its own
because a registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `msf_part_simps`: normalizes `PartLayout` projections and address helpers, `DynamicDJPTree`
  vertex-list and extension equations, and `PartitionRoundWitness` projections without unfolding
  Word-RAM `Memory.Prog` definitions.
-/

public meta section

/-- The simp set `msf_part_simps` normalizes `PartLayout` projections (`PartLayout.toEnv`,
`PartLayout.emptySH`), `DynamicDJPTree` list/extension equations (`mem_djpVertsList_iff`,
`djpVertsList_getElem_succ`, `extendDJP_treeVerts_succ`), and `PartitionRoundWitness` helpers
(`compGlobal_length`, `root_mem_verts`, `mem_prevVerts`) while leaving Word-RAM `Memory.Prog`
definitions unexpanded. -/
register_simp_attr msf_part_simps

end
