/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Pebbling.BlackWhiteBinaryTree

/-!
# Concrete witnesses for black-white pebbling of complete binary trees

Client tests exercising only the public API of
`CslibFrontier.Computability.Pebbling.BlackWhiteBinaryTree`:

1. Exact leaf prices (`1`) on `T_0` and a leaf of `T_2`.
2. Exact visiting (`3, 3, 4, 4, 5, 5`) and persistent (`3, 4, 4, 5, 5, 6`) root prices on
   `T_1` through `T_6`, plus an interior non-root vertex of `T_4`.
3. Sharp `+1` visiting-vs-persistent gap on `T_2` (`3` vs `4`) and `T_4` (`4` vs `5`).
4. Factor-2 black vs. black-white separation on `T_6` (visiting `5` and persistent `6` vs.
   black price `8`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BlackWhiteBinaryTree

open Cslib.Pebbling

/-! ### 1. Leaf prices -/

example :
    blackWhitePebblingPrice (completeBinaryTree 0) (BinaryTreeVertex.root 0) = 1 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 0) (BinaryTreeVertex.root 0) = 1 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_leaf _ rfl,
    persistentBlackWhitePebblingPrice_completeBinaryTree_leaf _ rfl⟩

example :
    let leaf : BinaryTreeVertex 2 := ⟨[false, true], by decide⟩
    blackWhitePebblingPrice (completeBinaryTree 2) leaf = 1 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 2) leaf = 1 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_leaf _ rfl,
    persistentBlackWhitePebblingPrice_completeBinaryTree_leaf _ rfl⟩

/-! ### 2. Exact root and interior prices on `T_1` through `T_6` -/

example :
    blackWhitePebblingPrice (completeBinaryTree 1) (BinaryTreeVertex.root 1) = 3 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 1) (BinaryTreeVertex.root 1) = 3 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_root (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree_root (by decide)⟩

example :
    blackWhitePebblingPrice (completeBinaryTree 2) (BinaryTreeVertex.root 2) = 3 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 2) (BinaryTreeVertex.root 2) = 4 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_root (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree_root (by decide)⟩

example :
    blackWhitePebblingPrice (completeBinaryTree 3) (BinaryTreeVertex.root 3) = 4 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 3) (BinaryTreeVertex.root 3) = 4 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_root (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree_root (by decide)⟩

example :
    blackWhitePebblingPrice (completeBinaryTree 4) (BinaryTreeVertex.root 4) = 4 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 4) (BinaryTreeVertex.root 4) = 5 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_root (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree_root (by decide)⟩

example :
    blackWhitePebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) = 5 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) = 6 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree_root (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree_root (by decide)⟩

example :
    let v : BinaryTreeVertex 4 := ⟨[false], by decide⟩
    blackWhitePebblingPrice (completeBinaryTree 4) v = 4 ∧
      persistentBlackWhitePebblingPrice (completeBinaryTree 4) v = 4 :=
  ⟨blackWhitePebblingPrice_completeBinaryTree _ (by decide),
    persistentBlackWhitePebblingPrice_completeBinaryTree _ (by decide)⟩

/-! ### 3. Sharp `+1` gap and factor-2 black vs. black-white separation -/

example :
    persistentBlackWhitePebblingPrice (completeBinaryTree 2) (BinaryTreeVertex.root 2) =
      blackWhitePebblingPrice (completeBinaryTree 2) (BinaryTreeVertex.root 2) + 1 :=
  persistentBlackWhitePebblingPrice_completeBinaryTree_root_eq_add_one 0

example :
    2 * blackWhitePebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) ≤
        blackPebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) + 3 ∧
      2 * persistentBlackWhitePebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) ≤
        blackPebblingPrice (completeBinaryTree 6) (BinaryTreeVertex.root 6) + 4 :=
  ⟨two_mul_blackWhitePebblingPrice_completeBinaryTree_root_le (by decide),
    two_mul_persistentBlackWhitePebblingPrice_completeBinaryTree_root_le (by decide)⟩

end CslibFrontierTests.BlackWhiteBinaryTree
