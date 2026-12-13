/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List

/-!
# Injectivity of exact-width bit lists

`BitString.ofList` preserves every bit of lists of the declared width. The round trip
through `List.ofFn` is a left inverse on that domain.

## Main results

* `Cslib.BitString.ofList_injOn`: injectivity on lists of the declared width.
-/

public section

namespace Cslib.BitString

/-- Viewing lists of the declared width as bit strings is injective. -/
theorem ofList_injOn (n : ℕ) : Set.InjOn (ofList n) {word | word.length = n} :=
  (show Set.LeftInvOn List.ofFn (ofList n) {word | word.length = n} from
    fun _ h => ofFn_ofList h).injOn

end Cslib.BitString
