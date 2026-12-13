/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.CombinatoryLogic.SKBasis

open Cslib SKI

-- Positive and negative witnesses for `isIFree`.
example : (S ⬝ K).isIFree = true := rfl
example : (K ⬝ I).isIFree = false := rfl

-- `elimI` replaces `I` with `S ⬝ K ⬝ K` and preserves `I`-free terms.
example : (I ⬝ S).elimI = S ⬝ K ⬝ K ⬝ S := rfl
example : (I ⬝ S).elimI ↠ S := MRed.elimI (MRed.I S)
example : (S ⬝ K ⬝ K ⬝ K) ↠ K := skk_mRed K
