/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.SigmaTwoBlock

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.SigmaTwoBlock`
-/

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Rational power floor bounds at `b = 3`, `a = 2`, `n = 5` (`⌊5 ^ (3 / 2)⌋ = 11`). -/
example : (powRootFloor 3 2 5) ^ 2 ≤ 5 ^ 3 ∧ 5 ^ 3 < (powRootFloor 3 2 5 + 1) ^ 2 :=
  ⟨powRootFloor_pow_le (by decide), lt_powRootFloor_succ_pow (by decide)⟩

/-- Maximality of `powRootFloor`: `11 ^ 2 = 121 ≤ 125 = 5 ^ 3`. -/
example : 11 ≤ powRootFloor 3 2 5 :=
  le_powRootFloor_of_pow_le (by decide) (by decide)

/-- `BlockLangᶜ` membership in `TISP` instantiated for plain bitstring `inputSymbol` oracle. -/
example (d : Desc) :
    (BlockLang encBits d (fun p => inputSymbol (p.1.map eBit) p.2)
        (fun x => x.length + 1) 2 1 4)ᶜ ∈
      TISP (encBlk encBits)
        (fun N => (N + 1) * (N.size + 1) ^ 2 * (powRootFloor 1 2 (N + 1) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ 2) :=
  blockLang_compl_mem_TISP d inputSymbol_bits_inO bits_capP_inO
    (fun x pos _ => length_eSym_inputSymbol_le x pos)
    (fun x pos hpos => bits_inputSymbol_TL_le x pos hpos) (by decide)

/-- Soundness of `BlockLang` recovers the exact next configuration encoding. -/
example {d : Desc} {q : BlockQuery (List Bool)}
    (hq : q ∈ BlockLang encBits d (fun p => inputSymbol (p.1.map eBit) p.2)
      (fun x => x.length + 1) 2 1 4) :
    q.nextBits = eCfgOut
      ((lookStep d (fun p => inputSymbol (p.1.map eBit) p.2) q.param)^[ofBits q.stepBits]
        q.startCfg) :=
  eq_of_mem_blockLang hq

/-- Virtual-padding oracle agrees with `inputSymbol` on concrete input `[true, false]`. -/
example :
    vPadBitsLook ((delimit [true, false], ((delimit [true, false]).length,
        (delimit [true, false]).length + 3)), 4) =
      inputSymbol ((delimit [true, false] ++ List.replicate 3 false).map eBit) 4 :=
  vPadBitsLook_eq_inputSymbol [true, false] 3 4

/-- Rational-exponent windowed speedup at `(D, E, F, P, Q) = (1, 12, 2, 8, 1)`. -/
example :
    TISP encBits (fun m => (m + 1) ^ 12) (fun m => (m + 1) ^ 2) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ 8) :=
  TISP_subset_SigmaTwoTIME_windowed_rpow (C₀ := 1) (C₁ := 1) (D := 1) (E := 12) (F := 2)
    (P := 8) (Q := 1) (by decide) (by decide) (by decide)
    (fun m => by simp) (fun m => by simp)
    (fun n => by simp only [pow_one, one_mul]; exact Nat.le_succ _)
    (by decide) (by decide)

/-- Block-probe packing round-trips index `k = 2` and sub-witness `[true, false, true]`. -/
example :
    let w := List.replicate 2 true ++ false :: List.replicate (5 - 2) false ++
      ([true, false, true] ++ List.replicate (10 - (5 + 1 + 3)) false)
    w.length = 10 ∧ leadTrues w = 2 ∧ (w.drop (5 + 1)).take 3 = [true, false, true] :=
  mkBlockProbe_spec (k := 2) (len := 5) (L := 10) (L_b := 3) (by decide) (by decide)
    [true, false, true] rfl
