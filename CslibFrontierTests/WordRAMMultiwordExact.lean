/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Plain-import module client for runtime-width exact multiword arithmetic

Verifies that an ordinary `module` importer (without `import all`) can execute, lift to an
arbitrary memory frontier via `ExecBounded.of_execWithin_regOnly`, and transport along
`Basis.Simulates.exactStandard` all twelve unexposed `*Code` definitions of
`Cslib.WordRAM.Multiword.Exact` solely through their public layout abbreviations and specs.
-/

namespace CslibFrontierTests.WordRAMMultiwordExact

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.WordRAM.Multiword.Exact

private abbrev toStd {r : ℕ} (c : Code .exact r) : Code .standard r :=
  c.mapSimulates Basis.Simulates.exactStandard

/-- Lifting `addCode` to any frontier and `Basis.standard` via its public interface. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecBounded w L (toStd (addCode d)) x y (4 * d + 7) ∧
      value (radix w) y (binFlagOut d) + y.regs (binFlagBit d) * radix w ^ d =
        value (radix w) x (binFlagLeft d) + value (radix w) x (binFlagRight d) := by
  obtain ⟨y, hy, _, _, heq, _, _⟩ := addCode_exec hw d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (addCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, heq⟩

/-- Lifting `subCode` exposes the unconditional radix-borrow identity without `import all`. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecBounded w L (toStd (subCode d)) x y (6 * d + 8) ∧
      (y.regs (binFlagBit d) = 0 ↔
        value (radix w) x (binFlagRight d) ≤ value (radix w) x (binFlagLeft d)) ∧
      value (radix w) y (binFlagOut d) + value (radix w) x (binFlagRight d) =
        value (radix w) x (binFlagLeft d) + y.regs (binFlagBit d) * radix w ^ d := by
  obtain ⟨y, hy, _, _, hiff, heq, _, _⟩ := subCode_exec hw d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (subCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hiff, heq⟩

/-- Lifting `truncSubCode` via its public interface. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecBounded w L (toStd (truncSubCode d)) x y (7 * d + 10) ∧
      value (radix w) y (binFlagOut d) =
        value (radix w) x (binFlagLeft d) - value (radix w) x (binFlagRight d) := by
  obtain ⟨y, hy, _, _, _, hval, _, _⟩ := truncSubCode_exec hw d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (truncSubCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting `isZeroCode` at width `1 ≤ w` via its public interface. -/
example {w L d : ℕ} (hw : 1 ≤ w) (x : Data (d + 5)) :
    ∃ y, ExecBounded w L (toStd (isZeroCode d)) x y (3 * d + 2) ∧
      (y.regs (isZeroOut d) = 1 ↔ value (radix w) x (isZeroIn d) = 0) := by
  obtain ⟨y, hy, _, hiff, _, _⟩ := isZeroCode_exec hw d x
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (isZeroCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hiff⟩

/-- Lifting `eqCode` at width `1 ≤ w` via its public interface. -/
example {w L d : ℕ} (hw : 1 ≤ w) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecBounded w L (toStd (eqCode d)) x y (3 * d + 1) ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) = value (radix w) x (cmpRight d)) := by
  obtain ⟨y, hy, _, hiff, _, _⟩ := eqCode_exec hw d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (eqCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hiff⟩

/-- Lifting `ltCode` at arbitrary width `w` via its public interface. -/
example {w L d : ℕ} (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecBounded w L (toStd (ltCode d)) x y (4 * d + 1) ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) < value (radix w) x (cmpRight d)) := by
  obtain ⟨y, hy, _, hiff, _, _⟩ := ltCode_exec d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (ltCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hiff⟩

/-- Lifting `mulCode` via its public interface. -/
example {w L m n : ℕ} (hw : 2 ≤ w) (x : Data (2 * (m + n) + 4))
    (ha : Bounded (radix w) x (Schoolbook.leftRegs m n))
    (hb : Bounded (radix w) x (Schoolbook.rightRegs m n)) :
    ∃ y, ExecBounded w L (toStd (mulCode m n)) x y (m * (5 * n + 2) + n + 5) ∧
      value (radix w) y (Schoolbook.outputRegs m n) =
        value (radix w) x (Schoolbook.leftRegs m n) *
          value (radix w) x (Schoolbook.rightRegs m n) := by
  obtain ⟨y, hy, _, hval, _, _⟩ := mulCode_exec hw m n x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (mulCode_isRegOnlyCode m n) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting `bitwiseCode` at arbitrary width `w` via its public interface. -/
example {w L d : ℕ} {f : BinOp} (hf : Bitwise.Supported f) (x : Data (3 * d + 4))
    (ha : Bounded (radix w) x (bitwiseLeft d)) (hb : Bounded (radix w) x (bitwiseRight d)) :
    ∃ y, ExecBounded w L (toStd (bitwiseCode f d)) x y d ∧
      value (radix w) y (bitwiseOut d) =
        f.eval (value (radix w) x (bitwiseLeft d)) (value (radix w) x (bitwiseRight d)) := by
  obtain ⟨y, hy, _, hval, _, _⟩ := bitwiseCode_exec hf d x ha hb
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (bitwiseCode_isRegOnlyCode f d) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting `shiftRightCode` via its public interface. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (shrIn d)) (hs : Fits w (x.regs (shrAmt d))) :
    ∃ y, ExecBounded w L (toStd (shiftRightCode d)) x y (4 * d + 10) ∧
      value (radix w) y (shrOut d) = value (radix w) x (shrIn d) >>> x.regs (shrAmt d) := by
  obtain ⟨y, hy, _, hval, _, _, _⟩ := shiftRightCode_exec hw d x ha hs
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (shiftRightCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting `shiftLeftCode` via its public interface. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (2 * d + 6))
    (ha : Bounded (radix w) x (shlIn d)) (hs : Fits w (x.regs (shlAmt d))) :
    ∃ y, ExecBounded w L (toStd (shiftLeftCode d)) x y (8 * d + 13) ∧
      (y.regs (shlOverflow d) = 0 →
        value (radix w) y (shlOut d) = value (radix w) x (shlIn d) <<< x.regs (shlAmt d)) := by
  obtain ⟨y, hy, _, _, _, hval, _, _, _⟩ := shiftLeftCode_exec hw d x ha hs
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (shiftLeftCode_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting `pow2Code` across the full range `k < (d + 1) * (w / 2)` via its public interface. -/
example {w L d : ℕ} (hw : 2 ≤ w) (x : Data (d + 6))
    (hk : x.regs (pow2Exp d) < (d + 1) * (w / 2)) (hfit : Fits w (x.regs (pow2Exp d))) :
    ∃ y, ExecBounded w L (toStd (pow2Code d)) x y (6 * d + 13) ∧
      value (radix w) y (pow2Out d) = 2 ^ x.regs (pow2Exp d) := by
  obtain ⟨y, hy, _, hval, _, _⟩ := pow2Code_exec hw d x hk hfit
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (pow2Code_isRegOnlyCode d) hy).mapSimulates
    Basis.Simulates.exactStandard, hval⟩

/-- Lifting to any frontier `L` and transport along `Basis.Simulates.exactStandard`. -/
public theorem divMod_exactStandard_transport {w L m n : ℕ} (hw : 2 ≤ w) (x : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecBounded w L ((divModCode m n).mapSimulates Basis.Simulates.exactStandard)
        x y (divModSteps m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) := by
  obtain ⟨y, hy, _, _, hq, hr, _⟩ := divModCode_exec hw m n x hu hv hv_pos
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (divModCode_isRegOnlyCode m n) hy).mapSimulates
    Basis.Simulates.exactStandard, hq, hr⟩

end CslibFrontierTests.WordRAMMultiwordExact
