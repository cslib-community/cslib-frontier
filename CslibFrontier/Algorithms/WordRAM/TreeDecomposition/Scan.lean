/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BagMask
public import CslibFrontier.Computability.WordRAM.Realization.PrefixFrame
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Tactic.Realize

/-!
# Shared exponentiation and bag-scan primitives for tree-decomposition algorithms

Certified `Memory.Prog` routines over allocated memory blocks shared by the Word-RAM dynamic
programs over tree decompositions
(`CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet` and
`CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP`), delegating directly to
`Cslib.WordRAM.Realization.powProg` and `Cslib.WordRAM.Realization.arrayContainsProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.PowArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg`: bounded-word exponentiation `base ^ exp`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BagScanArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.bagMemProg`: linear membership scan of a
  materialized bag list (`memBag`).

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg_state`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg_result`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.powProg_realizes`: correctness, framing, and
  realization of `powProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.bagMemProg_state`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.bagMemProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.bagMemProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.bagMemProg_realizes`: correctness, framing, and
  realization of `bagMemProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Bounded-word exponentiation (`powProg`) -/

/-- Arguments `(base, exp)` for `powProg`. -/
structure PowArgs where
  /-- Base word. -/
  base : ℕ
  /-- Exponent count. -/
  exp : ℕ

/-- Faithful two-word encoding of `PowArgs`. -/
word_enc_structure encPowArgs : PowArgs where
  base : wordWords, exp : wordWords

instance : WordEncoding PowArgs := ⟨2, encPowArgs⟩

/-- Compute `args.base ^ args.exp` by repeated multiplication. -/
def powProg (args : PowArgs) : Memory.Prog ℕ :=
  Realization.powProg args.base args.exp

theorem powProg_state (args : PowArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (powProg args) = s :=
  Realization.powProg_state args.base args.exp s

theorem powProg_result (args : PowArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (powProg args) = args.base ^ args.exp :=
  Realization.powProg_result args.base args.exp s

/-- `powProg` as a framed triple: it only reads, returns `base ^ exp` and leaves the state
unchanged. -/
theorem powProg_framed {w : ℕ} (args : PowArgs) {s : Memory.State} (hs : 0 < s.frontier) :
    Memory.FramedTriple w s (powProg args) args.exp ∅ fun r t =>
      r = args.base ^ args.exp ∧ t = s :=
  Realization.powProg_spec (w := w) (base := args.base) (exp := args.exp) hs

theorem powProg_spec {w : ℕ} (args : PowArgs) {s : Memory.State} (hs : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (powProg args)) ∧
    (Memory.spec 0).clientState s (powProg args) = s ∧
    (Memory.spec 0).clientResult s (powProg args) = args.base ^ args.exp ∧
    memoryCost (powProg args) s ≤ args.exp := by
  obtain ⟨hv, hc, -, hr, hst⟩ := framedTriple_iff_realization.mp (powProg_framed args hs)
  exact ⟨hv, hst, hr, hc⟩

theorem powProg_realizes :
    Realizes .exact powProg WordEncoding.encode WordEncoding.encode
      (fun w args _ => Fits w 1 ∧ Fits w (args.base ^ args.exp))
      (fun _ _ => 0) := by
  unfold powProg
  realize [realizes_powProg]
  · exact h.1
  · exact h.2

/-! ### Linear bag membership scan (`bagMemProg`) -/

/-- Arguments `(target, base, len)` for `bagMemProg`. -/
structure BagScanArgs where
  /-- Element sought. -/
  target : ℕ
  /-- Base address of the bag list in memory. -/
  base : ℕ
  /-- Length of the bag list. -/
  len : ℕ

/-- Faithful three-word encoding of `BagScanArgs`. -/
word_enc_structure encBagScanArgs : BagScanArgs where
  target : wordWords, base : wordWords, len : wordWords

instance : WordEncoding BagScanArgs := ⟨3, encBagScanArgs⟩

/-- Return `1` if `args.target` occurs in the `args.len`-word slice at `args.base`, else `0`. -/
def bagMemProg (args : BagScanArgs) : Memory.Prog ℕ :=
  arrayContainsProg args.target args.base args.len

theorem bagMemProg_state (args : BagScanArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (bagMemProg args) = s :=
  arrayContainsProg_state args.target args.base args.len s

/-- `bagMemProg` as a framed triple: it only reads, returns the membership flag and leaves the
state unchanged. -/
theorem bagMemProg_framed {w : ℕ} (args : BagScanArgs) {xs : List ℕ} {s : Memory.State}
    (hxs : HoldsIn args.base xs s) (hlen : xs.length = args.len) :
    Memory.FramedTriple w s (bagMemProg args) args.len ∅ fun r t =>
      r = (if memBag args.target xs then 1 else 0) ∧ t = s := by
  unfold bagMemProg
  simpa only [memBag_eq_decide, decide_eq_true_eq] using
    arrayContainsProg_holdsList (w := w) (target := args.target) (hlen ▸ hxs.1) hxs.2 hlen

theorem bagMemProg_spec {w : ℕ} (args : BagScanArgs) {xs : List ℕ} {s : Memory.State}
    (hxs : HoldsIn args.base xs s) (hlen : xs.length = args.len) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bagMemProg args)) ∧
    (Memory.spec 0).clientState s (bagMemProg args) = s ∧
    (Memory.spec 0).clientResult s (bagMemProg args) =
      (if memBag args.target xs then 1 else 0) ∧
    memoryCost (bagMemProg args) s ≤ args.len := by
  obtain ⟨hv, hc, -, hr, hst⟩ := framedTriple_iff_realization.mp (bagMemProg_framed args hxs hlen)
  exact ⟨hv, hst, hr, hc⟩

theorem bagMemProg_realizes :
    Realizes .exact bagMemProg WordEncoding.encode WordEncoding.encode
      (fun w args _ => Fits w 1 ∧ Fits w (args.base + args.len))
      (fun _ _ => 0) := by
  unfold bagMemProg
  realize [realizes_arrayContainsProg]
  · exact h.1
  · exact h.2

end Cslib.Algorithms.WordRAM.TreeDecomposition
