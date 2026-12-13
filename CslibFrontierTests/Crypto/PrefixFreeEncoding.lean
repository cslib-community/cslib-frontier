/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding
import CslibFrontier.Crypto.Computational.CBCMAC
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
import CslibFrontier.Crypto.Computational.PseudorandomFunction.StopBitEncoding

/-!
# Tests for Deterministic Prefix-Free Encodings

Concrete evaluations, client applications, empty-message counterexample, compatibility with
`IsRandPrefixFreeEncoding` at `ε = 0`, and a choice-free axiom check for
`isPrefixFreeEncoding_stopBitEncode`, exercising `Cslib.Crypto.PRF.IsPrefixFreeEncoding`,
`stopBitEncode`, and `isPrefixFreeEncoding_prependLength`.
-/

public section

namespace CslibFrontierTests.Crypto.PrefixFreeEncoding

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM

private def blk01 : BitString 2 := fun i => decide (i.val = 1)
private def blk10 : BitString 2 := fun i => decide (i.val = 0)

/-- Concrete `decide` evaluation of `stopBitEncode` on two 2-bit blocks, showing stop bit `false`
on the first block, stop bit `true` on the second block, and no prefix collision with `[blk01]`. -/
example :
    stopBitEncode [blk01, blk10] =
      [Fin.snoc (α := fun _ => Bool) blk01 false, Fin.snoc (α := fun _ => Bool) blk10 true] ∧
    ¬ (stopBitEncode [blk01] <+: stopBitEncode [blk01, blk10]) := by
  decide

/-- CBC-MAC with `n`-bit cipher blocks can use stop bits on `(n - 1)`-bit payload blocks. -/
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    PseudorandomFunctionOn (nonemptyBlockWordValid (fun n => n - 1) (fun _ => 2)) id
      (fun key query => cbcMacFamily F key (stopBitEncodeWord (key.length - 1) query)) := by
  have hCBC := hF.prefixFreePRF_cbcMac (ComputableInPolyTime.const 2)
  exact hCBC.precompose_stopBitEncodeWord ComputableInPolyTime.id'

/-- The word client marks complete blocks and rejects empty, incomplete and over-cap payloads.
The encoded over-cap payload is also rejected by the target domain. -/
example :
    let valid := nonemptyBlockWordValid (fun n => n - 1) (fun _ => 2) 3
    let overCap := [false, true, true, false, false, true]
    valid [false, true, true, false] = true ∧
      stopBitEncodeWord 2 [false, true, true, false] = [false, true, false, true, false, true] ∧
      valid [false, true, true] = false ∧ valid [] = false ∧ valid overCap = false ∧
      nonemptyBlockWordValid id (fun _ => 2) 3 (stopBitEncodeWord 2 overCap) = false := by
  decide

/-- Counterexample: `stopBitEncode` on unrestricted `List (BitString n)` fails
`IsPrefixFreeEncoding` because `stopBitEncode [] = []`. -/
theorem not_isPrefixFreeEncoding_stopBitEncode_list (n : ℕ) :
    ¬ IsPrefixFreeEncoding (stopBitEncode (n := n)) :=
  fun h => h.ne_nil [] rfl

/-- Bounded-domain corollary via `IsPrefixFreeEncoding.comp_injective` together with the length
bound `length_stopBitEncode`. -/
example (n ℓ : ℕ) :
    IsPrefixFreeEncoding
      (fun m : {m : List (BitString n) // m ≠ [] ∧ m.length ≤ ℓ} => stopBitEncode m.val) ∧
    ∀ m : {m : List (BitString n) // m ≠ [] ∧ m.length ≤ ℓ},
      (stopBitEncode m.val).length ≤ ℓ := by
  refine ⟨(isPrefixFreeEncoding_stopBitEncode n).comp_injective
      (e := fun m : {m : List (BitString n) // m ≠ [] ∧ m.length ≤ ℓ} => ⟨m.val, m.property.1⟩)
      fun _ _ h =>
        Subtype.ext (congrArg (fun x : {m : List (BitString n) // m ≠ []} => x.val) h),
    fun m => by rw [length_stopBitEncode]; exact m.property.2⟩

/-- Method 1 (`isPrefixFreeEncoding_prependLength`) instantiated with `blockCountBlock`
(`3 < 2 ^ 8`). -/
example :
    IsPrefixFreeEncoding
      (fun x : LengthPrependedInput 8 3 =>
        cbcInputBlocks (prependLength (blockCountBlock (n := 8) (L := 3) (by decide)) x)) :=
  isPrefixFreeEncoding_prependLength (blockCountBlock_injective (n := 8) (L := 3) (by decide))

/-- `blockCountBlock`-prepended messages satisfy the `iff_forall_prefix` characterization. -/
example (x y : LengthPrependedInput 8 3)
    (hpre : cbcInputBlocks (prependLength (blockCountBlock (n := 8) (L := 3) (by decide)) x) <+:
      cbcInputBlocks (prependLength (blockCountBlock (n := 8) (L := 3) (by decide)) y)) :
    x = y :=
  (IsPrefixFreeEncoding.iff_forall_prefix.mp
    (isPrefixFreeEncoding_prependLength
      (blockCountBlock_injective (n := 8) (L := 3) (by decide)))).2 x y hpre

/-- Every deterministic prefix-free encoding `IsPrefixFreeEncoding pf` induces a key-independent
randomized `0`-prefix-free encoding `IsRandPrefixFreeEncoding seed (fun _ m => pf m) 0` for any
key distribution `seed`. -/
example {K M X : Type*} (seed : PMF K) {pf : M → List X} (h : IsPrefixFreeEncoding pf) :
    IsRandPrefixFreeEncoding seed (fun _ m => pf m) 0 := by
  refine ⟨fun _ m => h.ne_nil m, fun m₀ m₁ hne => ?_⟩
  have hempty : {k : K | PrefixCompatible (pf m₀) (pf m₁)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hcompat =>
      hcompat.elim
        (fun hpre => hne ((IsPrefixFreeEncoding.iff_forall_prefix.mp h).2 m₀ m₁ hpre))
        (fun hpre => hne ((IsPrefixFreeEncoding.iff_forall_prefix.mp h).2 m₁ m₀ hpre).symm)
  simp [hempty]

/-- The longer query's next block is avoided, including when the shorter query is empty. -/
example : separatingBlock false true ([] : List Bool) [false] = true := by decide

/-- Reversing a proper-prefix pair still gives two prefix-incomparable queries. -/
example :
    let c := separatingBlock false true [true, false] [true]
    (¬ [true, false] ++ [c] <+: [true] ++ [c]) ∧
      (¬ [true] ++ [c] <+: [true, false] ++ [c]) :=
  separatingBlock_prefix_incomparable (by decide) (by decide)

/-- Equal-length distinct queries are also separated by the common extension. -/
example :
    let c := separatingBlock false true [true] [false]
    (¬ [true] ++ [c] <+: [false] ++ [c]) ∧ (¬ [false] ++ [c] <+: [true] ++ [c]) :=
  separatingBlock_prefix_incomparable (by decide) (by decide)

/-- A batch containing the empty word and a proper-prefix pair gets a common delimiter. -/
example : ∃ block, freshBatchBlock [[], [blk01], [blk01, blk10]] = some block ∧
    InformationTheory.IsPrefixFree
      ((fun msg => msg ++ [block]) '' {msg | msg ∈ [[], [blk01], [blk01, blk10]]}) :=
  isPrefixFree_append_freshBatchBlock (by decide)

/-- Three occurrences of the zero block leave the one block free in a two-block alphabet. -/
example :
    let zero : BitString 1 := fun _ => false
    let one : BitString 1 := fun _ => true
    let messages := [[zero], [zero, zero]]
    InformationTheory.IsPrefixFree ((fun msg => msg ++ [one]) '' {msg | msg ∈ messages}) := by
  dsimp only
  exact isPrefixFree_append_of_freshBatchBlock_eq_some (by decide)

/-- If both one-bit blocks occur in the batch, the search reports exhaustion. -/
example : freshBatchBlock (n := 1) [[fun _ => false], [fun _ => true]] = none := by decide

/-- info: 'Cslib.Crypto.PRF.isPrefixFreeEncoding_stopBitEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isPrefixFreeEncoding_stopBitEncode

private def acceptsSingleBit (_ : ℕ) (q : List Bool) : Bool := decide (q = [false])

/-- The forwarding guard accepts every request. The identity encoding needs to be prefix-free
only on the singleton valid domain. In particular the guard also forwards the empty word. -/
example {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn acceptsSingleBit id F) :
    PseudorandomFunctionOn acceptsSingleBit id F := by
  refine hF.precompose_prefixFreeEncoding_of_guard (guard := fun _ _ => true)
    (encode := fun _ => id) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.snd encUnary encBits) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro n
  refine IsPrefixFreeEncoding.iff_forall_prefix.mpr ⟨?_, ?_⟩
  · intro q
    have h : q.val = [false] := of_decide_eq_true q.property
    simp [h]
  · intro q r _
    exact Subtype.ext ((of_decide_eq_true q.property : q.val = [false]).trans
      (of_decide_eq_true r.property : r.val = [false]).symm)

/-- The identity encoding fails prefix-freeness on the forwarding domain. -/
example :
    ¬ IsPrefixFreeEncoding (fun q : {_q : List Bool // true = true} => q.val) :=
  fun h => h.ne_nil ⟨[], rfl⟩ rfl

end CslibFrontierTests.Crypto.PrefixFreeEncoding
