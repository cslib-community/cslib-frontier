/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg

/-!
# Read/Write Confinement for Bit-Packed Array Subroutines

Allocation-free `Memory.RWConfined` certificates for `readPackedGenProg`,
`writePackedGenProg`, and their monadic bind companion `rwConfined_readPackedGen_bind`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.rwConfined_readPackedGen`,
  `rwConfined_writePackedGen`, `rwConfined_readPackedGen_bind`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory

/-- Read/write confinement certificate for `readPackedGenProg` on
`[base + offset, base + offset + packedWords N k w)`. -/
theorem rwConfined_readPackedGen {w base offset N k idx : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N)
    (hR : Set.Ico (base + offset) (base + offset + packedWords N k w) ⊆ R) :
    Memory.RWConfined R ∅ s (readPackedGenProg (((base, offset), (k, w)), idx)) := by
  have hlt := wordOffset_add_one_lt_packedWords (k := k) hw hidx
  have ha₀ : base + offset + wordOffset k w idx ∈ R := hR ⟨Nat.le_add_right _ _, by omega⟩
  have ha₁ : base + offset + wordOffset k w idx + 1 ∈ R := hR ⟨by omega, by omega⟩
  unfold readPackedGenProg readPackedProg
  exact Memory.RWConfined.read_bind ha₀ (Memory.RWConfined.read_bind ha₁ (Memory.RWConfined.pure _))

/-- Read/write confinement certificate for `writePackedGenProg` on
`[base + offset, base + offset + packedWords N k w)`. -/
theorem rwConfined_writePackedGen {w base offset N k idx val : ℕ} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N)
    (hR : Set.Ico (base + offset) (base + offset + packedWords N k w) ⊆ R)
    (hW : Set.Ico (base + offset) (base + offset + packedWords N k w) ⊆ W) :
    Memory.RWConfined R W s (writePackedGenProg ((((base, offset), (k, w)), idx), val)) := by
  have hlt := wordOffset_add_one_lt_packedWords (k := k) hw hidx
  have ha₀R : base + offset + wordOffset k w idx ∈ R := hR ⟨Nat.le_add_right _ _, by omega⟩
  have ha₁R : base + offset + wordOffset k w idx + 1 ∈ R := hR ⟨by omega, by omega⟩
  have ha₀W : base + offset + wordOffset k w idx ∈ W := hW ⟨Nat.le_add_right _ _, by omega⟩
  have ha₁W : base + offset + wordOffset k w idx + 1 ∈ W := hW ⟨by omega, by omega⟩
  unfold writePackedGenProg writePackedProg
  exact Memory.RWConfined.read_bind ha₀R (Memory.RWConfined.write_bind ha₀W
    (Memory.RWConfined.read_bind ha₁R (Memory.RWConfined.write_bind ha₁W
      (Memory.RWConfined.pure _))))

/-- Bind companion for `rwConfined_readPackedGen`. -/
theorem rwConfined_readPackedGen_bind {β : Type} {w base off k N idx : ℕ}
    {R W : Set ℕ} {s : Memory.State} {cont : ℕ → Memory.Prog β}
    (hw : 0 < w) (hidx : idx < N)
    (hsub : Set.Ico (base + off) (base + off + packedWords N k w) ⊆ R)
    (hc : Memory.RWConfined R W s (cont (readPacked (base + off) k w s.mem idx))) :
    Memory.RWConfined R W s (readPackedGenProg (((base, off), (k, w)), idx) >>= cont) := by
  simp only [← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.bind_same
    ((rwConfined_readPackedGen hw hidx hsub).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  unfold readPackedGenProg
  rw [clientState_readPackedProg, clientResult_readPackedProg]
  exact hc

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
