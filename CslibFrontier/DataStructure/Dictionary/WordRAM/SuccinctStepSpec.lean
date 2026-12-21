/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValidProg

/-!
# Single-Pass `Memory.Prog` Execution and `ValidProg` Step Combinators

This small topic module provides single-pass compositional predicates for sequential `Memory.Prog`
`do`-blocks over `Memory.spec 0`:

* `ProgRun s p s' r` bundles `(Memory.spec 0).clientState s p = s'` and
  `(Memory.spec 0).clientResult s p = r` for effect proofs that track state and result without
  unfolding a `do`-block twice.
* `StepSpec w F s p s' r` additionally bundles `ValidProg w F s p` so state, result, and memory
  admissibility at word size `w` and frontier `F` compose in a single pass instead of three.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ProgRun`: bundled `clientState` and
  `clientResult` specification for `Memory.spec 0`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.StepSpec`: bundled `clientState`,
  `clientResult`, and frontier-parametric `ValidProg w F` specification for `Memory.spec 0`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ProgRun.pure`, `ProgRun.bind`, `ProgRun.unit`:
  monadic composition lemmas for `ProgRun`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.StepSpec.toProgRun`, `StepSpec.pure`,
  `StepSpec.bind`, `StepSpec.read`, `StepSpec.write`, `StepSpec.readPackedGen`,
  `StepSpec.readPackedGen_eq`, `StepSpec.writePackedGen`: monadic composition and primitive memory /
  packed-array constructors for `StepSpec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Single-pass state-and-result specification for a `Memory.Prog` run from `s`. -/
structure ProgRun {α : Type} (s : Memory.State) (p : Memory.Prog α)
    (s' : Memory.State) (r : α) : Prop where
  /-- Final memory state after running `p` from `s`. -/
  state_eq : (Memory.spec 0).clientState s p = s'
  /-- Result returned by `p` from `s`. -/
  result_eq : (Memory.spec 0).clientResult s p = r

theorem ProgRun.pure {α : Type} (s : Memory.State) (r : α) :
    ProgRun s (Pure.pure r) s r :=
  ⟨rfl, rfl⟩

theorem ProgRun.bind {α β : Type} {s s₁ s₂ : Memory.State} {p : Memory.Prog α}
    {k : α → Memory.Prog β} {a : α} {b : β}
    (hp : ProgRun s p s₁ a) (hk : ProgRun s₁ (k a) s₂ b) :
    ProgRun s (p >>= k) s₂ b :=
  ⟨by rw [StateTransitionSpec.clientState_bind, hp.state_eq, hp.result_eq, hk.state_eq],
   by rw [StateTransitionSpec.clientResult_bind, hp.state_eq, hp.result_eq, hk.result_eq]⟩

theorem ProgRun.unit (s : Memory.State) (p : Memory.Prog Unit) :
    ProgRun s p ((Memory.spec 0).clientState s p) () :=
  ⟨rfl, Subsingleton.elim _ _⟩

/-- Bundled `clientState`, `clientResult`, and `ValidProg` specification for `Memory.spec 0`
at word size `w` and frontier `F`, allowing monadic `do`-blocks to be discharged in a single
pass instead of three separate passes. -/
structure StepSpec {α : Type} (w F : ℕ) (s : Memory.State) (p : Memory.Prog α)
    (s' : Memory.State) (r : α) : Prop where
  /-- Final memory state after running `p` from `s`. -/
  state_eq : (Memory.spec 0).clientState s p = s'
  /-- Result returned by `p` from `s`. -/
  result_eq : (Memory.spec 0).clientResult s p = r
  /-- Memory-history admissibility of `p` from `s` at word size `w` and frontier `F`. -/
  valid : ValidProg w F s p

theorem StepSpec.toProgRun {α : Type} {w F : ℕ} {s s' : Memory.State}
    {p : Memory.Prog α} {r : α} (h : StepSpec w F s p s' r) :
    ProgRun s p s' r :=
  ⟨h.state_eq, h.result_eq⟩

theorem StepSpec.pure {α : Type} {w F : ℕ} (s : Memory.State) (x : α) :
    StepSpec w F s (Pure.pure x) s x :=
  ⟨rfl, rfl, validProg_pure x⟩

theorem StepSpec.bind {α β : Type} {w F : ℕ} {s s₁ s₂ : Memory.State}
    {f : Memory.Prog α} {g : α → Memory.Prog β} {x : α} {y : β}
    (hf : StepSpec w F s f s₁ x) (hg : StepSpec w F s₁ (g x) s₂ y) :
    StepSpec w F s (f >>= g) s₂ y :=
  ⟨by rw [StateTransitionSpec.clientState_bind, hf.state_eq, hf.result_eq, hg.state_eq],
   by rw [StateTransitionSpec.clientResult_bind, hf.state_eq, hf.result_eq, hg.result_eq],
   validProg_bind hf.valid (by rw [hf.state_eq, hf.result_eq]; exact hg.valid)⟩

theorem StepSpec.read {w F a : ℕ} {s : Memory.State} (ha : a < F) :
    StepSpec w F s (Memory.read a) s (s.mem a) :=
  ⟨rfl, rfl, fun ⟨_, hf⟩ => ⟨ha.trans_le hf, trivial⟩⟩

theorem StepSpec.write {w F a v : ℕ} {s : Memory.State} (ha : a < F) (hfit : Fits w v) :
    StepSpec w F s (Memory.write a v)
      { mem := Function.update s.mem a v, frontier := s.frontier } () :=
  ⟨rfl, rfl, fun ⟨_, hf⟩ => ⟨⟨ha.trans_le hf, hfit⟩, trivial⟩⟩

theorem StepSpec.readPackedGen {N w F base off k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N) (hbnd : base + off + packedWords N k w ≤ F) :
    StepSpec w F s (readPackedGenProg (((base, off), (k, w)), idx))
      s (readPacked (base + off) k w s.mem idx) := by
  dsimp only [readPackedGenProg]
  exact ⟨clientState_readPackedProg _ _ _ _ _ _,
    clientResult_readPackedProg _ _ _ _ _ _,
    fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (hbnd.trans hf)⟩

theorem StepSpec.readPackedGen_eq {N w F base off k idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N) (hbnd : base + off + packedWords N k w ≤ F)
    (heq : readPacked (base + off) k w s.mem idx = val) :
    StepSpec w F s (readPackedGenProg (((base, off), (k, w)), idx)) s val :=
  have h := StepSpec.readPackedGen hw hidx hbnd
  ⟨h.state_eq, h.result_eq.trans heq, h.valid⟩

theorem StepSpec.writePackedGen {N w F base off k idx v : ℕ} {s : Memory.State}
    (hw : 0 < w) (hk : k ≤ w) (hidx : idx < N)
    (hbnd : base + off + packedWords N k w ≤ F) :
    StepSpec w F s (writePackedGenProg ((((base, off), (k, w)), idx), v))
      { mem := writePacked (base + off) k w s.mem idx v, frontier := s.frontier } () := by
  dsimp only [writePackedGenProg]
  exact ⟨clientState_writePackedProg _ _ _ _ _ _ _,
    rfl,
    fun ⟨hwf, hf⟩ => validHistory_writePackedProg hw hk hidx hwf (hbnd.trans hf)⟩

end Cslib.DataStructure.Dictionary.WordRAM.Succinct

end
