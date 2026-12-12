/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BitListCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Tactic.EncLen

/-!
# Retained lookup and prefix copying on raw bit words

Both compilers first convert the raw input into a framed list of Booleans.
`bitsGetDNatCompiler` looks up a binary index and returns the supplied fallback if necessary.
`takeBits` copies a unary-bounded prefix and unframes it. Its certified time and workspace
are linear in the input length and requested count, including the full initial scan.
-/

public section

namespace Turing.MultiTapeTM.Internal.NativeCompiler

open Turing.MultiTapeTM.Internal

/-- Retained conversion from a raw word to its framed Boolean-list representation. -/
@[expose] noncomputable def frameBits :
    NativeCompiler (id : List Bool → List Bool) encBits (encList encBool) :=
  let convert : NativeCompiler (fun word : List Bool =>
      bitsToBoolListT.run bitsToBoolListT.q₀ word)
      encBits encBits :=
    ofTransducer bitsToBoolListT Universal.eBit fun _ => rfl
  (convert.comp (encodeFrame encBits)).ofOutputEq fun word => by
    simpa only [id_eq, encBits_apply] using (bitsToBoolListT_run word).symm

/-- Tape count retained by `frameBits`. -/
@[simp] theorem tapeCount_frameBits : frameBits.tapeCount = 2 := rfl

/-- Exact runtime retained by `frameBits` in terms of the raw word length. -/
theorem time_frameBits (word : List Bool) :
    frameBits.time word = 20 * word.length + 33 := by
  change (4 * (encBits word).length + 8) +
      (4 * (encBits (delimit (encBits word))).length + 8) +
      4 * (encBits (delimit (encBits word))).length + 9 = _
  enc_len

/-- Exact workspace retained by `frameBits` in terms of the raw word length. -/
theorem workspace_frameBits (word : List Bool) :
    frameBits.workspace word = 10 * word.length + 25 := by
  change 0 + 0 + 5 * (encBits (delimit (encBits word))).length +
      (6 * max 0 0 + 20) = _
  enc_len

/-- Binary-indexed access to a raw bit word, with an explicit out-of-range fallback. The compiler
retains the framing conversion and the complete framed-list scan. -/
@[expose] noncomputable def bitsGetDNatCompiler (fallback : Bool) :
    NativeCompiler (fun p : List Bool × ℕ => p.1.getD p.2 fallback)
      (encProd encBits encNat) encBool :=
  let bits := first encBits encNat
  let index := second encBits encNat
  let listedInput := frameBits.comp bits
  (listGetDNatCompiler fallback encBool).comp (listedInput.pair index)

/-- Output bit length retained by `bitsGetDNatCompiler`. -/
@[simp] theorem outputBits_bitsGetDNatCompiler (fallback : Bool) (input : List Bool × ℕ) :
    (bitsGetDNatCompiler fallback).outputBits input = 1 := by
  change (encBool (input.1.getD input.2 fallback)).length = 1
  cases input.1.getD input.2 fallback <;> rfl

/-- Tape count retained by `bitsGetDNatCompiler`. -/
theorem tapeCount_bitsGetDNatCompiler (fallback : Bool) :
    (bitsGetDNatCompiler fallback).tapeCount =
      max 6 (listGetDNatCompiler fallback encBool).tapeCount + 2 := rfl

/-- Exact runtime breakdown retained by `bitsGetDNatCompiler`, including input framing, list
conversion, pair marshalling, and the complete framed-list scan. -/
theorem time_bitsGetDNatCompiler (fallback : Bool) (word : List Bool) (index : ℕ) :
    (bitsGetDNatCompiler fallback).time (word, index) =
      8 * (encProd encBits encNat (word, index)).length + 16 +
        frameBits.time word +
        4 * word.length + 9 +
        8 * (encList encBool word).length + 17 +
        (listGetDNatCompiler fallback encBool).time (word, index) +
        4 * (encProd (encList encBool) encNat (word, index)).length + 9 := by
  have hcomp : ∀ {α β γ : Type} {g : α → β} {f : β → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (o : NativeCompiler f e2 e3) (i : NativeCompiler g e1 e2) (a : α),
      (o.comp i).time a = i.time a + o.time (g a) + 4 * (e2 (g a)).length + 9 :=
    fun _ _ _ => rfl
  have hpair : ∀ {α β γ : Type} {f : α → β} {g : α → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (l : NativeCompiler f e1 e2) (r : NativeCompiler g e1 e3) (a : α),
      (l.pair r).time a = ((encodeFrame e2).comp l).time a + r.time a :=
    fun _ _ _ => rfl
  have hframe : ∀ {β : Type} (e : β ↪ List Bool) (b : β),
      (encodeFrame e).time b = 4 * (e b).length + 8 := fun _ _ => rfl
  have hfirst : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β),
      (first e1 e2).time p = 4 * (encProd e1 e2 p).length + 8 := fun _ _ _ => rfl
  have hsecond : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β),
      (second e1 e2).time p = 4 * (encProd e1 e2 p).length + 8 := fun _ _ _ => rfl
  change ((listGetDNatCompiler fallback encBool).comp
      ((frameBits.comp (first encBits encNat)).pair (second encBits encNat))).time (word, index) = _
  rw [hcomp, hpair, hcomp, hcomp, hframe, hfirst, hsecond]
  dsimp only [id_eq]
  enc_len

/-- Exact workspace breakdown retained by `bitsGetDNatCompiler`. -/
theorem workspace_bitsGetDNatCompiler (fallback : Bool) (word : List Bool) (index : ℕ) :
    (bitsGetDNatCompiler fallback).workspace (word, index) =
      frameBits.workspace word +
        5 * word.length + 32 +
        5 * (encList encBool word).length + 44 +
        12 +
        (listGetDNatCompiler fallback encBool).workspace (word, index) +
        5 * (encProd (encList encBool) encNat (word, index)).length +
        (6 * max 6 (listGetDNatCompiler fallback encBool).tapeCount + 20) := by
  have hcompW : ∀ {α β γ : Type} {g : α → β} {f : β → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (o : NativeCompiler f e2 e3) (i : NativeCompiler g e1 e2) (a : α),
      (o.comp i).workspace a =
        i.workspace a + o.workspace (g a) + 5 * (e2 (g a)).length +
          (6 * max i.tapeCount o.tapeCount + 20) :=
    fun _ _ _ => rfl
  have hpairW : ∀ {α β γ : Type} {f : α → β} {g : α → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (l : NativeCompiler f e1 e2) (r : NativeCompiler g e1 e3) (a : α),
      (l.pair r).workspace a =
        ((encodeFrame e2).comp l).workspace a + r.workspace a +
          2 * max ((encodeFrame e2).comp l).tapeCount r.tapeCount :=
    fun _ _ _ => rfl
  have hcompT : ∀ {α β γ : Type} {g : α → β} {f : β → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (o : NativeCompiler f e2 e3) (i : NativeCompiler g e1 e2),
      (o.comp i).tapeCount = max i.tapeCount o.tapeCount + 2 := fun _ _ => rfl
  have hpairT : ∀ {α β γ : Type} {f : α → β} {g : α → γ}
      {e1 : α ↪ List Bool} {e2 : β ↪ List Bool} {e3 : γ ↪ List Bool}
      (l : NativeCompiler f e1 e2) (r : NativeCompiler g e1 e3),
      (l.pair r).tapeCount = max ((encodeFrame e2).comp l).tapeCount r.tapeCount :=
    fun _ _ => rfl
  have hframeW : ∀ {β : Type} (e : β ↪ List Bool) (b : β),
      (encodeFrame e).workspace b = 0 := fun _ _ => rfl
  have hframeT : ∀ {β : Type} (e : β ↪ List Bool),
      (encodeFrame e).tapeCount = 0 := fun _ => rfl
  have hfirstW : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β),
      (first e1 e2).workspace p = 0 := fun _ _ _ => rfl
  have hfirstT : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool),
      (first e1 e2).tapeCount = 0 := fun _ _ => rfl
  have hsecondW : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β),
      (second e1 e2).workspace p = 0 := fun _ _ _ => rfl
  have hsecondT : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool),
      (second e1 e2).tapeCount = 0 := fun _ _ => rfl
  change ((listGetDNatCompiler fallback encBool).comp
      ((frameBits.comp (first encBits encNat)).pair (second encBits encNat))).workspace
      (word, index) = _
  rw [hcompW, hpairW, hcompW, hcompW, hpairT, hcompT, hcompT, hcompT,
    hframeW, hframeT, hfirstW, hfirstT, hsecondW, hsecondT, tapeCount_frameBits]
  dsimp only [id_eq]
  enc_len

/-- Every bit of the full framed `(word, index)` input is charged by `bitsGetDNatCompiler`'s
clock. -/
theorem encProd_le_time_bitsGetDNatCompiler (fallback : Bool) (input : List Bool × ℕ) :
    (encProd encBits encNat input).length ≤ (bitsGetDNatCompiler fallback).time input := by
  rcases input with ⟨word, index⟩
  rw [time_bitsGetDNatCompiler]
  omega

/-- Every bit of the raw word is charged via `listGetDNatCompiler`'s framed-list scan in
`bitsGetDNatCompiler`. -/
theorem listBits_le_time_bitsGetDNatCompiler (fallback : Bool) (input : List Bool × ℕ) :
    (encList encBool input.1).length ≤ (bitsGetDNatCompiler fallback).time input := by
  rcases input with ⟨word, index⟩
  rw [time_bitsGetDNatCompiler]
  exact (listBits_le_time_listGetDNatCompiler fallback encBool (word, index)).trans (by omega)

private noncomputable def unframeBits :
    NativeCompiler (id : List Bool → List Bool) (encList encBool) encBits :=
  ofTransducer listBitsT Fin.valEmbedding fun word => listBitsT_run word

private noncomputable def takeBitsInput :
    NativeCompiler (fun input : List Bool × ℕ => (input.1, input.2))
      (encProd encBits encUnary) (encProd (encList encBool) encUnary) :=
  let word := frameBits.comp (NativeCompiler.first encBits encUnary)
  let count := NativeCompiler.second encBits encUnary
  word.pair count

private noncomputable def takeBitsFramed :
    NativeCompiler (fun input : List Bool × ℕ => input.1.take input.2)
      (encProd encBits encUnary) (encList encBool) :=
  (takeUnary encBool).comp takeBitsInput

/-- Canonical retained raw-bit prefix compiler. The executed machine first frames every raw bit,
uses the direct unary encoded-list prefix machine, then removes the frames. -/
noncomputable def takeBits :
    NativeCompiler (fun input : List Bool × ℕ => input.1.take input.2)
      (encProd encBits encUnary) encBits :=
  unframeBits.comp takeBitsFramed

/-- Fully expanded exact clock in the raw-word length, unary count and emitted-prefix length. -/
theorem time_takeBits_expanded (input : List Bool × ℕ) :
    takeBits.time input =
      124 * input.1.length + 21 * input.2 + 24 * (input.1.take input.2).length + 135 := by
  enc_len [takeBits, takeBitsFramed, takeBitsInput, frameBits, encodeFrame, unframeBits,
    NativeCompiler.comp, NativeCompiler.pair, first, second, ofTransducer, takeUnary, takeDropUnary,
    NativeCompiler.ofOutputEq, id_eq, length_encList_encBool]

/-- Fully expanded exact workspace in the raw-word length, unary count and emitted-prefix length. -/
theorem workspace_takeBits_expanded (input : List Bool × ℕ) :
    takeBits.workspace input =
      60 * input.1.length + 13 * input.2 + 15 * (input.1.take input.2).length + 268 := by
  enc_len [takeBits, takeBitsFramed, takeBitsInput, frameBits, encodeFrame, unframeBits,
    NativeCompiler.comp, NativeCompiler.pair, first, second, ofTransducer, takeUnary, takeDropUnary,
    NativeCompiler.ofOutputEq, id_eq, length_encList_encBool]

/-- A direct linear clock bound in the actual raw-word length and unary count. -/
theorem time_takeBits_le (input : List Bool × ℕ) :
    takeBits.time input ≤ 148 * (input.1.length + input.2 + 1) := by
  rw [time_takeBits_expanded]
  have htake := List.length_take_le input.2 input.1
  omega

/-- A direct linear workspace bound in the actual raw-word length and unary count. -/
theorem workspace_takeBits_le (input : List Bool × ℕ) :
    takeBits.workspace input ≤ 268 * (input.1.length + input.2 + 1) := by
  rw [workspace_takeBits_expanded]
  have htake := List.length_take_le input.2 input.1
  omega


end Turing.MultiTapeTM.Internal.NativeCompiler
