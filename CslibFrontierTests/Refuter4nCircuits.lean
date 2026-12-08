/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Signature

/-!
# Shared circuit fixtures for the tests of the packed `4n - 9d` refuter

Small circuits in the binary full basis, used by several `Refuter4n*` test modules: no line on
`2` bits, one constant line on no input, one XOR line on `3` bits, a degenerate AND line, three
AND lines on `4` bits, two four-line circuits whose runs take pair steps, a three-line circuit
with a unary and a constant line, and two gates whose second is degenerate. Test fixtures only:
no checks here.
-/

public section

namespace CslibFrontierTests.Refuter4nCircuits

open Cslib Cslib.Circuits

/-- No line on `2` bits: the output is `x₀`. -/
@[expose] def projCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

/-- No inputs and one constant line `g₀ = true`. -/
@[expose] def constCircuit : Circuit (fullSignature 2 Bool) 0 1 :=
  ⟨(Program.empty : Program (fullSignature 2 Bool) 0 0).gate ⟨FullOp.con true, fun i => i.elim0⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- One XOR line on `3` bits (gate name `3`). -/
@[expose] def xor3Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Three AND lines on `4` bits: `g₀ = x₀ ∧ x₂`, `g₁ = x₁ ∧ x₃`, `g₂ = g₀ ∧ g₁`; the output is
`g₂`. -/
@[expose] def and3Circuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨3, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-- One degenerate line on `2` bits: `g₀ = x₀ ∧ x₀`; the output is `g₀`. -/
@[expose] def degCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1, fun _ => Wire.input ⟨0, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Four lines on `3` bits: `g₀ = x₂ ⊕ x₀`, `g₁ = x₂ ∧ g₀`, `g₂ = x₀ ∨ x₂`, `g₃ = g₂ ∨ g₁`;
the output is `g₃`. -/
@[expose] def swapCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨2, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨2, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p4 := p3.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨2, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p4, fun _ => Wire.gate ⟨3, by decide⟩⟩

/-- Four lines on `4` bits: `g₀ = x₀ ∨ x₂`, `g₁ = x₁ ∧ x₀`, `g₂ = g₁ ⊕ x₂`, `g₃ = g₀ ∧ g₂`;
the output is `g₃`. -/
@[expose] def pairAndCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨1, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p4 := p3.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨2, by decide⟩⟩
  ⟨p4, fun _ => Wire.gate ⟨3, by decide⟩⟩

/-- Three lines on `2` bits: `g₀ = ¬x₀`, `g₁ = g₀ ∧ x₁` and the constant `g₂ = true`; the output
is `g₁`. -/
@[expose] def mixCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 2 0).gate
    ⟨FullOp.fn fun xs => !xs 0, fun _ => Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.con true, fun i => i.elim0⟩
  ⟨p3, fun _ => Wire.gate ⟨1, by decide⟩⟩

/-- Two gates on `2` bits: `g₀ = x₀ ∧ x₁` (name `2`) and the degenerate `g₁ = g₀ ∨ g₀`
(name `3`). -/
@[expose] def degOrCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 2 0).gate ⟨FullOp.fn fun xs =>
    xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 || xs 1, fun _ => Wire.gate ⟨0, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

end CslibFrontierTests.Refuter4nCircuits
