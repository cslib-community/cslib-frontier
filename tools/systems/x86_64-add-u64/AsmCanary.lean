/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

/-!
# First-Party x86-64 System V `add_u64` Assembly Canary

Zero external dependencies (Lean 4 core `Init` only). Models and emits one Linux x86-64 System V
leaf function (`cslib_canary_add_u64`) that adds two unsigned 64-bit machine words.

Scope: ordinary 64-bit modular addition only. CPU flags, stack, memory, return semantics, the GAS
printer, assembler, linker, ABI enforcement, timing, and cryptographic security are outside the
modeled proof.
-/

namespace AsmCanary

/-- Minimal register subset for the System V AMD64 2-argument leaf canary. -/
inductive Reg where
  | rax
  | rdi
  | rsi
  deriving DecidableEq, Repr

/-- Minimal x86-64 instruction subset (AT&T operand order: src, dst). -/
inductive Instr where
  | movq (src dst : Reg)
  | addq (src dst : Reg)
  deriving DecidableEq, Repr

/-- Three-register machine state modeled by the canary semantics. -/
structure State where
  rax : UInt64
  rdi : UInt64
  rsi : UInt64
  deriving DecidableEq, Repr

/-- Leaf function AST (implicitly terminated by `ret` on emission). -/
structure LeafFn where
  name : String
  body : List Instr
  deriving Repr

/-- Read a modeled register from `State`. -/
def State.get (s : State) : Reg → UInt64
  | .rax => s.rax
  | .rdi => s.rdi
  | .rsi => s.rsi

/-- Update a modeled register in `State`. -/
def State.set (s : State) (r : Reg) (v : UInt64) : State :=
  match r with
  | .rax => { s with rax := v }
  | .rdi => { s with rdi := v }
  | .rsi => { s with rsi := v }

/-- Single-instruction operational semantics over 64-bit machine words. -/
def step (s : State) : Instr → State
  | .movq src dst => s.set dst (s.get src)
  | .addq src dst => s.set dst (s.get dst + s.get src)

/-- Sequential execution of a straight-line basic block. -/
def exec (s : State) (prog : List Instr) : State :=
  prog.foldl step s

/-- System V AMD64 calling-convention model for `(uint64_t, uint64_t) -> uint64_t`:
arguments in `rdi`, `rsi`; return value in `rax`; caller's initial `rax` arbitrary. -/
def runSysV2 (fn : LeafFn) (a b : UInt64) (initRax : UInt64 := 0) : UInt64 :=
  (exec { rax := initRax, rdi := a, rsi := b } fn.body).rax

/-- Reference Lean specification: ordinary 64-bit modular machine-word addition. -/
def addU64Spec (a b : UInt64) : UInt64 :=
  a + b

/-- Canary leaf function: `movq %rdi, %rax; addq %rsi, %rax; ret`. -/
def addU64Leaf : LeafFn :=
  { name := "cslib_canary_add_u64"
    body := [.movq .rdi .rax, .addq .rsi .rax] }

/-- Functional correctness theorem: for all 64-bit inputs and arbitrary initial `rax`,
the modeled x86-64 leaf computes `a + b` (mod `2^64`). -/
theorem addU64Leaf_correct (a b initRax : UInt64) :
    runSysV2 addU64Leaf a b initRax = addU64Spec a b :=
  rfl

/-- Natural-number modular specification corollary. -/
theorem addU64Leaf_toNat (a b initRax : UInt64) :
    (runSysV2 addU64Leaf a b initRax).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by
  rw [addU64Leaf_correct]
  exact UInt64.toNat_add a b

/-- Within the three-register model, only modeled `rax` changes, leaving modeled input registers
`rdi`/`rsi` untouched. (Hardware flags, stack, memory, and `ret` are outside the model.) -/
theorem addU64Leaf_preserves_args (a b initRax : UInt64) :
    let final := exec { rax := initRax, rdi := a, rsi := b } addU64Leaf.body
    final.rdi = a ∧ final.rsi = b :=
  ⟨rfl, rfl⟩

/-- GAS (AT&T syntax) register printer. -/
def Reg.toGas : Reg → String
  | .rax => "%rax"
  | .rdi => "%rdi"
  | .rsi => "%rsi"

/-- GAS (AT&T syntax) instruction printer. -/
def Instr.toGas : Instr → String
  | .movq src dst => s!"    movq {src.toGas}, {dst.toGas}"
  | .addq src dst => s!"    addq {src.toGas}, {dst.toGas}"

/-- Emit a System V AMD64 ELF GAS assembly file for a leaf function. -/
def LeafFn.toGas (fn : LeafFn) : String :=
  let lines : List String :=
    [ "/* Copyright (c) 2026 Karn Seth. All rights reserved."
    , " * Released under Apache 2.0 license as described in the file LICENSE."
    , " * Authors: Karn Seth"
    , " */"
    , ".text"
    , s!".globl {fn.name}"
    , s!".type {fn.name}, @function"
    , s!"{fn.name}:"
    ] ++ fn.body.map Instr.toGas ++
    [ "    ret"
    , s!".size {fn.name}, .-{fn.name}"
    , ".section .note.GNU-stack,\"\",@progbits"
    , ""
    ]
  String.intercalate "\n" lines

end AsmCanary

def main (args : List String) : IO Unit := do
  let asm := AsmCanary.addU64Leaf.toGas
  match args with
  | [outPath] =>
    IO.FS.writeFile outPath asm
    IO.println s!"Wrote {outPath}"
  | _ =>
    IO.print asm
