/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Oracle.Codec
public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration.Add
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Canonical Oracle Word-RAM machine and clocked execution

Extends `Cslib.WordRAM` with explicit external oracle instructions (`OracleInstr.oracle`) that
read a contiguous word slice from RAM, invoke an external stateful oracle (in `WordRAMOracleComp`
or via a `WordOracleCodec` in `WordOracleComp`), and write reply words and reply length back to RAM.

## Execution, clock, fault, and slice-bounds model

* **Base instructions:** Delegate to `WordRAM.stepRand` via `OracleProgram.toBaseProgram`, taking
  `1` tick (`OracleCfg.ofRandCfg`).
* **Atomic effects with successful-call latency:** When `p[s.pc]? = some (.oracle op ...)` and the
  request slice `[regs reqPtr, regs reqPtr + regs reqLen)` satisfies `SliceInBounds w`, the call
  reads `reqWords`, runs `doQuery op reqWords`, and atomically evaluates `finishOracleStep` in tick
  `1`. If `rep? = some rep` satisfies `OracleReplyValid w s repPtr rep`, the external transition,
  reply write (`writeSlice`), reply-length register update, and `pc + 1` take effect atomically and
  the machine spends `reqLen + rep.length` idle `.marshalling` ticks before resuming
  (`.running`), for `1 + reqLen + rep.length` ticks total on every successful call.
* **Immediate 1-tick faults:** Out-of-bounds request slices (`¬ SliceInBounds`), missing replies
  (none), non-fitting reply lengths or words, and out-of-bounds reply slices (`¬ OracleReplyValid`)
  transition directly to `.faulted` in `1` tick with no marshalling delay or reply writes.
* **Clocked iteration:** `runOracleWith` is defined by `OracleComp.iterate`, inheriting additive
  clocked composition (`OracleComp.iterate_add`) and absorbing halted/faulted behavior.

## Main definitions

* `Cslib.WordRAM.OracleInstr`, `Cslib.WordRAM.OracleProgram`: base instructions plus explicit
  RAM-slice oracle queries.
* `Cslib.WordRAM.OracleCfg`: absorbing and marshalling machine configurations (`running`,
  `marshalling`, `halted`, `faulted`).
* `Cslib.WordRAM.OracleReplyValid`, `Cslib.WordRAM.finishOracleStep`: reply-validity contract and
  atomic-effect marshalling step.
* `Cslib.WordRAM.stepOracleWith`, `Cslib.WordRAM.runOracleWith`: shared 1-tick operational step
  and clocked run via `OracleComp.iterate`.
* `Cslib.WordRAM.runOracleWords`, `Cslib.WordRAM.runOracleCodec`, `Cslib.WordRAM.runOracle`:
  word-slice and `WordOracleComp` specializations.

## Main results

* `Cslib.WordRAM.runOracleWith_add`: additive clocked composition via `OracleComp.iterate_add`.
* `Cslib.WordRAM.runOracleWith_bounded_init`: word-boundedness invariant from fitting inputs.
* `Cslib.WordRAM.runOracleWith_eq_sample_runRand`: exact two-way embedding with `WordRAM.runRand`
  on oracle-free programs (`IsOracleFree`).
* `Cslib.WordRAM.exists_data_runOracleWith_eq_pure_halted_iff_executes`: exact two-way deterministic
  `Executes` / `Runs` embedding on `IsOracleFree` + `IsRandFree` programs.
-/

@[expose] public section

namespace Cslib.WordRAM

open Cslib.Probability

variable {B B' : Basis} {r : ℕ}

/-! ## Oracle instructions and programs -/

/-- Instruction set of an Oracle Word-RAM: a base `Instr B r` (deterministic or `rand`) or an
explicit slice-based external oracle query on `Op`. -/
inductive OracleInstr (B : Basis) (r : ℕ) (Op : Type*) where
  /-- Standard deterministic or randomized Word-RAM instruction. -/
  | base (i : Instr B r)
  /-- Query external oracle `op` with slice `mem[regs reqPtr .. + regs reqLen]`, write reply words
  starting at `mem[regs repPtr]` and store reply word count into `regs[repLenDst]`. -/
  | oracle (op : Op) (reqPtr reqLen repPtr repLenDst : Fin r)
  deriving DecidableEq

/-- An Oracle Word-RAM program is a list of oracle-extended instructions. -/
abbrev OracleProgram (B : Basis) (r : ℕ) (Op : Type*) := List (OracleInstr B r Op)

namespace OracleInstr

/-- Whether an instruction avoids external oracle calls. -/
def IsOracleFree {Op : Type*} : OracleInstr B r Op → Prop
  | .base _ => True
  | .oracle .. => False

instance {Op : Type*} (i : OracleInstr B r Op) : Decidable i.IsOracleFree :=
  match i with
  | .base _ => isTrue trivial
  | .oracle .. => isFalse id

/-- Whether an instruction avoids `Instr.rand`. -/
def IsRandFree {Op : Type*} : OracleInstr B r Op → Prop
  | .base i => i.IsRandFree
  | .oracle .. => True

instance {Op : Type*} (i : OracleInstr B r Op) : Decidable i.IsRandFree :=
  match i with
  | .base i => inferInstanceAs (Decidable i.IsRandFree)
  | .oracle .. => isTrue trivial

end OracleInstr

namespace OracleProgram

variable {Op : Type*}

/-- Lift a closed Word-RAM program into an oracle-extended program. -/
def ofProgram (p : Program B r) : OracleProgram B r Op :=
  p.map OracleInstr.base

/-- Extract the underlying base instructions (exact inverse of `ofProgram` when `IsOracleFree`). -/
def toProgram (p : OracleProgram B r Op) : Program B r :=
  p.filterMap fun
    | .base i => some i
    | .oracle .. => none

/-- Length-preserving base program erasing oracle instructions to `.jump 0`, keeping every
`.base` instruction at its exact program counter so `WordRAM.stepRand` executes it directly. -/
def toBaseProgram (p : OracleProgram B r Op) : Program B r :=
  p.map fun
    | .base i => i
    | .oracle .. => .jump 0

/-- A program is oracle-free when every instruction is a base instruction. -/
def IsOracleFree (p : OracleProgram B r Op) : Prop :=
  ∀ i ∈ p, i.IsOracleFree

instance (p : OracleProgram B r Op) : Decidable p.IsOracleFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsOracleFree))

/-- A program is `rand`-free when none of its base instructions is `Instr.rand`. -/
def IsRandFree (p : OracleProgram B r Op) : Prop :=
  ∀ i ∈ p, i.IsRandFree

instance (p : OracleProgram B r Op) : Decidable p.IsRandFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsRandFree))

@[simp]
theorem toBaseProgram_getElem?_base {p : OracleProgram B r Op} {k : ℕ} {i : Instr B r}
    (hp : p[k]? = some (.base i)) : p.toBaseProgram[k]? = some i := by
  simp [toBaseProgram, hp]

@[simp]
theorem toBaseProgram_ofProgram (p : Program B r) :
    (ofProgram (Op := Op) p).toBaseProgram = p := by
  simp [ofProgram, toBaseProgram, Function.comp_def]

@[simp]
theorem ofProgram_isOracleFree (p : Program B r) : (ofProgram (Op := Op) p).IsOracleFree := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  trivial

@[simp]
theorem ofProgram_getElem? (p : Program B r) (k : ℕ) :
    (ofProgram (Op := Op) p)[k]? = (p[k]?).map OracleInstr.base := by
  simp [ofProgram]

@[simp]
theorem toProgram_ofProgram (p : Program B r) : (ofProgram (Op := Op) p).toProgram = p := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [ofProgram, toProgram]

theorem ofProgram_toProgram_of_isOracleFree {p : OracleProgram B r Op} (hp : p.IsOracleFree) :
    ofProgram p.toProgram = p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.IsOracleFree := hp x (List.mem_cons_self ..)
    have hxs : IsOracleFree xs := fun y hy => hp y (List.mem_cons_of_mem x hy)
    cases x with
    | base i =>
      change OracleInstr.base i :: ofProgram (toProgram xs) = OracleInstr.base i :: xs
      exact congrArg (OracleInstr.base i :: ·) (ih hxs)
    | oracle _ _ _ _ _ => cases hx

end OracleProgram

/-! ## Oracle machine configurations and single step -/

/-- Clocked configuration of an Oracle Word-RAM, including explicit busy marshalling states
charging `1` step per request/reply word transferred across the oracle interface. -/
inductive OracleCfg (r : ℕ) where
  /-- Active execution at machine state `s`. -/
  | running (s : State r)
  /-- Transferring oracle request/reply words before `next` becomes executable. -/
  | marshalling (remaining : ℕ) (next : State r)
  /-- Halted with scalar word `v` and final machine data `data`. -/
  | halted (v : ℕ) (data : Data r)
  /-- Faulted on an invalid base op, malformed/out-of-range reply, or out-of-bounds `pc`. -/
  | faulted

namespace OracleCfg

/-- Embed a randomized configuration into `OracleCfg`. -/
def ofRandCfg : RandCfg r → OracleCfg r
  | .running s => .running s
  | .halted v d => .halted v d
  | .faulted => .faulted

theorem ofRandCfg_injective : Function.Injective (ofRandCfg (r := r)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofRandCfg]

@[simp]
theorem ofRandCfg_eq_halted_iff {cfg : RandCfg r} {v : ℕ} {d : Data r} :
    ofRandCfg cfg = .halted v d ↔ cfg = .halted v d := by
  cases cfg <;> simp [ofRandCfg]

/-- Lift a deterministic `Outcome` from pre-step data `x`. -/
def ofOutcome (x : Data r) (o : Outcome r) : OracleCfg r :=
  ofRandCfg (RandCfg.ofOutcome x o)

/-- Scalar return value when halted (`none` while running, marshalling, or faulted). -/
def result? : OracleCfg r → Option ℕ
  | .halted v _ => some v
  | _ => none

@[simp]
theorem result?_halted (v : ℕ) (d : Data r) : (OracleCfg.halted v d).result? = some v := rfl

theorem eq_halted_of_result?_eq_some {cfg : OracleCfg r} {v : ℕ} (h : cfg.result? = some v) :
    ∃ d, cfg = .halted v d := by
  cases cfg with
  | halted v' d => simp only [result?, Option.some.injEq] at h; exact ⟨d, h ▸ rfl⟩
  | running _ | marshalling _ _ | faulted => simp [result?] at h

/-- Word-boundedness lifted to oracle configurations. -/
def Bounded (w : ℕ) : OracleCfg r → Prop
  | .running s => s.data.Bounded w
  | .marshalling _ s => s.data.Bounded w
  | .halted v d => Fits w v ∧ d.Bounded w
  | .faulted => True

theorem Bounded.ofRandCfg {w : ℕ} {cfg : RandCfg r} (h : cfg.Bounded w) :
    (ofRandCfg cfg).Bounded w := by
  cases cfg <;> exact h

end OracleCfg

/-- Validity condition for an oracle reply written at `s.data.regs repPtr`: the length word fits,
every reply word fits, and the written slice lies within the `w`-bit address space. -/
def OracleReplyValid (w : ℕ) (s : State r) (repPtr : Fin r) (rep : List ℕ) : Prop :=
  Fits w rep.length ∧ (∀ v ∈ rep, Fits w v) ∧ SliceInBounds w (s.data.regs repPtr) rep.length

instance (w : ℕ) (s : State r) (repPtr : Fin r) (rep : List ℕ) :
    Decidable (OracleReplyValid w s repPtr rep) :=
  inferInstanceAs (Decidable
    (Fits w rep.length ∧ (∀ v ∈ rep, Fits w v) ∧ SliceInBounds w (s.data.regs repPtr) rep.length))

/-- Atomic-effect completion of an oracle call after receiving an optional decoded reply slice:
faults immediately on `none`, out-of-range reply length, any non-`w`-bit reply word, or reply slice
overflow (`¬ OracleReplyValid`); otherwise writes the reply slice and length atomically in this
tick `1` and spends `reqLen + rep.length` remaining idle `.marshalling` ticks (`.running s'` if `0`,
or `.marshalling (reqLen + rep.length - 1) s'`), for `1 + reqLen + rep.length` ticks total. -/
def finishOracleStep (w : ℕ) (s : State r) (reqLen : ℕ) (repPtr repLenDst : Fin r)
    (rep? : Option (List ℕ)) : OracleCfg r :=
  match rep? with
  | none => .faulted
  | some rep =>
    if _h : OracleReplyValid w s repPtr rep then
      let data' := (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length
      let s' : State r := ⟨s.pc + 1, data'⟩
      let delay := reqLen + rep.length
      if delay = 0 then .running s' else .marshalling (delay - 1) s'
    else .faulted

theorem finishOracleStep_bounded {w : ℕ} {s : State r} (hs : s.data.Bounded w)
    (reqLen : ℕ) (repPtr repLenDst : Fin r) (rep? : Option (List ℕ)) :
    (finishOracleStep w s reqLen repPtr repLenDst rep?).Bounded w := by
  cases rep? with
  | none => trivial
  | some rep =>
    simp only [finishOracleStep]
    split_ifs with hfit _
    · exact (hs.writeSlice _ hfit.2.1).set hfit.1
    · exact (hs.writeSlice _ hfit.2.1).set hfit.1
    · trivial

/-- Word-slice oracle computation monad (raw `List ℕ` word payloads). -/
abbrev WordRAMOracleComp (Op α : Type) :=
  ProbOracleComp (fun _ : Op × List ℕ => List ℕ) α

/-- Query helper for direct word-slice channels (`WordRAMOracleComp`). -/
def queryWordSlice {Op : Type} (op : Op) (req : List ℕ) :
    WordRAMOracleComp Op (Option (List ℕ)) :=
  some <$> ProbOracleComp.query (op, req)

/-- Query helper translating RAM word slices via `WordOracleCodec` into `WordOracleComp`. -/
def queryWithCodec {Op : Type} (codec : WordOracleCodec) (op : Op) (req : List ℕ) :
    WordOracleComp Op (Option (List ℕ)) :=
  codec.decodeRep <$> ProbOracleComp.query (op, codec.encodeReq req)

/-- Single 1-tick step of an Oracle Word-RAM parameterized by a query evaluator `doQuery`. Base
instructions delegate to `WordRAM.stepRand` on `p.toBaseProgram`; out-of-bounds request slices fault
immediately without issuing a query. -/
def stepOracleWith {Op Query : Type} {spec : Query → Type}
    (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) :
    OracleCfg r → ProbOracleComp spec (OracleCfg r)
  | .halted v d => pure (.halted v d)
  | .faulted => pure .faulted
  | .marshalling 0 next => pure (.running next)
  | .marshalling (k + 1) next => pure (.marshalling k next)
  | .running s =>
    match p[s.pc]? with
    | none => pure .faulted
    | some (.base _) => do
      let rcfg ← ProbOracleComp.sample (stepRand w p.toBaseProgram (.running s))
      pure (OracleCfg.ofRandCfg rcfg)
    | some (.oracle op reqPtr reqLen repPtr repLenDst) =>
      if _hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen) then do
        let reqWords := readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)
        let rep? ← doQuery op reqWords
        pure (finishOracleStep w s reqWords.length repPtr repLenDst rep?)
      else
        pure .faulted

/-- Clocked `T`-step execution parameterized by `doQuery`, defined via `OracleComp.iterate`.
Marked `@[irreducible]` downstream; rewrite using `runOracleWith_zero`, `runOracleWith_succ`,
`runOracleWith_add`, and `runOracleWith_eq_iterate`. -/
def runOracleWith {Op Query : Type} {spec : Query → Type}
    (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ)))
    (T : ℕ) (cfg : OracleCfg r) : ProbOracleComp spec (OracleCfg r) :=
  OracleComp.iterate T (stepOracleWith w p doQuery) cfg

section RunOracleWith

variable {Op Query : Type} {spec : Query → Type}
  {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}

theorem runOracleWith_eq_iterate (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery T cfg = OracleComp.iterate T (stepOracleWith w p doQuery) cfg :=
  rfl

@[simp]
theorem runOracleWith_zero (w : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    runOracleWith w p doQuery 0 cfg = pure cfg := rfl

theorem runOracleWith_succ (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery (T + 1) cfg = (do
      let cfg' ← stepOracleWith w p doQuery cfg
      runOracleWith w p doQuery T cfg') :=
  OracleComp.iterate_succ_bind T (stepOracleWith w p doQuery) cfg

@[simp]
theorem stepOracleWith_halted (w : ℕ) (p : OracleProgram B r Op) (v : ℕ) (d : Data r) :
    stepOracleWith w p doQuery (.halted v d) = pure (.halted v d) := rfl

@[simp]
theorem stepOracleWith_faulted (w : ℕ) (p : OracleProgram B r Op) :
    stepOracleWith w p doQuery .faulted = pure .faulted := rfl

@[simp]
theorem stepOracleWith_marshalling_zero (w : ℕ) (p : OracleProgram B r Op) (next : State r) :
    stepOracleWith w p doQuery (.marshalling 0 next) = pure (.running next) := rfl

@[simp]
theorem stepOracleWith_marshalling_succ (w : ℕ) (p : OracleProgram B r Op) (k : ℕ)
    (next : State r) :
    stepOracleWith w p doQuery (.marshalling (k + 1) next) = pure (.marshalling k next) := rfl

@[simp]
theorem runOracleWith_halted (w : ℕ) (p : OracleProgram B r Op) (T v : ℕ) (d : Data r) :
    runOracleWith w p doQuery T (.halted v d) = pure (.halted v d) :=
  OracleComp.iterate_eq_pure T (stepOracleWith w p doQuery) (.halted v d) rfl

@[simp]
theorem runOracleWith_faulted (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) :
    runOracleWith w p doQuery T .faulted = pure .faulted :=
  OracleComp.iterate_eq_pure T (stepOracleWith w p doQuery) .faulted rfl

theorem runOracleWith_marshalling (w : ℕ) (p : OracleProgram B r Op) (k : ℕ) (next : State r) :
    runOracleWith w p doQuery (k + 1) (.marshalling k next) = pure (.running next) := by
  induction k with
  | zero => simp [runOracleWith_succ]
  | succ k ih =>
    rw [runOracleWith_succ, stepOracleWith_marshalling_succ, pure_bind, ih]

theorem runOracleWith_finishOracleStep {w : ℕ} {p : OracleProgram B r Op} {s : State r}
    {reqLen : ℕ} {repPtr repLenDst : Fin r} {rep : List ℕ}
    (hval : OracleReplyValid w s repPtr rep) :
    runOracleWith w p doQuery (reqLen + rep.length)
        (finishOracleStep w s reqLen repPtr repLenDst (some rep)) =
      pure (.running ⟨s.pc + 1,
        (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length⟩) := by
  cases hdelay : reqLen + rep.length with
  | zero => simp [finishOracleStep, hval, hdelay]
  | succ k =>
    simp only [finishOracleStep, hval, hdelay, ↓reduceDIte]
    exact runOracleWith_marshalling w p k _

theorem stepOracleWith_op {w : ℕ} {p : OracleProgram B r Op} {s : State r} {o : WordRAM.Op B r}
    {x : Data r} (hp : p[s.pc]? = some (.base (.op o))) (ho : o.eval w s.data = some x) :
    stepOracleWith w p doQuery (.running s) = pure (.running ⟨s.pc + 1, x⟩) := by
  simp [stepOracleWith, hp, stepRand_op (OracleProgram.toBaseProgram_getElem?_base hp) ho,
    OracleCfg.ofRandCfg]

theorem stepOracleWith_jump {w : ℕ} {p : OracleProgram B r Op} {s : State r} {t : ℕ}
    (hp : p[s.pc]? = some (.base (.jump t))) :
    stepOracleWith w p doQuery (.running s) = pure (.running ⟨t, s.data⟩) := by
  simp [stepOracleWith, hp, stepRand_jump (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_branch {w : ℕ} {p : OracleProgram B r Op} {s : State r}
    {c : Cond r} {t : ℕ} (hp : p[s.pc]? = some (.base (.branch c t))) :
    stepOracleWith w p doQuery (.running s) =
      pure (.running ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩) := by
  simp [stepOracleWith, hp, stepRand_branch (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_halt {w : ℕ} {p : OracleProgram B r Op} {s : State r} {i : Fin r}
    (hp : p[s.pc]? = some (.base (.halt i))) :
    stepOracleWith w p doQuery (.running s) = pure (.halted (s.data.regs i) s.data) := by
  simp [stepOracleWith, hp, stepRand_halt (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_oracle {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)) :
    stepOracleWith w p doQuery (.running s) = (do
      let reqWords := readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)
      let rep? ← doQuery op reqWords
      pure (finishOracleStep w s reqWords.length repPtr repLenDst rep?)) := by
  simp [stepOracleWith, hp, hreq]

theorem runOracleWith_oracle {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r} {rep : List ℕ}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen))
    (hrep : doQuery op (readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)) =
      pure (some rep))
    (hval : OracleReplyValid w s repPtr rep) :
    runOracleWith w p doQuery
        (1 + (readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)).length + rep.length)
        (.running s) =
      pure (.running ⟨s.pc + 1,
        (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length⟩) := by
  rw [Nat.add_assoc, Nat.add_comm 1 _, runOracleWith_succ, stepOracleWith_oracle hp hreq]
  dsimp only
  rw [hrep, pure_bind, pure_bind]
  exact runOracleWith_finishOracleStep hval

theorem stepOracleWith_oracle_overflow {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : ¬ SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)) :
    stepOracleWith w p doQuery (.running s) = pure .faulted := by
  simp [stepOracleWith, hp, hreq]

theorem runOracleWith_add (w : ℕ) (p : OracleProgram B r Op) (T₁ T₂ : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery (T₁ + T₂) cfg = (do
      let cfg' ← runOracleWith w p doQuery T₁ cfg
      runOracleWith w p doQuery T₂ cfg') :=
  OracleComp.iterate_add T₁ T₂ (stepOracleWith w p doQuery) cfg

theorem stepOracleWith_bounded {w : ℕ} {p : OracleProgram B r Op} {cfg cfg' : OracleCfg r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (stepOracleWith w p doQuery cfg).support) :
    cfg'.Bounded w := by
  cases cfg with
  | halted _ _ | faulted | marshalling k _ =>
    first
    | exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
    | (cases k <;> exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg)
  | running s =>
    cases hpc : p[s.pc]? with
    | none =>
      simp only [stepOracleWith, hpc] at hmem
      exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial
    | some instr =>
      cases instr with
      | base _ =>
        simp only [stepOracleWith, hpc, OracleComp.mem_supportWith_bind_iff] at hmem
        obtain ⟨rcfg, hrcfg, heq⟩ := hmem
        change rcfg ∈ (ProbOracleComp.sample (stepRand w p.toBaseProgram (.running s))).support
          at hrcfg
        rw [ProbOracleComp.support_sample, ProbComp.support_eval] at hrcfg
        exact (OracleComp.eq_of_mem_supportWith_pure heq) ▸
          OracleCfg.Bounded.ofRandCfg (stepRand_bounded (cfg := .running s) hcfg hrcfg)
      | oracle op reqPtr reqLen repPtr repLenDst =>
        by_cases hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)
        · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte,
            OracleComp.mem_supportWith_bind_iff] at hmem
          obtain ⟨rep?, _, heq⟩ := hmem
          exact (OracleComp.eq_of_mem_supportWith_pure heq).symm ▸
            finishOracleStep_bounded hcfg _ repPtr repLenDst rep?
        · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte] at hmem
          exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial

theorem runOracleWith_bounded {w T : ℕ} {p : OracleProgram B r Op} {cfg cfg' : OracleCfg r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (runOracleWith w p doQuery T cfg).support) :
    cfg'.Bounded w :=
  OracleComp.iterate_invariant (possible := fun _ => Set.univ)
    (fun _ s => s.Bounded w) hcfg (fun _ _ _ hs _ hstep => stepOracleWith_bounded hs hstep)
    cfg' hmem

theorem runOracleWith_bounded_init {w T : ℕ} {p : OracleProgram B r Op} {input : List ℕ}
    {cfg : OracleCfg r} (hi : InputFits w input)
    (hmem : cfg ∈ (runOracleWith w p doQuery T (.running (.init input))).support) :
    cfg.Bounded w :=
  runOracleWith_bounded (cfg := .running (.init input)) (Data.Bounded.init hi) hmem

end RunOracleWith

/-! ## Word-slice and `WordOracleComp` specializations -/

section Specializations

variable {Op : Type}

/-- Single step over direct `List ℕ` word-slice oracle channels. -/
def stepOracleWords (w : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    WordRAMOracleComp Op (OracleCfg r) :=
  stepOracleWith w p queryWordSlice cfg

/-- Clocked `T`-step run over direct `List ℕ` word-slice oracle channels. -/
def runOracleWords (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    WordRAMOracleComp Op (OracleCfg r) :=
  runOracleWith w p queryWordSlice T cfg

/-- Joint `(config, externalState)` distribution for `runOracleWords`. -/
noncomputable def evalOracleWords {State : Type} (w : ℕ) (p : OracleProgram B r Op) (T : ℕ)
    (s : State) (oracle : Op × List ℕ → StateT State PMF (List ℕ)) (input : List ℕ) :
    PMF (OracleCfg r × State) :=
  ProbOracleComp.runWith oracle (runOracleWords w p T (.running (.init input))) s

/-- Single step over `WordOracleComp` using a `WordOracleCodec`. -/
def stepOracleCodec (w : ℕ) (p : OracleProgram B r Op) (codec : WordOracleCodec)
    (cfg : OracleCfg r) : WordOracleComp Op (OracleCfg r) :=
  stepOracleWith w p (queryWithCodec codec) cfg

/-- Clocked `T`-step run over `WordOracleComp` using a `WordOracleCodec`. -/
def runOracleCodec (w : ℕ) (p : OracleProgram B r Op) (codec : WordOracleCodec) (T : ℕ)
    (cfg : OracleCfg r) : WordOracleComp Op (OracleCfg r) :=
  runOracleWith w p (queryWithCodec codec) T cfg

/-- Canonical `WordOracleComp` single step using `WordOracleCodec.packed w`. -/
def stepOracle (w : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    WordOracleComp Op (OracleCfg r) :=
  stepOracleCodec w p (.packed w) cfg

/-- Canonical `WordOracleComp` clocked run using `WordOracleCodec.packed w`. -/
def runOracle (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    WordOracleComp Op (OracleCfg r) :=
  runOracleCodec w p (.packed w) T cfg

/-- Joint `(config, externalState)` distribution for canonical `runOracle`. -/
noncomputable def evalOracle {State : Type} (w : ℕ) (p : OracleProgram B r Op) (T : ℕ)
    (s : State) (oracle : Op × List Bool → StateT State PMF (List Bool)) (input : List ℕ) :
    PMF (OracleCfg r × State) :=
  ProbOracleComp.runWith oracle (runOracle w p T (.running (.init input))) s

end Specializations

/-! ## Exact two-way embedding with `WordRAM.runRand` and deterministic `WordRAM.Executes` -/

section Embedding

variable {Op Query : Type} {spec : Query → Type}
  {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}

theorem stepOracleWith_ofProgram (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    stepOracleWith w (OracleProgram.ofProgram p) doQuery (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (stepRand w p cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  cases cfg with
  | halted v d => simp [OracleCfg.ofRandCfg, stepRand_halted]
  | faulted => simp [OracleCfg.ofRandCfg, stepRand_faulted]
  | running s =>
    cases hpc : p[s.pc]? with
    | none =>
      simp [OracleCfg.ofRandCfg, stepOracleWith, hpc, stepRand_none hpc]
    | some _ =>
      simp [OracleCfg.ofRandCfg, stepOracleWith, hpc]

theorem runOracleWith_ofProgram (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r) :
    runOracleWith w (OracleProgram.ofProgram p) doQuery T (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (runRand w p T cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  induction T generalizing cfg with
  | zero => simp [runOracleWith_zero, runRand_zero]
  | succ T ih =>
    rw [runOracleWith_succ, stepOracleWith_ofProgram, runRand_succ, ProbOracleComp.sample_bind,
      bind_assoc, bind_assoc]
    refine congrArg (ProbOracleComp.sample (stepRand w p cfg) >>= ·) (funext fun rcfg => ?_)
    rw [pure_bind, ih rcfg]

/-- **Two-way randomized embedding.** Every oracle-free `OracleProgram` (`IsOracleFree`) agrees
step-for-step with `WordRAM.runRand` on its extracted base program `p.toProgram`. -/
theorem runOracleWith_eq_sample_runRand {w T : ℕ} {p : OracleProgram B r Op}
    (hp : p.IsOracleFree) (cfg : RandCfg r) :
    runOracleWith w p doQuery T (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (runRand w p.toProgram T cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  conv_lhs => rw [← OracleProgram.ofProgram_toProgram_of_isOracleFree hp]
  exact runOracleWith_ofProgram w p.toProgram T cfg

theorem runOracle_eq_sample_runRand {Op : Type} {w T : ℕ} {p : OracleProgram B r Op}
    (hp : p.IsOracleFree) (cfg : RandCfg r) :
    runOracle w p T (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (runRand w p.toProgram T cfg)
      pure (OracleCfg.ofRandCfg rcfg)) :=
  runOracleWith_eq_sample_runRand hp cfg

private theorem pure_eq_bind_sample_iff {α β : Type} {f : α → β} (hf : Function.Injective f)
    {m : ProbComp α} {a : α} :
    (ProbOracleComp.sample (spec := spec) m >>= fun x => pure (f x)) = pure (f a) ↔
      m = pure a := by
  constructor
  · intro h
    induction m using OracleComp.induction with
    | pure x =>
      simp only [ProbOracleComp.sample_pure, pure_bind] at h
      have hmem : f x ∈ (pure (f a) : ProbOracleComp spec β).support := by rw [← h]; simp
      exact congrArg pure (hf (OracleComp.eq_of_mem_supportWith_pure hmem))
    | query_bind q cont _ =>
      exfalso
      have h0 : OracleComp.IsCostBounded (fun _ : ℕ ⊕ Query => 1)
          (ProbOracleComp.sample (spec := spec) (PFunctor.FreeM.bind (OracleComp.query q) cont) >>=
            fun x => pure (f x)) 0 :=
        h.symm ▸ OracleComp.IsCostBounded.pure (f a) 0
      rw [ProbOracleComp.sample, OracleComp.substitute_bind, OracleComp.substitute_query,
        PFunctor.FreeM.bind_eq_bind, bind_assoc, OracleComp.query] at h0
      have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
      omega
  · rintro rfl; simp

/-- **Two-way deterministic state-and-memory embedding.** On an oracle-free, `rand`-free
`OracleProgram`, clocked execution halts cleanly with `(v, d)` iff deterministic `Runs` + `halt`
reaches `d` and outputs `v` in `≤ T` steps. -/
theorem runOracleWith_eq_pure_halted_iff {w T : ℕ} {p : OracleProgram B r Op}
    (ho : p.IsOracleFree) (hr : p.IsRandFree) {s : State r} {v : ℕ} {d : Data r} :
    runOracleWith w p doQuery T (.running s) = pure (OracleCfg.halted v d) ↔
      ∃ t m, m + 1 ≤ T ∧ Runs w p.toProgram s t m ∧ step w p.toProgram t = .halt v ∧
        t.data = d := by
  have hr' : p.toProgram.IsRandFree := by
    rw [← OracleProgram.ofProgram_toProgram_of_isOracleFree ho] at hr
    intro i hi
    exact hr (.base i) (by simp [OracleProgram.ofProgram, hi])
  change runOracleWith w p doQuery T (.ofRandCfg (.running s)) =
      pure (OracleCfg.ofRandCfg (.halted v d)) ↔ _
  rw [runOracleWith_eq_sample_runRand ho (.running s),
    pure_eq_bind_sample_iff OracleCfg.ofRandCfg_injective]
  exact runRand_eq_pure_halted_iff_of_isRandFree hr'

/-- **Two-way scalar deterministic embedding** matching `WordRAM.Executes`. -/
theorem exists_data_runOracleWith_eq_pure_halted_iff_executes {w T : ℕ}
    {p : OracleProgram B r Op} (ho : p.IsOracleFree) (hr : p.IsRandFree) {s : State r} {v : ℕ} :
    (∃ d, runOracleWith w p doQuery T (.running s) = pure (OracleCfg.halted v d)) ↔
      ∃ n ≤ T, Executes w p.toProgram s v n := by
  simp only [runOracleWith_eq_pure_halted_iff ho hr]
  constructor
  · rintro ⟨d, t, m, hmT, hrun, hhalt, rfl⟩
    exact ⟨m + 1, hmT, t, m, hrun, hhalt, rfl⟩
  · rintro ⟨n, hnT, t, m, hrun, hhalt, rfl⟩
    exact ⟨t.data, t, m, hnT, hrun, hhalt, rfl⟩

end Embedding

attribute [irreducible] runOracleWith

end Cslib.WordRAM
