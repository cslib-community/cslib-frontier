/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Oracle.Defs
public import CslibFrontier.Computability.WordRAM.Footprint
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Oracle Word-RAM resource bounds and realization contracts

Defines non-collapsed componentwise concrete Word-RAM budgets (`WordRAMBudget`), fault-freedom and
intrinsic halting invariants (`OracleFaultFree`, `OracleHaltsWithin`), accessed-cell workspace
tracing (`runOracleTraceWith`, `OracleWorkspace`, `OracleAddrBounded`), per-operation and total
query/request-length bounds (`QueriesBounded`), and the semantic realization predicates
`ComputesOracleWordRAMOn`, `ComputesOracleWordsWordRAMOn`, and `ComputesOracleWordRAM`.

## Main definitions

* `Cslib.WordRAM.WordRAMBudget`, `Cslib.WordRAM.WordRAMBudget.Fits`: componentwise resource budget
  tracking time, code size, workspace, total/per-op query counts, and max request length.
* `Cslib.WordRAM.OracleFaultFree`, `Cslib.WordRAM.OracleHaltsWithin`: safety and clean halting.
* `Cslib.WordRAM.runOracleTraceWith`, `Cslib.WordRAM.OracleWorkspace`: distinct-cell workspace.
* `Cslib.WordRAM.QueriesBounded`: total, per-operation, and request-length query bounds.
* `Cslib.WordRAM.ComputesOracleWordRAMOn`, `Cslib.WordRAM.ComputesOracleWordRAM`: uniform
  Oracle Word-RAM realization matching joint `(output, externalState)` semantics.

## Main results

* `Cslib.WordRAM.runOracleWords_isQueryBounded`, `Cslib.WordRAM.runOracleCodec_isQueryBounded`:
  every `T`-step machine execution issues at most `T` oracle calls.
* `Cslib.WordRAM.ComputesOracleWordRAMOn.mono`, `.congr`, `.query_bounds`, `.isQueryBounded`:
  unconditional budget weakening, joint-law congruence, and structural query extraction.
* `Cslib.WordRAM.computesOracleWordRAMOn_of_oracleFree`: deterministic Word-RAM programs lift with
  zero oracle queries.
-/

@[expose] public section

namespace Cslib.WordRAM

open Cslib.Probability

variable {B : Basis} {r : ℕ}

/-! ## Componentwise concrete Word-RAM budgets -/

/-- Componentwise concrete resource budget for an Oracle Word-RAM adversary or algorithm over
operation signature `Op`. Each coordinate is compared independently by `WordRAMBudget.Fits`. -/
structure WordRAMBudget (Op : Type*) where
  /-- Worst-case step clock, charging `1` per base step and `1 + reqLen + repLen` per query. -/
  time : ℕ
  /-- Static instruction count (`p.length`). -/
  codeSize : ℕ
  /-- Distinct memory cells accessed during execution. -/
  workspace : ℕ
  /-- Maximum total number of external oracle queries across all operations. -/
  totalQueries : ℕ
  /-- Per-operation external query count budget. -/
  queries : Op → ℕ
  /-- Per-operation maximum request length budget. -/
  maxReqLen : Op → ℕ

namespace WordRAMBudget

variable {Op : Type*}

/-- Componentwise budget inclusion (`used ≤ budget` on every resource coordinate independently). -/
def Fits (used budget : WordRAMBudget Op) : Prop :=
  used.time ≤ budget.time ∧
    used.codeSize ≤ budget.codeSize ∧
    used.workspace ≤ budget.workspace ∧
    used.totalQueries ≤ budget.totalQueries ∧
    (∀ op, used.queries op ≤ budget.queries op) ∧
    ∀ op, used.maxReqLen op ≤ budget.maxReqLen op

theorem fits_refl (b : WordRAMBudget Op) : b.Fits b :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

theorem Fits.trans {a b c : WordRAMBudget Op} (hab : a.Fits b) (hbc : b.Fits c) : a.Fits c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.1.trans hbc.2.2.1,
    hab.2.2.2.1.trans hbc.2.2.2.1, fun op => (hab.2.2.2.2.1 op).trans (hbc.2.2.2.2.1 op),
    fun op => (hab.2.2.2.2.2 op).trans (hbc.2.2.2.2.2 op)⟩

end WordRAMBudget

/-! ## Code size, fault freedom, halting, and workspace tracing -/

section SafetyAndWorkspace

variable {Op Query : Type} {spec : Query → Type}
  {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}

/-- Static instruction count bound on an `OracleProgram`. -/
def OracleCodeSize (p : OracleProgram B r Op) (S : ℕ) : Prop :=
  p.length ≤ S

theorem OracleCodeSize.mono {p : OracleProgram B r Op} {S S' : ℕ} (h : OracleCodeSize p S)
    (hS : S ≤ S') : OracleCodeSize p S' :=
  h.trans hS

/-- Starting from `s`, clocked runs of `p` never reach `.faulted` at any horizon `T`. -/
def OracleFaultFree (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) (s : State r) : Prop :=
  ∀ T, OracleCfg.faulted ∉ (runOracleWith w p doQuery T (.running s)).support

/-- Every supported run of `p` from `s` halts cleanly in `.halted` within `T` ticks. -/
def OracleHaltsWithin (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) (s : State r)
    (T : ℕ) : Prop :=
  ∀ cfg ∈ (runOracleWith w p doQuery T (.running s)).support, ∃ v d, cfg = .halted v d

theorem runOracleWith_eq_of_haltsWithin {w T T' : ℕ} {p : OracleProgram B r Op} {s : State r}
    (h : OracleHaltsWithin w p doQuery s T) (hT : T ≤ T') :
    runOracleWith w p doQuery T' (.running s) = runOracleWith w p doQuery T (.running s) := by
  obtain ⟨k, rfl⟩ : ∃ k, T' = T + k := ⟨T' - T, by omega⟩
  rw [runOracleWith_add]
  refine (OracleComp.bind_congr_on_support fun cfg hmem => ?_).trans (bind_pure _)
  obtain ⟨v, d, rfl⟩ := h cfg hmem
  exact runOracleWith_halted w p k v d

theorem OracleHaltsWithin.mono {w T T' : ℕ} {p : OracleProgram B r Op} {s : State r}
    (h : OracleHaltsWithin w p doQuery s T) (hT : T ≤ T') :
    OracleHaltsWithin w p doQuery s T' :=
  fun cfg hmem => h cfg (runOracleWith_eq_of_haltsWithin h hT ▸ hmem)

theorem OracleHaltsWithin.faultFree {w T : ℕ} {p : OracleProgram B r Op} {s : State r}
    (h : OracleHaltsWithin w p doQuery s T) :
    OracleFaultFree w p doQuery s := by
  intro t hmem
  have hmem' : OracleCfg.faulted ∈ (runOracleWith w p doQuery (t + T) (.running s)).support := by
    rw [runOracleWith_add, OracleComp.mem_supportWith_bind_iff]
    exact ⟨OracleCfg.faulted, hmem, by simp⟩
  rcases h.mono (Nat.le_add_left T t) _ hmem' with ⟨_, _, ⟨⟩⟩

/-- Memory addresses accessed by a single `WordRAM.Op` (reads and writes). -/
def opAccesses (o : WordRAM.Op B r) (data : Data r) : Finset ℕ :=
  match o with
  | .load _ a => {data.regs a}
  | .store a _ => {data.regs a}
  | _ => ∅

theorem opAccesses_eq_probeReadsWrites (o : WordRAM.Op B r) (data : Data r) :
    opAccesses o data = Probe.reads (o.probes data) ∪ Probe.writes (o.probes data) := by
  cases o <;> simp [opAccesses, WordRAM.Op.probes, Probe.reads, Probe.writes]

/-- Memory addresses accessed by a single oracle instruction given optional decoded reply. -/
def oracleAccesses (s : State r) (reqPtr reqLen repPtr : Fin r) :
    Option (List ℕ) → Finset ℕ
  | none => Finset.Ico (s.data.regs reqPtr) (s.data.regs reqPtr + s.data.regs reqLen)
  | some rep =>
    Finset.Ico (s.data.regs reqPtr) (s.data.regs reqPtr + s.data.regs reqLen) ∪
      Finset.Ico (s.data.regs repPtr) (s.data.regs repPtr + rep.length)

/-- Trace-instrumented single step accumulating all accessed memory addresses. -/
def stepOracleTraceWith (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) :
    OracleCfg r × Finset ℕ → ProbOracleComp spec (OracleCfg r × Finset ℕ)
  | (.halted v d, acc) => pure (.halted v d, acc)
  | (.faulted, acc) => pure (.faulted, acc)
  | (.marshalling 0 next, acc) => pure (.running next, acc)
  | (.marshalling (k + 1) next, acc) => pure (.marshalling k next, acc)
  | (.running s, acc) =>
    match p[s.pc]? with
    | none => pure (.faulted, acc)
    | some (.base (.op o)) => do
      let rcfg ← ProbOracleComp.sample (stepBaseInstr w s (.op o))
      let acc' := match o.eval w s.data with
        | some _ => acc ∪ opAccesses o s.data
        | none => acc
      pure (OracleCfg.ofRandCfg rcfg, acc')
    | some (.base i) => do
      let rcfg ← ProbOracleComp.sample (stepBaseInstr w s i)
      pure (OracleCfg.ofRandCfg rcfg, acc)
    | some (.oracle op reqPtr reqLen repPtr repLenDst) => do
      let reqWords := readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)
      let rep? ← doQuery op reqWords
      let cfg' := finishOracleStep w s reqWords.length repPtr repLenDst rep?
      pure (cfg', acc ∪ oracleAccesses s reqPtr reqLen repPtr rep?)

/-- Clocked trace-instrumented execution tracking `(config, accessedCells)`. -/
def runOracleTraceWith (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) :
    ℕ → OracleCfg r × Finset ℕ → ProbOracleComp spec (OracleCfg r × Finset ℕ)
  | 0, st => pure st
  | T + 1, st => do
    let st' ← stepOracleTraceWith w p doQuery st
    runOracleTraceWith w p doQuery T st'

@[simp]
theorem runOracleTraceWith_zero (w : ℕ) (p : OracleProgram B r Op) (st : OracleCfg r × Finset ℕ) :
    runOracleTraceWith w p doQuery 0 st = pure st := rfl

theorem runOracleTraceWith_succ (w : ℕ) (p : OracleProgram B r Op) (T : ℕ)
    (st : OracleCfg r × Finset ℕ) :
    runOracleTraceWith w p doQuery (T + 1) st = (do
      let st' ← stepOracleTraceWith w p doQuery st
      runOracleTraceWith w p doQuery T st') := rfl

@[simp]
theorem runOracleTraceWith_halted (w : ℕ) (p : OracleProgram B r Op) (T v : ℕ) (d : Data r)
    (acc : Finset ℕ) :
    runOracleTraceWith w p doQuery T (.halted v d, acc) = pure (.halted v d, acc) := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [runOracleTraceWith_succ, stepOracleTraceWith, pure_bind, ih]

theorem runOracleTraceWith_add (w : ℕ) (p : OracleProgram B r Op) (T₁ T₂ : ℕ)
    (st : OracleCfg r × Finset ℕ) :
    runOracleTraceWith w p doQuery (T₁ + T₂) st = (do
      let st' ← runOracleTraceWith w p doQuery T₁ st
      runOracleTraceWith w p doQuery T₂ st') := by
  induction T₁ generalizing st with
  | zero => simp only [Nat.zero_add, runOracleTraceWith_zero, pure_bind]
  | succ T₁ ih =>
    rw [Nat.succ_add, runOracleTraceWith_succ, runOracleTraceWith_succ, bind_assoc]
    exact congrArg (stepOracleTraceWith w p doQuery st >>= ·) (funext ih)

theorem stepOracleTraceWith_fst (w : ℕ) (p : OracleProgram B r Op)
    (cfg : OracleCfg r) (acc : Finset ℕ) :
    (stepOracleTraceWith w p doQuery (cfg, acc) >>= fun st => pure st.1) =
      stepOracleWith w p doQuery cfg := by
  cases cfg with
  | halted v d | faulted => simp [stepOracleTraceWith, stepOracleWith]
  | marshalling k next => cases k <;> simp [stepOracleTraceWith, stepOracleWith]
  | running s =>
    cases hpc : p[s.pc]? with
    | none => simp [stepOracleTraceWith, stepOracleWith, hpc]
    | some instr =>
      cases instr with
      | base i =>
        cases i with
        | op o =>
          cases ho : o.eval w s.data <;> simp [stepOracleTraceWith, stepOracleWith, hpc, ho]
        | jump _ | branch _ _ | halt _ | rand _ _ =>
          simp [stepOracleTraceWith, stepOracleWith, hpc]
      | oracle op reqPtr reqLen repPtr repLenDst =>
        simp [stepOracleTraceWith, stepOracleWith, hpc]

theorem runOracleTraceWith_fst (w : ℕ) (p : OracleProgram B r Op) (T : ℕ)
    (cfg : OracleCfg r) (acc : Finset ℕ) :
    (runOracleTraceWith w p doQuery T (cfg, acc) >>= fun st => pure st.1) =
      runOracleWith w p doQuery T cfg := by
  induction T generalizing cfg acc with
  | zero => simp [runOracleTraceWith_zero, runOracleWith_zero]
  | succ T ih =>
    rw [runOracleTraceWith_succ, runOracleWith_succ, bind_assoc]
    conv_lhs =>
      arg 2; ext st
      rw [ih st.1 st.2]
    have hstep := stepOracleTraceWith_fst (doQuery := doQuery) w p cfg acc
    rw [← hstep, bind_assoc]
    simp

/-- Accessed-cell workspace bound: every `T`-step trace touches at most `W` distinct cells. -/
def OracleWorkspace (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) (s : State r)
    (T W : ℕ) : Prop :=
  ∀ cfg acc, (cfg, acc) ∈ (runOracleTraceWith w p doQuery T (.running s, ∅)).support →
    acc.card ≤ W

theorem OracleWorkspace.mono {w T W W' : ℕ} {p : OracleProgram B r Op} {s : State r}
    (h : OracleWorkspace w p doQuery s T W) (hW : W ≤ W') :
    OracleWorkspace w p doQuery s T W' :=
  fun cfg acc hmem => (h cfg acc hmem).trans hW

/-- Bounded address range invariant: every accessed memory cell satisfies `a < A`. -/
def OracleAddrBounded (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) (s : State r)
    (T A : ℕ) : Prop :=
  ∀ cfg acc, (cfg, acc) ∈ (runOracleTraceWith w p doQuery T (.running s, ∅)).support →
    ∀ a ∈ acc, a < A

theorem OracleAddrBounded.mono {w T A A' : ℕ} {p : OracleProgram B r Op} {s : State r}
    (h : OracleAddrBounded w p doQuery s T A) (hA : A ≤ A') :
    OracleAddrBounded w p doQuery s T A' :=
  fun cfg acc hmem a ha => (h cfg acc hmem a ha).trans_le hA

end SafetyAndWorkspace

/-! ## Per-operation query budgets and clock upper bounds -/

section QueryBudgets

variable {Op Req Rep α : Type} [DecidableEq Op]

/-- Joint external query budget on any oracle computation with `(Op × Req)` requests:
bounds total external queries, per-operation query counts, and per-operation request lengths. -/
def QueriesBounded (comp : ProbOracleComp (fun _ : Op × Req => Rep) α)
    (totalQ : ℕ) (queries maxReqLen : Op → ℕ) (reqLen : Req → ℕ) : Prop :=
  comp.IsQueryBounded totalQ ∧
    (∀ op, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (fun req => if req.1 = op then 1 else 0)) comp (queries op)) ∧
    comp.QueriesSatisfy fun req => reqLen req.2 ≤ maxReqLen req.1

theorem QueriesBounded.mono {comp : ProbOracleComp (fun _ : Op × Req => Rep) α}
    {totalQ totalQ' : ℕ} {queries queries' maxReqLen maxReqLen' : Op → ℕ} {reqLen : Req → ℕ}
    (h : QueriesBounded comp totalQ queries maxReqLen reqLen)
    (ht : totalQ ≤ totalQ') (hq : ∀ op, queries op ≤ queries' op)
    (hl : ∀ op, maxReqLen op ≤ maxReqLen' op) :
    QueriesBounded comp totalQ' queries' maxReqLen' reqLen :=
  ⟨h.1.mono ht, fun op => (h.2.1 op).mono (hq op),
    h.2.2.mono fun req hreq => hreq.trans (hl req.1)⟩

theorem QueriesBounded.of_runWith_eq [Nonempty Rep] {β : Type}
    {comp₁ : ProbOracleComp (fun _ : Op × Req => Rep) α}
    {comp₂ : ProbOracleComp (fun _ : Op × Req => Rep) β}
    {totalQ : ℕ} {queries maxReqLen : Op → ℕ} {reqLen : Req → ℕ}
    (h : QueriesBounded comp₁ totalQ queries maxReqLen reqLen)
    (heq : ∀ (State : Type) (oracle : Op × Req → StateT State PMF Rep) s,
      PMF.map Prod.snd (ProbOracleComp.runWith oracle comp₁ s) =
        PMF.map Prod.snd (ProbOracleComp.runWith oracle comp₂ s)) :
    QueriesBounded comp₂ totalQ queries maxReqLen reqLen := by
  classical
  have htr : ∀ (State : Type) (oracle : Op × Req → StateT State PMF Rep) (s s' : State)
      (res : β) (tr : OracleComp.Transcript (fun _ : Op × Req => Rep)),
      (res, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        comp₂ (s, [])).support →
      ∃ res₁ : α, (res₁, s', tr) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle) comp₁ (s, [])).support := by
    intro State oracle s s' res tr hmem
    have hmap : (s', tr) ∈ (PMF.map Prod.snd
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle) comp₂ (s, []))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(res, s', tr), hmem, rfl⟩
    rw [← heq (State × OracleComp.Transcript (fun _ : Op × Req => Rep))
      (OracleComp.withTranscript oracle) (s, []), PMF.mem_support_map_iff] at hmap
    obtain ⟨⟨res₁, s'', tr'⟩, hmem₁, heq₁⟩ := hmap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    exact ⟨res₁, hmem₁⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' res tr hm =>
      ?_
    obtain ⟨res₁, hm₁⟩ := htr State oracle s s' res tr hm
    exact h.1.length_transcript_le oracle hm₁
  · intro op
    refine ProbOracleComp.isCostBounded_of_transcript_cost_le fun State oracle s s' res tr hm =>
      ?_
    obtain ⟨res₁, hm₁⟩ := htr State oracle s s' res tr hm
    exact ProbOracleComp.transcript_cost_le (h.2.1 op) oracle hm₁
  · refine ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' res tr hm =>
      ?_
    obtain ⟨res₁, hm₁⟩ := htr State oracle s s' res tr hm
    exact h.2.2.forall_mem_transcript oracle hm₁

theorem QueriesBounded.map_iff {β : Type} (f : α → β)
    (comp : ProbOracleComp (fun _ : Op × Req => Rep) α)
    (totalQ : ℕ) (queries maxReqLen : Op → ℕ) (reqLen : Req → ℕ) :
    QueriesBounded (f <$> comp) totalQ queries maxReqLen reqLen ↔
      QueriesBounded comp totalQ queries maxReqLen reqLen := by
  simp [QueriesBounded, OracleComp.isCostBounded_map_iff, OracleComp.queriesSatisfy_map_iff]

end QueryBudgets

section ClockQueryBounds

variable {Op Query : Type} {spec : Query → Type}

private theorem stepOracleWith_isCostBounded_one {w : ℕ} {p : OracleProgram B r Op}
    {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    (hdq : ∀ op req, (doQuery op req).IsQueryBounded 1) (cfg : OracleCfg r) :
    (stepOracleWith w p doQuery cfg).IsQueryBounded 1 := by
  cases cfg with
  | halted _ _ | faulted => exact OracleComp.IsCostBounded.pure _ 1
  | marshalling k _ => cases k <;> exact OracleComp.IsCostBounded.pure _ 1
  | running s =>
    cases hpc : p[s.pc]? with
    | none => simp only [stepOracleWith, hpc]; exact OracleComp.IsCostBounded.pure _ 1
    | some instr =>
      cases instr with
      | base i =>
        simp only [stepOracleWith, hpc]
        exact OracleComp.IsCostBounded.mono
          ((ProbOracleComp.isCostBounded_sample (fun _ => 1) (stepBaseInstr w s i)).bind
            fun x => OracleComp.IsCostBounded.pure (OracleCfg.ofRandCfg x) 0) (by simp)
      | oracle op reqPtr reqLen repPtr repLenDst =>
        simp only [stepOracleWith, hpc]
        simpa using (hdq op (readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen))).bind
          fun rep? => OracleComp.IsCostBounded.pure
            (finishOracleStep w s (readSlice s.data (s.data.regs reqPtr)
              (s.data.regs reqLen)).length repPtr repLenDst rep?) 0

theorem runOracleWith_isQueryBounded {w T : ℕ} {p : OracleProgram B r Op}
    {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    (hdq : ∀ op req, (doQuery op req).IsQueryBounded 1) (cfg : OracleCfg r) :
    (runOracleWith w p doQuery T cfg).IsQueryBounded T := by
  induction T generalizing cfg with
  | zero => rw [runOracleWith_zero]; exact OracleComp.IsCostBounded.pure _ 0
  | succ T ih =>
    rw [runOracleWith_succ, Nat.add_comm T 1]
    exact (stepOracleWith_isCostBounded_one hdq cfg).bind ih

/-- Every `T`-step word-slice oracle execution issues at most `T` oracle calls on every path. -/
theorem runOracleWords_isQueryBounded (w T : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    (runOracleWords w p T cfg).IsQueryBounded T :=
  runOracleWith_isQueryBounded (fun op req =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) (op, req))) cfg

/-- Every `T`-step `WordOracleComp` execution issues at most `T` oracle calls on every path. -/
theorem runOracleCodec_isQueryBounded (w T : ℕ) (p : OracleProgram B r Op)
    (codec : WordOracleCodec) (cfg : OracleCfg r) :
    (runOracleCodec w p codec T cfg).IsQueryBounded T :=
  runOracleWith_isQueryBounded (fun op req =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) (op, codec.encodeReq req))) cfg

theorem runOracle_isQueryBounded (w T : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    (runOracle w p T cfg).IsQueryBounded T :=
  runOracleCodec_isQueryBounded w T p (.packed w) cfg

end ClockQueryBounds

/-! ## Word-RAM oracle realization contracts -/

/-- Valid stateful bitstring handler predicate: width `w > 0` and every supported reply bitstring
has length at most `maxRep` bits fitting in a `w`-bit length header (`1 + rep.length < 2 ^ w`). -/
def ValidBitHandler (w maxRep : ℕ) {Op State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) : Prop :=
  0 < w ∧ ∀ req s rep s', (rep, s') ∈ (oracle req s).support →
    rep.length ≤ maxRep ∧ Fits w (1 + rep.length)

/-- Valid stateful word-slice handler predicate: every supported reply has at most `maxRep` words,
each fitting `w` bits along with its length. -/
def ValidWordHandler (w maxRep : ℕ) {Op State : Type}
    (oracle : Op × List ℕ → StateT State PMF (List ℕ)) : Prop :=
  ∀ req s rep s', (rep, s') ∈ (oracle req s).support →
    rep.length ≤ maxRep ∧ Fits w rep.length ∧ ∀ v ∈ rep, Fits w v

/-- Uniform Oracle Word-RAM realization over `WordOracleComp`: one fixed `OracleProgram` realizes
the complete joint `(output, externalState)` law of `program a` across all `ValidBitHandler`
oracles at every admitted fitting `(a, w)`, within componentwise `budget a`. -/
def ComputesOracleWordRAMOn (B : Basis) {Op α β : Type} [DecidableEq Op]
    (encode : ℕ → α → List ℕ) (output : β ↪ ℕ) (allowed : α → ℕ → Prop)
    (replyBound : α → ℕ) (budget : α → WordRAMBudget Op)
    (program : α → WordOracleComp Op β) : Prop :=
  Finite Op ∧
    (∀ a, QueriesBounded (program a) (budget a).totalQueries (budget a).queries
      (budget a).maxReqLen List.length) ∧
    ∃ (r : ℕ) (p : OracleProgram B r Op),
      (∀ a, p.length ≤ (budget a).codeSize) ∧
      ∀ a w, allowed a w → InputFits w (encode w a) →
        0 < w ∧
        ∀ (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State),
          ValidBitHandler w (replyBound a) oracle →
            ProbOracleComp.runWith oracle ((Option.some ∘ output) <$> program a) s =
              ProbOracleComp.runWith oracle
                (OracleCfg.result? <$> runOracle w p (budget a).time
                  (.running (.init (encode w a)))) s ∧
            ∀ cfg acc s',
              ((cfg, acc), s') ∈ (ProbOracleComp.runWith oracle
                (runOracleTraceWith w p (queryWithCodec (.packed w)) (budget a).time
                  (.running (.init (encode w a)), ∅)) s).support →
                acc.card ≤ (budget a).workspace

/-- Native word-slice realization contract (`WordRAMOracleComp Op`) without bit-packing overhead. -/
def ComputesOracleWordsWordRAMOn (B : Basis) {Op α β : Type} [DecidableEq Op]
    (encode : ℕ → α → List ℕ) (output : β ↪ ℕ) (allowed : α → ℕ → Prop)
    (replyBound : α → ℕ) (budget : α → WordRAMBudget Op)
    (program : α → WordRAMOracleComp Op β) : Prop :=
  Finite Op ∧
    (∀ a, QueriesBounded (program a) (budget a).totalQueries (budget a).queries
      (budget a).maxReqLen List.length) ∧
    ∃ (r : ℕ) (p : OracleProgram B r Op),
      (∀ a, p.length ≤ (budget a).codeSize) ∧
      ∀ a w, allowed a w → InputFits w (encode w a) →
        ∀ (State : Type) (oracle : Op × List ℕ → StateT State PMF (List ℕ)) (s : State),
          ValidWordHandler w (replyBound a) oracle →
            ProbOracleComp.runWith oracle ((Option.some ∘ output) <$> program a) s =
              ProbOracleComp.runWith oracle
                (OracleCfg.result? <$> runOracleWords w p (budget a).time
                  (.running (.init (encode w a)))) s ∧
            ∀ cfg acc s',
              ((cfg, acc), s') ∈ (ProbOracleComp.runWith oracle
                (runOracleTraceWith w p queryWordSlice (budget a).time
                  (.running (.init (encode w a)), ∅)) s).support →
                acc.card ≤ (budget a).workspace

/-- Parameterized Oracle Word-RAM realization on a security parameter `n` and auxiliary bitstring
input encoded as `0`/`1` words after `n` (with logarithmic admission when desired). -/
def ComputesOracleWordRAM (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop)
    (replyBound : ℕ → ℕ → ℕ) (budget : ℕ → ℕ → WordRAMBudget Op)
    (program : ℕ → List Bool → WordOracleComp Op β) : Prop :=
  ComputesOracleWordRAMOn B
    (fun _ input => input.1 :: input.2.map Bool.toNat) output allowed
    (fun input => replyBound input.1 input.2.length)
    (fun input => budget input.1 input.2.length)
    (fun input => program input.1 input.2)

private theorem mem_support_of_runWith_result? {Query State α : Type} {spec : Query → Type}
    {comp : ProbOracleComp spec (OracleCfg r)} {prog : ProbOracleComp spec α}
    {f : α → ℕ} {oracle : (q : Query) → StateT State PMF (spec q)} {s : State}
    (hlaw : ProbOracleComp.runWith oracle ((Option.some ∘ f) <$> prog) s =
      ProbOracleComp.runWith oracle (OracleCfg.result? <$> comp) s)
    {cfg : OracleCfg r} {s' : State}
    (hmem : (cfg, s') ∈ (ProbOracleComp.runWith oracle comp s).support) :
    ∃ v d, cfg = .halted v d := by
  have hmap : (cfg.result?, s') ∈
      (ProbOracleComp.runWith oracle (OracleCfg.result? <$> comp) s).support := by
    rw [ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(cfg, s'), hmem, rfl⟩
  rw [← hlaw, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hmap
  obtain ⟨⟨a, _⟩, _, heq⟩ := hmap
  have hres : cfg.result? = some (f a) := congrArg Prod.fst heq.symm
  obtain ⟨d, hd⟩ := OracleCfg.eq_halted_of_result?_eq_some hres
  exact ⟨f a, d, hd⟩

private theorem runWith_runOracleWith_extend {Op Query State : Type} {spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    {B : Basis} {r w T k : ℕ} {p : OracleProgram B r Op} {initCfg : OracleCfg r}
    {oracle : (q : Query) → StateT State PMF (spec q)} {s : State}
    (hhalted : ∀ cfg s',
      (cfg, s') ∈ (ProbOracleComp.runWith oracle
        (runOracleWith w p doQuery T initCfg) s).support → ∃ v d, cfg = .halted v d) :
    ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracleWith w p doQuery (T + k) initCfg) s =
      ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracleWith w p doQuery T initCfg) s := by
  rw [runOracleWith_add, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map]
  have hbind : (ProbOracleComp.runWith oracle (runOracleWith w p doQuery T initCfg) s).bind
      (fun x => ProbOracleComp.runWith oracle (runOracleWith w p doQuery k x.1) x.2) =
      ProbOracleComp.runWith oracle (runOracleWith w p doQuery T initCfg) s := by
    refine (Probability.PMF.bind_congr_on_support _ _ (fun x => PMF.pure x) ?_).trans
      (PMF.bind_pure _)
    intro ⟨cfg, s₁⟩ hmem
    obtain ⟨v, d, rfl⟩ := hhalted cfg s₁ hmem
    simp
  congr 1

private theorem runWith_runOracleTraceWith_extend {Op Query State : Type} {spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    {B : Basis} {r w T k : ℕ} {p : OracleProgram B r Op} {initCfg : OracleCfg r}
    {oracle : (q : Query) → StateT State PMF (spec q)} {s : State}
    (hhalted : ∀ cfg s',
      (cfg, s') ∈ (ProbOracleComp.runWith oracle
        (runOracleWith w p doQuery T initCfg) s).support → ∃ v d, cfg = .halted v d) :
    ProbOracleComp.runWith oracle
        (runOracleTraceWith w p doQuery (T + k) (initCfg, ∅)) s =
      ProbOracleComp.runWith oracle
        (runOracleTraceWith w p doQuery T (initCfg, ∅)) s := by
  rw [runOracleTraceWith_add, ProbOracleComp.runWith_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun x => PMF.pure x) ?_).trans
    (PMF.bind_pure _)
  intro ⟨⟨cfg, acc⟩, s₁⟩ hmem
  have hf : (cfg, s₁) ∈ (ProbOracleComp.runWith oracle
      (runOracleWith w p doQuery T initCfg) s).support := by
    rw [← runOracleTraceWith_fst w p T initCfg ∅, ProbOracleComp.runWith_bind]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨((cfg, acc), s₁), hmem, by simp⟩
  obtain ⟨v, d, rfl⟩ := hhalted cfg s₁ hf
  simp

private theorem card_opAccesses_le (o : WordRAM.Op B r) (data : Data r) :
    (opAccesses o data).card ≤ 1 := by
  cases o <;> simp [opAccesses]

theorem runOracleTraceWith_card_le_of_isOracleFree {Op Query : Type} {spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    {w T : ℕ} {p : OracleProgram B r Op} (hp : p.IsOracleFree) {cfg : OracleCfg r}
    {acc : Finset ℕ} {cfg' : OracleCfg r} {acc' : Finset ℕ}
    (hmem : (cfg', acc') ∈ (runOracleTraceWith w p doQuery T (cfg, acc)).support) :
    acc'.card ≤ acc.card + T := by
  induction T generalizing cfg acc with
  | zero =>
    cases OracleComp.eq_of_mem_supportWith_pure hmem
    simp
  | succ T ih =>
    rw [runOracleTraceWith_succ, OracleComp.mem_supportWith_bind_iff] at hmem
    obtain ⟨⟨mid, accMid⟩, hmid, hrest⟩ := hmem
    have hstep : accMid.card ≤ acc.card + 1 := by
      cases cfg with
      | halted _ _ | faulted =>
        cases OracleComp.eq_of_mem_supportWith_pure hmid; omega
      | marshalling k _ =>
        cases k <;> (cases OracleComp.eq_of_mem_supportWith_pure hmid; omega)
      | running s =>
        cases hpc : p[s.pc]? with
        | none =>
          simp only [stepOracleTraceWith, hpc] at hmid
          cases OracleComp.eq_of_mem_supportWith_pure hmid; omega
        | some instr =>
          have hfree : instr.IsOracleFree := hp instr (List.mem_of_getElem? hpc)
          cases instr with
          | oracle _ _ _ _ _ => cases hfree
          | base i =>
            cases i with
            | op o =>
              simp only [stepOracleTraceWith, hpc, OracleComp.mem_supportWith_bind_iff] at hmid
              obtain ⟨_, _, heq⟩ := hmid
              cases OracleComp.eq_of_mem_supportWith_pure heq
              cases ho : o.eval w s.data
              · dsimp only; omega
              · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
                  (card_opAccesses_le o s.data) _)
            | jump _ | branch _ _ | halt _ | rand _ _ =>
              simp only [stepOracleTraceWith, hpc, OracleComp.mem_supportWith_bind_iff] at hmid
              obtain ⟨_, _, heq⟩ := hmid
              cases OracleComp.eq_of_mem_supportWith_pure heq; omega
    exact (ih hrest).trans (by omega)

private theorem runOracleWith_mono_budget {B : Basis} {r : ℕ} {Op Query State β : Type}
    {spec : Query → Type} {w : ℕ} {p : OracleProgram B r Op}
    {stepQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}
    {oracle : (q : Query) → StateT State PMF (spec q)} {s : State}
    {input : List ℕ} {t t' ws ws' : ℕ} {output : β → ℕ} {prog : ProbOracleComp spec β}
    (ht : t ≤ t') (hws_le : ws ≤ ws')
    (hlaw : ProbOracleComp.runWith oracle ((Option.some ∘ output) <$> prog) s =
      ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracleWith w p stepQuery t (.running (.init input))) s)
    (hws : ∀ cfg acc s', ((cfg, acc), s') ∈ (ProbOracleComp.runWith oracle
      (runOracleTraceWith w p stepQuery t (.running (.init input), ∅)) s).support →
        acc.card ≤ ws) :
    ProbOracleComp.runWith oracle ((Option.some ∘ output) <$> prog) s =
      ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracleWith w p stepQuery t' (.running (.init input))) s ∧
    ∀ cfg acc s', ((cfg, acc), s') ∈ (ProbOracleComp.runWith oracle
      (runOracleTraceWith w p stepQuery t' (.running (.init input), ∅)) s).support →
        acc.card ≤ ws' := by
  obtain ⟨k, hk⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
  have hhalted : ∀ cfg s', (cfg, s') ∈ (ProbOracleComp.runWith oracle
      (runOracleWith w p stepQuery t (.running (.init input))) s).support →
      ∃ v d, cfg = .halted v d :=
    fun cfg s' hm => mem_support_of_runWith_result? hlaw hm
  refine ⟨?_, ?_⟩
  · rw [hk, runWith_runOracleWith_extend hhalted]
    exact hlaw
  · intro cfg acc s' hm
    rw [hk, runWith_runOracleTraceWith_extend hhalted] at hm
    exact (hws cfg acc s' hm).trans hws_le

namespace ComputesOracleWordRAMOn

variable {Op α β : Type} [DecidableEq Op]
  {encode : ℕ → α → List ℕ} {output : β ↪ ℕ} {allowed allowed' : α → ℕ → Prop}
  {replyBound replyBound' : α → ℕ} {budget budget' : α → WordRAMBudget Op}
  {program program' : α → WordOracleComp Op β}

/-- Componentwise monotonicity of `ComputesOracleWordRAMOn`: budgets may grow, admitted widths
may shrink, and external reply envelopes may shrink. -/
theorem mono (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program)
    (hfit : ∀ a, (budget a).Fits (budget' a)) (hallow : ∀ a w, allowed' a w → allowed a w)
    (hrep : ∀ a, replyBound' a ≤ replyBound a) :
    ComputesOracleWordRAMOn B encode output allowed' replyBound' budget' program := by
  obtain ⟨hfin, hqb, r, p, hcode, hrun⟩ := h
  refine ⟨hfin, fun a => (hqb a).mono (hfit a).2.2.2.1 (hfit a).2.2.2.2.1 (hfit a).2.2.2.2.2,
    r, p, fun a => (hcode a).trans (hfit a).2.1, fun a w ha hfits => ?_⟩
  obtain ⟨hw, hspec⟩ := hrun a w (hallow a w ha) hfits
  refine ⟨hw, fun State oracle s hval => ?_⟩
  have hval' : ValidBitHandler w (replyBound a) oracle :=
    ⟨hval.1, fun req st rep st' hm =>
      ⟨(hval.2 req st rep st' hm).1.trans (hrep a), (hval.2 req st rep st' hm).2⟩⟩
  obtain ⟨hlaw, hws⟩ := hspec State oracle s hval'
  exact runOracleWith_mono_budget (hfit a).1 (hfit a).2.2.1 hlaw hws

/-- Complete joint output/external-state congruence preserves `ComputesOracleWordRAMOn`. -/
theorem congr (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program)
    (heq : ∀ a (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (program a) s =
        ProbOracleComp.runWith oracle (program' a) s) :
    ComputesOracleWordRAMOn B encode output allowed replyBound budget program' := by
  obtain ⟨hfin, hqb, r, p, hcode, hrun⟩ := h
  refine ⟨hfin, fun a => ?_, r, p, hcode, fun a w ha hfits => ?_⟩
  · refine (hqb a).of_runWith_eq fun State oracle s =>
      congrArg (PMF.map Prod.snd) (heq a State oracle s)
  · obtain ⟨hw, hspec⟩ := hrun a w ha hfits
    refine ⟨hw, fun State oracle s hval => ?_⟩
    obtain ⟨hlaw, hws⟩ := hspec State oracle s hval
    refine ⟨?_, hws⟩
    simpa only [ProbOracleComp.runWith_map, heq a State oracle s] using hlaw

/-- Extract full structural query-count, per-op query, and request-length bounds on `program a`. -/
theorem query_bounds (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program)
    (a : α) :
    QueriesBounded (program a) (budget a).totalQueries (budget a).queries
      (budget a).maxReqLen List.length :=
  h.2.1 a

/-- Extract the total external query count bound `(program a).IsQueryBounded`. -/
theorem isQueryBounded
    (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program) (a : α) :
    (program a).IsQueryBounded (budget a).totalQueries :=
  (h.query_bounds a).1

/-- Extract the per-operation query count bound on `program a`. -/
theorem perOp_isQueryBounded
    (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program)
    (a : α) (op : Op) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (fun req => if req.1 = op then 1 else 0))
      (program a) ((budget a).queries op) :=
  (h.query_bounds a).2.1 op

/-- Extract the per-operation maximum request-length bound on `program a`. -/
theorem queriesSatisfy_reqLen
    (h : ComputesOracleWordRAMOn B encode output allowed replyBound budget program) (a : α) :
    (program a).QueriesSatisfy fun req => req.2.length ≤ (budget a).maxReqLen req.1 :=
  (h.query_bounds a).2.2

end ComputesOracleWordRAMOn

namespace ComputesOracleWordsWordRAMOn

variable {Op α β : Type} [DecidableEq Op]
  {encode : ℕ → α → List ℕ} {output : β ↪ ℕ} {allowed allowed' : α → ℕ → Prop}
  {replyBound replyBound' : α → ℕ} {budget budget' : α → WordRAMBudget Op}
  {program program' : α → WordRAMOracleComp Op β}

theorem mono (h : ComputesOracleWordsWordRAMOn B encode output allowed replyBound budget program)
    (hfit : ∀ a, (budget a).Fits (budget' a)) (hallow : ∀ a w, allowed' a w → allowed a w)
    (hrep : ∀ a, replyBound' a ≤ replyBound a) :
    ComputesOracleWordsWordRAMOn B encode output allowed' replyBound' budget' program := by
  obtain ⟨hfin, hqb, r, p, hcode, hrun⟩ := h
  refine ⟨hfin, fun a => (hqb a).mono (hfit a).2.2.2.1 (hfit a).2.2.2.2.1 (hfit a).2.2.2.2.2,
    r, p, fun a => (hcode a).trans (hfit a).2.1, fun a w ha hfits => ?_⟩
  refine fun State oracle s hval => ?_
  have hval' : ValidWordHandler w (replyBound a) oracle :=
    fun req st rep st' hm =>
      ⟨(hval req st rep st' hm).1.trans (hrep a), (hval req st rep st' hm).2⟩
  obtain ⟨hlaw, hws⟩ := hrun a w (hallow a w ha) hfits State oracle s hval'
  exact runOracleWith_mono_budget (hfit a).1 (hfit a).2.2.1 hlaw hws

theorem congr (h : ComputesOracleWordsWordRAMOn B encode output allowed replyBound budget program)
    (heq : ∀ a (State : Type) (oracle : Op × List ℕ → StateT State PMF (List ℕ)) s,
      ProbOracleComp.runWith oracle (program a) s =
        ProbOracleComp.runWith oracle (program' a) s) :
    ComputesOracleWordsWordRAMOn B encode output allowed replyBound budget program' := by
  obtain ⟨hfin, hqb, r, p, hcode, hrun⟩ := h
  refine ⟨hfin, fun a => ?_, r, p, hcode, fun a w ha hfits State oracle s hval => ?_⟩
  · refine (hqb a).of_runWith_eq fun State oracle s =>
      congrArg (PMF.map Prod.snd) (heq a State oracle s)
  · obtain ⟨hlaw, hws⟩ := hrun a w ha hfits State oracle s hval
    refine ⟨?_, hws⟩
    simpa only [ProbOracleComp.runWith_map, heq a State oracle s] using hlaw

theorem query_bounds
    (h : ComputesOracleWordsWordRAMOn B encode output allowed replyBound budget program)
    (a : α) :
    QueriesBounded (program a) (budget a).totalQueries (budget a).queries
      (budget a).maxReqLen List.length :=
  h.2.1 a

theorem isQueryBounded
    (h : ComputesOracleWordsWordRAMOn B encode output allowed replyBound budget program)
    (a : α) :
    (program a).IsQueryBounded (budget a).totalQueries :=
  (h.query_bounds a).1

end ComputesOracleWordsWordRAMOn

theorem mem_support_of_mem_support_runWith {Query State α : Type} {spec : Query → Type}
    {oracle : (q : Query) → StateT State PMF (spec q)} {comp : ProbOracleComp spec α}
    {s s' : State} {a : α}
    (h : (a, s') ∈ (ProbOracleComp.runWith oracle comp s).support) : a ∈ comp.support := by
  induction comp using OracleComp.induction generalizing s with
  | pure x =>
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h
    exact (Prod.mk.inj h).1 ▸ by simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind] at h
    obtain ⟨⟨r, sr⟩, _, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.mem_supportWith_bind_iff]
    exact ⟨r, by simp, ih r hrest⟩

/-- Lift a deterministic Word-RAM computation (`Program.ComputesInTime`) to an oracle-free
`ComputesOracleWordRAMOn` certificate with zero external queries. -/
theorem computesOracleWordRAMOn_of_oracleFree {Op α β : Type} [DecidableEq Op] [Finite Op]
    {p : Program B r} {encode : ℕ → α → List ℕ} {t : α → ℕ → ℕ} {T : α → ℕ}
    {allowed : α → ℕ → Prop} {output : β ↪ ℕ} {f : α → β}
    (hp : p.ComputesInTime encode t allowed fun a => output (f a))
    (hT : ∀ a w, allowed a w → InputFits w (encode w a) → t a w ≤ T a)
    (hwpos : ∀ a w, allowed a w → InputFits w (encode w a) → 0 < w) :
    ComputesOracleWordRAMOn (Op := Op) B encode output allowed (fun _ => 0)
      (fun a => ⟨T a, p.length, T a, 0, fun _ => 0, fun _ => 0⟩)
      (fun a => pure (f a)) := by
  refine ⟨inferInstance, fun a => ⟨OracleComp.IsCostBounded.pure _ 0,
      fun _ => OracleComp.IsCostBounded.pure _ 0, OracleComp.QueriesSatisfy.pure _⟩,
    r, OracleProgram.ofProgram (Op := Op) p, fun _ => by simp [OracleProgram.ofProgram],
      fun a w ha hfit => ?_⟩
  refine ⟨hwpos a w ha hfit, fun State oracle s _ => ?_⟩
  obtain ⟨n, he, hn⟩ := hp a w ha hfit
  obtain ⟨tstate, m, hrun, hhalt, rfl⟩ := he
  have hmT : m + 1 ≤ T a := hn.trans (hT a w ha hfit)
  have hcfg : runOracle w (OracleProgram.ofProgram (Op := Op) p) (T a)
      (.running (.init (encode w a))) =
      pure (OracleCfg.halted (output (f a)) tstate.data) := by
    change runOracleWith w (OracleProgram.ofProgram p) (queryWithCodec (.packed w)) (T a)
      (.ofRandCfg (.running (.init (encode w a)))) = pure _
    rw [runOracleWith_ofProgram,
      runRand_eq_pure_halted_of_runs_halt hrun hhalt hmT, ProbOracleComp.sample_pure,
      pure_bind, OracleCfg.ofRandCfg]
  refine ⟨?_, ?_⟩
  · simp [hcfg, ProbOracleComp.runWith_pure]
  · intro cfg acc s' hm
    have hm' := mem_support_of_mem_support_runWith hm
    simpa using runOracleTraceWith_card_le_of_isOracleFree
      (OracleProgram.ofProgram_isOracleFree p) hm'

attribute [irreducible] runOracleTraceWith

end Cslib.WordRAM
