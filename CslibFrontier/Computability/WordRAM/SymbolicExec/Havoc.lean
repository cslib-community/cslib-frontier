/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# Calls that keep the registers a routine does not write

`wram_call spec with y post` continues from a routine's contract with data `y` about which only
the contract's conclusion is known. A register the routine never writes keeps its contents
(`Cslib.WordRAM.ExecWithin.regs_eq`), but the continuation does not see that: every contract
restates the registers its caller still needs, and every caller passes them on by hand.

`x.havoc c v m` is the data reached from `x` by a run of `c` about which nothing else is known:
the registers `c` does not write hold what they hold in `x`, the others hold `v`, and memory is
`m`. Every run of `c` from `x` ends in such data (`Cslib.WordRAM.ExecWithin.eq_havoc`). Reading a
register of it is decided by evaluating `c.Preserves i`, so `wram_exec` and `wram_simp` reduce a
read of an unwritten register to the read in `x`, and through the earlier writes to its value,
with the simp set they already use.

`wram_call spec framed with v m post` is `wram_call` with the data reached in this form
(`Cslib.WordRAM.WP.of_spec_havoc`). The contract may leave its hypotheses out, as in
`wram_call (routine_spec a b ..) framed with v m post`: each is simplified with `wram_simp` and
the given lemmas and proved by a hypothesis, by `fits` or by `omega`, and those that remain
follow the continuation as goals. The contract's conclusion is simplified in the same way
before `post` names its parts, so that it speaks of `v`, `m` and the caller's data.

## Main definitions

* `Cslib.WordRAM.Data.havoc`: the data after a run of a program, with the registers it does not
  write kept.
* `wram_call … framed with v m post`: continue from a contract, keeping those registers, and
  peeling leading `Code.seq` layers automatically.
* `wram_loop_count`, `wram_loop_invariant`, `wram_loop_potential`: loop tactics for
  `WP.loop_count`, `WP.loop_invariant`, and `WP.loop_potential` that normalize entry/havoc reads
  and `Cond.Holds` automatically.

## Main results

* `Cslib.WordRAM.ExecWithin.eq_havoc`: a run of `c` from `x` ends in `x.havoc c v m`.
* `Cslib.WordRAM.WP.of_spec_havoc`: the rule of the framed call.
* `Cslib.WordRAM.WP.loop_invariant`, `Cslib.WordRAM.WP.loop_potential`,
  `Cslib.WordRAM.WP.loop_count`, `Cslib.WordRAM.WP.of_loop_potential_state`: invariant/measure,
  potential-amortized, counting, and ghost-state potential loop rules in `WP`.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- The data `x` after a run of `c` about which nothing else is known: the registers `c` does not
write keep their contents, the others hold `v`, and memory is `m`. -/
def Data.havoc (c : Code B r) (x : Data r) (v : Fin r → ℕ) (m : ℕ → ℕ) : Data r :=
  ⟨fun i => if c.Preserves i then x.regs i else v i, m⟩

namespace Data

variable {c : Code B r} {i : Fin r}

/-- A register the program does not write keeps its contents. -/
@[wram_simps]
theorem havoc_regs_of_preserves (h : c.Preserves i) (x : Data r) (v : Fin r → ℕ) (m : ℕ → ℕ) :
    (x.havoc c v m).regs i = x.regs i := by
  simp [havoc, h]

/-- A register the program writes holds its new contents. -/
@[wram_simps]
theorem havoc_regs_of_not_preserves (h : ¬c.Preserves i) (x : Data r) (v : Fin r → ℕ)
    (m : ℕ → ℕ) : (x.havoc c v m).regs i = v i := by
  simp [havoc, h]

/-- The memory after the run. -/
@[wram_simps]
theorem havoc_mem (c : Code B r) (x : Data r) (v : Fin r → ℕ) (m : ℕ → ℕ) :
    (x.havoc c v m).mem = m := by
  rfl

/-- Data is the data after a run that changes nothing. -/
theorem havoc_self (c : Code B r) (x : Data r) : x.havoc c x.regs x.mem = x := by
  ext j
  · simp [havoc]
  · rfl

/-- A second run of the same program writes the same registers. -/
theorem havoc_havoc (c : Code B r) (x : Data r) (v v' : Fin r → ℕ) (m m' : ℕ → ℕ) :
    (x.havoc c v m).havoc c v' m' = x.havoc c v' m' := by
  ext j
  · simp only [havoc]
    split <;> simp_all
  · rfl

end Data

/-- **A run of `c` from `x` ends in `x.havoc c v m`**, for the registers and memory reached. -/
theorem ExecWithin.eq_havoc {w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) : y = x.havoc c y.regs y.mem := by
  ext j
  · simp only [Data.havoc]
    split
    · exact h.regs_eq ‹_›
    · rfl
  · rfl

/-- Continue from a routine's contract at its instruction allowance. The data reached is the
caller's with the registers the routine writes, and memory, replaced. -/
theorem WP.of_spec_havoc {w T : ℕ} {c : Code B r} {x : Data r} {P : Data r → Prop}
    {Q : Data r → ℕ → Prop} (h : ∃ y, ExecWithin w c x y T ∧ P y)
    (hQ : ∀ v m, P (x.havoc c v m) → Q (x.havoc c v m) T) : WP w c x Q := by
  obtain ⟨y, hy, hP⟩ := h
  have he := hy.eq_havoc
  exact WP.of_execWithin hy (he ▸ hQ y.regs y.mem (he ▸ hP))

/-- **Invariant-and-measure loop rule with havoc frame.** Runs `.loop cond body` from `x` with
every iteration starting at `x.havoc body v m` (keeping all registers `body` does not write),
decreasing `μ` within `T` instructions per iteration, and passing the final havoc state and total
budget `μ x * (T + 2) + 2` to `post`. -/
theorem WP.loop_invariant {w T : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {Q : Data r → ℕ → Prop} (I : Data r → Prop) (μ : Data r → ℕ)
    (init : I x)
    (step : ∀ v m, I (x.havoc body v m) → cond.Holds (x.havoc body v m) →
      WP w body (x.havoc body v m) fun z t =>
        t ≤ T ∧ I z ∧ μ z < μ (x.havoc body v m))
    (post : ∀ v m, I (x.havoc body v m) → ¬cond.Holds (x.havoc body v m) →
      Q (x.havoc body v m) (μ x * (T + 2) + 2)) :
    WP w (.loop cond body) x Q := by
  obtain ⟨y, hy, ⟨⟨v, m, rfl⟩, hI⟩, hstop⟩ :=
    ExecWithin.loop_invariant (fun y => (∃ v m, y = x.havoc body v m) ∧ I y) μ
      (fun y ⟨⟨v, m, hy⟩, hIy⟩ hc => by
        subst hy
        obtain ⟨z, t, hz, ht, hIz, hμ⟩ := step v m hIy hc
        exact ⟨z, hz.mono ht, ⟨⟨z.regs, z.mem, by rw [← Data.havoc_havoc]; exact hz.eq_havoc⟩,
          hIz⟩, hμ⟩)
      ⟨⟨x.regs, x.mem, (Data.havoc_self body x).symm⟩, init⟩
  exact WP.of_execWithin hy (post v m hI hstop)

/-- **Potential-amortized loop rule with havoc frame.** Runs `.loop cond body` from `x` with
every iteration starting at `x.havoc body v m` (keeping all registers `body` does not write),
paying `t + 2 + Φ z ≤ Φ (x.havoc body v m)`, and passing the final havoc state and total budget
`Φ x + 2` to `post`. -/
theorem WP.loop_potential {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {Q : Data r → ℕ → Prop} (I : Data r → Prop) (Φ : Data r → ℕ)
    (init : I x)
    (step : ∀ v m, I (x.havoc body v m) → cond.Holds (x.havoc body v m) →
      WP w body (x.havoc body v m) fun z t =>
        I z ∧ t + 2 + Φ z ≤ Φ (x.havoc body v m))
    (post : ∀ v m, I (x.havoc body v m) → ¬cond.Holds (x.havoc body v m) →
      Q (x.havoc body v m) (Φ x + 2)) :
    WP w (.loop cond body) x Q := by
  obtain ⟨y, hy, ⟨⟨v, m, rfl⟩, hI⟩, hstop⟩ :=
    ExecWithin.loop_potential (fun y => (∃ v m, y = x.havoc body v m) ∧ I y) Φ
      (fun y ⟨⟨v, m, hy⟩, hIy⟩ hc => by
        subst hy
        obtain ⟨z, t, hz, hIz, hΦ⟩ := step v m hIy hc
        exact ⟨z, t, hz, ⟨⟨z.regs, z.mem, by rw [← Data.havoc_havoc]; exact hz.eq_havoc⟩,
          hIz⟩, hΦ⟩)
      ⟨⟨x.regs, x.mem, (Data.havoc_self body x).symm⟩, init⟩
  exact WP.of_execWithin hy (post v m hI hstop)

/-- **Counting loop rule with havoc frame.** Runs `.loop (.lt index limit) body` from `x` with
`x.regs index ≤ N` and preserved limit register `x.regs limit = N`. Every iteration starts at
`x.havoc body v m` (keeping all registers `body` does not write), advances `index` by `1` within
`T` instructions, and maintains `I k`. The postcondition receives the final havoc state with
`index = N` and total budget `(N - x.regs index) * (T + 2) + 2`. -/
theorem WP.loop_count {w N T : ℕ} {index limit : Fin r} {body : Code B r} {x : Data r}
    {Q : Data r → ℕ → Prop} (I : ℕ → Data r → Prop)
    (hpres : body.Preserves limit) (hlim : x.regs limit = N) (hle : x.regs index ≤ N)
    (init : I (x.regs index) x)
    (step : ∀ k < N, ∀ v m, (x.havoc body v m).regs index = k → I k (x.havoc body v m) →
      WP w body (x.havoc body v m) fun z t =>
        t ≤ T ∧ z.regs index = k + 1 ∧ I (k + 1) z)
    (post : ∀ v m, (x.havoc body v m).regs index = N → I N (x.havoc body v m) →
      Q (x.havoc body v m) ((N - x.regs index) * (T + 2) + 2)) :
    WP w (.loop (.lt index limit) body) x Q :=
  WP.loop_invariant (fun y => y.regs index ≤ N ∧ I (y.regs index) y) (fun y => N - y.regs index)
    ⟨hle, init⟩
    (fun v m ⟨_, hIy⟩ hc => by
      have hlt : (x.havoc body v m).regs index < N := by
        simpa only [Cond.holds_lt, Data.havoc_regs_of_preserves hpres, hlim] using hc
      exact (step _ hlt v m rfl hIy).mono fun z t ⟨ht, hz, hIz⟩ =>
        ⟨ht, ⟨by omega, hz ▸ hIz⟩, by omega⟩)
    (fun v m ⟨hyle, hIy⟩ hstop => by
      have hend : (x.havoc body v m).regs index = N := by
        simp only [Cond.holds_lt, Data.havoc_regs_of_preserves hpres, hlim] at hstop
        omega
      exact post v m hend (hend ▸ hIy))

/-- **Potential-amortized loop rule with explicit ghost proof state in `WP`.** Lifts
`ExecWithin.loop_potential_state` directly into `WP`. -/
theorem WP.of_loop_potential_state {w : ℕ} {σ : Type*}
    {cond : Cond r} {body : Code B r} {x : Data r} {Q : Data r → ℕ → Prop}
    (I : σ → Data r → Prop) (μ : σ → ℕ)
    (hbody : ∀ s y, I s y → cond.Holds y →
      ∃ s' z t, ExecWithin w body y z t ∧ I s' z ∧ t + 2 + μ s' ≤ μ s)
    {s : σ} (hx : I s x)
    (hQ : ∀ s' y, I s' y → ¬cond.Holds y → Q y (μ s + 2)) :
    WP w (.loop cond body) x Q := by
  obtain ⟨s', y, he, hI, hstop⟩ := ExecWithin.loop_potential_state I μ hbody hx
  exact WP.of_execWithin he (hQ s' y hI hstop)

/-- Apply a routine contract and keep the registers the routine does not write: the data reached
is the caller's data `x` with the registers the routine writes replaced by `v` and memory by `m`
(`x.havoc c v m`), so `wram_exec` and `wram_simp` reduce later reads of the other registers to
their values in `x`. Leading `Code.seq` layers are peeled automatically via `WP.seq` when the
contract matches the first step. Hypotheses the contract leaves out, as in `(routine_spec a b ..)`,
are simplified with `wram_simp` and the given lemmas and proved by a hypothesis, up to reducible
unfolding, or by `fits` or `omega`; those that remain follow the continuation. The contract's
conclusion is simplified in the same way before the patterns after `v` and `m` name its parts. -/
tactic_extension wramCall

@[tactic_alt wramCall]
syntax (name := wramCallFramed) "wram_call " term:max &" framed"
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? " with" (ppSpace colGt rintroPat)+ : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_call $h framed $[[$args,*]]? with $pats*) => do
    let g0 ← getMainGoal
    let tail := (← getGoals).tail
    setGoals [g0]
    let applyHavoc : TacticM Unit :=
      withoutRecover <| refineCore (← `(Cslib.WordRAM.WP.of_spec_havoc $h ?cont)) `wram_call
        (allowNaturalHoles := true)
    let ok ← WramCall.withSeqPeel do
      let s ← saveState
      try applyHavoc; return true catch _ => s.restore; return false
    unless ok do
      try applyHavoc
      catch ex =>
        throwError "wram_call: the contract does not apply to the goal\
          {indentExpr (← getMainTarget)}\nFor the goal `WP w c x Q`, the framed form takes a \
          contract of type `∃ y, ExecWithin w c x y T ∧ P y`, possibly with hypotheses left out \
          by `..`.\n{ex.toMessageData}"
    let goals ← getGoals
    let some cont ← goals.findM? fun g => return (← g.getTag).eraseMacroScopes == `cont
      | throwError "wram_call: no continuation"
    let simpArgs := args.map (·.getElems.map (·.raw)) |>.getD #[]
    let disch ← `(Lean.Parser.Tactic.tacticSeq|
      first | with_reducible assumption | fits | omega)
    let sideGoals ← IO.mkRef #[]
    WP.Exec.withSimpContext disch simpArgs fun ctx simprocs simpDischarge => do
      let cfg : WP.Exec.Config :=
        { ctx, simprocs, simpDischarge, disch := ← `(tactic| ($disch)), sideGoals,
          steps := ← IO.mkRef 0, split := false }
      for g in goals do
        if g == cont || (← g.isAssigned) then continue
        g.withContext do
          if ← isProp (← g.getType) then
            WP.Exec.sidePremise cfg (← g.getTag) (mkMVar g)
          else
            sideGoals.modify (·.push g)
    setGoals [cont]
    match args with
    | some args => evalTactic (← `(tactic| try wram_simp [$args,*]))
    | none => evalTactic (← `(tactic| try wram_simp))
    evalTactic (← `(tactic| rintro $pats*))
    setGoals ((← getGoals) ++ (← sideGoals.get).toList ++ tail)

namespace WP.Havoc

open Lean Meta Elab Tactic

/-- Shared engine for `wram_loop_count`, `wram_loop_invariant`, and `wram_loop_potential`. -/
private meta def runLoop (invTerm : Term) (refineTac : TSyntax `tactic)
    (args : Option (Array (TSyntax `Lean.Parser.Tactic.simpLemma))) : TacticM Unit :=
    withMainContext do
  let g0 ← getMainGoal
  let tail := (← getGoals).tail
  let (gWp, _, _) ← WP.Exec.toWP g0
  setGoals [gWp]
  let ok ← WramCall.withSeqPeel do
    let s ← saveState
    try withoutRecover (evalTactic refineTac); return true
    catch _ => s.restore; return false
  unless ok do evalTactic refineTac
  let userArgs := args.getD #[]
  let withInv ← if invTerm.raw.isIdent then
    let s ← saveState
    let isLet ← try
      match ← Tactic.elabTerm invTerm none false with
      | .fvar fid => fid.isLetVar | _ => pure false
    catch _ => pure false
    s.restore
    if isLet then pure (userArgs.push (← `(Lean.Parser.Tactic.simpLemma| $invTerm:term)))
    else pure userArgs
  else pure userArgs
  let stepSimp ← `(tactic| wram_simp [Cslib.WordRAM.Cond.holds_lt,
    Cslib.WordRAM.Cond.holds_eq, $withInv,*])
  let initSimp ← `(tactic| wram_simp [false_implies, forall_true_iff,
    and_true, true_and, true_or, or_true, $withInv,*])
  let sideSimp ← `(tactic| wram_simp [$userArgs,*])
  let presTac ← `(tactic| solve
    | decide | assumption
    | (constructor <;> first | decide | assumption))
  let limTac ← `(tactic| solve | assumption | regs_frame | ($sideSimp; try omega))
  let leTac ← `(tactic| solve | assumption | omega | ($sideSimp; try omega))
  let tryClose (tac : TSyntax `tactic) (g : MVarId) : TacticM Bool := do
    let s ← saveState
    try discard <| evalTacticAt tac g; return true catch _ => s.restore; return false
  let mut rem : Array MVarId := #[]
  for g in ← getGoals do
    match (← g.getTag).eraseMacroScopes with
    | `pres => unless ← tryClose presTac g do rem := rem.push g
    | `lim => unless ← tryClose limTac g do rem := rem.push g
    | `le => unless ← tryClose leTac g do rem := rem.push g
    | `init =>
      unless ← tryClose (← `(tactic| assumption)) g do
        let gs ← evalTacticAt (← `(tactic| try $initSimp:tactic)) g
        for g' in gs do
          unless ← tryClose (← `(tactic| solve | assumption | omega)) g' do
            rem := rem.push g'
    | `step | `post =>
      rem := rem ++ (← evalTacticAt (← `(tactic| try $stepSimp:tactic)) g).toArray
    | _ => rem := rem.push g
  setGoals (rem.toList ++ tail)

end WP.Havoc

/-- Apply `WP.loop_count` with upper bound `N` and per-iteration budget `T`, peeling `ExecWithin`
and leading `Code.seq`, auto-discharging `pres`/`lim`/`le`, and simplifying `step`/`post`. -/
syntax (name := wramLoopCount) "wram_loop_count " term:max &" limit " term:max &" cost " term:max
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Apply `WP.loop_invariant` with decreasing measure `μ` and per-iteration budget `T`, peeling
`ExecWithin` and leading `Code.seq`, and simplifying `step`/`post` havoc reads and `Cond.Holds`. -/
syntax (name := wramLoopInvariant) "wram_loop_invariant " term:max &" measure " term:max
  &" cost " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Apply `WP.loop_potential` with potential `Φ`, peeling `ExecWithin` and leading `Code.seq`,
and simplifying `step`/`post` havoc reads and `Cond.Holds`. -/
syntax (name := wramLoopPotential) "wram_loop_potential " term:max &" potential " term:max
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_loop_count $I limit $N cost $T $[[$args,*]]?) => do
    let tac ← `(tactic|
      refine Cslib.WordRAM.WP.loop_count (N := $N) (T := $T) $I ?pres ?lim ?le ?init ?step ?post)
    WP.Havoc.runLoop I tac (args.map (·.getElems))
  | `(tactic| wram_loop_invariant $I measure $μ cost $T $[[$args,*]]?) => do
    let tac ← `(tactic|
      refine Cslib.WordRAM.WP.loop_invariant (T := $T) $I $μ ?init ?step ?post)
    WP.Havoc.runLoop I tac (args.map (·.getElems))
  | `(tactic| wram_loop_potential $I potential $Φ $[[$args,*]]?) => do
    let tac ← `(tactic|
      refine Cslib.WordRAM.WP.loop_potential $I $Φ ?init ?step ?post)
    WP.Havoc.runLoop I tac (args.map (·.getElems))

end Cslib.WordRAM

end
