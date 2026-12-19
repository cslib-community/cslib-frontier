/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSExt
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.NondetStepMachine
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.TreeReach
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSQuery
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Core Nondeterministic Subroutines for Catalytic Immerman–Szelepcsényi (`KMPS` Theorem 4)

Defines the nondeterministic extended KMPS harness (`kmpsNondetExtMachine`, `kmpsNondetExt_ofGen`),
the `O(1)`-register clean state `ISExtra` (`O(s)` bits total), the linear-space transition function
`isSolveStep` (`isSolveStep_inSpace`), and the reusable path-guessing, matrix-query, row-sum, and
escape-witness subroutines consumed by `ImmermanSzelepcsenyi.lean` to prove Theorem 4 of
Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §1.3 & §3.1).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorem 4, 2025][KouckyMertzPyneSami2025]
* [N. Immerman, *Nondeterministic space is closed under complementation*,
  SIAM J. Comput. 17(5):935–938, 1988][Immerman1988]
* [R. Szelepcsényi, *The method of forcing for nondeterministic automata*,
  Bulletin of the EATCS 33:96–100, 1987][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Nondeterministic lifted KMPS harness -/

/-- Lifted nondeterministic transition on `KMPSState × Extra`: base modes ignore `b` and execute
`kmpsGenBaseStep` deterministically while preserving `ex : Extra`; aligned solver modes dispatch
to `solveStep x b`. -/
@[expose] def kmpsNondetExtStep {k : ℕ} {State Extra : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) (D_c : ℕ)
    (solveStep : StepInput (KMPSState × Extra) → Bool → StepAction (KMPSState × Extra))
    (x : StepInput (KMPSState × Extra)) (b : Bool) : StepAction (KMPSState × Extra) :=
  kmpsExtStep M eS D_c (fun y => solveStep y b) x

/-- Lifted nondeterministic catalytic step machine on `KMPSState × Extra`. -/
@[expose] def kmpsNondetExtMachine {k : ℕ} {State Extra : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) (D_c : ℕ)
    (initEx : Extra)
    (solveStep : StepInput (KMPSState × Extra) → Bool → StepAction (KMPSState × Extra)) :
    CatalyticNondetStepMachine (KMPSState × Extra) where
  init := (kmpsInitState, initEx)
  step := kmpsNondetExtStep M eS D_c solveStep

private theorem kmpsNondetExt_step_of_not_solver {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)} {D_c : ℕ}
    {initEx : Extra}
    {solveStep : StepInput (KMPSState × Extra) → Bool → StepAction (KMPSState × Extra)}
    {w : List Bool} {c : CatalyticStepCfg KMPSState w} {st : KMPSState}
    (ex : Extra) (b : Bool) (hst : c.state = some st) (hnot : isKMPSExtSolverMode st = false) :
    (kmpsNondetExtMachine M eS D_c initEx solveStep).macroStepBit w b (liftExtCfg ex c) =
      liftExtCfg ex ((kmpsGenBaseMachine M eS D_c).macroStep w c) := by
  dsimp only [CatalyticNondetStepMachine.macroStepBit, CatalyticStepCfg.stepWith,
    CatalyticStepMachine.macroStep, liftExtCfg, kmpsNondetExtMachine, kmpsNondetExtStep,
    kmpsExtStep]
  rw [hst]
  dsimp only [Option.map_some]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  cases hact : kmpsGenBaseStep M eS D_c ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ <;>
    simp [kmpsGenBaseMachine, liftStepAction, hact]

/-- Lift any deterministic `KMPSGenReaches` trace of `kmpsGenBaseMachine` simultaneously into both
`NondetReaches` (universal safety + termination) and `NondetExists` (existential reachability). -/
theorem kmpsNondetExt_ofGen {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)} {D_c : ℕ}
    {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → Bool → StepAction (KMPSState × Extra)}
    {w : List Bool} {B L cTot : ℕ} {c₁ c₂ : CatalyticStepCfg KMPSState w} (ex : Extra)
    (hL : ∀ st : KMPSState, st.Bounded B → (encProd eKMPSState encEx (st, ex)).length ≤ L)
    (hgen : KMPSGenReaches (kmpsGenBaseMachine M eS D_c) w B cTot c₁ c₂) :
    let mach := kmpsNondetExtMachine M eS D_c initEx solveStep
    NondetReaches (encProd eKMPSState encEx) mach w L cTot
      (fun cfg => cfg = liftExtCfg ex c₂) (liftExtCfg ex c₁) ∧
    NondetExists mach w (liftExtCfg ex c₁) (liftExtCfg ex c₂) := by
  intro mach
  let base := kmpsGenBaseMachine M eS D_c
  obtain ⟨T₀, hEnd, hRun, hPos⟩ := kmpsGenBase_det_trace hgen
  have hrec : ∀ (rem t : ℕ), t + rem = T₀ →
      NondetTo (encProd eKMPSState encEx) mach w L cTot
        (fun cfg => cfg = liftExtCfg ex c₂) rem (liftExtCfg ex ((base.macroStep w)^[t] c₁)) ∧
      NondetExists mach w (liftExtCfg ex ((base.macroStep w)^[t] c₁)) (liftExtCfg ex c₂) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht
      have heq : (base.macroStep w)^[t] c₁ = c₂ := by simpa [show t = T₀ by omega] using hEnd
      rw [heq]
      exact ⟨.done rfl, .refl _⟩
    | succ rem ih =>
      intro t ht
      obtain ⟨st, hst, hout, hB, hnot⟩ := hRun t (by omega)
      have hnext := Function.iterate_succ_apply' (base.macroStep w) t c₁
      obtain ⟨hTo, hEx⟩ := ih (t + 1) (by omega)
      rw [hnext] at hTo hEx
      have hF := kmpsNondetExt_step_of_not_solver (M := M) (eS := eS) (D_c := D_c)
        (initEx := initEx) (solveStep := solveStep) ex false hst hnot
      have hT := kmpsNondetExt_step_of_not_solver (M := M) (eS := eS) (D_c := D_c)
        (initEx := initEx) (solveStep := solveStep) ex true hst hnot
      refine ⟨.step (hPos t (by omega)) (fun st' hst' => ?_)
          (by dsimp only [liftExtCfg]; rw [hst]; rfl)
          (hF.symm ▸ hTo) (hT.symm ▸ hTo), (NondetExists.single false hF).trans hEx⟩
      have hstEq : st' = (st, ex) := by
        dsimp only [liftExtCfg] at hst'
        rw [hst] at hst'
        exact (Option.some.inj hst').symm
      subst hstEq
      exact ⟨hout, hL st hB⟩
  obtain ⟨hTo, hEx⟩ := hrec T₀ 0 (Nat.zero_add T₀)
  exact ⟨⟨T₀, hTo⟩, hEx⟩

/-! ### Immerman–Szelepcsényi register state, encoding bounds, and solver transition -/

/-- Constant-number-of-registers clean state for the catalytic Immerman–Szelepcsényi solver
(`O(s)` bits total). -/
structure ISExtra where
  /-- Current solver phase (`0` = escape witness, `1` = IS counting, `2` = final verification). -/
  phase : ℕ
  /-- Target path length `t` (`0..K`). -/
  t : ℕ
  /-- Current inductive count `|reachFinset C iStart t|`. -/
  rCur : ℕ
  /-- Accumulator for next inductive count `|reachFinset C iStart (t + 1)|`. -/
  rNext : ℕ
  /-- Outer vertex index `v` (`0..K`). -/
  v : ℕ
  /-- Inner vertex index `u` (`0..K`). -/
  u : ℕ
  /-- Number of distinct vertices in `R_t` verified so far in the current `u`-scan. -/
  seen : ℕ
  /-- Current vertex along the guessed path from `iStart`. -/
  wCur : ℕ
  /-- Current step index along the guessed path (`0..t`). -/
  wStep : ℕ
  /-- Bit-by-bit accumulator for the guessed successor vertex. -/
  guessVal : ℕ
  /-- Number of guessed bits read so far (`0..dPow`). -/
  guessBit : ℕ
  /-- Deterministic row-sum accumulator `∑ v, C u v`. -/
  rowSum : ℕ
  /-- Return tag for `mode 18 → 27` matrix/accept queries (`0..3`). -/
  qryTag : ℕ
  /-- Whether `v ∈ R_{t+1}` has been witnessed in the current inner `u`-scan. -/
  found : Bool

/-- Binary encoding of `ISExtra`. -/
enc_structure eISExtra : ISExtra where
  phase : encNat, t : encNat, rCur : encNat, rNext : encNat, v : encNat, u : encNat,
  seen : encNat, wCur : encNat, wStep : encNat, guessVal : encNat, guessBit : encNat,
  rowSum : encNat, qryTag : encNat, found : encBool

/-- Zero-initialized `ISExtra` register state. -/
@[expose] def isInitExtra : ISExtra :=
  { phase := 0, t := 0, rCur := 0, rNext := 0, v := 0, u := 0, seen := 0,
    wCur := 0, wStep := 0, guessVal := 0, guessBit := 0, rowSum := 0, qryTag := 0, found := false }

/-- Uniform upper bound `B` on all `ℕ` registers of `ISExtra`. -/
structure ISExtra.Bounded (ex : ISExtra) (B : ℕ) : Prop where
  /-- Bound on `phase`. -/
  phase : ex.phase ≤ B
  /-- Bound on `t`. -/
  t : ex.t ≤ B
  /-- Bound on `rCur`. -/
  rCur : ex.rCur ≤ B
  /-- Bound on `rNext`. -/
  rNext : ex.rNext ≤ B
  /-- Bound on `v`. -/
  v : ex.v ≤ B
  /-- Bound on `u`. -/
  u : ex.u ≤ B
  /-- Bound on `seen`. -/
  seen : ex.seen ≤ B
  /-- Bound on `wCur`. -/
  wCur : ex.wCur ≤ B
  /-- Bound on `wStep`. -/
  wStep : ex.wStep ≤ B
  /-- Bound on `guessVal`. -/
  guessVal : ex.guessVal ≤ B
  /-- Bound on `guessBit`. -/
  guessBit : ex.guessBit ≤ B
  /-- Bound on `rowSum`. -/
  rowSum : ex.rowSum ≤ B
  /-- Bound on `qryTag`. -/
  qryTag : ex.qryTag ≤ B

/-- `isInitExtra` satisfies `ISExtra.Bounded B` for every `B`. -/
theorem isInitExtra_bounded (B : ℕ) : isInitExtra.Bounded B :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _⟩

/-- Linear encoding-length bound on `(st, ex) : KMPSState × ISExtra` when all registers
are `≤ B`. -/
theorem length_isState_le {st : KMPSState} {ex : ISExtra} {B : ℕ}
    (hB : st.Bounded B) (hEx : ex.Bounded B) :
    (encProd eKMPSState eISExtra (st, ex)).length ≤ 2048 * ((encNat B).length + 1) + 1024 := by
  rcases hEx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have hk := length_eKMPSState_le hB
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_mono h6
  have l7 := length_encNat_mono h7
  have l8 := length_encNat_mono h8
  have l9 := length_encNat_mono h9
  have l10 := length_encNat_mono h10
  have l11 := length_encNat_mono h11
  have l12 := length_encNat_mono h12
  have l13 := length_encNat_mono h13
  have hexLen : (eISExtra ex).length ≤ 512 * ((encNat B).length + 1) + 256 := by
    enc_len [eISExtra_apply]
  have hprod : (encProd eKMPSState eISExtra (st, ex)).length =
      2 * (eKMPSState st).length + 1 + (eISExtra ex).length :=
    length_encProd eKMPSState eISExtra (st, ex)
  nlinarith

/-- One nondeterministic solver macro-step on aligned `modes 25..29, 31, 32, 36`:
- `mode 36`: nondeterministically selects escape-witness (`b = false`) vs IS counting (`b = true`).
- `mode 28`: unified `wStep = 0..t` stay-or-move path verifier (`phase = 0` escape, `1` IS,
  `2` final).
- `mode 29`: bit-by-bit vertex guesser (`dPow` nondeterministic bits, verifying `< K` and edge).
- `mode 27`: `mode 18` query return dispatcher (`qryTag = 0` edge, `1` rowSum, `2` IS edge,
  `3` acc).
- `mode 31`: deterministic row-sum loop (`∑ v, C u v`).
- `mode 25`/`26`: Immerman–Szelepcsényi outer `(t, v)` and inner `u` inductive-counting loops.
- `mode 32`: final verification loop over all `u ∈ reachFinset C iStart K`. -/
private def isSolveStepA (x : StepInput (KMPSState × ISExtra)) (b : Bool) :
    StepAction (KMPSState × ISExtra) :=
  let st := x.state.1
  let ex := x.state.2
  let K := st.params.kThr
  let go (st' : KMPSState) (ex' : ISExtra) : StepAction (KMPSState × ISExtra) :=
    .cont (st', ex') .stay false .stay
  let abort := go { st with
    head := { st.head with mode := 51 },
    comp := { st.comp with ans := false },
    stream := { st.stream with tBit := true } } isInitExtra
  if st.head.mode = 36 then
    if !b then
      go { st with head := { st.head with mode := 28 } }
        { isInitExtra with phase := 0, t := K, wCur := st.stream.iStart, wStep := 0 }
    else
      go { st with head := { st.head with mode := 25 } }
        { isInitExtra with
          phase := 1, t := 0, rCur := 1, rNext := 0, v := 0, u := 0,
          seen := 0, found := false }
  else if st.head.mode = 28 then
    if ex.wStep < ex.t then
      if !b then
        go st { ex with wStep := ex.wStep + 1 }
      else
        go { st with head := { st.head with mode := 29 } } { ex with guessVal := 0, guessBit := 0 }
    else if ex.phase = 0 then
      go { st with head := { st.head with mode := 31 } }
        { ex with u := ex.wCur, v := 0, rowSum := 0 }
    else if ex.wCur = ex.u then
      if ex.phase = 1 then
        if ex.u = ex.v then
          go { st with head := { st.head with mode := 26 } }
            { ex with seen := ex.seen + 1, found := true, u := ex.u + 1 }
        else
          go { st with
            head := { st.head with mode := 18 },
            query := { st.query with u := ex.u, v := ex.v } }
            { ex with seen := ex.seen + 1, qryTag := 2 }
      else
        go { st with head := { st.head with mode := 31 } }
          { ex with seen := ex.seen + 1, v := 0, rowSum := 0 }
    else
      abort
  else if st.head.mode = 29 then
    if ex.guessBit < st.params.dPow then
      go st { ex with
        guessVal := 2 * ex.guessVal + (if b then 1 else 0),
        guessBit := ex.guessBit + 1 }
    else if ex.guessVal < K then
      go { st with
        head := { st.head with mode := 18 },
        query := { st.query with u := ex.wCur, v := ex.guessVal } } { ex with qryTag := 0 }
    else
      abort
  else
    if ex.qryTag = 0 then
      if 0 < st.query.val then
        go { st with head := { st.head with mode := 28 } }
          { ex with wCur := ex.guessVal, wStep := ex.wStep + 1 }
      else
        abort
    else if ex.qryTag = 1 then
      go { st with head := { st.head with mode := 31 } }
        { ex with rowSum := ex.rowSum + st.query.val, v := ex.v + 1 }
    else if ex.qryTag = 2 then
      go { st with head := { st.head with mode := 26 } }
        { ex with found := ex.found || decide (0 < st.query.val), u := ex.u + 1 }
    else if st.query.val = 0 then
      go { st with head := { st.head with mode := 32 } } { ex with u := ex.u + 1 }
    else
      abort

private def isSolveStepB (x : StepInput (KMPSState × ISExtra)) (b : Bool) :
    StepAction (KMPSState × ISExtra) :=
  let st := x.state.1
  let ex := x.state.2
  let K := st.params.kThr
  let go (st' : KMPSState) (ex' : ISExtra) : StepAction (KMPSState × ISExtra) :=
    .cont (st', ex') .stay false .stay
  let abort := go { st with
    head := { st.head with mode := 51 },
    comp := { st.comp with ans := false },
    stream := { st.stream with tBit := true } } isInitExtra
  if st.head.mode = 31 then
    if ex.v < K then
      go { st with
        head := { st.head with mode := 18 },
        query := { st.query with u := ex.u, v := ex.v } } { ex with qryTag := 1 }
    else if ex.phase = 0 then
      if ex.rowSum < 2 then
        go { st with
          head := { st.head with mode := 51 },
          comp := { st.comp with ans := false },
          stream := { st.stream with tBit := false } } isInitExtra
      else
        abort
    else if ex.rowSum = 2 then
      go { st with
        head := { st.head with mode := 18 },
        query := { st.query with u := ex.u, v := K } } { ex with qryTag := 3 }
    else
      abort
  else if st.head.mode = 25 then
    if ex.t < K then
      if ex.v < K then
        go { st with head := { st.head with mode := 26 } }
          { ex with u := 0, seen := 0, found := false }
      else
        go st { ex with t := ex.t + 1, rCur := ex.rNext, rNext := 0, v := 0 }
    else
      go { st with head := { st.head with mode := 32 } } { ex with phase := 2, u := 0, seen := 0 }
  else if st.head.mode = 26 then
    if ex.u < K then
      if !b then
        go st { ex with u := ex.u + 1 }
      else
        go { st with head := { st.head with mode := 28 } }
          { ex with wCur := st.stream.iStart, wStep := 0 }
    else if ex.seen = ex.rCur then
      go { st with head := { st.head with mode := 25 } }
        { ex with rNext := ex.rNext + (if ex.found then 1 else 0), v := ex.v + 1 }
    else
      abort
  else if st.head.mode = 32 then
    if ex.u < K then
      if !b then
        go st { ex with u := ex.u + 1 }
      else
        go { st with head := { st.head with mode := 28 } }
          { ex with wCur := st.stream.iStart, wStep := 0 }
    else if ex.seen = ex.rCur then
      go { st with
        head := { st.head with mode := 51 },
        comp := { st.comp with ans := true },
        stream := { st.stream with tBit := true } } isInitExtra
    else
      abort
  else
    abort

/-- Nondeterministic solver transition on aligned `modes 25..29, 31, 32, 36`. -/
def isSolveStep (x : StepInput (KMPSState × ISExtra)) (b : Bool) :
    StepAction (KMPSState × ISExtra) :=
  let m := x.state.1.head.mode
  if m = 36 ∨ m = 28 ∨ m = 29 ∨ m = 27 then isSolveStepA x b else isSolveStepB x b

/-- Mode-36 equation for `isSolveStep`. -/
theorem isSolveStep_mode36 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 36) :
    let st := x.state.1
    isSolveStep x b =
      if !b then
        .cont ({ st with head := { st.head with mode := 28 } },
          { isInitExtra with
            phase := 0, t := st.params.kThr, wCur := st.stream.iStart, wStep := 0 })
          .stay false .stay
      else
        .cont ({ st with head := { st.head with mode := 25 } },
          { isInitExtra with
            phase := 1, t := 0, rCur := 1, rNext := 0, v := 0, u := 0,
            seen := 0, found := false }) .stay false .stay := by
  simp [isSolveStep, isSolveStepA, hm]

/-- Mode-28 equation for `isSolveStep` when `ex.wStep = ex.t` and `ex.phase ≠ 0`. -/
theorem isSolveStep_mode28_done {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 28) (hws : x.state.2.wStep = x.state.2.t)
    (hph : x.state.2.phase ≠ 0) :
    let st := x.state.1
    let ex := x.state.2
    isSolveStep x b =
      if ex.wCur = ex.u then
        if ex.phase = 1 then
          if ex.u = ex.v then
            .cont ({ st with head := { st.head with mode := 26 } },
              { ex with seen := ex.seen + 1, found := true, u := ex.u + 1 }) .stay false .stay
          else
            .cont ({ st with
                head := { st.head with mode := 18 },
                query := { st.query with u := ex.u, v := ex.v } },
              { ex with seen := ex.seen + 1, qryTag := 2 }) .stay false .stay
        else
          .cont ({ st with head := { st.head with mode := 31 } },
            { ex with seen := ex.seen + 1, v := 0, rowSum := 0 }) .stay false .stay
      else
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay := by
  simp [isSolveStep, isSolveStepA, hm, hws, hph]

/-- Mode-27 equation for `isSolveStep` when `ex.qryTag = 2`. -/
theorem isSolveStep_mode27_tag2 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 27) (htag : x.state.2.qryTag = 2) :
    let st := x.state.1
    let ex := x.state.2
    isSolveStep x b =
      .cont ({ st with head := { st.head with mode := 26 } },
        { ex with found := ex.found || decide (0 < st.query.val), u := ex.u + 1 })
        .stay false .stay := by
  simp [isSolveStep, isSolveStepA, hm, htag]

/-- Mode-27 equation for `isSolveStep` when `ex.qryTag = 3`. -/
theorem isSolveStep_mode27_tag3 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 27) (htag : x.state.2.qryTag = 3) :
    let st := x.state.1
    let ex := x.state.2
    isSolveStep x b =
      if st.query.val = 0 then
        .cont ({ st with head := { st.head with mode := 32 } },
          { ex with u := ex.u + 1 }) .stay false .stay
      else
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay := by
  simp [isSolveStep, isSolveStepA, hm, htag]

/-- Mode-31 equation for `isSolveStep` at `ex.v = K` with `ex.phase ≠ 0`. -/
theorem isSolveStep_mode31_done {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 31) (hv : x.state.2.v = x.state.1.params.kThr)
    (hph : x.state.2.phase ≠ 0) :
    let st := x.state.1
    let ex := x.state.2
    isSolveStep x b =
      if ex.rowSum = 2 then
        .cont ({ st with
            head := { st.head with mode := 18 },
            query := { st.query with u := ex.u, v := st.params.kThr } },
          { ex with qryTag := 3 }) .stay false .stay
      else
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay := by
  simp [isSolveStep, isSolveStepB, hm, hv, hph]

/-- Mode-25 equation for `isSolveStep`. -/
theorem isSolveStep_mode25 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 25) :
    let st := x.state.1
    let ex := x.state.2
    let K := st.params.kThr
    isSolveStep x b =
      if ex.t < K then
        if ex.v < K then
          .cont ({ st with head := { st.head with mode := 26 } },
            { ex with u := 0, seen := 0, found := false }) .stay false .stay
        else
          .cont (st, { ex with t := ex.t + 1, rCur := ex.rNext, rNext := 0, v := 0 })
            .stay false .stay
      else
        .cont ({ st with head := { st.head with mode := 32 } },
          { ex with phase := 2, u := 0, seen := 0 }) .stay false .stay := by
  simp [isSolveStep, isSolveStepB, hm]

/-- Mode-26 equation for `isSolveStep`. -/
theorem isSolveStep_mode26 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 26) :
    let st := x.state.1
    let ex := x.state.2
    let K := st.params.kThr
    isSolveStep x b =
      if ex.u < K then
        if !b then
          .cont (st, { ex with u := ex.u + 1 }) .stay false .stay
        else
          .cont ({ st with head := { st.head with mode := 28 } },
            { ex with wCur := st.stream.iStart, wStep := 0 }) .stay false .stay
      else if ex.seen = ex.rCur then
        .cont ({ st with head := { st.head with mode := 25 } },
          { ex with rNext := ex.rNext + (if ex.found then 1 else 0), v := ex.v + 1 })
          .stay false .stay
      else
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay := by
  simp [isSolveStep, isSolveStepB, hm]

/-- Mode-32 equation for `isSolveStep`. -/
theorem isSolveStep_mode32 {x : StepInput (KMPSState × ISExtra)} {b : Bool}
    (hm : x.state.1.head.mode = 32) :
    let st := x.state.1
    let ex := x.state.2
    let K := st.params.kThr
    isSolveStep x b =
      if ex.u < K then
        if !b then
          .cont (st, { ex with u := ex.u + 1 }) .stay false .stay
        else
          .cont ({ st with head := { st.head with mode := 28 } },
            { ex with wCur := st.stream.iStart, wStep := 0 }) .stay false .stay
      else if ex.seen = ex.rCur then
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := true },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay
      else
        .cont ({ st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := true } }, isInitExtra) .stay false .stay := by
  simp [isSolveStep, isSolveStepB, hm]

private theorem isSolveStepA_inSpace (b : Bool) :
    ComputableInSpaceWithOutput (fun x => isSolveStepA x b)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length := by
  have h1 := computableInSpace_kmpsExt_fst eISExtra
  have h2 := computableInSpace_kmpsExt_snd eISExtra
  have hcont := @computableInSpace_kmpsExt_cont _ eISExtra
  cases b <;> space [isSolveStepA, isInitExtra]

private theorem isSolveStepB_inSpace (b : Bool) :
    ComputableInSpaceWithOutput (fun x => isSolveStepB x b)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length := by
  have h1 := computableInSpace_kmpsExt_fst eISExtra
  have h2 := computableInSpace_kmpsExt_snd eISExtra
  have hcont := @computableInSpace_kmpsExt_cont _ eISExtra
  cases b <;> space [isSolveStepB, isInitExtra]

/-- Linear-space certificate for each branch `b : Bool` of `isSolveStep`. -/
theorem isSolveStep_inSpace (b : Bool) :
    ComputableInSpaceWithOutput (fun x => isSolveStep x b)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length := by
  let encP := encProd eKMPSState eISExtra
  have hst := computableInSpace_stepInput_state encP
  have h1 : ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × ISExtra) => x.state.1)
      (encStepInput encP) eKMPSState (fun x => (encStepInput encP x).length) :=
    ComputableInSpaceWithOutput.budget_comp_linear
      (ComputableInSpaceWithOutput.fst eKMPSState eISExtra) hst
  have hA := isSolveStepA_inSpace b
  have hB := isSolveStepB_inSpace b
  space [isSolveStep]

/-! ### Solver context, step helpers, and matrix/path/row-sum subroutines -/

/-- Bundled invariants for the catalytic Immerman–Szelepcsényi solver on a compressed active
slice. -/
structure ISCtx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w cat : List Bool) (s' c B L cTot : ℕ) (p : KMPSParams) (actOff : ℕ) : Prop where
  /-- Length of the catalytic tape. -/
  hlenCat : cat.length = cTot
  /-- Core KMPS parameter invariants. -/
  hp : KMPSCoreParamsOk M eS w s' c p B
  /-- Small-tree condition for the active catalytic slice. -/
  hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr
  /-- Active catalytic slice upper bound against register bound `B`. -/
  hoffB : actOff + c ≤ B
  /-- Active catalytic slice upper bound against total catalytic tape length `cTot`. -/
  hoffC : actOff + c ≤ cTot
  /-- Upper bound `2 ^ dPow ≤ 2 * kThr` ensuring bit-guessed indices stay within `B`. -/
  hdPow : 2 ^ p.dPow ≤ 2 * p.kThr
  /-- Lower bound `kThr ≤ 2 ^ dPow` ensuring every vertex `< kThr` has a `dPow`-bit expansion. -/
  hK_le : p.kThr ≤ 2 ^ p.dPow
  /-- Clean encoding-length budget `L`. -/
  hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L

/-- Nondeterministic catalytic step machine for the Immerman–Szelepcsényi solver. -/
@[expose] def isMach {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) :
    CatalyticNondetStepMachine (KMPSState × ISExtra) :=
  kmpsNondetExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) isInitExtra isSolveStep

/-- Base fields preserved identically across all solver transitions until exit at `mode 51`. -/
@[expose] def SameBase (st36 st : KMPSState) : Prop :=
  st.params = st36.params ∧ st.comp = st36.comp ∧ st.bits = st36.bits ∧
  st.stream = st36.stream ∧ st.pow = st36.pow ∧ st.rip = st36.rip

/-- Exit postcondition at aligned `mode 51` with `ex = isInitExtra` and `(tBit', ans')` satisfying
`P`. -/
@[expose] def Exit51 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ : ISCtx M eS w cat s' c B L cTot p actOff) (st36 : KMPSState)
    (P : Bool → Bool → Prop) (cfg : CatalyticStepCfg (KMPSState × ISExtra) w) : Prop :=
  ∃ (in2 cat2 : ℕ) (ans' tBit' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery)
    (hin2 : in2 < w.length + 2),
    cat2 ≤ cTot ∧ P tBit' ans' ∧
    let st51 : KMPSState :=
      { st36 with
        head := { st36.head with
          mode := 51, inPos := in2, tgtIn := in2, catPos := cat2, tgtCat := cat2 },
        comp := { st36.comp with ans := ans' },
        tour := tr2, query := q2, stream := { st36.stream with tBit := tBit' } }
    cfg = extCfg w st51 isInitExtra hin2 cat ∧ st51.Bounded B

/-- One solver macro-step equality for `isMach M eS` on an aligned solver configuration. -/
theorem is_step_eq {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {st st' : KMPSState} {ex ex' : ISExtra}
    {hin : st.head.inPos < w.length + 2} (b : Bool)
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st', ex') .stay false .stay)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl) :
    (isMach M eS).macroStepBit w b (extCfg w st ex hin cat) =
      extCfg w st' ex' (hin' ▸ hin) cat := by
  simp only [CatalyticNondetStepMachine.macroStepBit, CatalyticStepCfg.stepWith, isMach,
    kmpsNondetExtMachine, kmpsNondetExtStep, kmpsExtStep, extCfg, liftExtCfg, kmpsCfg,
    Option.map_some, hsol, ↓reduceIte, hstep, moveInputPos_stay, StepDir.toInt,
    Bool.false_eq_true, add_zero]
  congr 1
  · exact Fin.ext (by simp [hin'])
  · simp [hcat']

/-- Deterministic single-step `NondetReaches` wrapper when both choice bits agree. -/
theorem is_step_det {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff)
    {st st' : KMPSState} {ex ex' : ISExtra} {hin : st.head.inPos < w.length + 2}
    {P : CatalyticStepCfg (KMPSState × ISExtra) w → Prop}
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st', ex') .stay false .stay)
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl)
    (hnext : NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot P
        (extCfg w st' ex' (hin' ▸ hin) cat)) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot P
      (extCfg w st ex hin cat) := by
  refine NondetReaches.branch ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr hcat⟩
    (fun s hs => by
      simp only [extCfg, liftExtCfg, kmpsCfg, Option.map_some, Option.some.injEq] at hs
      subst hs; exact ⟨rfl, (length_isState_le hB hEx).trans ctx.hL⟩)
    rfl ?_ ?_
  · rw [is_step_eq false hsol (hstep false) hin' hcat']; exact hnext
  · rw [is_step_eq true hsol (hstep true) hin' hcat']; exact hnext

/-- Branching single-step `NondetReaches` wrapper for `isMach M eS`. -/
theorem is_step_branch {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff)
    {st stF stT : KMPSState} {ex exF exT : ISExtra} {hin : st.head.inPos < w.length + 2}
    {P : CatalyticStepCfg (KMPSState × ISExtra) w → Prop}
    (hsol : isKMPSExtSolverMode st = true)
    (hF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false = .cont (stF, exF) .stay false .stay)
    (hT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true = .cont (stT, exT) .stay false .stay)
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hinF : stF.head.inPos = st.head.inPos := by rfl)
    (hcatF : stF.head.catPos = st.head.catPos := by rfl)
    (hinT : stT.head.inPos = st.head.inPos := by rfl)
    (hcatT : stT.head.catPos = st.head.catPos := by rfl)
    (hnextF : NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot P
        (extCfg w stF exF (hinF ▸ hin) cat))
    (hnextT : NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot P
        (extCfg w stT exT (hinT ▸ hin) cat)) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot P
      (extCfg w st ex hin cat) := by
  refine NondetReaches.branch ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr hcat⟩
    (fun s hs => by
      simp only [extCfg, liftExtCfg, kmpsCfg, Option.map_some, Option.some.injEq] at hs
      subst hs; exact ⟨rfl, (length_isState_le hB hEx).trans ctx.hL⟩)
    rfl ?_ ?_
  · rw [is_step_eq false hsol hF hinF hcatF]; exact hnextF
  · rw [is_step_eq true hsol hT hinT hcatT]; exact hnextT

/-- Single-step exit into `Exit51 ctx st36 P` yielding both universal `NondetReaches` and
existential `NondetExists`. -/
theorem exit51_of_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff) {st36 st : KMPSState} {ex : ISExtra}
    {hin : st.head.inPos < w.length + 2} {P : Bool → Bool → Prop} (ans' tBit' : Bool)
    (hsb : SameBase st36 st) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcat : st.head.catPos ≤ cTot)
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hsol : isKMPSExtSolverMode st = true)
    (hP : P tBit' ans')
    (hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b =
      .cont ({ st with
        head := { st.head with mode := 51 },
        comp := { st.comp with ans := ans' },
        stream := { st.stream with tBit := tBit' } }, isInitExtra) .stay false .stay) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot (Exit51 ctx st36 P)
      (extCfg w st ex hin cat) ∧
    ∃ c51, Exit51 ctx st36 P c51 ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) c51 := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  let st51 : KMPSState :=
    { st with
      head := { st.head with mode := 51 },
      comp := { st.comp with ans := ans' },
      stream := { st.stream with tBit := tBit' } }
  have hstEq : st51 =
      { st36 with
        head := { st36.head with
          mode := 51, inPos := st.head.inPos, tgtIn := st.head.inPos,
          catPos := st.head.catPos, tgtCat := st.head.catPos },
        comp := { st36.comp with ans := ans' },
        tour := st.tour, query := st.query, stream := { st36.stream with tBit := tBit' } } := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pa, co, tr, bt, qy, sr, pw, rp⟩
    rcases st36 with ⟨⟨m3, ip3, ti3, cp3, tc3⟩, pa3, co3, tr3, bt3, qy3, sr3, pw3, rp3⟩
    rcases hsb with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only at hi hc; subst hi hc; rfl
  have hB51 : st51.Bounded B := hB.with_head_mode (by omega)
  have hexit : Exit51 ctx st36 P (extCfg w st51 isInitExtra hin cat) :=
    ⟨st.head.inPos, st.head.catPos, ans', tBit', st.tour, st.query, hin, hcat, hP,
      extCfg_congr_state hstEq isInitExtra hin hin cat, hstEq ▸ hB51⟩
  exact ⟨is_step_det ctx hsol hstep hB hEx hcat rfl rfl (.done hexit),
    _, hexit, .single false (is_step_eq false hsol (hstep false))⟩

/-- Shared matrix-entry query subroutine (`mode 18 → 27`) lifting `reaches_queryEntry_gen`
simultaneously into `NondetReaches` and `NondetExists`. -/
theorem is_querySub {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (u v : Fin p.kThr) (st : KMPSState) (ex ex18 : ISExtra)
    (hin : st.head.inPos < w.length + 2) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hEx18 : ex18.Bounded B)
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b =
      .cont ({ st with
        head := { st.head with mode := 18 },
        query := { st.query with u := u.val, v := v.val } }, ex18) .stay false .stay) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    ∃ (in27 cat27 : ℕ) (q27 : KMPSQuery) (tr27 : KMPSTour) (hin27 : in27 < w.length + 2),
      cat27 ≤ cTot ∧
      q27.val = ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr u v ∧
      let st27 := st.atMode 27 in27 cat27 q27 tr27
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (· = extCfg w st27 ex18 hin27 cat) (extCfg w st ex hin cat) ∧
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st27 ex18 hin27 cat) ∧
      st27.Bounded B := by
  intro cTot
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  let st18 : KMPSState :=
    { st with
      head := { st.head with mode := 18 },
      query := { st.query with u := u.val, v := v.val } }
  rcases hB.query_le with ⟨_, _, hq3, hq4, hq5, hq6⟩
  have hB18 : st18.Bounded B :=
    (hB.with_head_mode (by omega)).with_query (u.isLt.le.trans hKB) (v.isLt.le.trans hKB)
      hq3 hq4 hq5 hq6
  obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrGen, hB27⟩ :=
    reaches_queryEntry_gen (isKMPSGenLoopMachine_kmpsGenBaseMachine M eS
      (kmpsGenCatFactor k (Fintype.card State))).toIsKMPSCoreMachine st18 cat ctx.hlenCat
      (hp.symm ▸ ctx.hp) rfl (by dsimp only [st18]; rw [hp]; exact u.isLt.le)
      (by dsimp only [st18]; rw [hp]; exact v.isLt.le)
      (by simpa only [st18, hp, hoff] using ctx.hsmall)
      (by simpa only [st18, hoff] using ctx.hoffB)
      (by simpa only [st18, hoff] using ctx.hoffC) hB18 hin (hi ▸ hin) hcat (hc ▸ hcat)
  obtain ⟨hrTo, hrEx⟩ := kmpsNondetExt_ofGen (initEx := isInitExtra) (encEx := eISExtra)
    (solveStep := isSolveStep) ex18
    (fun st' hB' => (length_isState_le hB' hEx18).trans ctx.hL) hrGen
  have hcast : ∀ (K₁ K₂ : ℕ) (hK : K₁ = K₂) (a b : Fin K₂),
      ptmTreeMatrix M eS w s' c (catSlice cat st.comp.actOff c) K₁
        ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
      ptmTreeSub M eS w s' c (catSlice cat actOff c) K₂ a b := by
    rintro _ _ rfl a b; rw [hoff]; rfl
  refine ⟨in27, cat27, q27, tr27, hin27, hcat27,
    hval27.trans (hcast st.params.kThr p.kThr (congrArg KMPSParams.kThr hp) u v),
    is_step_det ctx hsol hstep hB hEx hcat rfl rfl hrTo,
    (NondetExists.single false (is_step_eq false hsol (hstep false))).trans hrEx, hB27⟩

/-- Shared accept-vector query subroutine (`mode 18 → 27`) lifting `reaches_queryEntry_gen`
simultaneously into `NondetReaches` and `NondetExists`. -/
theorem is_queryAccept {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (u : Fin p.kThr) (st : KMPSState) (ex ex18 : ISExtra)
    (hin : st.head.inPos < w.length + 2) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hEx18 : ex18.Bounded B)
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b =
      .cont ({ st with
        head := { st.head with mode := 18 },
        query := { st.query with u := u.val, v := p.kThr } }, ex18) .stay false .stay) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    ∃ (in27 cat27 : ℕ) (q27 : KMPSQuery) (tr27 : KMPSTour) (hin27 : in27 < w.length + 2),
      cat27 ≤ cTot ∧
      q27.val = ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr u ∧
      let st27 := st.atMode 27 in27 cat27 q27 tr27
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (· = extCfg w st27 ex18 hin27 cat) (extCfg w st ex hin cat) ∧
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st27 ex18 hin27 cat) ∧
      st27.Bounded B := by
  intro cTot
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  let st18 : KMPSState :=
    { st with
      head := { st.head with mode := 18 },
      query := { st.query with u := u.val, v := p.kThr } }
  rcases hB.query_le with ⟨_, _, hq3, hq4, hq5, hq6⟩
  have hB18 : st18.Bounded B :=
    (hB.with_head_mode (by omega)).with_query (u.isLt.le.trans hKB) hKB hq3 hq4 hq5 hq6
  obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrGen, hB27⟩ :=
    reaches_queryEntry_gen (isKMPSGenLoopMachine_kmpsGenBaseMachine M eS
      (kmpsGenCatFactor k (Fintype.card State))).toIsKMPSCoreMachine st18 cat ctx.hlenCat
      (hp.symm ▸ ctx.hp) rfl (by dsimp only [st18]; rw [hp]; exact u.isLt.le)
      (by dsimp only [st18]; rw [hp])
      (by simpa only [st18, hp, hoff] using ctx.hsmall)
      (by simpa only [st18, hoff] using ctx.hoffB)
      (by simpa only [st18, hoff] using ctx.hoffC) hB18 hin (hi ▸ hin) hcat (hc ▸ hcat)
  obtain ⟨hrTo, hrEx⟩ := kmpsNondetExt_ofGen (initEx := isInitExtra) (encEx := eISExtra)
    (solveStep := isSolveStep) ex18
    (fun st' hB' => (length_isState_le hB' hEx18).trans ctx.hL) hrGen
  have hcast : ∀ (K₁ K₂ : ℕ) (hK : K₁ = K₂) (a : Fin K₂),
      ptmTreeMatrix M eS w s' c (catSlice cat st.comp.actOff c) K₁
        ⟨a.val, by omega⟩ ⟨K₂, by omega⟩ =
      ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) K₂ a := by
    rintro _ _ rfl a; rw [hoff]; rfl
  refine ⟨in27, cat27, q27, tr27, hin27, hcat27,
    hval27.trans (hcast st.params.kThr p.kThr (congrArg KMPSParams.kThr hp) u),
    is_step_det ctx hsol hstep hB hEx hcat rfl rfl hrTo,
    (NondetExists.single false (is_step_eq false hsol (hstep false))).trans hrEx, hB27⟩

/-! ### Subroutine A: Bit-by-bit vertex guesser (`mode 29`) -/

/-- Universal soundness and termination of `mode 29`: guessing `dPow` bits either aborts cleanly
into `Exit51 (tBit = true ∧ ans = false)` or advances to `mode 28` with a verified outgoing edge
`0 < C cur nxt`. -/
private theorem is_guessVertex_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (cur : Fin p.kThr) (st : KMPSState) (ex : ISExtra)
    (hin : st.head.inPos < w.length + 2) (hsb : SameBase st36 st)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm29 : st.head.mode = 29) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hwCur : ex.wCur = cur.val)
    (hwStep : ex.wStep < p.kThr) (hgb0 : ex.guessBit = 0) (hgv0 : ex.guessVal = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨
        ∃ (nxt : Fin p.kThr) (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour)
          (hin2 : in2 < w.length + 2),
          cat2 ≤ cTot ∧ 0 < C cur nxt ∧
          let st' := st.atMode 28 in2 cat2 q2 tr2
          let ex' : ISExtra :=
            { ex with
              wCur := nxt.val, wStep := ex.wStep + 1,
              guessVal := nxt.val, guessBit := p.dPow, qryTag := 0 }
          cfg = extCfg w st' ex' hin2 cat ∧ st'.Bounded B ∧ ex'.Bounded B)
      (extCfg w st ex hin cat) := by
  intro cTot C
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h2KB : 2 * p.kThr ≤ B := ctx.hp.two_kThr_le_B
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hdB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans (ctx.hdPow.trans h2KB)
  have hloop : ∀ (rem gb gv : ℕ), gb + rem = p.dPow → gv < 2 ^ gb →
      let exG : ISExtra := { ex with guessVal := gv, guessBit := gb }
      exG.Bounded B →
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨
          ∃ (nxt : Fin p.kThr) (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour)
            (hin2 : in2 < w.length + 2),
            cat2 ≤ cTot ∧ 0 < C cur nxt ∧
            let st' := st.atMode 28 in2 cat2 q2 tr2
            let ex' : ISExtra :=
              { ex with
                wCur := nxt.val, wStep := ex.wStep + 1,
                guessVal := nxt.val, guessBit := p.dPow, qryTag := 0 }
            cfg = extCfg w st' ex' hin2 cat ∧ st'.Bounded B ∧ ex'.Bounded B)
        (extCfg w st exG hin cat) := by
    intro rem
    induction rem with
    | zero =>
      intro gb gv hgb hgv exG hExG
      have hgbEq : gb = p.dPow := by omega
      have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm29]
      by_cases hlt : gv < p.kThr
      · let nxt : Fin p.kThr := ⟨gv, hlt⟩
        let ex18 : ISExtra := { exG with qryTag := 0 }
        obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, _, hB27⟩ :=
          is_querySub ctx cur nxt st exG ex18 hin hp hoff hi hc hcat hB hExG
            { hExG with qryTag := Nat.zero_le _ } hsol
            (fun b => by simp [isSolveStep, isSolveStepA, hm29, hp, exG, hgbEq, hlt, hwCur, ex18,
              nxt])
        let st27 := st.atMode 27 in27 cat27 q27 tr27
        have hsol27 : isKMPSExtSolverMode st27 = true := by simp [isKMPSExtSolverMode, st27]
        have hsb27 : SameBase st36 st27 := hsb
        refine hrQ.bind fun _ hEq => ?_
        rw [hEq]
        by_cases hpos : 0 < q27.val
        · let st28 := st.atMode 28 in27 cat27 q27 tr27
          let ex28 : ISExtra :=
            { ex with
              wCur := nxt.val, wStep := ex.wStep + 1,
              guessVal := nxt.val, guessBit := p.dPow, qryTag := 0 }
          refine is_step_det ctx (st := st27) (st' := st28) (ex := ex18) (ex' := ex28) hsol27
            (fun b => by simp [isSolveStep, isSolveStepA, st27, st28, ex18, exG, ex28, hpos, hgbEq,
              nxt, KMPSState.atMode])
            hB27 { hExG with qryTag := Nat.zero_le _ } hcat27 rfl rfl (.done (Or.inr
              ⟨nxt, in27, cat27, q27, tr27, hin27, hcat27, by dsimp only [C]; rwa [← hval27], rfl,
                hB27.with_head_mode (by omega),
                { hEx with
                  wCur := hlt.le.trans hKB, wStep := by dsimp only [ex28]; omega,
                  guessVal := hlt.le.trans hKB, guessBit := hdB, qryTag := Nat.zero_le _ }⟩))
        · exact (exit51_of_step ctx (st36 := st36) (st := st27) (ex := ex18) false true hsb27 rfl
            rfl hcat27 hB27 { hExG with qryTag := Nat.zero_le _ } hsol27 (P := fun tb a =>
              tb = true ∧ a = false) ⟨rfl, rfl⟩
            (fun b => by simp [isSolveStep, isSolveStepA, st27, ex18, hpos])).1.weaken
            fun _ h => Or.inl h
      · exact (exit51_of_step ctx (st36 := st36) (st := st) (ex := exG) false true hsb hi hc hcat
          hB hExG hsol (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩
          (fun b => by simp [isSolveStep, isSolveStepA, hm29, hp, exG, hgbEq, hlt])).1.weaken
          fun _ h => Or.inl h
    | succ rem ih =>
      intro gb gv hgb hgv exG hExG
      have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm29]
      have hpow : 2 ^ (gb + 1) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega : gb + 1 ≤ p.dPow)).trans
          (ctx.hdPow.trans h2KB)
      have hgvF : 2 * gv < 2 ^ (gb + 1) := by rw [pow_succ]; omega
      have hgvT : 2 * gv + 1 < 2 ^ (gb + 1) := by rw [pow_succ]; omega
      refine is_step_branch ctx (st := st) (stF := st) (stT := st) (ex := exG)
        (exF := { ex with guessVal := 2 * gv, guessBit := gb + 1 })
        (exT := { ex with guessVal := 2 * gv + 1, guessBit := gb + 1 }) hsol
        (by simp [isSolveStep, isSolveStepA, hm29, hp, exG, show gb < p.dPow by omega])
        (by simp [isSolveStep, isSolveStepA, hm29, hp, exG, show gb < p.dPow by omega])
        hB hExG hcat rfl rfl rfl rfl
        (ih (gb + 1) (2 * gv) (by omega) hgvF
          { hEx with guessVal := hgvF.le.trans hpow, guessBit := by dsimp only; omega })
        (ih (gb + 1) (2 * gv + 1) (by omega) hgvT
          { hEx with guessVal := hgvT.le.trans hpow, guessBit := by dsimp only; omega })
  have hexEq : ex = { ex with guessVal := 0, guessBit := 0 } := by
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, gv, gb, _, _, _⟩
    dsimp only at hgb0 hgv0; subst hgb0 hgv0; rfl
  rw [hexEq]
  exact hloop p.dPow 0 0 (Nat.zero_add _) (by decide) (hexEq ▸ hEx)

/-- Existential completeness of `mode 29`: given any `nxt : Fin K` with `0 < C cur nxt`, feeding
the MSB-first `dPow`-bit binary expansion of `nxt.val` reaches `mode 28` with `wCur := nxt` and
`wStep + 1`. -/
private theorem is_guessVertex_complete {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (cur nxt : Fin p.kThr)
    (hedge : 0 < ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr cur nxt)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm29 : st.head.mode = 29) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hwCur : ex.wCur = cur.val)
    (hwStep : ex.wStep < p.kThr) (hgb0 : ex.guessBit = 0) (hgv0 : ex.guessVal = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
      cat2 ≤ cTot ∧
      let st' := st.atMode 28 in2 cat2 q2 tr2
      let ex' : ISExtra :=
        { ex with
          wCur := nxt.val, wStep := ex.wStep + 1,
          guessVal := nxt.val, guessBit := p.dPow, qryTag := 0 }
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st' ex' hin2 cat) ∧
      st'.Bounded B ∧ ex'.Bounded B := by
  intro cTot
  have h2KB : 2 * p.kThr ≤ B := ctx.hp.two_kThr_le_B
  have hKB : p.kThr ≤ B := (Nat.le_mul_of_pos_left _ (by decide)).trans h2KB
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hdB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans (ctx.hdPow.trans h2KB)
  have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm29]
  have hbits : ∀ (gb : ℕ), gb ≤ p.dPow →
      NondetExists (isMach M eS) w (extCfg w st ex hin cat)
        (extCfg w st { ex with guessVal := nxt.val / 2 ^ (p.dPow - gb), guessBit := gb }
          hin cat) := by
    intro gb
    induction gb with
    | zero =>
      intro _
      have hdiv : nxt.val / 2 ^ (p.dPow - 0) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le nxt.isLt (by simpa using ctx.hK_le))
      have hEq : { ex with guessVal := nxt.val / 2 ^ (p.dPow - 0), guessBit := 0 } = ex := by
        rw [hdiv]
        cases ex
        dsimp only at hgv0 hgb0
        simp [hgv0, hgb0]
      rw [hEq]
      exact .refl _
    | succ gb ih =>
      intro hle
      have hprev := ih (by omega)
      let bit : Bool := decide ((nxt.val / 2 ^ (p.dPow - (gb + 1))) % 2 = 1)
      have hstepDiv : 2 * (nxt.val / 2 ^ (p.dPow - gb)) + (if bit then 1 else 0) =
          nxt.val / 2 ^ (p.dPow - (gb + 1)) := by
        have h1 : p.dPow - gb = (p.dPow - (gb + 1)) + 1 := by omega
        rw [h1, pow_succ, ← Nat.div_div_eq_div_mul]
        dsimp only [bit]
        by_cases hodd : (nxt.val / 2 ^ (p.dPow - (gb + 1))) % 2 = 1 <;> simp [hodd] <;> omega
      refine hprev.trans (.single bit (is_step_eq bit hsol ?_))
      simp only [isSolveStep, isSolveStepA, hm29, hp, show gb < p.dPow by omega, ↓reduceIte,
        hstepDiv]
      rfl
  have hEndBits := hbits p.dPow le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hEndBits
  let exG : ISExtra := { ex with guessVal := nxt.val, guessBit := p.dPow }
  let ex18 : ISExtra := { exG with qryTag := 0 }
  have hExG : exG.Bounded B := { hEx with guessVal := nxt.isLt.le.trans hKB, guessBit := hdB }
  obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, _, hrQ, hB27⟩ :=
    is_querySub ctx cur nxt st exG ex18 hin hp hoff hi hc hcat hB hExG
      { hExG with qryTag := Nat.zero_le _ } hsol
      (fun b => by simp [isSolveStep, isSolveStepA, hm29, hp, exG, nxt.isLt, hwCur, ex18])
  let st27 := st.atMode 27 in27 cat27 q27 tr27
  let st28 := st.atMode 28 in27 cat27 q27 tr27
  let ex28 : ISExtra :=
    { ex with
      wCur := nxt.val, wStep := ex.wStep + 1,
      guessVal := nxt.val, guessBit := p.dPow, qryTag := 0 }
  have hr28 : NondetExists (isMach M eS) w (extCfg w st27 ex18 hin27 cat)
      (extCfg w st28 ex28 hin27 cat) :=
    .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st27])
      (by simp [isSolveStep, isSolveStepA, st27, st28, ex18, exG, ex28, hval27 ▸ hedge,
        KMPSState.atMode]))
  exact ⟨in27, cat27, q27, tr27, hin27, hcat27, (hEndBits.trans hrQ).trans hr28,
    hB27.with_head_mode (by omega),
    { hEx with
      wCur := nxt.isLt.le.trans hKB, wStep := by dsimp only [ex28]; omega,
      guessVal := nxt.isLt.le.trans hKB, guessBit := hdB, qryTag := Nat.zero_le _ }⟩

/-! ### Subroutine B: Unified path verifier (`mode 28` from `wStep = 0` to `wStep = t`) -/

/-- Universal soundness and termination of the `mode 28` path-guessing loop (`wStep = 0..t`):
every branch either aborts to `Exit51 (tBit = true ∧ ans = false)` or reaches aligned `mode 28`
with `wStep = t` and `wCur ∈ reachFinset C iStart t`. -/
theorem is_path_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (htK : t ≤ p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm28 : st.head.mode = 28) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B)
    (htEx : ex.t = t) (hwCur : ex.wCur = iStart.val) (hwStep : ex.wStep = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨
        ∃ (cur : Fin p.kThr) (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour)
          (gv2 gb2 qt2 : ℕ) (hin2 : in2 < w.length + 2),
          cat2 ≤ cTot ∧ cur ∈ reachFinset C iStart t ∧
          let st' := st.atMode 28 in2 cat2 q2 tr2
          let ex' : ISExtra :=
            { ex with
              wCur := cur.val, wStep := t,
              guessVal := gv2, guessBit := gb2, qryTag := qt2 }
          cfg = extCfg w st' ex' hin2 cat ∧ st'.Bounded B ∧ ex'.Bounded B)
      (extCfg w st ex hin cat) := by
  intro cTot C
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hloop : ∀ (rem ws : ℕ), ws + rem = t →
      ∀ (cur : Fin p.kThr), cur ∈ reachFinset C iStart ws →
      ∀ (stM : KMPSState) (exM : ISExtra) (hinM : stM.head.inPos < w.length + 2),
        SameBase st36 stM → stM.params = p → stM.comp.actOff = actOff →
        stM.head.mode = 28 → stM.head.inPos = stM.head.tgtIn → stM.head.catPos = stM.head.tgtCat →
        stM.head.catPos ≤ cTot → stM.Bounded B → exM.Bounded B →
        exM.phase = ex.phase → exM.t = t → exM.rCur = ex.rCur → exM.rNext = ex.rNext →
        exM.v = ex.v → exM.u = ex.u → exM.seen = ex.seen → exM.rowSum = ex.rowSum →
        exM.found = ex.found → exM.wCur = cur.val → exM.wStep = ws →
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
          (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨
            ∃ (cur' : Fin p.kThr) (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour)
              (gv2 gb2 qt2 : ℕ) (hin2 : in2 < w.length + 2),
              cat2 ≤ cTot ∧ cur' ∈ reachFinset C iStart t ∧
              let st' := stM.atMode 28 in2 cat2 q2 tr2
              let ex' : ISExtra :=
                { ex with
                  wCur := cur'.val, wStep := t,
                  guessVal := gv2, guessBit := gb2, qryTag := qt2 }
              cfg = extCfg w st' ex' hin2 cat ∧ st'.Bounded B ∧ ex'.Bounded B)
          (extCfg w stM exM hinM cat) := by
    intro rem
    induction rem with
    | zero =>
      intro ws hws cur hcur stM exM hinM _ _ _ hmM hiM hcM hcatM hBM hExM
        hph htM hrC hrN hv hu hse hrs hf hwc hwsM
      have hwsEq : ws = t := by omega
      have hstEq := stM.with_head_eq_self hmM hiM hcM
      have hexEq : exM = { ex with
          wCur := cur.val, wStep := t, guessVal := exM.guessVal,
          guessBit := exM.guessBit, qryTag := exM.qryTag } := by
        cases exM; cases ex; dsimp only at hph htM hrC hrN hv hu hse hrs hf hwc hwsM htEx
        subst hph htM hrC hrN hv hu hse hrs hf hwc hwsM hwsEq htEx; rfl
      refine .done (Or.inr ⟨cur, stM.head.inPos, stM.head.catPos, stM.query, stM.tour,
        exM.guessVal, exM.guessBit, exM.qryTag, hinM, hcatM, hwsEq ▸ hcur, ?_,
        hstEq.symm ▸ hBM, hexEq ▸ hExM⟩)
      rw [← hexEq]
      exact (extCfg_congr_state hstEq exM hinM hinM cat).symm
    | succ rem ih =>
      intro ws hws cur hcur stM exM hinM hsbM hpM hoffM hmM hiM hcM hcatM hBM hExM
        hph htM hrC hrN hv hu hse hrs hf hwc hwsM
      have hsol : isKMPSExtSolverMode stM = true := by simp [isKMPSExtSolverMode, hiM, hcM, hmM]
      have hlt : ws < t := by omega
      let st29 := { stM with head := { stM.head with mode := 29 } }
      let exF : ISExtra := { exM with wStep := ws + 1 }
      let exT : ISExtra := { exM with guessVal := 0, guessBit := 0 }
      have hcurStay : cur ∈ reachFinset C iStart (ws + 1) :=
        (mem_reachFinset_succ_iff C iStart ws cur).mpr ⟨cur, hcur, Or.inl rfl⟩
      refine is_step_branch ctx (st := stM) (stF := stM) (stT := st29) (ex := exM)
        (exF := exF) (exT := exT) hsol
        (by simp [isSolveStep, isSolveStepA, hmM, htM, hwsM, hlt, exF])
        (by simp [isSolveStep, isSolveStepA, hmM, htM, hwsM, hlt, st29, exT])
        hBM hExM hcatM rfl rfl rfl rfl ?_ ?_
      · exact ih (ws + 1) (by omega) cur hcurStay stM exF hinM hsbM hpM hoffM hmM hiM hcM hcatM
          hBM { hExM with wStep := by dsimp only [exF]; omega } hph htM hrC hrN hv hu hse hrs hf
          hwc rfl
      · refine (is_guessVertex_sound ctx st36 cur st29 exT hinM hsbM hpM hoffM rfl hiM hcM hcatM
          (hBM.with_head_mode (by omega))
          { hExM with guessVal := Nat.zero_le _, guessBit := Nat.zero_le _ } hwc
          (by dsimp only [exT]; omega) rfl rfl).bind fun cfg hres => ?_
        rcases hres with hAb | ⟨nxt, in2, cat2, q2, tr2, hin2, hcat2, hedge, hcfg, hB2, hEx2⟩
        · exact .done (Or.inl hAb)
        · rw [hcfg]
          have hnxt : nxt ∈ reachFinset C iStart (ws + 1) :=
            (mem_reachFinset_succ_iff C iStart ws nxt).mpr ⟨cur, hcur, Or.inr hedge⟩
          exact ih (ws + 1) (by omega) nxt hnxt (st29.atMode 28 in2 cat2 q2 tr2) _ hin2 hsbM hpM
            hoffM rfl rfl rfl hcat2 hB2 hEx2 hph htM hrC hrN hv hu hse hrs hf rfl
            (by simp [exT, hwsM])
  exact hloop t 0 (Nat.zero_add t) iStart (by simp) st ex hin hsb hp hoff hm28 hi hc hcat hB hEx
    rfl htEx rfl rfl rfl rfl rfl rfl rfl hwCur hwStep

/-- Existential completeness of the `mode 28` path-guessing loop: given
`target ∈ reachFinset C iStart t`, there is a bit sequence reaching aligned `mode 28` with
`wStep = t` and `wCur = target`. -/
theorem is_path_complete {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (iStart target : Fin p.kThr) (t : ℕ) (htK : t ≤ p.kThr)
    (htgt : target ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm28 : st.head.mode = 28) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B)
    (htEx : ex.t = t) (hwCur : ex.wCur = iStart.val) (hwStep : ex.wStep = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (gv2 gb2 qt2 : ℕ)
      (hin2 : in2 < w.length + 2),
      cat2 ≤ cTot ∧
      let st' := st.atMode 28 in2 cat2 q2 tr2
      let ex' : ISExtra :=
        { ex with
          wCur := target.val, wStep := t,
          guessVal := gv2, guessBit := gb2, qryTag := qt2 }
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st' ex' hin2 cat) ∧
      st'.Bounded B ∧ ex'.Bounded B := by
  intro cTot
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  obtain ⟨r, hr_le, hpos⟩ := (mem_reachFinset_iff C iStart t target).mp htgt
  have hwalk : ∀ (m : ℕ) (hm : m ≤ t) (v : Fin p.kThr), 0 < (C ^ m) iStart v →
      ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (gv2 gb2 qt2 : ℕ)
        (hin2 : in2 < w.length + 2),
        cat2 ≤ cTot ∧
        let st' := st.atMode 28 in2 cat2 q2 tr2
        let ex' : ISExtra :=
          { ex with
            wCur := v.val, wStep := m,
            guessVal := gv2, guessBit := gb2, qryTag := qt2 }
        NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st' ex' hin2 cat) ∧
        st'.Bounded B ∧ ex'.Bounded B := by
    intro m
    induction m with
    | zero =>
      intro _ v hv
      have hveq : iStart = v := (matPow_pos_zero C iStart v).mp hv
      subst hveq
      have hstEq := st.with_head_eq_self hm28 hi hc
      have hexEq : { ex with
          wCur := iStart.val, wStep := 0, guessVal := ex.guessVal,
          guessBit := ex.guessBit, qryTag := ex.qryTag } = ex := by
        cases ex; dsimp only at hwCur hwStep; subst hwCur hwStep; rfl
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, ex.guessVal, ex.guessBit,
        ex.qryTag, hin, hcat, ?_, hstEq.symm ▸ hB, hexEq.symm ▸ hEx⟩
      rw [hexEq, extCfg_congr_state hstEq ex hin hin cat]; exact .refl _
    | succ m ih =>
      intro hm v hv
      obtain ⟨u, hu, hedge⟩ := (matPow_pos_succ C m iStart v).mp hv
      obtain ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hr1, hB1, hEx1⟩ :=
        ih (by omega) u hu
      let st1 := st.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex with
          wCur := u.val, wStep := m,
          guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      let st29 := { st1 with head := { st1.head with mode := 29 } }
      let ex29 : ISExtra := { ex1 with guessVal := 0, guessBit := 0 }
      have hrMove : NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat)
          (extCfg w st29 ex29 hin1 cat) :=
        .single true (is_step_eq true (by simp [isKMPSExtSolverMode, st1])
          (by simp [isSolveStep, isSolveStepA, st1, ex1, htEx, show m < t by omega, st29, ex29]))
      obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, hrG, hB2, hEx2⟩ :=
        is_guessVertex_complete ctx u v hedge st29 ex29 hin1 hp hoff rfl rfl rfl hcat1
          (hB1.with_head_mode (by omega))
          { hEx1 with guessVal := Nat.zero_le _, guessBit := Nat.zero_le _ }
          rfl (by dsimp only [ex29, ex1]; omega) rfl rfl
      exact ⟨in2, cat2, q2, tr2, v.val, p.dPow, 0, hin2, hcat2,
        (hr1.trans hrMove).trans hrG, hB2, hEx2⟩
  obtain ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hr1, hB1, hEx1⟩ :=
    hwalk r hr_le target hpos
  have hpad : ∀ (pad : ℕ) (hpad : r + pad ≤ t),
      let st1 := st.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex with
          wCur := target.val, wStep := r + pad,
          guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st1 ex1 hin1 cat) ∧
      ex1.Bounded B := by
    intro pad
    induction pad with
    | zero => intro _; exact ⟨hr1, hEx1⟩
    | succ pad ih =>
      intro hp'
      obtain ⟨hrP, hExP⟩ := ih (by omega)
      let st1 := st.atMode 28 in1 cat1 q1 tr1
      let exP : ISExtra :=
        { ex with
          wCur := target.val, wStep := r + pad,
          guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      have hstP : NondetExists (isMach M eS) w (extCfg w st1 exP hin1 cat)
          (extCfg w st1 { exP with wStep := r + (pad + 1) } hin1 cat) :=
        .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st1])
          (by simp [isSolveStep, isSolveStepA, st1, exP, htEx, show r + pad < t by omega,
            Nat.add_assoc]))
      exact ⟨hrP.trans hstP, { hExP with wStep := by dsimp only; omega }⟩
  obtain ⟨hrF, hExF⟩ := hpad (t - r) (by omega)
  rw [show r + (t - r) = t by omega] at hrF hExF
  exact ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hrF, hB1, hExF⟩

/-! ### Subroutine C: Unified deterministic row-sum loop (`mode 31`) -/

/-- Unified deterministic row-sum loop (`mode 31`, `v = 0..K`) accumulating `∑ v, C u v`,
yielding both `NondetReaches` and `NondetExists`. -/
theorem is_rowSum {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (u : Fin p.kThr) (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm31 : st.head.mode = 31) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B)
    (hu : ex.u = u.val) (hv0 : ex.v = 0) (hrs0 : ex.rowSum = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
      cat2 ≤ cTot ∧
      let st' := st.atMode 31 in2 cat2 q2 tr2
      let ex' : ISExtra :=
        { ex with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C u v, qryTag := 1 }
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (· = extCfg w st' ex' hin2 cat) (extCfg w st ex hin cat) ∧
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st' ex' hin2 cat) ∧
      st'.Bounded B ∧ ex'.Bounded B := by
  intro cTot C
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hrowLe2 : ∑ v : Fin p.kThr, C u v ≤ 2 :=
    ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr u
  have hiter : ∀ (j : ℕ), j ≤ p.kThr →
      ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (qt2 : ℕ) (hin2 : in2 < w.length + 2),
        cat2 ≤ cTot ∧ (0 < j → qt2 = 1) ∧
        let st' := st.atMode 31 in2 cat2 q2 tr2
        let ex' : ISExtra :=
          { ex with
            v := j,
            rowSum := ∑ v : Fin p.kThr, if v.val < j then C u v else 0,
            qryTag := qt2 }
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
          (· = extCfg w st' ex' hin2 cat) (extCfg w st ex hin cat) ∧
        NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st' ex' hin2 cat) ∧
        st'.Bounded B ∧ ex'.Bounded B := by
    intro j
    induction j with
    | zero =>
      intro _
      have hstEq := st.with_head_eq_self hm31 hi hc
      have hexEq : { ex with
          v := 0, rowSum := ∑ v : Fin p.kThr, if v.val < 0 then C u v else 0,
          qryTag := ex.qryTag } = ex := by
        cases ex; dsimp only at hv0 hrs0; subst hv0 hrs0
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, ex.qryTag, hin, hcat,
        fun h => absurd h (Nat.not_lt_zero _), ?_, ?_, hstEq.symm ▸ hB, hexEq.symm ▸ hEx⟩
      · rw [hexEq, extCfg_congr_state hstEq ex hin hin cat]; exact .done rfl
      · rw [hexEq, extCfg_congr_state hstEq ex hin hin cat]; exact .refl _
    | succ j ih =>
      intro hj
      obtain ⟨in1, cat1, q1, tr1, qt1, hin1, hcat1, _, hrTo1, hrEx1, hB1, hEx1⟩ := ih (by omega)
      let st1 := st.atMode 31 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex with
          v := j,
          rowSum := ∑ v : Fin p.kThr, if v.val < j then C u v else 0,
          qryTag := qt1 }
      let ex18 : ISExtra := { ex1 with qryTag := 1 }
      have hEx18 : ex18.Bounded B := { hEx1 with qryTag := by dsimp only [ex18]; omega }
      obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQTo, hrQEx, hB27⟩ :=
        is_querySub ctx u ⟨j, by omega⟩ st1 ex1 ex18 hin1 hp hoff rfl rfl hcat1
          hB1 hEx1 hEx18 (by simp [isKMPSExtSolverMode, st1])
          (fun b => by simp [isSolveStep, isSolveStepB, st1, ex1, ex18, hp,
            show j < p.kThr by omega, hu])
      let st27 := st1.atMode 27 in27 cat27 q27 tr27
      let st31' := st.atMode 31 in27 cat27 q27 tr27
      have hsum : (∑ v : Fin p.kThr, if v.val < j then C u v else 0) + q27.val =
          ∑ v : Fin p.kThr, if v.val < j + 1 then C u v else 0 := by
        rw [hval27]; exact sum_fin_ite_lt_succ (fun v => C u v) (by omega)
      let ex2 : ISExtra :=
        { ex with
          v := j + 1,
          rowSum := ∑ v : Fin p.kThr, if v.val < j + 1 then C u v else 0,
          qryTag := 1 }
      have hsumLe2 : (∑ v : Fin p.kThr, if v.val < j + 1 then C u v else 0) ≤ 2 :=
        (Finset.sum_le_sum fun v _ => by split_ifs <;> omega).trans hrowLe2
      have hstep27 : ∀ b, isSolveStep ⟨(st27, ex18), inputSymAt w ⟨in27, hin27⟩,
          catalyticTape cat (cat27 : ℤ)⟩ b = .cont (st31', ex2) .stay false .stay := fun b => by
        simp [isSolveStep, isSolveStepA, st27, st31', st1, ex18, ex1, ex2, hsum, KMPSState.atMode]
      have hsol27 : isKMPSExtSolverMode st27 = true := by simp [isKMPSExtSolverMode, st27]
      refine ⟨in27, cat27, q27, tr27, 1, hin27, hcat27, fun _ => rfl,
        hrTo1.bind fun _ hEq1 => (hEq1 ▸ hrQTo).bind fun _ hEq2 => hEq2 ▸
          is_step_det ctx hsol27 hstep27 hB27 hEx18 hcat27 rfl rfl (.done rfl),
        (hrEx1.trans hrQEx).trans (.single false (is_step_eq false hsol27 (hstep27 false))),
        hB27.with_head_mode (by omega),
        { hEx1 with
          v := by dsimp only [ex2]; omega,
          rowSum := by dsimp only [ex2]; omega,
          qryTag := by dsimp only [ex2]; omega }⟩
  have hKpos : 0 < p.kThr := lt_of_lt_of_le (Nat.two_pow_pos p.b) ctx.hp.two_pow_b_le
  obtain ⟨in2, cat2, q2, tr2, qt2, hin2, hcat2, hqt, hrTo, hrEx, hB2, hEx2⟩ := hiter p.kThr le_rfl
  have hqt1 : qt2 = 1 := hqt hKpos
  have hfullSum : (∑ v : Fin p.kThr, if v.val < p.kThr then C u v else 0) =
      ∑ v : Fin p.kThr, C u v := Finset.sum_congr rfl fun v _ => by simp [v.isLt]
  rw [hqt1, hfullSum] at hrTo hrEx hEx2
  exact ⟨in2, cat2, q2, tr2, hin2, hcat2, hrTo, hrEx, hB2, hEx2⟩

/-! ### Subroutine D: Escape branch (`mode 36` with `b = false`) -/

/-- Universal soundness and existential completeness of the `b = false` escape-witness branch:
sets `tBit := false` (and `ans := false`) if and only if it finds a reachable vertex `u` with
`∑ v, C u v < 2`. -/
theorem is_escape_branch {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (iStart : Fin p.kThr) (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hp : st36.params = p) (hoff : st36.comp.actOff = actOff)
    (hi : st36.head.inPos = st36.head.tgtIn) (hc : st36.head.catPos = st36.head.tgtCat)
    (hcat : st36.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st36.Bounded B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let st28 := { st36 with head := { st36.head with mode := 28 } }
    let ex0 : ISExtra :=
      { isInitExtra with phase := 0, t := p.kThr, wCur := iStart.val, wStep := 0 }
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (Exit51 ctx st36 fun tb a => a = false ∧
        (tb = false → ∃ u ∈ reachFinset C iStart p.kThr, ∑ v : Fin p.kThr, C u v < 2))
      (extCfg w st28 ex0 hin36 cat) ∧
    ((∃ u ∈ reachFinset C iStart p.kThr, ∑ v : Fin p.kThr, C u v < 2) →
      ∃ c51, Exit51 ctx st36 (fun tb a => tb = false ∧ a = false) c51 ∧
        NondetExists (isMach M eS) w (extCfg w st28 ex0 hin36 cat) c51) := by
  intro cTot C st28 ex0
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hB28 : st28.Bounded B := hB.with_head_mode (by omega)
  have hEx0 : ex0.Bounded B :=
    { isInitExtra_bounded B with t := hKB, wCur := iStart.isLt.le.trans hKB }
  have hsb36 : SameBase st36 st28 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  constructor
  · refine (is_path_sound ctx st36 iStart p.kThr le_rfl st28 ex0 hin36 hsb36 hp hoff rfl hi hc
      hcat hB28 hEx0 rfl rfl rfl).bind fun cfg hres => ?_
    rcases hres with hAb | ⟨u, in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, huR, hcfg, hB1, hEx1⟩
    · exact .done (let ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, ha⟩, h1, h2⟩ := hAb
        ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨ha, fun h => by rw [htb] at h; cases h⟩, h1, h2⟩)
    · rw [hcfg]
      let st1 := st28.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex0 with
          wCur := u.val, wStep := p.kThr,
          guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      let st31 := { st1 with head := { st1.head with mode := 31 } }
      let ex31 : ISExtra := { ex1 with u := u.val, v := 0, rowSum := 0 }
      obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, hrSum, _, hB2, hEx2⟩ :=
        is_rowSum ctx u st31 ex31 hin1 hp hoff rfl rfl rfl hcat1 (hB1.with_head_mode (by omega))
          { hEx1 with u := u.isLt.le.trans hKB, v := Nat.zero_le _, rowSum := Nat.zero_le _ }
          rfl rfl rfl
      refine is_step_det ctx (st := st1) (st' := st31) (ex := ex1) (ex' := ex31)
        (by simp [isKMPSExtSolverMode, st1])
        (fun b => by simp [isSolveStep, isSolveStepA, st1, st31, ex1, ex31, ex0]) hB1 hEx1 hcat1
        rfl rfl (hrSum.bind fun _ hEq => ?_)
      rw [hEq]
      let st2 := st31.atMode 31 in2 cat2 q2 tr2
      have hsb2 : SameBase st36 st2 := hsb36
      let ex2 : ISExtra := { ex31 with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C u v, qryTag := 1 }
      by_cases hlt2 : ∑ v : Fin p.kThr, C u v < 2
      · exact (exit51_of_step ctx (st36 := st36) (st := st2) (ex := ex2) false false hsb2 rfl rfl
          hcat2 hB2 hEx2 (by simp [isKMPSExtSolverMode, st2])
          (P := fun tb a => a = false ∧ (tb = false → ∃ u ∈ reachFinset C iStart p.kThr,
            ∑ v : Fin p.kThr, C u v < 2)) ⟨rfl, fun _ => ⟨u, huR, hlt2⟩⟩
          (fun b => by
            simp [isSolveStep, isSolveStepB, st2, st31, st1, st28, ex2, ex31, ex1, ex0,
              hp, hlt2])).1
      · exact (exit51_of_step ctx (st36 := st36) (st := st2) (ex := ex2) false true hsb2 rfl rfl
          hcat2 hB2 hEx2 (by simp [isKMPSExtSolverMode, st2])
          (P := fun tb a => a = false ∧ (tb = false → ∃ u ∈ reachFinset C iStart p.kThr,
            ∑ v : Fin p.kThr, C u v < 2)) ⟨rfl, fun h => by cases h⟩
          (fun b => by
            simp [isSolveStep, isSolveStepB, st2, st31, st1, st28, ex2, ex31, ex1, ex0,
              hp, hlt2])).1
  · rintro ⟨u, huR, hlt2⟩
    obtain ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hrP, hB1, hEx1⟩ :=
      is_path_complete ctx iStart u p.kThr le_rfl huR st28 ex0 hin36 hp hoff rfl hi hc hcat
        hB28 hEx0 rfl rfl rfl
    let st1 := st28.atMode 28 in1 cat1 q1 tr1
    let ex1 : ISExtra :=
      { ex0 with
        wCur := u.val, wStep := p.kThr,
        guessVal := gv1, guessBit := gb1, qryTag := qt1 }
    let st31 := { st1 with head := { st1.head with mode := 31 } }
    let ex31 : ISExtra := { ex1 with u := u.val, v := 0, rowSum := 0 }
    have hrTo31 : NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat)
        (extCfg w st31 ex31 hin1 cat) :=
      .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st1])
        (by simp [isSolveStep, isSolveStepA, st1, st31, ex1, ex31, ex0]))
    obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, _, hrSum, hB2, hEx2⟩ :=
      is_rowSum ctx u st31 ex31 hin1 hp hoff rfl rfl rfl hcat1 (hB1.with_head_mode (by omega))
        { hEx1 with u := u.isLt.le.trans hKB, v := Nat.zero_le _, rowSum := Nat.zero_le _ }
        rfl rfl rfl
    let st2 := st31.atMode 31 in2 cat2 q2 tr2
    have hsb2 : SameBase st36 st2 := hsb36
    let ex2 : ISExtra := { ex31 with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C u v, qryTag := 1 }
    obtain ⟨c51, h51, hr51⟩ := (exit51_of_step ctx (st36 := st36) (st := st2) (ex := ex2) false
      false hsb2 rfl rfl hcat2 hB2 hEx2 (by simp [isKMPSExtSolverMode, st2])
      (P := fun tb a => tb = false ∧ a = false) ⟨rfl, rfl⟩
      (fun b => by
        simp [isSolveStep, isSolveStepB, st2, st31, st1, st28, ex2, ex31, ex1, ex0, hp, hlt2])).2
    exact ⟨c51, h51, ((hrP.trans hrTo31).trans hrSum).trans hr51⟩

/-! ### Finset prefix-filter cardinality helpers for Immerman–Szelepcsényi -/

/-- Prefix-filter cardinality recurrence on `Fin K`: advancing the cutoff from `u` to `u + 1`
adds `1` if `⟨u, hu⟩ ∈ R` and `0` otherwise. -/
theorem card_filter_lt_succ {K : ℕ} (R : Finset (Fin K)) {u : ℕ} (hu : u < K) :
    (R.filter fun x : Fin K => x.val < u + 1).card =
      (R.filter fun x : Fin K => x.val < u).card +
        if (⟨u, hu⟩ : Fin K) ∈ R then 1 else 0 := by
  let uFin : Fin K := ⟨u, hu⟩
  by_cases hmem : uFin ∈ R
  · have hEq : R.filter (fun x : Fin K => x.val < u + 1) =
        insert uFin (R.filter fun x : Fin K => x.val < u) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        by_cases hxu : x.val = u
        · exact Or.inl (Fin.ext hxu)
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨hmem, by simp [uFin]⟩
        · exact ⟨hx, by omega⟩
    rw [hEq, Finset.card_insert_of_notMem (by simp [uFin])]
    change _ + 1 = _ + if uFin ∈ R then 1 else 0
    simp only [hmem, ↓reduceIte]
  · have hEq : R.filter (fun x : Fin K => x.val < u + 1) =
        R.filter (fun x : Fin K => x.val < u) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hlt⟩ => ⟨hx, by
        by_contra hge
        have : x = uFin := Fin.ext (by dsimp only [uFin]; omega)
        exact hmem (this ▸ hx)⟩, fun ⟨hx, hlt⟩ => ⟨hx, by omega⟩⟩
    rw [hEq]
    change _ = _ + if uFin ∈ R then 1 else 0
    simp only [hmem, ↓reduceIte, add_zero]

/-- When `seen ≤ |{x ∈ R | x < u}|` and `seen = |{x ∈ R | x < u + 1}|`, vertex `⟨u, hu⟩` cannot
belong to `R`, so every `x ∈ R` with `x < u + 1` actually satisfies `x < u` and `seen` matches the
shorter prefix cardinality. -/
theorem skip_seen_eq_prefix {K : ℕ} (R : Finset (Fin K)) {u seen : ℕ} (hu : u < K)
    (hle : seen ≤ (R.filter fun x : Fin K => x.val < u).card)
    (heq : seen = (R.filter fun x : Fin K => x.val < u + 1).card) :
    (⟨u, hu⟩ : Fin K) ∉ R ∧ seen = (R.filter fun x : Fin K => x.val < u).card ∧
      ∀ x ∈ R, x.val < u + 1 → x.val < u := by
  have hcard := card_filter_lt_succ R hu
  have hnot : (⟨u, hu⟩ : Fin K) ∉ R := fun hmem => by
    simp only [hmem, ↓reduceIte] at hcard; omega
  simp only [hnot, ↓reduceIte, add_zero] at hcard
  refine ⟨hnot, by omega, fun x hx hlt => ?_⟩
  by_contra hge
  exact hnot ((show x = ⟨u, hu⟩ from Fin.ext (by change x.val = u; omega)) ▸ hx)

/-- Upper bound `|{x ∈ R | x < v}| ≤ v` for any `R : Finset (Fin K)`. -/
theorem card_filter_lt_le {K : ℕ} (R : Finset (Fin K)) (v : ℕ) :
    (R.filter fun x : Fin K => x.val < v).card ≤ v := by
  have hsub : (R.filter fun x : Fin K => x.val < v) ⊆
      (Finset.univ.filter fun x : Fin K => x.val < v) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  calc (R.filter fun x : Fin K => x.val < v).card
    _ ≤ (Finset.univ.filter fun x : Fin K => x.val < v).card := Finset.card_le_card hsub
    _ ≤ (Finset.range v).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun x hx => by
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
            Finset.coe_range, Set.mem_Iio] at hx ⊢
          exact hx)
        (fun _ _ _ _ h => Fin.ext h)
    _ = v := Finset.card_range v

end Cslib.Complexity.CatalyticStep
