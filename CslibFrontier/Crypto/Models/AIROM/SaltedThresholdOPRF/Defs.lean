/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle Threshold OPRF: Adaptive Pseudorandomness Experiments and Query Bounds

Adaptive pre- and post-challenge known-input / honestly-blinded `q`-partial-evaluation-query
pseudorandomness experiments, evaluation-hitting experiment, `AI-ROM` games, and query-count bounds
for the salted `t`-out-of-`n` threshold OPRF defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Scheme` against any static corrupt coalition
`I : Finset Party` of `< t` servers (`I.card <= params.threshold`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFChallenge`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFAction`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFOnline`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFAdversary`: adaptive adversary interface.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFPostLoop`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFTrackLoop`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFRealGame`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFIdealGame`: adaptive `q`-query
  pseudorandomness and evaluation-hitting experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_saltedThreshOPRFRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_saltedThreshOPRFIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_saltedThreshOPRFHitExperiment`: experiment
  query-count bounds (`(q + 2) * T + (q + 2)`, `(q + 2) * T + q`, and `(q + 2) * T + (q + 1)`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Adaptive Pseudorandomness Interface, Experiments, and Games -/

/-- Per-round input delivered to an adaptive threshold OPRF pseudorandomness adversary against
static corrupt coalition `I`: Feldman commitment vector `commit`, corrupt server secret shares
`corruptShares`, public salt `salt`, and optional previous `(state, reply)`. -/
public structure SaltedThreshOPRFChallenge (F Party G Salt Out State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Feldman polynomial commitment vector `C : Fin (params.threshold + 1) -> G`. -/
  commit : Fin (params.threshold + 1) → G
  /-- Secret Shamir shares of the statically corrupt coalition `I`. -/
  corruptShares : I → F
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and reply from the previous round (partial evaluation or challenge output). -/
  reply : Option (State × (G ⊕ Out))

/-- Adaptive threshold OPRF adversary action: request an honest server's blinded partial evaluation,
submit a fresh challenge input `xStar`, or output a final distinguishing bit `b`. -/
public inductive SaltedThreshOPRFAction (F Party X State : Type) [Monoid F] (I : Finset Party) where
  /-- Request honest server `server` (`server not in I`)'s partial evaluation on
  `blind * H_in(a, x)`, carrying `nextState`. -/
  | eval (server : {p : Party // p ∉ I}) (x : X) (blind : Fˣ) (nextState : State)
  /-- Submit a fresh challenge input `xStar` with `nextState` (valid once, pre-challenge). -/
  | challenge (xStar : X) (nextState : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Online adaptive threshold OPRF pseudorandomness adversary callback. -/
public abbrev SaltedThreshOPRFOnline (F Party G Salt X Out State : Type)
    [Field F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedThreshOPRFChallenge F Party G Salt Out State params I →
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
      (SaltedThreshOPRFAction F Party X State I)

/-- `(S, T)`-`AI-ROM` adaptive threshold OPRF pseudorandomness adversary. -/
public abbrev SaltedThreshOPRFAdversary (F Party G Salt X Out State : Type)
    [Field F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party)
    (S : ℕ) : Type :=
  AIROMAdversary (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) S
    (SaltedThreshOPRFChallenge F Party G Salt Out State params I)
    (SaltedThreshOPRFAction F Party X State I)

section Experiments

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Post-challenge adaptive partial-evaluation loop with remaining evaluation budget `rem`:
answers `.eval server x blind st'` whenever `x != xStar` using honest server `server`'s share on
`blind * H_in(a, x)`, and returns `false` on forbidden `.eval _ xStar _ _`, duplicate `.challenge`,
or budget exhaustion. -/
@[expose] public noncomputable def saltedThreshOPRFPostLoop [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (xStar : X) :
    ℕ → Option (State × (G ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) Bool
  | 0, st => do
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← B ⟨C, corruptShares, a, st⟩ with
    | .guess b => pure b
    | _ => pure false
  | rem' + 1, st => do
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← B ⟨C, corruptShares, a, st⟩ with
    | .guess b => pure b
    | .challenge _ _ => pure false
    | .eval server x blind st' =>
      if x = xStar then pure false
      else
        let rep ← ProbOracleComp.query (a, OPRFORequest.hashIn x)
        let partialEval := threshOPRFPartialEval
          (Shamir.share params r sk server.val) ((blind : F) • rep.groupElem)
        saltedThreshOPRFPostLoop params I g sk r a B xStar rem' (some (st', .inl partialEval))

/-- Unified adaptive `rem`-partial-evaluation-query threshold OPRF loop returning `(bit, chal)`
where `chal = some xStar` records a valid fresh challenge `xStar not in evalLog` (and `none`
otherwise). Honest partial evaluations are allowed both before and after the challenge (for
`x != xStar`) within the shared total budget `rem`. When `isReal = true`, a fresh challenge
receives `H_out(a, (xStar, sk * H_in(a, xStar)))`; when `isReal = false`, it receives an
independent uniform draw from `Out`. -/
@[expose] public noncomputable def saltedThreshOPRFTrackLoop [Fintype Out] [Nonempty Out]
    [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ℕ → List X → Option (State × (G ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
        (Bool × Option X)
  | 0, evalLog, st => do
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← B ⟨C, corruptShares, a, st⟩ with
    | .guess b => pure (b, none)
    | .eval _ _ _ _ => pure (false, none)
    | .challenge xStar stStar =>
      if xStar ∈ evalLog then pure (false, none)
      else do
        let yStar ←
          if isReal then do
            let repIn ← ProbOracleComp.query (a, OPRFORequest.hashIn xStar)
            let repOut ←
              ProbOracleComp.query (a, OPRFORequest.hashOut xStar (sk • repIn.groupElem))
            pure repOut.output
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedThreshOPRFPostLoop params I g sk r a B xStar 0 (some (stStar, .inr yStar))
        pure (b, some xStar)
  | rem' + 1, evalLog, st => do
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← B ⟨C, corruptShares, a, st⟩ with
    | .guess b => pure (b, none)
    | .challenge xStar stStar =>
      if xStar ∈ evalLog then pure (false, none)
      else do
        let yStar ←
          if isReal then do
            let repIn ← ProbOracleComp.query (a, OPRFORequest.hashIn xStar)
            let repOut ←
              ProbOracleComp.query (a, OPRFORequest.hashOut xStar (sk • repIn.groupElem))
            pure repOut.output
          else ProbOracleComp.sample ($ᵗ Out)
        let b ←
          saltedThreshOPRFPostLoop params I g sk r a B xStar (rem' + 1) (some (stStar, .inr yStar))
        pure (b, some xStar)
    | .eval server x blind st' =>
      let rep ← ProbOracleComp.query (a, OPRFORequest.hashIn x)
      let partialEval := threshOPRFPartialEval
        (Shamir.share params r sk server.val) ((blind : F) • rep.groupElem)
      saltedThreshOPRFTrackLoop params I g isReal sk r a B rem' (x :: evalLog)
        (some (st', .inl partialEval))

/-- Real adaptive `q`-partial-evaluation-query threshold OPRF pseudorandomness experiment against
static corrupt coalition `I`. -/
@[expose] public noncomputable def saltedThreshOPRFRealExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  Prod.fst <$> saltedThreshOPRFTrackLoop params I g true (sk : F) r a B q [] none

/-- Ideal adaptive `q`-partial-evaluation-query threshold OPRF pseudorandomness experiment against
static corrupt coalition `I`. -/
@[expose] public noncomputable def saltedThreshOPRFIdealExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  Prod.fst <$> saltedThreshOPRFTrackLoop params I g false (sk : F) r a B q [] none

/-- Adaptive threshold OPRF evaluation-hitting experiment: runs the ideal adaptive `q`-query
experiment while logging random-oracle queries and accepts iff `B` submits a fresh challenge
`xStar` and queries `(a, .hashOut xStar (sk * H_in(a, xStar)))` at any point (pre- or
post-challenge). -/
@[expose] public noncomputable def saltedThreshOPRFHitExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Out] [Nonempty Out] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ((_, chal), log) ←
    (simulateState logHandler
      (saltedThreshOPRFTrackLoop params I g false (sk : F) r a B q [] none)).run []
  match chal with
  | none => pure false
  | some xStar =>
    let repIn ← ProbOracleComp.query (a, OPRFORequest.hashIn xStar)
    let target := (a, OPRFORequest.hashOut xStar ((sk : F) • repIn.groupElem))
    pure (log.any fun entry => decide (entry.1 = target))

section Games

variable [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] [Fintype Out] [Nonempty Out]

/-- Real `AI-ROM` adaptive `q`-partial-evaluation-query threshold OPRF pseudorandomness game. -/
@[expose] public noncomputable def saltedThreshOPRFRealGame {S : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S) : Game :=
  airomGame (saltedThreshOPRFRealExperiment params I g q) A

/-- Ideal `AI-ROM` adaptive `q`-partial-evaluation-query threshold OPRF pseudorandomness game. -/
@[expose] public noncomputable def saltedThreshOPRFIdealGame {S : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S) : Game :=
  airomGame (saltedThreshOPRFIdealExperiment params I g q) A

end Games

/-! ### Query Bounds -/

private theorem isQueryBounded_saltedThreshOPRFPostLoop [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (xStar : X) :
    ∀ (rem : ℕ) (st : Option (State × (G ⊕ Out))),
      (saltedThreshOPRFPostLoop params I g sk r a B xStar rem st).IsQueryBounded
        ((rem + 1) * T + rem)
  | 0, st => by
    unfold saltedThreshOPRFPostLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st => by
    unfold saltedThreshOPRFPostLoop
    have hsum : T + (1 + ((rem' + 1) * T + rem')) = (rem' + 2) * T + (rem' + 1) := by ring
    refine ((hB _).bind (m := 1 + ((rem' + 1) * T + rem')) fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | challenge _ _ => exact .pure false _
    | eval server x blind st' =>
      by_cases hx : x = xStar
      · simpa [hx] using OracleComp.IsCostBounded.pure false (1 + ((rem' + 1) * T + rem'))
      · simp only [hx, ↓reduceIte]
        exact (IsQueryBounded.query (a, OPRFORequest.hashIn x)).bind fun rep =>
          isQueryBounded_saltedThreshOPRFPostLoop params I g sk r a hB xStar rem'
            (some (st', .inl (threshOPRFPartialEval (Shamir.share params r sk server.val)
              ((blind : F) • rep.groupElem))))

private theorem isQueryBounded_oprfChallengeStep [Fintype Out] [Nonempty Out] [DecidableEq X]
    {T : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (rem : ℕ) (evalLog : List X) (xStar : X) (stStar : State) :
    (if xStar ∈ evalLog then pure (false, none)
     else do
       let yStar ←
         if isReal then do
           let repIn ← ProbOracleComp.query
             (spec := fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
             (a, OPRFORequest.hashIn xStar)
           let repOut ← ProbOracleComp.query
             (spec := fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
             (a, OPRFORequest.hashOut xStar (sk • repIn.groupElem))
           pure repOut.output
         else ProbOracleComp.sample ($ᵗ Out)
       let b ←
         saltedThreshOPRFPostLoop params I g sk r a B xStar rem (some (stStar, .inr yStar))
       pure (b, some xStar)).IsQueryBounded
      ((if isReal then 2 else 0) + ((rem + 1) * T + rem)) := by
  by_cases hm : xStar ∈ evalLog
  · simpa [hm] using OracleComp.IsCostBounded.pure (false, (none : Option X)) _
  · simp only [hm, ↓reduceIte]
    have hpost (yStar : Out) :
        (do
          let b ← saltedThreshOPRFPostLoop params I g sk r a B xStar rem (some (stStar, .inr yStar))
          pure (b, some xStar)).IsQueryBounded ((rem + 1) * T + rem) :=
      ((isQueryBounded_saltedThreshOPRFPostLoop params I g sk r a hB xStar rem
        (some (stStar, .inr yStar))).bind (m := 0) fun b => .pure (b, some xStar) 0).mono (by omega)
    cases isReal with
    | false => simpa using (IsQueryBounded.sample ($ᵗ Out)).bind hpost
    | true =>
      have hq := (IsQueryBounded.query
          (spec := fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
          (a, OPRFORequest.hashIn xStar)).bind (m := 1) fun repIn =>
        (IsQueryBounded.query
          (spec := fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out)
          (a, OPRFORequest.hashOut xStar (sk • repIn.groupElem))).bind (m := 0)
          fun repOut => .pure repOut.output 0
      simpa using (hq.mono (by omega : 1 + (1 + 0) ≤ 2)).bind hpost

private theorem isQueryBounded_saltedThreshOPRFTrackLoop [Fintype Out] [Nonempty Out]
    [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (isReal : Bool)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out))),
      (saltedThreshOPRFTrackLoop params I g isReal sk r a B rem evalLog st).IsQueryBounded
        ((rem + 2) * T + rem + if isReal then 2 else 0)
  | 0, evalLog, st => by
    unfold saltedThreshOPRFTrackLoop
    refine ((hB _).bind (m := (if isReal then 2 else 0) + (T + 0)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | guess b => exact .pure (b, none) _
    | eval _ _ _ _ => exact .pure (false, none) _
    | challenge xStar stStar =>
      simpa using isQueryBounded_oprfChallengeStep params I g isReal sk r a hB 0 evalLog
        xStar stStar
  | rem' + 1, evalLog, st => by
    unfold saltedThreshOPRFTrackLoop
    refine ((hB _).bind (m := 1 + ((rem' + 2) * T + rem' + if isReal then 2 else 0))
      fun resp => ?_).mono (le_of_eq (by ring))
    cases resp with
    | guess b => exact .pure (b, none) _
    | challenge xStar stStar =>
      exact (isQueryBounded_oprfChallengeStep params I g isReal sk r a hB (rem' + 1) evalLog
        xStar stStar).mono (by
        have : (rem' + 1 + 1) * T = (rem' + 2) * T := by ring
        omega)
    | eval server x blind st' =>
      exact (IsQueryBounded.query (a, OPRFORequest.hashIn x)).bind fun rep =>
        isQueryBounded_saltedThreshOPRFTrackLoop params I g isReal sk r a hB rem' (x :: evalLog)
          (some (st', .inl (threshOPRFPartialEval (Shamir.share params r sk server.val)
            ((blind : F) • rep.groupElem))))

/-- Query bound for `saltedThreshOPRFRealExperiment`: `(q + 2) * T + (q + 2)` total queries. -/
public theorem isQueryBounded_saltedThreshOPRFRealExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X] {q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshOPRFRealExperiment params I g q B).IsQueryBounded ((q + 2) * T + (q + 2)) := by
  unfold saltedThreshOPRFRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind (m := (q + 2) * T + (q + 2)) fun a => ?_).mono
    (by omega)
  rw [map_eq_pure_bind]
  exact ((isQueryBounded_saltedThreshOPRFTrackLoop params I g true (sk : F) r a hB q [] none).bind
    (m := 0) fun res => .pure res.1 0).mono (by
      simp only [↓reduceIte]
      omega)

/-- Query bound for `saltedThreshOPRFIdealExperiment`: `(q + 2) * T + q` total queries. -/
public theorem isQueryBounded_saltedThreshOPRFIdealExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X] {q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshOPRFIdealExperiment params I g q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedThreshOPRFIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind (m := (q + 2) * T + q) fun a => ?_).mono (by omega)
  rw [map_eq_pure_bind]
  exact ((isQueryBounded_saltedThreshOPRFTrackLoop params I g false (sk : F) r a hB q [] none).bind
    (m := 0) fun res => .pure res.1 0).mono (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega)

/-- Query bound for `saltedThreshOPRFHitExperiment`: `(q + 2) * T + (q + 1)` total queries. -/
public theorem isQueryBounded_saltedThreshOPRFHitExperiment [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Out] [Nonempty Out] [DecidableEq X] [DecidableEq G] {q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshOPRFHitExperiment params I g q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  unfold saltedThreshOPRFHitExperiment
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
          (isQueryBounded_saltedThreshOPRFTrackLoop params I g false (sk : F) r a hB q [] none)
          []).bind (m := 1) fun z => by
            rcases z with ⟨⟨_, chal⟩, log⟩
            cases chal with
            | none => exact .pure false 1
            | some xStar =>
              exact (IsQueryBounded.query (a, OPRFORequest.hashIn xStar)).bind fun _ =>
                .pure _ 0).mono (by
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega)

end Experiments

/-! ### Negative Witnesses -/

section NegativeWitnesses

private noncomputable def dlogRecoverOnline {F Party Salt X Out : Type}
    [Field F] [Fintype Party] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) (x₀ : X) :
    SaltedThreshOPRFOnline F Party F Salt X Out Unit params I :=
  fun c =>
    match c.reply with
    | none => pure (.challenge x₀ ())
    | some (_, .inr yStar) => do
      let repIn ← ProbOracleComp.query (c.salt, OPRFORequest.hashIn x₀)
      let repOut ← ProbOracleComp.query
        (c.salt, OPRFORequest.hashOut x₀ (c.commit 0 • repIn.groupElem))
      pure (.guess (decide (yStar = repOut.output)))
    | some (_, .inl _) => pure (.guess false)

/-- Negative witness: recovering `sk` from `c.commit 0 = sk * 1` lets `dlogRecoverOnline` win
`saltedThreshOPRFRealExperiment` with exact probability `1`. -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedThreshOPRFDomain Unit Unit (ZMod 5))
        (OPRFOReply (ZMod 5) Bool) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => ⟨0, false⟩ }
    let B := dlogRecoverOnline (Salt := Unit) (X := Unit) (Out := Bool) params I ()
    Game.succProbability (bfromGame O (saltedThreshOPRFRealExperiment params I (1 : ZMod 5) 0) B) =
      1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I O B
  have hgame :
      bfromGame O (saltedThreshOPRFRealExperiment params I (1 : ZMod 5) 0) B = PMF.pure true := by
    simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFRealExperiment,
      saltedThreshOPRFTrackLoop, saltedThreshOPRFPostLoop, B, dlogRecoverOnline,
      run_bind, run_sample, run_query, run_pure, map_eq_pure_bind, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      List.not_mem_nil, ↓reduceIte, Shamir.Feldman.commit_zero, smul_eq_mul, mul_one,
      decide_true, PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- Negative witness: `dlogRecoverOnline` wins `saltedThreshOPRFIdealExperiment` with exact
probability `1 / 2`. -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedThreshOPRFDomain Unit Unit (ZMod 5))
        (OPRFOReply (ZMod 5) Bool) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => ⟨0, false⟩ }
    let B := dlogRecoverOnline (Salt := Unit) (X := Unit) (Out := Bool) params I ()
    (Game.succProbability
      (bfromGame O (saltedThreshOPRFIdealExperiment params I (1 : ZMod 5) 0) B) : ℝ) = 1 / 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I O B
  have hbool (b : Bool) :
      ((PMF.uniformOfFintype Bool).bind fun y : Bool => PMF.pure (decide (y = b))) true =
        (2 : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [PMF.uniformOfFintype_apply]
    · intro y _ hne
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ b) hm
  have hval :
      (bfromGame O (saltedThreshOPRFIdealExperiment params I (1 : ZMod 5) 0) B) true =
        (2 : ENNReal)⁻¹ := by
    simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFIdealExperiment,
      saltedThreshOPRFTrackLoop, saltedThreshOPRFPostLoop, B, dlogRecoverOnline,
      run_bind, run_sample, run_query, run_pure, map_eq_pure_bind, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      List.not_mem_nil, ↓reduceIte, Bool.false_eq_true, Shamir.Feldman.commit_zero,
      smul_eq_mul, mul_one, hbool, PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, hval]
  norm_num

/-- Negative witness: `dlogRecoverOnline` hits the target `.hashOut` query in
`saltedThreshOPRFHitExperiment` with exact probability `1`. -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedThreshOPRFDomain Unit Unit (ZMod 5))
        (OPRFOReply (ZMod 5) Bool) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => ⟨0, false⟩ }
    let B := dlogRecoverOnline (Salt := Unit) (X := Unit) (Out := Bool) params I ()
    Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I (1 : ZMod 5) 0) B) =
      1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I O B
  have hgame :
      bfromGame O (saltedThreshOPRFHitExperiment params I (1 : ZMod 5) 0) B = PMF.pure true := by
    simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFHitExperiment,
      saltedThreshOPRFTrackLoop, saltedThreshOPRFPostLoop, B, dlogRecoverOnline,
      simulateState_bind, simulateState_sample, simulateState_query, simulateState_pure,
      run_bind, run_sample, run_query, run_pure, StateT.run_bind, StateT.run_lift,
      StateT.run_pure, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, List.not_mem_nil, ↓reduceIte, Bool.false_eq_true,
      Shamir.Feldman.commit_zero, smul_eq_mul, mul_one, PMF.bind_const]
    dsimp only [logHandler, StateT.run]
    simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.nil_append, List.cons_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_true, decide_true, PMF.bind_const]
  simp [hgame, Game.succProbability]

end NegativeWitnesses

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
