/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle Fiat-Shamir NIZK: Definitions

An abstract three-move Sigma protocol with explicit prover randomness `Rnd` is compiled into a
non-interactive argument with the salted Fiat-Shamir challenge `c = H (a, (x, com))` for a public
salt `a : Salt` and a random oracle `H : Salt x (Stmt x Com) -> Chal`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol`: abstract Sigma protocol.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.IsComplete`: perfect completeness.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.UniqueBadChallenge`: for every false statement
  `x notin L` and first message `com`, at most one challenge `bad x com` admits an accepting
  response.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.SpecialHVZK`: special honest-verifier zero
  knowledge.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.UnpredictableCommitments`: `delta`-unpredictable
  commitments on valid witness-statement pairs.
* `Cslib.Crypto.AIROM.SaltedNIZK.fsProve`, `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify`: salted
  Fiat-Shamir prover and verifier against a fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundExp`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundGame`:
  adaptive soundness experiment (the adversary picks a false statement after seeing the salt) and
  its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkAction`, `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkOnline`,
  `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkAdversary`,
  `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkRealExp`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkSimExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkRealGame`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkSimGame`:
  adaptive multi-theorem zero-knowledge experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve`: exact completeness of the compiled argument.
* `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkSoundExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkRealExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkSimExp`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Abstract Sigma protocol for a relation `rel` with explicit prover randomness `Rnd`: first
message `commit x w rho`, response `respond x w rho c`, and verifier predicate
`verify x com c resp`. -/
public structure SigmaProtocol (Stmt Wit Com Chal Resp Rnd : Type) where
  /-- The NP relation. -/
  rel : Stmt → Wit → Prop
  /-- Prover first message. -/
  commit : Stmt → Wit → Rnd → Com
  /-- Prover response to a challenge. -/
  respond : Stmt → Wit → Rnd → Chal → Resp
  /-- Verifier predicate. -/
  verify : Stmt → Com → Chal → Resp → Bool

variable {Stmt Wit Com Chal Resp Rnd Salt : Type}

/-- Perfect completeness: honest transcripts for true instances always verify. -/
@[expose] public def SigmaProtocol.IsComplete (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) :
    Prop :=
  ∀ x w ρ c, sp.rel x w → sp.verify x (sp.commit x w ρ) c (sp.respond x w ρ c) = true

/-- Unique bad challenge (special soundness for false statements): for `x notin L` and every first
message `com`, an accepting transcript forces the challenge to equal `bad x com`. -/
@[expose] public def SigmaProtocol.UniqueBadChallenge
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt) (bad : Stmt → Com → Chal) :
    Prop :=
  ∀ x com c resp, x ∉ L → sp.verify x com c resp = true → c = bad x com

/-- Special honest-verifier zero knowledge (`SpecialHVZK`): for every `(x, w)` in `rel` and every
challenge `c`, the honest transcript `(commit x w rho, respond x w rho c)` for uniform `rho` has
the same distribution as `sim x c`. -/
@[expose] public def SigmaProtocol.SpecialHVZK [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (sim : Stmt → Chal → ProbComp (Com × Resp)) :
    Prop :=
  ∀ x w c, sp.rel x w →
    (PMF.uniformOfFintype Rnd).map (fun ρ => (sp.commit x w ρ, sp.respond x w ρ c)) =
      ProbComp.eval (sim x c)

/-- `delta`-unpredictable commitments: for every valid witness-statement pair `(x, w)` and every
commitment `com`, `Pr[rho <- $t Rnd : commit x w rho = com] <= delta`. -/
@[expose] public def SigmaProtocol.UnpredictableCommitments [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (δ : ℝ≥0) : Prop :=
  ∀ x w com, sp.rel x w → Pr[PMF.uniformOfFintype Rnd, {ρ | sp.commit x w ρ = com}] ≤ (δ : ℝ)

/-- Salted Fiat-Shamir prover against a fixed oracle `H`. -/
@[expose] public def fsProve (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (x : Stmt) (w : Wit) (ρ : Rnd) : Com × Resp :=
  (sp.commit x w ρ, sp.respond x w ρ (H (a, (x, sp.commit x w ρ))))

/-- Salted Fiat-Shamir verifier against a fixed oracle `H`. -/
@[expose] public def fsVerify (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (x : Stmt) : Com × Resp → Bool
  | (com, resp) => sp.verify x com (H (a, (x, com))) resp

/-- Exact completeness of the salted Fiat-Shamir compilation for every oracle, salt, and prover
randomness. -/
public theorem fsVerify_fsProve {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd}
    (hsp : sp.IsComplete) (H : Salt × (Stmt × Com) → Chal) (a : Salt) {x : Stmt} {w : Wit}
    (hxw : sp.rel x w) (ρ : Rnd) : fsVerify sp H a x (fsProve sp H a x w ρ) = true :=
  hsp x w ρ _ hxw

/-- Salted correlation-hitting check: run `p`, query `H (a, key o)` on its output, and accept iff
`win o` holds for the returned challenge. -/
@[expose] public noncomputable def corrHit {D α : Type} (a : Salt) (key : α → D)
    (win : α → Chal → Bool) (p : ProbOracleComp (fun _ : Salt × D => Chal) α) :
    ProbOracleComp (fun _ : Salt × D => Chal) Bool := do
  let o ← p
  let c ← ProbOracleComp.query (a, key o)
  return win o c

/-- Statement/first-message key of a forged proof `(x, com, resp)`. -/
@[expose] public def forgeKey : Stmt × Com × Resp → Stmt × Com
  | (x, com, _) => (x, com)

/-- Soundness winning predicate: the statement is false and the transcript verifies. -/
@[expose] public def forgeWin (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt)
    [DecidablePred (· ∈ L)] : Stmt × Com × Resp → Chal → Bool
  | (x, com, resp), c => decide (x ∉ L ∧ sp.verify x com c resp = true)

/-- Adaptive soundness experiment: sample a uniform salt `a`, let `B a` output `(x, com, resp)`,
query `c = H (a, (x, com))`, and accept iff `x notin L` and `verify x com c resp`. -/
@[expose] public noncomputable def nizkSoundExp [Fintype Salt] [Nonempty Salt]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt) [DecidablePred (· ∈ L)]
    (B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  corrHit a forgeKey (forgeWin sp L) (B a)

/-- `AI-ROM` adaptive soundness game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkSoundGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal]
    [Nonempty Chal] {S : ℕ} (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt)
    [DecidablePred (· ∈ L)]
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal S Salt (Stmt × Com × Resp)) : Game :=
  airomGame (nizkSoundExp sp L) A

/-- The soundness experiment adds exactly one oracle query to the adversary's budget. -/
public theorem isQueryBounded_nizkSoundExp [Fintype Salt] [Nonempty Salt]
    {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd} {L : Set Stmt} [DecidablePred (· ∈ L)] {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)}
    (hB : ∀ a, (B a).IsQueryBounded T) : (nizkSoundExp sp L B).IsQueryBounded (T + 1) := by
  unfold nizkSoundExp corrHit
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Under a unique bad challenge, every accepting soundness outcome hits `bad` at its key. -/
public theorem forgeWin_eq_bad {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd} {L : Set Stmt}
    [DecidablePred (· ∈ L)] {bad : Stmt → Com → Chal} (hbad : sp.UniqueBadChallenge L bad) :
    ∀ o c, forgeWin sp L o c = true → c = Function.uncurry bad (forgeKey o)
  | (x, com, resp), c, h => by
    simp only [forgeWin, decide_eq_true_eq] at h
    exact hbad x com c resp h.1 h.2

/-! ### Adaptive Multi-Theorem Zero-Knowledge Experiments and Games -/

/-- Action returned by an adaptive zero-knowledge distinguisher with private state `State`: either
request a proof for `(x, w)` carrying next state `st`, or output a final distinguishing bit `b`.
-/
public inductive NizkZkAction (Stmt Wit Com Resp State : Type) : Type
  /-- Request a proof for `(x, w)` with next adversary state `st`. -/
  | prove (x : Stmt) (w : Wit) (st : State)
  /-- Terminate with distinguishing bit `b`. -/
  | done (b : Bool)

/-- Online distinguisher callback type for the adaptive salted NIZK zero-knowledge experiment. -/
public abbrev NizkZkOnline (Salt Stmt Wit Com Chal Resp State : Type) : Type :=
  Salt × Option (State × Option (Com × Resp)) →
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (NizkZkAction Stmt Wit Com Resp State)

/-- `(S, T)`-`AI-ROM` distinguisher type for adaptive salted NIZK zero-knowledge games. -/
public abbrev NizkZkAdversary (Salt Stmt Wit Com Chal Resp State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × (Stmt × Com)) Chal S
    (Salt × Option (State × Option (Com × Resp))) (NizkZkAction Stmt Wit Com Resp State)

/-- Real `r`-prove-query loop for salted Fiat-Shamir zero knowledge under salt `a`. Valid prove
requests (`valid x w = true`) receive an honest proof using fresh prover randomness and `H`; invalid
requests receive `none`. -/
@[expose] public noncomputable def nizkZkRealLoop {Stmt Wit Com Chal Resp Rnd Salt State : Type}
    [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (valid : Stmt → Wit → Bool) (a : Salt)
    (B : NizkZkOnline Salt Stmt Wit Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) →
      ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool
  | 0, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .prove x w st' =>
      if valid x w then do
        let ρ ← ProbOracleComp.sample ($ᵗ Rnd)
        let com := sp.commit x w ρ
        let c ← ProbOracleComp.query (a, (x, com))
        nizkZkRealLoop sp valid a B r' (some (st', some (com, sp.respond x w ρ c)))
      else
        nizkZkRealLoop sp valid a B r' (some (st', none))

/-- Adaptive `q`-prove-query real zero-knowledge experiment for salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkRealExp {Stmt Wit Com Chal Resp Rnd Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (valid : Stmt → Wit → Bool) (q : ℕ)
    (B : NizkZkOnline Salt Stmt Wit Com Chal Resp State) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  nizkZkRealLoop sp valid a B q none

/-- Stateful oracle handler programming the `a`-slice locally from `tbl` while forwarding all
other queries to the outer oracle. -/
@[expose] public noncomputable def nizkZkProgHandler {Salt Stmt Com Chal : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] (a : Salt) :
    (Salt × (Stmt × Com)) →
      StateT (List ((Stmt × Com) × Chal)) (ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal))
        Chal
  | (a', y), tbl =>
    if a' = a then
      match tbl.lookup y with
      | some c => pure (c, tbl)
      | none => ProbOracleComp.query (a, y) >>= fun c => pure (c, tbl)
    else
      ProbOracleComp.query (a', y) >>= fun c => pure (c, tbl)

/-- Simulated `r`-prove-query loop for salted Fiat-Shamir zero knowledge under salt `a`. Valid
prove requests (`valid x w = true`) run the witness-free simulator `sim x c` for fresh uniform
`c` and prepend `((x, com), c)` to the local programming table `tbl` (overwrite semantics). -/
@[expose] public noncomputable def nizkZkSimLoop {Stmt Wit Com Chal Resp Salt State : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (valid : Stmt → Wit → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (a : Salt)
    (B : NizkZkOnline Salt Stmt Wit Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) → List ((Stmt × Com) × Chal) →
      ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool
  | 0, st, tbl => do
    let (act, _) ← (simulateState (nizkZkProgHandler a) (B (a, st))).run tbl
    match act with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st, tbl => do
    let (act, tbl') ← (simulateState (nizkZkProgHandler a) (B (a, st))).run tbl
    match act with
    | .done b => pure b
    | .prove x w st' =>
      if valid x w then do
        let c ← ProbOracleComp.sample ($ᵗ Chal)
        let prf ← ProbOracleComp.sample (sim x c)
        nizkZkSimLoop valid sim a B r' (some (st', some prf)) (((x, prf.1), c) :: tbl')
      else
        nizkZkSimLoop valid sim a B r' (some (st', none)) tbl'

/-- Adaptive `q`-prove-query simulated zero-knowledge experiment for salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkSimExp {Stmt Wit Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Stmt → Wit → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    (B : NizkZkOnline Salt Stmt Wit Com Chal Resp State) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  nizkZkSimLoop valid sim a B q none []

/-- `AI-ROM` real adaptive zero-knowledge game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkRealGame {Stmt Wit Com Chal Resp Rnd Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal] [Fintype Rnd] [Nonempty Rnd]
    {S : ℕ} (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (valid : Stmt → Wit → Bool) (q : ℕ)
    (A : NizkZkAdversary Salt Stmt Wit Com Chal Resp State S) : Game :=
  airomGame (nizkZkRealExp sp valid q) A

/-- `AI-ROM` simulated adaptive zero-knowledge game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkSimGame {Stmt Wit Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {S : ℕ} (valid : Stmt → Wit → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    (A : NizkZkAdversary Salt Stmt Wit Com Chal Resp State S) : Game :=
  airomGame (nizkZkSimExp valid sim q) A

private theorem isQueryBounded_nizkZkRealLoop {Stmt Wit Com Chal Resp Rnd Salt State : Type}
    [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (valid : Stmt → Wit → Bool) (a : Salt)
    {B : NizkZkOnline Salt Stmt Wit Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st, (nizkZkRealLoop sp valid a B r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold nizkZkRealLoop
    exact ((hB (a, st)).bind (m := 0) fun act => by
      cases act
      · exact .pure _ 0
      · exact .pure _ 0).mono (by omega)
  | r' + 1, st => by
    unfold nizkZkRealLoop
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun act => ?_).mono (by
      have h : (r' + 1 + 1) * T + (r' + 1) = T + (1 + ((r' + 1) * T + r')) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      omega)
    cases act with
    | done b => exact .pure b _
    | prove x w st' =>
      by_cases hv : valid x w = true
      · simp only [hv, ↓reduceIte]
        exact ((IsQueryBounded.sample ($ᵗ Rnd)).bind fun ρ =>
          (IsQueryBounded.query (a, (x, sp.commit x w ρ))).bind fun _ =>
            isQueryBounded_nizkZkRealLoop sp valid a hB r' _).mono (by omega)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact (isQueryBounded_nizkZkRealLoop sp valid a hB r' _).mono (by omega)

private theorem isQueryBounded_nizkZkProgHandler {Salt Stmt Com Chal : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] (a : Salt)
    (q : Salt × (Stmt × Com)) (tbl : List ((Stmt × Com) × Chal)) :
    (nizkZkProgHandler a q tbl).IsQueryBounded 1 := by
  rcases q with ⟨a', y⟩
  dsimp only [nizkZkProgHandler]
  split_ifs
  · cases tbl.lookup y
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem isQueryBounded_nizkZkSimLoop {Stmt Wit Com Chal Resp Salt State : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (valid : Stmt → Wit → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (a : Salt)
    {B : NizkZkOnline Salt Stmt Wit Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st tbl, (nizkZkSimLoop valid sim a B r st tbl).IsQueryBounded ((r + 1) * T)
  | 0, st, tbl => by
    unfold nizkZkSimLoop
    have hs := simulateState_isQueryBounded (nizkZkProgHandler a)
      (isQueryBounded_nizkZkProgHandler a) (hB (a, st)) tbl
    exact (hs.bind (m := 0) fun p => by
      dsimp only
      cases p.1
      · exact .pure _ 0
      · exact .pure _ 0).mono (by simp)
  | r' + 1, st, tbl => by
    unfold nizkZkSimLoop
    have hs := simulateState_isQueryBounded (nizkZkProgHandler a)
      (isQueryBounded_nizkZkProgHandler a) (hB (a, st)) tbl
    refine (hs.bind (m := (r' + 1) * T) fun p => ?_).mono (by
      have h : (r' + 1 + 1) * T = 1 * T + (r' + 1) * T := by ring
      omega)
    dsimp only
    cases p.1 with
    | done b => exact .pure b _
    | prove x w st' =>
      by_cases hv : valid x w = true
      · simp only [hv, ↓reduceIte]
        simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Chal)).bind fun c =>
          (IsQueryBounded.sample (sim x c)).bind fun _ =>
            isQueryBounded_nizkZkSimLoop valid sim a hB r' _ _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBounded_nizkZkSimLoop valid sim a hB r' _ _

/-- `nizkZkRealExp` lifts a per-round `T`-query distinguisher to `(q + 1) * T + q` queries. -/
public theorem isQueryBounded_nizkZkRealExp {Stmt Wit Com Chal Resp Rnd Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (valid : Stmt → Wit → Bool) (q : ℕ)
    {B : NizkZkOnline Salt Stmt Wit Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (nizkZkRealExp sp valid q B).IsQueryBounded ((q + 1) * T + q) := by
  unfold nizkZkRealExp
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_nizkZkRealLoop sp valid a hB q none

/-- `nizkZkSimExp` lifts a per-round `T`-query distinguisher to `(q + 1) * T` queries. -/
public theorem isQueryBounded_nizkZkSimExp {Stmt Wit Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Stmt → Wit → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    {B : NizkZkOnline Salt Stmt Wit Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (nizkZkSimExp valid sim q B).IsQueryBounded ((q + 1) * T) := by
  unfold nizkZkSimExp
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_nizkZkSimLoop valid sim a hB q none []

end Cslib.Crypto.AIROM.SaltedNIZK
