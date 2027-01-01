/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Plain-Model Unauthenticated UC Key Exchange MITM Impossibility

Original, non-vacuous impossibility and quantitative trade-offs for plain-model unauthenticated
two-party key exchange realizing `fke` (in
`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchange.lean`) in the statistical,
call-bounded, static-corruption UC model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`)
without authenticated channels, PKI, pre-shared keys, or trusted setup.

## Model and scope

`PlainKeProtocol Msg` pairs two independent party machines (`party0`, `party1 : PlainKeParty Msg`)
with disjoint states and independent initializations over an adversary-controlled unauthenticated
network (`UnauthNetQ Msg` / `UnauthNetR Msg`: `recv i` pops pending output, `deliver i m` injects
`m`). Each party has a write-once `outKey` slot and a `pending` outgoing message slot.

Both attacks run at `C = empty` against `dummyAdversary`:
1. **Active impersonation (`mitmImpersonateEnv`):** runs real party `0` against a local copy of
   `party1` along `sched : List RelayStep`, ignoring intermediate party-`0` outputs, then checks
   `out0 = some k1'`. Real probability is `agreeProb`. Ideal (`fke keyGen dom`, any `S`) is at
   most `mu` when `forall k, (keyGen kappa).eval k <= mu`, giving
   `agreeProb <= mu + adv(mitmImpersonateEnv)` (refutes constant-key protocols too).
2. **Two-session disagreement (`mitmSplitEnv`):** runs real party `0` vs local `party1` and real
   party `1` vs local `party0`, checking `out0 = some k1'`, `out1 = some k0'`, `k1' != k0'`.
   Real probability is at least `agreeProb ^ 2 - agreeCollProb`. Ideal is identically `0` for all
   `keyGen`, `dom`, `S`, giving `agreeProb ^ 2 <= agreeCollProb + adv(mitmSplitEnv)` (refutes
   constant `keyGen` too).

Scope notes:
- `OracleComp.IsQueryBounded` / `Machine.IsBounded` count external oracle calls and random samples
  with unbounded local computation (statistical `Realizes` / `RealizesWithin`, not strict-PPT).
- `PlainKeProtocol` models fixed-schedule unauthenticated two-party protocols without CRS, PKI,
  pre-shared keys, or authenticated channels (`fauth` / `fauthDuplex`).
- As in `UC.Impossibility.Commitment`, `Realizes` fixes `S kappa C` before the environment.
- No external source theorem is claimed; this adapts the textbook unauthenticated DH MITM
  obstruction to `fke`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UnauthNetQ`, `UnauthNetR`, `RelayStep`: network and relay schedule.
* `Cslib.Crypto.Protocols.UC.PlainKeParty`, `PlainKePartyState`, `PlainKeParty.IsBounded`,
  `PlainKeProtocol`, `PlainKeProtocol.toProtocol`: plain-model unauthenticated protocols.
* `Cslib.Crypto.Protocols.UC.honestSession`, `agreeProb`, `agreeCollProb`: honest-relay laws.
* `Cslib.Crypto.Protocols.UC.KeViewState`, `keView`, `liftIgnoreParty`: key-independent `fke` view.
* `Cslib.Crypto.Protocols.UC.honestKeyEnv`, `mitmImpersonateEnv`, `mitmSplitEnv`: UC environments.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_honestKeyEnv`: exact honest-relay execution law.
* `Cslib.Crypto.Protocols.UC.eval_exec_real_mitmImpersonateEnv`,
  `succProbability_exec_fke_mitmImpersonateEnv_le`,
  `agreeProb_le_add_advantage_mitmImpersonate`,
  `agreeProb_le_of_indistinguishableWithin_mitmImpersonate`: impersonation bounds.
* `Cslib.Crypto.Protocols.UC.agreeProb_sq_le_coll_add_real_mitmSplitEnv`,
  `eval_exec_fke_mitmSplitEnv_eq_pure_false`,
  `agreeProb_sq_le_coll_add_advantage_mitmSplit`,
  `agreeProb_sq_le_coll_add_of_indistinguishableWithin_mitmSplit`: two-session MITM bounds.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_mitmImpersonateEnv`, `isQueryBounded_mitmSplitEnv`,
  `isExtQueryBounded_mitmImpersonateEnv`, `isExtQueryBounded_mitmSplitEnv`,
  `mitmImpersonateEnv_polyBounded`, `mitmSplitEnv_polyBounded`: pointwise, external-query, and
  polynomial budgets.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fke`, `not_realizesWithin_fke`,
  `not_realizes_fke`, `not_emulatesDummyWithin_fke_of_coll`, `not_realizesWithin_fke_of_coll`,
  `not_realizes_fke_of_coll`: concrete and asymptotic impossibility theorems.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Unauthenticated network and plain-model key-exchange protocols -/

/-- Unauthenticated network queries for two-party plain-model key exchange: `recv i` pops party
`i`'s pending outgoing message, and `deliver i m` injects an arbitrary message `m` to party `i`. -/
inductive UnauthNetQ (Msg : Type) : Type
  | recv (i : Fin 2)
  | deliver (i : Fin 2) (m : Msg)
  deriving DecidableEq, Repr

/-- Unauthenticated network replies matching `UnauthNetQ`. -/
inductive UnauthNetR (Msg : Type) : Type
  | msg (m : Option Msg)
  | ack
  deriving DecidableEq, Repr

/-- One step of a deterministic two-party relay schedule: activate party `i` (`input i`) or pop
party `src`'s pending outgoing message and deliver it to the peer (`relay src`). -/
inductive RelayStep : Type
  | input (i : Fin 2)
  | relay (src : Fin 2)
  deriving DecidableEq, Repr

/-- An independent plain-model key-exchange party machine with no shared state or setup. -/
structure PlainKeParty (Msg : Type) : Type 1 where
  /-- Local private state of the party. -/
  State : Type
  /-- Independent initialization at security parameter `kappa`. -/
  init : ℕ → ProbComp State
  /-- React to a party activation `()`, optionally returning a key and an outgoing message. -/
  onInput : ℕ → State → ProbComp (Option (List Bool) × Option Msg × State)
  /-- React to an unauthenticated message `m` delivered from the network. -/
  onDeliver : ℕ → Msg → State → ProbComp (Option (List Bool) × Option Msg × State)

/-- Wrapped party state carrying a pending outgoing message slot and a write-once output key. -/
structure PlainKePartyState {Msg : Type} (P : PlainKeParty Msg) : Type where
  /-- Underlying party-machine state. -/
  inner : P.State
  /-- Most recent unsent outgoing message waiting for `recv`. -/
  pending : Option Msg := none
  /-- Write-once output key latched upon first emission. -/
  outKey : Option (List Bool) := none

/-- Per-activation call budget on a plain-model party machine at security parameter `kappa`. -/
def PlainKeParty.IsBounded {Msg : Type} (P : PlainKeParty Msg) (κ t : ℕ) : Prop :=
  (P.init κ).IsQueryBounded t ∧
    (∀ s, (P.onInput κ s).IsQueryBounded t) ∧
    (∀ m s, (P.onDeliver κ m s).IsQueryBounded t)

/-- Apply one `onInput` transition, latching `outKey` (write-once) and updating `pending`. -/
def PlainKeParty.stepInput {Msg : Type} (P : PlainKeParty Msg) (κ : ℕ)
    (st : PlainKePartyState P) : ProbComp (Option (List Bool) × PlainKePartyState P) := do
  let (k?, m?, inner') ← P.onInput κ st.inner
  let outKey' := st.outKey.orElse (fun _ => k?)
  return (outKey',
    { inner := inner', pending := m?.orElse (fun _ => st.pending), outKey := outKey' })

/-- Apply one `onDeliver` transition, latching `outKey` (write-once) and updating `pending`. -/
def PlainKeParty.stepDeliver {Msg : Type} (P : PlainKeParty Msg) (κ : ℕ) (m : Msg)
    (st : PlainKePartyState P) : ProbComp (PlainKePartyState P) := do
  let (k?, m?, inner') ← P.onDeliver κ m st.inner
  let outKey' := st.outKey.orElse (fun _ => k?)
  let pending' := m?.orElse (fun _ => st.pending)
  return { inner := inner', pending := pending', outKey := outKey' }

/-- Pop and clear a party's pending outgoing message slot. -/
def PlainKeParty.popPending {Msg : Type} {P : PlainKeParty Msg}
    (st : PlainKePartyState P) : Option Msg × PlainKePartyState P :=
  (st.pending, { st with pending := none })

theorem PlainKeParty.isQueryBounded_stepInput {Msg : Type} {P : PlainKeParty Msg} {κ t : ℕ}
    (hP : P.IsBounded κ t) (st : PlainKePartyState P) :
    (P.stepInput κ st).IsQueryBounded t :=
  (hP.2.1 st.inner).bind_pure

theorem PlainKeParty.isQueryBounded_stepDeliver {Msg : Type} {P : PlainKeParty Msg} {κ t : ℕ}
    (hP : P.IsBounded κ t) (m : Msg) (st : PlainKePartyState P) :
    (P.stepDeliver κ m st).IsQueryBounded t :=
  (hP.2.2 m st.inner).bind_pure

/-- Plain-model unauthenticated two-party key-exchange protocol: two independent party machines
with no shared randomness, pre-shared key, PKI, or authenticated channel. -/
structure PlainKeProtocol (Msg : Type) : Type 1 where
  /-- Party `0` machine. -/
  party0 : PlainKeParty Msg
  /-- Party `1` machine. -/
  party1 : PlainKeParty Msg

/-- Both parties of `pi` satisfy per-activation call budget `t` at security parameter `kappa`. -/
def PlainKeProtocol.IsBounded {Msg : Type} (π : PlainKeProtocol Msg) (κ t : ℕ) : Prop :=
  π.party0.IsBounded κ t ∧ π.party1.IsBounded κ t

/-- Compile a plain-model unauthenticated protocol into a UC `Protocol` over `UnauthNetQ`/`R`. -/
def PlainKeProtocol.toProtocol {Msg : Type} (π : PlainKeProtocol Msg) :
    Protocol 2 Unit (List Bool) (UnauthNetQ Msg) (UnauthNetR Msg) :=
  fun κ _ => {
    State := PlainKePartyState π.party0 × PlainKePartyState π.party1
    init := do
      let s0 ← π.party0.init κ
      let s1 ← π.party1.init κ
      return ({ inner := s0 }, { inner := s1 })
    handle q s :=
      match q with
      | .inl (i, ()) => if i = 0 then
          (fun p => (p.1, (p.2, s.2))) <$> ProbOracleComp.sample (π.party0.stepInput κ s.1)
        else (fun p => (p.1, (s.1, p.2))) <$> ProbOracleComp.sample (π.party1.stepInput κ s.2)
      | .inr (.recv i) => if i = 0 then
          let p := PlainKeParty.popPending s.1
          pure (.msg p.1, (p.2, s.2))
        else
          let p := PlainKeParty.popPending s.2
          pure (.msg p.1, (s.1, p.2))
      | .inr (.deliver i m) => if i = 0 then
          (fun s0' => (.ack, (s0', s.2))) <$> ProbOracleComp.sample (π.party0.stepDeliver κ m s.1)
        else (fun s1' => (.ack, (s.1, s1'))) <$>
          ProbOracleComp.sample (π.party1.stepDeliver κ m s.2) }

/-! ### Honest relay execution, agreement probability, and collision probability -/

section HonestAndStats

variable {Msg : Type}

/-- Execute one honest relay step on a pair of party states. -/
def honestStep (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (s : PlainKePartyState π.party0 × PlainKePartyState π.party1) :
    ProbComp (PlainKePartyState π.party0 × PlainKePartyState π.party1) :=
  match step with
  | .input 0 => (fun p => (p.2, s.2)) <$> π.party0.stepInput κ s.1
  | .input 1 => (fun p => (s.1, p.2)) <$> π.party1.stepInput κ s.2
  | .relay 0 => let p := PlainKeParty.popPending s.1; match p.1 with
    | none => pure (p.2, s.2)
    | some m => (fun s1' => (p.2, s1')) <$> π.party1.stepDeliver κ m s.2
  | .relay 1 => let p := PlainKeParty.popPending s.2; match p.1 with
    | none => pure (s.1, p.2)
    | some m => (fun s0' => (s0', p.2)) <$> π.party0.stepDeliver κ m s.1

/-- Execute a finite list of honest relay steps from state `s`. -/
def honestRunFrom (π : PlainKeProtocol Msg) (κ : ℕ) :
    List RelayStep → PlainKePartyState π.party0 × PlainKePartyState π.party1 →
      ProbComp (PlainKePartyState π.party0 × PlainKePartyState π.party1)
  | [], s => pure s
  | step :: rest, s => honestStep π κ step s >>= honestRunFrom π κ rest

/-- Full honest relay session outputting both parties' final polled outputs `(out0, out1)`. -/
def honestSession (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep) :
    ProbComp (Option (List Bool) × Option (List Bool)) := do
  let s0 ← π.party0.init κ
  let s1 ← π.party1.init κ
  let (s0', s1') ← honestRunFrom π κ sched ({ inner := s0 }, { inner := s1 })
  let (out0, _) ← π.party0.stepInput κ s0'
  let (out1, _) ← π.party1.stepInput κ s1'
  return (out0, out1)

/-- Agreed-key outcome of an honest session: `some k` iff both parties output the same key `k`. -/
def agreedKeyOf : Option (List Bool) × Option (List Bool) → Option (List Bool)
  | (some k0, some k1) => if k0 = k1 then some k0 else none
  | _ => none

/-- Distribution of the agreed key (or `none` on abort/disagreement) in an honest session. -/
def honestKeyLaw (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep) :
    ProbComp (Option (List Bool)) :=
  agreedKeyOf <$> honestSession π κ sched

/-- Boolean agreement event of an honest relay session. -/
def honestAgreeDist (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep) : ProbComp Bool :=
  (fun k? => k?.isSome) <$> honestKeyLaw π κ sched

/-- Honest agreement probability under relay schedule `sched` at security parameter `kappa`. -/
noncomputable def agreeProb (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep) : ℝ≥0 :=
  Game.succProbability (honestAgreeDist π κ sched).eval

/-- Collision predicate for two optional keys: true iff both are `some k` for the same `k`. -/
def sameSomeKey : Option (List Bool) → Option (List Bool) → Bool
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Disagreement predicate for two optional keys: true iff both are `some` and distinct. -/
def diffSomeKey : Option (List Bool) → Option (List Bool) → Bool
  | some a, some b => decide (a ≠ b)
  | _, _ => false

/-- Collision probability of two independent honest agreed-key draws. -/
noncomputable def agreeCollProb (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep) :
    ℝ≥0 :=
  Game.succProbability (do
    let a ← honestKeyLaw π κ sched
    let b ← honestKeyLaw π κ sched
    return sameSomeKey a b).eval

/-- Point-mass upper bound on `honestKeyLaw` bounds its collision probability `agreeCollProb` by
`agreeProb * mu`. -/
theorem agreeCollProb_le_of_eval_le (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep)
    {μ : ℝ≥0} (hμ : ∀ k, (honestKeyLaw π κ sched).eval (some k) ≤ μ) :
    agreeCollProb π κ sched ≤ agreeProb π κ sched * μ := by
  rw [← ENNReal.coe_le_coe, agreeCollProb, agreeProb, honestAgreeDist, ProbComp.eval_map,
    ENNReal.coe_mul, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ProbComp.eval_bind, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a => ?_
  cases a with
  | none =>
    simp [sameSomeKey]
  | some k =>
    have heq : (do
        let b ← honestKeyLaw π κ sched
        return sameSomeKey (some k) b).eval true =
        (honestKeyLaw π κ sched).eval (some k) := by
      rw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_single (some k)]
      · simp [sameSomeKey, ProbComp.eval_pure]
      · intro b hb; cases b with
        | none => simp [sameSomeKey, ProbComp.eval_pure]
        | some k' =>
          have hk : k ≠ k' := fun h => hb (congrArg some h.symm)
          simp [sameSomeKey, ProbComp.eval_pure, hk]
    rw [heq]
    simpa only [Option.isSome_some, ↓reduceIte] using mul_le_mul' le_rfl (hμ k)

/-- Exact identity: `agreeProb ^ 2 = agreeCollProb + Pr[diffSomeKey a b = true]`. -/
theorem agreeProb_sq_eq_coll_add_diff (π : PlainKeProtocol Msg) (κ : ℕ)
    (sched : List RelayStep) :
    agreeProb π κ sched ^ 2 =
      agreeCollProb π κ sched +
        Game.succProbability (do
          let a ← honestKeyLaw π κ sched
          let b ← honestKeyLaw π κ sched
          return diffSomeKey a b).eval := by
  let p := (honestKeyLaw π κ sched).eval
  let ind (f : Option (List Bool) → Option (List Bool) → Bool) a b : ℝ := if f a b then 1 else 0
  have hind (f) (a b) : 0 ≤ ind f a b ∧ ind f a b ≤ 1 := by
    simp only [ind]; split_ifs <;> norm_num
  have hsum_in (f) (a) : Summable (fun b => (p b).toReal * ind f a b) :=
    Probability.PMF.summable_toReal_mul_of_abs_le p _ (C := 1) fun b _ =>
      (abs_of_nonneg (hind f a b).1).trans_le (hind f a b).2
  have hsum_out (f) : Summable (fun a => (p a).toReal * ∑' b, (p b).toReal * ind f a b) :=
    Probability.PMF.summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ =>
      (abs_of_nonneg (tsum_nonneg fun b => mul_nonneg ENNReal.toReal_nonneg
        (hind f a b).1)).trans_le <|
        Probability.PMF.tsum_toReal_mul_le_of_support p (hsum_in f a) fun b _ => (hind f a b).2
  have hprob (f) : (Game.succProbability (honestKeyLaw π κ sched >>= fun a =>
        honestKeyLaw π κ sched >>= fun b => pure (f a b)).eval : ℝ) =
      ∑' a, (p a).toReal * ∑' b, (p b).toReal * ind f a b := by
    rw [Game.coe_succProbability, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun a => congrArg ((p a).toReal * ·) ?_
    rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun b => congrArg ((p b).toReal * ·) ?_
    cases h : f a b <;> simp [ind, ProbComp.eval_pure, h]
  have h1 : (agreeProb π κ sched : ℝ) = ∑' a, (p a).toReal * (if a.isSome then 1 else 0) := by
    rw [agreeProb, Game.coe_succProbability, honestAgreeDist, ProbComp.eval_map, PMF.map_apply,
      ENNReal.tsum_toReal_eq fun a => by
        split_ifs <;> [exact PMF.apply_ne_top _ a; exact ENNReal.zero_ne_top]]
    exact tsum_congr fun a => by cases a.isSome <;> simp [p]
  have hsq : (agreeProb π κ sched : ℝ) ^ 2 =
      ∑' a, (p a).toReal * ∑' b, (p b).toReal * ind (fun x y => x.isSome && y.isSome) a b := by
    let g a : ℝ := (p a).toReal * if a.isSome then 1 else 0
    rw [h1, sq]
    refine (tsum_mul_right (f := g)).symm.trans (tsum_congr fun a => ?_)
    rw [show g a = (p a).toReal * if a.isSome then 1 else 0 from rfl, mul_assoc,
      ← tsum_mul_left (a := if a.isSome then (1 : ℝ) else 0) (f := g)]
    refine congrArg ((p a).toReal * ·) (tsum_congr fun b => ?_)
    cases ha : a.isSome <;> cases hb : b.isSome <;> simp [g, ind, ha, hb]
  rw [← NNReal.coe_inj]
  push_cast
  rw [hsq, show (agreeCollProb π κ sched : ℝ) = _ from hprob sameSomeKey,
    show (((honestKeyLaw π κ sched >>= fun a => honestKeyLaw π κ sched >>= fun b =>
      pure (diffSomeKey a b)).eval true).toReal) = _ by
        simpa only [Game.coe_succProbability] using hprob diffSomeKey,
    ← (hsum_out sameSomeKey).tsum_add (hsum_out diffSomeKey)]
  refine tsum_congr fun a => ?_
  rw [← mul_add, ← (hsum_in sameSomeKey a).tsum_add (hsum_in diffSomeKey a)]
  refine congrArg ((p a).toReal * ·) (tsum_congr fun b => ?_)
  rcases a with _ | x <;> rcases b with _ | y
  · simp [ind, sameSomeKey, diffSomeKey]
  · simp [ind, sameSomeKey, diffSomeKey]
  · simp [ind, sameSomeKey, diffSomeKey]
  · by_cases h : x = y <;> simp [ind, sameSomeKey, diffSomeKey, h]

end HonestAndStats

/-! ### Key-independent view of `fke` at `C = empty` -/

/-- Projection of `KeState` retaining only the request and delivery flags, independent of `key`. -/
structure KeViewState : Type where
  /-- Party `0` request flag. -/
  req0 : Bool := false
  /-- Party `1` request flag. -/
  req1 : Bool := false
  /-- Party `0` delivery flag. -/
  out0 : Bool := false
  /-- Party `1` delivery flag. -/
  out1 : Bool := false
  deriving DecidableEq, Repr

/-- Set request flag for party `i` on `KeViewState`. -/
def KeViewState.setReq (v : KeViewState) (i : Fin 2) : KeViewState :=
  if i = 0 then { v with req0 := true } else { v with req1 := true }

/-- Set delivery flag for party `i` on `KeViewState`. -/
def KeViewState.setOut (v : KeViewState) (i : Fin 2) : KeViewState :=
  if i = 0 then { v with out0 := true } else { v with out1 := true }

/-- Read delivery flag for party `i` on `KeViewState`. -/
def KeViewState.out (v : KeViewState) (i : Fin 2) : Bool :=
  if i = 0 then v.out0 else v.out1

/-- Reconstruct an honest-mode `KeState` from `(kappa, k, v)`. -/
def mkKeState (κ : ℕ) (k : List Bool) (v : KeViewState) : KeState :=
  { secParam := κ, external := false, key := some k,
    req0 := v.req0, req1 := v.req1, out0 := v.out0, out1 := v.out1 }

/-- Deterministic network-port step of `corruptRouter empty ((fke keyGen dom).toProtocol kappa
empty)` on any honest-mode state `mkKeState kappa k v`, completely independent of `k` and `dom`. -/
def keViewStep (q : RoutedNetQ 2 Unit KeBackdoor) (v : KeViewState) :
    RoutedNetR (List Bool) (Bool × Bool) × KeViewState :=
  match q with
  | .inl _ => (.inl none, v)
  | .inr .status => (.inr (v.req0, v.req1), v)
  | .inr (.deliver i) =>
    let v' := v.setOut i
    (.inr (v'.req0, v'.req1), v')
  | .inr (.setKey _) => (.inr (v.req0, v.req1), v)

/-- Key-independent machine capturing `corruptRouter empty (fke.toProtocol kappa empty)` on the
network port. -/
def keView :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 Unit KeBackdoor) (RoutedNetR (List Bool) (Bool × Bool))) where
  State := KeViewState
  init := pure {}
  handle q v := pure (keViewStep q v)

theorem handle_corruptRouter_fke_empty (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (κ : ℕ) (k : List Bool)
    (q : RoutedNetQ 2 Unit KeBackdoor) (v : KeViewState) :
    ((corruptRouter (∅ : Finset (Fin 2)) ((fke keyGen dom).toProtocol κ ∅)).handle (.inr q)).run
      (mkKeState κ k v) =
      Prod.map _root_.id (mkKeState κ k) <$> (keView.handle q).run v := by
  rcases q with ⟨i, ⟨⟩⟩ | q
  · rfl
  · cases q with | status => rfl | deliver i => fin_cases i <;> rfl | setKey _ => rfl

theorem runFrom_fke_empty (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (κ : ℕ) (k : List Bool) {α : Type}
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 Unit KeBackdoor) (RoutedNetR (List Bool) (Bool × Bool))) α)
    (v : KeViewState) :
    (corruptRouter (∅ : Finset (Fin 2)) ((fke keyGen dom).toProtocol κ ∅)).runFrom
      (liftNet program) (mkKeState κ k v) =
      Prod.map _root_.id (mkKeState κ k) <$> keView.runFrom program v :=
  runFrom_liftNet_map_state
    (corruptRouter (∅ : Finset (Fin 2)) ((fke keyGen dom).toProtocol κ ∅))
    keView (mkKeState κ k) (handle_corruptRouter_fke_empty keyGen dom κ k) program v

/-- Query substitution mapping `execSpec 2 Unit Unit` into `execSpec 2 Unit (List Bool)` by
discarding every party-port output. -/
def ignorePartySub {AdvQ AdvR : Type}
    (q : ℕ ⊕ ((Fin 2 × Unit) ⊕ AdvQ)) :
    ProbOracleComp (execSpec 2 Unit (List Bool) AdvQ AdvR)
      (probOracleSpec (execSpec 2 Unit Unit AdvQ AdvR) q) :=
  match q with
  | Sum.inl b => OracleComp.query (Sum.inl b)
  | Sum.inr (Sum.inl (i, ())) => queryParty i () >>= fun _ => pure (some ())
  | Sum.inr (Sum.inr aq) => queryAdv aq

/-- Embed a program that receives `Unit` on party queries into `execSpec 2 Unit (List Bool)` by
structurally discarding every party-port output. -/
def liftIgnoreParty {AdvQ AdvR α : Type} :
    ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α →
      ProbOracleComp (execSpec 2 Unit (List Bool) AdvQ AdvR) α :=
  OracleComp.substitute ignorePartySub

@[simp] theorem liftIgnoreParty_pure {AdvQ AdvR α : Type} (a : α) :
    liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR) (pure a) = pure a :=
  OracleComp.substitute_pure ignorePartySub a

@[simp] theorem liftIgnoreParty_bind {AdvQ AdvR α β : Type}
    (m : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α)
    (f : α → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) β) :
    liftIgnoreParty (m >>= f) = liftIgnoreParty m >>= fun a => liftIgnoreParty (f a) :=
  OracleComp.substitute_bind ignorePartySub m f

@[simp] theorem liftIgnoreParty_map {AdvQ AdvR α β : Type} (f : α → β)
    (m : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α) :
    liftIgnoreParty (f <$> m) = f <$> liftIgnoreParty m := by
  rw [← bind_pure_comp, liftIgnoreParty_bind]; simp only [liftIgnoreParty_pure, bind_pure_comp]

theorem liftIgnoreParty_query_inl {AdvQ AdvR : Type} (b : ℕ) :
    liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR)
      (OracleComp.query (spec := probOracleSpec (execSpec 2 Unit Unit AdvQ AdvR)) (Sum.inl b)) =
      OracleComp.query (Sum.inl b) :=
  OracleComp.substitute_query ignorePartySub (Sum.inl b)

@[simp] theorem liftIgnoreParty_queryParty {AdvQ AdvR : Type} (i : Fin 2) :
    liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR) (queryParty i ()) =
      queryParty i () >>= fun _ => pure (some ()) :=
  OracleComp.substitute_query ignorePartySub (Sum.inr (Sum.inl (i, ())))

@[simp] theorem liftIgnoreParty_queryAdv {AdvQ AdvR : Type} (q : AdvQ) :
    liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR) (queryAdv q) = queryAdv q :=
  OracleComp.substitute_query ignorePartySub (Sum.inr (Sum.inr q))

@[simp] theorem liftIgnoreParty_sample {AdvQ AdvR α : Type} (m : ProbComp α) :
    liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR) (ProbOracleComp.sample m) =
      ProbOracleComp.sample m := by
  induction m using OracleComp.induction with
  | pure a => simp [ProbOracleComp.sample]
  | query_bind b f ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, liftIgnoreParty_bind]
    rw [show liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR)
        (ProbOracleComp.sample (OracleComp.query b)) = ProbOracleComp.sample (OracleComp.query b)
      from by simp only [ProbOracleComp.sample, OracleComp.substitute_query]
              exact liftIgnoreParty_query_inl b]
    exact bind_congr ih

/-- Key-independent shadow execution machine for `fke` at `C = empty` on `liftIgnoreParty`
programs. -/
private def keShadowMachine {AdvQ AdvR : Type}
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR) (κ : ℕ) :
    Machine OracleSpec.empty (execSpec 2 Unit Unit AdvQ AdvR) where
  State := (S κ ∅).State × KeViewState
  init := (fun stS => (stS, {})) <$> (S κ ∅).init
  handle q st :=
    match q with
    | .inl (i, ()) => pure (some (), (st.1, st.2.setReq i))
    | .inr aq =>
      (fun ((out, stS'), v') => (out, (stS', v'))) <$>
        keView.runFrom (((S κ ∅).handle aq).run st.1) st.2

private def fkeExecState {AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    (κ : ℕ) (stS : (S κ ∅).State) (k : List Bool) (v : KeViewState) :
    (execMachine (fke keyGen dom).toProtocol S κ ∅).State := (stS, mkKeState κ k v)

private def shadowState {AdvQ AdvR : Type}
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    (κ : ℕ) (stS : (S κ ∅).State) (v : KeViewState) :
    (keShadowMachine S κ).State := (stS, v)

private theorem handle_execMachine_fke_empty_party {AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    (κ : ℕ) (k : List Bool) (i : Fin 2) (stS : (S κ ∅).State) (v : KeViewState) :
    ((execMachine (fke keyGen dom).toProtocol S κ ∅).handle (.inl (i, ()))).run
      (fkeExecState keyGen dom S κ stS k v) =
      pure (if (v.setReq i).out i then some k else none,
        fkeExecState keyGen dom S κ stS k (v.setReq i)) := by
  fin_cases i <;> rfl

private theorem handle_execMachine_fke_empty_adv {AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    (κ : ℕ) (k : List Bool) (aq : AdvQ) (stS : (S κ ∅).State) (v : KeViewState) :
    ((execMachine (fke keyGen dom).toProtocol S κ ∅).handle (.inr aq)).run
      (fkeExecState keyGen dom S κ stS k v) =
      (fun x : (AdvR × (S κ ∅).State) × KeViewState =>
        (x.1.1, fkeExecState keyGen dom S κ x.1.2 k x.2)) <$>
        keView.runFrom (((S κ ∅).handle aq).run stS) v := by
  have h1 := execMachine_handle_inr (fke keyGen dom).toProtocol S κ ∅ aq
    (fkeExecState keyGen dom S κ stS k v)
  have h2 := runFrom_fke_empty keyGen dom κ k (((S κ ∅).handle aq).run stS) v
  rw [h1]
  change (fun x : (AdvR × (S κ ∅).State) × ((fke keyGen dom).toProtocol κ ∅).State =>
    (x.1.1, (x.1.2, x.2))) <$> _ = _
  dsimp only [fkeExecState] at h2 ⊢
  rw [h2]
  exact Functor.map_map _ _ _

private theorem runFrom_execMachine_fke_empty_liftIgnoreParty {AdvQ AdvR α : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    (κ : ℕ) (k : List Bool)
    (prog : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α)
    (stS : (S κ ∅).State) (v : KeViewState) :
    (execMachine (fke keyGen dom).toProtocol S κ ∅).runFrom (liftIgnoreParty prog)
      (fkeExecState keyGen dom S κ stS k v) =
      Prod.map _root_.id (fun st => fkeExecState keyGen dom S κ st.1 k st.2) <$>
        (keShadowMachine S κ).runFrom prog (shadowState S κ stS v) := by
  induction prog using OracleComp.induction generalizing stS v with
  | pure a =>
    rw [liftIgnoreParty_pure, Machine.runFrom_pure, Machine.runFrom_pure, map_pure]
    rfl
  | query_bind q f ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k' | ⟨⟨i, ⟨⟩⟩ | aq⟩
    · have hl := (liftIgnoreParty_bind (AdvQ := AdvQ) (AdvR := AdvR)
        (OracleComp.query (Sum.inl k')) f).trans (by rw [liftIgnoreParty_query_inl])
      rw [hl, Machine.runFrom_bind, Machine.runFrom_bind,
        Machine.runFrom_query_inl, Machine.runFrom_query_inl]
      uc_norm [ih]
    · have hl : liftIgnoreParty (AdvQ := AdvQ) (AdvR := AdvR) (queryParty i () >>= f) =
          queryParty i () >>= fun _ => liftIgnoreParty (f (some ())) := by
        rw [liftIgnoreParty_bind, liftIgnoreParty_queryParty, bind_assoc]; rfl
      rw [show OracleComp.query (Sum.inr (Sum.inl (i, ()))) >>= f = queryParty i () >>= f from rfl,
        hl, Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_query, handle_execMachine_fke_empty_party]
      uc_norm [keShadowMachine, shadowState, ih (some ()) stS (v.setReq i)]
    · have hl := (liftIgnoreParty_bind (AdvQ := AdvQ) (AdvR := AdvR) (queryAdv aq) f).trans
        (by rw [liftIgnoreParty_queryAdv])
      rw [show OracleComp.query (Sum.inr (Sum.inr aq)) >>= f = queryAdv aq >>= f from rfl,
        hl, Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_query, handle_execMachine_fke_empty_adv keyGen dom S κ k aq stS v]
      change (do
          let x ← (fun x : (AdvR × (S κ ∅).State) × KeViewState =>
            (x.1.1, fkeExecState keyGen dom S κ x.1.2 k x.2)) <$>
            keView.runFrom (((S κ ∅).handle aq).run stS) v
          (execMachine (fke keyGen dom).toProtocol S κ ∅).runFrom (liftIgnoreParty (f x.1)) x.2) =
        Prod.map _root_.id (fun st : (S κ ∅).State × KeViewState =>
          fkeExecState keyGen dom S κ st.1 k st.2) <$> (do
          let x ← (fun x : (AdvR × (S κ ∅).State) × KeViewState =>
            (x.1.1, shadowState S κ x.1.2 x.2)) <$>
            keView.runFrom (((S κ ∅).handle aq).run stS) v
          (keShadowMachine S κ).runFrom (f x.1) x.2)
      have hR : (Prod.map _root_.id (fun st : (S κ ∅).State × KeViewState =>
            fkeExecState keyGen dom S κ st.1 k st.2) <$>
          ((keView.runFrom (((S κ ∅).handle aq).run stS) v).bind fun x =>
            (keShadowMachine S κ).runFrom (f x.1.1) (shadowState S κ x.1.2 x.2))) =
          (Prod.map _root_.id (fun st : (S κ ∅).State × KeViewState =>
            fkeExecState keyGen dom S κ st.1 k st.2) <$>
          (((fun x : (AdvR × (S κ ∅).State) × keView.State =>
              (x.1.1, shadowState S κ x.1.2 x.2)) <$>
            keView.runFrom (((S κ ∅).handle aq).run stS) v).bind fun x =>
            (keShadowMachine S κ).runFrom (f x.1) x.2)) := by
        have hbm {α β γ : Type} (g : α → β) (m : ProbOracleComp OracleSpec.empty α)
            (k : β → ProbOracleComp OracleSpec.empty γ) :
            PFunctor.FreeM.bind (g <$> m) k = PFunctor.FreeM.bind m (fun a => k (g a)) := by
          rw [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_eq_bind, bind_map_left]
        exact congrArg _ (hbm (fun x : (AdvR × (S κ ∅).State) × keView.State =>
          (x.1.1, shadowState S κ x.1.2 x.2))
          (keView.runFrom (((S κ ∅).handle aq).run stS) v)
          (fun x => (keShadowMachine S κ).runFrom (f x.1) x.2)).symm
      exact (bind_map_left _ _ _).trans <|
        (bind_congr fun x : (AdvR × (S κ ∅).State) × KeViewState => ih x.1.1 x.1.2 x.2).trans <|
          (map_bind _ _ _).symm.trans hR

/-! ### Honest-relay and MITM environments -/

section Environments

variable {Msg : Type}

/-- Convenience alias for the routed network query type of `PlainKeProtocol`. -/
abbrev PlainKeNetQ (Msg : Type) : Type := RoutedNetQ 2 Unit (UnauthNetQ Msg)

/-- Convenience alias for the routed network reply type of `PlainKeProtocol`. -/
abbrev PlainKeNetR (Msg : Type) : Type := RoutedNetR (List Bool) (UnauthNetR Msg)

/-- Honest relay step executed via UC party and dummy-adversary queries. -/
def honestEnvStep (step : RelayStep) :
    ProbOracleComp (execSpec 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg)) Unit :=
  match step with
  | .input i => queryParty i () >>= fun _ => pure ()
  | .relay src => do
    let r ← queryAdv (.inr (.recv src))
    match r with
    | .inr (.msg (some m)) =>
      let _ ← queryAdv (.inr (.deliver (if src = 0 then 1 else 0) m))
      pure ()
    | _ => pure ()

/-- Execute a finite list of honest relay steps in a UC environment. -/
def honestEnvRun :
    List RelayStep →
      ProbOracleComp (execSpec 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg)) Unit
  | [] => pure ()
  | step :: rest => honestEnvStep step >>= fun _ => honestEnvRun rest

/-- Honest-execution environment (`C = empty`) running `sched`, polling both parties, and
returning `true` iff both output the same key. -/
def honestKeyEnv (sched : List RelayStep) :
    Environment 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg) := fun _ _ => do
  honestEnvRun sched
  let out0 ← queryParty 0 ()
  let out1 ← queryParty 1 ()
  return (agreedKeyOf (out0, out1)).isSome

private def plainKeState (π : PlainKeProtocol Msg) (κ : ℕ)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).State := (s0, s1)

private theorem init_plainKeRouter (π : PlainKeProtocol Msg) (κ : ℕ) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).init =
      (do
        let s0 ← π.party0.init κ
        let s1 ← π.party1.init κ
        return plainKeState π κ { inner := s0 } { inner := s1 }) := rfl

private theorem handle_plainKe_input0 (π : PlainKeProtocol Msg) (κ : ℕ)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle (.inl (0, ()))).run
      (plainKeState π κ s0 s1) = (fun p => (p.1, plainKeState π κ p.2 s1)) <$>
        ProbOracleComp.sample (π.party0.stepInput κ s0) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]; rfl

private theorem handle_plainKe_input1 (π : PlainKeProtocol Msg) (κ : ℕ)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle (.inl (1, ()))).run
      (plainKeState π κ s0 s1) = (fun p => (p.1, plainKeState π κ s0 p.2)) <$>
        ProbOracleComp.sample (π.party1.stepInput κ s1) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]; rfl

private theorem handle_plainKe_recv0 (π : PlainKeProtocol Msg) (κ : ℕ)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle (.inr (.inr (.recv 0)))).run
      (plainKeState π κ s0 s1) =
      let p := PlainKeParty.popPending s0
      pure (.inr (.msg p.1), plainKeState π κ p.2 s1) := by
  rw [corruptRouter_handle_inr_inr]; uc_norm [PlainKeProtocol.toProtocol, plainKeState, StateT.run]

private theorem handle_plainKe_recv1 (π : PlainKeProtocol Msg) (κ : ℕ)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle (.inr (.inr (.recv 1)))).run
      (plainKeState π κ s0 s1) =
      let p := PlainKeParty.popPending s1
      pure (.inr (.msg p.1), plainKeState π κ s0 p.2) := by
  rw [corruptRouter_handle_inr_inr]; uc_norm [PlainKeProtocol.toProtocol, plainKeState, StateT.run]

private theorem handle_plainKe_deliver0 (π : PlainKeProtocol Msg) (κ : ℕ) (m : Msg)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle
      (.inr (.inr (.deliver 0 m)))).run (plainKeState π κ s0 s1) =
      (fun s0' => (.inr .ack, plainKeState π κ s0' s1)) <$>
        ProbOracleComp.sample (π.party0.stepDeliver κ m s0) := by
  dsimp only [corruptRouter, routeNet, PlainKeProtocol.toProtocol, plainKeState, StateT.run,
    Functor.map, StateT.map]
  rw [ite_eq_left rfl, PFunctor.FreeM.map_eq_map, bind_map_left]
  exact bind_pure_comp (m := ProbOracleComp OracleSpec.empty) _ _

private theorem handle_plainKe_deliver1 (π : PlainKeProtocol Msg) (κ : ℕ) (m : Msg)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    ((corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).handle
      (.inr (.inr (.deliver 1 m)))).run (plainKeState π κ s0 s1) =
      (fun s1' => (.inr .ack, plainKeState π κ s0 s1')) <$>
        ProbOracleComp.sample (π.party1.stepDeliver κ m s1) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [corruptRouter, routeNet, PlainKeProtocol.toProtocol, plainKeState, StateT.run,
    Functor.map, StateT.map]
  rw [ite_eq_right hne, PFunctor.FreeM.map_eq_map, bind_map_left]
  exact bind_pure_comp (m := ProbOracleComp OracleSpec.empty) _ _

private theorem runFrom_honestEnvStep (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom (honestEnvStep step)
      (plainKeState π κ s0 s1) = (fun p => ((), plainKeState π κ p.1 p.2)) <$>
        ProbOracleComp.sample (honestStep π κ step (s0, s1)) := by
  match step with
  | .input 0 => uc_norm [honestEnvStep, honestStep, queryParty, handle_plainKe_input0 π κ s0 s1,
      bind_pure_comp]
  | .input 1 => uc_norm [honestEnvStep, honestStep, queryParty, handle_plainKe_input1 π κ s0 s1,
      bind_pure_comp]
  | .relay 0 =>
    uc_norm [honestEnvStep, honestStep, queryAdv, handle_plainKe_recv0 π κ s0 s1]
    cases (PlainKeParty.popPending s0).1 with
    | none => uc_norm
    | some m => rw [ite_eq_left rfl]; uc_norm [queryAdv, handle_plainKe_deliver1 π κ m,
        bind_pure_comp]
  | .relay 1 =>
    have hne : (1 : Fin 2) ≠ 0 := by decide
    uc_norm [honestEnvStep, honestStep, queryAdv, handle_plainKe_recv1 π κ s0 s1]
    cases (PlainKeParty.popPending s1).1 with
    | none => uc_norm
    | some m => rw [ite_eq_right hne]; uc_norm [queryAdv, handle_plainKe_deliver0 π κ m,
        bind_pure_comp]

private theorem runFrom_honestEnvRun (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep)
    (s0 : PlainKePartyState π.party0) (s1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom (honestEnvRun sched)
      (plainKeState π κ s0 s1) =
      (fun p => ((), plainKeState π κ p.1 p.2)) <$>
        ProbOracleComp.sample (honestRunFrom π κ sched (s0, s1)) := by
  induction sched generalizing s0 s1 with
  | nil => rw [honestEnvRun, honestRunFrom, Machine.runFrom_pure, ProbOracleComp.sample_pure,
      map_pure]
  | cons step rest ih =>
    rw [honestEnvRun, honestRunFrom, Machine.runFrom_bind, runFrom_honestEnvStep π κ step s0 s1]
    uc_norm [ih]

/-- Honest UC execution against `dummyAdversary` at `C = empty` matches `honestAgreeDist`. -/
theorem eval_exec_honestKeyEnv (π : PlainKeProtocol Msg) (sched : List RelayStep)
    (κ : ℕ) (z : List Bool) :
    (exec π.toProtocol (dummyAdversary 2 _ _) ∅ (honestKeyEnv sched) κ z).eval =
      (honestAgreeDist π κ sched).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestKeyEnv, honestAgreeDist,
    honestKeyLaw, honestSession, init_plainKeRouter, runFrom_honestEnvRun,
    handle_plainKe_input0 π κ, handle_plainKe_input1 π κ]

/-- One step of MITM session `0`: real party `0` interacts with local copy `s1` of party `1`,
ignoring all intermediate party-`0` return values. -/
def mitmSession0Step (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (s1 : PlainKePartyState π.party1) :
    ProbOracleComp (execSpec 2 Unit Unit (PlainKeNetQ Msg) (PlainKeNetR Msg))
      (PlainKePartyState π.party1) :=
  match step with
  | .input 0 => ProbOracleComp.query (.inl (0, ())) >>= fun _ => pure s1
  | .input 1 => Prod.snd <$> ProbOracleComp.sample (π.party1.stepInput κ s1)
  | .relay 0 => do
    let r ← queryAdv (.inr (.recv 0))
    match r with
    | .inr (.msg (some m)) => ProbOracleComp.sample (π.party1.stepDeliver κ m s1)
    | _ => pure s1
  | .relay 1 =>
    let p := PlainKeParty.popPending s1
    match p.1 with
    | none => pure p.2
    | some m => queryAdv (.inr (.deliver 0 m)) >>= fun _ => pure p.2

/-- Run MITM session `0` along relay schedule `sched`. -/
def mitmSession0 (π : PlainKeProtocol Msg) (κ : ℕ) :
    List RelayStep → PlainKePartyState π.party1 →
      ProbOracleComp (execSpec 2 Unit Unit (PlainKeNetQ Msg) (PlainKeNetR Msg))
        (PlainKePartyState π.party1)
  | [], s1 => pure s1
  | step :: rest, s1 => mitmSession0Step π κ step s1 >>= mitmSession0 π κ rest

/-- One step of MITM session `1`: real party `1` interacts with local copy `s0` of party `0`,
ignoring all intermediate party-`1` return values. -/
def mitmSession1Step (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (s0 : PlainKePartyState π.party0) :
    ProbOracleComp (execSpec 2 Unit Unit (PlainKeNetQ Msg) (PlainKeNetR Msg))
      (PlainKePartyState π.party0) :=
  match step with
  | .input 0 => Prod.snd <$> ProbOracleComp.sample (π.party0.stepInput κ s0)
  | .input 1 => ProbOracleComp.query (.inl (1, ())) >>= fun _ => pure s0
  | .relay 0 =>
    let p := PlainKeParty.popPending s0
    match p.1 with
    | none => pure p.2
    | some m => queryAdv (.inr (.deliver 1 m)) >>= fun _ => pure p.2
  | .relay 1 => do
    let r ← queryAdv (.inr (.recv 1))
    match r with
    | .inr (.msg (some m)) => ProbOracleComp.sample (π.party0.stepDeliver κ m s0)
    | _ => pure s0

/-- Run MITM session `1` along relay schedule `sched`. -/
def mitmSession1 (π : PlainKeProtocol Msg) (κ : ℕ) :
    List RelayStep → PlainKePartyState π.party0 →
      ProbOracleComp (execSpec 2 Unit Unit (PlainKeNetQ Msg) (PlainKeNetR Msg))
        (PlainKePartyState π.party0)
  | [], s0 => pure s0
  | step :: rest, s0 => mitmSession1Step π κ step s0 >>= mitmSession1 π κ rest

/-- **Active-impersonation MITM environment (`C = empty`):** runs real party `0` against a local
copy of honest party `1`, ignoring intermediate party-`0` outputs, then polls `out0` and checks
whether `out0` agrees with local party `1`'s key `k1?`. -/
def mitmImpersonateEnv (π : PlainKeProtocol Msg) (sched : List RelayStep) :
    Environment 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg) := fun κ _ => do
  let s1₀ ← ProbOracleComp.sample (π.party1.init κ)
  let s1' ← liftIgnoreParty (mitmSession0 π κ sched { inner := s1₀ })
  let (k1?, _) ← ProbOracleComp.sample (π.party1.stepInput κ s1')
  let out0 ← queryParty 0 ()
  return (agreedKeyOf (out0, k1?)).isSome

/-- **Two-session MITM disagreement environment (`C = empty`):** runs real party `0` against a
local copy of `party1` and real party `1` against a local copy of `party0`, ignoring intermediate
party outputs, then polls `(out0, out1)` and checks `out0 = k1'`, `out1 = k0'`, and `k1' != k0'`. -/
def mitmSplitEnv (π : PlainKeProtocol Msg) (sched : List RelayStep) :
    Environment 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg) := fun κ _ => do
  let s1₀ ← ProbOracleComp.sample (π.party1.init κ)
  let s0₀ ← ProbOracleComp.sample (π.party0.init κ)
  let s1' ← liftIgnoreParty (mitmSession0 π κ sched { inner := s1₀ })
  let s0' ← liftIgnoreParty (mitmSession1 π κ sched { inner := s0₀ })
  let (k1?, _) ← ProbOracleComp.sample (π.party1.stepInput κ s1')
  let (k0?, _) ← ProbOracleComp.sample (π.party0.stepInput κ s0')
  let out0 ← queryParty 0 ()
  let out1 ← queryParty 1 ()
  return diffSomeKey (agreedKeyOf (out0, k1?)) (agreedKeyOf (k0?, out1))

/-! ### Call budgets for both MITM environments -/

theorem isQueryBounded_mitmSession0 {π : PlainKeProtocol Msg} {κ t : ℕ}
    (hπ : π.party1.IsBounded κ t) (sched : List RelayStep) (s1 : PlainKePartyState π.party1) :
    OracleComp.IsQueryBounded (mitmSession0 π κ sched s1) (sched.length * (t + 1)) := by
  induction sched generalizing s1 with
  | nil => simpa [mitmSession0] using OracleComp.IsCostBounded.pure s1 0
  | cons step rest ih =>
    have hstep : OracleComp.IsQueryBounded (mitmSession0Step π κ step s1) (t + 1) := by
      cases step with
      | input i =>
        fin_cases i
        · exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample
              (PlainKeParty.isQueryBounded_stepInput hπ s1))).mono (by omega)
      | relay src =>
        fin_cases src
        · rw [show t + 1 = 1 + t by omega]
          refine (OracleComp.IsCostBounded.query _).bind fun r => ?_
          rcases r with _ | ⟨(_ | m) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
          exact Machine.isQueryBounded_sample (PlainKeParty.isQueryBounded_stepDeliver hπ m s1)
        · dsimp only [mitmSession0Step]
          cases (PlainKeParty.popPending s1).1 with
          | none => exact OracleComp.IsCostBounded.pure _ _
          | some _ => exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact hstep.bind fun s1' => ih s1'

theorem isQueryBounded_mitmSession1 {π : PlainKeProtocol Msg} {κ t : ℕ}
    (hπ : π.party0.IsBounded κ t) (sched : List RelayStep) (s0 : PlainKePartyState π.party0) :
    OracleComp.IsQueryBounded (mitmSession1 π κ sched s0) (sched.length * (t + 1)) := by
  induction sched generalizing s0 with
  | nil => simpa [mitmSession1] using OracleComp.IsCostBounded.pure s0 0
  | cons step rest ih =>
    have hstep : OracleComp.IsQueryBounded (mitmSession1Step π κ step s0) (t + 1) := by
      cases step with
      | input i =>
        fin_cases i
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample
              (PlainKeParty.isQueryBounded_stepInput hπ s0))).mono (by omega)
        · exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
      | relay src =>
        fin_cases src
        · dsimp only [mitmSession1Step]
          cases (PlainKeParty.popPending s0).1 with
          | none => exact OracleComp.IsCostBounded.pure _ _
          | some _ => exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
        · rw [show t + 1 = 1 + t by omega]
          refine (OracleComp.IsCostBounded.query _).bind fun r => ?_
          rcases r with _ | ⟨(_ | m) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
          exact Machine.isQueryBounded_sample (PlainKeParty.isQueryBounded_stepDeliver hπ m s0)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact hstep.bind fun s0' => ih s0'

private theorem isQueryBounded_liftIgnoreParty {AdvQ AdvR α : Type}
    {m : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α} {b : ℕ}
    (hm : OracleComp.IsQueryBounded m b) :
    OracleComp.IsQueryBounded (liftIgnoreParty m) b := by
  rw [liftIgnoreParty, OracleComp.substitute_eq_interpret]
  refine hm.interpret fun q => ?_
  rcases q with _ | ⟨⟨_, ⟨⟩⟩ | _⟩
  · exact OracleComp.IsCostBounded.query _
  · exact (OracleComp.IsCostBounded.query _).bind_pure
  · exact OracleComp.IsCostBounded.query _

private theorem isExtQueryBounded_liftIgnoreParty {AdvQ AdvR α : Type}
    {m : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α} {b : ℕ}
    (hm : ProbOracleComp.IsQueryBounded m b) :
    ProbOracleComp.IsQueryBounded (liftIgnoreParty m) b := by
  rw [liftIgnoreParty, OracleComp.substitute_eq_interpret]
  refine hm.interpret fun q => ?_
  rcases q with k | ⟨⟨_, ⟨⟩⟩ | _⟩
  · exact OracleComp.IsCostBounded.query (Sum.inl k)
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact ProbOracleComp.IsQueryBounded.query _

/-- External-query budget for `mitmSession0`: at most `sched.length` external queries, with no
bound required on `pi`. -/
theorem isExtQueryBounded_mitmSession0 (π : PlainKeProtocol Msg) (κ : ℕ)
    (sched : List RelayStep) (s1 : PlainKePartyState π.party1) :
    ProbOracleComp.IsQueryBounded (mitmSession0 π κ sched s1) sched.length := by
  induction sched generalizing s1 with
  | nil => simpa [mitmSession0] using OracleComp.IsCostBounded.pure s1 0
  | cons step rest ih =>
    have hstep : ProbOracleComp.IsQueryBounded (mitmSession0Step π κ step s1) 1 := by
      cases step with
      | input i =>
        fin_cases i
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.sample _)).mono (Nat.zero_le 1)
      | relay src =>
        fin_cases src
        · refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => ?_
          rcases r with _ | ⟨(_ | m) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 0
          exact ProbOracleComp.IsQueryBounded.sample _
        · dsimp only [mitmSession0Step]
          cases (PlainKeParty.popPending s1).1 with
          | none => exact OracleComp.IsCostBounded.pure _ 1
          | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
    rw [List.length_cons, Nat.add_comm]
    exact hstep.bind fun s1' => ih s1'

/-- External-query budget for `mitmSession1`: at most `sched.length` external queries, with no
bound required on `pi`. -/
theorem isExtQueryBounded_mitmSession1 (π : PlainKeProtocol Msg) (κ : ℕ)
    (sched : List RelayStep) (s0 : PlainKePartyState π.party0) :
    ProbOracleComp.IsQueryBounded (mitmSession1 π κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => simpa [mitmSession1] using OracleComp.IsCostBounded.pure s0 0
  | cons step rest ih =>
    have hstep : ProbOracleComp.IsQueryBounded (mitmSession1Step π κ step s0) 1 := by
      cases step with
      | input i =>
        fin_cases i
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.sample _)).mono (Nat.zero_le 1)
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      | relay src =>
        fin_cases src
        · dsimp only [mitmSession1Step]
          cases (PlainKeParty.popPending s0).1 with
          | none => exact OracleComp.IsCostBounded.pure _ 1
          | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
        · refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => ?_
          rcases r with _ | ⟨(_ | m) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 0
          exact ProbOracleComp.IsQueryBounded.sample _
    rw [List.length_cons, Nat.add_comm]
    exact hstep.bind fun s0' => ih s0'

/-- Pointwise external-query budget for `mitmImpersonateEnv pi sched`: at most `sched.length + 1`
external queries (private party samples cost `0`), requiring no bound on `pi`. -/
theorem isExtQueryBounded_mitmImpersonateEnv (π : PlainKeProtocol Msg)
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmImpersonateEnv π sched κ z) (sched.length + 1) :=
  ProbOracleComp.isCostBounded_sample_bind fun _ =>
    (isExtQueryBounded_liftIgnoreParty (isExtQueryBounded_mitmSession0 π κ sched _)).bind
      fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Pointwise external-query budget for `mitmSplitEnv pi sched`: at most `2 * sched.length + 2`
external queries (private party samples cost `0`), requiring no bound on `pi`. -/
theorem isExtQueryBounded_mitmSplitEnv (π : PlainKeProtocol Msg)
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmSplitEnv π sched κ z) (2 * sched.length + 2) := by
  rw [show 2 * sched.length + 2 = sched.length + (sched.length + (1 + 1)) by omega]
  exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (isExtQueryBounded_liftIgnoreParty (isExtQueryBounded_mitmSession0 π κ sched _)).bind
        fun _ =>
          (isExtQueryBounded_liftIgnoreParty (isExtQueryBounded_mitmSession1 π κ sched _)).bind
            fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                  (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Pointwise call budget for `mitmImpersonateEnv pi sched`. -/
theorem isQueryBounded_mitmImpersonateEnv {π : PlainKeProtocol Msg} {κ t : ℕ}
    (hπ : π.party1.IsBounded κ t) (sched : List RelayStep) (z : List Bool) :
    OracleComp.IsQueryBounded (mitmImpersonateEnv π sched κ z)
      (2 * t + sched.length * (t + 1) + 1) := by
  rw [show 2 * t + sched.length * (t + 1) + 1 = t + (sched.length * (t + 1) + (t + 1)) by omega]
  exact (Machine.isQueryBounded_sample hπ.1).bind fun _ =>
    (isQueryBounded_liftIgnoreParty (isQueryBounded_mitmSession0 hπ sched _)).bind fun s1' =>
      (Machine.isQueryBounded_sample (PlainKeParty.isQueryBounded_stepInput hπ s1')).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure

/-- Pointwise call budget for `mitmSplitEnv pi sched`. -/
theorem isQueryBounded_mitmSplitEnv {π : PlainKeProtocol Msg} {κ t : ℕ}
    (hπ : π.IsBounded κ t) (sched : List RelayStep) (z : List Bool) :
    OracleComp.IsQueryBounded (mitmSplitEnv π sched κ z)
      (4 * t + 2 * sched.length * (t + 1) + 2) := by
  let L := sched.length * (t + 1)
  simp only [mitmSplitEnv, show 4 * t + 2 * sched.length * (t + 1) + 2 =
      t + (t + (L + (L + (t + (t + (1 + 1)))))) by simp only [L]; rw [Nat.mul_assoc]; omega]
  refine (Machine.isQueryBounded_sample hπ.2.1).bind fun _ =>
    (Machine.isQueryBounded_sample hπ.1.1).bind fun _ =>
      (isQueryBounded_liftIgnoreParty (isQueryBounded_mitmSession0 hπ.2 sched _)).bind fun s1' =>
        (isQueryBounded_liftIgnoreParty (isQueryBounded_mitmSession1 hπ.1 sched _)).bind fun s0' =>
          (Machine.isQueryBounded_sample (PlainKeParty.isQueryBounded_stepInput hπ.2 s1')).bind
            fun _ => (Machine.isQueryBounded_sample
              (PlainKeParty.isQueryBounded_stepInput hπ.1 s0')).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ =>
                  (OracleComp.IsCostBounded.query _).bind_pure

/-- Polynomial call budget for `mitmImpersonateEnv` along a polynomial-length schedule. -/
theorem mitmImpersonateEnv_polyBounded {π : PlainKeProtocol Msg} {sched : ℕ → List RelayStep}
    {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.party1.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ) :
    Environment.PolyBounded (fun κ z => mitmImpersonateEnv π (sched κ) κ z)
      (2 * pP + pL * (pP + 1) + 1) := fun κ z =>
  (isQueryBounded_mitmImpersonateEnv (hπ κ) (sched κ) z).mono <| by
    have := Nat.mul_le_mul_right (pP.eval κ + 1) (hL κ)
    simp only [eval_add, eval_mul, eval_ofNat, eval_one]; omega

/-- Polynomial call budget for `mitmSplitEnv` along a polynomial-length schedule. -/
theorem mitmSplitEnv_polyBounded {π : PlainKeProtocol Msg} {sched : ℕ → List RelayStep}
    {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ) :
    Environment.PolyBounded (fun κ z => mitmSplitEnv π (sched κ) κ z)
      (4 * pP + 2 * pL * (pP + 1) + 2) := fun κ z =>
  (isQueryBounded_mitmSplitEnv (hπ κ) (sched κ) z).mono <| by
    have := Nat.mul_le_mul_right (pP.eval κ + 1) (Nat.mul_le_mul_left 2 (hL κ))
    simp only [eval_add, eval_mul, eval_ofNat, eval_one]; omega

/-! ### Real-world exact factorization for both MITM sessions -/

private theorem runFrom_mitmSession0Step (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (sP0 : PlainKePartyState π.party0) (sP1 s1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom
      (liftIgnoreParty (mitmSession0Step π κ step s1)) (plainKeState π κ sP0 sP1) =
      (fun p => (p.2, plainKeState π κ p.1 sP1)) <$>
        ProbOracleComp.sample (honestStep π κ step (sP0, s1)) := by
  match step with
  | .input 0 =>
    uc_norm [mitmSession0Step, honestStep, liftIgnoreParty_map, liftIgnoreParty_bind,
      liftIgnoreParty_queryParty, liftIgnoreParty_pure, queryParty,
      handle_plainKe_input0 π κ sP0 sP1, bind_pure_comp]
  | .input 1 =>
    uc_norm [mitmSession0Step, honestStep, ← ProbOracleComp.sample_map, liftIgnoreParty_sample,
      bind_pure_comp]
  | .relay 0 =>
    uc_norm [mitmSession0Step, honestStep, liftIgnoreParty_bind, liftIgnoreParty_queryAdv,
      queryAdv, handle_plainKe_recv0 π κ sP0 sP1]
    cases (PlainKeParty.popPending sP0).1 <;>
      [uc_norm [liftIgnoreParty_pure]; uc_norm [liftIgnoreParty_sample, bind_pure_comp]]
  | .relay 1 =>
    uc_norm [mitmSession0Step, honestStep]
    cases (PlainKeParty.popPending s1).1 with
    | none => uc_norm [liftIgnoreParty_pure]
    | some m => uc_norm [liftIgnoreParty_map, liftIgnoreParty_bind, liftIgnoreParty_queryAdv,
        liftIgnoreParty_pure, queryAdv, handle_plainKe_deliver0 π κ m, bind_pure_comp]

private theorem runFrom_mitmSession1Step (π : PlainKeProtocol Msg) (κ : ℕ) (step : RelayStep)
    (sP0 s0 : PlainKePartyState π.party0) (sP1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom
      (liftIgnoreParty (mitmSession1Step π κ step s0)) (plainKeState π κ sP0 sP1) =
      (fun p => (p.1, plainKeState π κ sP0 p.2)) <$>
        ProbOracleComp.sample (honestStep π κ step (s0, sP1)) := by
  match step with
  | .input 0 =>
    uc_norm [mitmSession1Step, honestStep, ← ProbOracleComp.sample_map, liftIgnoreParty_sample,
      bind_pure_comp]
  | .input 1 =>
    uc_norm [mitmSession1Step, honestStep, liftIgnoreParty_map, liftIgnoreParty_bind,
      liftIgnoreParty_queryParty, liftIgnoreParty_pure, queryParty,
      handle_plainKe_input1 π κ sP0 sP1, bind_pure_comp]
  | .relay 0 =>
    uc_norm [mitmSession1Step, honestStep]
    cases (PlainKeParty.popPending s0).1 with
    | none => uc_norm [liftIgnoreParty_pure]
    | some m =>
      uc_norm [liftIgnoreParty_map, liftIgnoreParty_bind, liftIgnoreParty_queryAdv,
        liftIgnoreParty_pure, queryAdv, handle_plainKe_deliver1 π κ m, bind_pure_comp]
  | .relay 1 =>
    uc_norm [mitmSession1Step, honestStep, liftIgnoreParty_bind, liftIgnoreParty_queryAdv,
      queryAdv, handle_plainKe_recv1 π κ sP0 sP1]
    cases (PlainKeParty.popPending sP1).1 <;>
      [uc_norm [liftIgnoreParty_pure]; uc_norm [liftIgnoreParty_sample, bind_pure_comp]]

private theorem runFrom_mitmSession0 (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep)
    (sP0 : PlainKePartyState π.party0) (sP1 s1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom
      (liftIgnoreParty (mitmSession0 π κ sched s1)) (plainKeState π κ sP0 sP1) =
      (fun p => (p.2, plainKeState π κ p.1 sP1)) <$>
        ProbOracleComp.sample (honestRunFrom π κ sched (sP0, s1)) := by
  induction sched generalizing sP0 s1 with
  | nil => rw [mitmSession0, honestRunFrom, liftIgnoreParty_pure, Machine.runFrom_pure,
      ProbOracleComp.sample_pure, map_pure]
  | cons step rest ih =>
    rw [mitmSession0, honestRunFrom, liftIgnoreParty_bind, Machine.runFrom_bind,
      runFrom_mitmSession0Step π κ step sP0 sP1 s1]; uc_norm [ih]

private theorem runFrom_mitmSession1 (π : PlainKeProtocol Msg) (κ : ℕ) (sched : List RelayStep)
    (sP0 s0 : PlainKePartyState π.party0) (sP1 : PlainKePartyState π.party1) :
    (corruptRouter (∅ : Finset (Fin 2)) (π.toProtocol κ ∅)).runFrom
      (liftIgnoreParty (mitmSession1 π κ sched s0)) (plainKeState π κ sP0 sP1) =
      (fun p => (p.1, plainKeState π κ sP0 p.2)) <$>
        ProbOracleComp.sample (honestRunFrom π κ sched (s0, sP1)) := by
  induction sched generalizing s0 sP1 with
  | nil => rw [mitmSession1, honestRunFrom, liftIgnoreParty_pure, Machine.runFrom_pure,
      ProbOracleComp.sample_pure, map_pure]
  | cons step rest ih =>
    rw [mitmSession1, honestRunFrom, liftIgnoreParty_bind, Machine.runFrom_bind,
      runFrom_mitmSession1Step π κ step sP0 s0 sP1]; uc_norm [ih]

/-- In the real execution with `C = empty` and `dummyAdversary`, `mitmImpersonateEnv` has the exact
same distribution as `honestAgreeDist`. -/
theorem eval_exec_real_mitmImpersonateEnv (π : PlainKeProtocol Msg) (sched : List RelayStep)
    (κ : ℕ) (z : List Bool) :
    (exec π.toProtocol (dummyAdversary 2 _ _) ∅ (mitmImpersonateEnv π sched) κ z).eval =
      (honestAgreeDist π κ sched).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, mitmImpersonateEnv, honestAgreeDist,
    honestKeyLaw, honestSession, init_plainKeRouter, runFrom_mitmSession0,
    handle_plainKe_input0 π κ]
  exact congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).trans
    (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      PMF.bind_comm _ _ _))))

/-- In the real execution with `C = empty` and `dummyAdversary`, `mitmSplitEnv` produces two
independent honest agreed-key draws and returns `diffSomeKey a b`. -/
theorem eval_exec_real_mitmSplitEnv (π : PlainKeProtocol Msg) (sched : List RelayStep)
    (κ : ℕ) (z : List Bool) :
    (exec π.toProtocol (dummyAdversary 2 _ _) ∅ (mitmSplitEnv π sched) κ z).eval =
      (do
        let a ← honestKeyLaw π κ sched
        let b ← honestKeyLaw π κ sched
        return diffSomeKey a b).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, mitmSplitEnv, honestKeyLaw,
    honestSession, init_plainKeRouter, runFrom_mitmSession0, runFrom_mitmSession1,
    handle_plainKe_input0 π κ, handle_plainKe_input1 π κ]
  refine congrArg (PMF.bind _) (funext fun sP0 => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun s1₀ => ?_)
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext a; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun p0 => ?_)
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind _) (funext fun sP1 =>
    congrArg (PMF.bind _) (funext fun s0₀ =>
      congrArg (PMF.bind _) (funext fun p1 =>
        congrArg (PMF.bind _) (funext fun kp1 => PMF.bind_comm _ _ _))))).trans ?_
  rw [PMF.bind_comm]
  have hswap (α : Type) (m : PMF α)
      (q0 : PMF (Option (List Bool) × PlainKePartyState π.party0))
      (q1 : PMF (Option (List Bool) × PlainKePartyState π.party1))
      (f : α → _ → _ → PMF Bool) :
      (m.bind fun r => q0.bind fun o0 => q1.bind fun kp1 => f r o0 kp1) =
        q0.bind fun o0 => q1.bind fun kp1 => m.bind fun r => f r o0 kp1 := by
    rw [PMF.bind_comm]; exact congrArg (PMF.bind q0) (funext fun _ => PMF.bind_comm _ _ _)
  refine (congrArg (PMF.bind _) (funext fun s0₀ => congrArg (PMF.bind _) (funext fun sP1 =>
    congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)))).trans ?_
  refine (congrArg (PMF.bind _) (funext fun s0₀ => congrArg (PMF.bind _) (funext fun sP1 =>
    hswap _ _ _ _ _))).trans ?_
  exact (congrArg (PMF.bind _) (funext fun _ => hswap _ _ _ _ _)).trans (hswap _ _ _ _ _)

/-- Real-world two-session MITM disagreement lower bound:
`agreeProb ^ 2 <= agreeCollProb + succProbability(real mitmSplitEnv)`. -/
theorem agreeProb_sq_le_coll_add_real_mitmSplitEnv (π : PlainKeProtocol Msg)
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) :
    agreeProb π κ sched ^ 2 ≤
      agreeCollProb π κ sched +
        Game.succProbability
          (exec π.toProtocol (dummyAdversary 2 _ _) ∅ (mitmSplitEnv π sched) κ z).eval := by
  rw [eval_exec_real_mitmSplitEnv, agreeProb_sq_eq_coll_add_diff]

/-! ### Ideal-world bounds against `fke` -/

/-- Key-independent shadow run underlying `mitmImpersonateEnv` against `fke` at `C = empty`. -/
private def impersonateShadow (π : PlainKeProtocol Msg)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg))
    (κ : ℕ) (sched : List RelayStep) : ProbComp (Option (List Bool) × Bool) := do
  let stS₀ ← (S κ ∅).init
  let s1₀ ← π.party1.init κ
  let (s1', (_, v')) ← Machine.closeProgram
    ((keShadowMachine S κ).runFrom (mitmSession0 π κ sched { inner := s1₀ }) (stS₀, {}))
  let (k1?, _) ← π.party1.stepInput κ s1'
  return (k1?, v'.out0)

private theorem init_execMachine_fke_empty {AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR) (κ : ℕ) :
    (execMachine (fke keyGen dom).toProtocol S κ ∅).init =
      (keyGen κ >>= fun k =>
        (fun stS => fkeExecState keyGen dom S κ stS k {}) <$> (S κ ∅).init) := by
  uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fke, ↓reduceIte, fkeExecState, mkKeState]
  refine bind_congr fun k => ?_
  rw [← bind_pure_comp]

/-- Ideal-world active-impersonation success bound: for every simulator `S` and every `keyGen`
with point masses bounded by `mu`, `mitmImpersonateEnv` succeeds with probability at most `mu`. -/
theorem succProbability_exec_fke_mitmImpersonateEnv_le (π : PlainKeProtocol Msg)
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg))
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) {μ : ℝ≥0}
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ) :
    Game.succProbability
      (exec (fke keyGen dom).toProtocol S ∅ (mitmImpersonateEnv π sched) κ z).eval ≤ μ := by
  have hexec :
      (exec (fke keyGen dom).toProtocol S ∅ (mitmImpersonateEnv π sched) κ z).eval =
        ((impersonateShadow π S κ sched).eval.bind fun p =>
          (keyGen κ).eval.bind fun k =>
            PMF.pure (if p.2 then (agreedKeyOf (some k, p.1)).isSome else false)) := by
    uc_norm [exec, Machine.run, Machine.link, init_execMachine_fke_empty, mitmImpersonateEnv,
      impersonateShadow, runFrom_execMachine_fke_empty_liftIgnoreParty keyGen dom S κ,
      handle_execMachine_fke_empty_party keyGen dom S κ, shadowState]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun stS₀ => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun s1₀ => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [PMF.bind_comm]
    rcases x with ⟨s1', stS', v'⟩
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun kp => congrArg (PMF.bind _) (funext fun k => ?_))
    change PMF.pure (agreedKeyOf (if v'.out0 = true then some k else none, kp.1)).isSome = _
    cases v'.out0 <;> cases kp.1 <;> rfl
  rw [hexec]
  refine Game.succProbability_bind_le_of_support _ _ fun p _ => ?_
  rcases p with ⟨_ | k1, _ | _⟩
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.succProbability_pure_false,
      zero_le]
  · dsimp only
    simp only [↓reduceIte, agreedKeyOf, Option.isSome_none, PMF.bind_const,
      Game.succProbability_pure_false, zero_le]
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.succProbability_pure_false,
      zero_le]
  · simp only [↓reduceIte, agreedKeyOf]
    have hsum : ((keyGen κ).eval.bind fun k =>
        PMF.pure (if k = k1 then some k else none).isSome) true = (keyGen κ).eval k1 := by
      rw [PMF.bind_apply, tsum_eq_single k1] <;> simp (config := { contextual := true })
    rw [Game.succProbability, hsum, ← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_toNNReal (PMF.apply_ne_top (keyGen κ).eval k1)] using hμ k1

/-- Ideal-world two-session MITM disagreement is identically `PMF.pure false` for every `keyGen`,
`dom`, simulator `S`, security parameter `kappa`, and auxiliary input `z`. -/
theorem eval_exec_fke_mitmSplitEnv_eq_pure_false (π : PlainKeProtocol Msg)
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg))
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) :
    (exec (fke keyGen dom).toProtocol S ∅ (mitmSplitEnv π sched) κ z).eval = PMF.pure false := by
  uc_norm [exec, Machine.run, Machine.link, init_execMachine_fke_empty, mitmSplitEnv,
    runFrom_execMachine_fke_empty_liftIgnoreParty keyGen dom S κ,
    handle_execMachine_fke_empty_party keyGen dom S κ]
  refine (bind_congr (g := fun _ => PMF.pure false) fun k => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun _ => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun _ => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun _ => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun _ => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun _ => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun kp1 => ?_).trans (PMF.bind_const _ _)
  refine (bind_congr (g := fun _ => PMF.pure false) fun kp0 => ?_).trans (PMF.bind_const _ _)
  have hout (b0 b1 : Bool) (kp1' kp0' : Option (List Bool)) :
      diffSomeKey (agreedKeyOf (if b0 then some k else none, kp1'))
        (agreedKeyOf (kp0', if b1 then some k else none)) = false := by
    cases b0 <;> cases b1 <;> cases kp1' <;> cases kp0' <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, agreedKeyOf, diffSomeKey] <;>
      split_ifs <;> simp_all
  exact congrArg PMF.pure (hout _ _ kp1.1 kp0.1)

/-! ### Quantitative trade-offs and impossibility theorems -/

/-- **Active-impersonation quantitative trade-off:** `agreeProb <= mu + adv(mitmImpersonateEnv)`. -/
theorem agreeProb_le_add_advantage_mitmImpersonate (π : PlainKeProtocol Msg)
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg))
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) {μ : ℝ≥0}
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ) :
    agreeProb π κ sched ≤
      μ + advantage π.toProtocol (fke keyGen dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (mitmImpersonateEnv π sched) κ z := by
  have h := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec π.toProtocol (dummyAdversary 2 _ _) ∅ (mitmImpersonateEnv π sched) κ z).eval)
    (g₁ := (exec (fke keyGen dom).toProtocol S ∅ (mitmImpersonateEnv π sched) κ z).eval) le_rfl
  rw [agreeProb, ← eval_exec_real_mitmImpersonateEnv π sched κ z]
  exact h.trans (add_le_add (succProbability_exec_fke_mitmImpersonateEnv_le π keyGen dom S sched
    κ z hμ) le_rfl)

/-- **Concrete `Game.IndistinguishableWithin` impersonation lower bound:** if `pi` and `S` are
`eps`-indistinguishable at `C = empty` under `ucWithinCalls`, then
`agreeProb <= mu + eps kappa (2 * t + sched.length * (t + 1) + 1)`. -/
theorem agreeProb_le_of_indistinguishableWithin_mitmImpersonate
    {π : PlainKeProtocol Msg} {keyGen : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t : ℕ} {μ : ℝ≥0} {ε : ℕ → ℕ → ℝ≥0}
    (hπ : π.party1.IsBounded κ t) (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hInd : Game.IndistinguishableWithin
      (ucDummyGame π.toProtocol) (ucGame (fke keyGen dom).toProtocol S) ucWithinCalls ε) :
    agreeProb π κ sched ≤ μ + ε κ (2 * t + sched.length * (t + 1) + 1) :=
  (agreeProb_le_add_advantage_mitmImpersonate π keyGen dom S sched κ [] hμ).trans
    (add_le_add le_rfl
      (hInd κ (2 * t + sched.length * (t + 1) + 1) ⟨∅, mitmImpersonateEnv π sched, []⟩
        (isQueryBounded_mitmImpersonateEnv hπ sched [])))

/-- **Two-session MITM disagreement quantitative trade-off (independent of `keyGen` and `dom`):**
`agreeProb ^ 2 <= agreeCollProb + adv(mitmSplitEnv)`. -/
theorem agreeProb_sq_le_coll_add_advantage_mitmSplit (π : PlainKeProtocol Msg)
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg))
    (sched : List RelayStep) (κ : ℕ) (z : List Bool) :
    agreeProb π κ sched ^ 2 ≤
      agreeCollProb π κ sched +
        advantage π.toProtocol (fke keyGen dom).toProtocol (dummyAdversary 2 _ _) S ∅
          (mitmSplitEnv π sched) κ z := by
  exact (agreeProb_sq_le_coll_add_real_mitmSplitEnv π sched κ z).trans
    (add_le_add le_rfl (by simp [advantage, eval_exec_fke_mitmSplitEnv_eq_pure_false]))

/-- **Concrete `Game.IndistinguishableWithin` two-session MITM lower bound:** if `pi` and `S` are
`eps`-indistinguishable at `C = empty` under `ucWithinCalls`, then
`agreeProb ^ 2 <= agreeCollProb + eps kappa (4 * t + 2 * sched.length * (t + 1) + 2)`. -/
theorem agreeProb_sq_le_coll_add_of_indistinguishableWithin_mitmSplit
    {π : PlainKeProtocol Msg} {keyGen : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hπ : π.IsBounded κ t)
    (hInd : Game.IndistinguishableWithin
      (ucDummyGame π.toProtocol) (ucGame (fke keyGen dom).toProtocol S) ucWithinCalls ε) :
    agreeProb π κ sched ^ 2 ≤
      agreeCollProb π κ sched + ε κ (4 * t + 2 * sched.length * (t + 1) + 2) :=
  (agreeProb_sq_le_coll_add_advantage_mitmSplit π keyGen dom S sched κ []).trans
    (add_le_add le_rfl
      (hInd κ (4 * t + 2 * sched.length * (t + 1) + 2) ⟨∅, mitmSplitEnv π sched, []⟩
        (isQueryBounded_mitmSplitEnv hπ sched [])))

/-- **Concrete dummy-adversary impossibility (impersonation).** -/
theorem not_emulatesDummyWithin_fke {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.party1.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {μ : ℝ≥0}
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hgap : μ + ε (2 * pP + pL * (pP + 1) + 1) κ < agreeProb π κ (sched κ)) :
    ¬ EmulatesDummyWithin π.toProtocol (fke keyGen dom).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  refine not_lt_of_ge ?_ hgap
  exact (agreeProb_le_add_advantage_mitmImpersonate π keyGen dom S (sched κ) κ [] hμ).trans
    (add_le_add le_rfl (hadv ∅ (fun κ' z => mitmImpersonateEnv π (sched κ') κ' z) _
      (mitmImpersonateEnv_polyBounded hπ hL) κ []))

/-- **Concrete `RealizesWithin` impossibility (impersonation).** -/
theorem not_realizesWithin_fke {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.party1.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {μ : ℝ≥0}
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hgap : μ + ε 1 (2 * pP + pL * (pP + 1) + 1) κ < agreeProb π κ (sched κ)) :
    ¬ RealizesWithin π.toProtocol (fke keyGen dom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fke hπ hL pD (ε 1) κ hμ hgap hd

/-- **Asymptotic plain-model UC key-exchange impossibility (impersonation):** no polynomial-call-
bounded plain-model unauthenticated protocol whose honest agreement probability eventually exceeds
`keyGen`'s point-mass bound by a constant `c > 0` UC-realizes `fke keyGen dom`. -/
theorem not_realizes_fke {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.party1.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    {μ : ℕ → ℝ≥0} (hμ : ∀ κ k, (keyGen κ).eval k ≤ μ κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hgap : ∀ᶠ κ in Filter.atTop, μ κ + c ≤ agreeProb π κ (sched κ)) :
    ¬ Realizes π.toProtocol (fke keyGen dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (2 * pP + pL * (pP + 1) + 1)
  have ht : Filter.Tendsto ε Filter.atTop (nhds 0) := by simpa using hε_neg 0
  obtain ⟨κ, hκ_gap, hκ_lt⟩ := (hgap.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ ((add_lt_add_iff_left (μ κ)).mpr hκ_lt)
  exact hκ_gap.trans <|
    (agreeProb_le_add_advantage_mitmImpersonate π keyGen dom S (sched κ) κ [] (hμ κ)).trans
      (add_le_add le_rfl (hε ∅ (fun κ' z => mitmImpersonateEnv π (sched κ') κ' z)
        (mitmImpersonateEnv_polyBounded hπ hL) κ []))

/-- **Concrete dummy-adversary impossibility (two-session MITM disagreement, any `keyGen`).** -/
theorem not_emulatesDummyWithin_fke_of_coll {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : agreeCollProb π κ (sched κ) + ε (4 * pP + 2 * pL * (pP + 1) + 2) κ <
      agreeProb π κ (sched κ) ^ 2) :
    ¬ EmulatesDummyWithin π.toProtocol (fke keyGen dom).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  refine not_lt_of_ge ?_ hgap
  exact (agreeProb_sq_le_coll_add_advantage_mitmSplit π keyGen dom S (sched κ) κ []).trans
    (add_le_add le_rfl (hadv ∅ (fun κ' z => mitmSplitEnv π (sched κ') κ' z) _
      (mitmSplitEnv_polyBounded hπ hL) κ []))

/-- **Concrete `RealizesWithin` impossibility (two-session MITM disagreement, any `keyGen`).** -/
theorem not_realizesWithin_fke_of_coll {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : agreeCollProb π κ (sched κ) + ε 1 (4 * pP + 2 * pL * (pP + 1) + 2) κ <
      agreeProb π κ (sched κ) ^ 2) :
    ¬ RealizesWithin π.toProtocol (fke keyGen dom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fke_of_coll hπ hL pD (ε 1) κ hgap hd

/-- **Asymptotic plain-model UC key-exchange impossibility (two-session MITM disagreement):**
holds for every `keyGen` and `dom` (even deterministic `keyGen`) whenever `agreeProb ^ 2`
eventually exceeds `agreeCollProb` by a constant `c > 0`. -/
theorem not_realizes_fke_of_coll {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {sched : ℕ → List RelayStep} {pP pL : Polynomial ℕ}
    (hπ : ∀ κ, π.IsBounded κ (pP.eval κ)) (hL : ∀ κ, (sched κ).length ≤ pL.eval κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hgap : ∀ᶠ κ in Filter.atTop,
      agreeCollProb π κ (sched κ) + c ≤ agreeProb π κ (sched κ) ^ 2) :
    ¬ Realizes π.toProtocol (fke keyGen dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (4 * pP + 2 * pL * (pP + 1) + 2)
  have ht : Filter.Tendsto ε Filter.atTop (nhds 0) := by simpa using hε_neg 0
  obtain ⟨κ, hκ_gap, hκ_lt⟩ := (hgap.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ ((add_lt_add_iff_left (agreeCollProb π κ (sched κ))).mpr hκ_lt)
  exact hκ_gap.trans <|
    (agreeProb_sq_le_coll_add_advantage_mitmSplit π keyGen dom S (sched κ) κ []).trans
      (add_le_add le_rfl (hε ∅ (fun κ' z => mitmSplitEnv π (sched κ') κ' z)
        (mitmSplitEnv_polyBounded hπ hL) κ []))

end Environments

/-! ### Closed non-vacuous witnesses -/

/-- One-round toy plain-model protocol: party `0` samples a uniform bit and sends it to party `1`,
and both parties output the singleton list `[b]`. -/
noncomputable def toyBitKe : PlainKeProtocol Bool where
  party0 := {
    State := Option Bool
    init _ := return none
    onInput _
      | none => do
        let b ← ProbComp.uniform Bool
        return (some [b], some b, some b)
      | some b => return (some [b], none, some b)
    onDeliver _ _ s := return (s.map fun b => [b], none, s) }
  party1 := {
    State := Option Bool
    init _ := return none
    onInput _ s := return (s.map fun b => [b], none, s)
    onDeliver _ b _ := return (some [b], none, some b) }

/-- Two-step honest relay schedule for `toyBitKe`: activate party `0` then relay to party `1`. -/
def toyBitSched : List RelayStep := [.input 0, .relay 0]

/-- `toyBitKe` has per-activation call budget `1` for every security parameter. -/
theorem toyBitKe_isBounded (κ : ℕ) : toyBitKe.IsBounded κ 1 := by
  refine ⟨⟨.pure _ 1, fun s => ?_, fun _ _ => .pure _ 1⟩,
    ⟨.pure _ 1, fun _ => .pure _ 1, fun _ _ => .pure _ 1⟩⟩
  cases s with
  | none => exact (OracleComp.IsCostBounded.query _).bind_pure
  | some _ => exact .pure _ 1

private theorem toyBitKe_honestKeyLaw (κ : ℕ) :
    (honestKeyLaw toyBitKe κ toyBitSched).eval =
      (ProbComp.uniform Bool).eval.map (fun b => some [b]) := by
  uc_norm [honestKeyLaw, honestSession, honestRunFrom, honestStep, toyBitKe, toyBitSched,
    PlainKeParty.stepInput, PlainKeParty.stepDeliver, PlainKeParty.popPending]
  exact congrArg (PMF.bind _) (funext fun _ => by simp [agreedKeyOf])

/-- `toyBitKe` achieves honest agreement probability `1` under `toyBitSched`. -/
theorem toyBitKe_agreeProb (κ : ℕ) : agreeProb toyBitKe κ toyBitSched = 1 := by
  rw [agreeProb, honestAgreeDist, ProbComp.eval_map, toyBitKe_honestKeyLaw, PMF.map_comp,
    Game.succProbability, PMF.map_apply, tsum_eq_add_tsum_ite true]
  simp [Function.comp, ENNReal.inv_two_add_inv_two]

/-- `toyBitKe` has honest agreed-key collision probability at most `1 / 2`. -/
theorem toyBitKe_agreeCollProb_le (κ : ℕ) :
    agreeCollProb toyBitKe κ toyBitSched ≤ (2 : ℝ≥0)⁻¹ := by
  simpa [toyBitKe_agreeProb] using agreeCollProb_le_of_eval_le toyBitKe κ toyBitSched
    (μ := (2 : ℝ≥0)⁻¹) fun k => by
      rw [toyBitKe_honestKeyLaw, PMF.map_apply]
      cases k with | nil => simp | cons b bs =>
        cases bs with | cons _ _ => simp | nil =>
          rw [tsum_eq_single b] <;> simp (config := { contextual := true }) [eq_comm]

private theorem uniform_singleton_eval_le (k : List Bool) :
    ((fun b => [b]) <$> ProbComp.uniform Bool).eval k ≤ (2 : ℝ≥0)⁻¹ := by
  rw [ProbComp.eval_map, PMF.map_apply]
  cases k with | nil => simp | cons b bs =>
    cases bs with | cons _ _ => simp | nil =>
      rw [tsum_eq_single b] <;> simp (config := { contextual := true }) [eq_comm]

/-- Closed witness instantiating `not_realizes_fke` against uniform-bit `fke`. -/
private example :
    ¬ Realizes toyBitKe.toProtocol
      (fke (fun _ => (fun b => [b]) <$> ProbComp.uniform Bool) (fun _ _ => true)) := by
  refine not_realizes_fke (sched := fun _ => toyBitSched)
    (pP := Polynomial.C 1) (pL := Polynomial.C 2)
    (fun κ => by simpa [Polynomial.eval_C] using (toyBitKe_isBounded κ).2)
    (fun _ => by simp [toyBitSched]) (μ := fun _ => (2 : ℝ≥0)⁻¹)
    (fun _ => uniform_singleton_eval_le) (c := (2 : ℝ≥0)⁻¹) (by norm_num)
    (Filter.Eventually.of_forall fun κ => by rw [toyBitKe_agreeProb]; norm_num)

/-- Closed witness instantiating `not_realizes_fke_of_coll` against a constant `keyGen`. -/
private example :
    ¬ Realizes toyBitKe.toProtocol (fke (fun _ => pure []) (fun _ _ => true)) := by
  refine not_realizes_fke_of_coll (sched := fun _ => toyBitSched)
    (pP := Polynomial.C 1) (pL := Polynomial.C 2)
    (fun κ => by simpa [Polynomial.eval_C] using toyBitKe_isBounded κ)
    (fun _ => by simp [toyBitSched]) (c := (2 : ℝ≥0)⁻¹) (by norm_num)
    (Filter.Eventually.of_forall fun κ => ?_)
  rw [toyBitKe_agreeProb]
  calc agreeCollProb toyBitKe κ toyBitSched + (2 : ℝ≥0)⁻¹
      ≤ (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ := add_le_add (toyBitKe_agreeCollProb_le κ) le_rfl
    _ = 1 ^ 2 := by norm_num

end Cslib.Crypto.Protocols.UC
