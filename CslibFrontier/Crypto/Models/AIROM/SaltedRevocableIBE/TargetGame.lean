/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime

/-!
# Trapdoor-Free Bilinear Diffie-Hellman Target Game for Salted Revocable IBE

Defines the trapdoor-free Bellare-Rogaway Bilinear Diffie-Hellman (BDH) simulation oracle, loops,
and target game `saltedRevIbeBDHGame` for adaptive `IND-RID-CPA` salted revocable IBE over a
bilinear pairing `pair : G1 ->_l[F] G2 ->_l[F] Gt`.

Given ONLY the asymmetric BDH challenge tuple `(pk1, pk2, uStar, qStar) = (msk * g1, msk * g2,
r * g1, c * g2)` (never `msk`, `r`, or `c`), the simulator:
* flips a uniform mode bit `mode : Bool` (`false` = Type 1 revoked-identity simulation planting
  `qStar` into `.epHash`; `true` = Type 2 unrevoked-identity simulation planting `qStar` into
  `.idHash`),
* draws uniform scalar tables `tId : Id -> F` and `tEp : Id x Epoch -> F`, answering non-planted
  identity/epoch hash queries with `t * g2` and key-extraction / key-update queries with `t * pk2`,
* plants `qStar` at the `targetIdx`-th fresh adversary query in the chosen tag family (with
  `targetIdx : Fin (revIbeAdvQueries q1 q2 T + 1)` covering both queried and unqueried targets),
* delivers an ideal random challenge ciphertext `(uStar, uPad)` upon an admissible challenge,
* extracts a candidate BDH solution `K - pair uStar (t * pk2)` from a uniformly chosen logged
  `.padHash` query `padIdx : Fin (revIbeAdvQueries q1 q2 T)`.

Also provides:
* `succProbability_saltedRevIbeBDHGame_const_pad_le`: sanity bound `<= 1 / |F|` for constant-pad
  query adversaries (submitting `.challenge id0 ep0 req0 ()` on round 1 and querying
  `.padHash id0 ep0 u0 k0` on round 2) whenever `k |-> k * pair g1 g2` is injective.
* Concrete `ZMod 2` positive-probability negative witnesses for `saltedRevIbeBDHGame` and
  admissibility / revocation-enforcement witnesses for the adaptive `IND-RID-CPA` games.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.RevIbePlantState`: stateful BDH simulation state.
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbePlantStep`,
  `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbePlantOracle`: trapdoor-free planting RO handler.
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeBdhSimPhase1`,
  `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeBdhSimPhase2`,
  `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeBdhSim`: trapdoor-free BDH simulation loops.
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.saltedRevIbeBDHGame`: trapdoor-free BDH target game.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.succProbability_saltedRevIbeBDHGame_const_pad_le`:
  sanity bound (`<= 1 / |F|`) on constant-pad query adversaries.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Trapdoor-Free Planting State and Oracle -/

/-- State maintained by the trapdoor-free Bellare-Rogaway BDH simulator:
`seen` records targets queried on the planted family (`Sum.inl id` in Type 2 mode or
`Sum.inr (id, ep)` in Type 1 mode), `roCount` counts fresh adversary queries to that family,
`planted` records where `qStar` was planted, and `padLog` logs salt-`a` `.padHash` queries. -/
public structure RevIbePlantState (Id Epoch G₁ Gₜ : Type) where
  /-- Targets seen on the planted hash family (either RO or key oracle). -/
  seen : List (Id ⊕ (Id × Epoch))
  /-- Count of fresh adversary RO queries on the planted hash family. -/
  roCount : ℕ
  /-- Target where the BDH element `qStar` was planted, if any. -/
  planted : Option (Id ⊕ (Id × Epoch))
  /-- Salt-`a` `.padHash` queries `(id, ep, eph, shared)` made by the adversary. -/
  padLog : List (Id × Epoch × G₁ × Gₜ)
  deriving DecidableEq

/-- Single-query transition on the planted hash family: returns `qStar` if `key` is planted (or
gets planted because `key` is fresh and `sim.roCount = targetIdx`), and `fallback` otherwise. -/
@[expose] public def revIbePlantStep {Id Epoch G₁ G₂ Gₜ : Type}
    [DecidableEq Id] [DecidableEq Epoch]
    (key : Id ⊕ (Id × Epoch)) (fallback qStar : G₂) (targetIdx : ℕ)
    (sim : RevIbePlantState Id Epoch G₁ Gₜ) : G₂ × RevIbePlantState Id Epoch G₁ Gₜ :=
  match sim.planted with
  | some pt =>
    let val := if pt = key then qStar else fallback
    let sim' := if key ∈ sim.seen then sim
      else { sim with seen := key :: sim.seen, roCount := sim.roCount + 1 }
    (val, sim')
  | none =>
    if key ∈ sim.seen then (fallback, sim)
    else if sim.roCount = targetIdx then
      (qStar, { sim with seen := key :: sim.seen, roCount := sim.roCount + 1, planted := some key })
    else
      (fallback, { sim with seen := key :: sim.seen, roCount := sim.roCount + 1 })

/-- Trapdoor-free Bellare-Rogaway stateful RO handler for salted revocable IBE. Answers salts
`a' != a` from `H0`, logs salt-`a` `.padHash` queries into `padLog`, and plants `qStar` at the
`targetIdx`-th fresh salt-`a` `.epHash` query (`mode = false`) or `.idHash` query (`mode = true`).
Uses only `g2` and `qStar` (no secret trapdoor `msk`, `r`, or `c`). -/
@[expose] public def revIbePlantOracle {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [Field F] [AddCommGroup G₂] [Module F G₂]
    [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
    (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (qStar : G₂) (targetIdx : ℕ) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ →
      StateT (RevIbePlantState Id Epoch G₁ Gₜ) ProbComp (RevIbeRange G₂ mLen) :=
  fun (a', tag) sim =>
    if a' ≠ a then pure (H0 (a', tag), sim)
    else
      match tag with
      | .padHash id ep u k =>
        pure (H0 (a, .padHash id ep u k),
          { sim with padLog := (id, ep, u, k) :: sim.padLog })
      | .idHash id =>
        if mode then
          let res := revIbePlantStep (.inl id) (tId id • g₂) qStar targetIdx sim
          pure ((res.1, (H0 (a, .idHash id)).2), res.2)
        else
          pure ((tId id • g₂, (H0 (a, .idHash id)).2), sim)
      | .epHash id ep =>
        if mode then
          pure ((tEp (id, ep) • g₂, (H0 (a, .epHash id ep)).2), sim)
        else
          let res := revIbePlantStep (.inr (id, ep)) (tEp (id, ep) • g₂) qStar targetIdx sim
          pure ((res.1, (H0 (a, .epHash id ep)).2), res.2)

/-! ### Trapdoor-Free BDH Simulation Loops and Target Game -/

section Simulator

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-- Trapdoor-free Phase 1 BDH simulation loop. Receives only `(pk1, pk2, qStar)` (never `msk`),
answering `extract` with `tId id * pk2` and `keyUpdate` with `tEp (id, ep) * pk2`, and returning
`none` if an oracle query hits the planted target. -/
@[expose] public def revIbeBdhSimPhase1 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (qStar : G₂) (targetIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbePlantState Id Epoch G₁ Gₜ →
      ProbComp (Option (RevIbePhase1Out Id Epoch State Req × RevIbePlantState Id Epoch G₁ Gₜ))
  | rem, skLog, kuLog, revLog, st, rep, sim => do
    let (act, sim') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (revIbePlantOracle mode g₂ a H0 tId tEp qStar targetIdx)).run sim
    match act with
    | .guess b => return some (.halt b, sim')
    | .challenge id ep req st' =>
      if id ∈ skLog ∧ ((id, ep) ∈ kuLog ∨ revIbeIsRevoked revLog id ep = false) then
        return some (.halt false, sim')
      else return some (.challenged id ep req st' skLog kuLog revLog, sim')
    | .extract id st' =>
      match rem with
      | 0 => return some (.halt false, sim')
      | rem' + 1 =>
        if mode && decide (sim'.planted = some (.inl id)) then return none
        else
          let sim'' := if mode then { sim' with seen := .inl id :: sim'.seen } else sim'
          revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
            rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) sim''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return some (.halt false, sim')
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep then
          revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) sim'
        else if !mode && decide (sim'.planted = some (.inr (id, ep))) then return none
        else
          let sim'' := if !mode then { sim' with seen := .inr (id, ep) :: sim'.seen } else sim'
          revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) sim''
    | .revoke id ep st' =>
      match rem with
      | 0 => return some (.halt false, sim')
      | rem' + 1 =>
        revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked sim'

/-- Trapdoor-free Phase 2 BDH simulation loop. Receives only `(pk1, pk2, qStar)` and returns the
final `RevIbePlantState` (or `none` if an oracle query hits the planted target). -/
@[expose] public def revIbeBdhSimPhase2 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (qStar : G₂) (targetIdx : ℕ)
    (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen → RevIbePlantState Id Epoch G₁ Gₜ →
      ProbComp (Option (RevIbePlantState Id Epoch G₁ Gₜ))
  | rem, skLog, kuLog, revLog, st, rep, sim => do
    let (act, sim') ←
      (ProbOracleComp.runState (B ⟨a, pk₁, st, rep⟩)
        (revIbePlantOracle mode g₂ a H0 tId tEp qStar targetIdx)).run sim
    match act with
    | .guess _ => return some sim'
    | .challenge _ _ _ _ => return some sim'
    | .extract id st' =>
      match rem with
      | 0 => return some sim'
      | rem' + 1 =>
        if id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
        then
          revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx chalId chalEp B
            rem' skLog kuLog revLog (some st') (.extracted none) sim'
        else if mode && decide (sim'.planted = some (.inl id)) then return none
        else
          let sim'' := if mode then { sim' with seen := .inl id :: sim'.seen } else sim'
          revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx chalId chalEp B
            rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂))) sim''
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return some sim'
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
          revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx chalId chalEp B
            rem' skLog kuLog revLog (some st') (.keyUpdated none) sim'
        else if !mode && decide (sim'.planted = some (.inr (id, ep))) then return none
        else
          let sim'' := if !mode then { sim' with seen := .inr (id, ep) :: sim'.seen } else sim'
          revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx chalId chalEp B
            rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (tEp (id, ep) • pk₂))) sim''
    | .revoke id ep st' =>
      match rem with
      | 0 => return some sim'
      | rem' + 1 =>
        revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx chalId chalEp B
          rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked sim'

/-- Complete trapdoor-free BDH extractor: given ONLY `(pk1, pk2, uStar, qStar)`, runs
`revIbeBdhSimPhase1`, delivers an ideal random challenge `(uStar, uPad)`, runs
`revIbeBdhSimPhase2`, and extracts `K - pair uStar (t * pk2)` from `padLog[padIdx]?`. -/
@[expose] public noncomputable def revIbeBdhSim
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (qStar : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) : ProbComp (Option Gₜ) := do
  match ← revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
      q₁ [] [] [] none .init ⟨[], 0, none, []⟩ with
  | none => return none
  | some (.halt _, _) => return none
  | some (.challenged id ep _ st' skLog kuLog revLog, sim₁) =>
    let uPad ← $ᵗ BitString mLen
    match ← revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx id ep B
        q₂ skLog kuLog revLog (some st') (.challenged ⟨uStar, uPad⟩) sim₁ with
    | none => return none
    | some sim₂ =>
      match sim₂.padLog[padIdx]? with
      | none => return none
      | some (_, _, _, k) =>
        let shift := if mode then tEp (id, ep) • pk₂ else tId id • pk₂
        return some (k - pair uStar shift)

/-- Trapdoor-free Bellare-Rogaway BDH target game for salted revocable IBE.
Draws uniform nonzero `msk, r <- F*`, uniform `c <- F`, uniform salt `a <- Salt`, base oracle
`H0 <- O.toPMF`, uniform mode `mode <- Bool`, scalar tables `tId : Id -> F` and
`tEp : Id x Epoch -> F`, target index `idx <- Fin (revIbeAdvQueries q1 q2 T + 1)`, and pad index
`padIdx <- Fin (revIbeAdvQueries q1 q2 T)`, runs `revIbeBdhSim` using ONLY
`(msk * g1, msk * g2, r * g1, c * g2)` (never `msk`, `r`, or `c`), and accepts iff the output
equals `some ((msk * r * c) * pair g1 g2)`. Returns `PMF.pure false` when `T = 0`.
Carries no adversary efficiency class or reduction efficiency certificate (tracking issue #25914).
-/
@[expose] public noncomputable def saltedRevIbeBDHGame
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
    [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Id] [Fintype Epoch]
    [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (q₁ q₂ T : ℕ)
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) : Game :=
  if hT : 0 < T then
    have hQ : 0 < revIbeAdvQueries q₁ q₂ T := Nat.mul_pos (by omega) hT
    haveI : Nonempty (Fin (revIbeAdvQueries q₁ q₂ T)) := ⟨⟨0, hQ⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun msk =>
    (PMF.uniformOfFintype Fˣ).bind fun r =>
    (PMF.uniformOfFintype F).bind fun c =>
    (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
    (PMF.uniformOfFintype Bool).bind fun mode =>
    (uniformOracle Id F).bind fun tId =>
    (uniformOracle (Id × Epoch) F).bind fun tEp =>
    (PMF.uniformOfFintype (Fin (revIbeAdvQueries q₁ q₂ T + 1))).bind fun targetIdx =>
    (PMF.uniformOfFintype (Fin (revIbeAdvQueries q₁ q₂ T))).bind fun padIdx =>
      ProbComp.eval (do
        let out ← revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
          ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B
        return decide (out = some (((msk : F) * (r : F) * c) • pair g₁ g₂)))
  else
    PMF.pure false

end Simulator

/-! ### Constant-Pad Adversary Sanity Bound -/

/-- **Sanity Bound for `saltedRevIbeBDHGame` on Constant-Pad Query Adversaries.** If an adversary
always submits `.challenge id0 ep0 req0 ()` on round 1 and queries `.padHash id0 ep0 u0 k0`
(ignoring the RO reply and returning `.guess false`) on round 2, then whenever
`k |-> k * pair g1 g2` is injective, its success probability in `saltedRevIbeBDHGame` is at most
`1 / |F|`. -/
public theorem succProbability_saltedRevIbeBDHGame_const_pad_le
    {F Salt Id Epoch G₁ G₂ Gₜ Req : Type} {mLen P : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt : Function.Injective fun k : F => k • pair g₁ g₂)
    (q₁ q₂ T : ℕ)
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (id₀ : Id) (ep₀ : Epoch) (req₀ : Req) (u₀ : G₁) (k₀ : Gₜ) :
    let B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ Unit Req mLen := fun inp =>
      match inp.reply with
      | .init => pure (.challenge id₀ ep₀ req₀ ())
      | _ => ProbOracleComp.query (inp.salt, .padHash id₀ ep₀ u₀ k₀) >>= fun _ =>
          pure (.guess false)
    (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
  intro B
  unfold saltedRevIbeBDHGame
  split_ifs with hT
  · have : Nonempty (Fin (revIbeAdvQueries q₁ q₂ T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
    have hinner (msk r : Fˣ) (a : Salt)
        (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
        (mode : Bool) (tId : Id → F) (tEp : Id × Epoch → F)
        (targetIdx : Fin (revIbeAdvQueries q₁ q₂ T + 1))
        (padIdx : Fin (revIbeAdvQueries q₁ q₂ T)) :
        ((PMF.uniformOfFintype F).bind fun c => ProbComp.eval (do
          let out ← revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
            ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B
          return decide (out = some (((msk : F) * (r : F) * c) • pair g₁ g₂)))) true ≤
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
      have hsim (c : F) :
          revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂) ((r : F) • g₁) (c • g₂)
            a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B = do
              let _ ← $ᵗ BitString mLen
              return match [(id₀, ep₀, u₀, k₀)][padIdx.val]? with
                | none => none
                | some (_, _, _, k) =>
                  let shift := if mode then tEp (id₀, ep₀) • ((msk : F) • g₂)
                    else tId id₀ • ((msk : F) • g₂)
                  some (k - pair ((r : F) • g₁) shift) := by
        have hstep (sim : RevIbePlantState Id Epoch G₁ Gₜ) :
            (revIbePlantOracle mode g₂ a H0 tId tEp (c • g₂) targetIdx.val
              (a, RevIbeTag.padHash id₀ ep₀ u₀ k₀)).run sim =
            pure (H0 (a, .padHash id₀ ep₀ u₀ k₀),
              { sim with padLog := (id₀, ep₀, u₀, k₀) :: sim.padLog }) := by
          simp [revIbePlantOracle, StateT.run]
        unfold revIbeBdhSim revIbeBdhSimPhase1 revIbeBdhSimPhase2
        simp only [B, runState_pure, StateT.run_pure, pure_bind, List.not_mem_nil, false_and,
          ↓reduceIte, runState_bind, runState_query, StateT.run_bind, hstep]
        cases ([(id₀, ep₀, u₀, k₀)] : List _)[padIdx.val]? <;> rfl
      simp_rw [hsim, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
      refine Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun c₁ hc₁ c₂ hc₂ => ?_
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hc₁ hc₂
      cases hget : ([(id₀, ep₀, u₀, k₀)] : List _)[padIdx.val]? with
      | none => simp [hget] at hc₁
      | some p =>
        rw [hget] at hc₁ hc₂
        have hmul := hgt (Option.some.inj (hc₁.symm.trans hc₂))
        exact mul_left_cancel₀ (mul_ne_zero msk.ne_zero r.ne_zero) (by simpa [mul_assoc] using hmul)
    rw [Game.coe_succProbability]
    refine (ENNReal.toReal_mono (b := (Fintype.card F : ℝ≥0∞)⁻¹)
      (by simp [Fintype.card_ne_zero]) ?_).trans_eq (by simp [one_div])
    refine Probability.PMF.bind_apply_le_on_support _ fun msk _ =>
      Probability.PMF.bind_apply_le_on_support _ fun r _ => ?_
    iterate 7
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    exact hinner msk r _ _ _ _ _ _ _
  · simp [Game.succProbability]

/-! ### Negative Witnesses for `saltedRevIbeBDHGame` and Adaptive Game Rules -/

/-- Negative witness for `saltedRevIbeBDHGame`: on `F = G1 = G2 = Gt = ZMod 2` (`(ZMod 2)* = {1}`),
an adversary querying `(a, .padHash () () 1 0)` in Phase 2 solves `saltedRevIbeBDHGame` with
strictly positive probability `> 0`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let O : BitFixingOracle (RevIbeDomain Unit Unit Unit (ZMod 2) (ZMod 2))
        (RevIbeRange (ZMod 2) 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => (0, 0) }
    let B : RevIbeOnline Unit Unit Unit (ZMod 2) (ZMod 2) (ZMod 2) Unit (BitString 1) 1 :=
      fun inp =>
        match inp.reply with
        | .init => pure (.challenge () () 0 ())
        | _ => ProbOracleComp.query (inp.salt, .padHash () () 1 0) >>= fun _ =>
            pure (.guess false)
    0 < (Game.succProbability
      (saltedRevIbeBDHGame (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) (1 : ZMod 2) 0 0 1 O B) :
      ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro O B
  rw [Game.coe_succProbability]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [ne_eq, PMF.apply_eq_zero_iff, not_not]
  unfold saltedRevIbeBDHGame
  rw [dite_eq_left Nat.one_pos]
  simp only [PMF.mem_support_bind_iff]
  refine ⟨1, PMF.mem_support_uniformOfFintype _, 1, PMF.mem_support_uniformOfFintype _,
    0, PMF.mem_support_uniformOfFintype _, (), PMF.mem_support_uniformOfFintype _,
    fun _ => (0, 0), ?_, false, PMF.mem_support_uniformOfFintype _,
    fun _ => 0, PMF.mem_support_uniformOfFintype _,
    fun _ => 0, PMF.mem_support_uniformOfFintype _,
    ⟨0, by decide⟩, PMF.mem_support_uniformOfFintype _,
    ⟨0, by decide⟩, PMF.mem_support_uniformOfFintype _, ?_⟩
  · simp only [O, BitFixingOracle.toPMF_empty_eq_uniformOracle]
    exact PMF.mem_support_uniformOfFintype _
  · have hstep (sim : RevIbePlantState Unit Unit (ZMod 2) (ZMod 2)) :
        (revIbePlantOracle (F := ZMod 2) (mLen := 1) false (1 : ZMod 2) () (fun _ => (0, 0))
          (fun _ => 0) (fun _ => 0) (0 : ZMod 2) 0 ((), RevIbeTag.padHash () () 1 0)).run sim =
        pure ((0, 0), { sim with padLog := ((), (), 1, 0) :: sim.padLog }) := by
      simp [revIbePlantOracle, StateT.run]
    have hsim : revIbeBdhSim (LinearMap.mul (ZMod 2) (ZMod 2)) false (1 : ZMod 2)
        (1 : ZMod 2) (1 : ZMod 2) (1 : ZMod 2) (0 : ZMod 2)
        () (fun _ => (0, 0)) (fun _ => 0) (fun _ => 0) 0 0 0 0 B =
        (($ᵗ BitString 1) >>= fun _ => pure (some (0 : ZMod 2))) := by
      unfold revIbeBdhSim revIbeBdhSimPhase1 revIbeBdhSimPhase2
      simp [B, runState_pure, StateT.run_pure, runState_query, hstep]
    simp only [Units.val_one, one_smul, zero_smul, mul_zero, hsim, bind_assoc, pure_bind,
      decide_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const,
      PMF.mem_support_pure_iff]

/-- Witness that revoking an identity in Phase 1 causes `keyUpdate` to return `none`, while Type 1
challenge `(false, 1)` after `extract false` and `revoke false 0` is admissible and reaches
Phase 2. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let B : RevIbeOnline Unit Bool (Fin 2) (ZMod 2) (ZMod 2) (ZMod 2) (Fin 4) (BitString 1) 1 :=
      fun inp =>
        match inp.state, inp.reply with
        | none, .init => pure (.extract false 0)
        | some 0, .extracted (some _) => pure (.revoke false 0 1)
        | some 1, .revoked => pure (.keyUpdate false 1 2)
        | some 2, .keyUpdated none => pure (.challenge false 1 0 3)
        | some 3, .challenged _ => pure (.guess true)
        | _, _ => pure (.guess false)
    (Game.succProbability (saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 3 0
      ⟨fun _ => Fin.elim0, fun _ => B⟩) : ℝ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro B
  have hrun (H : RevIbeDomain Unit Bool (Fin 2) (ZMod 2) (ZMod 2) → RevIbeRange (ZMod 2) 1) :
      ProbComp.eval ((saltedRevIbeRealExp (F := ZMod 2)
        (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 3 0 B).run fun x => pure (H x)) =
      PMF.pure true := by
    have hbody (msk r : (ZMod 2)ˣ) (a : Unit) :
        (saltedRevIbeRealBody (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) id 3 0
          (msk : ZMod 2) (r : ZMod 2) a B).run (fun x => pure (H x)) = pure true := by
      unfold saltedRevIbeRealBody
      rw [run_bind, revIbePhase1Loop]
      simp only [B, run_bind, pure_bind, run_query]
      rw [revIbePhase1Loop]
      simp only [pure_bind]
      have hrev : revIbeIsRevoked [(false, (0 : Fin 2))] false 1 = true := by decide
      rw [revIbePhase1Loop]
      simp only [hrev, ↓reduceIte, pure_bind]
      rw [revIbePhase1Loop]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hrev, Bool.true_eq_false,
        and_false, ↓reduceIte, run_pure, run_bind, run_query, pure_bind]
      rw [revIbePhase2Loop]
      simp
    unfold saltedRevIbeRealExp saltedRevIbeSelExp
    simp only [run_bind, run_sample, hbody, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hgame : saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 3 0 ⟨fun _ => Fin.elim0, fun _ => B⟩ =
      PMF.pure true := by
    unfold saltedRevIbeRealGame airomGame
    simp [hrun, PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- Witness that an inadmissible challenge (after obtaining both `sk_id` and `ku_{id, ep}`) is
rejected with `false` in `saltedRevIbeRealGame`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let B : RevIbeOnline Unit Bool (Fin 2) (ZMod 2) (ZMod 2) (ZMod 2) (Fin 3) (BitString 1) 1 :=
      fun inp =>
        match inp.state, inp.reply with
        | none, .init => pure (.extract false 0)
        | some 0, .extracted (some _) => pure (.keyUpdate false 1 1)
        | some 1, .keyUpdated (some _) => pure (.challenge false 1 0 2)
        | some 2, .challenged _ => pure (.guess true)
        | _, _ => pure (.guess true)
    (Game.succProbability (saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 2 0
      ⟨fun _ => Fin.elim0, fun _ => B⟩) : ℝ) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro B
  have hrun (H : RevIbeDomain Unit Bool (Fin 2) (ZMod 2) (ZMod 2) → RevIbeRange (ZMod 2) 1) :
      ProbComp.eval ((saltedRevIbeRealExp (F := ZMod 2)
        (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 2 0 B).run fun x => pure (H x)) =
      PMF.pure false := by
    have hbody (msk r : (ZMod 2)ˣ) (a : Unit) :
        (saltedRevIbeRealBody (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) id 2 0
          (msk : ZMod 2) (r : ZMod 2) a B).run (fun x => pure (H x)) = pure false := by
      unfold saltedRevIbeRealBody
      rw [run_bind, revIbePhase1Loop]
      simp only [B, run_bind, pure_bind, run_query]
      rw [revIbePhase1Loop]
      simp only [revIbeIsRevoked, List.any_nil, Bool.false_eq_true, ↓reduceIte, run_bind, pure_bind,
        run_query]
      rw [revIbePhase1Loop]
      simp
    unfold saltedRevIbeRealExp saltedRevIbeSelExp
    simp only [run_bind, run_sample, hbody, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hgame : saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 2 0 ⟨fun _ => Fin.elim0, fun _ => B⟩ =
      PMF.pure false := by
    unfold saltedRevIbeRealGame airomGame
    simp [hrun, PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- Witness that extracting `sk_id` without revoking `id` makes `.challenge id ep` inadmissible
(rejected with `false`) in `saltedRevIbeRealGame`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let B : RevIbeOnline Unit Bool (Fin 2) (ZMod 2) (ZMod 2) (ZMod 2) (Fin 2) (BitString 1) 1 :=
      fun inp =>
        match inp.state, inp.reply with
        | none, .init => pure (.extract false 0)
        | some 0, .extracted (some _) => pure (.challenge false 1 0 1)
        | _, _ => pure (.guess true)
    (Game.succProbability (saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 1 0
      ⟨fun _ => Fin.elim0, fun _ => B⟩) : ℝ) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro B
  have hrun (H : RevIbeDomain Unit Bool (Fin 2) (ZMod 2) (ZMod 2) → RevIbeRange (ZMod 2) 1) :
      ProbComp.eval ((saltedRevIbeRealExp (F := ZMod 2)
        (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 1 0 B).run fun x => pure (H x)) =
      PMF.pure false := by
    have hbody (msk r : (ZMod 2)ˣ) (a : Unit) :
        (saltedRevIbeRealBody (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) id 1 0
          (msk : ZMod 2) (r : ZMod 2) a B).run (fun x => pure (H x)) = pure false := by
      unfold saltedRevIbeRealBody
      rw [run_bind, revIbePhase1Loop]
      simp only [B, run_bind, pure_bind, run_query]
      rw [revIbePhase1Loop]
      simp [revIbeIsRevoked]
    unfold saltedRevIbeRealExp saltedRevIbeSelExp
    simp only [run_bind, run_sample, hbody, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hgame : saltedRevIbeRealGame (F := ZMod 2)
      (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2) 1 0 ⟨fun _ => Fin.elim0, fun _ => B⟩ =
      PMF.pure false := by
    unfold saltedRevIbeRealGame airomGame
    simp [hrun, PMF.bind_const]
  simp [hgame, Game.succProbability]

end Cslib.Crypto.AIROM.SaltedRevocableIBE
